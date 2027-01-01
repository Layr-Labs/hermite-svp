import Submission.W6.W6ChildSpec
import Submission.W6.W6BlockMath
import OutputCapacity
import DeterministicCertificate

/-!
# Wave-6 Outer Entry Driver & Master `RiscvPrefixCertificate` (`W6Entry`)

Certifies `blkW6Entry cfg` (`w6EntryPre ++ ceStoreAll cfg.beta ++ w6EntryLoop cfg`) and wires the
complete end-to-end deterministic RV64IM certificate `w6_prefix_certificate`:
1. `w6_entry_pre_at` (`LBL_w6_entry .. LBL_w6_entry + 6`): caches `CTRL_N`, `CTRL_HEAP`, resets `CTRL_SP := 0`,
   sets `x3 := w6Base + W6_CE_OFF`.
2. `w6_ceStoreAll_at` (`12 * cfg.beta` instrs): populates `W6CEValid u heap cfg.beta` via `li64Fixed` + `SD`.
3. `w6_entry_pos_loop_at` & `w6_entry_loop_at` (`29` instrs, `oneBlock = false`):
   - Handles BOTH `k = 1` (0 inner steps, exact `det`-norm equality) and `2 ≤ k ≤ maxDim`.
   - Executes `cfg.tours` tours of `(w6_solve_block_top_at + w6_call_hexlll_at)`, proving the exact
     Gauss–Seidel potential bound `blockPot stOut 0 k le_rfl r ≤ (gsIterUQ24_180 k cfg.beta cfg.tours).getD r 0 / D24`
     via the public `gsTourFast180_sound` theorem in `W6MathBase`.
4. `w6_prefix_certificate`: combines `w6_startup_to_entry_at` + `w6_entry_pre_at` + `w6_ceStoreAll_at`
   + `w6_entry_loop_at` + `w6_exit_output_at` + `hermite_output_roundTrip` +
   `riscvDimensionSolvesWithin_of_deterministic` into `RiscvPrefixCertificate`!

Zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.Entry

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64 CellPlan64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecPrep
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W8.Poly180 HermiteSVP.W6.BlockMath
open HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB

/-! ## Section 0: Exact Cycle Budget & Pure-Math Helpers -/

private theorem hexExact_le : 12 * CellOuter64.nativeBudget + 16 ≤ W6_C_HEXLLL :=
  Nat.le_of_ble_eq_true (by decide)

private theorem coreExact_le : 12 * CellRiscv64.coreBudget + 500000 ≤ 10000000000000000000000000000000 :=
  Nat.le_of_ble_eq_true (by decide)

private theorem pos_iter_cy_le {sM sA sH sR wTop hN hHex rem : Nat}
    (hsM : sM ≤ 2) (hsA : sA ≤ wTop) (hsH : sH ≤ 12 * hN + 16) (hh : 12 * hN + 16 ≤ hHex) (hsR : sR ≤ rem + 10) :
    1 + 1 + 1 + 1 + 1 + 1 + sM + 1 + 1 + 1 + 1 + 1 + sA + (1 + sH + (1 + 1 + 1 + 1)) + sR ≤
      (wTop + hHex + 1000000) + rem + 10 := by omega

private theorem tour_step_cy_le {sP sR tRem oneT : Nat}
    (hsP : sP ≤ oneT + 10) (hsR : sR ≤ tRem * (oneT + 30) + 5) :
    1 + 1 + 1 + 1 + sP + (1 + 1 + 1 + 1) + sR ≤ (tRem + 1) * (oneT + 30) + 5 := by
  rw [Nat.add_mul, Nat.one_mul]; omega

private theorem tour_init_cy_le {sT x : Nat} (h : sT ≤ x + 5) : 1 + sT ≤ x + 10 := by omega

private theorem skip_one_cy_le (x : Nat) : 4 ≤ x + 10 := by omega

private theorem read_memory {s t : State} (h : t.mem = s.mem) (a : BitVec 64) :
    t.getMem a = s.getMem a := by simp [MachineState.getMem, h]

private theorem outputLimbs_mono_p {p₁ p₂ a b : Nat} (hp : p₁ ≤ p₂) :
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

private theorem entry_total_cy_le {st1 st4 stOut beta tours oneT coreB W : Nat}
    (h1 : st1 ≤ 12 * coreB + 9) (h4 : st4 ≤ tours * (oneT + 30) + 10)
    (hOut : stOut ≤ 1024 * (46 + 16 * 9) + 9)
    (hbeta : beta ≤ 167) (htours : tours ≤ 200)
    (hcore : 12 * coreB + 500000 ≤ 10000000000000000000000000000000)
    (hmono : tours * oneT + 10000000000000000000000000000000 ≤ W) :
    st1 + 7 + 12 * beta + st4 + stOut ≤ W := by
  have hmul : tours * (oneT + 30) = tours * oneT + tours * 30 := Nat.mul_add _ _ _
  omega

/-- Global `Hex.isLLLReduced b (99/100) (1/2)` implies `PrefixSizeReduced b bound` for every `bound`. -/
theorem isLLLReduced_prefixSizeReduced {n : Nat} {b : Hex.Matrix Int n n}
    (hlll : Hex.isLLLReduced b (99 / 100) (1 / 2)) (bound : Nat) :
    PrefixSizeReduced b bound := by
  intro i j _ hin hji
  have hμ := hlll.1 i j hin hji
  change Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ *
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ ≤
      (1 / 2 : Rat) * (1 / 2 : Rat) at hμ
  linarith only [hμ]

/-- Global `Hex.isLLLReduced st.b (99/100) (1/2)` implies integer `LLLBounds.Lovasz st ⟨i + 1, hi⟩`. -/
theorem isLLLReduced_lovasz {n : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hlll : Hex.isLLLReduced st.b (99 / 100) (1 / 2))
    (i : Nat) (hi : i + 1 < n) :
    LLLBounds.Lovasz st ⟨i + 1, hi⟩ (by dsimp; omega) := by
  have hiff := HexLLLTheory.lovasz_check_iff_isLLLReduced_pair st (i + 1) hi (by omega)
    hbdry.valid hbdry.independent (δ := (99 : Rat) / 100) (by norm_num) (by norm_num)
  have hcond := hiff.mpr (by
    have hp := hlll.2 i hi
    simp only [Nat.add_sub_cancel, Vector.get_eq_getElem]
    exact hp)
  have hden : ((99 : Rat) / 100).den = 100 := by norm_num
  have hnum : ((99 : Rat) / 100).num = 99 := by norm_num
  rw [hden, hnum] at hcond
  simpa only [LLLBounds.Lovasz, D, Nu, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ,
    Hex.GramSchmidt.prevRow, Nat.add_sub_cancel, Int.ofNat_eq_natCast, Nat.cast_ofNat] using hcond

/-- Convert `w6_solve_block_top_at`'s log inequality at `(pos = i, s_len = L)` directly into the
Gauss–Seidel `blockPot` recurrence on `[0, k)`. -/
theorem top_log_to_blockPot_step {k i L : Nat} {st : Core.State k k}
    (hbdry : TargetBounds.Boundary st) (hk2 : 2 ≤ k) (hL2 : 2 ≤ L) (hiL : i + L ≤ k)
    (hlog : Real.log (((D st ⟨i + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨i, by omega⟩ : Int) : ℝ)) ≤
      ((lnGbCENat180 L + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ) +
      (1 : ℝ) / (L : ℝ) *
        Real.log (((D st ⟨i + L, by omega⟩ : Int) : ℝ) / ((D st ⟨i, by omega⟩ : Int) : ℝ))) :
    blockPot st 0 k (by omega) (i + 1) ≤
      ((L - 1 : Nat) : ℝ) / (L : ℝ) * blockPot st 0 k (by omega) i +
      (1 : ℝ) / (L : ℝ) * blockPot st 0 k (by omega) (i + L) +
      ((lnGbCENat180 L + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ) := by
  have hD_pos : ∀ (q : Nat) (hq : q ≤ k), (0 : ℝ) < ((D st ⟨q, by omega⟩ : Int) : ℝ) := fun q hq =>
    by exact_mod_cast (hbdry.determinant ⟨q, by omega⟩).1
  have hlog_rel : ∀ (a b : Nat) (ha : a ≤ k) (hb : b ≤ k),
      Real.log (((D st ⟨a, by omega⟩ : Int) : ℝ) / ((D st ⟨b, by omega⟩ : Int) : ℝ)) =
      Real.log (((D st ⟨a, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ)) -
      Real.log (((D st ⟨b, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ)) := fun a b ha hb => by
    rw [← Real.log_div (div_pos (hD_pos a ha) (hD_pos 0 (Nat.zero_le _))).ne'
      (div_pos (hD_pos b hb) (hD_pos 0 (Nat.zero_le _))).ne']
    congr 1; rw [div_div_div_cancel_right₀ (hD_pos 0 (Nat.zero_le _)).ne']
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLm1 : ((L - 1 : Nat) : ℝ) / (L : ℝ) = 1 - (1 : ℝ) / (L : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hL_pos.ne']
  have h1 := hlog_rel (i + 1) i (by omega) (by omega)
  have h2 := hlog_rel (i + L) i hiL (by omega)
  rw [h1, h2] at hlog
  unfold blockPot
  rw [dif_pos (by omega), dif_pos (by omega), dif_pos hiL]
  simp only [Nat.zero_add]
  set A := Real.log (((D st ⟨k, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ))
  have hlin : ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((i : ℝ) / (k : ℝ)) +
      (1 : ℝ) / (L : ℝ) * (((i + L : Nat) : ℝ) / (k : ℝ)) = (((i + 1 : Nat) : ℝ) / (k : ℝ)) := by
    rw [hLm1]; push_cast; field_simp [hL_pos.ne', hk_pos.ne']; ring
  have hA : ((L - 1 : Nat) : ℝ) / (L : ℝ) * (((i : ℝ) / (k : ℝ)) * A) +
      (1 : ℝ) / (L : ℝ) * ((((i + L : Nat) : ℝ) / (k : ℝ)) * A) = (((i + 1 : Nat) : ℝ) / (k : ℝ)) * A := by
    calc _ = (((L - 1 : Nat) : ℝ) / (L : ℝ) * ((i : ℝ) / (k : ℝ)) +
          (1 : ℝ) / (L : ℝ) * (((i + L : Nat) : ℝ) / (k : ℝ))) * A := by ring
      _ = _ := by rw [hlin]
  rw [hLm1] at hA ⊢
  linarith only [hlog, hA]

/-- `D st ⟨1, _⟩` equals the squared Euclidean norm of row `0` of `st.b`. -/
theorem gramDet_one_eq_squaredNorm {k : Nat} {st : Core.State k k}
    (hbdry : TargetBounds.Boundary st) (hk1 : 1 ≤ k) :
    ((squaredNorm (fun i : Fin k => (st.b.row ⟨0, hk1⟩)[i]) : Int) : ℝ) =
      ((D st ⟨1, by omega⟩ : Int) : ℝ) := by
  have hD1 : D st ⟨1, by omega⟩ = (Hex.GramSchmidt.Int.gramDet st.b 1 hk1 : Int) := by
    simpa only [D, Int.ofNat_eq_natCast] using congrArg Int.ofNat (hbdry.valid.d_eq 1 (by omega))
  have hrat : (LLLGeometry.rowNorm st.b ⟨0, hk1⟩ : Rat) = (Hex.GramSchmidt.Int.gramDet st.b 1 hk1 : Rat) := by
    rw [LLLGeometry.rowNorm_eq, ← Hex.Internal.LLLCore.basisNormSq_zero st.b hk1]
    change ((Hex.GramSchmidt.Int.basis st.b).row ⟨0, hk1⟩).normSq = _
    rw [Hex.GramSchmidt.Int.basis_normSq st.b hbdry.independent 0 hk1, Hex.GramSchmidt.Int.gramDet_zero]
    simp
  have hsq : squaredNorm (fun i : Fin k => (st.b.row ⟨0, hk1⟩)[i]) = LLLGeometry.rowNorm st.b ⟨0, hk1⟩ := rfl
  rw [hD1, hsq]
  exact_mod_cast hrat

/-- `D st ⟨0, _⟩ = 1` for every valid LLL state. -/
theorem gramDet_zero_eq_one {k : Nat} {st : Core.State k k} (hbdry : TargetBounds.Boundary st) :
    D st ⟨0, Nat.zero_lt_succ k⟩ = 1 := by
  have h0 := hbdry.valid.d_eq 0 (Nat.zero_lt_succ k)
  rw [Hex.GramSchmidt.Int.gramDet_zero] at h0
  simpa only [D, Int.ofNat_eq_natCast, Nat.cast_one] using congrArg Int.ofNat h0

/-- `k = 1` Hermite guarantee: `‖b_0‖ = |det B| ≤ (gammaNum / gammaDen) * |det B|^(1/1)` for any `gammaDen ≤ gammaNum`. -/
theorem w6_row0_hermite_one {k gammaNum gammaDen : Nat}
    (hk : k = 1) (hden : 0 < gammaDen) (hge : gammaDen ≤ gammaNum)
    (basis : Basis k) (hdet_nz : basis.det ≠ 0)
    (st : Core.State k k) (hbdry : TargetBounds.Boundary st)
    (hfull : Hex.GramSchmidt.Int.gramDet st.b k le_rfl =
      Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl)
    (hlat : ∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (st.b.row ⟨0, by omega⟩)[i]) := by
  subst hk
  have hk0 : 0 < (1 : Nat) := by decide
  refine ⟨LLLHermite.first_nonzero st.b hk0 hbdry.independent,
    by have hm := LLLInputBasis.memLattice_to_input basis _ ((hlat _).mp (Hex.Matrix.row_memLattice st.b ⟨0, hk0⟩))
       exact hm, ?_⟩
  unfold HermiteLengthBound
  have hsq : (squaredNorm (fun i : Fin 1 => (st.b.row ⟨0, hk0⟩)[i]) : ℝ) = ((D st ⟨1, by decide⟩ : Int) : ℝ) :=
    gramDet_one_eq_squaredNorm hbdry le_rfl
  have hD1k : D st ⟨1, by decide⟩ = (Hex.GramSchmidt.Int.gramDet st.b 1 le_rfl : Int) := by
    simpa only [D, Int.ofNat_eq_natCast] using congrArg Int.ofNat (hbdry.valid.d_eq 1 (by decide))
  have hdet : ((Hex.GramSchmidt.Int.gramDet st.b 1 le_rfl : Int) : ℝ) = (basis.det : ℝ) ^ 2 := by
    rw [hfull]; exact_mod_cast LLLInputBasis.fromBasis_gramDet basis
  have hsq_eq : (squaredNorm (fun i : Fin 1 => (st.b.row ⟨0, hk0⟩)[i]) : ℝ) = (|basis.det| : ℝ) ^ 2 := by
    rw [hsq, hD1k, hdet]; simp [sq_abs]
  have hdet_nn : (0 : ℝ) ≤ (|basis.det| : ℝ) := by positivity
  have hratio_ge : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hden)]; exact_mod_cast hge
  rw [hsq_eq, Real.sqrt_sq hdet_nn, Nat.cast_one, inv_one, Real.rpow_one]
  nlinarith only [hratio_ge, hdet_nn]

/-- `2 ≤ k` Hermite guarantee directly from `blockPot st 0 k le_rfl 1 ≤ u / D24` and
`Real.exp (u / D24) ≤ (gammaNum / gammaDen) ^ 2`. -/
theorem w6_row0_hermite_ge2 {k u gammaNum gammaDen : Nat}
    (hk2 : 2 ≤ k) (hden : 0 < gammaDen)
    (basis : Basis k) (hdet_nz : basis.det ≠ 0)
    (st : Core.State k k) (hbdry : TargetBounds.Boundary st)
    (hfull : Hex.GramSchmidt.Int.gramDet st.b k le_rfl =
      Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl)
    (hlat : ∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v)
    (hpot : blockPot st 0 k (by omega) 1 ≤ (u : ℝ) / (D24 : ℝ))
    (hexp : Real.exp ((u : ℝ) / (D24 : ℝ)) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (st.b.row ⟨0, by omega⟩)[i]) := by
  have hk0 : 0 < k := by omega
  refine ⟨LLLHermite.first_nonzero st.b hk0 hbdry.independent,
    by have hm := LLLInputBasis.memLattice_to_input basis _ ((hlat _).mp (Hex.Matrix.row_memLattice st.b ⟨0, hk0⟩))
       exact hm, ?_⟩
  unfold HermiteLengthBound
  have hD0 : ((D st ⟨0, by omega⟩ : Int) : ℝ) = 1 := by
    rw [gramDet_zero_eq_one hbdry]; norm_num
  have hD1 : ((D st ⟨1, by omega⟩ : Int) : ℝ) = (squaredNorm (fun i : Fin k => (st.b.row ⟨0, hk0⟩)[i]) : ℝ) :=
    (gramDet_one_eq_squaredNorm hbdry (by omega)).symm
  have hD1_pos : (0 : ℝ) < (squaredNorm (fun i : Fin k => (st.b.row ⟨0, hk0⟩)[i]) : ℝ) := by
    rw [← hD1]; exact_mod_cast (hbdry.determinant ⟨1, by omega⟩).1
  have hDk : ((D st ⟨k, by omega⟩ : Int) : ℝ) = (|basis.det| : ℝ) ^ 2 := by
    have h1 : D st ⟨k, by omega⟩ = (Hex.GramSchmidt.Int.gramDet st.b k le_rfl : Int) := by
      simpa only [D, Int.ofNat_eq_natCast] using congrArg Int.ofNat (hbdry.valid.d_eq k (Nat.lt_succ_self k))
    rw [h1, hfull]
    have h2 : ((Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl : Int) : ℝ) = (basis.det : ℝ) ^ 2 := by
      exact_mod_cast LLLInputBasis.fromBasis_gramDet basis
    rw [h2]; simp [sq_abs]
  have hdet_pos : (0 : ℝ) < (|basis.det| : ℝ) := by
    exact_mod_cast abs_pos.mpr hdet_nz
  unfold blockPot at hpot
  rw [dif_pos (by omega)] at hpot
  simp only [Nat.zero_add, Nat.cast_one] at hpot
  rw [hD0, div_one, div_one, hD1, hDk, Real.log_pow, Nat.cast_ofNat] at hpot
  have hlexp := (Real.exp_le_exp.mpr hpot).trans hexp
  have hrpow_pos : (0 : ℝ) < (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hdet_pos _
  have hlhs_eq : Real.exp (Real.log (squaredNorm (fun i : Fin k => (st.b.row ⟨0, hk0⟩)[i]) : ℝ) -
      1 / (k : ℝ) * (2 * Real.log (|basis.det| : ℝ))) =
      (squaredNorm (fun i : Fin k => (st.b.row ⟨0, hk0⟩)[i]) : ℝ) / ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    rw [Real.exp_sub, Real.exp_log hD1_pos]
    congr 1
    have harg : 1 / (k : ℝ) * (2 * Real.log (|basis.det| : ℝ)) = 2 * (Real.log (|basis.det| : ℝ) * (k : ℝ)⁻¹) := by ring
    rw [harg, show (2 : ℝ) * (Real.log (|basis.det| : ℝ) * (k : ℝ)⁻¹) =
        (Real.log (|basis.det| : ℝ) * (k : ℝ)⁻¹) + (Real.log (|basis.det| : ℝ) * (k : ℝ)⁻¹) by ring,
      Real.exp_add, ← sq, ← Real.rpow_def_of_pos hdet_pos]
  rw [hlhs_eq, div_le_iff₀ (pow_pos hrpow_pos 2)] at hlexp
  have hsq_le : (squaredNorm (fun i : Fin k => (st.b.row ⟨0, hk0⟩)[i]) : ℝ) ≤
      (((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    rw [mul_pow]; exact hlexp
  have hrhs_nn : (0 : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by positivity
  calc Real.sqrt (squaredNorm (fun i : Fin k => (st.b.row ⟨0, hk0⟩)[i]) : ℝ)
      ≤ Real.sqrt ((((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = ((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := Real.sqrt_sq hrhs_nn

/-! ## Section 1: `pcAt` Arithmetic, `blkW6Entry` Code-Fetch, `w6_entry_pre_at`, and `w6_ceStoreAll_at` -/

private theorem pcAt_eq_zero_add (idx : Nat) : pcAt idx = pcAt 0 + BitVec.ofNat 64 (4 * idx) := by
  induction idx with
  | zero => simp
  | succ m ih =>
    rw [← pcAt_succ, ih, show 4 * (m + 1) = 4 * m + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

private theorem signExtend21_ofInt_small {v : Int} (hlo : -1048576 ≤ v) (hhi : v < 1048576) :
    signExtend21 (BitVec.ofInt 21 v) = BitVec.ofInt 64 v := by
  unfold signExtend21
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, min_eq_right (by decide : 21 ≤ 64), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have h1 : v.bmod (2 ^ 21) = v := Int.bmod_eq_of_le (by omega) (by omega)
  have h2 : v.bmod (2 ^ 64) = v := Int.bmod_eq_of_le (by omega) (by omega)
  simp only [h1, h2]

private theorem signExtend13_ofInt_small {v : Int} (hlo : -4096 ≤ v) (hhi : v < 4096) :
    signExtend13 (BitVec.ofInt 13 v) = BitVec.ofInt 64 v := by
  unfold signExtend13
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, min_eq_right (by decide : 13 ≤ 64), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have h1 : v.bmod (2 ^ 13) = v := Int.bmod_eq_of_le (by omega) (by omega)
  have h2 : v.bmod (2 ^ 64) = v := Int.bmod_eq_of_le (by omega) (by omega)
  simp only [h1, h2]

private theorem jalTo_pc_eq {curIdx targetIdx : Nat} (hcur : curIdx ≤ 20000) (htgt : targetIdx ≤ 20000) :
    pcAt curIdx + signExtend21 (BitVec.ofInt 21 (((targetIdx : Int) - (curIdx : Int)) * 4)) = pcAt targetIdx := by
  rw [signExtend21_ofInt_small (by omega) (by omega), pcAt_eq_zero_add curIdx, pcAt_eq_zero_add targetIdx]
  have hsub : BitVec.ofInt 64 (((targetIdx : Int) - (curIdx : Int)) * 4) =
      BitVec.ofNat 64 (4 * targetIdx) - BitVec.ofNat 64 (4 * curIdx) := by
    rw [Int.sub_mul, sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
    simp only [show (targetIdx : Int) * 4 = ((4 * targetIdx : Nat) : Int) by omega,
      show (curIdx : Int) * 4 = ((4 * curIdx : Nat) : Int) by omega, BitVec.ofInt_natCast]
    ring
  rw [hsub]; ring

private theorem pcAt_add_branch {idx d : Nat} (hd : d ≤ 200) :
    pcAt idx + signExtend13 (BitVec.ofInt 13 ((d : Int) * 4)) = pcAt (idx + d) := by
  rw [signExtend13_ofInt_small (by omega) (by omega), pcAt_eq_zero_add idx, pcAt_eq_zero_add (idx + d)]
  have h1 : BitVec.ofInt 64 ((d : Int) * 4) = BitVec.ofNat 64 (4 * d) := by
    rw [show (d : Int) * 4 = ((4 * d : Nat) : Int) by omega, BitVec.ofInt_natCast]
  rw [h1, show 4 * (idx + d) = 4 * idx + 4 * d by omega, BitVec.ofNat_add]; ring

private theorem pcAt_sub_jal {idx d : Nat} (hd : d ≤ idx) (hd2 : d ≤ 200) :
    pcAt idx + signExtend21 (BitVec.ofInt 21 (-((d : Int) * 4))) = pcAt (idx - d) := by
  have h := jalTo_pc_eq (curIdx := idx) (targetIdx := idx - d)
  rw [signExtend21_ofInt_small (by omega) (by omega), pcAt_eq_zero_add idx, pcAt_eq_zero_add (idx - d)]
  have h1 : BitVec.ofInt 64 (-((d : Int) * 4)) = -(BitVec.ofNat 64 (4 * d)) := by
    rw [BitVec.ofInt_neg, show (d : Int) * 4 = ((4 * d : Nat) : Int) by omega, BitVec.ofInt_natCast]
  have h2 : BitVec.ofNat 64 (4 * idx) = BitVec.ofNat 64 (4 * (idx - d)) + BitVec.ofNat 64 (4 * d) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1, h2]; ring

private theorem ofNat_add_neg1 {k : Nat} (hk1 : 1 ≤ k) (hklt : k < 2 ^ 64) :
    BitVec.ofNat 64 k + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (k - 1) := by
  have hsgn : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  apply BitVec.eq_of_toNat_eq
  rw [hsgn, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)]
  have hrew : k + (2 ^ 64 - 1) = (k - 1) + 2 ^ 64 := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem w6_code_entryPre_at (cfg : W6Config) (j : Nat) (hj : j < 7) (op : Instr)
    (hop : w6EntryPre[j]'(by simpa [w6EntryPre] using hj) = op) :
    ((w6Image cfg).code[LBL_w6_entry + j]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have hl : w6EntryPre.length = 7 := rfl
  apply w6_code_w6Entry_prefix_at cfg (LBL_w6_entry + j) j rfl
    (by rw [List.length_append, hl, ceStoreAll_length]; omega)
  rw [List.getElem_append_left (by omega)]

private theorem ceStoreOne_length (r : Nat) : (ceStoreOne r).length = 12 := rfl

private theorem ceStoreAll_range_length (start len : Nat) :
    ((List.range' start len).flatMap ceStoreOne).length = 12 * len := by
  induction len generalizing start with
  | zero => simp
  | succ len' ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, ceStoreOne_length, ih (start + 1)]
    omega

private theorem ceStoreAll_getElem (beta r j : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ beta) (hj : j < 12) :
    (ceStoreAll beta)[(r - 1) * 12 + j]'(by rw [ceStoreAll_length]; omega) =
      (ceStoreOne r)[j]'(by rw [ceStoreOne_length]; exact hj) := by
  have haux : ∀ (start len k : Nat) (hk : k < len),
      ((List.range' start len).flatMap ceStoreOne)[k * 12 + j]'(by
        rw [ceStoreAll_range_length]; omega) = (ceStoreOne (start + k))[j]'(by rw [ceStoreOne_length]; exact hj) := by
    intro start len
    induction len generalizing start with
    | zero => intro _ hk; omega
    | succ len' ih =>
      intro k hk
      simp only [List.range'_succ, List.flatMap_cons]
      cases k with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        rw [List.getElem_append_left (by rw [ceStoreOne_length]; exact hj)]
      | succ k' =>
        rw [List.getElem_append_right (by rw [ceStoreOne_length]; omega)]
        have hidx : (k' + 1) * 12 + j - (ceStoreOne start).length = k' * 12 + j := by
          rw [ceStoreOne_length]; omega
        simp only [hidx]
        have hrec := ih (start + 1) k' (by omega)
        have hst : start + 1 + k' = start + (k' + 1) := by omega
        simpa only [hst] using hrec
  unfold ceStoreAll
  have h := haux 1 beta (r - 1) (by omega)
  simpa only [show 1 + (r - 1) = r by omega] using h

private theorem w6_code_ceStore_at (cfg : W6Config) (r j : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ cfg.beta) (hj : j < 12) :
    ((w6Image cfg).code[LBL_w6_entry + 7 + (r - 1) * 12 + j]?).bind decodeInstruction =
      some (.base ((ceStoreOne r)[j]'(by rw [ceStoreOne_length]; exact hj))) := by
  have hl1 : w6EntryPre.length = 7 := rfl
  have hl2 : (ceStoreAll cfg.beta).length = 12 * cfg.beta := ceStoreAll_length cfg.beta
  apply w6_code_w6Entry_prefix_at cfg (LBL_w6_entry + 7 + (r - 1) * 12 + j) (7 + (r - 1) * 12 + j)
    (by omega) (by rw [List.length_append, hl1, hl2]; omega)
  rw [List.getElem_append_right (by rw [hl1]; omega)]
  simp only [hl1, show 7 + (r - 1) * 12 + j - 7 = (r - 1) * 12 + j by omega]
  exact ceStoreAll_getElem cfg.beta r j hr1 hr2 hj

private theorem w6_code_ceStore_op (cfg : W6Config) (r j : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ cfg.beta) (hj : j < 12)
    (idx : Nat) (hidx : idx = LBL_w6_entry + 7 + (r - 1) * 12 + j)
    (op : Instr) (hop : (ceStoreOne r)[j]'(by rw [ceStoreOne_length]; exact hj) = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hidx; subst hop; exact w6_code_ceStore_at cfg r j hr1 hr2 hj

private theorem w6EntryLoop_length (cfg : W6Config) : (w6EntryLoop cfg).length = 29 := by
  unfold w6EntryLoop; dsimp only; split_ifs <;> rfl

private theorem w6_code_entryLoop_at (cfg : W6Config) (htail : cfg.tail = none) (j : Nat) (hj : j < 29) (op : Instr)
    (hop : (w6EntryLoop cfg)[j]'(by rw [w6EntryLoop_length]; exact hj) = op) :
    ((w6Image cfg).code[LBL_w6_entry + 7 + 12 * cfg.beta + j]?).bind decodeInstruction = some (.base op) := by
  subst hop
  apply w6_code_w6Entry_at cfg htail (LBL_w6_entry + 7 + 12 * cfg.beta + j) (7 + 12 * cfg.beta + j)
    (by omega) (by rw [blkW6Entry_length]; omega)
  unfold blkW6Entry
  have hl1 : w6EntryPre.length = 7 := rfl
  have hl2 : (ceStoreAll cfg.beta).length = 12 * cfg.beta := ceStoreAll_length cfg.beta
  rw [List.getElem_append_right (by rw [List.length_append, hl1, hl2]; omega)]
  simp only [List.length_append, hl1, hl2, show 7 + 12 * cfg.beta + j - (7 + 12 * cfg.beta) = j by omega]

/-- Execute `w6EntryPre` (`LBL_w6_entry .. LBL_w6_entry + 6`, `7` instrs):
caches `CTRL_N = k`, `CTRL_HEAP = heap`, sets `CTRL_SP = 0` and `x3 = w6Addr heap W6_CE_OFF`. -/
theorem w6_entry_pre_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (vals : Heap) (s : State)
    (hpc : s.pc = pcAt LBL_w6_entry)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 k)
    (hreal : Realizes s (w6Heap cfg p k a b) vals) :
    let heap := w6Heap cfg p k a b
    ∃ t,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t 7 7 ∧
      t.pc = pcAt (LBL_w6_entry + 7) ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      t.getReg .x3 = w6Addr heap W6_CE_OFF ∧
      Realizes t heap vals ∧
      t.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 k ∧
      t.getMem (w6CtrlAddr heap CTRL_HEAP) = BitVec.ofNat 64 heap ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp_lt := hf.2.2.2.1
  -- 0: LD x2, x29, 16 (slot 2 = k)
  have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x29 (BitVec.ofNat 12 16)
    (w6_code_entryPre_at cfg 0 (by decide) _ rfl) s hpc
    (addr := slotAddress heap 2) (val := BitVec.ofNat 64 k)
    (by rw [hx29]; exact w6_slot_addr_eq heap 2 (by decide)) (hs.slot_rw hkp hp (by decide)) hslot2
  let s1 := (s.setReg .x2 (BitVec.ofNat 64 k)).setPC (pcAt (LBL_w6_entry + 1))
  -- 1: SD x28, x2, 48 (CTRL_N = 6)
  have c1 := w6_step_sd (regions := regs) (by decide) .x28 .x2 (BitVec.ofNat 12 48)
    (w6_code_entryPre_at cfg 1 (by decide) _ rfl) s1 rfl
    (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 k)
    (by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
    (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide))
    (by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let s2 := (s1.setMem (w6CtrlAddr heap CTRL_N) (BitVec.ofNat 64 k)).setPC (pcAt (LBL_w6_entry + 2))
  -- 2: SD x28, x29, 56 (CTRL_HEAP = 7)
  have c2 := w6_step_sd (regions := regs) (by decide) .x28 .x29 (BitVec.ofNat 12 56)
    (w6_code_entryPre_at cfg 2 (by decide) _ rfl) s2 rfl
    (addr := w6CtrlAddr heap CTRL_HEAP) (val := BitVec.ofNat 64 heap)
    (by simp only [s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_HEAP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_HEAP * 8) (by decide) (by decide))
    (by simp only [s2, s1, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29])
  let s3 := (s2.setMem (w6CtrlAddr heap CTRL_HEAP) (BitVec.ofNat 64 heap)).setPC (pcAt (LBL_w6_entry + 3))
  -- 3: SD x28, x0, 40 (CTRL_SP = 5)
  have c3 := w6_step_sd (regions := regs) (by decide) .x28 .x0 (BitVec.ofNat 12 40)
    (w6_code_entryPre_at cfg 3 (by decide) _ rfl) s3 rfl
    (addr := w6CtrlAddr heap CTRL_SP) (val := 0#64)
    (by simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_SP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_SP * 8) (by decide) (by decide)) (getReg_x0 _)
  let s4 := (s3.setMem (w6CtrlAddr heap CTRL_SP) 0#64).setPC (pcAt (LBL_w6_entry + 4))
  -- 4: LUI x3, 2 -> 8192
  have c4 := w6_step_lui (regions := regs) (by decide) .x3 (BitVec.ofNat 20 2)
    (w6_code_entryPre_at cfg 4 (by decide) _ rfl) s4 rfl (val := 8192#64) (by decide)
  let s5 := (s4.setReg .x3 8192#64).setPC (pcAt (LBL_w6_entry + 5))
  -- 5: ADDI x3, x3, 1288 -> 9480 = W6_CE_OFF
  have c5 := w6_step_addi (regions := regs) (by decide) .x3 .x3 (BitVec.ofNat 12 1288)
    (w6_code_entryPre_at cfg 5 (by decide) _ rfl) s5 rfl (val := BitVec.ofNat 64 W6_CE_OFF)
    (by simp only [s5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; decide)
  let s6 := (s5.setReg .x3 (BitVec.ofNat 64 W6_CE_OFF)).setPC (pcAt (LBL_w6_entry + 6))
  -- 6: ADD x3, x28, x3 -> w6Addr heap W6_CE_OFF
  have c6 := w6_step_add (regions := regs) (by decide) .x3 .x28 .x3
    (w6_code_entryPre_at cfg 6 (by decide) _ rfl) s6 rfl (val := w6Addr heap W6_CE_OFF)
    (by simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]
        unfold w6Addr; rw [← BitVec.ofNat_add])
  let t := (s6.setReg .x3 (w6Addr heap W6_CE_OFF)).setPC (pcAt (LBL_w6_entry + 7))
  let Ppre : Nat → Prop := fun off => off = CTRL_N * 8 ∨ off = CTRL_HEAP * 8 ∨ off = CTRL_SP * 8
  have hfw : W6OnlyWrites heap s t Ppre :=
    (W6OnlyWrites.of_mem_eq (t := s1) (P := Ppre) (by simp only [s1, mem_setPC, mem_setReg_eq])).trans
      (((W6OnlyWrites.setMem_ctrl (idx := CTRL_N) (v := BitVec.ofNat 64 k) (P := Ppre) (by decide) (Or.inl rfl)).trans
        (W6OnlyWrites.of_mem_eq (t := s2) (P := Ppre) (mem_setPC _ _))).trans
          (((W6OnlyWrites.setMem_ctrl (idx := CTRL_HEAP) (v := BitVec.ofNat 64 heap) (P := Ppre) (by decide) (Or.inr (Or.inl rfl))).trans
            (W6OnlyWrites.of_mem_eq (t := s3) (P := Ppre) (mem_setPC _ _))).trans
              ((W6OnlyWrites.setMem_ctrl (idx := CTRL_SP) (v := 0#64) (P := Ppre) (by decide) (Or.inr (Or.inr rfl))).trans
                (W6OnlyWrites.of_mem_eq (t := t) (P := Ppre) (by simp only [t, s6, s5, s4, mem_setPC, mem_setReg_eq])))))
  refine ⟨t, (((((c0.trans c1).trans c2).trans c3).trans c4).trans c5).trans c6, rfl,
    by simp only [t, s6, s5, s4, s3, s2, s1, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28],
    by simp only [t, s6, s5, s4, s3, s2, s1, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29],
    by simp only [t, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    by simp only [t, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    hfw.realizes hreal hsp_lt,
    by simp only [t, s6, s5, s4, s3, s2, getMem_setPC, getMem_setReg]
       rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_N) (j := CTRL_SP) (by decide) (by decide) (by decide) hsp_lt),
         getMem_setPC, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_N) (j := CTRL_HEAP) (by decide) (by decide) (by decide) hsp_lt),
         getMem_setPC, MachineState.getMem_setMem_eq],
    by simp only [t, s6, s5, s4, s3, getMem_setPC, getMem_setReg]
       rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_HEAP) (j := CTRL_SP) (by decide) (by decide) (by decide) hsp_lt),
         getMem_setPC, MachineState.getMem_setMem_eq],
    by simp only [t, s6, s5, s4, getMem_setPC, getMem_setReg, MachineState.getMem_setMem_eq],
    fun sl hsl => hfw.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt⟩

private theorem checkCeLt2p64 :
    (List.range' 1 180).all (fun r => decide (cePackedTable.getD r 0 < 2 ^ 64)) = true := by decide

private theorem cePackedTable_lt_2p64 {r : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 180) :
    cePackedTable.getD r 0 < 2 ^ 64 := by
  have hmem : r ∈ List.range' 1 180 := by rw [List.mem_range']; exact ⟨r - 1, by omega, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp checkCeLt2p64 r hmem)

private theorem bv_shl11_or {a c : Nat} (ha : a < 2 ^ 53) (hc : c < 2048) :
    (BitVec.ofNat 64 a <<< (11 : Nat)) ||| BitVec.ofNat 64 c = BitVec.ofNat 64 (a * 2048 + c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hbit : (a * 2048 + c).testBit i = if i < 11 then c.testBit i else a.testBit (i - 11) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hlt11 : i < 11
    · rw [if_pos hlt11]
      have h2 : 2048 = 2 ^ i * 2 ^ (11 - i) := by
        rw [← Nat.pow_add, show i + (11 - i) = 11 by omega]
      have hdiv : (a * 2048 + c) / 2 ^ i = a * 2 ^ (11 - i) + c / 2 ^ i := by
        rw [h2, show a * (2 ^ i * 2 ^ (11 - i)) = 2 ^ i * (a * 2 ^ (11 - i)) by ring,
          Nat.mul_add_div (Nat.two_pow_pos i)]
      have heven : 2 ∣ a * 2 ^ (11 - i) := by
        have h1 : 11 - i = (10 - i) + 1 := by omega
        rw [h1, Nat.pow_succ]; exact ⟨a * 2 ^ (10 - i), by ring⟩
      obtain ⟨q, hq⟩ := heven
      rw [hdiv, hq, Nat.mul_add_mod]
    · rw [if_neg hlt11]
      have h2 : 2 ^ i = 2048 * 2 ^ (i - 11) := by
        rw [show (2048 : Nat) = 2 ^ 11 by rfl, ← Nat.pow_add, show 11 + (i - 11) = i by omega]
      rw [h2, ← Nat.div_div_eq_div_mul, show a * 2048 = 2048 * a by ring,
        Nat.mul_add_div (by decide : 0 < 2048), Nat.div_eq_of_lt hc, Nat.add_zero]
  rw [hbit]
  by_cases hlt11 : i < 11
  · simp [hlt11]
  · have hc0 : c.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt : c < 2 ^ i := lt_of_lt_of_le (show c < 2 ^ 11 from hc) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      rw [Nat.div_eq_of_lt hlt]; decide
    simp [hlt11, show 11 ≤ i by omega, show i - 11 < 64 by omega, hc0]

private theorem li64_reconstruct {v : Nat} (hv : v < 2 ^ 64) :
    let c5 := (v >>> 55) &&& 0x7ff
    let c4 := (v >>> 44) &&& 0x7ff
    let c3 := (v >>> 33) &&& 0x7ff
    let c2 := (v >>> 22) &&& 0x7ff
    let c1 := (v >>> 11) &&& 0x7ff
    let c0 := v &&& 0x7ff
    ((((c5 * 2048 + c4) * 2048 + c3) * 2048 + c2) * 2048 + c1) * 2048 + c0 = v := by
  have hm : ∀ x : Nat, x &&& 0x7ff = x % 2048 := fun x => by
    simpa only [show (0x7ff : Nat) = 2 ^ 11 - 1 by rfl] using Nat.and_two_pow_sub_one_eq_mod x 11
  have hs : ∀ x k : Nat, x >>> k = x / 2 ^ k := fun x k => Nat.shiftRight_eq_div_pow x k
  dsimp only; simp only [hm, hs]
  have h5 : v / 2 ^ 55 < 2048 := by omega
  rw [Nat.mod_eq_of_lt h5]
  omega

/-- Execute the 12-instruction `ceStoreOne r` block (`1 ≤ r ≤ cfg.beta`), storing
`cePackedTable.getD r 0` into `w6CEAddr heap r` while preserving `x28, x29, x30, x3` and all other memory. -/
theorem w6_ceStoreOne_at {maxDim S a b p k r : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cfg.beta) (s : State)
    (hpc : s.pc = pcAt (LBL_w6_entry + 7 + (r - 1) * 12))
    (hx3 : s.getReg .x3 = w6Addr (w6Heap cfg p k a b) W6_CE_OFF) :
    let heap := w6Heap cfg p k a b
    let v := cePackedTable.getD r 0
    ∃ t,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t 12 12 ∧
      t.pc = pcAt (LBL_w6_entry + 7 + r * 12) ∧
      t.getReg .x28 = s.getReg .x28 ∧
      t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x30 = s.getReg .x30 ∧
      t.getReg .x3 = w6Addr heap W6_CE_OFF ∧
      W6OnlyWrites heap s t (fun off => off = W6_CE_OFF + r * 8) ∧
      t.getMem (w6CEAddr heap r) = BitVec.ofNat 64 v := by
  intro heap v
  let regs := some (w6ExtRegs cfg p k S a b)
  let base := LBL_w6_entry + 7 + (r - 1) * 12
  have hβ160 : cfg.beta ≤ 180 := hs.cfg_valid.2.2.2.2.2.2.1
  have hv_lt : v < 2 ^ 64 := cePackedTable_lt_2p64 hr1 (by omega)
  have hbase_lt : base + 12 < 2 ^ 40 := by unfold base LBL_w6_entry; omega
  have hchk_lt : ∀ x : Nat, x &&& 0x7ff < 2048 := fun x => by
    rw [show (0x7ff : Nat) = 2 ^ 11 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  let c5 := (v >>> 55) &&& 0x7ff
  let c4 := (v >>> 44) &&& 0x7ff
  let c3 := (v >>> 33) &&& 0x7ff
  let c2 := (v >>> 22) &&& 0x7ff
  let c1 := (v >>> 11) &&& 0x7ff
  let c0 := v &&& 0x7ff
  have hc5_lt : c5 < 512 := by
    have h1 : v >>> 55 < 512 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have h2 : c5 = (v >>> 55) % 2048 := by
      simpa only [show (0x7ff : Nat) = 2 ^ 11 - 1 by rfl] using Nat.and_two_pow_sub_one_eq_mod (v >>> 55) 11
    omega
  have hc4_lt : c4 < 2048 := hchk_lt _
  have hc3_lt : c3 < 2048 := hchk_lt _
  have hc2_lt : c2 < 2048 := hchk_lt _
  have hc1_lt : c1 < 2048 := hchk_lt _
  have hc0_lt : c0 < 2048 := hchk_lt _
  let a5 := c5
  let a4 := a5 * 2048 + c4
  let a3 := a4 * 2048 + c3
  let a2 := a3 * 2048 + c2
  let a1 := a2 * 2048 + c1
  let a0 := a1 * 2048 + c0
  have ha0_eq : a0 = v := li64_reconstruct hv_lt
  have hstep_shl_ori : ∀ (j : Nat) (hj : j + 1 < 11) (acc ch : Nat) (hacc : acc < 2 ^ 53) (hch : ch < 2048) (u : State),
      u.pc = pcAt (base + j) → u.getReg .x4 = BitVec.ofNat 64 acc →
      ((w6Image cfg).code[base + j]?).bind decodeInstruction = some (.base (.SLLI .x4 .x4 (BitVec.ofNat 6 11))) →
      ((w6Image cfg).code[base + j + 1]?).bind decodeInstruction = some (.base (.ORI .x4 .x4 (BitVec.ofNat 12 ch))) →
      Cps (w6Image cfg) regs u ((u.setReg .x4 (BitVec.ofNat 64 (acc * 2048 + ch))).setPC (pcAt (base + j + 2))) 2 2 := by
    intro j hj acc ch hacc hch u hupc hux4 hcs hco
    have cA := w6_step_slli (regions := regs) (by omega) .x4 .x4 (BitVec.ofNat 6 11) hcs u hupc
      (val := BitVec.ofNat 64 acc <<< (11 : Nat)) (by rw [hux4]; rfl)
    have cB := w6_step_ori (regions := regs) (by omega) .x4 .x4 (BitVec.ofNat 12 ch)
      (by simpa only [Nat.add_assoc] using hco)
      ((u.setReg .x4 (BitVec.ofNat 64 acc <<< (11 : Nat))).setPC (pcAt (base + j + 1))) rfl
      (val := BitVec.ofNat 64 (acc * 2048 + ch))
      (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), signExtend12_ofNat_small hch]
          exact bv_shl11_or hacc hch)
    exact cps_finish (cA.trans cB) (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]) rfl rfl
  -- Step 0: ADDI x4, x0, c5
  have cS0 := w6_step_addi (regions := regs) (by omega) .x4 .x0 (BitVec.ofNat 12 c5)
    (w6_code_ceStore_op cfg r 0 hr1 hr2 (by decide) base (by unfold base; omega) _ rfl) s hpc
    (val := BitVec.ofNat 64 a5) (by rw [getReg_x0, BitVec.zero_add, signExtend12_ofNat_small (by omega)])
  let u1 := (s.setReg .x4 (BitVec.ofNat 64 a5)).setPC (pcAt (base + 1))
  have cS1 := hstep_shl_ori 1 (by decide) a5 c4 (by omega) hc4_lt u1 rfl
    (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    (w6_code_ceStore_op cfg r 1 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl)
    (w6_code_ceStore_op cfg r 2 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl)
  let u3 := (u1.setReg .x4 (BitVec.ofNat 64 a4)).setPC (pcAt (base + 3))
  have cS2 := hstep_shl_ori 3 (by decide) a4 c3 (by omega) hc3_lt u3 rfl
    (by simp only [u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    (w6_code_ceStore_op cfg r 3 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl)
    (w6_code_ceStore_op cfg r 4 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl)
  let u5 := (u3.setReg .x4 (BitVec.ofNat 64 a3)).setPC (pcAt (base + 5))
  have cS3 := hstep_shl_ori 5 (by decide) a3 c2 (by omega) hc2_lt u5 rfl
    (by simp only [u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    (w6_code_ceStore_op cfg r 5 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl)
    (w6_code_ceStore_op cfg r 6 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl)
  let u7 := (u5.setReg .x4 (BitVec.ofNat 64 a2)).setPC (pcAt (base + 7))
  have cS4 := hstep_shl_ori 7 (by decide) a2 c1 (by omega) hc1_lt u7 rfl
    (by simp only [u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    (w6_code_ceStore_op cfg r 7 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl)
    (w6_code_ceStore_op cfg r 8 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl)
  let u9 := (u7.setReg .x4 (BitVec.ofNat 64 a1)).setPC (pcAt (base + 9))
  have cS5 := hstep_shl_ori 9 (by decide) a1 c0 (by omega) hc0_lt u9 rfl
    (by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    (w6_code_ceStore_op cfg r 9 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl)
    (w6_code_ceStore_op cfg r 10 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl)
  let u11 := (u9.setReg .x4 (BitVec.ofNat 64 a0)).setPC (pcAt (base + 11))
  -- Step 11: SD x3, x4, r * 8
  have hoff_ok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_CE_OFF + r * 8) % 8 = 0 := by
    have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega
  have haddr_ce : w6Addr heap W6_CE_OFF + signExtend12 (BitVec.ofNat 12 (r * 8)) = w6CEAddr heap r := by
    rw [signExtend12_ofNat_small (by omega)]
    unfold w6CEAddr w6Addr; rw [← BitVec.ofNat_add]; congr 1; omega
  have cSd := w6_step_sd (regions := regs) (by omega) .x3 .x4 (BitVec.ofNat 12 (r * 8))
    (w6_code_ceStore_op cfg r 11 hr1 hr2 (by decide) _ (by unfold base; omega) _ rfl) u11 rfl
    (addr := w6CEAddr heap r) (val := BitVec.ofNat 64 v)
    (by simp only [u11, u9, u7, u5, u3, u1, heap, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx3]; exact haddr_ce)
    (hs.w6_rw hkp hp hoff_ok.1 hoff_ok.2)
    (by simp only [u11, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ha0_eq])
  let t := (u11.setMem (w6CEAddr heap r) (BitVec.ofNat 64 v)).setPC (pcAt (base + 11 + 1))
  have hpc_eq : base + 11 + 1 = LBL_w6_entry + 7 + r * 12 := by unfold base; omega
  have hfw : W6OnlyWrites heap s t (fun off => off = W6_CE_OFF + r * 8) :=
    (W6OnlyWrites.of_mem_eq (t := u11) (P := fun off => off = W6_CE_OFF + r * 8)
      (by simp only [u11, u9, u7, u5, u3, u1, mem_setPC, mem_setReg_eq])).trans
      ((W6OnlyWrites.setMem_w6 (P := fun off => off = W6_CE_OFF + r * 8) hoff_ok.1 hoff_ok.2 rfl).trans
        (W6OnlyWrites.of_mem_eq (t := t) (P := fun off => off = W6_CE_OFF + r * 8) (mem_setPC _ _)))
  refine ⟨t, (((((cS0.trans cS1).trans cS2).trans cS3).trans cS4).trans cS5).trans cSd,
    by dsimp only [t]; rw [← hpc_eq]; rfl,
    by simp only [t, u11, u9, u7, u5, u3, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    by simp only [t, u11, u9, u7, u5, u3, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    by simp only [t, u11, u9, u7, u5, u3, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    by simp only [t, u11, u9, u7, u5, u3, u1, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx3],
    hfw, by simp only [t, getMem_setPC, MachineState.getMem_setMem_eq]⟩

/-- Execute the entire `ceStoreAll cfg.beta` (`12 * cfg.beta` instrs), populating `W6CEValid u heap cfg.beta`! -/
theorem w6_ceStoreAll_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State)
    (hpc : s.pc = pcAt (LBL_w6_entry + 7))
    (hx3 : s.getReg .x3 = w6Addr (w6Heap cfg p k a b) W6_CE_OFF) :
    let heap := w6Heap cfg p k a b
    ∃ t,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t (12 * cfg.beta) (12 * cfg.beta) ∧
      t.pc = pcAt (LBL_w6_entry + 7 + 12 * cfg.beta) ∧
      t.getReg .x28 = s.getReg .x28 ∧
      t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites heap s t (fun off => W6_CE_OFF ≤ off ∧ off < W6_B_OFF) ∧
      W6CEValid t heap cfg.beta := by
  intro heap
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hβ160 : cfg.beta ≤ 180 := hs.cfg_valid.2.2.2.2.2.2.1
  suffices h : ∀ m ≤ cfg.beta,
      ∃ t,
        Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t (12 * m) (12 * m) ∧
        t.pc = pcAt (LBL_w6_entry + 7 + m * 12) ∧
        t.getReg .x28 = s.getReg .x28 ∧
        t.getReg .x29 = s.getReg .x29 ∧
        t.getReg .x30 = s.getReg .x30 ∧
        t.getReg .x3 = w6Addr heap W6_CE_OFF ∧
        W6OnlyWrites heap s t (fun off => W6_CE_OFF ≤ off ∧ off < W6_B_OFF) ∧
        W6CEValid t heap m by
    obtain ⟨t, c, ht_pc, ht_28, ht_29, ht_30, _, hfw, hce⟩ := h cfg.beta le_rfl
    exact ⟨t, c, by simpa only [Nat.mul_comm] using ht_pc, ht_28, ht_29, ht_30, hfw, hce⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨s, fun extra => by simp [Nat.zero_add, Execution.charge],
      by simpa only [Nat.zero_mul, Nat.add_zero] using hpc, rfl, rfl, rfl, hx3,
      W6OnlyWrites.of_mem_eq rfl, fun r hr1 hr2 => by omega⟩
  | succ m' ih =>
    obtain ⟨u, cu, hu_pc, hu_28, hu_29, hu_30, hu_3, hfw_u, hce_u⟩ := ih (by omega)
    obtain ⟨t, ct, ht_pc, ht_28, ht_29, ht_30, ht_3, hfw_t, hce_m⟩ :=
      w6_ceStoreOne_at (r := m' + 1) hs hkp hp (by omega) hm u (by simpa only [Nat.add_sub_cancel] using hu_pc) hu_3
    have hce_t : W6CEValid t heap (m' + 1) := by
      intro r hr1 hr2
      by_cases heq : r = m' + 1
      · subst heq; exact hce_m
      · have hne : W6_CE_OFF + r * 8 ≠ W6_CE_OFF + (m' + 1) * 8 := by omega
        have hok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_CE_OFF + r * 8) % 8 = 0 := by
          have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega
        exact (hfw_t.read_w6 hok.1 hok.2 hne hsp_lt).trans (hce_u r hr1 (by omega))
    have hfw_t' : W6OnlyWrites heap u t (fun off => W6_CE_OFF ≤ off ∧ off < W6_B_OFF) :=
      hfw_t.mono fun off hoff => by
        subst hoff; have : W6_CE_OFF = 9480 := rfl; have : W6_B_OFF = 10928 := rfl; omega
    refine ⟨t, cps_finish (cu.trans ct) rfl (by omega) (by omega), ht_pc,
      ht_28.trans hu_28, ht_29.trans hu_29, ht_30.trans hu_30, ht_3, hfw_u.trans hfw_t', hce_t⟩


end HermiteSVP.W6.Entry
