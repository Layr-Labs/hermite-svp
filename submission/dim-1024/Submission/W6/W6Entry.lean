import Submission.W6.W6Coroutine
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
open HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB HermiteSVP.W6.Coroutine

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
    (hbeta : beta ≤ 164) (htours : tours ≤ 200)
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
  apply w6_code_w6Entry_at cfg (LBL_w6_entry + j) j rfl (by rw [blkW6Entry_length]; omega)
  unfold blkW6Entry
  have hl : w6EntryPre.length = 7 := rfl
  simp only [List.append_assoc]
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
  apply w6_code_w6Entry_at cfg (LBL_w6_entry + 7 + (r - 1) * 12 + j) (7 + (r - 1) * 12 + j)
    (by omega) (by rw [blkW6Entry_length]; omega)
  unfold blkW6Entry
  have hl1 : w6EntryPre.length = 7 := rfl
  have hl2 : (ceStoreAll cfg.beta).length = 12 * cfg.beta := ceStoreAll_length cfg.beta
  rw [List.getElem_append_left (by rw [List.length_append, hl1, hl2]; omega)]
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

private theorem w6_code_entryLoop_at (cfg : W6Config) (j : Nat) (hj : j < 29) (op : Instr)
    (hop : (w6EntryLoop cfg)[j]'(by rw [w6EntryLoop_length]; exact hj) = op) :
    ((w6Image cfg).code[LBL_w6_entry + 7 + 12 * cfg.beta + j]?).bind decodeInstruction = some (.base op) := by
  subst hop
  apply w6_code_w6Entry_at cfg (LBL_w6_entry + 7 + 12 * cfg.beta + j) (7 + 12 * cfg.beta + j)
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
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 k)
    (hreal : Realizes s (w6Heap p k a b) vals) :
    let heap := w6Heap p k a b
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
    (hx3 : s.getReg .x3 = w6Addr (w6Heap p k a b) W6_CE_OFF) :
    let heap := w6Heap p k a b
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
    (hx3 : s.getReg .x3 = w6Addr (w6Heap p k a b) W6_CE_OFF) :
    let heap := w6Heap p k a b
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

/-! ## Section 2: `w6_entry_pos_loop_at` & `w6_entry_loop_at` (`oneBlock = false`) -/

private theorem w6_entry_pos_skip_one_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hk1 : k = 1) (hnotOne : ¬ (cfg.tours = 1 ∧ cfg.beta = cfg.maxDim))
    (s : State)
    (hpc : s.pc = pcAt (LBL_w6_entry + 7 + 12 * cfg.beta + 5))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 k)
    (hctrlI : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_OUTER_I) = 0#64) :
    let heap := w6Heap p k a b
    let baseIdx := LBL_w6_entry + 7 + 12 * cfg.beta
    ∃ t,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t 4 4 ∧
      t.pc = pcAt (baseIdx + 23) ∧
      t.mem = s.mem ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x30 = s.getReg .x30 := by
  intro heap baseIdx
  let regs := some (w6ExtRegs cfg p k S a b)
  have hβ160 : cfg.beta ≤ 180 := hs.cfg_valid.2.2.2.2.2.2.1
  have hbase_lt : baseIdx + 29 < 2 ^ 40 := by unfold baseIdx LBL_w6_entry; omega
  have honeF : decide (cfg.tours == 1 && cfg.beta == cfg.maxDim) = false := by
    apply decide_eq_false; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hnotOne h
  have c5 := w6_step_ld (regions := regs) (by omega) .x2 .x28 (BitVec.ofNat 12 32)
    (w6_code_entryLoop_at cfg 5 (by decide) _ rfl) s hpc
    (addr := w6CtrlAddr heap CTRL_OUTER_I) (val := 0#64)
    (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_OUTER_I (by decide))
    (hs.w6_rw hkp hp (off := CTRL_OUTER_I * 8) (by decide) (by decide)) hctrlI
  let u1 := (s.setReg .x2 0#64).setPC (pcAt (baseIdx + 6))
  have c6 := w6_step_ld (regions := regs) (by omega) .x3 .x28 (BitVec.ofNat 12 48)
    (w6_code_entryLoop_at cfg 6 (by decide) _ rfl) u1 rfl
    (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 k)
    (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
    (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide))
    (by simp only [u1, heap, getMem_setPC, getMem_setReg, hctrlN])
  let u2 := (u1.setReg .x3 (BitVec.ofNat 64 k)).setPC (pcAt (baseIdx + 7))
  have hc7 : ((w6Image cfg).code[baseIdx + 7]?).bind decodeInstruction =
      some (.base (.ADDI .x4 .x3 (BitVec.ofInt 12 (-1)))) :=
    w6_code_entryLoop_at cfg 7 (by decide) _ (by unfold w6EntryLoop; dsimp only; rw [honeF]; rfl)
  have c7 := w6_step_addi (regions := regs) (by omega) .x4 .x3 (BitVec.ofInt 12 (-1)) hc7 u2 rfl
    (val := 0#64) (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hk1]; decide)
  let u3 := (u2.setReg .x4 0#64).setPC (pcAt (baseIdx + 8))
  have c8 := w6_step_bge_ge (regions := regs) (target := baseIdx + 23) (by omega) .x2 .x4 (BitVec.ofInt 13 60)
    (w6_code_entryLoop_at cfg 8 (by decide) _ rfl) u3 rfl
    (by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; decide)
    (by simpa only [show baseIdx + 8 + 15 = baseIdx + 23 by omega, show ((15 : Nat) : Int) * 4 = 60 from rfl] using pcAt_add_branch (idx := baseIdx + 8) (d := 15) (by decide))
  refine ⟨u3.setPC (pcAt (baseIdx + 23)), ((c5.trans c6).trans c7).trans c8, rfl,
    by simp only [u3, u2, u1, mem_setPC, mem_setReg_eq],
    by simp only [u3, u2, u1, heap, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28],
    by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]⟩

/-- One complete outer BKZ tour (`baseIdx + 5 .. baseIdx + 22 → baseIdx + 23`, `i = 0 .. k - 2`)
for `2 ≤ k ≤ maxDim`, `oneBlock = false`. Proves the exact Gauss–Seidel transition via `gsTourFast180_sound`! -/
theorem w6_entry_pos_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 52) (hb1 : cfg.b1 = 96) (hb2 : cfg.b2 = 125) (htIn : cfg.tInner = 25)
    (hbeta155 : cfg.beta ≤ 164) (hnotOne : ¬ (cfg.tours = 1 ∧ cfg.beta = cfg.maxDim))
    (hk2 : 2 ≤ k)
    (S_cur : List Nat) (hS_len : S_cur.length = k + 1)
    (stStart : Core.State k k) (valsStart : Heap) (sStart : State)
    (hpc : sStart.pc = pcAt (LBL_w6_entry + 7 + 12 * cfg.beta + 5))
    (hx28 : sStart.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : sStart.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hx30 : sStart.getReg .x30 = BitVec.ofNat 64 k)
    (hslot2 : sStart.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 k)
    (hctrlN : sStart.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 k)
    (hctrlSP : sStart.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = 0#64)
    (hctrlI0 : sStart.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_OUTER_I) = 0#64)
    (hreal : Realizes sStart (w6Heap p k a b) valsStart)
    (hview : Controller64.NativeView (project valsStart) stStart)
    (hbdry : TargetBounds.Boundary stStart)
    (hlll : Hex.isLLLReduced stStart.b (99 / 100) (1 / 2))
    (hconst : CellLovasz64.Constants valsStart)
    (hce : W6CEValid sStart (w6Heap p k a b) cfg.beta)
    (hpot0 : ∀ r ≤ k, blockPot stStart 0 k (by omega) r ≤ (S_cur.getD r 0 : ℝ) / (D24 : ℝ)) :
    let heap := w6Heap p k a b
    let baseIdx := LBL_w6_entry + 7 + 12 * cfg.beta
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) sStart t stp cy ∧
      t.pc = pcAt (baseIdx + 23) ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      Hex.isLLLReduced stOut.b (99 / 100) (1 / 2) ∧
      CellLovasz64.Constants valsOut ∧
      Hex.GramSchmidt.Int.gramDet stOut.b k le_rfl = Hex.GramSchmidt.Int.gramDet stStart.b k le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice stStart.b v) ∧
      (∀ r ≤ k, blockPot stOut 0 k (by omega) r ≤
        ((gsTourFastAux180 k cfg.beta (k - 1) 0 0 (S_cur.drop cfg.beta) [0]).getD r 0 : ℝ) / (D24 : ℝ)) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 ∧
      t.getMem (w6CtrlAddr heap CTRL_OUTER_T) = sStart.getMem (w6CtrlAddr heap CTRL_OUTER_T) ∧
      t.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 k ∧
      W6CEValid t heap cfg.beta ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = sStart.getMem (slotAddress heap slot)) ∧
      stp ≤ w6OneTourCycles k cfg.beta + 10 ∧
      cy ≤ w6OneTourCycles k cfg.beta + 10 := by
  intro heap baseIdx
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp_lt := hf.2.2.2.1
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hβ2 : 2 ≤ cfg.beta := by have := hs.cfg_valid; unfold W6Config.valid at this; omega
  have hβ160 : cfg.beta ≤ 180 := by omega
  have hbase_lt : baseIdx + 29 < 2 ^ 40 := by unfold baseIdx LBL_w6_entry; omega
  have honeF : decide (cfg.tours == 1 && cfg.beta == cfg.maxDim) = false := by
    apply decide_eq_false; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hnotOne h
  let gStart : Nat → ℝ := fun r => blockPot stStart 0 k (by omega) r
  have hgStart_s : gStart k = 0 := blockPot_s (by omega) (by omega)
  -- Induction on remaining positions `rem = (k - 1) - i`!
  have hloop : ∀ (rem i : Nat) (hsum : i + rem = k - 1)
      (stC : Core.State k k) (valsC : Heap) (sC : State) (g' : Nat → ℝ),
      sC.pc = pcAt (baseIdx + 5) →
      sC.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) →
      sC.getReg .x29 = BitVec.ofNat 64 heap →
      sC.getReg .x30 = BitVec.ofNat 64 k →
      sC.getMem (slotAddress heap 2) = BitVec.ofNat 64 k →
      sC.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 k →
      sC.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 →
      sC.getMem (w6CtrlAddr heap CTRL_OUTER_I) = BitVec.ofNat 64 i →
      Realizes sC heap valsC →
      Controller64.NativeView (project valsC) stC →
      TargetBounds.Boundary stC →
      Hex.isLLLReduced stC.b (99 / 100) (1 / 2) →
      CellLovasz64.Constants valsC →
      W6CEValid sC heap cfg.beta →
      g' 0 = 0 → g' k = 0 →
      (∀ r ≤ i, blockPot stC 0 k (by omega) r ≤ g' r) →
      (∀ j < i,
        let L := min cfg.beta (k - j)
        g' (j + 1) ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' j + (1 : ℝ) / (L : ℝ) * gStart (j + L) +
          ((lnGbCENat180 L + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) →
      (∀ r, min (i + cfg.beta) k ≤ r → r ≤ k → blockPot stC 0 k (by omega) r ≤ gStart r) →
      let remSum := ((List.range' i rem).map fun u => w6C_TOP (min cfg.beta (k - u)) + W6_C_HEXLLL + W6_C_OVERHEAD).sum
      ∃ t stp cy valsOut stOut,
        Cps (w6Image cfg) regs sC t stp cy ∧
        t.pc = pcAt (baseIdx + 23) ∧
        t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        t.getReg .x29 = BitVec.ofNat 64 heap ∧
        t.getReg .x30 = BitVec.ofNat 64 k ∧
        Realizes t heap valsOut ∧
        Controller64.NativeView (project valsOut) stOut ∧
        TargetBounds.Boundary stOut ∧
        Hex.isLLLReduced stOut.b (99 / 100) (1 / 2) ∧
        CellLovasz64.Constants valsOut ∧
        Hex.GramSchmidt.Int.gramDet stOut.b k le_rfl = Hex.GramSchmidt.Int.gramDet stC.b k le_rfl ∧
        (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice stC.b v) ∧
        (∀ r ≤ k, blockPot stOut 0 k (by omega) r ≤
          ((gsTourFastAux180 k cfg.beta (k - 1) 0 0 (S_cur.drop cfg.beta) [0]).getD r 0 : ℝ) / (D24 : ℝ)) ∧
        t.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 ∧
        t.getMem (w6CtrlAddr heap CTRL_OUTER_T) = sC.getMem (w6CtrlAddr heap CTRL_OUTER_T) ∧
        t.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 k ∧
        W6CEValid t heap cfg.beta ∧
        (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = sC.getMem (slotAddress heap slot)) ∧
        stp ≤ remSum + 10 ∧
        cy ≤ remSum + 10 := by
    intro rem
    induction rem with
    | zero =>
      intro i hsum stC valsC sC g' hpcC h28C h29C h30C hs2C hNC hSPC hIC hrlC hvwC hbdC hlllC hcoC hceC
        hg0 hgk hpref hsteps _
      have hi_eq : i = k - 1 := by omega
      -- 4 exit instrs (`baseIdx + 5 .. baseIdx + 8` -> `baseIdx + 23`)
      have c5 := w6_step_ld (regions := regs) (by omega) .x2 .x28 (BitVec.ofNat 12 32)
        (w6_code_entryLoop_at cfg 5 (by decide) _ rfl) sC hpcC
        (addr := w6CtrlAddr heap CTRL_OUTER_I) (val := BitVec.ofNat 64 i)
        (by rw [h28C]; exact w6_ctrl_addr_eq heap CTRL_OUTER_I (by decide))
        (hs.w6_rw hkp hp (off := CTRL_OUTER_I * 8) (by decide) (by decide)) hIC
      let u1 := (sC.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt (baseIdx + 6))
      have c6 := w6_step_ld (regions := regs) (by omega) .x3 .x28 (BitVec.ofNat 12 48)
        (w6_code_entryLoop_at cfg 6 (by decide) _ rfl) u1 rfl
        (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 k)
        (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h28C]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
        (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp only [u1, getMem_setPC, getMem_setReg, hNC])
      let u2 := (u1.setReg .x3 (BitVec.ofNat 64 k)).setPC (pcAt (baseIdx + 7))
      have hc7 : ((w6Image cfg).code[baseIdx + 7]?).bind decodeInstruction =
          some (.base (.ADDI .x4 .x3 (BitVec.ofInt 12 (-1)))) :=
        w6_code_entryLoop_at cfg 7 (by decide) _ (by unfold w6EntryLoop; dsimp only; rw [honeF]; rfl)
      have c7 := w6_step_addi (regions := regs) (by omega) .x4 .x3 (BitVec.ofInt 12 (-1)) hc7 u2 rfl
        (val := BitVec.ofNat 64 (k - 1))
        (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ofNat_add_neg1 (by omega) (by omega))
      let u3 := (u2.setReg .x4 (BitVec.ofNat 64 (k - 1))).setPC (pcAt (baseIdx + 8))
      have c8 := w6_step_bge_ge (regions := regs) (target := baseIdx + 23) (by omega) .x2 .x4 (BitVec.ofInt 13 60)
        (w6_code_entryLoop_at cfg 8 (by decide) _ rfl) u3 rfl
        (by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hi_eq, BitVec.slt]; exact decide_eq_false (lt_irrefl _))
        (by simpa only [show baseIdx + 8 + 15 = baseIdx + 23 by omega, show ((15 : Nat) : Int) * 4 = 60 from rfl] using pcAt_add_branch (idx := baseIdx + 8) (d := 15) (by decide))
      have hsound := gsTourFast180_sound hk2 hβ2 hS_len hpot0 hg0 hgk (by rw [← hi_eq]; exact hsteps) hgStart_s
      have hpotFin : ∀ r ≤ k, blockPot stC 0 k (by omega) r ≤
          ((gsTourFastAux180 k cfg.beta (k - 1) 0 0 (S_cur.drop cfg.beta) [0]).getD r 0 : ℝ) / (D24 : ℝ) := by
        intro r hr
        by_cases hrk : r = k
        · subst hrk; rw [blockPot_s (by omega) (by omega)]; positivity
        · exact (hpref r (by omega)).trans (hsound r hr)
      have hmem : (u3.setPC (pcAt (baseIdx + 23))).mem = sC.mem := by simp only [u3, u2, u1, mem_setPC, mem_setReg_eq]
      refine ⟨u3.setPC (pcAt (baseIdx + 23)), 4, 4, valsC, stC, ((c5.trans c6).trans c7).trans c8, rfl,
        by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h28C],
        by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h29C],
        by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h30C],
        realizes_of_memory hrlC hmem, hvwC, hbdC, hlllC, hcoC, rfl, fun _ => Iff.rfl, hpotFin,
        by rw [read_memory hmem]; exact hSPC,
        by rw [read_memory hmem],
        by rw [read_memory hmem]; exact hNC,
        fun r hr1 hr2 => by rw [read_memory hmem]; exact hceC r hr1 hr2,
        fun sl _ => read_memory hmem _, by simp, by simp⟩
    | succ rem' ih =>
      intro i hsum stC valsC sC g' hpcC h28C h29C h30C hs2C hNC hSPC hIC hrlC hvwC hbdC hlllC hcoC hceC
        hg0 hgk hpref hsteps htail
      have hilt : i < k - 1 := by omega
      let L := min cfg.beta (k - i)
      have hL2 : 2 ≤ L := by dsimp only [L]; omega
      have hL155 : L ≤ 164 := by dsimp only [L]; omega
      have hLβ : L ≤ cfg.beta := Nat.min_le_left _ _
      have hiL : i + L ≤ k := by dsimp only [L]; omega
      -- `baseIdx + 5 .. baseIdx + 10`: load `i`, `k`, check `i < k - 1`, compute `k - i` and `cfg.beta`
      have c5 := w6_step_ld (regions := regs) (by omega) .x2 .x28 (BitVec.ofNat 12 32)
        (w6_code_entryLoop_at cfg 5 (by decide) _ rfl) sC hpcC
        (addr := w6CtrlAddr heap CTRL_OUTER_I) (val := BitVec.ofNat 64 i)
        (by rw [h28C]; exact w6_ctrl_addr_eq heap CTRL_OUTER_I (by decide))
        (hs.w6_rw hkp hp (off := CTRL_OUTER_I * 8) (by decide) (by decide)) hIC
      let u1 := (sC.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt (baseIdx + 6))
      have c6 := w6_step_ld (regions := regs) (by omega) .x3 .x28 (BitVec.ofNat 12 48)
        (w6_code_entryLoop_at cfg 6 (by decide) _ rfl) u1 rfl
        (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 k)
        (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h28C]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
        (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp only [u1, getMem_setPC, getMem_setReg, hNC])
      let u2 := (u1.setReg .x3 (BitVec.ofNat 64 k)).setPC (pcAt (baseIdx + 7))
      have hc7 : ((w6Image cfg).code[baseIdx + 7]?).bind decodeInstruction =
          some (.base (.ADDI .x4 .x3 (BitVec.ofInt 12 (-1)))) :=
        w6_code_entryLoop_at cfg 7 (by decide) _ (by unfold w6EntryLoop; dsimp only; rw [honeF]; rfl)
      have c7 := w6_step_addi (regions := regs) (by omega) .x4 .x3 (BitVec.ofInt 12 (-1)) hc7 u2 rfl
        (val := BitVec.ofNat 64 (k - 1))
        (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ofNat_add_neg1 (by omega) (by omega))
      let u3 := (u2.setReg .x4 (BitVec.ofNat 64 (k - 1))).setPC (pcAt (baseIdx + 8))
      have c8 := w6_step_bge_lt (regions := regs) (by omega) .x2 .x4 (BitVec.ofInt 13 60)
        (w6_code_entryLoop_at cfg 8 (by decide) _ rfl) u3 rfl
        (by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte,
              ca_slt_small (a := i) (b := k - 1) (by omega) (by omega)]; exact decide_eq_true hilt)
      let u4 := u3.setPC (pcAt (baseIdx + 9))
      have c9 := w6_step_sub (regions := regs) (by omega) .x5 .x3 .x2
        (w6_code_entryLoop_at cfg 9 (by decide) _ rfl) u4 rfl (val := BitVec.ofNat 64 (k - i))
        (by simp only [u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k - i < 2 ^ 64)]
            have : 2 ^ 64 - i + k = (k - i) + 2 ^ 64 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      let u5 := (u4.setReg .x5 (BitVec.ofNat 64 (k - i))).setPC (pcAt (baseIdx + 10))
      have c10 := w6_step_addi (regions := regs) (by omega) .x6 .x0 (BitVec.ofNat 12 cfg.beta)
        (w6_code_entryLoop_at cfg 10 (by decide) _ rfl) u5 rfl (val := BitVec.ofNat 64 cfg.beta)
        (by rw [getReg_x0, BitVec.zero_add, signExtend12_ofNat_small (by omega)])
      let u6 := (u5.setReg .x6 (BitVec.ofNat 64 cfg.beta)).setPC (pcAt (baseIdx + 11))
      -- `baseIdx + 11..12`: `x5 := min cfg.beta (k - i) = L`
      have hmin : ∃ u7 stM cyM, Cps (w6Image cfg) regs u6 u7 stM cyM ∧
          u7.pc = pcAt (baseIdx + 13) ∧ u7.mem = sC.mem ∧
          u7.getReg .x2 = BitVec.ofNat 64 i ∧ u7.getReg .x5 = BitVec.ofNat 64 L ∧
          u7.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
          u7.getReg .x29 = BitVec.ofNat 64 heap ∧ u7.getReg .x30 = BitVec.ofNat 64 k ∧
          stM ≤ 2 ∧ cyM ≤ 2 := by
        by_cases hlt : k - i < cfg.beta
        · have hLeq : L = k - i := by dsimp only [L]; omega
          have c11 := w6_step_blt_lt (regions := regs) (target := baseIdx + 13) (by omega) .x5 .x6 (BitVec.ofInt 13 8)
            (w6_code_entryLoop_at cfg 11 (by decide) _ rfl) u6 rfl
            (by simp only [u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte,
                  ca_slt_small (a := k - i) (b := cfg.beta) (by omega) (by omega)]; exact decide_eq_true hlt)
            (by simpa only [show baseIdx + 11 + 2 = baseIdx + 13 by omega, show ((2 : Nat) : Int) * 4 = 8 from rfl] using pcAt_add_branch (idx := baseIdx + 11) (d := 2) (by decide))
          exact ⟨u6.setPC (pcAt (baseIdx + 13)), 1, 1, c11, rfl,
            by simp only [u6, u5, u4, u3, u2, u1, mem_setPC, mem_setReg_eq],
            by simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
            by rw [hLeq]; simp only [u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
            by simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h28C],
            by simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h29C],
            by simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h30C],
            by decide, by decide⟩
        · have hLeq : L = cfg.beta := by dsimp only [L]; omega
          have c11 := w6_step_blt_ge (regions := regs) (by omega) .x5 .x6 (BitVec.ofInt 13 8)
            (w6_code_entryLoop_at cfg 11 (by decide) _ rfl) u6 rfl
            (by simp only [u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte,
                  ca_slt_small (a := k - i) (b := cfg.beta) (by omega) (by omega)]; exact decide_eq_false hlt)
          have c12 := w6_step_addi (regions := regs) (by omega) .x5 .x6 (BitVec.ofNat 12 0)
            (w6_code_entryLoop_at cfg 12 (by decide) _ rfl) (u6.setPC (pcAt (baseIdx + 12))) rfl
            (val := BitVec.ofNat 64 cfg.beta)
            (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte,
                  signExtend12_ofNat_small (by decide : 0 < 2048), BitVec.add_zero])
          exact ⟨((u6.setPC (pcAt (baseIdx + 12))).setReg .x5 (BitVec.ofNat 64 cfg.beta)).setPC (pcAt (baseIdx + 13)), 2, 2,
            c11.trans c12, rfl,
            by simp only [u6, u5, u4, u3, u2, u1, mem_setPC, mem_setReg_eq],
            by simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
            by rw [hLeq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
            by simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h28C],
            by simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h29C],
            by simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h30C],
            by decide, by decide⟩
      obtain ⟨u7, stM, cyM, cMin, hu7_pc, hu7_mem, hu7_2, hu7_5, hu7_28, hu7_29, hu7_30, hstM, hcyM⟩ := hmin
      -- `baseIdx + 13..17`: set `CTRL_CUR_POS := i`, `CTRL_CUR_S := L`, `CTRL_CUR_IS_TOP := 1`, `JAL x1, fn_solve_block`
      have c13 := w6_step_sd (regions := regs) (by omega) .x28 .x2 (BitVec.ofNat 12 64)
        (w6_code_entryLoop_at cfg 13 (by decide) _ rfl) u7 hu7_pc
        (addr := w6CtrlAddr heap CTRL_CUR_POS) (val := BitVec.ofNat 64 i)
        (by rw [hu7_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
        (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide)) hu7_2
      let u8 := (u7.setMem (w6CtrlAddr heap CTRL_CUR_POS) (BitVec.ofNat 64 i)).setPC (pcAt (baseIdx + 14))
      have c14 := w6_step_sd (regions := regs) (by omega) .x28 .x5 (BitVec.ofNat 12 72)
        (w6_code_entryLoop_at cfg 14 (by decide) _ rfl) u8 rfl
        (addr := w6CtrlAddr heap CTRL_CUR_S) (val := BitVec.ofNat 64 L)
        (by simp only [u8, getReg_setPC, getReg_setMem, hu7_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_S (by decide))
        (hs.w6_rw hkp hp (off := CTRL_CUR_S * 8) (by decide) (by decide))
        (by simp only [u8, getReg_setPC, getReg_setMem, hu7_5])
      let u9 := (u8.setMem (w6CtrlAddr heap CTRL_CUR_S) (BitVec.ofNat 64 L)).setPC (pcAt (baseIdx + 15))
      have c15 := w6_step_addi (regions := regs) (by omega) .x6 .x0 (BitVec.ofNat 12 1)
        (w6_code_entryLoop_at cfg 15 (by decide) _ rfl) u9 rfl (val := 1#64) (by rw [getReg_x0]; decide)
      let u10 := (u9.setReg .x6 1#64).setPC (pcAt (baseIdx + 16))
      have c16 := w6_step_sd (regions := regs) (by omega) .x28 .x6 (BitVec.ofNat 12 88)
        (w6_code_entryLoop_at cfg 16 (by decide) _ rfl) u10 rfl
        (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := 1#64)
        (by simp only [u10, u9, u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28]
            exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
        (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide))
        (by simp only [u10, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      let u11 := (u10.setMem (w6CtrlAddr heap CTRL_CUR_IS_TOP) 1#64).setPC (pcAt (baseIdx + 17))
      have c17 := w6_step_jal_x1 (regions := regs) (target := LBL_fn_solve_block) (by omega) _
        (w6_code_entryLoop_at cfg 17 (by decide) _ rfl) u11 rfl
        (jalTo_pc_eq (curIdx := baseIdx + 17) (targetIdx := LBL_fn_solve_block) (by unfold baseIdx LBL_w6_entry; omega) (by decide))
      let uCall := (u11.setReg .x1 (pcAt (baseIdx + 18))).setPC (pcAt LBL_fn_solve_block)
      let PW1 (off : Nat) : Prop := off = CTRL_CUR_POS * 8 ∨ off = CTRL_CUR_S * 8 ∨ off = CTRL_CUR_IS_TOP * 8
      have hfw1 : W6OnlyWrites heap sC uCall PW1 :=
        (W6OnlyWrites.of_mem_eq (t := u7) (P := PW1) hu7_mem).trans
          (((W6OnlyWrites.setMem_ctrl (idx := CTRL_CUR_POS) (v := BitVec.ofNat 64 i) (P := PW1) (by decide) (Or.inl rfl)).trans
            (W6OnlyWrites.of_mem_eq (t := u8) (P := PW1) (mem_setPC _ _))).trans
              (((W6OnlyWrites.setMem_ctrl (idx := CTRL_CUR_S) (v := BitVec.ofNat 64 L) (P := PW1) (by decide) (Or.inr (Or.inl rfl))).trans
                (W6OnlyWrites.of_mem_eq (t := u10) (P := PW1) (by simp only [u10, u9, mem_setPC, mem_setReg_eq]))).trans
                  ((W6OnlyWrites.setMem_ctrl (idx := CTRL_CUR_IS_TOP) (v := 1#64) (P := PW1) (by decide) (Or.inr (Or.inr rfl))).trans
                    (W6OnlyWrites.of_mem_eq (t := uCall) (P := PW1) (by simp only [uCall, u11, mem_setPC, mem_setReg_eq])))))
      have hfp1 : W6FramePreserved heap 0 sC uCall := by
        refine ⟨fun sl hsl => hfw1.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
          fun off h1 h2 h3 => hfw1.read_w6 h1 h2 (by
            have : W6_CE_OFF = 9480 := rfl
            rintro (rfl|rfl|rfl)
            · rcases h3 with h3 | ⟨_, h3b⟩ | ⟨h3a, _⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
                rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_POS, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE] at h; omega)
              · simp at h3b; omega
              · dsimp only [CTRL_CUR_POS] at h3a; omega
            · rcases h3 with h3 | ⟨_, h3b⟩ | ⟨h3a, _⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
                rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_S, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE] at h; omega)
              · simp at h3b; omega
              · dsimp only [CTRL_CUR_S] at h3a; omega
            · rcases h3 with h3 | ⟨_, h3b⟩ | ⟨h3a, _⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
                rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_IS_TOP, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE] at h; omega)
              · simp at h3b; omega
              · dsimp only [CTRL_CUR_IS_TOP] at h3a; omega) hsp_lt⟩
      -- Call `w6_solve_block_top_at` on `(pos = i, s_len = L)`!
      obtain ⟨vA, stA_s, cyA_s, valsA, stA, cTop, hvA_pc, hvA_28, hvA_29, hvA_30, hvA_real, hvA_view, hvA_bdry, hvA_const,
        hvA_det, hvA_lat, hvA_Dout, hvA_log, hvA_sp, hvA_fp, hstA, hcyA⟩ :=
        w6_solve_block_top_at (n := k) (pos := i) (s_len := L) hs hkp hp hb0 hb1 hb2 htIn hk1024 hL2 hL155 hiL
          stC valsC uCall (pcAt (baseIdx + 18)) rfl
          (by simp only [uCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even _)
          (by simp only [uCall, u11, u10, u9, u8, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28])
          (by simp only [uCall, u11, u10, u9, u8, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_29])
          ((hfp1.1 2 (by simp)).trans hs2C)
          ((hfp1.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hNC)
          ((hfw1.read_ctrl (idx := CTRL_SP) (by decide) (by rintro (h|h|h) <;> (dsimp only [CTRL_SP, CTRL_CUR_POS, CTRL_CUR_S, CTRL_CUR_IS_TOP] at h; omega)) hsp_lt).trans hSPC)
          (by simp only [uCall, u11, u10, u9, u8, heap, getMem_setPC, getMem_setReg]
              rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_POS) (j := CTRL_CUR_IS_TOP) (by decide) (by decide) (by decide) hsp_lt),
                getMem_setPC, getMem_setReg, getMem_setPC,
                getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_POS) (j := CTRL_CUR_S) (by decide) (by decide) (by decide) hsp_lt),
                getMem_setPC, MachineState.getMem_setMem_eq])
          (by simp only [uCall, u11, u10, u9, heap, getMem_setPC, getMem_setReg]
              rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_S) (j := CTRL_CUR_IS_TOP) (by decide) (by decide) (by decide) hsp_lt),
                getMem_setPC, getMem_setReg, getMem_setPC, MachineState.getMem_setMem_eq])
          (by simp only [uCall, u11, heap, getMem_setPC, getMem_setReg, MachineState.getMem_setMem_eq])
          (hfw1.realizes hrlC hsp_lt) hvwC hbdC hcoC (isLLLReduced_prefixSizeReduced hlllC i)
          (fun r hr1 hr2 => hfp1.ceValid hβ160 hceC r hr1 (hr2.trans hLβ))
      have hfpA : W6FramePreserved heap 0 sC vA := hfp1.trans hvA_fp
      -- `baseIdx + 18`: `JAL x1, LBL_fn_call_hexlll` + `w6_call_hexlll_at`!
      have c18 := w6_step_jal_x1 (regions := regs) (target := LBL_fn_call_hexlll) (by omega) _
        (w6_code_entryLoop_at cfg 18 (by decide) _ rfl) vA hvA_pc
        (jalTo_pc_eq (curIdx := baseIdx + 18) (targetIdx := LBL_fn_call_hexlll) (by unfold baseIdx LBL_w6_entry; omega) (by decide))
      let vH0 := (vA.setReg .x1 (pcAt (baseIdx + 19))).setPC (pcAt LBL_fn_call_hexlll)
      obtain ⟨vB, stH, cyH, valsB, stB, cHex, hvB_pc, hvB_28, hvB_29, hvB_30, hvB_real, hvB_view, hvB_bdry, hvB_lll,
        hvB_const, hvB_mono, hvB_det, hvB_lat, hvB_slots, hvB_ext, hstH, hcyH⟩ :=
        w6_call_hexlll_at hs hkp hp k valsA stA vH0 (pcAt (baseIdx + 19)) rfl
          (by simp only [vH0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even _)
          (by simp only [vH0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hvA_28])
          (by simp only [vH0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hvA_29])
          (by omega) hk1024
          (by simp only [vH0, getMem_setPC, getMem_setReg]; exact (hfpA.1 2 (by simp)).trans hs2C)
          (by simp only [vH0, getMem_setPC, getMem_setReg]; exact (hfpA.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hNC)
          (realizes_of_memory hvA_real (by simp only [vH0, mem_setPC, mem_setReg_eq])) hvA_view hvA_bdry hvA_const
      -- Frame preservation across `w6_call_hexlll_at` (only writes `CTRL_MODE, CTRL_RET_PC, CTRL_PHASE`)
      have hvB_sp : vB.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 := by
        rw [w6CtrlAddr_eq, hvB_ext (CTRL_SP * 8) (by decide) (by decide) (by intro c hc; simp at hc; rcases hc with rfl|rfl|rfl <;> decide)]
        simp only [vH0, getMem_setPC, getMem_setReg, ← w6CtrlAddr_eq, hvA_sp]
      have hvB_ce : W6CEValid vB heap cfg.beta := by
        intro r hr1 hr2
        have hok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_CE_OFF + r * 8) % 8 = 0 := by
          have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega
        have hnc : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_PHASE] : List Nat), W6_CE_OFF + r * 8 ≠ c * 8 := by
          intro c hc; simp at hc; have : W6_CE_OFF = 9480 := rfl
          rcases hc with rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_PHASE]; omega)
        exact (hvB_ext _ hok.1 hok.2 hnc).trans (by simp only [vH0, getMem_setPC, getMem_setReg]; exact hfpA.ceValid hβ160 hceC r hr1 hr2)
      have hvB_ctrlN : vB.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 k := by
        rw [w6CtrlAddr_eq, hvB_ext (CTRL_N * 8) (by decide) (by decide) (by intro c hc; simp at hc; rcases hc with rfl|rfl|rfl <;> decide)]
        simp only [vH0, getMem_setPC, getMem_setReg, ← w6CtrlAddr_eq]
        exact (hfpA.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hNC
      have hvB_ctrlT : vB.getMem (w6CtrlAddr heap CTRL_OUTER_T) = sC.getMem (w6CtrlAddr heap CTRL_OUTER_T) := by
        rw [w6CtrlAddr_eq, hvB_ext (CTRL_OUTER_T * 8) (by decide) (by decide) (by intro c hc; simp at hc; rcases hc with rfl|rfl|rfl <;> decide)]
        simp only [vH0, getMem_setPC, getMem_setReg, ← w6CtrlAddr_eq]
        exact hfpA.2 (CTRL_OUTER_T * 8) (by decide) (by decide) (Or.inl (by simp))
      have hvB_ctrlI : vB.getMem (w6CtrlAddr heap CTRL_OUTER_I) = BitVec.ofNat 64 i := by
        rw [w6CtrlAddr_eq, hvB_ext (CTRL_OUTER_I * 8) (by decide) (by decide) (by intro c hc; simp at hc; rcases hc with rfl|rfl|rfl <;> decide)]
        simp only [vH0, getMem_setPC, getMem_setReg, ← w6CtrlAddr_eq]
        exact (hfpA.2 (CTRL_OUTER_I * 8) (by decide) (by decide) (Or.inl (by simp))).trans hIC
      -- `baseIdx + 19..22`: increment `CTRL_OUTER_I := i + 1` and jump back to `baseIdx + 5`!
      have c19 := w6_step_ld (regions := regs) (by omega) .x2 .x28 (BitVec.ofNat 12 32)
        (w6_code_entryLoop_at cfg 19 (by decide) _ rfl) vB hvB_pc
        (addr := w6CtrlAddr heap CTRL_OUTER_I) (val := BitVec.ofNat 64 i)
        (by rw [hvB_28]; exact w6_ctrl_addr_eq heap CTRL_OUTER_I (by decide))
        (hs.w6_rw hkp hp (off := CTRL_OUTER_I * 8) (by decide) (by decide)) hvB_ctrlI
      let w1 := (vB.setReg .x2 (BitVec.ofNat 64 i)).setPC (pcAt (baseIdx + 20))
      have c20 := w6_step_addi (regions := regs) (by omega) .x2 .x2 (BitVec.ofNat 12 1)
        (w6_code_entryLoop_at cfg 20 (by decide) _ rfl) w1 rfl (val := BitVec.ofNat 64 (i + 1))
        (by simp only [w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_add1)
      let w2 := (w1.setReg .x2 (BitVec.ofNat 64 (i + 1))).setPC (pcAt (baseIdx + 21))
      have c21 := w6_step_sd (regions := regs) (by omega) .x28 .x2 (BitVec.ofNat 12 32)
        (w6_code_entryLoop_at cfg 21 (by decide) _ rfl) w2 rfl
        (addr := w6CtrlAddr heap CTRL_OUTER_I) (val := BitVec.ofNat 64 (i + 1))
        (by simp only [w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hvB_28]
            exact w6_ctrl_addr_eq heap CTRL_OUTER_I (by decide))
        (hs.w6_rw hkp hp (off := CTRL_OUTER_I * 8) (by decide) (by decide))
        (by simp only [w2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      let w3 := (w2.setMem (w6CtrlAddr heap CTRL_OUTER_I) (BitVec.ofNat 64 (i + 1))).setPC (pcAt (baseIdx + 22))
      have c22 := w6_step_jal_x0 (regions := regs) (target := baseIdx + 5) (by omega) (BitVec.ofInt 21 (-68))
        (w6_code_entryLoop_at cfg 22 (by decide) _ rfl) w3 rfl
        (by simpa only [show baseIdx + 22 - 17 = baseIdx + 5 by omega, show -(((17 : Nat) : Int) * 4) = -68 from rfl] using
          pcAt_sub_jal (idx := baseIdx + 22) (d := 17) (by omega) (by decide))
      let sNext := w3.setPC (pcAt (baseIdx + 5))
      have hfw_inc : W6OnlyWrites heap vB sNext (fun off => off = CTRL_OUTER_I * 8) :=
        (W6OnlyWrites.of_mem_eq (t := w2) (P := fun off => off = CTRL_OUTER_I * 8)
          (by simp only [w2, w1, mem_setPC, mem_setReg_eq])).trans
          ((W6OnlyWrites.setMem_ctrl (idx := CTRL_OUTER_I) (v := BitVec.ofNat 64 (i + 1)) (P := fun off => off = CTRL_OUTER_I * 8) (by decide) rfl).trans
            (W6OnlyWrites.of_mem_eq (t := sNext) (P := fun off => off = CTRL_OUTER_I * 8) (by simp only [sNext, w3, mem_setPC])))
      -- Update Gauss–Seidel potential witness `g''`!
      have hD0_B : D stB ⟨0, by omega⟩ = D stA ⟨0, by omega⟩ := by
        rw [gramDet_zero_eq_one hvB_bdry, gramDet_zero_eq_one hvA_bdry]
      have hDk_B : D stB ⟨k, by omega⟩ = D stA ⟨k, by omega⟩ := by
        have h1 : D stB ⟨k, by omega⟩ = (Hex.GramSchmidt.Int.gramDet stB.b k le_rfl : Int) := by
          simpa only [D, Int.ofNat_eq_natCast] using congrArg Int.ofNat (hvB_bdry.valid.d_eq k (Nat.lt_succ_self k))
        have h2 : D stA ⟨k, by omega⟩ = (Hex.GramSchmidt.Int.gramDet stA.b k le_rfl : Int) := by
          simpa only [D, Int.ofNat_eq_natCast] using congrArg Int.ofNat (hvA_bdry.valid.d_eq k (Nat.lt_succ_self k))
        rw [h1, h2, hvB_det]
      have hB_le_A : ∀ r ≤ k, blockPot stB 0 k (by omega) r ≤ blockPot stA 0 k (by omega) r := fun r hr =>
        blockPot_mono_D hvA_bdry hvB_bdry (by omega) hr hD0_B
          (by simpa only [Nat.zero_add] using hDk_B)
          (by simpa only [Nat.zero_add] using hvB_mono ⟨r, by omega⟩)
      have hA_eq_C : ∀ r ≤ k, (r ≤ i ∨ i + L ≤ r) → blockPot stA 0 k (by omega) r = blockPot stC 0 k (by omega) r := by
        intro r hr hside
        unfold blockPot; rw [dif_pos hr, dif_pos hr]
        simp only [Nat.zero_add]
        rw [hvA_Dout ⟨0, by omega⟩ (Or.inl (Nat.zero_le _)),
            hvA_Dout ⟨k, by omega⟩ (Or.inr hiL),
            hvA_Dout ⟨r, by omega⟩ hside]
      have hstepA := top_log_to_blockPot_step hvA_bdry hk2 hL2 hiL hvA_log
      let g'' : Nat → ℝ := fun r => if r = i + 1 then blockPot stB 0 k (by omega) (i + 1) else g' r
      have hg''_0 : g'' 0 = 0 := by dsimp only [g'']; rw [if_neg (by omega)]; exact hg0
      have hg''_k : g'' k = 0 := by dsimp only [g'']; rw [if_neg (by omega)]; exact hgk
      have hpref_next : ∀ r ≤ i + 1, blockPot stB 0 k (by omega) r ≤ g'' r := by
        intro r hr
        by_cases heq : r = i + 1
        · subst heq; dsimp only [g'']; rw [if_pos rfl]
        · dsimp only [g'']; rw [if_neg heq]
          exact (hB_le_A r (by omega)).trans ((hA_eq_C r (by omega) (Or.inl (by omega))) ▸ hpref r (by omega))
      have hsteps_next : ∀ j < i + 1,
          let L' := min cfg.beta (k - j)
          g'' (j + 1) ≤ ((L' - 1 : Nat) : ℝ) / (L' : ℝ) * g'' j + (1 : ℝ) / (L' : ℝ) * gStart (j + L') +
            ((lnGbCENat180 L' + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ) := by
        intro j hj
        by_cases hji : j = i
        · subst j
          dsimp only [g'']; rw [if_pos rfl, if_neg (by omega)]
          have hgi : blockPot stA 0 k (by omega) i ≤ g' i := by
            rw [hA_eq_C i (by omega) (Or.inl le_rfl)]; exact hpref i le_rfl
          have hgt : blockPot stA 0 k (by omega) (i + L) ≤ gStart (i + L) := by
            rw [hA_eq_C (i + L) hiL (Or.inr le_rfl)]
            exact htail (i + L) (by dsimp only [L]; omega) hiL
          have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
          have hm1 : ((L - 1 : Nat) : ℝ) / (L : ℝ) * blockPot stA 0 k (by omega) i ≤
              ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i :=
            mul_le_mul_of_nonneg_left hgi (div_nonneg (Nat.cast_nonneg _) hL_pos.le)
          have hm2 : (1 : ℝ) / (L : ℝ) * blockPot stA 0 k (by omega) (i + L) ≤
              (1 : ℝ) / (L : ℝ) * gStart (i + L) :=
            mul_le_mul_of_nonneg_left hgt (div_nonneg zero_le_one hL_pos.le)
          have hB1 := hB_le_A (i + 1) (by omega)
          linarith only [hB1, hstepA, hm1, hm2]
        · dsimp only [g'']; rw [if_neg (by omega), if_neg (by omega)]
          exact hsteps j (by omega)
      have htail_next : ∀ r, min (i + 1 + cfg.beta) k ≤ r → r ≤ k → blockPot stB 0 k (by omega) r ≤ gStart r := by
        intro r hr1 hr2
        have hgeL : i + L ≤ r := by dsimp only [L]; omega
        exact (hB_le_A r hr2).trans ((hA_eq_C r hr2 (Or.inr hgeL)) ▸ htail r (by omega) hr2)
      -- Recursive IH call at `(rem', i + 1)`!
      obtain ⟨t, stR, cyR, valsOut, stOut, cRest, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_lll,
        ht_const, ht_det, ht_lat, ht_pot, ht_sp, ht_ctrlT, ht_ctrlN, ht_ce, ht_slots, hstR, hcyR⟩ :=
        ih (i + 1) (by omega) stB valsB sNext g'' rfl
          (by simp only [sNext, w3, w2, w1, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hvB_28])
          (by simp only [sNext, w3, w2, w1, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hvB_29])
          (by simp only [sNext, w3, w2, w1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hvB_30])
          ((hfw_inc.read_slot (by decide) hsp_lt).trans ((hvB_slots 2 (by simp)).trans (by simp only [vH0, getMem_setPC, getMem_setReg]; exact (hfpA.1 2 (by simp)).trans hs2C)))
          ((hfw_inc.read_ctrl (idx := CTRL_N) (by decide) (by unfold CTRL_N CTRL_OUTER_I; decide) hsp_lt).trans hvB_ctrlN)
          ((hfw_inc.read_ctrl (idx := CTRL_SP) (by decide) (by unfold CTRL_SP CTRL_OUTER_I; decide) hsp_lt).trans hvB_sp)
          (by simp only [sNext, w3, getMem_setPC, MachineState.getMem_setMem_eq])
          (hfw_inc.realizes hvB_real hsp_lt) hvB_view hvB_bdry hvB_lll hvB_const
          (fun r hr1 hr2 => (hfw_inc.read_w6 (by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega)
            (by have : W6_CE_OFF = 9480 := rfl; omega) (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_OUTER_I; omega) hsp_lt).trans (hvB_ce r hr1 hr2))
          hg''_0 hg''_k hpref_next hsteps_next htail_next
      have cIter := ((((((((((((c5.trans c6).trans c7).trans c8).trans c9).trans c10).trans cMin).trans
        c13).trans c14).trans c15).trans c16).trans c17).trans cTop).trans
        (((c18.trans cHex).trans (((c19.trans c20).trans c21).trans c22)))
      have hrem_split : ((List.range' i (rem' + 1)).map fun u => w6C_TOP (min cfg.beta (k - u)) + W6_C_HEXLLL + W6_C_OVERHEAD).sum =
          (w6C_TOP L + W6_C_HEXLLL + W6_C_OVERHEAD) +
          ((List.range' (i + 1) rem').map fun u => w6C_TOP (min cfg.beta (k - u)) + W6_C_HEXLLL + W6_C_OVERHEAD).sum := by
        rw [List.range'_succ, List.map_cons, List.sum_cons]
      refine ⟨t, _, _, valsOut, stOut, cIter.trans cRest, ht_pc, ht_28, ht_29, ht_30,
        ht_real, ht_view, ht_bdry, ht_lll, ht_const,
        ht_det.trans (hvB_det.trans hvA_det),
        fun v => (ht_lat v).trans ((hvB_lat v).trans (hvA_lat v)),
        ht_pot, ht_sp,
        ht_ctrlT.trans ((hfw_inc.read_ctrl (idx := CTRL_OUTER_T) (by decide) (by unfold CTRL_OUTER_T CTRL_OUTER_I; decide) hsp_lt).trans hvB_ctrlT),
        ht_ctrlN, ht_ce,
        fun sl hsl => (ht_slots sl hsl).trans ((hfw_inc.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt).trans
          ((hvB_slots sl hsl).trans (by simp only [vH0, getMem_setPC, getMem_setReg]; exact hfpA.1 sl hsl))),
        by rw [hrem_split]; unfold W6_C_OVERHEAD; exact pos_iter_cy_le hstM hstA hstH hexExact_le hstR,
        by rw [hrem_split]; unfold W6_C_OVERHEAD; exact pos_iter_cy_le hcyM hcyA hcyH hexExact_le hcyR⟩
  have hrange : List.range' 0 (k - 1) = List.range (k - 1) := by simp [List.range_eq_range']
  obtain ⟨t, stp, cy, valsOut, stOut, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hst, hcy⟩ :=
    hloop (k - 1) 0 (by omega) stStart valsStart sStart (fun _ => 0) hpc hx28 hx29 hx30 hslot2 hctrlN hctrlSP hctrlI0
      hreal hview hbdry hlll hconst hce rfl rfl
      (fun r hr => by
        have hr0 : r = 0 := by omega
        subst hr0
        rw [blockPot_zero hbdry (by omega)])
      (fun j hj => by omega)
      (fun r _ _ => le_rfl)
  rw [hrange] at hst hcy
  exact ⟨t, stp, cy, valsOut, stOut, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hst, hcy⟩

/-- Complete outer tour loop + exit (`baseIdx .. baseIdx + 28 → pcAt 2990`, `oneBlock = false`,
valid for ALL `1 ≤ k ≤ maxDim`)! -/
theorem w6_entry_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 52) (hb1 : cfg.b1 = 96) (hb2 : cfg.b2 = 125) (htIn : cfg.tInner = 25)
    (hbeta155 : cfg.beta ≤ 164) (htours : cfg.tours ≤ 200)
    (hnotOne : ¬ (cfg.tours = 1 ∧ cfg.beta = cfg.maxDim))
    (hk1 : 1 ≤ k)
    (st0 : Core.State k k) (vals0 : Heap) (s : State)
    (hpc : s.pc = pcAt (LBL_w6_entry + 7 + 12 * cfg.beta))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 k)
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 k)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 k)
    (hctrlSP : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = 0#64)
    (hreal : Realizes s (w6Heap p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hlll : Hex.isLLLReduced st0.b (99 / 100) (1 / 2))
    (hconst : CellLovasz64.Constants vals0)
    (hce : W6CEValid s (w6Heap p k a b) cfg.beta) :
    let heap := w6Heap p k a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = pcAt 2990 ∧
      t.getReg .x21 = 0#64 ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      Hex.GramSchmidt.Int.gramDet stOut.b k le_rfl = Hex.GramSchmidt.Int.gramDet st0.b k le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (2 ≤ k → ∀ r ≤ k, blockPot stOut 0 k (by omega) r ≤
        ((gsIterUQ24_180 k cfg.beta cfg.tours).getD r 0 : ℝ) / (D24 : ℝ)) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      stp ≤ cfg.tours * (w6OneTourCycles k cfg.beta + 30) + 10 ∧
      cy ≤ cfg.tours * (w6OneTourCycles k cfg.beta + 30) + 10 := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  let baseIdx := LBL_w6_entry + 7 + 12 * cfg.beta
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hβ160 : cfg.beta ≤ 180 := by omega
  have hbase_lt : baseIdx + 29 < 2 ^ 40 := by unfold baseIdx LBL_w6_entry; omega
  -- Instruction 0: `CTRL_OUTER_T := 0`
  have c0 := w6_step_sd (regions := regs) (by omega) .x28 .x0 (BitVec.ofNat 12 24)
    (w6_code_entryLoop_at cfg 0 (by decide) _ rfl) s hpc
    (addr := w6CtrlAddr heap CTRL_OUTER_T) (val := 0#64)
    (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_OUTER_T (by decide))
    (hs.w6_rw hkp hp (off := CTRL_OUTER_T * 8) (by decide) (by decide)) (getReg_x0 _)
  let s1 := (s.setMem (w6CtrlAddr heap CTRL_OUTER_T) 0#64).setPC (pcAt (baseIdx + 1))
  have hfw0 : W6OnlyWrites heap s s1 (fun off => off = CTRL_OUTER_T * 8) :=
    (W6OnlyWrites.setMem_ctrl (idx := CTRL_OUTER_T) (P := fun off => off = CTRL_OUTER_T * 8) (by decide) rfl).trans
      (W6OnlyWrites.of_mem_eq (t := s1) (P := fun off => off = CTRL_OUTER_T * 8) (mem_setPC _ _))
  -- Tour induction on remaining tours `rem = cfg.tours - t_cur`
  have htour : ∀ (rem t_cur : Nat) (hsum : t_cur + rem = cfg.tours)
      (S_cur : List Nat) (hS_len : 2 ≤ k → S_cur.length = k + 1)
      (stC : Core.State k k) (valsC : Heap) (sC : State),
      sC.pc = pcAt (baseIdx + 1) →
      sC.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) →
      sC.getReg .x29 = BitVec.ofNat 64 heap →
      sC.getReg .x30 = BitVec.ofNat 64 k →
      sC.getMem (slotAddress heap 2) = BitVec.ofNat 64 k →
      sC.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 k →
      sC.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 →
      sC.getMem (w6CtrlAddr heap CTRL_OUTER_T) = BitVec.ofNat 64 t_cur →
      Realizes sC heap valsC →
      Controller64.NativeView (project valsC) stC →
      TargetBounds.Boundary stC →
      Hex.isLLLReduced stC.b (99 / 100) (1 / 2) →
      CellLovasz64.Constants valsC →
      W6CEValid sC heap cfg.beta →
      (2 ≤ k → ∀ r ≤ k, blockPot stC 0 k (by omega) r ≤ (S_cur.getD r 0 : ℝ) / (D24 : ℝ)) →
      ∃ t stp cy valsOut stOut,
        Cps (w6Image cfg) regs sC t stp cy ∧
        t.pc = pcAt 2990 ∧
        t.getReg .x21 = 0#64 ∧
        t.getReg .x29 = BitVec.ofNat 64 heap ∧
        t.getReg .x30 = BitVec.ofNat 64 k ∧
        Realizes t heap valsOut ∧
        Controller64.NativeView (project valsOut) stOut ∧
        TargetBounds.Boundary stOut ∧
        Hex.GramSchmidt.Int.gramDet stOut.b k le_rfl = Hex.GramSchmidt.Int.gramDet stC.b k le_rfl ∧
        (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice stC.b v) ∧
        (2 ≤ k → ∀ r ≤ k, blockPot stOut 0 k (by omega) r ≤
          ((gsIterUQ24Aux180 k cfg.beta rem S_cur).getD r 0 : ℝ) / (D24 : ℝ)) ∧
        (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = sC.getMem (slotAddress heap slot)) ∧
        stp ≤ rem * (w6OneTourCycles k cfg.beta + 30) + 5 ∧
        cy ≤ rem * (w6OneTourCycles k cfg.beta + 30) + 5 := by
    intro rem
    induction rem with
    | zero =>
      intro t_cur hsum S_cur _ stC valsC sC hpcC h28C h29C h30C _ _ _ hTC hrlC hvwC hbdC _ _ _ hpotC
      have ht_eq : t_cur = cfg.tours := by omega
      -- Exit path: `1, 2, 3 (BGE -> 27), 27 (x21 := 0), 28 (JAL -> 2990)` = 5 steps!
      have c1 := w6_step_ld (regions := regs) (by omega) .x2 .x28 (BitVec.ofNat 12 24)
        (w6_code_entryLoop_at cfg 1 (by decide) _ rfl) sC hpcC
        (addr := w6CtrlAddr heap CTRL_OUTER_T) (val := BitVec.ofNat 64 t_cur)
        (by rw [h28C]; exact w6_ctrl_addr_eq heap CTRL_OUTER_T (by decide))
        (hs.w6_rw hkp hp (off := CTRL_OUTER_T * 8) (by decide) (by decide)) hTC
      let u1 := (sC.setReg .x2 (BitVec.ofNat 64 t_cur)).setPC (pcAt (baseIdx + 2))
      have c2 := w6_step_addi (regions := regs) (by omega) .x3 .x0 (BitVec.ofNat 12 cfg.tours)
        (w6_code_entryLoop_at cfg 2 (by decide) _ rfl) u1 rfl (val := BitVec.ofNat 64 cfg.tours)
        (by rw [getReg_x0, BitVec.zero_add, signExtend12_ofNat_small (by omega)])
      let u2 := (u1.setReg .x3 (BitVec.ofNat 64 cfg.tours)).setPC (pcAt (baseIdx + 3))
      have c3 := w6_step_bge_ge (regions := regs) (target := baseIdx + 27) (by omega) .x2 .x3 (BitVec.ofInt 13 96)
        (w6_code_entryLoop_at cfg 3 (by decide) _ rfl) u2 rfl
        (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ht_eq, BitVec.slt]; exact decide_eq_false (lt_irrefl _))
        (by simpa only [show baseIdx + 3 + 24 = baseIdx + 27 by omega, show ((24 : Nat) : Int) * 4 = 96 from rfl] using pcAt_add_branch (idx := baseIdx + 3) (d := 24) (by decide))
      let u3 := u2.setPC (pcAt (baseIdx + 27))
      have c27 := w6_step_addi (regions := regs) (by omega) .x21 .x0 (BitVec.ofNat 12 0)
        (w6_code_entryLoop_at cfg 27 (by decide) _ rfl) u3 rfl (val := 0#64) (by rw [getReg_x0]; decide)
      let u4 := (u3.setReg .x21 0#64).setPC (pcAt (baseIdx + 28))
      have c28 := w6_step_jal_x0 (regions := regs) (target := 2990) (by omega) _
        (w6_code_entryLoop_at cfg 28 (by decide) _ rfl) u4 rfl
        (jalTo_pc_eq (curIdx := baseIdx + 28) (targetIdx := 2990) (by unfold baseIdx LBL_w6_entry; omega) (by decide))
      let t := u4.setPC (pcAt 2990)
      have hmem : t.mem = sC.mem := by simp only [t, u4, u3, u2, u1, mem_setPC, mem_setReg_eq]
      refine ⟨t, 5, 5, valsC, stC, (((c1.trans c2).trans c3).trans c27).trans c28, rfl,
        by simp only [t, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        by simp only [t, u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h29C],
        by simp only [t, u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h30C],
        realizes_of_memory hrlC hmem, hvwC, hbdC, rfl, fun _ => Iff.rfl,
        fun hk2 r hr => by rw [gsIterUQ24Aux180.eq_1]; exact hpotC hk2 r hr,
        fun sl _ => read_memory hmem _, by simp, by simp⟩
    | succ rem' ih =>
      intro t_cur hsum S_cur hS_len stC valsC sC hpcC h28C h29C h30C hs2C hNC hSPC hTC hrlC hvwC hbdC hlllC hcoC hceC hpotC
      have ht_lt : t_cur < cfg.tours := by omega
      -- `baseIdx + 1..4`: check `t_cur < cfg.tours`, set `CTRL_OUTER_I := 0`
      have c1 := w6_step_ld (regions := regs) (by omega) .x2 .x28 (BitVec.ofNat 12 24)
        (w6_code_entryLoop_at cfg 1 (by decide) _ rfl) sC hpcC
        (addr := w6CtrlAddr heap CTRL_OUTER_T) (val := BitVec.ofNat 64 t_cur)
        (by rw [h28C]; exact w6_ctrl_addr_eq heap CTRL_OUTER_T (by decide))
        (hs.w6_rw hkp hp (off := CTRL_OUTER_T * 8) (by decide) (by decide)) hTC
      let u1 := (sC.setReg .x2 (BitVec.ofNat 64 t_cur)).setPC (pcAt (baseIdx + 2))
      have c2 := w6_step_addi (regions := regs) (by omega) .x3 .x0 (BitVec.ofNat 12 cfg.tours)
        (w6_code_entryLoop_at cfg 2 (by decide) _ rfl) u1 rfl (val := BitVec.ofNat 64 cfg.tours)
        (by rw [getReg_x0, BitVec.zero_add, signExtend12_ofNat_small (by omega)])
      let u2 := (u1.setReg .x3 (BitVec.ofNat 64 cfg.tours)).setPC (pcAt (baseIdx + 3))
      have c3 := w6_step_bge_lt (regions := regs) (by omega) .x2 .x3 (BitVec.ofInt 13 96)
        (w6_code_entryLoop_at cfg 3 (by decide) _ rfl) u2 rfl
        (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte,
              ca_slt_small (a := t_cur) (b := cfg.tours) (by omega) (by omega)]; exact decide_eq_true ht_lt)
      let u3 := u2.setPC (pcAt (baseIdx + 4))
      have c4 := w6_step_sd (regions := regs) (by omega) .x28 .x0 (BitVec.ofNat 12 32)
        (w6_code_entryLoop_at cfg 4 (by decide) _ rfl) u3 rfl
        (addr := w6CtrlAddr heap CTRL_OUTER_I) (val := 0#64)
        (by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h28C]
            exact w6_ctrl_addr_eq heap CTRL_OUTER_I (by decide))
        (hs.w6_rw hkp hp (off := CTRL_OUTER_I * 8) (by decide) (by decide)) (getReg_x0 _)
      let u4 := (u3.setMem (w6CtrlAddr heap CTRL_OUTER_I) 0#64).setPC (pcAt (baseIdx + 5))
      have hfw_u4 : W6OnlyWrites heap sC u4 (fun off => off = CTRL_OUTER_I * 8) :=
        (W6OnlyWrites.of_mem_eq (t := u3) (P := fun off => off = CTRL_OUTER_I * 8)
          (by simp only [u3, u2, u1, mem_setPC, mem_setReg_eq])).trans
          ((W6OnlyWrites.setMem_ctrl (idx := CTRL_OUTER_I) (P := fun off => off = CTRL_OUTER_I * 8) (by decide) rfl).trans
            (W6OnlyWrites.of_mem_eq (t := u4) (P := fun off => off = CTRL_OUTER_I * 8) (mem_setPC _ _)))
      have hu4_s2 : u4.getMem (slotAddress heap 2) = BitVec.ofNat 64 k :=
        (hfw_u4.read_slot (by decide) hsp_lt).trans hs2C
      have hu4_N : u4.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 k :=
        (hfw_u4.read_ctrl (idx := CTRL_N) (by decide) (by unfold CTRL_N CTRL_OUTER_I; decide) hsp_lt).trans hNC
      have hu4_SP : u4.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 :=
        (hfw_u4.read_ctrl (idx := CTRL_SP) (by decide) (by unfold CTRL_SP CTRL_OUTER_I; decide) hsp_lt).trans hSPC
      have hu4_T : u4.getMem (w6CtrlAddr heap CTRL_OUTER_T) = BitVec.ofNat 64 t_cur :=
        (hfw_u4.read_ctrl (idx := CTRL_OUTER_T) (by decide) (by unfold CTRL_OUTER_T CTRL_OUTER_I; decide) hsp_lt).trans hTC
      have hu4_ce : W6CEValid u4 heap cfg.beta := fun r hr1 hr2 =>
        (hfw_u4.read_w6 (by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega)
          (by have : W6_CE_OFF = 9480 := rfl; omega)
          (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_OUTER_I; omega) hsp_lt).trans (hceC r hr1 hr2)
      -- Run `pos_loop` (`baseIdx + 5 → baseIdx + 23`) in both `k = 1` and `2 ≤ k` cases!
      let S_next := gsTourFastAux180 k cfg.beta (k - 1) 0 0 (S_cur.drop cfg.beta) [0]
      have hpos_done : ∃ v1 stP cyP vals1 st1,
          Cps (w6Image cfg) regs u4 v1 stP cyP ∧
          v1.pc = pcAt (baseIdx + 23) ∧
          v1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
          v1.getReg .x29 = BitVec.ofNat 64 heap ∧
          v1.getReg .x30 = BitVec.ofNat 64 k ∧
          Realizes v1 heap vals1 ∧
          Controller64.NativeView (project vals1) st1 ∧
          TargetBounds.Boundary st1 ∧
          Hex.isLLLReduced st1.b (99 / 100) (1 / 2) ∧
          CellLovasz64.Constants vals1 ∧
          Hex.GramSchmidt.Int.gramDet st1.b k le_rfl = Hex.GramSchmidt.Int.gramDet stC.b k le_rfl ∧
          (∀ v, Hex.Matrix.memLattice st1.b v ↔ Hex.Matrix.memLattice stC.b v) ∧
          (2 ≤ k → ∀ r ≤ k, blockPot st1 0 k (by omega) r ≤ (S_next.getD r 0 : ℝ) / (D24 : ℝ)) ∧
          v1.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 ∧
          v1.getMem (w6CtrlAddr heap CTRL_OUTER_T) = BitVec.ofNat 64 t_cur ∧
          v1.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 k ∧
          W6CEValid v1 heap cfg.beta ∧
          (∀ slot ∈ ([0, 1, 2] : List Nat), v1.getMem (slotAddress heap slot) = u4.getMem (slotAddress heap slot)) ∧
          stP ≤ w6OneTourCycles k cfg.beta + 10 ∧
          cyP ≤ w6OneTourCycles k cfg.beta + 10 := by
        by_cases hk2 : 2 ≤ k
        · obtain ⟨v1, stP, cyP, vals1, st1, cPos, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hstP, hcyP⟩ :=
            w6_entry_pos_loop_at hs hkp hp hb0 hb1 hb2 htIn hbeta155 hnotOne hk2 S_cur (hS_len hk2)
              stC valsC u4 rfl
              (by simp only [u4, u3, u2, u1, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h28C])
              (by simp only [u4, u3, u2, u1, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h29C])
              (by simp only [u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h30C])
              hu4_s2 hu4_N hu4_SP (by simp only [u4, heap, getMem_setPC, MachineState.getMem_setMem_eq])
              (hfw_u4.realizes hrlC hsp_lt) hvwC hbdC hlllC hcoC hu4_ce (hpotC hk2)
          exact ⟨v1, stP, cyP, vals1, st1, cPos, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
            fun _ => h12, h13, h14.trans hu4_T, h15, h16, h17, hstP, hcyP⟩
        · have hk1_eq : k = 1 := by omega
          obtain ⟨v1, cSkip, hv1_pc, hv1_mem, hv1_28, hv1_29, hv1_30⟩ :=
            w6_entry_pos_skip_one_at hs hkp hp hk1_eq hnotOne u4 rfl
              (by simp only [u4, u3, u2, u1, heap, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h28C])
              hu4_N (by simp only [u4, heap, getMem_setPC, MachineState.getMem_setMem_eq])
          exact ⟨v1, 4, 4, valsC, stC, cSkip, hv1_pc, hv1_28,
            hv1_29.trans (by simp only [u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h29C]),
            hv1_30.trans (by simp only [u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, h30C]),
            realizes_of_memory (hfw_u4.realizes hrlC hsp_lt) hv1_mem, hvwC, hbdC, hlllC, hcoC, rfl, fun _ => Iff.rfl,
            fun h2 => absurd h2 hk2,
            (read_memory hv1_mem _).trans hu4_SP, (read_memory hv1_mem _).trans hu4_T,
            (read_memory hv1_mem _).trans hu4_N, fun r hr1 hr2 => (read_memory hv1_mem _).trans (hu4_ce r hr1 hr2),
            fun sl _ => read_memory hv1_mem _, skip_one_cy_le _, skip_one_cy_le _⟩
      obtain ⟨v1, stP, cyP, vals1, st1, cPos, hv1_pc, hv1_28, hv1_29, hv1_30, hv1_real, hv1_view, hv1_bdry, hv1_lll,
        hv1_const, hv1_det, hv1_lat, hv1_pot, hv1_sp, hv1_T, hv1_N, hv1_ce, hv1_slots, hstP, hcyP⟩ := hpos_done
      -- `baseIdx + 23..26`: increment `CTRL_OUTER_T := t_cur + 1`, jump to `baseIdx + 1`!
      have c23 := w6_step_ld (regions := regs) (by omega) .x2 .x28 (BitVec.ofNat 12 24)
        (w6_code_entryLoop_at cfg 23 (by decide) _ rfl) v1 hv1_pc
        (addr := w6CtrlAddr heap CTRL_OUTER_T) (val := BitVec.ofNat 64 t_cur)
        (by rw [hv1_28]; exact w6_ctrl_addr_eq heap CTRL_OUTER_T (by decide))
        (hs.w6_rw hkp hp (off := CTRL_OUTER_T * 8) (by decide) (by decide)) hv1_T
      let w1 := (v1.setReg .x2 (BitVec.ofNat 64 t_cur)).setPC (pcAt (baseIdx + 24))
      have c24 := w6_step_addi (regions := regs) (by omega) .x2 .x2 (BitVec.ofNat 12 1)
        (w6_code_entryLoop_at cfg 24 (by decide) _ rfl) w1 rfl (val := BitVec.ofNat 64 (t_cur + 1))
        (by simp only [w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_add1)
      let w2 := (w1.setReg .x2 (BitVec.ofNat 64 (t_cur + 1))).setPC (pcAt (baseIdx + 25))
      have c25 := w6_step_sd (regions := regs) (by omega) .x28 .x2 (BitVec.ofNat 12 24)
        (w6_code_entryLoop_at cfg 25 (by decide) _ rfl) w2 rfl
        (addr := w6CtrlAddr heap CTRL_OUTER_T) (val := BitVec.ofNat 64 (t_cur + 1))
        (by simp only [w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_28]
            exact w6_ctrl_addr_eq heap CTRL_OUTER_T (by decide))
        (hs.w6_rw hkp hp (off := CTRL_OUTER_T * 8) (by decide) (by decide))
        (by simp only [w2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      let w3 := (w2.setMem (w6CtrlAddr heap CTRL_OUTER_T) (BitVec.ofNat 64 (t_cur + 1))).setPC (pcAt (baseIdx + 26))
      have c26 := w6_step_jal_x0 (regions := regs) (target := baseIdx + 1) (by omega) (BitVec.ofInt 21 (-100))
        (w6_code_entryLoop_at cfg 26 (by decide) _ rfl) w3 rfl
        (by simpa only [show baseIdx + 26 - 25 = baseIdx + 1 by omega, show -(((25 : Nat) : Int) * 4) = -100 from rfl] using
          pcAt_sub_jal (idx := baseIdx + 26) (d := 25) (by omega) (by decide))
      let sN := w3.setPC (pcAt (baseIdx + 1))
      have hfw_t : W6OnlyWrites heap v1 sN (fun off => off = CTRL_OUTER_T * 8) :=
        (W6OnlyWrites.of_mem_eq (t := w2) (P := fun off => off = CTRL_OUTER_T * 8)
          (by simp only [w2, w1, mem_setPC, mem_setReg_eq])).trans
          ((W6OnlyWrites.setMem_ctrl (idx := CTRL_OUTER_T) (v := BitVec.ofNat 64 (t_cur + 1)) (P := fun off => off = CTRL_OUTER_T * 8) (by decide) rfl).trans
            (W6OnlyWrites.of_mem_eq (t := sN) (P := fun off => off = CTRL_OUTER_T * 8) (by simp only [sN, w3, mem_setPC])))
      have hSnext_len : 2 ≤ k → S_next.length = k + 1 := fun hk2 => by
        dsimp only [S_next]
        have hlen : ∀ (r i prev : Nat) (tl acc : List Nat),
            (gsTourFastAux180 k cfg.beta r i prev tl acc).length = r + acc.length + 1 := by
          intro r; induction r with
          | zero => intro _ _ _ acc; unfold gsTourFastAux180; simp
          | succ r' ih' => intro i prev tl acc; unfold gsTourFastAux180; rw [ih']; simp; omega
        rw [hlen]; simp; omega
      obtain ⟨t, stR, cyR, valsOut, stOut, cRest, ht_pc, ht_21, ht_29, ht_30, ht_real, ht_view, ht_bdry,
        ht_det, ht_lat, ht_pot, ht_slots, hstR, hcyR⟩ :=
        ih (t_cur + 1) (by omega) S_next hSnext_len st1 vals1 sN rfl
          (by simp only [sN, w3, w2, w1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_28])
          (by simp only [sN, w3, w2, w1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_29])
          (by simp only [sN, w3, w2, w1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_30])
          ((hfw_t.read_slot (by decide) hsp_lt).trans ((hv1_slots 2 (by simp)).trans hu4_s2))
          ((hfw_t.read_ctrl (idx := CTRL_N) (by decide) (by unfold CTRL_N CTRL_OUTER_T; decide) hsp_lt).trans hv1_N)
          ((hfw_t.read_ctrl (idx := CTRL_SP) (by decide) (by unfold CTRL_SP CTRL_OUTER_T; decide) hsp_lt).trans hv1_sp)
          (by simp only [sN, w3, getMem_setPC, MachineState.getMem_setMem_eq])
          (hfw_t.realizes hv1_real hsp_lt) hv1_view hv1_bdry hv1_lll hv1_const
          (fun r hr1 hr2 => (hfw_t.read_w6 (by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega)
            (by have : W6_CE_OFF = 9480 := rfl; omega)
            (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_OUTER_T; omega) hsp_lt).trans (hv1_ce r hr1 hr2))
          hv1_pot
      refine ⟨t, _, _, valsOut, stOut, ((((((c1.trans c2).trans c3).trans c4).trans cPos).trans
        (((c23.trans c24).trans c25).trans c26))).trans cRest,
        ht_pc, ht_21, ht_29, ht_30, ht_real, ht_view, ht_bdry,
        ht_det.trans hv1_det, fun v => (ht_lat v).trans (hv1_lat v),
        fun hk2 r hr => by rw [gsIterUQ24Aux180.eq_2]; exact ht_pot hk2 r hr,
        fun sl hsl => (ht_slots sl hsl).trans ((hfw_t.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt).trans
          ((hv1_slots sl hsl).trans (hfw_u4.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt))),
        tour_step_cy_le hstP hstR, tour_step_cy_le hcyP hcyR⟩
  -- Initial LLL bound `lll_to_gsInitUQ24` feeds into `htour cfg.tours 0`!
  let initS : List Nat := (List.range (k + 1)).map fun r' => (r' * (k - r') * LN_LLL_NAT + 1) / 2
  have hinit_pot : 2 ≤ k → ∀ r ≤ k, blockPot st0 0 k (by omega) r ≤ (initS.getD r 0 : ℝ) / (D24 : ℝ) := fun hk2 r hr => by
    unfold blockPot; rw [dif_pos hr]
    exact lll_to_gsInitUQ24 hbdry hk2 (by omega) (fun i hi => by
      have hlov := isLLLReduced_lovasz hbdry hlll i (by omega)
      have h50 := lovasz_to_50_37_and_log hbdry (r := i + 1) (by omega) (by omega)
        (isLLLReduced_prefixSizeReduced hlll (i + 2)) hlov
      simpa only [Nat.zero_add, Nat.add_sub_cancel] using h50.2) r hr
  obtain ⟨t, stT, cyT, valsOut, stOut, cT, ht_pc, ht_21, ht_29, ht_30, ht_real, ht_view, ht_bdry,
    ht_det, ht_lat, ht_pot, ht_slots, hstT, hcyT⟩ :=
    htour cfg.tours 0 (by omega) initS (fun _ => by simp [initS]) st0 vals0 s1 rfl
      (by simp only [s1, heap, getReg_setPC, getReg_setMem, hx28])
      (by simp only [s1, heap, getReg_setPC, getReg_setMem, hx29])
      (by simp only [s1, getReg_setPC, getReg_setMem, hx30])
      ((hfw0.read_slot (by decide) hsp_lt).trans hslot2)
      ((hfw0.read_ctrl (idx := CTRL_N) (by decide) (by unfold CTRL_N CTRL_OUTER_T; decide) hsp_lt).trans hctrlN)
      ((hfw0.read_ctrl (idx := CTRL_SP) (by decide) (by unfold CTRL_SP CTRL_OUTER_T; decide) hsp_lt).trans hctrlSP)
      (by simp only [s1, getMem_setPC, MachineState.getMem_setMem_eq])
      (hfw0.realizes hreal hsp_lt) hview hbdry hlll hconst
      (fun r hr1 hr2 => (hfw0.read_w6 (by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega)
        (by have : W6_CE_OFF = 9480 := rfl; omega)
        (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_OUTER_T; omega) hsp_lt).trans (hce r hr1 hr2))
      hinit_pot
  refine ⟨t, _, _, valsOut, stOut, c0.trans cT, ht_pc, ht_21, ht_29, ht_30, ht_real, ht_view, ht_bdry,
    ht_det, ht_lat, ht_pot,
    fun sl hsl => (ht_slots sl hsl).trans (hfw0.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt),
    tour_init_cy_le hstT, tour_init_cy_le hcyT⟩

/-! ## Section 3: Master `w6_prefix_certificate` -/

/-- **Master Wave-6 Deterministic `RiscvPrefixCertificate` Theorem**:
Given ANY valid `W6Config` (`oneBlock = false`, `b0=44, b1=76, b2=109, tInner=25, beta ≤ 146, tours ≤ 200`),
a `W6SpaceOk` proof, `w6EntryCycles cfg maxDim ≤ W ≤ MAX_CYCLES`, and the `decide`-verified
Gauss–Seidel Hermite factor theorem `hgs`, produces a complete zero-`VCVio` `RiscvPrefixCertificate`
covering EVERY dimension `1 ≤ k ≤ p ≤ maxDim`! -/
theorem w6_prefix_certificate {maxDim W S gammaNum gammaDen : Nat} (cfg : W6Config)
    (hdim : SupportedDimension maxDim)
    (hW_pos : 0 < W) (hW_max : W ≤ MAX_CYCLES)
    (hW_ge : w6TotalCycles cfg maxDim ≤ W)
    (hden : 0 < gammaDen) (hnum_ge : gammaDen ≤ gammaNum)
    (hs : W6SpaceOk maxDim cfg S gammaNum gammaDen)
    (hb0 : cfg.b0 = 52) (hb1 : cfg.b1 = 96) (hb2 : cfg.b2 = 125) (htIn : cfg.tInner = 25)
    (hbeta155 : cfg.beta ≤ 164) (htours : cfg.tours ≤ 200)
    (hnotOne : ¬ (cfg.tours = 1 ∧ cfg.beta = cfg.maxDim))
    (hgs : ∀ k, 2 ≤ k → k ≤ maxDim →
      Real.exp (((gsIterUQ24_180 k cfg.beta cfg.tours).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :
    RiscvPrefixCertificate maxDim (w6Image cfg) W S gammaNum gammaDen := by
  refine ⟨hdim, by rw [w6Image_code_length]; omega, ⟨hW_pos, hW_max⟩, ⟨by omega, hden⟩, ?_⟩
  intro p k hk_pos hkp hp
  refine ⟨hs.dimensionLayoutValid hkp hp, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis hinput
  let heap := w6Heap p k gammaNum gammaDen
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  -- 1. Startup + Input + Initializer + Initial HexLLL + Entry Hook (`0 → LBL_w6_entry`)
  obtain ⟨s1, st1, cy1, vals1, stInit, c1, hs1_pc, hs1_28, hs1_29, hs1_30, hs1_s1, hs1_s2, hs1_real, hs1_view,
    hs1_bdry, hs1_lll, hs1_lat, hs1_det, hs1_const, _, hst1, hcy1⟩ :=
    w6_startup_to_entry_at hs basis hk_pos hkp hp hinput
  -- 2. `w6EntryPre` (`LBL_w6_entry → LBL_w6_entry + 7`)
  obtain ⟨s2, c2, hs2_pc, hs2_28, hs2_29, hs2_30, hs2_3, hs2_real, hs2_N, hs2_H, hs2_SP, hs2_slots⟩ :=
    w6_entry_pre_at hs hkp hp vals1 s1 hs1_pc hs1_28 hs1_29 hs1_s2 hs1_real
  -- 3. `ceStoreAll cfg.beta` (`LBL_w6_entry + 7 → baseIdx`)
  obtain ⟨s3, c3, hs3_pc, hs3_28, hs3_29, hs3_30, hfw3, hs3_ce⟩ :=
    w6_ceStoreAll_at hs hkp hp s2 hs2_pc hs2_3
  have hs3_N : s3.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 k :=
    (hfw3.read_ctrl (idx := CTRL_N) (by decide) (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_N; omega) hsp_lt).trans hs2_N
  have hs3_SP : s3.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 :=
    (hfw3.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_SP; omega) hsp_lt).trans hs2_SP
  have hs3_s1 : s3.getMem (slotAddress heap 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hfw3.read_slot (by decide) hsp_lt).trans ((hs2_slots 1 (by simp)).trans hs1_s1)
  have hs3_s2 : s3.getMem (slotAddress heap 2) = BitVec.ofNat 64 k :=
    (hfw3.read_slot (by decide) hsp_lt).trans ((hs2_slots 2 (by simp)).trans hs1_s2)
  -- 4. `w6EntryLoop cfg` (`baseIdx → pcAt 2990`, `x21 = 0`)
  obtain ⟨s4, st4, cy4, valsOut, stOut, c4, hs4_pc, hs4_21, hs4_29, hs4_30, hs4_real, hs4_view, hs4_bdry,
    hs4_det, hs4_lat, hs4_pot, hs4_slots, hst4, hcy4⟩ :=
    w6_entry_loop_at hs hkp hp hb0 hb1 hb2 htIn hbeta155 htours hnotOne hk_pos stInit vals1 s3
      hs3_pc (hs3_28.trans hs2_28) (hs3_29.trans hs2_29) (hs3_30.trans (hs2_30.trans hs1_30))
      hs3_s2 hs3_N hs3_SP (hfw3.realizes hs2_real hsp_lt) hs1_view hs1_bdry hs1_lll hs1_const hs3_ce
  -- 5. Output (`pcAt 2990 → .success`)
  obtain ⟨last, stOut_e, cyOut_e, hstOut, hcyOut, hrunOut, hwritten⟩ :=
    w6_exit_output_at hs hkp hp s4 valsOut hs4_pc hs4_21 hs4_29 hs4_30
      ((hs4_slots 1 (by simp)).trans hs3_s1) ((hs4_slots 2 (by simp)).trans hs3_s2) hs4_real
  -- 6. Hermite quality on row 0!
  have hfullOut : Hex.GramSchmidt.Int.gramDet stOut.b k le_rfl =
      Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl :=
    hs4_det.trans hs1_det
  have hlatOut : ∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v :=
    fun v => (hs4_lat v).trans (hs1_lat v)
  have hshort_row0 : HermiteShortVector gammaNum gammaDen basis (fun i => (stOut.b.row ⟨0, hk_pos⟩)[i]) := by
    by_cases hk2 : 2 ≤ k
    · exact w6_row0_hermite_ge2 hk2 hden basis hinput.1 stOut hs4_bdry hfullOut hlatOut
        (hs4_pot hk2 1 (by omega)) (hgs k hk2 (hkp.trans hp))
    · exact w6_row0_hermite_one (by omega) hden hnum_ge basis hinput.1 stOut hs4_bdry hfullOut hlatOut
  have hrow0_eq : (fun i : Fin k => valsOut (CellStaging64.basis 0 i.val)) =
      (fun i : Fin k => (stOut.b.row ⟨0, hk_pos⟩)[i]) := by
    funext i; exact hs4_view.basis ⟨0, hk_pos⟩ i
  have hshort_vals : HermiteShortVector gammaNum gammaDen basis (fun i => valsOut (CellStaging64.basis 0 i.val)) :=
    hrow0_eq.symm ▸ hshort_row0
  -- 7. Total steps & cycles ≤ `w6EntryCycles cfg k ≤ w6EntryCycles cfg maxDim ≤ W`!
  have hout_limbs : outputLimbs p gammaNum gammaDen ≤ 9 := (outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hstOut_le : stOut_e ≤ 1024 * (41 + 16 * 9) + 9 := by
    have h1 := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_limbs) 41)
    omega
  have hcyOut_le : cyOut_e ≤ 1024 * (46 + 16 * 9) + 9 := by
    have h1 := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_limbs) 46)
    omega
  have hmono_cyc : w6TotalCycles cfg k ≤ W := (w6TotalCycles_mono_k hbeta155 (hkp.trans hp)).trans hW_ge
  have htot_st : st1 + 7 + 12 * cfg.beta + st4 + stOut_e ≤ W :=
    entry_total_cy_le hst1 hst4 (by omega : stOut_e ≤ 1024 * (46 + 16 * 9) + 9) hbeta155 htours coreExact_le
      (by unfold w6TotalCycles at hmono_cyc; exact hmono_cyc)
  have htot_cy : cy1 + 7 + 12 * cfg.beta + cy4 + cyOut_e ≤ W :=
    entry_total_cy_le hcy1 hcy4 hcyOut_le hbeta155 htours coreExact_le
      (by unfold w6TotalCycles at hmono_cyc; exact hmono_cyc)
  -- 8. Execute full trace & decode output!
  have cAll := ((c1.trans c2).trans c3).trans c4
  let extra := W - (st1 + 7 + 12 * cfg.beta + st4 + stOut_e)
  have hfuel : W = (st1 + 7 + 12 * cfg.beta + st4) + (stOut_e + extra) := by
    dsimp only [extra]; rw [← Nat.add_assoc]; exact (Nat.add_sub_of_le htot_st).symm
  have hexec : execute (w6Image cfg) W (riscvDimensionInitial p (w6Image cfg) basis S gammaNum gammaDen)
      (some (w6ExtRegs cfg p k S gammaNum gammaDen)) =
      { exit := .success, state := last, cycles := (cy1 + 7 + 12 * cfg.beta + cy4) + cyOut_e } := by
    rw [hfuel, cAll (stOut_e + extra), hrunOut extra]
    simp only [Execution.charge]
  have hdec : riscvDimensionOutput p k gammaNum gammaDen last =
      (fun i => valsOut (CellStaging64.basis 0 i.val)) := by
    funext i
    have hrt := hermite_output_roundTrip hk_pos hkp hp1024 hden hinput hshort_vals.2.2 i
    refine Eq.trans ?_ hrt
    apply CellIo64.decode_congr
    intro j hj
    exact hwritten i ⟨j, hj⟩
  dsimp only
  unfold w6ExtRegs at hexec
  rw [hexec, hdec]
  exact ⟨rfl, hshort_vals, htot_cy⟩

#print axioms w6_prefix_certificate

end HermiteSVP.W6.Entry
