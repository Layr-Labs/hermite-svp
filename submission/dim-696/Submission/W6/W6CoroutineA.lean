import Submission.W6.W6CoroutineA2

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.CoroutineA

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecPrep HermiteSVP.W6.ExecEnum
open HermiteSVP.W6.ExecEuclid hiding w6BestXAddr readBestX128
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.BlockMath

noncomputable abbrev caC {n : Nat} (st0 : Core.State n n) (pos : Nat) (q : Nat) : ℝ :=
  if hq : pos + q ≤ n then
    ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
      (((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (q : ℝ))
  else 0

private theorem ca_top_fast_exit_ineq {w : Word} {b0 R0 Cs : ℝ}
    (hR0 : 0 < R0) (hne : w ≠ 0#64) (hneg : unpackB56Exp w < 0)
    (hb0_lo : (1 - (2 : ℝ) ^ (-54 : Int)) * (b0 / R0) ≤ unpackB56Val w)
    (hR_le_Cs : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * Cs) :
    b0 ≤ (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * Cs := by
  have hval_lt1 : unpackB56Val w ≤ 1 := by
    unfold unpackB56Val; rw [if_neg hne]
    have hmR : (((w >>> 8) <<< 8).toNat : ℝ) ≤ (2 : ℝ) ^ (64 : Int) := by
      have : (((w >>> 8) <<< 8).toNat : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ) := by exact_mod_cast ((w >>> 8) <<< 8).isLt.le
      simpa only [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using this
    have hneg1 : unpackB56Exp w + 1 ≤ 0 := Int.lt_iff_add_one_le.mp hneg
    have hp : (2 : ℝ) ^ (unpackB56Exp w - 63) ≤ (2 : ℝ) ^ (-64 : Int) :=
      zpow_le_zpow_right₀ (by norm_num) (by linarith only [hneg1])
    have hmul := mul_le_mul hmR hp (by positivity) (by positivity)
    have h1 : (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ (-64 : Int) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith only [hmul, h1]
  have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-54 : Int) := by norm_num
  have hb0_le_R : b0 ≤ (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * R0 := by
    have hdiv : b0 / R0 ≤ 1 / (1 - (2 : ℝ) ^ (-54 : Int)) :=
      (le_div_iff₀ h1m).mpr (by linarith only [hb0_lo, hval_lt1])
    have h17 : 1 / (1 - (2 : ℝ) ^ (-54 : Int)) ≤ 1 + 45 * (2 : ℝ) ^ (-16 : Int) := by norm_num
    exact (div_le_iff₀ hR0).mp (hdiv.trans h17)
  have hfac : (1 + (2 : ℝ) ^ (-47 : Int)) ≤ (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
  have hC_nn : 0 ≤ Cs := by
    have h2 : (0 : ℝ) < 1 + (2 : ℝ) ^ (-47 : Int) := by positivity
    exact nonneg_of_mul_nonneg_right (hR0.le.trans hR_le_Cs) h2
  have h17p : (0 : ℝ) ≤ 1 + 45 * (2 : ℝ) ^ (-16 : Int) := by positivity
  calc b0 ≤ (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * R0 := hb0_le_R
    _ ≤ (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * Cs) :=
        mul_le_mul_of_nonneg_left (hR_le_Cs.trans (mul_le_mul_of_nonneg_right hfac hC_nn)) h17p
    _ = (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * Cs := by ring

/-! ## Section 3: Master `w6_sb_enum_tail_at` (`6438..6546` → `Shrunk @ 6250` ∨ `Done @ retPC`) -/

/-- **Master `sb_enum` → `sb_ret` Certification (`6438..6546`)**:
Given any block `[pos, pos + s_len)` (`2 ≤ s_len ≤ 146`) with `hlll`, `hdrop_19`, and an abstract
Chernoff node-bound callback `hEnumBound`, executes `fn_fp128_prep` + TOP fast-exit + `sb_chk_sync` +
`sb_shrink_loop` + `sb_chk_triv` + `sb_do_insert` + `sb_ret`, returning either:
1. **`Shrunk`** (`b_prev ≠ 0 ∧ 2 ≤ s_eff ∧ s_eff < s_len`): at `pcAt 6250` (`sb_local_lll`),
   `frame[sp - 1][1] = s_eff`, basis UNCHANGED, with exact shrink soundness (`isTop` prefix-escape ratio
   OR `isTop = false` tail-drop dominance `λ_1(L_{pos, s_eff})^2 ≤ b_q^{*2}`), in `≤ W6_C_PREP + 200` cycles!
2. **`Done`**: at `retPC`, `CTRL_SP = sp - 1`, `BlockSubspaceSpan`, `PrefixSizeReduced stOut.b (pos + s_len)`,
   exact TOP (`b'_0^{*2} ≤ (1 + 2^{-17}) * (1 + 2^{-47}) * C(s_len)`) OR INNER (`b'_0^{*2} ≤ (1 + 2^{-14}) * λ_1^2`),
   in `≤ W6_C_PREP + enumBudget + W6_C_EUCLID + 30000` cycles! -/
theorem w6_sb_enum_tail_at {maxDim S a b p k n pos s_len sp b_prev : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs155 : s_len ≤ 168) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6) (hbp160 : b_prev ≤ 180) (isTop : Bool)
    (hinner_125 : isTop = false → s_len ≤ 130)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt 6438)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_top : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 2) = if isTop then 1#64 else 0#64)
    (hfr_bp : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 3) = BitVec.ofNat 64 b_prev)
    (hfr_ret : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b (pos + s_len))
    (hce : W6CEValid s (w6Heap p k a b) s_len)
    (hdrop_19 : ∀ a' b' (hab : a' ≤ b') (hb : b' < s_len),
      ((D st0 ⟨pos + a' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + a', by omega⟩ : Int) : ℝ) ≤
      (2 : ℝ) ^ (if s_len ≤ 52 then 23 else 20 : Nat) *
      (((D st0 ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + b', by omega⟩ : Int) : ℝ)))
    -- Abstract enumeration node-bound callback (instantiated by `W6Coroutine` from `W6CertsBase`/`W6CertsTop146`!):
    (enumBudget : Nat)
    (hEnumBound : ∀ (s_eff : Nat) (R0 : ℝ) (hse2 : 2 ≤ s_eff) (hse_le : s_eff ≤ s_len),
      (b_prev ≠ 0 → s_eff = s_len) → 0 < R0 →
      (let C (q : Nat) : ℝ := caC st0 pos q
       (∃ r_best, 1 ≤ r_best ∧ r_best ≤ s_len ∧ (isTop = true → s_eff = r_best) ∧
         (1 - (2 : ℝ) ^ (-47 : Int)) * C r_best ≤ R0 ∧ R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C r_best) ∧
       (∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C q)) →
      (isTop = false → (1 - (2 : ℝ) ^ (-61 : Int)) *
        (((D st0 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + s_eff - 1, by omega⟩ : Int) : ℝ)) ≤ R0) →
      ∃ N0 N_dec : Nat → Nat,
        (∀ pass ≤ 7, ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
          (∀ y ∈ T, EnumEllipsoid s_eff (caBSq st0 pos) (R0 / (8 : ℝ) ^ pass) (caMu st0 pos) j y) →
          T.card ≤ if pass = 0 then N0 j else N_dec j) ∧
        (if isTop then w6EnumCyFn s_eff N0 else w6EnumCyFn s_eff N0 + 7 * w6EnumCyFn s_eff N_dec) ≤ enumBudget) :
    let heap := w6Heap p k a b
    let C (q : Nat) : ℝ := caC st0 pos q
    (∃ t stp cy s_eff,
      b_prev ≠ 0 ∧ 2 ≤ s_eff ∧ s_eff < s_len ∧
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = pcAt 6250 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap vals ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      t.getMem (w6StackAddr heap (sp - 1) 0) = BitVec.ofNat 64 pos ∧
      t.getMem (w6StackAddr heap (sp - 1) 1) = BitVec.ofNat 64 s_eff ∧
      t.getMem (w6StackAddr heap (sp - 1) 2) = (if isTop then 1#64 else 0#64) ∧
      t.getMem (w6StackAddr heap (sp - 1) 8) = retPC ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
        off ≠ W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8 →
        (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
         (W6_STACK_OFF ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      (isTop = true → C s_eff ≤ ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len) ∧
      (isTop = false → ∃ v0 : Nat → Int, (∃ l < s_eff, v0 l ≠ 0) ∧
        ∀ q (hq1 : s_eff ≤ q) (hq2 : q < s_len),
          (projectedNormSq st0.b pos (pos + s_eff) (fun u => v0 u.1) : ℝ) ≤
            ((D st0 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ)) ∧
      stp ≤ W6_C_PREP + 200 ∧ cy ≤ W6_C_PREP + 200) ∨
    (∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      D stOut ⟨pos + 1, by omega⟩ ≤ D st0 ⟨pos + 1, by omega⟩ ∧
      (isTop = true →
        ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len) ∧
      (isTop = false → ∀ v : Fin s_len → Int, (∃ r : Fin s_len, v r ≠ 0) →
        ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + (1 : ℝ) / 16384) * (projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) : ℝ)) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
        (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
         (W6_STACK_OFF ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      stp ≤ W6_C_PREP + enumBudget + W6_C_EUCLID + 30000 ∧
      cy ≤ W6_C_PREP + enumBudget + W6_C_EUCLID + 30000) := by
  intro heap C
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  -- Helpers linking `vals` determinant/nu cells to `D st0` / `coeffs st0.b`!
  have hD_val : ∀ r (hr : r ≤ s_len), vals (CellLayout64.Cell.mk .determinant (pos + r)) = (D st0 ⟨pos + r, by omega⟩ : Int) := fun r hr => by
    have h := hview.determinant ⟨pos + r, by omega⟩
    simpa only [project, Initializer64.Cell.toLayout, D] using h
  have hD_pos_vals : ∀ r (hr : r ≤ s_len), 0 < vals (CellLayout64.Cell.mk .determinant (pos + r)) := fun r hr => by
    rw [hD_val r hr]; exact_mod_cast (hbdry.determinant ⟨pos + r, by omega⟩).1
  have hD_pos_R : ∀ r (hr : r ≤ s_len), (0 : ℝ) < ((D st0 ⟨pos + r, by omega⟩ : Int) : ℝ) := fun r hr => by
    exact_mod_cast (hbdry.determinant ⟨pos + r, by omega⟩).1
  have hnu_val : ∀ i j (hij : i < j) (hjs : j < s_len),
      (vals (CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i))) : ℝ) /
      (vals (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) =
      ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) := fun i j hij hjs => by
    have hnu : vals (CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i))) =
        Nu st0 ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ := by
      have h := hview.coefficient ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ (by dsimp; omega)
      simpa only [project, Initializer64.Cell.toLayout, CellStaging64.nu, Nu] using h
    have hbr := HexLLLTheory.lllState_ν_eq_coeffs st0 hbdry.valid (pos + j) (pos + i) (by omega) (by omega) (by omega)
    have hbrR : ((Nu st0 ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Int) : ℝ) =
        ((D st0 ⟨pos + i + 1, by omega⟩ : Int) : ℝ) *
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) := by
      have h' : ((Nu st0 ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Int) : Rat) =
          ((D st0 ⟨pos + i + 1, by omega⟩ : Int) : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ := hbr
      have h := congrArg (Rat.cast (K := ℝ)) h'
      simpa only [Rat.cast_mul, Rat.cast_intCast] using h
    have hDi : vals (CellLayout64.Cell.mk .determinant (pos + i + 1)) = (D st0 ⟨pos + i + 1, by omega⟩ : Int) := by
      have h := hview.determinant ⟨pos + i + 1, by omega⟩
      simpa only [project, Initializer64.Cell.toLayout, D] using h
    rw [hnu, hDi, hbrR]
    have hDi_pos : (0 : ℝ) < ((D st0 ⟨pos + i + 1, by omega⟩ : Int) : ℝ) := by
      exact_mod_cast (hbdry.determinant ⟨pos + i + 1, by omega⟩).1
    exact mul_div_cancel_left₀ _ hDi_pos.ne'
  have hsr_vals : ∀ i j (hij : i < j) (hjs : j < s_len),
      2 * |vals (CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i)))| ≤
        vals (CellLayout64.Cell.mk .determinant (pos + i + 1)) := fun i j hij hjs => by
    have hred := hred0 (pos + j) (pos + i) (by omega) (by omega) (by omega)
    have hrat : (2 : ℝ) * |(vals (CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i))) : ℝ)| ≤
        (vals (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) := by
      have hdp : (0 : ℝ) < (vals (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) := by
        exact_mod_cast hD_pos_vals (i + 1) (by omega)
      have h1 := hnu_val i j hij hjs
      have h2 : |((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ)| ≤ 1 / 2 := by
        have h4 : (4 : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) ^ 2 ≤ 1 := by
          have h' : ((4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ *
              Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) ≤ (1 : ℝ) := by
            exact_mod_cast hred
          simpa only [Rat.cast_mul, Rat.cast_ofNat, sq, mul_assoc] using h'
        rw [abs_le]; constructor <;> nlinarith only [h4]
      rw [← h1, abs_div, abs_of_pos hdp] at h2
      have h3 := (div_le_iff₀ hdp).mp h2
      linarith only [h3]
    exact_mod_cast (show ((2 * |vals (CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i)))| : Int) : ℝ) ≤
      (vals (CellLayout64.Cell.mk .determinant (pos + i + 1)) : ℝ) by simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_abs] using hrat)
  -- Helper: frame-preserving fast return from any state `u` at `pcAt 6538` with `W6OnlyWrites heap s u PresWrites`!
  let TailBaseWrites (off : Nat) : Prop :=
    off ∈ ([CTRL_CUR_POS * 8, CTRL_CUR_S * 8, CTRL_CUR_IS_TOP * 8] : List Nat) ∨ PrepWrites off
  have hTB_pres : ∀ off, (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8, CTRL_SP * 8] : List Nat) ∨
      (W6_STACK_OFF ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) → ¬ TailBaseWrites off := by
    intro off h3 htb
    unfold TailBaseWrites PrepWrites at htb
    have : W6_STACK_OFF = 512 := rfl; have : W6_LOGD_OFF = 1280 := rfl; have : W6_CE_OFF = 9480 := rfl; have : W6_B_OFF = 10928 := rfl
    rcases h3 with h3 | ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl|rfl|rfl|rfl|rfl|rfl <;>
        (rcases htb with htb | (htb | ⟨hba, _⟩)
         · simp only [List.mem_cons, List.not_mem_nil, or_false] at htb; rcases htb with h|h|h <;> revert h <;> decide
         · simp only [List.mem_cons, List.not_mem_nil, or_false] at htb; rcases htb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> revert h <;> decide
         · simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE, CTRL_SP] at hba; omega)
    · rcases htb with htb | (htb | ⟨hba, _⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at htb
        rcases htb with rfl|rfl|rfl <;> (simp only [CTRL_CUR_POS, CTRL_CUR_S, CTRL_CUR_IS_TOP] at h3a; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at htb
        rcases htb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · omega
    · rcases htb with htb | (htb | ⟨hba, _⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at htb
        rcases htb with rfl|rfl|rfl <;> (simp only [CTRL_CUR_POS, CTRL_CUR_S, CTRL_CUR_IS_TOP] at h3a; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at htb
        rcases htb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · omega
  -- 1. Execute `6438..6450` (load frame `(pos, s_len, isTop)` → store `CTRL_CUR_*` → `JAL fn_fp128_prep`)!
  have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (w6_code_solveBlock_p4_at cfg 6438 148 rfl (by decide) _ rfl) s hpc
    (addr := w6CtrlAddr heap CTRL_SP) (val := BitVec.ofNat 64 sp)
    (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_SP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_SP * 8) (by decide) (by decide)) hsp_m
  let p1 := (s.setReg .x2 (BitVec.ofNat 64 sp)).setPC (pcAt 6439)
  have c1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6439)
    ca_frame_x4 (by decide) (w6_code_slice_solveBlock_p4 cfg 149 5 (by decide) _ ca_frame_x4_eq) (by decide) p1 rfl
  obtain ⟨p2, hp2_def⟩ : ∃ p2 : State, p2 = (AluFast.execAluList p1 ca_frame_x4).setPC (pcAt 6444) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList p1 ca_frame_x4).setPC (pcAt 6444)) _ _ at c1; rw [← hp2_def] at c1
  have hp2_mem : p2.mem = s.mem := by rw [hp2_def, mem_setPC, AluFast.mem_execAluList]; simp only [p1, mem_setPC, mem_setReg_eq]
  have hp2_4 : p2.getReg .x4 = w6StackAddr heap (sp - 1) 0 := by
    rw [hp2_def]; simp only [ca_frame_x4, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
      AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 7).toNat = 7 from rfl]
    simp only [p1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, ca_ofNat_sub1 hsp1 (by omega)]
    exact ca_frame_base_eq heap (sp - 1) (by omega)
  have hp2_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → p2.getReg r = s.getReg r := fun r hr => by
    rw [hp2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
    rcases hr with rfl|rfl|rfl <;> simp only [p1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hst0_ok := ca_stack_off_ok (sp1 := sp - 1) (field := 0) (by omega) (by decide)
  have hst1_ok := ca_stack_off_ok (sp1 := sp - 1) (field := 1) (by omega) (by decide)
  have hst2_ok := ca_stack_off_ok (sp1 := sp - 1) (field := 2) (by omega) (by decide)
  have cLdPos := w6_step_ld (regions := regs) (by decide) .x5 .x4 _
    (w6_code_solveBlock_p4_at cfg 6444 154 rfl (by decide) _ rfl) p2 (by rw [hp2_def, pc_setPC])
    (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
    (by rw [hp2_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
    (hs.w6_rw hkp hp hst0_ok.1 hst0_ok.2) ((enum_getMem_of_mem_eq hp2_mem _).trans hfr_pos)
  let p3 := (p2.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6445)
  have cLdS := w6_step_ld (regions := regs) (by decide) .x6 .x4 _
    (w6_code_solveBlock_p4_at cfg 6445 155 rfl (by decide) _ rfl) p3 rfl
    (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_len)
    (by simp only [p3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hp2_4]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
    (hs.w6_rw hkp hp hst1_ok.1 hst1_ok.2) (by simp only [p3, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hp2_mem _).trans hfr_s)
  let p4 := (p3.setReg .x6 (BitVec.ofNat 64 s_len)).setPC (pcAt 6446)
  have cLdTop := w6_step_ld (regions := regs) (by decide) .x7 .x4 _
    (w6_code_solveBlock_p4_at cfg 6446 156 rfl (by decide) _ rfl) p4 rfl
    (addr := w6StackAddr heap (sp - 1) 2) (val := if isTop then 1#64 else 0#64)
    (by simp only [p4, p3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hp2_4]; exact ca_stack_field_eq heap (sp - 1) 2 (by decide))
    (hs.w6_rw hkp hp hst2_ok.1 hst2_ok.2) (by simp only [p4, p3, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hp2_mem _).trans hfr_top)
  let p5 := (p4.setReg .x7 (if isTop then 1#64 else 0#64)).setPC (pcAt 6447)
  have cSdPos := w6_step_sd (regions := regs) (by decide) .x28 .x5 _
    (w6_code_solveBlock_p4_at cfg 6447 157 rfl (by decide) _ rfl) p5 rfl
    (addr := w6CtrlAddr heap CTRL_CUR_POS) (val := BitVec.ofNat 64 pos)
    (by simp only [p5, p4, p3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hp2_keep .x28 (Or.inl rfl), hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide))
    (by simp only [p5, p4, p3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let p6 := (p5.setMem (w6CtrlAddr heap CTRL_CUR_POS) (BitVec.ofNat 64 pos)).setPC (pcAt 6448)
  have cSdS := w6_step_sd (regions := regs) (by decide) .x28 .x6 _
    (w6_code_solveBlock_p4_at cfg 6448 158 rfl (by decide) _ rfl) p6 rfl
    (addr := w6CtrlAddr heap CTRL_CUR_S) (val := BitVec.ofNat 64 s_len)
    (by simp only [p6, p5, p4, p3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hp2_keep .x28 (Or.inl rfl), hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_S (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_S * 8) (by decide) (by decide))
    (by simp only [p6, p5, p4, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let p7 := (p6.setMem (w6CtrlAddr heap CTRL_CUR_S) (BitVec.ofNat 64 s_len)).setPC (pcAt 6449)
  have cSdTop := w6_step_sd (regions := regs) (by decide) .x28 .x7 _
    (w6_code_solveBlock_p4_at cfg 6449 159 rfl (by decide) _ rfl) p7 rfl
    (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := if isTop then 1#64 else 0#64)
    (by simp only [p7, p6, p5, p4, p3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hp2_keep .x28 (Or.inl rfl), hx28]; exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide))
    (by simp only [p7, p6, p5, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let p8 := (p7.setMem (w6CtrlAddr heap CTRL_CUR_IS_TOP) (if isTop then 1#64 else 0#64)).setPC (pcAt 6450)
  have cJalP := w6_step_jal_x1 (regions := regs) (target := LBL_fn_fp128_prep) (by decide) (BitVec.ofNat 21 2087424)
    (w6_code_solveBlock_p4_at cfg 6450 160 rfl (by decide) _ rfl) p8 rfl (by decide)
  let pCall := (p8.setReg .x1 (pcAt 6451)).setPC (pcAt LBL_fn_fp128_prep)
  have hp5_mem : p5.mem = s.mem := by simp only [p5, p4, p3, mem_setPC, mem_setReg_eq, hp2_mem]
  have hpC_mem : pCall.mem = (p7.setMem (w6CtrlAddr heap CTRL_CUR_IS_TOP) (if isTop then 1#64 else 0#64)).mem := by
    simp only [pCall, p8, mem_setPC, mem_setReg_eq]
  have hfw_pC : W6OnlyWrites heap s pCall (fun off => off ∈ ([CTRL_CUR_POS * 8, CTRL_CUR_S * 8, CTRL_CUR_IS_TOP * 8] : List Nat)) :=
    (W6OnlyWrites.of_mem_eq hp5_mem).trans
      ((W6OnlyWrites.setMem_ctrl (idx := CTRL_CUR_POS) (by decide) (by simp)).trans
        ((W6OnlyWrites.of_mem_eq (mem_setPC _ _)).trans
          ((W6OnlyWrites.setMem_ctrl (idx := CTRL_CUR_S) (by decide) (by simp)).trans
            ((W6OnlyWrites.of_mem_eq (mem_setPC _ _)).trans
              ((W6OnlyWrites.setMem_ctrl (idx := CTRL_CUR_IS_TOP) (by decide) (by simp)).trans
                (W6OnlyWrites.of_mem_eq hpC_mem))))))
  have hpc_pos : pCall.getMem (w6CtrlAddr heap CTRL_CUR_POS) = BitVec.ofNat 64 pos := by
    simp only [pCall, p8, p7, p6, getMem_setPC, getMem_setReg]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide : CTRL_CUR_POS < 64) (by decide : CTRL_CUR_IS_TOP < 64) (by decide) hsp_lt),
      getMem_setPC, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide : CTRL_CUR_POS < 64) (by decide : CTRL_CUR_S < 64) (by decide) hsp_lt),
      getMem_setPC, MachineState.getMem_setMem_eq]
  have hpc_s : pCall.getMem (w6CtrlAddr heap CTRL_CUR_S) = BitVec.ofNat 64 s_len := by
    simp only [pCall, p8, p7, getMem_setPC, getMem_setReg]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide : CTRL_CUR_S < 64) (by decide : CTRL_CUR_IS_TOP < 64) (by decide) hsp_lt),
      getMem_setPC, MachineState.getMem_setMem_eq]
  have hpc_top : pCall.getMem (w6CtrlAddr heap CTRL_CUR_IS_TOP) = if isTop then 1#64 else 0#64 := by
    simp only [pCall, p8, getMem_setPC, getMem_setReg, MachineState.getMem_setMem_eq]
  have hpC_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → pCall.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl|rfl|rfl <;>
      (simp only [pCall, p8, p7, p6, p5, p4, p3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hp2_keep _ (by simp))
  -- 2. Call `w6_fp128_prep_at`!
  obtain ⟨q0, stP, cyP, R_man, R_exp, s_eff, cPrep, hq0_pc, hq0_28, hq0_29, hq0_30, hfwP,
    hq0_rman, hq0_rexp, hq0_seff, hse1, hse_le, hRm_ge, hRe_bd, ⟨⟨r_best, hrb1, hrb_le, htop_rb, hR0_lo, hR0_hi⟩, hR0_all⟩,
    hdrop_tail, hlast_lo, hlast_2R, hB_spec, hM_spec, hstP, hcyP⟩ :=
    w6_fp128_prep_at hs hkp hp pos s_len (by omega) (by omega) (by omega) isTop vals hD_pos_vals
      (fun a' b' h1 h2 => by
        rw [show pos + a' + 1 = pos + (a' + 1) by omega, show pos + b' + 1 = pos + (b' + 1) by omega,
          hD_val (a' + 1) (by omega), hD_val a' (by omega), hD_val (b' + 1) (by omega), hD_val b' (by omega)]
        have h19 := hdrop_19 a' b' h1 h2
        have hpow_le : (2 : ℝ) ^ (if s_len ≤ 52 then 23 else 20 : Nat) ≤ (2 : ℝ) ^ (80 : Int) := by split_ifs <;> norm_num
        have hnn : (0 : ℝ) ≤ ((D st0 ⟨pos + (b' + 1), by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + b', by omega⟩ : Int) : ℝ) :=
          div_nonneg (hD_pos_R (b' + 1) (by omega)).le (hD_pos_R b' (by omega)).le
        simpa only [show pos + a' + 1 = pos + (a' + 1) by omega, show pos + b' + 1 = pos + (b' + 1) by omega] using
          h19.trans (mul_le_mul_of_nonneg_right hpow_le hnn))
      hsr_vals pCall (pcAt 6451) rfl
      (by simp only [pCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6451)
      ((hpC_keep .x28 (Or.inl rfl)).trans hx28) ((hpC_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
      (hfw_pC.realizes hreal hsp_lt)
      (ca_ce_preserved_of_onlyWrites hfw_pC (fun r _ _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        have : W6_CE_OFF = 9480 := rfl
        rcases h with h|h|h <;> (simp only [CTRL_CUR_POS, CTRL_CUR_S, CTRL_CUR_IS_TOP] at h; omega)) (by omega) hsp_lt hce)
      hpc_pos hpc_s hpc_top
  have hfw_q0 : W6OnlyWrites heap s q0 TailBaseWrites :=
    (hfw_pC.mono (fun _ h => Or.inl h)).trans (hfwP.mono (fun _ h => Or.inr h))
  have hq0_30s : q0.getReg .x30 = s.getReg .x30 := hq0_30.trans (hpC_keep .x30 (Or.inr (Or.inr rfl)))
  let R0 : ℝ := AluFast.f64Val R_man R_exp
  have hR0_pos : 0 < R0 := by
    unfold R0 AluFast.f64Val
    exact mul_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2 ^ 63) hRm_ge) (by positivity)
  have hD_val0 : vals (CellLayout64.Cell.mk .determinant pos) = (D st0 ⟨pos, by omega⟩ : Int) := by
    have h := hD_val 0 (Nat.zero_le _); simpa only [Nat.add_zero] using h
  have hC_rew : ∀ q (hq : q ≤ s_len),
      ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
        ((vals (CellLayout64.Cell.mk .determinant (pos + q)) : ℝ) / (vals (CellLayout64.Cell.mk .determinant pos) : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) =
      C q := fun q hq => by
    dsimp only [C, caC]; rw [dif_pos (by omega), hD_val q hq, hD_val0]
  have hR0_lo' : (1 - (2 : ℝ) ^ (-47 : Int)) * C r_best ≤ R0 := by
    dsimp only at hR0_lo; rwa [hC_rew r_best hrb_le] at hR0_lo
  have hR0_hi' : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C r_best := by
    dsimp only at hR0_hi; rwa [hC_rew r_best hrb_le] at hR0_hi
  have hR0_all' : ∀ q, 1 ≤ q → q ≤ s_len → R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * C q := fun q h1 h2 => by
    have h := hR0_all q h1 h2; dsimp only at h; rwa [hC_rew q h2] at h
  have hdrop_tail' : isTop = false → ∀ q (hq1 : s_eff ≤ q) (hq2 : q < s_len),
      (1 - (2 : ℝ) ^ (-159 : Int)) * R0 ≤
        ((D st0 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ) := fun hf q h1 h2 => by
    have h := hdrop_tail hf q h1 h2
    have hDq1 : vals (CellLayout64.Cell.mk .determinant (pos + q + 1)) = (D st0 ⟨pos + q + 1, by omega⟩ : Int) := by
      have hv := hview.determinant ⟨pos + q + 1, by omega⟩
      simpa only [project, Initializer64.Cell.toLayout, D] using hv
    rw [hDq1, hD_val q (by omega)] at h
    exact h
  have hcy_fr4 : AluFast.aluCycles ca_frame_x4 = 5 ∧ ca_frame_x4.length = 5 := ⟨by decide, rfl⟩
  have cToQ0 := (((((((((c0.trans c1).trans cLdPos).trans cLdS).trans cLdTop).trans cSdPos).trans cSdS).trans cSdTop).trans cJalP).trans cPrep)
  have hprep_bd : stP ≤ W6_C_PREP ∧ cyP ≤ W6_C_PREP := by
    have h48 : 4800 * s_len * s_len ≤ 4800 * 169 * 169 := Nat.mul_le_mul (Nat.mul_le_mul_left 4800 (by omega : s_len ≤ 169)) (by omega : s_len ≤ 169)
    unfold W6_C_PREP; omega
  -- Helper: fast `sb_ret` exit from any state `u` at `pcAt 6538` with `u.mem = q0.mem`!
  have hFastExit : ∀ (u : State), u.pc = pcAt 6538 → u.mem = q0.mem →
      u.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) →
      u.getReg .x29 = BitVec.ofNat 64 heap →
      u.getReg .x30 = s.getReg .x30 →
      (isTop = true → ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤
        (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len) →
      (isTop = false → ∀ v : Fin s_len → Int, (∃ r : Fin s_len, v r ≠ 0) →
        ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + (1 : ℝ) / 16384) * (projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) : ℝ)) →
      ∃ t, Cps (w6Image cfg) regs u t 9 9 ∧
        t.pc = retPC ∧ t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s.getReg .x30 ∧
        Realizes t heap vals ∧ Controller64.NativeView (project vals) st0 ∧
        TargetBounds.Boundary st0 ∧ CellLovasz64.Constants vals ∧
        PrefixSizeReduced st0.b (pos + s_len) ∧
        (∀ bound (hb1 : pos + s_len ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b st0.b pos (bound - pos)) ∧
        Hex.GramSchmidt.Int.gramDet st0.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
        (∀ v, Hex.Matrix.memLattice st0.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
        (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st0 j = D st0 j) ∧
        D st0 ⟨pos + 1, by omega⟩ ≤ D st0 ⟨pos + 1, by omega⟩ ∧
        (isTop = true → ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len) ∧
        (isTop = false → ∀ v : Fin s_len → Int, (∃ r : Fin s_len, v r ≠ 0) →
          ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤
            (1 + (1 : ℝ) / 16384) * (projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) : ℝ)) ∧
        t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
        (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
        (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
          (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
           (W6_STACK_OFF ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
          t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) := by
    intro u hpcu hum hu28 hu29 hu30 htop_ok hinner_ok
    have hsp_u : u.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp :=
      (enum_getMem_of_mem_eq hum _).trans ((hfw_q0.read_ctrl (idx := CTRL_SP) (by decide) (hTB_pres _ (Or.inl (by simp))) hsp_lt).trans hsp_m)
    have hst8_ok := ca_stack_off_ok (sp1 := sp - 1) (field := 8) (by omega) (by decide)
    have hret_u : u.getMem (w6StackAddr heap (sp - 1) 8) = retPC :=
      (enum_getMem_of_mem_eq hum _).trans ((hfw_q0.read_w6 hst8_ok.1 hst8_ok.2
        (hTB_pres _ (Or.inr (Or.inl ⟨by omega, by rw [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl]; omega⟩))) hsp_lt).trans hfr_ret)
    obtain ⟨t, cRet, ht_pc, ht_28, ht_29, ht_30, hfwRet, ht_sp⟩ :=
      w6_sb_ret_at hs hkp hp hsp1 hsp6 u retPC hpcu hu28 hsp_u hret_u hret_even
    have hfwAll : W6OnlyWrites heap s t (fun off => TailBaseWrites off ∨ off = CTRL_SP * 8) :=
      (hfw_q0.mono (fun _ h => Or.inl h)).trans ((W6OnlyWrites.of_mem_eq hum).trans (hfwRet.mono (fun _ h => Or.inr h)))
    exact ⟨t, cRet, ht_pc, ht_28.trans hu28, ht_29.trans hu29, ht_30.trans hu30,
      hfwAll.realizes hreal hsp_lt, hview, hbdry, hconst, hred0,
      fun bound hb1 hb2 => BlockSubspaceSpan.refl st0.b pos (bound - pos) (by omega),
      rfl, fun _ => Iff.rfl, fun _ _ => rfl, le_rfl, htop_ok, hinner_ok, ht_sp,
      fun sl hsl => hfwAll.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
      fun off h1 h2 h3 => hfwAll.read_w6 h1 h2 (by
        rintro (htb | hsp_eq)
        · exact hTB_pres off (by
            rcases h3 with h3 | h3 | h3
            · exact Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢; rcases h3 with h|h|h|h|h <;> simp [h])
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr h3)) htb
        · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with rfl|rfl|rfl|rfl|rfl <;> revert hsp_eq <;> decide
          · have : W6_STACK_OFF = 512 := rfl; unfold CTRL_SP at hsp_eq; omega
          · have : W6_CE_OFF = 9480 := rfl; unfold CTRL_SP at hsp_eq; omega) hsp_lt⟩
  -- 3. `6451..6453`: check `s_eff ≤ 1` (`BGE x3, x2, 6538`)!
  have cLdSe := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (w6_code_solveBlock_p4_at cfg 6451 161 rfl (by decide) _ rfl) q0 hq0_pc
    (addr := w6CtrlAddr heap CTRL_S_EFF) (val := BitVec.ofNat 64 s_eff)
    (by rw [hq0_28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
    (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide)) hq0_seff
  let q1 := (q0.setReg .x2 (BitVec.ofNat 64 s_eff)).setPC (pcAt 6452)
  have cOne := w6_step_addi (regions := regs) (by decide) .x3 .x0 _
    (w6_code_solveBlock_p4_at cfg 6452 162 rfl (by decide) _ rfl) q1 rfl
    (val := BitVec.ofNat 64 1) (by simp only [q1, getReg_setPC, getReg_x0]; decide)
  let q2 := (q1.setReg .x3 (BitVec.ofNat 64 1)).setPC (pcAt 6453)
  by_cases hse1_eq : s_eff ≤ 1
  · -- Fast exit `s_eff = 1` (`6453 → 6538 → retPC`)!
    have hs1e : s_eff = 1 := by omega
    have cBr := w6_step_bge_ge (regions := regs) (target := 6538) (by decide) .x3 .x2 _
      (w6_code_solveBlock_p4_at cfg 6453 163 rfl (by decide) _ rfl) q2 rfl
      (by simp only [q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
    obtain ⟨t, cRet, hpost⟩ := hFastExit (q2.setPC (pcAt 6538)) rfl
      (by simp only [q2, q1, mem_setPC, mem_setReg_eq])
      (by simp only [q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_28)
      (by simp only [q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_29)
      (by simp only [q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_30s)
      (fun htopT => by
        have hrb_1 : r_best = 1 := by have := htop_rb htopT; omega
        have hC1_eq : C 1 = ((4097 : ℝ) / 4096) ^ 2 *
            (((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) := by
          dsimp only [C, caC]; rw [dif_pos (by omega)]
          have hg1 : ((gammaBarRatCE180 1 : Rat) : ℝ) = 1 := by
            unfold gammaBarRatCE180; rw [show gammaBarCENum180 1 = 100000 by decide]; norm_num
          rw [hg1, mul_one]; simp only [Nat.cast_one, div_one, Real.rpow_one, Nat.add_zero]
        have hC1_le : C 1 ≤ ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len := by
          have h1 := hR0_lo'.trans (hR0_all' s_len (by omega) le_rfl)
          rw [hrb_1] at h1
          have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int) := by norm_num
          rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith only [h1]
        have h257 : (1 : ℝ) ≤ ((4097 : ℝ) / 4096) ^ 2 := by norm_num
        have hb_nn : (0 : ℝ) ≤ ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) :=
          div_nonneg (hD_pos_R 1 (by omega)).le (hD_pos_R 0 (Nat.zero_le _)).le
        have hC1_ge : ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤ C 1 := by
          rw [hC1_eq]; nlinarith only [h257, hb_nn]
        have h17 : (1 : ℝ) ≤ 1 + 45 * (2 : ℝ) ^ (-16 : Int) := by norm_num
        have hC_nn : 0 ≤ ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len := by
          have h1 : 0 ≤ C 1 := hb_nn.trans hC1_ge; linarith only [h1, hC1_le]
        nlinarith only [hC1_ge, hC1_le, h17, hC_nn])
      (fun htopF v ⟨r_nz, hr_nz⟩ => by
        -- `w6_inner_short_exists_in_seff` at `s_eff = 1` gives `b_sq 0 ≤ (1 - 2^{-159}) * R0 ≤ b_q^{*2}` for all `q ≥ 1`!
        let Dfun : Nat → ℝ := fun q => if hq : q ≤ s_len then ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
        let μfun : Nat → Nat → ℝ := fun j i => if hj : j < s_len then if hi : i < s_len then
          ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) else 0 else 0
        have hex1 := w6_inner_short_exists_in_seff (s_eff := 1) (s_len := s_len) (r_best := r_best)
          (D := Dfun) (μ := μfun) (R0 := R0) le_rfl (by omega) (by omega) hrb1 hrb_le hR0_pos
          (fun q hq => by dsimp only [Dfun]; rw [dif_pos hq]; exact hD_pos_R q hq)
          (fun i hi => by dsimp only [μfun]; rw [dif_pos (by omega), dif_pos (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one])
          (by dsimp only [Dfun]; rw [dif_pos hrb_le, dif_pos (Nat.zero_le _)]
              simpa only [C, caC, dif_pos (by omega : pos + r_best ≤ n), Nat.add_zero, mul_assoc] using hR0_lo')
          (fun q hq1 hq2 => by
            dsimp only [Dfun]; rw [dif_pos (by omega), dif_pos (by omega)]
            simpa only [show pos + (q + 1) = pos + q + 1 by omega] using hdrop_tail' htopF q (by omega) hq2)
        obtain ⟨w0, ⟨l0, hl0, hw0_nz⟩, hw0_le⟩ := hex1
        have hl0_eq : l0 = 0 := by omega
        subst hl0_eq
        simp only [Finset.Ico_eq_empty (by decide : ¬ 1 < 1), Finset.sum_empty, add_zero,
          show Finset.Ico 0 1 = {0} by decide, Finset.sum_singleton] at hw0_le
        dsimp only [Dfun] at hw0_le
        rw [dif_pos (by omega), dif_pos (Nat.zero_le _)] at hw0_le
        simp only [Nat.add_zero, Nat.zero_add] at hw0_le
        have hw1 : (1 : ℝ) ≤ (w0 0 : ℝ) ^ 2 := by
          have : (1 : Int) ≤ (w0 0) ^ 2 := by rcases lt_or_gt_of_ne hw0_nz with h | h <;> nlinarith only [h]
          exact_mod_cast this
        have hb0_le_R : ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤ (1 - (2 : ℝ) ^ (-159 : Int)) * R0 := by
          have hb_nn : 0 ≤ ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) :=
            div_nonneg (hD_pos_R 1 (by omega)).le (hD_pos_R 0 (Nat.zero_le _)).le
          nlinarith only [hw0_le, hw1, hb_nn]
        -- Highest nonzero coordinate `qFin` of `v` gives `‖π(v)‖^2 ≥ b_{qFin}^{*2} ≥ b_0^{*2}`!
        have hne_S : (Finset.univ.filter (fun u : Fin s_len => v u ≠ 0)).Nonempty :=
          ⟨r_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_nz⟩⟩
        let qFin : Fin s_len := (Finset.univ.filter (fun u : Fin s_len => v u ≠ 0)).max' hne_S
        have hq_nz : v qFin ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne_S)).2
        have hq_hi : ∀ u : Fin s_len, qFin.1 < u.1 → v u = 0 := fun u hu => by
          by_contra hnz; exact Nat.not_lt_of_ge (Fin.le_def.mp (Finset.le_max' _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnz⟩))) hu
        let v' : Nat → Int := fun l => if hl : l < s_len then v ⟨l, hl⟩ else 0
        have hproj_v' : projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) =
            projectedNormSq st0.b pos (pos + s_len) (fun u => v' u.1) :=
          congrArg (projectedNormSq st0.b pos (pos + s_len))
            (funext fun u => by dsimp only [v']; rw [dif_pos (by omega)])
        have hp_ge_bq : ((D st0 ⟨pos + qFin.1 + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + qFin.1, by omega⟩ : Int) : ℝ) ≤
            (projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) : ℝ) := by
          rw [hproj_v']
          exact ca_proj_ge_bsq hbdry (by omega) hstop qFin.isLt v'
            (by dsimp only [v']; rw [dif_pos qFin.isLt]; exact hq_nz)
            (fun j hj1 hj2 => by dsimp only [v']; rw [dif_pos hj2]; exact hq_hi ⟨j, hj2⟩ hj1)
        have hb0_le_bq : ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤
            ((D st0 ⟨pos + qFin.1 + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + qFin.1, by omega⟩ : Int) : ℝ) := by
          by_cases hq0 : qFin.1 = 0
          · simp [hq0]
          · exact hb0_le_R.trans (hdrop_tail' htopF qFin.1 (by omega) qFin.isLt)
        have h14 : (1 : ℝ) ≤ 1 + (1 : ℝ) / 16384 := by norm_num
        have hp_nn : 0 ≤ (projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) : ℝ) :=
          (div_nonneg (hD_pos_R 1 (by omega)).le (hD_pos_R 0 (Nat.zero_le _)).le).trans (hb0_le_bq.trans hp_ge_bq)
        nlinarith only [hb0_le_bq, hp_ge_bq, h14, hp_nn])
    exact Or.inr ⟨t, _, _, vals, st0, (((cToQ0.trans cLdSe).trans cOne).trans cBr).trans cRet,
      hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1,
      hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.1,
      hpost.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      by omega, by omega⟩
  · -- `2 ≤ s_eff`! Advance `6453 → 6454`, check TOP fast-exit (`6454..6463`), then reach `sb_chk_sync` (`6464`)!
    have hse2 : 2 ≤ s_eff := by omega
    have cBrSe := w6_step_bge_lt (regions := regs) (by decide) .x3 .x2 _
      (w6_code_solveBlock_p4_at cfg 6453 163 rfl (by decide) _ rfl) q2 rfl
      (by simp only [q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true (by omega))
    have htop_q0 : q0.getMem (w6CtrlAddr heap CTRL_CUR_IS_TOP) = if isTop then 1#64 else 0#64 := by
      rw [hfwP.read_ctrl (idx := CTRL_CUR_IS_TOP) (by decide)
        (by unfold PrepWrites; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | ⟨h1, _⟩)
            · rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> revert h <;> decide
            · rw [show W6_B_OFF = 10928 from rfl] at h1; unfold CTRL_CUR_IS_TOP at h1; omega) hsp_lt]
      exact hpc_top
    have cLdTop2 := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_solveBlock_p4_at cfg 6454 164 rfl (by decide) _ rfl) (q2.setPC (pcAt 6454)) rfl
      (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := if isTop then 1#64 else 0#64)
      (by simp only [q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hq0_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide))
      (by simp only [q2, q1, getMem_setPC, getMem_setReg]; exact htop_q0)
    let q3 := ((q2.setPC (pcAt 6454)).setReg .x3 (if isTop then 1#64 else 0#64)).setPC (pcAt 6455)
    -- Either TOP fast-exits at `6463 → 6538`, OR we reach `pcAt 6464` (`sb_chk_sync`) with `R0 ≤ 2 * b_sq 0`!
    have hReachSync : (isTop = true ∧ unpackB56Exp (q0.getMem (w6BAddr heap 0)) < 0 ∧
        ∃ u stT cyT, Cps (w6Image cfg) regs q3 u stT cyT ∧ u.pc = pcAt 6538 ∧ u.mem = q0.mem ∧
          u.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧ u.getReg .x29 = BitVec.ofNat 64 heap ∧
          u.getReg .x30 = s.getReg .x30 ∧ stT ≤ 10 ∧ cyT ≤ 10) ∨
        (R0 ≤ 2 * (((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) ∧
         ∃ u stT cyT, Cps (w6Image cfg) regs q3 u stT cyT ∧ u.pc = pcAt 6464 ∧ u.mem = q0.mem ∧
           u.getReg .x2 = BitVec.ofNat 64 s_eff ∧
           u.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧ u.getReg .x29 = BitVec.ofNat 64 heap ∧
           u.getReg .x30 = s.getReg .x30 ∧ stT ≤ 10 ∧ cyT ≤ 10) := by
      cases htop : isTop with
      | false =>
        have cBeq := w6_step_beq_eq (regions := regs) (target := 6464) (by decide) .x3 .x0 _
          (w6_code_solveBlock_p4_at cfg 6455 165 rfl (by decide) _ rfl) q3 rfl
          (by simp only [q3, htop, Bool.false_eq_true, ↓reduceIte, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq]) (by decide)
        refine Or.inr ⟨?_, q3.setPC (pcAt 6464), 1, 1, cBeq, rfl,
          by simp only [q3, q2, q1, mem_setPC, mem_setReg_eq],
          by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_28,
          by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_29,
          by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_30s, by decide, by decide⟩
        have hC1 := hR0_all' 1 le_rfl (by omega)
        have hC1_eq : C 1 = ((4097 : ℝ) / 4096) ^ 2 *
            (((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) := by
          dsimp only [C, caC]; rw [dif_pos (by omega)]
          have hg1 : ((gammaBarRatCE180 1 : Rat) : ℝ) = 1 := by
            unfold gammaBarRatCE180; rw [show gammaBarCENum180 1 = 100000 by decide]; norm_num
          rw [hg1, mul_one]; simp only [Nat.cast_one, div_one, Real.rpow_one, Nat.add_zero]
        rw [hC1_eq] at hC1
        have hcoef : (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤ 2 := by norm_num
        have hb_nn : 0 ≤ ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) :=
          div_nonneg (hD_pos_R 1 (by omega)).le (hD_pos_R 0 (Nat.zero_le _)).le
        nlinarith only [hC1, hcoef, hb_nn]
      | true =>
        have cBeq := w6_step_beq_ne (regions := regs) (by decide) .x3 .x0 _
          (w6_code_solveBlock_p4_at cfg 6455 165 rfl (by decide) _ rfl) q3 rfl
          (by simp only [q3, htop, ↓reduceIte, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq]; decide)
        have cB0p := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6456)
          ca_b0_ptr_x4 (by decide) (w6_code_slice_solveBlock_p4 cfg 166 3 (by decide) _ ca_b0_ptr_x4_eq) (by decide) (q3.setPC (pcAt 6456)) rfl
        obtain ⟨q4, hq4_def⟩ : ∃ q4 : State, q4 = (AluFast.execAluList (q3.setPC (pcAt 6456)) ca_b0_ptr_x4).setPC (pcAt 6459) := ⟨_, rfl⟩
        change Cps _ _ _ ((AluFast.execAluList (q3.setPC (pcAt 6456)) ca_b0_ptr_x4).setPC (pcAt 6459)) _ _ at cB0p; rw [← hq4_def] at cB0p
        have hq4_mem : q4.mem = q0.mem := by rw [hq4_def, mem_setPC, AluFast.mem_execAluList]; simp only [q3, q2, q1, mem_setPC, mem_setReg_eq]
        have hq4_4 : q4.getReg .x4 = w6BAddr heap 0 := by
          rw [hq4_def]; simp only [ca_b0_ptr_x4, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
            AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
          simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hq0_28]
          exact ca_b_base_eq heap
        have hq4_keep : ∀ r, r = .x2 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → q4.getReg r = q3.getReg r := fun r hr => by
          rw [hq4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl <;> decide), getReg_setPC]
        let b0w := q0.getMem (w6BAddr heap 0)
        have hb0_spec := hB_spec 0 (by omega)
        have hbok0 := ca_b_off_ok (idx := 0) (by decide)
        have cLdB0 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _
          (w6_code_solveBlock_p4_at cfg 6459 169 rfl (by decide) _ rfl) q4 (by rw [hq4_def, pc_setPC])
          (addr := w6BAddr heap 0) (val := b0w)
          (by rw [hq4_4, signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
          (hs.w6_rw hkp hp hbok0.1 hbok0.2) (enum_getMem_of_mem_eq hq4_mem _)
        let q5 := (q4.setReg .x5 b0w).setPC (pcAt 6460)
        have cNz := w6_step_beq_ne (regions := regs) (by decide) .x5 .x0 _
          (w6_code_solveBlock_p4_at cfg 6460 170 rfl (by decide) _ rfl) q5 rfl
          (by simp only [q5, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hb0_spec.1)
        have cExp := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6461)
          ca_b0_exp_x5 (by decide) (w6_code_slice_solveBlock_p4 cfg 171 2 (by decide) _ ca_b0_exp_x5_eq) (by decide) (q5.setPC (pcAt 6461)) rfl
        obtain ⟨q6, hq6_def⟩ : ∃ q6 : State, q6 = (AluFast.execAluList (q5.setPC (pcAt 6461)) ca_b0_exp_x5).setPC (pcAt 6463) := ⟨_, rfl⟩
        change Cps _ _ _ ((AluFast.execAluList (q5.setPC (pcAt 6461)) ca_b0_exp_x5).setPC (pcAt 6463)) _ _ at cExp; rw [← hq6_def] at cExp
        have hq6_mem : q6.mem = q0.mem := by rw [hq6_def, mem_setPC, AluFast.mem_execAluList]; simp only [q5, mem_setPC, mem_setReg_eq, hq4_mem]
        have hq6_5_int : (q6.getReg .x5).toInt = unpackB56Exp b0w := by
          rw [hq6_def]; simp only [ca_b0_exp_x5, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
            AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
          simp only [q5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl
        have hq6_keep : ∀ r, r = .x2 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → q6.getReg r = q3.getReg r := fun r hr => by
          rw [hq6_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl <;> decide)]
          rcases hr with rfl|rfl|rfl|rfl <;> (simp only [q5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq4_keep _ (by simp))
        have hcy_t : AluFast.aluCycles ca_b0_ptr_x4 = 3 ∧ ca_b0_ptr_x4.length = 3 ∧
            AluFast.aluCycles ca_b0_exp_x5 = 2 ∧ ca_b0_exp_x5.length = 2 := ⟨by decide, rfl, by decide, rfl⟩
        by_cases hneg : unpackB56Exp b0w < 0
        · have cBlt := w6_step_blt_lt (regions := regs) (target := 6538) (by decide) .x5 .x0 _
            (w6_code_solveBlock_p4_at cfg 6463 173 rfl (by decide) _ rfl) q6 (by rw [hq6_def, pc_setPC])
            (by rw [getReg_x0, BitVec.slt, hq6_5_int, BitVec.toInt_zero]; exact decide_eq_true hneg) (by decide)
          refine Or.inl ⟨rfl, hneg, q6.setPC (pcAt 6538), _, _, ((((cBeq.trans cB0p).trans cLdB0).trans cNz).trans cExp).trans cBlt,
            rfl, (mem_setPC _ _).trans hq6_mem,
            (getReg_setPC _ _ _).trans ((hq6_keep .x28 (by simp)).trans (by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_28)),
            (getReg_setPC _ _ _).trans ((hq6_keep .x29 (by simp)).trans (by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_29)),
            (getReg_setPC _ _ _).trans ((hq6_keep .x30 (by simp)).trans (by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_30s)),
            by rw [hcy_t.2.1, hcy_t.2.2.2]; decide, by rw [hcy_t.1, hcy_t.2.2.1]; decide⟩
        · have cBlt := w6_step_blt_ge (regions := regs) (by decide) .x5 .x0 _
            (w6_code_solveBlock_p4_at cfg 6463 173 rfl (by decide) _ rfl) q6 (by rw [hq6_def, pc_setPC])
            (by rw [getReg_x0, BitVec.slt, hq6_5_int, BitVec.toInt_zero]; exact decide_eq_false hneg)
          refine Or.inr ⟨?_, q6.setPC (pcAt 6464), _, _, ((((cBeq.trans cB0p).trans cLdB0).trans cNz).trans cExp).trans cBlt,
            rfl, (mem_setPC _ _).trans hq6_mem,
            (getReg_setPC _ _ _).trans ((hq6_keep .x2 (by simp)).trans (by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])),
            (getReg_setPC _ _ _).trans ((hq6_keep .x28 (by simp)).trans (by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_28)),
            (getReg_setPC _ _ _).trans ((hq6_keep .x29 (by simp)).trans (by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_29)),
            (getReg_setPC _ _ _).trans ((hq6_keep .x30 (by simp)).trans (by simp only [q3, q2, q1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq0_30s)),
            by rw [hcy_t.2.1, hcy_t.2.2.2]; decide, by rw [hcy_t.1, hcy_t.2.2.1]; decide⟩
          have hb0_hi := hb0_spec.2.2.2
          rw [show pos + 0 + 1 = pos + 1 from rfl, show pos + 0 = pos from rfl, hD_val 1 (by omega), hD_val0] at hb0_hi
          exact w6_R0_le_2b0_of_exp_nonneg hb0_spec.1 hb0_spec.2.1 (not_lt.mp hneg) hR0_pos hb0_hi
    rcases hReachSync with ⟨htopT, hneg, uFe, stFe, cyFe, cFe, huF_pc, huF_mem, huF_28, huF_29, huF_30, hstFe, hcyFe⟩ |
        ⟨hR0_le_2b0, uSy, stSy, cySy, cSy, huS_pc, huS_mem, huS_2, huS_28, huS_29, huS_30, hstSy, hcySy⟩
    · -- TOP fast-exit (`exp(B[0]) < 0` ⇒ `b_0^{*2} < R0 / (1 - 2^{-54}) ≤ (1 + 2^{-17}) * R0`)!
      obtain ⟨t, cRet, hpost⟩ := hFastExit uFe huF_pc huF_mem huF_28 huF_29 huF_30
        (fun _ => by
          have hb0_spec := hB_spec 0 (by omega)
          have hb0_lo := hb0_spec.2.2.1
          rw [show pos + 0 + 1 = pos + 1 from rfl, show pos + 0 = pos from rfl, hD_val 1 (by omega), hD_val0] at hb0_lo
          exact ca_top_fast_exit_ineq hR0_pos hb0_spec.1 hneg hb0_lo (hR0_all' s_len (by omega) le_rfl))
        (fun h => absurd htopT (by simp [h]))
      exact Or.inr ⟨t, _, _, vals, st0, (((((cToQ0.trans cLdSe).trans cOne).trans cBrSe).trans cLdTop2).trans cFe).trans cRet,
        hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1,
        hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.1,
        hpost.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        by omega, by omega⟩
    · -- 4. `sb_chk_sync` (`6464..6475`): check `b_prev ≠ 0 ∧ s_eff < s_len`!
      have cToSy := ((((cToQ0.trans cLdSe).trans cOne).trans cBrSe).trans cLdTop2).trans cSy
      have hsp_sy : uSy.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp :=
        (enum_getMem_of_mem_eq huS_mem _).trans ((hfw_q0.read_ctrl (idx := CTRL_SP) (by decide) (hTB_pres _ (Or.inl (by simp))) hsp_lt).trans hsp_m)
      have cLdSp := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
        (w6_code_solveBlock_p4_at cfg 6464 174 rfl (by decide) _ rfl) uSy huS_pc
        (addr := w6CtrlAddr heap CTRL_SP) (val := BitVec.ofNat 64 sp)
        (by rw [huS_28]; exact w6_ctrl_addr_eq heap CTRL_SP (by decide))
        (hs.w6_rw hkp hp (off := CTRL_SP * 8) (by decide) (by decide)) hsp_sy
      let sy1 := (uSy.setReg .x3 (BitVec.ofNat 64 sp)).setPC (pcAt 6465)
      have cFr5 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6465)
        ca_frame_x5 (by decide) (w6_code_slice_solveBlock_p4 cfg 175 5 (by decide) _ ca_frame_x5_eq) (by decide) sy1 rfl
      obtain ⟨sy2, hsy2_def⟩ : ∃ sy2 : State, sy2 = (AluFast.execAluList sy1 ca_frame_x5).setPC (pcAt 6470) := ⟨_, rfl⟩
      change Cps _ _ _ ((AluFast.execAluList sy1 ca_frame_x5).setPC (pcAt 6470)) _ _ at cFr5; rw [← hsy2_def] at cFr5
      have hsy2_mem : sy2.mem = q0.mem := by rw [hsy2_def, mem_setPC, AluFast.mem_execAluList]; simp only [sy1, mem_setPC, mem_setReg_eq, huS_mem]
      have hsy2_5 : sy2.getReg .x5 = w6StackAddr heap (sp - 1) 0 := by
        rw [hsy2_def]; simp only [ca_frame_x5, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
          AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 7).toNat = 7 from rfl]
        simp only [sy1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huS_28, ca_ofNat_sub1 hsp1 (by omega)]
        exact ca_frame_base_eq heap (sp - 1) (by omega)
      have hsy2_keep : ∀ r, r = .x2 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → sy2.getReg r = uSy.getReg r := fun r hr => by
        rw [hsy2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl <;> decide)]
        rcases hr with rfl|rfl|rfl|rfl <;> simp only [sy1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      have hst3_ok := ca_stack_off_ok (sp1 := sp - 1) (field := 3) (by omega) (by decide)
      have hbp_sy2 : sy2.getMem (w6StackAddr heap (sp - 1) 3) = BitVec.ofNat 64 b_prev :=
        (enum_getMem_of_mem_eq hsy2_mem _).trans ((hfw_q0.read_w6 hst3_ok.1 hst3_ok.2
          (hTB_pres _ (Or.inr (Or.inl ⟨by omega, by rw [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl]; omega⟩))) hsp_lt).trans hfr_bp)
      have cLdBp := w6_step_ld (regions := regs) (by decide) .x6 .x5 _
        (w6_code_solveBlock_p4_at cfg 6470 180 rfl (by decide) _ rfl) sy2 (by rw [hsy2_def, pc_setPC])
        (addr := w6StackAddr heap (sp - 1) 3) (val := BitVec.ofNat 64 b_prev)
        (by rw [hsy2_5]; exact ca_stack_field_eq heap (sp - 1) 3 (by decide))
        (hs.w6_rw hkp hp hst3_ok.1 hst3_ok.2) hbp_sy2
      let sy3 := (sy2.setReg .x6 (BitVec.ofNat 64 b_prev)).setPC (pcAt 6471)
      have hcy_fr5 : AluFast.aluCycles ca_frame_x5 = 5 ∧ ca_frame_x5.length = 5 := ⟨by decide, rfl⟩
      -- Case split on whether we SHRINK (`b_prev ≠ 0 ∧ s_eff < s_len`) or ENUMERATE!
      by_cases hshr : b_prev ≠ 0 ∧ s_eff < s_len
      · -- **SHRUNK BRANCH** (`6471..6475 → 6250 = sb_local_lll`)!
        have hbp_ne0 : BitVec.ofNat 64 b_prev ≠ 0#64 := by
          intro h; have h1 := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at h1; omega
        have cBeq := w6_step_beq_ne (regions := regs) (by decide) .x6 .x0 _
          (w6_code_solveBlock_p4_at cfg 6471 181 rfl (by decide) _ rfl) sy3 rfl
          (by simp only [sy3, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hbp_ne0)
        have hsy3_mem : sy3.mem = q0.mem := by simp only [sy3, mem_setPC, mem_setReg_eq, hsy2_mem]
        have hs_sy3 : sy3.getMem (w6StackAddr heap (sp - 1) 1) = BitVec.ofNat 64 s_len :=
          (enum_getMem_of_mem_eq hsy3_mem _).trans ((hfw_q0.read_w6 hst1_ok.1 hst1_ok.2
            (hTB_pres _ (Or.inr (Or.inl ⟨by omega, by rw [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl]; omega⟩))) hsp_lt).trans hfr_s)
        have cLdS := w6_step_ld (regions := regs) (by decide) .x7 .x5 _
          (w6_code_solveBlock_p4_at cfg 6472 182 rfl (by decide) _ rfl) (sy3.setPC (pcAt 6472)) rfl
          (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_len)
          (by simp only [sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsy2_5]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
          (hs.w6_rw hkp hp hst1_ok.1 hst1_ok.2) (by rw [getMem_setPC]; exact hs_sy3)
        let sy4 := ((sy3.setPC (pcAt 6472)).setReg .x7 (BitVec.ofNat 64 s_len)).setPC (pcAt 6473)
        have cBge := w6_step_bge_lt (regions := regs) (by decide) .x2 .x7 _
          (w6_code_solveBlock_p4_at cfg 6473 183 rfl (by decide) _ rfl) sy4 rfl
          (by simp only [sy4, sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
              rw [hsy2_keep .x2 (Or.inl rfl), huS_2, ca_slt_small (by omega) (by omega)]; exact decide_eq_true hshr.2)
        have cSdS := w6_step_sd (regions := regs) (by decide) .x5 .x2 _
          (w6_code_solveBlock_p4_at cfg 6474 184 rfl (by decide) _ rfl) (sy4.setPC (pcAt 6474)) rfl
          (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_eff)
          (by simp only [sy4, sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsy2_5]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
          (hs.w6_rw hkp hp hst1_ok.1 hst1_ok.2)
          (by simp only [sy4, sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [hsy2_keep .x2 (Or.inl rfl), huS_2])
        let sy5 := ((sy4.setPC (pcAt 6474)).setMem (w6StackAddr heap (sp - 1) 1) (BitVec.ofNat 64 s_eff)).setPC (pcAt 6475)
        have cJal := w6_step_jal_x0 (regions := regs) (target := 6250) (by decide) (BitVec.ofNat 21 2096252)
          (w6_code_solveBlock_p4_at cfg 6475 185 rfl (by decide) _ rfl) sy5 rfl (by decide)
        let tShr := sy5.setPC (pcAt 6250)
        have hsy4_mem : (sy4.setPC (pcAt 6474)).mem = q0.mem := by simp only [sy4, mem_setPC, mem_setReg_eq, hsy3_mem]
        have htShr_mem : tShr.mem = ((sy4.setPC (pcAt 6474)).setMem (w6StackAddr heap (sp - 1) 1) (BitVec.ofNat 64 s_eff)).mem := by
          simp only [tShr, sy5, mem_setPC]
        have hfwShr : W6OnlyWrites heap s tShr (fun off => TailBaseWrites off ∨ off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8) :=
          (hfw_q0.mono (fun _ h => Or.inl h)).trans
            ((W6OnlyWrites.of_mem_eq hsy4_mem).trans
              ((W6OnlyWrites.setMem_w6 (P := fun off => TailBaseWrites off ∨ off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8)
                  (off := W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8) hst1_ok.1 hst1_ok.2 (Or.inr rfl)).trans
                (W6OnlyWrites.of_mem_eq htShr_mem)))
        have hShr_pres : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
            off ≠ W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8 →
            (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8, CTRL_SP * 8] : List Nat) ∨
             (W6_STACK_OFF ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
            tShr.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off h1 h2 hne h3 =>
          hfwShr.read_w6 h1 h2 (by rintro (htb | heq); exact hTB_pres off h3 htb; exact hne heq) hsp_lt
        have hst8_ok := ca_stack_off_ok (sp1 := sp - 1) (field := 8) (by omega) (by decide)
        refine Or.inl ⟨tShr, _, _, s_eff, hshr.1, hse2, hshr.2,
          (((((((cToSy.trans cLdSp).trans cFr5).trans cLdBp).trans cBeq).trans cLdS).trans cBge).trans cSdS).trans cJal,
          rfl,
          by simp only [tShr, sy5, sy4, sy3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
             exact (hsy2_keep .x28 (Or.inr (Or.inl rfl))).trans huS_28,
          by simp only [tShr, sy5, sy4, sy3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
             exact (hsy2_keep .x29 (Or.inr (Or.inr (Or.inl rfl)))).trans huS_29,
          by simp only [tShr, sy5, sy4, sy3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
             exact (hsy2_keep .x30 (Or.inr (Or.inr (Or.inr rfl)))).trans huS_30,
          hfwShr.realizes hreal hsp_lt,
          (hShr_pres (CTRL_SP * 8) (by decide) (by decide) (by have : W6_STACK_OFF = 512 := rfl; unfold CTRL_SP; omega) (Or.inl (by simp))).trans hsp_m,
          (hShr_pres _ hst0_ok.1 hst0_ok.2 (by omega) (Or.inr (Or.inl ⟨by omega, by rw [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl]; omega⟩))).trans hfr_pos,
          by simp only [tShr, sy5, getMem_setPC, MachineState.getMem_setMem_eq],
          (hShr_pres _ hst2_ok.1 hst2_ok.2 (by omega) (Or.inr (Or.inl ⟨by omega, by rw [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl]; omega⟩))).trans hfr_top,
          (hShr_pres _ hst8_ok.1 hst8_ok.2 (by omega) (Or.inr (Or.inl ⟨by omega, by rw [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl]; omega⟩))).trans hfr_ret,
          fun sl hsl => hfwShr.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
          fun off h1 h2 hne h3 => hShr_pres off h1 h2 hne (by
            rcases h3 with h3 | h3 | h3
            · exact Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢; rcases h3 with h|h|h|h|h <;> simp [h])
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr h3)),
          ?_, ?_, by omega, by omega⟩
        · intro htopT
          have hse_eq_rb : s_eff = r_best := htop_rb htopT
          have h1 := hR0_lo'.trans (hR0_all' s_len (by omega) le_rfl)
          rw [← hse_eq_rb] at h1
          have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int) := by norm_num
          rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith only [h1]
        · intro htopF
          let Dfun : Nat → ℝ := fun q => if hq : q ≤ s_len then ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
          let μfun : Nat → Nat → ℝ := fun j i => if hj : j < s_len then if hi : i < s_len then
            ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) else 0 else 0
          obtain ⟨v0, hv0_nz, hv0_le⟩ := w6_inner_short_exists_in_seff (s_eff := s_eff) (s_len := s_len) (r_best := r_best)
            (D := Dfun) (μ := μfun) (R0 := R0) (by omega) hse_le (by omega) hrb1 hrb_le hR0_pos
            (fun q hq => by dsimp only [Dfun]; rw [dif_pos hq]; exact hD_pos_R q hq)
            (fun i hi => by dsimp only [μfun]; rw [dif_pos (by omega), dif_pos (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one])
            (by dsimp only [Dfun]; rw [dif_pos hrb_le, dif_pos (Nat.zero_le _)]
                simpa only [C, caC, dif_pos (by omega : pos + r_best ≤ n), Nat.add_zero, mul_assoc] using hR0_lo')
            (fun q hq1 hq2 => by
              dsimp only [Dfun]; rw [dif_pos (by omega), dif_pos (by omega)]
              simpa only [show pos + (q + 1) = pos + q + 1 by omega] using hdrop_tail' htopF q hq1 hq2)
          refine ⟨v0, hv0_nz, fun q hq1 hq2 => ?_⟩
          have heq_p : (projectedNormSq st0.b pos (pos + s_eff) (fun u => v0 u.1) : ℝ) =
              ∑ i ∈ Finset.Ico 0 s_eff, (Dfun (i + 1) / Dfun i) *
                ((v0 i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s_eff, μfun l i * (v0 l : ℝ)) ^ 2 := by
            have hmul := enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s_eff)
              hbdry (by omega) (by omega) hR0_pos v0
            rw [← hmul]; unfold enumTruePartial enumTrueResidual; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_Ico] at hi
            dsimp only [Dfun, μfun]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
            have hsum_eq : ∑ l ∈ Finset.Ico (i + 1) s_eff,
                (if hl : pos + l < n then if hi' : pos + i < n then
                  ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + l, hl⟩ ⟨pos + i, hi'⟩ : Rat) : ℝ) else 0 else 0) * (v0 l : ℝ) =
                ∑ l ∈ Finset.Ico (i + 1) s_eff,
                  (if hl : l < s_len then if hi' : i < s_len then
                    ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + l, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) else 0 else 0) * (v0 l : ℝ) := by
              apply Finset.sum_congr rfl; intro l hl; rw [Finset.mem_Ico] at hl
              rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
            have hD_idx : D st0 ⟨pos + (i + 1), by omega⟩ = D st0 ⟨pos + i + 1, by omega⟩ :=
              congrArg (D st0) (Fin.ext (show pos + (i + 1) = pos + i + 1 by omega))
            rw [hsum_eq, hD_idx, ← mul_assoc, mul_div_cancel₀ _ hR0_pos.ne']
          rw [heq_p]; exact hv0_le.trans (hdrop_tail' htopF q hq1 hq2)
      · -- **ENUMERATE BRANCH** (`6471/6473 → 6476 = sb_do_enum → sb_shrink_loop → sb_chk_triv_and_insert → retPC`)!
        have hse_eq_of_bp : b_prev ≠ 0 → s_eff = s_len := fun hbp => by omega
        have hsy3_mem : sy3.mem = q0.mem := by simp only [sy3, mem_setPC, mem_setReg_eq, hsy2_mem]
        have hReachDoEnum : ∃ uDe stD cyD,
            Cps (w6Image cfg) regs sy3 uDe stD cyD ∧ uDe.pc = pcAt 6476 ∧ uDe.mem = q0.mem ∧
            uDe.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
            uDe.getReg .x29 = BitVec.ofNat 64 heap ∧ uDe.getReg .x30 = s.getReg .x30 ∧
            stD ≤ 4 ∧ cyD ≤ 4 := by
          by_cases hbp0 : b_prev = 0
          · subst hbp0
            have cBeq := w6_step_beq_eq (regions := regs) (target := 6476) (by decide) .x6 .x0 _
              (w6_code_solveBlock_p4_at cfg 6471 181 rfl (by decide) _ rfl) sy3 rfl
              (by simp only [sy3, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]) (by decide)
            exact ⟨sy3.setPC (pcAt 6476), 1, 1, cBeq, rfl,
              by simp only [sy3, mem_setPC, mem_setReg_eq, hsy2_mem],
              by simp only [sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hsy2_keep .x28 (by simp)).trans huS_28,
              by simp only [sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hsy2_keep .x29 (by simp)).trans huS_29,
              by simp only [sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hsy2_keep .x30 (by simp)).trans huS_30,
              by decide, by decide⟩
          · have hse_eq : s_eff = s_len := hse_eq_of_bp hbp0
            have hbp_ne0 : BitVec.ofNat 64 b_prev ≠ 0#64 := by
              intro h; have h1 := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at h1; omega
            have cBeq := w6_step_beq_ne (regions := regs) (by decide) .x6 .x0 _
              (w6_code_solveBlock_p4_at cfg 6471 181 rfl (by decide) _ rfl) sy3 rfl
              (by simp only [sy3, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hbp_ne0)
            have hs_sy3 : sy3.getMem (w6StackAddr heap (sp - 1) 1) = BitVec.ofNat 64 s_len :=
              (enum_getMem_of_mem_eq hsy3_mem _).trans ((hfw_q0.read_w6 hst1_ok.1 hst1_ok.2
                (hTB_pres _ (Or.inr (Or.inl ⟨by omega, by rw [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl]; omega⟩))) hsp_lt).trans hfr_s)
            have cLdS := w6_step_ld (regions := regs) (by decide) .x7 .x5 _
              (w6_code_solveBlock_p4_at cfg 6472 182 rfl (by decide) _ rfl) (sy3.setPC (pcAt 6472)) rfl
              (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_len)
              (by simp only [sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsy2_5]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
              (hs.w6_rw hkp hp hst1_ok.1 hst1_ok.2) (by rw [getMem_setPC]; exact hs_sy3)
            let sy4 := ((sy3.setPC (pcAt 6472)).setReg .x7 (BitVec.ofNat 64 s_len)).setPC (pcAt 6473)
            have cBge := w6_step_bge_ge (regions := regs) (target := 6476) (by decide) .x2 .x7 _
              (w6_code_solveBlock_p4_at cfg 6473 183 rfl (by decide) _ rfl) sy4 rfl
              (by simp only [sy4, sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
                  rw [hsy2_keep .x2 (Or.inl rfl), huS_2, ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
            exact ⟨sy4.setPC (pcAt 6476), 3, 3, (cBeq.trans cLdS).trans cBge, rfl,
              by simp only [sy4, mem_setPC, mem_setReg_eq, hsy3_mem],
              by simp only [sy4, sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hsy2_keep .x28 (by simp)).trans huS_28,
              by simp only [sy4, sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hsy2_keep .x29 (by simp)).trans huS_29,
              by simp only [sy4, sy3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hsy2_keep .x30 (by simp)).trans huS_30,
              by decide, by decide⟩
        obtain ⟨uDe, stD, cyD, cDe, huD_pc, huD_mem, huD_28, huD_29, huD_30, hstD, hcyD⟩ := hReachDoEnum
        -- `6476`: `SD x28, x0, 192` (`CTRL_TMP4 := 0`)
        have cPass0 := w6_step_sd (regions := regs) (by decide) .x28 .x0 _
          (w6_code_solveBlock_p4_at cfg 6476 186 rfl (by decide) _ rfl) uDe huD_pc
          (addr := w6CtrlAddr heap CTRL_TMP4) (val := 0#64)
          (by rw [huD_28]; exact w6_ctrl_addr_eq heap CTRL_TMP4 (by decide))
          (hs.w6_rw hkp hp (off := CTRL_TMP4 * 8) (by decide) (by decide)) (getReg_x0 _)
        let uEn := (uDe.setMem (w6CtrlAddr heap CTRL_TMP4) 0#64).setPC (pcAt 6477)
        have hfw_uEn : W6OnlyWrites heap s uEn (fun off => TailBaseWrites off ∨ off = CTRL_TMP4 * 8) :=
          (hfw_q0.mono (fun _ h => Or.inl h)).trans
            ((W6OnlyWrites.of_mem_eq huD_mem).trans
              ((W6OnlyWrites.setMem_ctrl (P := fun off => TailBaseWrites off ∨ off = CTRL_TMP4 * 8)
                  (idx := CTRL_TMP4) (by decide) (Or.inr rfl)).trans
                (W6OnlyWrites.of_mem_eq (mem_setPC _ _))))
        -- Obtain `(N0, N_dec)` from `hEnumBound`!
        let b_sq : Nat → ℝ := caBSq st0 pos
        let μ : Nat → Nat → ℝ := caMu st0 pos
        have hb_sq_eq : ∀ u (hu : u < s_len), b_sq u = ((D st0 ⟨pos + u + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + u, by omega⟩ : Int) : ℝ) := fun u hu => by
          dsimp only [b_sq, caBSq]; rw [dif_pos (by omega)]
        obtain ⟨N0, N_dec, hN_pass, hbudget⟩ := hEnumBound s_eff R0 hse2 hse_le hse_eq_of_bp hR0_pos
          ⟨⟨r_best, hrb1, hrb_le, htop_rb, hR0_lo', hR0_hi'⟩, hR0_all'⟩
          (fun htopF => by
            have h := hlast_lo htopF hse2
            have hDm1 : vals (CellLayout64.Cell.mk .determinant (pos + s_eff - 1)) = (D st0 ⟨pos + s_eff - 1, by omega⟩ : Int) := by
              have hv := hview.determinant ⟨pos + s_eff - 1, by omega⟩
              simpa only [project, Initializer64.Cell.toLayout, D] using hv
            rw [hD_val s_eff hse_le, hDm1] at h
            exact h)
        -- Short vector existence at `pass = 0` (BOTH `isTop = false` AND `isTop = true` via `w6_inner_short_exists_in_seff`)!
        have hex_short_0 : ∃ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) ∧
            (projectedNormSq st0.b pos (pos + s_eff) (fun u => v u.1) : ℝ) ≤ (1 - (2 : ℝ) ^ (-159 : Int)) * R0 := by
          let Dfun : Nat → ℝ := fun q => if hq : q ≤ s_len then ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
          let μfun : Nat → Nat → ℝ := fun j i => if hj : j < s_len then if hi : i < s_len then
            ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) else 0 else 0
          have hse_ex : ∃ v0 : Nat → Int, (∃ r < s_eff, v0 r ≠ 0) ∧
              ∑ i ∈ Finset.Ico 0 s_eff, (Dfun (i + 1) / Dfun i) *
                ((v0 i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s_eff, μfun l i * (v0 l : ℝ)) ^ 2 ≤
                (1 - (2 : ℝ) ^ (-159 : Int)) * R0 := by
            cases htop : isTop with
            | false =>
              exact w6_inner_short_exists_in_seff (s_eff := s_eff) (s_len := s_len) (r_best := r_best)
                (D := Dfun) (μ := μfun) (R0 := R0) (by omega) hse_le (by omega) hrb1 hrb_le hR0_pos
                (fun q hq => by dsimp only [Dfun]; rw [dif_pos hq]; exact hD_pos_R q hq)
                (fun i hi => by dsimp only [μfun]; rw [dif_pos (by omega), dif_pos (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one])
                (by dsimp only [Dfun]; rw [dif_pos hrb_le, dif_pos (Nat.zero_le _)]
                    simpa only [C, caC, dif_pos (by omega : pos + r_best ≤ n), Nat.add_zero, mul_assoc] using hR0_lo')
                (fun q hq1 hq2 => by
                  dsimp only [Dfun]; rw [dif_pos (by omega), dif_pos (by omega)]
                  simpa only [show pos + (q + 1) = pos + q + 1 by omega] using hdrop_tail' htop q hq1 hq2)
            | true =>
              have hrb_eq : s_eff = r_best := htop_rb htop
              exact w6_inner_short_exists_in_seff (s_eff := s_eff) (s_len := s_eff) (r_best := r_best)
                (D := Dfun) (μ := μfun) (R0 := R0) (by omega) le_rfl (by omega) hrb1 (by omega) hR0_pos
                (fun q hq => by dsimp only [Dfun]; rw [dif_pos (by omega)]; exact hD_pos_R q (by omega))
                (fun i hi => by dsimp only [μfun]; rw [dif_pos (by omega), dif_pos (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one])
                (by dsimp only [Dfun]; rw [dif_pos hrb_le, dif_pos (Nat.zero_le _)]
                    simpa only [C, caC, dif_pos (by omega : pos + r_best ≤ n), Nat.add_zero, mul_assoc] using hR0_lo')
                (fun q hq1 hq2 => by omega)
          obtain ⟨v0, hv0_nz, hv0_le⟩ := hse_ex
          refine ⟨v0, hv0_nz, ?_⟩
          have hmul := enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s_eff)
            hbdry (by omega) (by omega) hR0_pos v0
          rw [← hmul]
          have heq : R0 * enumTruePartial b_sq R0 μ v0 0 s_eff =
              ∑ i ∈ Finset.Ico 0 s_eff, (Dfun (i + 1) / Dfun i) *
                ((v0 i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s_eff, μfun l i * (v0 l : ℝ)) ^ 2 := by
            unfold enumTruePartial enumTrueResidual; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_Ico] at hi
            dsimp only [b_sq, μ, caBSq, caMu, Dfun, μfun]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
            have hsum_eq : ∑ l ∈ Finset.Ico (i + 1) s_eff,
                (if hl : pos + l < n then if hi' : pos + i < n then
                  ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + l, hl⟩ ⟨pos + i, hi'⟩ : Rat) : ℝ) else 0 else 0) * (v0 l : ℝ) =
                ∑ l ∈ Finset.Ico (i + 1) s_eff,
                  (if hl : l < s_len then if hi' : i < s_len then
                    ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + l, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) else 0 else 0) * (v0 l : ℝ) := by
              apply Finset.sum_congr rfl; intro l hl; rw [Finset.mem_Ico] at hl
              rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
            have hD_idx : D st0 ⟨pos + (i + 1), by omega⟩ = D st0 ⟨pos + i + 1, by omega⟩ :=
              congrArg (D st0) (Fin.ext (show pos + (i + 1) = pos + i + 1 by omega))
            rw [hsum_eq, hD_idx, ← mul_assoc, mul_div_cancel₀ _ hR0_pos.ne']
          rw [heq]; exact hv0_le
        have hex_enum_0 : ∃ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) ∧ enumTruePartial b_sq (R0 / (8 : ℝ) ^ (0 : Nat)) μ v 0 s_eff ≤ 1 := by
          obtain ⟨v0, hv0_nz, hv0_le⟩ := hex_short_0
          refine ⟨v0, hv0_nz, ?_⟩
          rw [pow_zero, div_one]
          have hmul := enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s_eff)
            hbdry (by omega) (by omega) hR0_pos v0
          have h159 : (1 - (2 : ℝ) ^ (-159 : Int)) * R0 ≤ R0 := by
            have : (0 : ℝ) < (2 : ℝ) ^ (-159 : Int) := by positivity
            nlinarith only [this, hR0_pos]
          have hle : R0 * enumTruePartial b_sq R0 μ v0 0 s_eff ≤ R0 * 1 := by
            rw [mul_one, hmul]; exact hv0_le.trans h159
          exact le_of_mul_le_mul_left hle hR0_pos
        -- Call `w6_sb_shrink_loop_at` at `pass = 0`!
        let B0 : Nat → Word := fun r => q0.getMem (w6BAddr heap r)
        let M_hi : Nat → Nat → Word := fun i' j' => q0.getMem (w6MuAddr heap i' j' 1)
        let M_lo : Nat → Nat → Word := fun i' j' => q0.getMem (w6MuAddr heap i' j' 0)
        have hlast_le : b_sq (s_eff - 1) ≤ 2 * R0 := by
          rw [hb_sq_eq (s_eff - 1) (by omega)]
          have h := hlast_2R hse2
          have hDm1 : vals (CellLayout64.Cell.mk .determinant (pos + s_eff - 1)) = (D st0 ⟨pos + s_eff - 1, by omega⟩ : Int) := by
            have hv := hview.determinant ⟨pos + s_eff - 1, by omega⟩
            simpa only [project, Initializer64.Cell.toLayout, D] using hv
          rw [hD_val s_eff hse_le, hDm1] at h
          have heq1 : D st0 ⟨pos + (s_eff - 1) + 1, by omega⟩ = D st0 ⟨pos + s_eff, by omega⟩ :=
            congrArg (D st0) (Fin.ext (show pos + (s_eff - 1) + 1 = pos + s_eff by omega))
          have heq2 : D st0 ⟨pos + (s_eff - 1), by omega⟩ = D st0 ⟨pos + s_eff - 1, by omega⟩ :=
            congrArg (D st0) (Fin.ext (show pos + (s_eff - 1) = pos + s_eff - 1 by omega))
          rw [heq1, heq2]; exact h
        have huEn_28 : uEn.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
          simp only [uEn, getReg_setPC, getReg_setMem, huD_28]
        have huEn_29 : uEn.getReg .x29 = BitVec.ofNat 64 heap := by
          simp only [uEn, getReg_setPC, getReg_setMem, huD_29]
        have huEn_30 : uEn.getReg .x30 = s.getReg .x30 := by
          simp only [uEn, getReg_setPC, getReg_setMem, huD_30]
        have hne_tmp4_seff : w6CtrlAddr heap CTRL_S_EFF ≠ w6CtrlAddr heap CTRL_TMP4 :=
          w6_ctrl_ne (by decide) (by decide) (by decide) hsp_lt
        have hne_tmp4_top : w6CtrlAddr heap CTRL_CUR_IS_TOP ≠ w6CtrlAddr heap CTRL_TMP4 :=
          w6_ctrl_ne (by decide) (by decide) (by decide) hsp_lt
        obtain ⟨uSh, stSL, cySL, pFin, bestNorm, bestX, B_fin, cSL, huS_pc', huS_28', huS_29', huS_30',
          hfwSL, hpFin7, htop_p0, hinner_ex, htOk, htabF, hbn_lt, hbn_m, hbx_m, hbx_nz, hbx_bd,
          hbn_err, htrue_le, hcomp, hstSL, hcySL⟩ :=
          w6_sb_shrink_loop_at hs hkp hp hse2 (by omega) hR0_pos
            (fun j hj => by rw [hb_sq_eq j (by omega)]; exact div_pos (hD_pos_R (j + 1) (by omega)) (hD_pos_R j (by omega)))
            (fun a' b' h1 h2 => by rw [hb_sq_eq a' (by omega), hb_sq_eq b' (by omega)]; have h := hdrop_19 a' b' h1 (by omega); have hnn : (0 : ℝ) ≤ ((D st0 ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + b', by omega⟩ : Int) : ℝ) := div_nonneg (hD_pos_R (b' + 1) (by omega)).le (hD_pos_R b' (by omega)).le; exact h.trans (mul_le_mul_of_nonneg_right (by split_ifs <;> first | exact le_rfl | omega | norm_num) hnn))
            (by rw [hb_sq_eq 0 (by omega)]; simpa only [Nat.add_zero] using hR0_le_2b0)
            hlast_le
            (fun i' j' h1 h2 => by
              dsimp only [caMu]; rw [dif_pos (by omega), dif_pos (by omega)]
              have hred := hred0 (pos + j') (pos + i') (by omega) (by omega) (by omega)
              have h4 : (4 : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j', by omega⟩ ⟨pos + i', by omega⟩ : Rat) : ℝ) ^ 2 ≤ 1 := by
                have h' : ((4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j', by omega⟩ ⟨pos + i', by omega⟩ *
                    Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j', by omega⟩ ⟨pos + i', by omega⟩ : Rat) : ℝ) ≤ (1 : ℝ) := by
                  exact_mod_cast hred
                simpa only [Rat.cast_mul, Rat.cast_ofNat, sq, mul_assoc] using h'
              rw [abs_le]; constructor <;> nlinarith only [h4])
            (fun i' j' h1 h2 => (hM_spec i' j' h1 h2).1)
            (fun i' j' h1 h2 => by
              have h := (hM_spec i' j' h1 h2).2
              dsimp only [caMu]; rw [dif_pos (by omega), dif_pos (by omega), ← hnu_val i' j' h1 (by omega)]
              simpa only [show (2 : ℝ) ^ (126 : Int) = (2 : ℝ) ^ (126 : Nat) from zpow_natCast 2 126] using h)
            isTop N0 N_dec hN_pass 0 (by decide) (fun _ => rfl) B0
            (fun r hr => (hB_spec r hr).1) (fun r hr => (hB_spec r hr).2.1)
            (fun r hr => by
              rw [pow_zero, div_one, hb_sq_eq r (by omega)]
              have h := (hB_spec r hr).2.2.1
              rwa [show pos + r + 1 = pos + (r + 1) by omega, hD_val (r + 1) (by omega), hD_val r (by omega)] at h)
            (fun r hr => by
              rw [pow_zero, div_one, hb_sq_eq r (by omega)]
              have h := (hB_spec r hr).2.2.2
              rw [show pos + r + 1 = pos + (r + 1) by omega, hD_val (r + 1) (by omega), hD_val r (by omega)] at h
              have h54 : (2 : ℝ) ^ (-158 : Int) ≤ (2 : ℝ) ^ (-54 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
              have hq_nn : 0 ≤ ((D st0 ⟨pos + (r + 1), by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + r, by omega⟩ : Int) : ℝ) / R0 :=
                div_nonneg (div_nonneg (hD_pos_R (r + 1) (by omega)).le (hD_pos_R r (by omega)).le) hR0_pos.le
              exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [h54]) hq_nn))
            hex_enum_0 uEn rfl huEn_28
            (by simp only [uEn, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ hne_tmp4_seff, enum_getMem_of_mem_eq huD_mem]; exact hq0_seff)
            (by simp only [uEn, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ hne_tmp4_top, enum_getMem_of_mem_eq huD_mem]; exact htop_q0)
            (by change ((uDe.setMem (w6CtrlAddr heap CTRL_TMP4) 0#64).setPC (pcAt 6477)).getMem (w6CtrlAddr heap CTRL_TMP4) = BitVec.ofNat 64 0
                rw [getMem_setPC, MachineState.getMem_setMem_eq])
            ⟨fun r hr => by
              have hok := ca_b_off_ok (idx := r) (by omega)
              have hne : w6BAddr heap r ≠ w6CtrlAddr heap CTRL_TMP4 := by
                rw [w6CtrlAddr_eq]; unfold w6BAddr
                exact ExecEnum.w6Addr_ne_of_off_ne hok.1 (by have := w6_extra_bytes_val; unfold CTRL_TMP4; omega)
                  (by have : W6_B_OFF = 10928 := rfl; unfold CTRL_TMP4; omega) hsp_lt
              change ((uDe.setMem (w6CtrlAddr heap CTRL_TMP4) 0#64).setPC (pcAt 6477)).getMem (w6BAddr heap r) = q0.getMem (w6BAddr heap r)
              rw [getMem_setPC, getMem_setMem_ne _ _ _ _ hne, enum_getMem_of_mem_eq huD_mem],
             fun i' j' h1 h2 => by
              have hok0 : W6_MU_OFF + ((i' * 192 + j') * 2 + 0) * 8 + 8 ≤ W6_EXTRA_BYTES := by have := w6_extra_bytes_val; have : W6_MU_OFF = 12464 := rfl; omega
              have hok1 : W6_MU_OFF + ((i' * 192 + j') * 2 + 1) * 8 + 8 ≤ W6_EXTRA_BYTES := by have := w6_extra_bytes_val; have : W6_MU_OFF = 12464 := rfl; omega
              have hne0 : w6MuAddr heap i' j' 0 ≠ w6CtrlAddr heap CTRL_TMP4 := by
                rw [w6CtrlAddr_eq]; unfold w6MuAddr
                exact ExecEnum.w6Addr_ne_of_off_ne hok0 (by have := w6_extra_bytes_val; unfold CTRL_TMP4; omega)
                  (by have : W6_MU_OFF = 12464 := rfl; unfold CTRL_TMP4; omega) hsp_lt
              have hne1 : w6MuAddr heap i' j' 1 ≠ w6CtrlAddr heap CTRL_TMP4 := by
                rw [w6CtrlAddr_eq]; unfold w6MuAddr
                exact ExecEnum.w6Addr_ne_of_off_ne hok1 (by have := w6_extra_bytes_val; unfold CTRL_TMP4; omega)
                  (by have : W6_MU_OFF = 12464 := rfl; unfold CTRL_TMP4; omega) hsp_lt
              exact ⟨by change ((uDe.setMem (w6CtrlAddr heap CTRL_TMP4) 0#64).setPC (pcAt 6477)).getMem (w6MuAddr heap i' j' 0) = q0.getMem (w6MuAddr heap i' j' 0)
                        rw [getMem_setPC, getMem_setMem_ne _ _ _ _ hne0, enum_getMem_of_mem_eq huD_mem],
                     by change ((uDe.setMem (w6CtrlAddr heap CTRL_TMP4) 0#64).setPC (pcAt 6477)).getMem (w6MuAddr heap i' j' 1) = q0.getMem (w6MuAddr heap i' j' 1)
                        rw [getMem_setPC, getMem_setMem_ne _ _ _ _ hne1, enum_getMem_of_mem_eq huD_mem]⟩⟩
        -- Preservation across `s → uEn → uSh`!
        let PreInsWrites (off : Nat) : Prop :=
          TailBaseWrites off ∨ EnumWrites off ∨ off = CTRL_TMP4 * 8 ∨ (W6_B_OFF ≤ off ∧ off < W6_MU_OFF)
        have hfw_uSh : W6OnlyWrites heap s uSh PreInsWrites :=
          (hfw_uEn.mono (fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)))).trans
            (hfwSL.mono (fun _ h => Or.inr h))
        have hPI_pres : ∀ off, (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8, CTRL_SP * 8] : List Nat) ∨
            (W6_STACK_OFF ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) → ¬ PreInsWrites off := by
          intro off h3 hpi
          have : W6_STACK_OFF = 512 := rfl; have : W6_LOGD_OFF = 1280 := rfl; have : W6_CE_OFF = 9480 := rfl
          have : W6_B_OFF = 10928 := rfl; have : W6_X_OFF = 602288 := rfl
          rcases hpi with htb | hew | htmp4 | ⟨hba, _⟩
          · exact hTB_pres off h3 htb
          · unfold EnumWrites at hew
            rcases h3 with h3 | ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl|rfl|rfl|rfl|rfl|rfl <;>
                (rcases hew with hew | hge
                 · simp only [List.mem_cons, List.not_mem_nil, or_false] at hew; rcases hew with h|h|h|h|h|h|h <;> revert h <;> decide
                 · simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE, CTRL_SP] at hge; omega)
            · rcases hew with hew | hge
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hew; rcases hew with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
              · omega
            · rcases hew with hew | hge
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hew; rcases hew with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
              · omega
          · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl|rfl|rfl|rfl|rfl|rfl <;> revert htmp4 <;> decide
            · unfold CTRL_TMP4 at htmp4; omega
            · unfold CTRL_TMP4 at htmp4; omega
          · rcases h3 with h3 | ⟨_, h3b⟩ | ⟨_, h3b⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE, CTRL_SP] at hba; omega)
            · omega
            · omega
        have hst8_ok := ca_stack_off_ok (sp1 := sp - 1) (field := 8) (by omega) (by decide)
        -- Call `w6_sb_chk_triv_and_insert_at` (`6504..6546` → `retPC`)!
        obtain ⟨tFin, stIns, cyIns, valsOut, stOut, cIns, htF_pc, htF_28, htF_29, htF_30,
          htF_real, htF_view, htF_bdry, htF_const, htF_red, htF_span, htF_det, htF_lat,
          htF_D, htF_D1, htF_top, htF_inner, htF_sp, htF_slots, htF_pres, hstIns, hcyIns⟩ :=
          w6_sb_chk_triv_and_insert_at hs hkp hp hn hse2 hse_le (by omega) hstop hsp1 hsp6 hpFin7
            isTop htop_p0 (fun hf => hse_le.trans (hinner_125 hf)) st0 vals uSh retPC hR0_pos huS_pc' (huS_28'.trans huEn_28) (huS_29'.trans huEn_29)
            (hfw_uSh.read_slot (by decide) hsp_lt |>.trans hslot2)
            (hfw_uSh.read_ctrl (idx := CTRL_N) (by decide) (hPI_pres _ (Or.inl (by simp))) hsp_lt |>.trans hctrlN)
            (by rw [hfwSL.read_ctrl (idx := CTRL_CUR_POS) (by decide)
                  (by rintro (hew | htmp | ⟨hba, _⟩)
                      · unfold EnumWrites CTRL_CUR_POS at hew; have : W6_X_OFF = 602288 := rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hew; rcases hew with (h|h|h|h|h|h|h) | h <;> omega
                      · unfold CTRL_CUR_POS CTRL_TMP4 at htmp; omega
                      · unfold CTRL_CUR_POS at hba; have : W6_B_OFF = 10928 := rfl; omega) hsp_lt]
                simp only [uEn, getMem_setPC]
                rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (by decide) (by decide) (by decide) hsp_lt), enum_getMem_of_mem_eq huD_mem]
                rw [hfwP.read_ctrl (idx := CTRL_CUR_POS) (by decide)
                  (by unfold PrepWrites; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | ⟨h1, _⟩)
                      · rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> revert h <;> decide
                      · rw [show W6_B_OFF = 10928 from rfl] at h1; unfold CTRL_CUR_POS at h1; omega) hsp_lt]
                exact hpc_pos)
            (by rw [hfwSL.read_ctrl (idx := CTRL_S_EFF) (by decide)
                  (by rintro (hew | htmp | ⟨hba, _⟩)
                      · unfold EnumWrites CTRL_S_EFF at hew; have : W6_X_OFF = 602288 := rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hew; rcases hew with (h|h|h|h|h|h|h) | h <;> omega
                      · unfold CTRL_S_EFF CTRL_TMP4 at htmp; omega
                      · unfold CTRL_S_EFF at hba; have : W6_B_OFF = 10928 := rfl; omega) hsp_lt]
                simp only [uEn, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ hne_tmp4_seff, enum_getMem_of_mem_eq huD_mem]; exact hq0_seff)
            (by rw [hfwSL.read_ctrl (idx := CTRL_CUR_IS_TOP) (by decide)
                  (by rintro (hew | htmp | ⟨hba, _⟩)
                      · unfold EnumWrites CTRL_CUR_IS_TOP at hew; have : W6_X_OFF = 602288 := rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hew; rcases hew with (h|h|h|h|h|h|h) | h <;> omega
                      · unfold CTRL_CUR_IS_TOP CTRL_TMP4 at htmp; omega
                      · unfold CTRL_CUR_IS_TOP at hba; have : W6_B_OFF = 10928 := rfl; omega) hsp_lt]
                simp only [uEn, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ hne_tmp4_top, enum_getMem_of_mem_eq huD_mem]; exact htop_q0)
            (hfw_uSh.read_ctrl (idx := CTRL_SP) (by decide) (hPI_pres _ (Or.inl (by simp))) hsp_lt |>.trans hsp_m)
            (hfw_uSh.read_w6 hst8_ok.1 hst8_ok.2
              (hPI_pres _ (Or.inr (Or.inl ⟨by omega, by rw [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl]; omega⟩))) hsp_lt |>.trans hfr_ret)
            hret_even (hfw_uSh.realizes hreal hsp_lt) hview hbdry hconst hred0
            hbn_lt hbn_m hbx_m hbx_nz hbx_bd hinner_ex hdrop_tail' hR0_le_2b0
            (fun _ => hex_short_0) (fun a' b' h1 h2 => (hdrop_19 a' b' h1 (by omega)).trans (mul_le_mul_of_nonneg_right (by split_ifs <;> first | exact le_rfl | omega | norm_num) (div_nonneg (hD_pos_R (b' + 1) (by omega)).le (hD_pos_R b' (by omega)).le)))
            htOk htabF hbn_err htrue_le hcomp
        refine Or.inr ⟨tFin, _, _, valsOut, stOut,
          ((((((cToSy.trans cLdSp).trans cFr5).trans cLdBp).trans cDe).trans cPass0).trans cSL).trans cIns,
          htF_pc, htF_28, htF_29, htF_30.trans (huS_30'.trans huEn_30),
          htF_real, htF_view, htF_bdry, htF_const, htF_red, htF_span, htF_det, htF_lat, htF_D, htF_D1,
          fun htopT => by
            have h1 := htF_top htopT
            have h2 := hR0_all' s_len (by omega) le_rfl
            have hfac : (1 + (2 : ℝ) ^ (-47 : Int)) ≤ (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
            have hC_nn : 0 ≤ C s_len := by
              have hp47 : (0 : ℝ) < 1 + (2 : ℝ) ^ (-47 : Int) := by positivity
              exact nonneg_of_mul_nonneg_right (hR0_pos.le.trans h2) hp47
            have h17p : (0 : ℝ) ≤ 1 + 45 * (2 : ℝ) ^ (-16 : Int) := by positivity
            calc ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)
                ≤ (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * R0 := h1
              _ ≤ (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len) :=
                  mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right hfac hC_nn)) h17p
              _ = (1 + 45 * (2 : ℝ) ^ (-16 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) * C s_len := by ring,
          htF_inner, htF_sp,
          fun sl hsl => (htF_slots sl hsl).trans (hfw_uSh.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt),
          fun off h1 h2 h3 => (htF_pres off h1 h2 h3).trans (hfw_uSh.read_w6 h1 h2
            (hPI_pres off (by
              rcases h3 with h3 | h3 | h3
              · exact Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢; rcases h3 with h|h|h|h|h <;> simp [h])
              · exact Or.inr (Or.inl h3)
              · exact Or.inr (Or.inr h3))) hsp_lt),
          ?_, ?_⟩
        · cases htop : isTop with
          | true => simp only [htop, ↓reduceIte] at hstSL hbudget; omega
          | false => simp only [htop, Bool.false_eq_true, ↓reduceIte] at hstSL hbudget; omega
        · cases htop : isTop with
          | true => simp only [htop, ↓reduceIte] at hcySL hbudget; omega
          | false => simp only [htop, Bool.false_eq_true, ↓reduceIte] at hcySL hbudget; omega

#print axioms w6_sb_enum_tail_at

end HermiteSVP.W6.CoroutineA
