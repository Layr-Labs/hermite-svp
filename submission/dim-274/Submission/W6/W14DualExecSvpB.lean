import Submission.W6.W14DualExecSvpA

/-!
# Wave-14 `fn_dual_svp_modeB` Execution Proof — Part B: Stages 4–5 & Master Spec (`W14DualExecSvpB`)

Certifies Stages 4–5 (`217..347`) and the complete end-to-end **`w14_dual_svp_modeB_at`** (`0..347 → retPC`)
theorem for `w14DualSvpModeBCode` on host `w6Image cfg1`:
1. **Section 0 (Shared Execution & Dual-Lattice Math Helpers):**
   - `w14_svp_epilogue_at` (`343..347 → retPC`) and `w14_svp_ret346_at` (`346..347 → retPC`),
   - `w14_sizeReduce_step_preserved`: 1-call wrapper around `w6_call_reduce_test_at` advancing
     `PrefixSizeReduced st.b row → PrefixSizeReduced st.b (row + 1)` while preserving `D`, `caBSq`,
     `BlockSubspaceSpan`, `memLattice`, `TargetBounds.Boundary`, and `CellLovasz64.Constants`,
   - `w14_dual_svp_prev_gs_le`: 5-line dual-lift ceiling lemma (`caBSq st pos (r-2) ≤ (100/74) * caBSq st pos (r-1)`),
   - `w14_dual_svp_preserved_by_prefix_span`: transfers any universal dual-SVP inequality on `[pos, pos+r)`
     across any subsequent `BlockSubspaceSpan st1.b st2.b pos r` with `D` fixed at `pos + r - 1` and `pos + r`!
2. **Section 1 (`w14_dual_svp_stage4_at`, `217..275 → 276 or 343`):**
   Chains `triBacksub_spec` → `dualLiftModeB_spec` → `dualZeroPad_spec` → `w14IsTrivialDual_spec` + `BNE 343`,
   connecting `Z' *ᵥ z` to `y_pad` with `uMax y_pad < 2^12` and full-block `C`-approximate dual-SVP!
3. **Section 2 (`w14_dual_svp_stage5_at`, `276..347 → retPC`):**
   Chains `w14UnpackBlockRows_spec` → `dualEuclid_spec` + `dual_euclid_of_witness` → `w14PackBlockRows_spec` +
   `realizes_of_pack_basis_rows` → `w14_post_euclid_boundary` + `w6_call_init_at` → `sr_loop` (`max(1, pos)..n-1`)
   → `w14_svp_ret346_at`!
4. **Section 3 (`w14_dual_svp_modeB_at`, `0..347 → retPC`):**
   Unifies Stage 1 (`k' < 2` early exit) + Stages 2–4 (`isTrivial` early exit) + Stage 5 into ONE master
   specification with universal full-block dual-SVP at `η = 2^{-30}` (`((1+η)/(1-η))^2 * (1 + 1/16384)`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

namespace HermiteSVP.W14.DualExecSvpB

open scoped BigOperators RealInnerProductSpace
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 CellStaging64 CellPlan64 LLLBounds StraightExecution
open ControlLoop64 (Cps)
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase HermiteSVP.W6.ExecPrep HermiteSVP.W6.ExecCell
open HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecEuclid HermiteSVP.W6.ExecLocalSpan
open HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB HermiteSVP.W6.Entry
open HermiteSVP.W6.MathElem HermiteSVP.W6.MathBase
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram HermiteSVP.W14.DualExecLeaves
open HermiteSVP.W14.DualExecRows HermiteSVP.W14.DualExecNested HermiteSVP.W14.DualExecMath
open HermiteSVP.W14.DualExecSvpA HermiteSVP.W14.DualPrimal HermiteSVP.W6.BlockMath
open Compressor.Primal hiding action Space Square
open Compressor.Common Compressor.Adapters Compressor.Dual Matrix

/-- PC-indexed instruction fetch (definitionally `fetch img s` at `pc = s.pc`). -/
def fetchAt (img : Image) (pc : Word) : Option Instruction :=
  if 4096 ≤ pc.toNat ∧ pc.toNat % 4 = 0 then
    match img.code[(pc.toNat - 4096) / 4]? with
    | some word => decodeInstruction word
    | none => none
  else none

private theorem w14B_action_add {k : ℕ} (A B : Square k) :
    action (A + B) = action A + action B := by
  ext x i; simp [action_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem w14B_action_mul {k : ℕ} (A B : Square k) :
    action (A * B) = (action A).comp (action B) :=
  ContinuousLinearMap.ext (fun x => action_mul_apply A B x)

/-! ## Section 0: Fetch/Step Helpers, Epilogue, `sr` Step, and Dual-SVP Transfer Lemmas -/

private theorem w14_wordAddress_bounds {heap : Nat} {cell : Cell} {idx : Nat}
    (hpl : cell.placed) (hidx : idx < cell.kind.capacity + 2)
    (hsp : heap + CellLayout64.scratchBytes ≤ 2 ^ 64) :
    heap ≤ (cell.wordAddress heap idx).toNat ∧
      (cell.wordAddress heap idx).toNat < heap + CellLayout64.scratchBytes := by
  rw [cell.word_nat heap hpl hsp idx hidx]
  have hb := cell.bounds hpl
  unfold Cell.finish Kind.stride at hb
  omega

private theorem w14_wordAddress_in_cell_range {heap : Nat} {cell : Cell} {idx : Nat}
    (hpl : cell.placed) (hidx : idx < cell.kind.capacity + 2)
    (hsp : heap + CellLayout64.scratchBytes ≤ 2 ^ 64) :
    heap + cell.offset ≤ (cell.wordAddress heap idx).toNat ∧
      (cell.wordAddress heap idx).toNat + 8 ≤ heap + cell.finish := by
  rw [cell.word_nat heap hpl hsp idx hidx]
  unfold Cell.finish Kind.stride
  omega

/-- `w14EntryBase` is tiny (`LBL_w6_entry + 7 + 12 * β = 6580 + 12 * β` with `β ≤ 180`), so in
particular it is far below `2 ^ 20`. (Used as `hs.entry_lt_2p20` throughout `W14DualExecHkz`, `DP_A`,
`DP_B`, `DP` and `W14Entry`; stated as the tight bound so that downstream `omega` calls can also
derive `< 2 ^ 18` facts.) -/
theorem _root_.HermiteSVP.W6.ExecBase.W6SpaceOk.entry_lt_2p20 {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) : w14EntryBase cfg ≤ 8740 := by
  have hβ : cfg.beta ≤ 180 := hs.cfg_valid.2.2.2.2.2.2.1
  unfold w14EntryBase LBL_w6_entry
  omega

/-- Absolute-target `JAL` offset lemma: `pcAt cur + signExtend21 (relJalOff cur target) = pcAt target`
whenever both indices are below `2 ^ 18` (so the byte offset fits in a signed 21-bit immediate). -/
theorem _root_.HermiteSVP.W14.DualProgram.w14JalAbs_target (cur target : Nat)
    (hcur : cur < 2 ^ 18) (htgt : target < 2 ^ 18) :
    pcAt cur + signExtend21 (Compressor.Common.relJalOff cur target) = pcAt target := by
  have h := pcAt_add_signExtend21_rel (base := 0) (fromIdx := cur) (toIdx := target) (by omega) (by omega)
  simpa only [Nat.zero_add] using h

private theorem svpB_alignToDword_ofNat {a : Nat} (_ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 ((a / 8) * 8) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have ht7 : Nat.testBit 7 i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [ht7, Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]
    have hmul : ((a / 8) * 8) / 2 ^ i % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    exact (decide_eq_false (by omega)).symm
  · have ht7 : Nat.testBit 7 i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 8 ≤ 2 ^ i := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; decide
    rw [ht7, Bool.not_false, Bool.and_true,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (i - 3) = i by omega]
    have hd1 : a / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by rw [hpow, Nat.div_div_eq_div_mul]
    have hd2 : ((a / 8) * 8) / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by
      rw [hpow, Nat.mul_comm (a / 8) 8, Nat.mul_div_mul_left _ _ (by decide : 0 < 8)]
    rw [hd1, hd2]

private theorem svpB_byteOffset_ofNat {a : Nat} (_ha : a < 2 ^ 64) :
    byteOffset (BitVec.ofNat 64 a) = a % 8 := by
  unfold byteOffset
  have h : BitVec.ofNat 64 a &&& 7#64 = BitVec.ofNat 64 (a % 8) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h3 : i < 3
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [Nat.testBit_zero, decide_true, Bool.and_true]; exact decide_eq_decide.mpr (by omega)
      · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_true, Bool.and_true]; exact decide_eq_decide.mpr (by omega)
      · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_true, Bool.and_true]; exact decide_eq_decide.mpr (by omega)
    · have hpow : 8 ≤ 2 ^ i := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h7 : Nat.testBit 7 i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
      have hm : Nat.testBit (a % 8) i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
      rw [h7, hm, Bool.and_false]
  rw [h, bv64_toNat_eq (by omega)]

theorem w14B_readU_eq {s s' : State} {ptr k : Nat} (hlt : ptr + 2 * colUpperCount k < 2 ^ 64)
    (hal : ptr % 8 = 0)
    (h : ∀ a, ptr ≤ a → a < ptr + 2 * colUpperCount k → rdW s' a = rdW s a) :
    readUnitUpperH16Mat s' ptr k = readUnitUpperH16Mat s ptr k := by
  ext i j
  unfold readUnitUpperH16Mat
  dsimp only [Matrix.of_apply]
  by_cases hij : i.val = j.val
  · rw [if_pos hij, if_pos hij]
  rw [if_neg hij, if_neg hij]
  by_cases hl : i.val < j.val
  · rw [if_pos hl, if_pos hl]
    have hidx := colUpperIdx_lt hl j.isLt
    have h64 : ptr + 2 * colUpperIdx i.val j.val < 2 ^ 64 := by omega
    unfold getH16
    refine congrArg BitVec.toInt ?_
    have hw := h (ptr + (2 * colUpperIdx i.val j.val) / 8 * 8) (by omega) (by omega)
    have hal2 : (ptr + 2 * colUpperIdx i.val j.val) / 8 * 8 =
        ptr + (2 * colUpperIdx i.val j.val) / 8 * 8 := by omega
    unfold rdW at hw
    rw [← hal2] at hw
    unfold rdH MachineState.getHalfword
    rw [svpB_alignToDword_ofNat h64, svpB_byteOffset_ofNat h64, hw]
  · rw [if_neg hl, if_neg hl]

theorem w14B_U_below_tb (heap1 : Nat) {a : Nat}
    (ha2 : a < caPtr heap1 (CA_U_H16_OFF + 8 * 4584)) :
    a < (w14TriBacksubMem heap1).z_vec_ptr ∧ a < (w14TriBacksubMem heap1).scratch_ptr := by
  show a < caPtr heap1 CA_Z_VEC_OFF ∧ a < caPtr heap1 CA_COMP_SCR_OFF
  unfold caPtr CA_Z_VEC_OFF CA_COMP_SCR_OFF CA_U_H16_OFF at *
  constructor <;> omega

theorem w14B_readU_c262 {s217 b27 s252 c262 : State} {P : Nat → Prop} {lo hi ptr k : Nat}
    (hm252 : MemExcept b27 s252 P) (hmc : c262.mem = s252.mem) (hmb : MemOnlyIn s217 b27 lo hi)
    (hlt : ptr + 2 * colUpperCount k < 2 ^ 64) (hal : ptr % 8 = 0)
    (hP : ∀ a, ptr ≤ a → a < ptr + 2 * colUpperCount k → ¬ P a)
    (hhi : hi ≤ ptr) :
    readUnitUpperH16Mat c262 ptr k = readUnitUpperH16Mat s217 ptr k := by
  refine w14B_readU_eq hlt hal (fun a h1 h2 => ?_)
  have hl : a < 2 ^ 64 := by omega
  have e1 : rdW c262 a = rdW s252 a := by unfold rdW MachineState.getMem; rw [hmc]
  exact e1.trans ((hm252 a hl (hP a h1 h2)).trans (hmb a hl (Or.inr (by omega))))

theorem w14B_euclid_facts {n pos q : Nat} (hposq : pos + q ≤ n) (W : IntMat q)
    (hW_det : |W.det| = 1) (st0b : Hex.Matrix Int n n) (hind : st0b.independent) :
  let U_full : IntMat n := embedBlock pos q hposq W
  let B_host0 : IntMat n := Matrix.of fun i j => (st0b.row i)[j]
  let B_host' : IntMat n := U_full * B_host0
  let bFinal : Hex.Matrix Int n n := Submission.W6.EuclidMath.matApply U_full st0b
  
  (U_full.det = 1 ∨ U_full.det = -1) ∧
  (∀ i j : Fin n, (bFinal.row i)[j] = B_host' i j) ∧
  (bFinal.independent) ∧
  (∀ v, Hex.Matrix.memLattice bFinal v ↔ Hex.Matrix.memLattice st0b v) ∧
  (∀ i : Fin n, (i.val < pos ∨ pos + q ≤ i.val) → bFinal.row i = st0b.row i) ∧
  (∀ j (hj : j ≤ n), (j ≤ pos ∨ pos + q ≤ j) →
      Hex.GramSchmidt.Int.gramDet bFinal j hj = Hex.GramSchmidt.Int.gramDet st0b j hj) ∧
  (∀ bound (hb1 : pos + q ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0b bFinal pos (bound - pos) (by omega)) := by
  intro U_full B_host0 B_host' bFinal
  have hUfull_det : U_full.det = 1 ∨ U_full.det = -1 := by
    have h1 : |U_full.det| = 1 := by rw [embedBlock_det]; exact hW_det
    rcases abs_eq (by decide : (0 : Int) ≤ 1) |>.mp h1 with h | h <;> [exact Or.inl h; exact Or.inr h]
  have hbFinal_entry : ∀ i j : Fin n, (bFinal.row i)[j] = B_host' i j := fun i j => by
    rw [Submission.W6.EuclidMath.matApply_entry]
    simp only [B_host', B_host0, Matrix.mul_apply, Matrix.of_apply]
  have hbFinal_ind : bFinal.independent := Submission.W6.EuclidMath.matApply_independent hUfull_det hind
  have hbFinal_lat : ∀ v, Hex.Matrix.memLattice bFinal v ↔ Hex.Matrix.memLattice st0b v := fun v =>
    Submission.W6.EuclidMath.matApply_memLattice_iff hUfull_det st0b v
  have hbFinal_outer : ∀ i : Fin n, (i.val < pos ∨ pos + q ≤ i.val) → bFinal.row i = st0b.row i := fun i hi => by
    apply _root_.Vector.ext; intro c hc
    change (bFinal.row i)[(⟨c, hc⟩ : Fin n)] = (st0b.row i)[(⟨c, hc⟩ : Fin n)]
    rw [hbFinal_entry]
    rcases hi with hlt | hge
    · exact congrFun (embedBlock_mul_row_lt pos q hposq W B_host0 i hlt) (⟨c, hc⟩ : Fin n)
    · exact congrFun (embedBlock_mul_row_ge pos q hposq W B_host0 i hge) (⟨c, hc⟩ : Fin n)
  have hbFinal_det_outer : ∀ j (hj : j ≤ n), (j ≤ pos ∨ pos + q ≤ j) →
      Hex.GramSchmidt.Int.gramDet bFinal j hj = Hex.GramSchmidt.Int.gramDet st0b j hj := fun j hj hout => by
    apply Submission.W6.EuclidMath.matApply_gramDet_eq j hj
    · intro i1 j1 hi1 hj1
      unfold U_full embedBlock; dsimp only [Matrix.of_apply]
      by_cases h1 : pos ≤ i1.val ∧ i1.val < pos + q
      · rw [dif_pos h1]
        have hj1' : ¬ (pos ≤ j1.val ∧ j1.val < pos + q) := by rcases hout with h | h <;> omega
        rw [dif_neg hj1']
      · rw [dif_neg h1]
        have hne : i1 ≠ j1 := fun h => by have := congrArg Fin.val h; omega
        rw [if_neg hne]
    · rcases hout with hle | hge
      · have hone : U_full.submatrix (Fin.castLE hj) (Fin.castLE hj) = 1 := by
          ext i1 j1
          have hni : ¬ (pos ≤ i1.val ∧ i1.val < pos + q) := by have := i1.isLt; omega
          simp only [Matrix.submatrix_apply, Fin.castLE_mk, Matrix.one_apply, U_full, embedBlock, Matrix.of_apply]
          simp [hni, Fin.ext_iff]
        rw [hone, Matrix.det_one]; exact Or.inl rfl
      · have heq : U_full.submatrix (Fin.castLE hj) (Fin.castLE hj) = embedBlock pos q hge W := by
          ext i1 j1
          simp only [Matrix.submatrix_apply, Fin.castLE_mk, U_full, embedBlock, Matrix.of_apply]
          by_cases hi : pos ≤ i1.val ∧ i1.val < pos + q <;> by_cases hjj : pos ≤ j1.val ∧ j1.val < pos + q <;>
            simp [hi, hjj, Fin.ext_iff]
        rw [heq, embedBlock_det]
        rcases abs_eq (by decide : (0 : Int) ≤ 1) |>.mp hW_det with h | h <;> [exact Or.inl h; exact Or.inr h]
  have hbFinal_span : ∀ bound (hb1 : pos + q ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0b bFinal pos (bound - pos) (by omega) := fun bound hb1 hb2 => by
    refine ⟨fun r hr => hbFinal_outer r (Or.inl hr), fun r hr1 hr2 => ?_⟩
    by_cases hrq : r.val < pos + q
    · refine ⟨fun j => if hj : pos ≤ j.val ∧ j.val < pos + q then W ⟨r.val - pos, by omega⟩ ⟨j.val - pos, by omega⟩ else 0, fun col => ?_⟩
      rw [hbFinal_entry]
      have hrr : (⟨pos + (r.val - pos), by omega⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
      have key := embedBlock_mul_row_in pos q hposq W B_host0 ⟨r.val - pos, by omega⟩ col
      rw [hrr] at key
      refine key.trans ?_
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin (pos + (bound - pos)) => pos ≤ j.val ∧ j.val < pos + q)))]
      · refine Finset.sum_bij (fun j hj => ⟨j.val - pos, by have := (Finset.mem_filter.mp hj).2; omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => Fin.ext (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; have := congrArg Fin.val h; dsimp at this; omega))
          (fun t _ => ⟨⟨pos + t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun j hj => by
            have hge := (Finset.mem_filter.mp hj).2
            simp only [dif_pos hge, B_host0, Matrix.of_apply,
              show (⟨j.val, by omega⟩ : Fin n) = ⟨pos + (j.val - pos), by omega⟩ from Fin.ext (by dsimp; omega)])
      · intro j _ hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; beta_reduce; rw [dif_neg hj, zero_mul]
    · refine ⟨fun j => if j.val = r.val then 1 else 0, fun col => ?_⟩
      rw [hbFinal_outer r (Or.inr (by omega)), Finset.sum_eq_single ⟨r.val, hr2⟩]
      · simp
      · intro j _ hj; have hjr : j.val ≠ r.val := fun h => hj (Fin.ext h)
        simp [hjr]
      · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨hUfull_det, hbFinal_entry, hbFinal_ind, hbFinal_lat, hbFinal_outer, hbFinal_det_outer, hbFinal_span⟩

private theorem svpB_gs_row_decomp {n : Nat} (b : Hex.Matrix Int n n) (hb_ind : b.independent)
    (k : Nat) (hkn : k < n) :
    let B : IntMat n := Matrix.of fun i j => (b.row i)[j]
    let gR : Fin n → Compressor.Primal.Space n := fun idx =>
      WithLp.toLp 2 fun c : Fin n => ((Submission.W6.EuclidMath.gsVec b idx)[c] : ℝ)
    rowVec B ⟨k, hkn⟩ =
      gR ⟨k, hkn⟩ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
        ((Submission.W6.EuclidMath.gsMu b ⟨k, hkn⟩ j : Rat) : ℝ) • gR j := by
  intro B gR
  have hdot_g : ∀ a c : Fin n, ⟪gR a, gR c⟫ =
      if a = c then ((Submission.W6.EuclidMath.gsNormSq b a : Rat) : ℝ) else 0 := fun a c => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hsum : ∑ x : Fin n, ((Submission.W6.EuclidMath.gsVec b c)[x] : ℝ) *
        star ((Submission.W6.EuclidMath.gsVec b a)[x] : ℝ) =
        (((Submission.W6.EuclidMath.gsVec b c).dotProduct (Submission.W6.EuclidMath.gsVec b a) : Rat) : ℝ) := by
      rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]; simp [Rat.cast_sum, Rat.cast_mul]
    change ∑ x : Fin n, ((Submission.W6.EuclidMath.gsVec b c)[x] : ℝ) *
        star ((Submission.W6.EuclidMath.gsVec b a)[x] : ℝ) = _
    rw [hsum]
    by_cases hac : a = c
    · subst hac; rw [if_pos rfl]; rfl
    · rw [if_neg hac, Submission.W6.EuclidMath.gsVec_orthogonal b (Ne.symm hac), Rat.cast_zero]
  have horth : ∀ i : Fin n, ⟪gR i,
      rowVec B ⟨k, hkn⟩ -
      (gR ⟨k, hkn⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
        ((Submission.W6.EuclidMath.gsMu b ⟨k, hkn⟩ j : Rat) : ℝ) • gR j)⟫ = 0 := by
    intro i
    rw [inner_sub_right, inner_add_right, inner_sum]
    have hdot_r : ⟪gR i, rowVec B ⟨k, hkn⟩⟫ =
        ((Submission.W6.EuclidMath.gsMu b ⟨k, hkn⟩ i : Rat) : ℝ) *
          ((Submission.W6.EuclidMath.gsNormSq b i : Rat) : ℝ) := by
      have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hb_ind ⟨k, hkn⟩ i
      unfold Submission.W6.EuclidMath.gsCoord at hcoord
      have hq := (div_eq_iff (Submission.W6.EuclidMath.gsNormSq_pos hb_ind i).ne').mp hcoord
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hsum : ∑ x : Fin n, (rowVec B ⟨k, hkn⟩) x * star ((Submission.W6.EuclidMath.gsVec b i)[x] : ℝ) =
          (((Submission.W6.EuclidMath.castRow b ⟨k, hkn⟩).dotProduct (Submission.W6.EuclidMath.gsVec b i) : Rat) : ℝ) := by
        rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
        simp only [rowVec, B, Matrix.of_apply, Submission.W6.EuclidMath.castRow, Vector.getElem_ofFn,
          Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, star_trivial]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [Submission.W6.EuclidMath.castVec]
      change ∑ x : Fin n, (rowVec B ⟨k, hkn⟩) x * star ((Submission.W6.EuclidMath.gsVec b i)[x] : ℝ) = _
      rw [hsum, hq, Rat.cast_mul]
    rw [hdot_r, hdot_g i ⟨k, hkn⟩]
    by_cases hik : i.val < k
    · rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), zero_add, Finset.sum_eq_single i]
      · rw [real_inner_smul_right, hdot_g i i, if_pos rfl, sub_self]
      · intro j _ hji; rw [real_inner_smul_right, hdot_g i j, if_neg (Ne.symm hji), mul_zero]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩) h
    · have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
          ⟪gR i, ((Submission.W6.EuclidMath.gsMu b ⟨k, hkn⟩ j : Rat) : ℝ) • gR j⟫ = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [real_inner_smul_right, hdot_g i j, if_neg (fun h => by have := (Finset.mem_filter.mp hj).2; subst h; omega), mul_zero]
      rw [hsum0, add_zero]
      by_cases heq : i = ⟨k, hkn⟩
      · subst heq; rw [if_pos rfl, Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_diag b k hkn, Rat.cast_one, one_mul, sub_self]
      · rw [if_neg heq, Submission.W6.EuclidMath.gsMu,
            Hex.GramSchmidt.Int.coeffs_upper b k i.val hkn i.isLt (by have : i.val ≠ k := fun h => heq (Fin.ext h); omega),
            Rat.cast_zero, zero_mul, sub_zero]
  let d : Compressor.Primal.Space n := rowVec B ⟨k, hkn⟩ -
    (gR ⟨k, hkn⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
      ((Submission.W6.EuclidMath.gsMu b ⟨k, hkn⟩ j : Rat) : ℝ) • gR j)
  have hd0 : d = 0 := by
    let eF : Fin n → Compressor.Primal.Space n := fun i =>
      WithLp.toLp 2 fun x : Fin n =>
        ((Submission.W6.EuclidMath.gsVec b i)[x] : ℝ) /
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq b i : Rat) : ℝ)
    have hgp : ∀ i : Fin n, (0 : ℝ) < ((Submission.W6.EuclidMath.gsNormSq b i : Rat) : ℝ) := fun i => by
      exact_mod_cast Submission.W6.EuclidMath.gsNormSq_pos hb_ind i
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i x => eF i x
    have hMMT : M * Mᵀ = 1 := by
      ext i1 i2; rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : ∑ x : Fin n, eF i1 x * eF i2 x =
          (((Submission.W6.EuclidMath.gsVec b i1).dotProduct (Submission.W6.EuclidMath.gsVec b i2) : Rat) : ℝ) /
            (Real.sqrt ((Submission.W6.EuclidMath.gsNormSq b i1 : Rat) : ℝ) *
             Real.sqrt ((Submission.W6.EuclidMath.gsNormSq b i2 : Rat) : ℝ)) := by
        rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]; simp only [eF, Rat.cast_sum, Rat.cast_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun _ _ => by ring
      simpa [M, Matrix.transpose_apply] using (hsum.trans (by
        by_cases h12 : i1 = i2
        · subst h12; rw [if_pos rfl, Real.mul_self_sqrt (hgp i1).le]; exact div_self (hgp i1).ne'
        · rw [if_neg h12, Submission.W6.EuclidMath.gsVec_orthogonal b h12, Rat.cast_zero, zero_div]))
    have hMTM := mul_eq_one_comm.mp hMMT
    apply PiLp.ext; intro col
    have hact : ∑ col2 : Fin n, (Mᵀ * M) col col2 * d col2 = d col := by rw [hMTM]; simp [Matrix.one_apply]
    rw [← hact]
    have hswap : ∑ col2 : Fin n, (Mᵀ * M) col col2 * d col2 =
        ∑ i : Fin n, (∑ col2 : Fin n, eF i col2 * d col2) * eF i col := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.of_apply]; ring
    rw [hswap]; refine Finset.sum_eq_zero fun i _ => ?_
    have hdi : ∑ col2 : Fin n, eF i col2 * d col2 = 0 := by
      have h0 := horth i
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      change ∑ col2 : Fin n, d col2 * star ((Submission.W6.EuclidMath.gsVec b i)[col2] : ℝ) = 0 at h0
      have hdiv : ∑ col2 : Fin n, eF i col2 * d col2 =
          (∑ col2 : Fin n, d col2 * star ((Submission.W6.EuclidMath.gsVec b i)[col2] : ℝ)) /
            Real.sqrt ((Submission.W6.EuclidMath.gsNormSq b i : Rat) : ℝ) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by simp only [eF, star_trivial]; ring
      rw [hdiv, h0, zero_div]
    rw [hdi, zero_mul]
  exact sub_eq_zero.mp hd0

theorem w14B_hdual_init {n pos q : Nat} (st0 : Core.State n n) (hq2 : 2 ≤ q) (hposq : pos + q ≤ n)
    (hbdry : TargetBounds.Boundary st0) (y_pad : Fin q → ℤ) (hypad_nz : ∃ r, y_pad r ≠ 0)
    (W : IntMat q) (hW_det : |W.det| = 1)
    (hWy_eu : W *ᵥ y_pad = fun r : Fin q => if r.val = q - 1 then ((vecGcd y_pad : ℕ) : ℤ) else 0)
    (hbdry_init : TargetBounds.Boundary (Core.initial (Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b))) :
    (caBSq (Core.initial (Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b)) pos (q - 1))⁻¹ ≤
      ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 := by
  obtain ⟨hUfull_det, hbFinal_entry', hbFinal_ind', -⟩ := w14B_euclid_facts hposq W hW_det st0.b hbdry.independent
  let U_full : IntMat n := embedBlock pos q hposq W
  let B_host0 : IntMat n := Matrix.of fun i j => (st0.b.row i)[j]
  let B_host' : IntMat n := U_full * B_host0
  let bFinal : Hex.Matrix Int n n := Submission.W6.EuclidMath.matApply U_full st0.b
  have hbFinal_entry : ∀ i j : Fin n, (bFinal.row i)[j] = B_host' i j := hbFinal_entry'
  have hbFinal_ind : bFinal.independent := hbFinal_ind'
  have hdual_init : (caBSq (Core.initial bFinal) pos (q - 1))⁻¹ ≤
      ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 := by
    let g := vecGcd y_pad
    have hy_ne0 : y_pad ≠ 0 := by obtain ⟨r, hr⟩ := hypad_nz; intro h0; exact hr (congrFun h0 r)
    have hg1 : 1 ≤ g := vecGcd_pos_of_ne_zero hy_ne0
    obtain ⟨y_dual, hy_pre, hy_blk, hy_norm⟩ := w14_host_y_dual_exists hbdry hposq y_pad
    have hpair := (dual_euclid_of_witness hposq (by omega) B_host0 y_pad W g hW_det hg1 hWy_eu).2.2.2.2.2.2 y_dual hy_pre hy_blk
    have hlast_lt : pos + q - 1 < n := by omega
    let last : Fin n := ⟨pos + q - 1, hlast_lt⟩
    let gR : Fin n → Compressor.Primal.Space n := fun idx =>
      WithLp.toLp 2 fun c : Fin n => ((Submission.W6.EuclidMath.gsVec bFinal idx)[c] : ℝ)
    let u : Compressor.Primal.Space n := gR last
    -- `⟪y_dual, u⟫ = g` because `gsVec bFinal last = castRow bFinal last - ∑_{j < last} μ_{last, j} gsVec bFinal j`!
    have hu_dot : ⟪y_dual, u⟫ = (g : ℝ) := by
      have hgs_eq : ∀ k (hkn : k < n), k < pos + q →
          ⟪y_dual, gR ⟨k, hkn⟩⟫ =
            if k = pos + q - 1 then (g : ℝ) else 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hkn hkq
          have hrow_k : rowVec B_host' ⟨k, hkn⟩ =
              gR ⟨k, hkn⟩ +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
                ((Submission.W6.EuclidMath.gsMu bFinal ⟨k, hkn⟩ j : Rat) : ℝ) • gR j := by
            have hB_eq : (Matrix.of fun i j => (bFinal.row i)[j] : IntMat n) = B_host' := by
              ext i j; exact hbFinal_entry i j
            simpa only [hB_eq] using svpB_gs_row_decomp bFinal hbFinal_ind k hkn
          have hpair_k : ⟪y_dual, rowVec B_host' ⟨k, hkn⟩⟫ = if k = pos + q - 1 then (g : ℝ) else 0 := by
            by_cases hke : k = pos + q - 1
            · rw [if_pos hke]; simpa [show (⟨k, hkn⟩ : Fin n) = ⟨pos + q - 1, hlast_lt⟩ from Fin.ext hke] using hpair.2.1
            · rw [if_neg hke]; exact hpair.1 ⟨k, hkn⟩ (by dsimp; omega)
          rw [hrow_k, inner_add_right, inner_sum] at hpair_k
          have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
              ⟪y_dual, ((Submission.W6.EuclidMath.gsMu bFinal ⟨k, hkn⟩ j : Rat) : ℝ) •
                (gR j)⟫ = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjk := (Finset.mem_filter.mp hj).2
            rw [real_inner_smul_right, ih j.val hjk j.isLt (by omega), if_neg (by omega), mul_zero]
          rw [hsum0, add_zero] at hpair_k; exact hpair_k
      simpa [u, last] using hgs_eq (pos + q - 1) hlast_lt (by omega)
    have hu_sq : ‖u‖ ^ 2 = caBSq (Core.initial bFinal) pos (q - 1) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum : ∑ c : Fin n, (u c) ^ 2 = ((Submission.W6.EuclidMath.gsNormSq bFinal last : Rat) : ℝ) := by
        unfold Submission.W6.EuclidMath.gsNormSq; rw [Submission.W6.EuclidMath.rat_normSq_eq_sum]
        first | simp only [u, gR, Rat.cast_sum, Rat.cast_pow] | simp [u, gR, Rat.cast_sum]
      rw [hsum, Submission.W6.EuclidMath.gsNormSq_eq_det_div hbFinal_ind last]
      have hD0 := (Core.initial_valid bFinal).d_eq (pos + (q - 1)) (by omega)
      have hD1 := (Core.initial_valid bFinal).d_eq (pos + (q - 1) + 1) (by omega)
      unfold caBSq; rw [dif_pos (by omega)]
      have hgen : ∀ k (hk : k < n + 1), ((D (Core.initial bFinal) ⟨k, hk⟩ : Int) : ℝ) =
          ((Hex.GramSchmidt.Int.gramDet bFinal k (by omega) : Int) : ℝ) := fun k hk => by
        have := (Core.initial_valid bFinal).d_eq k hk
        unfold D; exact_mod_cast this
      have hgd : ∀ k k' (hk : k ≤ n) (hk' : k' ≤ n), k = k' →
          Hex.GramSchmidt.Int.gramDet bFinal k hk = Hex.GramSchmidt.Int.gramDet bFinal k' hk' := by
        rintro k k' _ _ rfl; rfl
      have h0R : ((D (Core.initial bFinal) ⟨pos + (q - 1), by omega⟩ : Int) : ℝ) =
          (Hex.GramSchmidt.Int.gramDet bFinal (pos + q - 1) (by omega) : ℝ) :=
        (hgen _ _).trans (by rw [hgd (pos + (q - 1)) (pos + q - 1) (by omega) (by omega) (by omega)]; simp)
      have h1R : ((D (Core.initial bFinal) ⟨pos + (q - 1) + 1, by omega⟩ : Int) : ℝ) =
          (Hex.GramSchmidt.Int.gramDet bFinal (pos + q - 1 + 1) (by omega) : ℝ) :=
        (hgen _ _).trans (by rw [hgd (pos + (q - 1) + 1) (pos + q - 1 + 1) (by omega) (by omega) (by omega)]; simp)
      rw [h0R, h1R]; push_cast; rfl
    have hcs := abs_real_inner_le_norm y_dual u
    rw [hu_dot] at hcs
    have hsq : (1 : ℝ) ≤ ‖y_dual‖ ^ 2 * ‖u‖ ^ 2 := by
      have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
      have h1 : (g : ℝ) ^ 2 ≤ (‖y_dual‖ * ‖u‖) ^ 2 := by
        rw [← sq_abs (g : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [mul_pow] at h1; nlinarith
    rw [hu_sq, hy_norm] at hsq
    have hbp : 0 < caBSq (Core.initial bFinal) pos (q - 1) := by
      unfold caBSq; rw [dif_pos (by omega)]
      exact div_pos (by exact_mod_cast (hbdry_init.determinant ⟨pos + (q - 1) + 1, by omega⟩).1)
        (by exact_mod_cast (hbdry_init.determinant ⟨pos + (q - 1), by omega⟩).1)
    exact (inv_le_iff_one_le_mul₀ hbp).mpr (by linarith)
  exact hdual_init

theorem w14B_caPtr_lt64 {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) {off x : Nat}
    (hx : off + x < COMP_ARENA_BYTES) :
    caPtr (w6Heap cfg1 p k a b) off + x < 2 ^ 64 := by
  have h := hw.w14_space_lt hkp hp
  have h3 : w14TotalScratchBytes = 297267280648 := w14TotalScratchBytes_val
  have h4 : CA_BASE_OFF = 297175005960 := ca_base_off_val
  have h5 : COMP_ARENA_BYTES = 92274688 := (by decide)
  unfold caPtr
  omega

theorem svp_const_descTbOff :
    (((BitVec.ofNat 20 1).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (BitVec.ofInt 12 (-1536)) =
      BitVec.ofNat 64 CA_DESC_TB_OFF := by decide

theorem svp_const_basisOff :
    (((BitVec.ofNat 20 105600).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (672 : BitVec 12) =
      BitVec.ofNat 64 (Kind.basis.base + 16) := by decide

theorem svp_p1_idx_eq (entryBase idx : Nat) (h1 : 217 ≤ idx) (h2 : idx < 330) :
    (w14DualSvpModeBCode entryBase)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) =
      (w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) := by
  unfold w14DualSvpModeBCode
  simp only [List.append_assoc]
  conv_lhs => rw [List.getElem_append_right (by change 216 ≤ idx; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216; omega),
    List.getElem_append_left (by change idx - 216 - 1 < 113; omega)]
  conv_rhs => rw [List.getElem_append_right (by change 216 ≤ idx; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216; omega),
    List.getElem_append_left (by change idx - 216 - 1 < 113; omega)]
  simp only [List.length_singleton]

theorem svp_330_eq (entryBase : Nat) :
    (w14DualSvpModeBCode entryBase)[330]'(by rw [w14DualSvpModeBCode_length]; decide) =
      w14JalAbs .x1 (entryBase + 3363) LBL_fn_call_init := by
  unfold w14DualSvpModeBCode
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by change 216 ≤ 330; omega),
    List.getElem_append_right (by change 1 ≤ 330 - 216; omega),
    List.getElem_append_right (by change 113 ≤ 330 - 216 - 1; omega)]
  try rfl

theorem svp_p2_idx_eq (entryBase idx : Nat) (h1 : 331 ≤ idx) (h2 : idx < 338) :
    (w14DualSvpModeBCode entryBase)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) =
      (w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) := by
  unfold w14DualSvpModeBCode
  simp only [List.append_assoc]
  conv_lhs => rw [List.getElem_append_right (by change 216 ≤ idx; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216; omega),
    List.getElem_append_right (by change 113 ≤ idx - 216 - 1; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216 - 1 - 113; omega),
    List.getElem_append_left (by change idx - 216 - 1 - 113 - 1 < 7; omega)]
  conv_rhs => rw [List.getElem_append_right (by change 216 ≤ idx; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216; omega),
    List.getElem_append_right (by change 113 ≤ idx - 216 - 1; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216 - 1 - 113; omega),
    List.getElem_append_left (by change idx - 216 - 1 - 113 - 1 < 7; omega)]
  simp only [List.length_singleton]

theorem svp_338_eq (entryBase : Nat) :
    (w14DualSvpModeBCode entryBase)[338]'(by rw [w14DualSvpModeBCode_length]; decide) =
      w14JalAbs .x1 (entryBase + 3371) LBL_fn_call_reduce_test := by
  unfold w14DualSvpModeBCode
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by change 216 ≤ 338; omega),
    List.getElem_append_right (by change 1 ≤ 338 - 216; omega),
    List.getElem_append_right (by change 113 ≤ 338 - 216 - 1; omega),
    List.getElem_append_right (by change 1 ≤ 338 - 216 - 1 - 113; omega),
    List.getElem_append_right (by change 7 ≤ 338 - 216 - 1 - 113 - 1; omega)]
  try rfl

theorem svp_p3_idx_eq (entryBase idx : Nat) (h1 : 339 ≤ idx) (h2 : idx < 348) :
    (w14DualSvpModeBCode entryBase)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) =
      (w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) := by
  unfold w14DualSvpModeBCode
  simp only [List.append_assoc]
  conv_lhs => rw [List.getElem_append_right (by change 216 ≤ idx; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216; omega),
    List.getElem_append_right (by change 113 ≤ idx - 216 - 1; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216 - 1 - 113; omega),
    List.getElem_append_right (by change 7 ≤ idx - 216 - 1 - 113 - 1; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216 - 1 - 113 - 1 - 7; omega)]
  conv_rhs => rw [List.getElem_append_right (by change 216 ≤ idx; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216; omega),
    List.getElem_append_right (by change 113 ≤ idx - 216 - 1; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216 - 1 - 113; omega),
    List.getElem_append_right (by change 7 ≤ idx - 216 - 1 - 113 - 1; omega),
    List.getElem_append_right (by change 1 ≤ idx - 216 - 1 - 113 - 1 - 7; omega)]
  simp only [List.length_singleton]

private def svpB_p1_blk0 : Nat → Instruction
  | 0 => .base (.ADDI .x26 .x28 (0 : BitVec 12))
  | 1 => .base (.ADDI .x27 .x29 (0 : BitVec 12))
  | 2 => .base (.LUI .x5 (BitVec.ofNat 20 10412))
  | 3 => .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1352)))
  | 4 => .base (.ADD .x24 .x26 .x5)
  | 5 => .base (.LD .x8 .x26 (296 : BitVec 12))
  | 6 => .base (.LD .x9 .x26 (336 : BitVec 12))
  | 7 => .base (.LD .x18 .x26 (328 : BitVec 12))
  | 8 => .base (.LUI .x5 (BitVec.ofNat 20 1))
  | 9 => .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1536)))
  | 10 => .base (.ADD .x10 .x24 .x5)
  | 11 => .base (.SD .x10 .x9 (0 : BitVec 12))
  | 12 => .base (.ADDI .x5 .x0 (1 : BitVec 12))
  | 13 => .base (.SD .x10 .x5 (8 : BitVec 12))
  | 14 => .base (.ADDI .x5 .x0 (4 : BitVec 12))
  | 15 => .base (.SD .x10 .x5 (16 : BitVec 12))
  | _ => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private def svpB_p1_blk1 : Nat → Instruction
  | 0 => .base (.ADDI .x5 .x0 (4 : BitVec 12))
  | 1 => .base (.SD .x10 .x5 (24 : BitVec 12))
  | 2 => .base (.ADDI .x5 .x0 (9 : BitVec 12))
  | 3 => .base (.SD .x10 .x5 (32 : BitVec 12))
  | 4 => .base (.ADDI .x5 .x0 (4 : BitVec 12))
  | 5 => .base (.SD .x10 .x5 (40 : BitVec 12))
  | 6 => .base (.LUI .x6 (BitVec.ofNat 20 817))
  | 7 => .base (.ADD .x5 .x24 .x6)
  | 8 => .base (.SD .x10 .x5 (48 : BitVec 12))
  | 9 => .base (.LUI .x6 (BitVec.ofNat 20 963))
  | 10 => .base (.ADD .x5 .x24 .x6)
  | 11 => .base (.SD .x10 .x5 (56 : BitVec 12))
  | 12 => .base (.LUI .x6 (BitVec.ofNat 20 965))
  | 13 => .base (.ADD .x5 .x24 .x6)
  | 14 => .base (.SD .x10 .x5 (64 : BitVec 12))
  | 15 => .base (.LUI .x6 (BitVec.ofNat 20 973))
  | _ => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private def svpB_p1_blk2 : Nat → Instruction
  | 0 => .base (.ADD .x5 .x24 .x6)
  | 1 => .base (.SD .x10 .x5 (72 : BitVec 12))
  | 2 => .base (.JAL .x1 (Compressor.Common.relJalOff 3284 1989))
  | 3 => .base (.LUI .x5 (BitVec.ofNat 20 967))
  | 4 => .base (.ADD .x10 .x24 .x5)
  | 5 => .base (.LUI .x5 (BitVec.ofNat 20 660))
  | 6 => .base (.ADD .x11 .x24 .x5)
  | 7 => .base (.LUI .x5 (BitVec.ofNat 20 965))
  | 8 => .base (.ADD .x12 .x24 .x5)
  | 9 => .base (.ADDI .x13 .x9 (0 : BitVec 12))
  | 10 => .base (.ADDI .x14 .x0 (4 : BitVec 12))
  | 11 => .base (.ADDI .x15 .x24 (768 : BitVec 12))
  | 12 => .base (.JAL .x1 (Compressor.Common.relJalOff 3294 1854))
  | 13 => .base (.LUI .x5 (BitVec.ofNat 20 969))
  | 14 => .base (.ADD .x10 .x24 .x5)
  | 15 => .base (.LUI .x5 (BitVec.ofNat 20 967))
  | _ => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private def svpB_p1_blk3 : Nat → Instruction
  | 0 => .base (.ADD .x11 .x24 .x5)
  | 1 => .base (.ADDI .x12 .x8 (0 : BitVec 12))
  | 2 => .base (.ADDI .x13 .x9 (0 : BitVec 12))
  | 3 => .base (.ADDI .x14 .x0 (4 : BitVec 12))
  | 4 => .base (.JAL .x1 (Compressor.Common.relJalOff 3302 1968))
  | 5 => .base (.LUI .x5 (BitVec.ofNat 20 969))
  | 6 => .base (.ADD .x10 .x24 .x5)
  | 7 => .base (.ADDI .x11 .x18 (0 : BitVec 12))
  | 8 => .base (.ADDI .x12 .x0 (4 : BitVec 12))
  | 9 => .base (.JAL .x1 (Compressor.Common.relJalOff 3307 77))
  | 10 => .base (.BNE .x10 .x0 (Compressor.Common.relBranchOff 275 343))
  | 11 => .base (.LD .x12 .x26 (320 : BitVec 12))
  | 12 => .base (.LD .x14 .x26 (48 : BitVec 12))
  | 13 => .base (.ADDI .x15 .x0 (10 : BitVec 12))
  | 14 => .base (.MUL .x5 .x12 .x14)
  | 15 => .base (.MUL .x5 .x5 .x15)
  | _ => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private def svpB_p1_blk4 : Nat → Instruction
  | 0 => .base (.SLLI .x5 .x5 (3#6))
  | 1 => .base (.LUI .x6 (BitVec.ofNat 20 1230))
  | 2 => .base (.ADD .x21 .x24 .x6)
  | 3 => .base (.ADD .x21 .x21 .x5)
  | 4 => .base (.ADDI .x10 .x21 (0 : BitVec 12))
  | 5 => .base (.LUI .x5 (BitVec.ofNat 20 105600))
  | 6 => .base (.ADDI .x5 .x5 (672 : BitVec 12))
  | 7 => .base (.ADD .x11 .x27 .x5)
  | 8 => .base (.ADDI .x13 .x18 (0 : BitVec 12))
  | 9 => .base (.ADDI .x16 .x24 (768 : BitVec 12))
  | 10 => .base (.JAL .x1 (Compressor.Common.relJalOff 3324 2944))
  | 11 => .base (.ADDI .x10 .x24 (640 : BitVec 12))
  | 12 => .base (.LD .x5 .x26 (48 : BitVec 12))
  | 13 => .base (.SD .x10 .x5 (0 : BitVec 12))
  | 14 => .base (.LD .x5 .x26 (320 : BitVec 12))
  | 15 => .base (.SD .x10 .x5 (8 : BitVec 12))
  | _ => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private def svpB_p1_blk5 : Nat → Instruction
  | 0 => .base (.SD .x10 .x18 (16 : BitVec 12))
  | 1 => .base (.ADDI .x5 .x0 (10 : BitVec 12))
  | 2 => .base (.SD .x10 .x5 (24 : BitVec 12))
  | 3 => .base (.ADDI .x5 .x0 (4 : BitVec 12))
  | 4 => .base (.SD .x10 .x5 (32 : BitVec 12))
  | 5 => .base (.ADDI .x5 .x0 (10 : BitVec 12))
  | 6 => .base (.SD .x10 .x5 (40 : BitVec 12))
  | 7 => .base (.LUI .x6 (BitVec.ofNat 20 1230))
  | 8 => .base (.ADD .x5 .x24 .x6)
  | 9 => .base (.SD .x10 .x5 (48 : BitVec 12))
  | 10 => .base (.LUI .x6 (BitVec.ofNat 20 969))
  | 11 => .base (.ADD .x5 .x24 .x6)
  | 12 => .base (.SD .x10 .x5 (56 : BitVec 12))
  | 13 => .base (.LUI .x6 (BitVec.ofNat 20 971))
  | 14 => .base (.ADD .x5 .x24 .x6)
  | 15 => .base (.SD .x10 .x5 (64 : BitVec 12))
  | _ => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private def svpB_p1_blk6 : Nat → Instruction
  | 0 => .base (.LUI .x6 (BitVec.ofNat 20 973))
  | 1 => .base (.ADD .x5 .x24 .x6)
  | 2 => .base (.SD .x10 .x5 (72 : BitVec 12))
  | 3 => .base (.JAL .x1 (Compressor.Common.relJalOff 3349 2365))
  | 4 => .base (.ADDI .x10 .x21 (0 : BitVec 12))
  | 5 => .base (.LUI .x5 (BitVec.ofNat 20 105600))
  | 6 => .base (.ADDI .x5 .x5 (672 : BitVec 12))
  | 7 => .base (.ADD .x11 .x27 .x5)
  | 8 => .base (.LD .x12 .x26 (320 : BitVec 12))
  | 9 => .base (.ADDI .x13 .x18 (0 : BitVec 12))
  | 10 => .base (.LD .x14 .x26 (48 : BitVec 12))
  | 11 => .base (.ADDI .x15 .x0 (10 : BitVec 12))
  | 12 => .base (.ADDI .x16 .x24 (768 : BitVec 12))
  | 13 => .base (.JAL .x1 (Compressor.Common.relJalOff 3359 2988))
  | 14 => .base (.ADDI .x28 .x26 (0 : BitVec 12))
  | 15 => .base (.ADDI .x29 .x27 (0 : BitVec 12))
  | _ => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private def svpB_p1_blk7 : Nat → Instruction
  | 0 => .base (.LD .x30 .x28 (48 : BitVec 12))
  | _ => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private def svpB_p1_instr (k : Nat) : Instruction :=
  match k / 16 with
  | 0 => svpB_p1_blk0 (k % 16)
  | 1 => svpB_p1_blk1 (k % 16)
  | 2 => svpB_p1_blk2 (k % 16)
  | 3 => svpB_p1_blk3 (k % 16)
  | 4 => svpB_p1_blk4 (k % 16)
  | 5 => svpB_p1_blk5 (k % 16)
  | 6 => svpB_p1_blk6 (k % 16)
  | 7 => svpB_p1_blk7 (k % 16)
  | _ => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private def svpB_p2_instr : Nat → Instruction
  | 0 => .base (.LD .x5 .x28 (320 : BitVec 12))
  | 1 => .base (.BNE .x5 .x0 (Compressor.Common.relBranchOff 332 334))
  | 2 => .base (.ADDI .x5 .x0 (1 : BitVec 12))
  | 3 => .base (.SD .x28 .x5 (344 : BitVec 12))
  | 4 => .base (.LD .x10 .x28 (344 : BitVec 12))
  | 5 => .base (.LD .x6 .x28 (48 : BitVec 12))
  | 6 => .base (.BGE .x10 .x6 (Compressor.Common.relBranchOff 337 346))
  | _ => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private theorem svpB_p1_drop_eq :
    ((w14DualSvpModeBCode 0).drop 217).take 113 = List.ofFn (fun k : Fin 113 => svpB_p1_instr k.1) := rfl

private theorem svpB_p1_get (idx : Nat) (h1 : 217 ≤ idx) (h2 : idx < 330) :
    (w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) = svpB_p1_instr (idx - 217) := by
  have hk : idx - 217 < 113 := by omega
  have h1' : (((w14DualSvpModeBCode 0).drop 217).take 113)[idx - 217]'(by
      rw [List.length_take, List.length_drop, w14DualSvpModeBCode_length]; omega) =
      (w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [← h1']
  have h2' := congrArg (fun l => l[idx - 217]?) svpB_p1_drop_eq
  rw [List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop, w14DualSvpModeBCode_length]; omega),
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn] at h2'
  exact Option.some.inj h2'

private theorem svpB_fetch_p1 {img : Image} {entryBase idx : Nat}
    (hsl : SliceAt img (entryBase + w14OffDualSvp) (w14DualSvpModeBCode entryBase))
    (h1 : 217 ≤ idx) (h2 : idx < 330) {u : State} (hu : u.pc = pcAt (entryBase + w14OffDualSvp + idx)) :
    fetchAt img u.pc = some (svpB_p1_instr (idx - 217)) := by
  have h := fetch_of_slice hsl (k := idx) (by rw [w14DualSvpModeBCode_length]; omega) hu
  rw [svp_p1_idx_eq entryBase idx h1 h2, svpB_p1_get idx h1 h2] at h
  exact h

private theorem svpB_p2_drop_eq :
    ((w14DualSvpModeBCode 0).drop 331).take 7 = List.ofFn (fun k : Fin 7 => svpB_p2_instr k.1) := rfl

private theorem svpB_p2_get (idx : Nat) (h1 : 331 ≤ idx) (h2 : idx < 338) :
    (w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) = svpB_p2_instr (idx - 331) := by
  have hk : idx - 331 < 7 := by omega
  have h1' : (((w14DualSvpModeBCode 0).drop 331).take 7)[idx - 331]'(by
      rw [List.length_take, List.length_drop, w14DualSvpModeBCode_length]; omega) =
      (w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [← h1']
  have h2' := congrArg (fun l => l[idx - 331]?) svpB_p2_drop_eq
  rw [List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop, w14DualSvpModeBCode_length]; omega),
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn] at h2'
  exact Option.some.inj h2'

private theorem svpB_fetch_p2 {img : Image} {entryBase idx : Nat}
    (hsl : SliceAt img (entryBase + w14OffDualSvp) (w14DualSvpModeBCode entryBase))
    (h1 : 331 ≤ idx) (h2 : idx < 338) {u : State} (hu : u.pc = pcAt (entryBase + w14OffDualSvp + idx)) :
    fetchAt img u.pc = some (svpB_p2_instr (idx - 331)) := by
  have h := fetch_of_slice hsl (k := idx) (by rw [w14DualSvpModeBCode_length]; omega) hu
  rw [svp_p2_idx_eq entryBase idx h1 h2, svpB_p2_get idx h1 h2] at h
  exact h

private theorem svpB_rdW_mem {s1 s2 : State} (hm : s1.mem = s2.mem) (addr : Nat) :
    rdW s1 addr = rdW s2 addr := by
  unfold rdW MachineState.getMem; rw [hm]

private theorem svpB_tb_rd10 {b4 b6 b8 b10 b12 b14 b17 b20 b23 b26 b27 : State} {ptr : Nat}
    (hlt : ∀ i < 10, ptr + 8 * i < 2 ^ 64)
    (hmb27 : b27.mem = b26.mem)
    (h9 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 9 → rdW b26 a = rdW b23 a)
    (h8 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 8 → rdW b23 a = rdW b20 a)
    (h7 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 7 → rdW b20 a = rdW b17 a)
    (h6 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 6 → rdW b17 a = rdW b14 a)
    (h5 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 5 → rdW b14 a = rdW b12 a)
    (h4 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 4 → rdW b12 a = rdW b10 a)
    (h3 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 3 → rdW b10 a = rdW b8 a)
    (h2 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 2 → rdW b8 a = rdW b6 a)
    (h1 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 1 → rdW b6 a = rdW b4 a) :
    rdW b27 ptr = rdW b4 (ptr + 8 * 0) ∧
    rdW b27 (ptr + 8) = rdW b6 (ptr + 8 * 1) ∧
    rdW b27 (ptr + 16) = rdW b8 (ptr + 8 * 2) ∧
    rdW b27 (ptr + 24) = rdW b10 (ptr + 8 * 3) ∧
    rdW b27 (ptr + 32) = rdW b12 (ptr + 8 * 4) ∧
    rdW b27 (ptr + 40) = rdW b14 (ptr + 8 * 5) ∧
    rdW b27 (ptr + 48) = rdW b17 (ptr + 8 * 6) ∧
    rdW b27 (ptr + 56) = rdW b20 (ptr + 8 * 7) ∧
    rdW b27 (ptr + 64) = rdW b23 (ptr + 8 * 8) ∧
    rdW b27 (ptr + 72) = rdW b26 (ptr + 8 * 9) := by
  have hne : ∀ i j, i ≠ j → ptr + 8 * i ≠ ptr + 8 * j := fun i j h => by omega
  have h0_eq : ptr = ptr + 8 * 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0_eq]; exact (svpB_rdW_mem hmb27 _).trans ((h9 _ (hlt 0 (by decide)) (hne 0 9 (by decide))).trans
      ((h8 _ (hlt 0 (by decide)) (hne 0 8 (by decide))).trans ((h7 _ (hlt 0 (by decide)) (hne 0 7 (by decide))).trans
      ((h6 _ (hlt 0 (by decide)) (hne 0 6 (by decide))).trans ((h5 _ (hlt 0 (by decide)) (hne 0 5 (by decide))).trans
      ((h4 _ (hlt 0 (by decide)) (hne 0 4 (by decide))).trans ((h3 _ (hlt 0 (by decide)) (hne 0 3 (by decide))).trans
      ((h2 _ (hlt 0 (by decide)) (hne 0 2 (by decide))).trans (h1 _ (hlt 0 (by decide)) (hne 0 1 (by decide)))))))))))
  · exact (svpB_rdW_mem hmb27 _).trans ((h9 _ (hlt 1 (by decide)) (hne 1 9 (by decide))).trans
      ((h8 _ (hlt 1 (by decide)) (hne 1 8 (by decide))).trans ((h7 _ (hlt 1 (by decide)) (hne 1 7 (by decide))).trans
      ((h6 _ (hlt 1 (by decide)) (hne 1 6 (by decide))).trans ((h5 _ (hlt 1 (by decide)) (hne 1 5 (by decide))).trans
      ((h4 _ (hlt 1 (by decide)) (hne 1 4 (by decide))).trans ((h3 _ (hlt 1 (by decide)) (hne 1 3 (by decide))).trans
      (h2 _ (hlt 1 (by decide)) (hne 1 2 (by decide))))))))))
  · exact (svpB_rdW_mem hmb27 _).trans ((h9 _ (hlt 2 (by decide)) (hne 2 9 (by decide))).trans
      ((h8 _ (hlt 2 (by decide)) (hne 2 8 (by decide))).trans ((h7 _ (hlt 2 (by decide)) (hne 2 7 (by decide))).trans
      ((h6 _ (hlt 2 (by decide)) (hne 2 6 (by decide))).trans ((h5 _ (hlt 2 (by decide)) (hne 2 5 (by decide))).trans
      ((h4 _ (hlt 2 (by decide)) (hne 2 4 (by decide))).trans (h3 _ (hlt 2 (by decide)) (hne 2 3 (by decide)))))))))
  · exact (svpB_rdW_mem hmb27 _).trans ((h9 _ (hlt 3 (by decide)) (hne 3 9 (by decide))).trans
      ((h8 _ (hlt 3 (by decide)) (hne 3 8 (by decide))).trans ((h7 _ (hlt 3 (by decide)) (hne 3 7 (by decide))).trans
      ((h6 _ (hlt 3 (by decide)) (hne 3 6 (by decide))).trans ((h5 _ (hlt 3 (by decide)) (hne 3 5 (by decide))).trans
      (h4 _ (hlt 3 (by decide)) (hne 3 4 (by decide))))))))
  · exact (svpB_rdW_mem hmb27 _).trans ((h9 _ (hlt 4 (by decide)) (hne 4 9 (by decide))).trans
      ((h8 _ (hlt 4 (by decide)) (hne 4 8 (by decide))).trans ((h7 _ (hlt 4 (by decide)) (hne 4 7 (by decide))).trans
      ((h6 _ (hlt 4 (by decide)) (hne 4 6 (by decide))).trans (h5 _ (hlt 4 (by decide)) (hne 4 5 (by decide)))))))
  · exact (svpB_rdW_mem hmb27 _).trans ((h9 _ (hlt 5 (by decide)) (hne 5 9 (by decide))).trans
      ((h8 _ (hlt 5 (by decide)) (hne 5 8 (by decide))).trans ((h7 _ (hlt 5 (by decide)) (hne 5 7 (by decide))).trans
      (h6 _ (hlt 5 (by decide)) (hne 5 6 (by decide))))))
  · exact (svpB_rdW_mem hmb27 _).trans ((h9 _ (hlt 6 (by decide)) (hne 6 9 (by decide))).trans
      ((h8 _ (hlt 6 (by decide)) (hne 6 8 (by decide))).trans (h7 _ (hlt 6 (by decide)) (hne 6 7 (by decide)))))
  · exact (svpB_rdW_mem hmb27 _).trans ((h9 _ (hlt 7 (by decide)) (hne 7 9 (by decide))).trans
      (h8 _ (hlt 7 (by decide)) (hne 7 8 (by decide))))
  · exact (svpB_rdW_mem hmb27 _).trans (h9 _ (hlt 8 (by decide)) (hne 8 9 (by decide)))
  · exact svpB_rdW_mem hmb27 _

private theorem svpB_eu_rd10 {e3 e4 e5 e6 e8 e10 e12 e15 e18 e21 e24 e25 : State} {ptr : Nat}
    (hlt : ∀ i < 10, ptr + 8 * i < 2 ^ 64)
    (hme25 : e25.mem = e24.mem) (hme4 : e4.mem = e3.mem)
    (h9 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 9 → rdW e24 a = rdW e21 a)
    (h8 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 8 → rdW e21 a = rdW e18 a)
    (h7 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 7 → rdW e18 a = rdW e15 a)
    (h6 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 6 → rdW e15 a = rdW e12 a)
    (h5 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 5 → rdW e12 a = rdW e10 a)
    (h4 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 4 → rdW e10 a = rdW e8 a)
    (h3 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 3 → rdW e8 a = rdW e6 a)
    (h2 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 2 → rdW e6 a = rdW e5 a)
    (h1 : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * 1 → rdW e5 a = rdW e4 a) :
    rdW e25 ptr = rdW e3 (ptr + 8 * 0) ∧
    rdW e25 (ptr + 8) = rdW e5 (ptr + 8 * 1) ∧
    rdW e25 (ptr + 16) = rdW e6 (ptr + 8 * 2) ∧
    rdW e25 (ptr + 24) = rdW e8 (ptr + 8 * 3) ∧
    rdW e25 (ptr + 32) = rdW e10 (ptr + 8 * 4) ∧
    rdW e25 (ptr + 40) = rdW e12 (ptr + 8 * 5) ∧
    rdW e25 (ptr + 48) = rdW e15 (ptr + 8 * 6) ∧
    rdW e25 (ptr + 56) = rdW e18 (ptr + 8 * 7) ∧
    rdW e25 (ptr + 64) = rdW e21 (ptr + 8 * 8) ∧
    rdW e25 (ptr + 72) = rdW e24 (ptr + 8 * 9) := by
  have h := svpB_tb_rd10 hlt hme25 h9 h8 h7 h6 h5 h4 h3 h2 h1
  exact ⟨h.1.trans (svpB_rdW_mem hme4 _), h.2⟩

private theorem svpB_even_of_mod4 {w : Word} (h : w.toNat % 4 = 0) :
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

private theorem step_lui_add_ex {regs : MemoryRegions} {img : Image} {pc : Nat}
    {s : State} {rTmp rBase rDst : Reg} {baseVal imm : Nat}
    (hf0 : fetchAt img s.pc = some (.base (.LUI rTmp (BitVec.ofNat 20 imm))))
    (hf1 : fetchAt img (pcAt (pc + 1)) = some (.base (.ADD rDst rBase rTmp)))
    (hpc : s.pc = pcAt pc) (hTmp : rTmp ≠ .x0) (hDst : rDst ≠ .x0) (hNe : rBase ≠ rTmp)
    (hBase : s.getReg rBase = BitVec.ofNat 64 baseVal) (himm : imm < 2 ^ 19) :
    ∃ s' : State, GuardedRuns regs img s s' 2 2 ∧
      s'.pc = pcAt (pc + 2) ∧ s'.mem = s.mem ∧
      s'.getReg rDst = BitVec.ofNat 64 (baseVal + 4096 * imm) ∧
      (∀ r, r ≠ rTmp → r ≠ rDst → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hp1, hm1, ht1, hr1⟩ := step_lui_ex (regions := regs) hf0 hpc hTmp
  obtain ⟨s2, r2, hp2, hm2, hd2, hr2⟩ := step_add_ex (regions := regs) (hp1 ▸ hf1) hp1 hDst
  refine ⟨s2, r1.thenDo r2, by simpa only [Nat.add_assoc] using hp2, hm2.trans hm1, ?_,
    fun r h1 h2 => (hr2 r h2).trans (hr1 r h1)⟩
  rw [hd2, hr1 rBase hNe, hBase, ht1]
  exact svp_lui_add imm himm rfl

private theorem step_li_sd_ex {regs : MemoryRegions} {img : Image} {pc basePtr off idx imm : Nat}
    {s : State} {rTmp rBase : Reg} {nWords : Nat}
    (hf0 : fetchAt img s.pc = some (.base (.ADDI rTmp .x0 (BitVec.ofNat 12 imm))))
    (hf1 : fetchAt img (pcAt (pc + 1)) = some (.base (.SD rBase rTmp (BitVec.ofNat 12 off))))
    (hpc : s.pc = pcAt pc) (hTmp : rTmp ≠ .x0) (hNe : rBase ≠ rTmp)
    (hbuf : BufOk regs img basePtr nWords true) (hidx : idx < nWords)
    (hoff : off = 8 * idx) (hoff_lt : off < 2048) (himm : imm < 2048)
    (hBase : s.getReg rBase = BitVec.ofNat 64 basePtr) :
    ∃ s' : State, GuardedRuns regs img s s' 2 2 ∧
      s'.pc = pcAt (pc + 2) ∧
      rdW s' (basePtr + 8 * idx) = BitVec.ofNat 64 imm ∧
      (∀ a, a < 2 ^ 64 → a ≠ basePtr + 8 * idx → rdW s' a = rdW s a) ∧
      (∀ r, r ≠ rTmp → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hp1, hm1, ht1, hr1⟩ := step_li12_ex (regions := regs) hf0 hpc hTmp
  have ht1' : s1.getReg rTmp = BitVec.ofNat 64 imm := by
    rw [ht1]; exact signExtend12_ofNat_lt himm
  have haddr : s1.getReg rBase + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (basePtr + 8 * idx) := by
    rw [hr1 rBase hNe, hBase, signExtend12_ofNat_lt hoff_lt, bv64_add, hoff]
  obtain ⟨s2, r2, hp2, hw2, hfr2, hr2⟩ := step_sd_buf_ex (regions := regs) (hp1 ▸ hf1) hp1 hbuf hidx haddr
  refine ⟨s2, r1.thenDo r2, by simpa only [Nat.add_assoc] using hp2,
    by rw [hw2, ht1'],
    fun a ha hne => (hfr2 a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1]),
    fun r hr => (hr2 r).trans (hr1 r hr)⟩

private theorem step_lui_add_sd_ex {regs : MemoryRegions} {img : Image} {pc arenaPtr descPtr off idx imm : Nat}
    {s : State} {rTmp rVal rArena rDesc : Reg} {nWords : Nat}
    (hf0 : fetchAt img s.pc = some (.base (.LUI rTmp (BitVec.ofNat 20 imm))))
    (hf1 : fetchAt img (pcAt (pc + 1)) = some (.base (.ADD rVal rArena rTmp)))
    (hf2 : fetchAt img (pcAt (pc + 2)) = some (.base (.SD rDesc rVal (BitVec.ofNat 12 off))))
    (hpc : s.pc = pcAt pc) (hTmp : rTmp ≠ .x0) (hVal : rVal ≠ .x0)
    (hAT : rArena ≠ rTmp) (hDT : rDesc ≠ rTmp) (hDV : rDesc ≠ rVal)
    (hbuf : BufOk regs img descPtr nWords true) (hidx : idx < nWords)
    (hoff : off = 8 * idx) (hoff_lt : off < 2048) (himm : imm < 2 ^ 19)
    (hArena : s.getReg rArena = BitVec.ofNat 64 arenaPtr)
    (hDesc : s.getReg rDesc = BitVec.ofNat 64 descPtr) :
    ∃ s' : State, GuardedRuns regs img s s' 3 3 ∧
      s'.pc = pcAt (pc + 3) ∧
      rdW s' (descPtr + 8 * idx) = BitVec.ofNat 64 (arenaPtr + 4096 * imm) ∧
      (∀ a, a < 2 ^ 64 → a ≠ descPtr + 8 * idx → rdW s' a = rdW s a) ∧
      (∀ r, r ≠ rTmp → r ≠ rVal → s'.getReg r = s.getReg r) := by
  obtain ⟨s2, r12, hp2, hm2, hv2, hr12⟩ := step_lui_add_ex hf0 hf1 hpc hTmp hVal hAT hArena himm
  have haddr : s2.getReg rDesc + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (descPtr + 8 * idx) := by
    rw [hr12 rDesc hDT hDV, hDesc, signExtend12_ofNat_lt hoff_lt, bv64_add, hoff]
  obtain ⟨s3, r3, hp3, hw3, hfr3, hr3⟩ := step_sd_buf_ex (regions := regs) (hp2 ▸ hf2) hp2 hbuf hidx haddr
  refine ⟨s3, r12.thenDo r3, by simpa only [Nat.add_assoc] using hp3,
    by rw [hw3, hv2],
    fun a ha hne => (hfr3 a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm2]),
    fun r h1 h2 => (hr3 r).trans (hr12 r h1 h2)⟩

private theorem w14_ctrl_buf {maxDim S a b p k : Nat} {cfg1 : W6Config}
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

/-- Epilogue `346..347 → retPC`: loads `CTRL_DP_SVP_RA` and returns via `JALR x0, x1, 0`. -/
theorem w14_svp_ret346_at {maxDim S a b p k : Nat} {cfg1 : W6Config}
    {s : State} {retPC : Word}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hpc : s.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 346))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hret : rdW s (w6Heap cfg1 p k a b + W6_BASE_OFF + 304) = retPC)
    (halign : retPC.toNat % 4 = 0) :
    ∃ sf : State, GuardedRuns (w6ExtRegs cfg1 p k S a b) (w6Image cfg1) s sf 2 2 ∧
      sf.pc = retPC ∧ sf.mem = s.mem ∧
      (∀ r, r ≠ .x1 → sf.getReg r = s.getReg r) := by
  let regs1 := w6ExtRegs cfg1 p k S a b
  have hf346 : fetchAt (w6Image cfg1) s.pc = some (.base (.LD .x1 .x28 (304 : BitVec 12))) := by
    have h := fetch_of_slice hslSvp (k := 346) (by rw [w14DualSvpModeBCode_length]; decide) hpc
    rwa [svp_p3_idx_eq (w14EntryBase cfg1) 346 (by decide) (by decide)] at h
  obtain ⟨s1, r1, hp1, hm1, hx1, hr1⟩ := step_ld_buf_ex (regions := regs1) hf346 hpc
    (w14_ctrl_buf hw hkp hp 304 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hf347 : fetchAt (w6Image cfg1) s1.pc = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by
    have h := fetch_of_slice hslSvp (k := 347) (by rw [w14DualSvpModeBCode_length]; decide)
      (by simpa only [Nat.add_assoc] using hp1)
    rwa [svp_p3_idx_eq (w14EntryBase cfg1) 347 (by decide) (by decide)] at h
  obtain ⟨sf, r2, hpf, hmf, hrf⟩ := step_jalr_x0_ex (regions := regs1) (targetPc := retPC) hf347
    (by simpa only [Nat.add_assoc] using hp1) (by rw [hx1, Nat.mul_zero, Nat.add_zero, hret]; (try simp only [sext12_zero, BitVec.add_zero]); try exact svpB_even_of_mod4 halign)
  exact ⟨sf, r1.thenDo r2, hpf, hmf.trans hm1, fun r hr => (hrf r).trans (hr1 r hr)⟩

/-- Epilogue `343..347 → retPC`: restores `(x28 = w6Base1, x29 = heap1, x30 = n)` and returns to `retPC`. -/
theorem w14_svp_epilogue_at {maxDim S a b p k n : Nat} {cfg1 : W6Config}
    {s : State} {retPC : Word}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hpc : s.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 343))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hctrlN : rdW s (w6Heap cfg1 p k a b + W6_BASE_OFF + 48) = BitVec.ofNat 64 n)
    (hret : rdW s (w6Heap cfg1 p k a b + W6_BASE_OFF + 304) = retPC)
    (halign : retPC.toNat % 4 = 0) :
    ∃ sf : State, GuardedRuns (w6ExtRegs cfg1 p k S a b) (w6Image cfg1) s sf 5 5 ∧
      sf.pc = retPC ∧ sf.mem = s.mem ∧
      sf.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF) ∧
      sf.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b) ∧
      sf.getReg .x30 = BitVec.ofNat 64 n := by
  let heap1 := w6Heap cfg1 p k a b
  let regs1 := w6ExtRegs cfg1 p k S a b
  let base := w14EntryBase cfg1 + w14OffDualSvp
  have hf : ∀ idx (h1 : 339 ≤ idx) (h2 : idx < 348) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some ((w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) :=
    fun idx h1 h2 u hpu => by
      have h := fetch_of_slice hslSvp (k := idx) (by rw [w14DualSvpModeBCode_length]; omega) hpu
      rwa [svp_p3_idx_eq (w14EntryBase cfg1) idx h1 h2] at h
  obtain ⟨s1, r1, hp1, hm1, hx28_1, hr1⟩ := step_mv_ex (regions := regs1) (hf 343 (by decide) (by decide) s hpc) hpc (by decide)
  obtain ⟨s2, r2, hp2, hm2, hx29_2, hr2⟩ := step_mv_ex (regions := regs1) (hf 344 (by decide) (by decide) s1 (by simpa only [Nat.add_assoc, base] using hp1)) (by simpa only [Nat.add_assoc, base] using hp1) (by decide)
  obtain ⟨s3, r3, hp3, hm3, hx30_3, hr3⟩ := step_ld_buf_ex (regions := regs1) (hf 345 (by decide) (by decide) s2 (by simpa only [Nat.add_assoc, base] using hp2))
    (by simpa only [Nat.add_assoc, base] using hp2) (w14_ctrl_buf hw hkp hp 48 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hr2 .x28 (by decide), hx28_1, hx26, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hm3s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) := by
    rw [hr3 .x28 (by decide), hr2 .x28 (by decide), hx28_1, hx26]
  have hx29_3 : s3.getReg .x29 = BitVec.ofNat 64 heap1 := by
    rw [hr3 .x29 (by decide), hx29_2, hr1 .x27 (by decide), hx27]
  have hx30_3' : s3.getReg .x30 = BitVec.ofNat 64 n := by
    rw [hx30_3, Nat.mul_zero, Nat.add_zero, show rdW s2 _ = rdW s _ by unfold rdW MachineState.getMem; rw [hm2, hm1], hctrlN]
  obtain ⟨sf, r4, hpf, hmf, hrf⟩ := w14_svp_ret346_at hw hkp hp hslSvp (by simpa only [Nat.add_assoc, base] using hp3)
    hx28_3 (by unfold rdW MachineState.getMem; rw [hm3s]; exact hret) halign
  exact ⟨sf, ((r1.thenDo r2).thenDo r3).thenDo r4, hpf, hmf.trans hm3s,
    (hrf .x28 (by decide)).trans hx28_3, (hrf .x29 (by decide)).trans hx29_3, (hrf .x30 (by decide)).trans hx30_3'⟩

/-- Single-step `fn_call_reduce_test(row)` wrapper advancing `PrefixSizeReduced st.b row → row + 1`
while preserving `D`, `caBSq`, `TargetBounds.Boundary`, `CellLovasz64.Constants`, `gramDet`,
`memLattice`, and `BlockSubspaceSpan`! -/
theorem w14_sizeReduce_step_preserved {maxDim S a b p k n row : Nat} {cfg : W6Config}
    {values : Heap} {st : Core.State n n} {s : State} {retPC : Word}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsmall : n ≤ 1024) (hpos : 1 ≤ row) (hinside : row < n)
    (hpc : s.pc = pcAt LBL_fn_call_reduce_test)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 row)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hview : Controller64.NativeView (project values) st)
    (hbdry : TargetBounds.Boundary st)
    (hconst : CellLovasz64.Constants values)
    (hred : PrefixSizeReduced st.b row) :
    let st1 := st.sizeReduce row
    ∃ t steps cycles values1,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t (w6Heap cfg p k a b) values1 ∧
      Controller64.NativeView (project values1) st1 ∧
      TargetBounds.Boundary st1 ∧
      CellLovasz64.Constants values1 ∧
      PrefixSizeReduced st1.b (row + 1) ∧
      (∀ j : Fin (n + 1), D st1 j = D st j) ∧
      (∀ pos0 u, caBSq st1 pos0 u = caBSq st pos0 u) ∧
      Hex.GramSchmidt.Int.gramDet st1.b n le_rfl = Hex.GramSchmidt.Int.gramDet st.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice st1.b v ↔ Hex.Matrix.memLattice st.b v) ∧
      (∀ lo bound (hlo : lo ≤ row) (hrb : row < bound) (hbn : bound ≤ n), BlockSubspaceSpan st.b st1.b lo (bound - lo)) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress (w6Heap cfg p k a b) slot) = s.getMem (slotAddress (w6Heap cfg p k a b) slot)) ∧
      W6ExtraPreservedExcept (w6Heap cfg p k a b) s t [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] ∧
      steps ≤ CapacityBudget.phaseCap + 50 ∧
      cycles ≤ CapacityBudget.phaseCap + 50 := by
  let rFin : Fin n := ⟨row, hinside⟩
  have hps := w6_phase_safe_realized values st rFin hsmall hview hbdry hred s (w6Heap cfg p k a b) hreal
  have hpv := CellReductionRow64.phase_native values st rFin hsmall hview
  have hpb := hbdry.phase hsmall rFin
  have hpc3 := CellPersistent64.phase_constants values n row hconst
  have hct : CellSafety64.Digits (CellReductionRow64.phase values n row CellLovasz64.constantThree) 1 := by
    rw [hpc3.1]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
  have hcf : CellSafety64.Digits (CellReductionRow64.phase values n row CellLovasz64.constantFifty) 1 := by
    rw [hpc3.2]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
  have hls := CellLovaszSafety64.native_safe (CellReductionRow64.phase values n row)
    (st.sizeReduce row) rFin hpos hsmall hpv hpb hct hcf
  obtain ⟨t, steps, cycles, cRed, ht_pc, ht_28, ht_29, ht_30, ht_real, _, ht_slots, ht_ext, hSB, hCB⟩ :=
    w6_call_reduce_test_at hs hkp hp n row values s retPC hpc hx1 hret_even hx10 hx28 hx29 hsmall hpos hinside hslot2 hreal hps hls
  let measured := CellLovasz64.state (CellReductionRow64.phase values n row) row
  have hmv := CellLovasz64.native_view (CellReductionRow64.phase values n row) row (st.sizeReduce row) hpv
  have hmc3 := CellPersistent64.lovasz_constants (CellReductionRow64.phase values n row) row hpc3
  have hsr_red : PrefixSizeReduced (st.sizeReduce row).b (row + 1) :=
    eu_sizeReduce_prefix st hbdry rFin hred
  have hD_eq : ∀ j : Fin (n + 1), D (st.sizeReduce row) j = D st j := fun j => by
    simp only [D, Hex.Internal.LLLState.sizeReduce_d]
  have hca_eq : ∀ pos0 u, caBSq (st.sizeReduce row) pos0 u = caBSq st pos0 u := fun pos0 u => by
    unfold caBSq; split_ifs <;> simp only [hD_eq]
  have hgd_eq : Hex.GramSchmidt.Int.gramDet (st.sizeReduce row).b n le_rfl = Hex.GramSchmidt.Int.gramDet st.b n le_rfl := by
    have h1 := hpb.valid.d_eq n (Nat.lt_succ_self n)
    have h2 := hbdry.valid.d_eq n (Nat.lt_succ_self n)
    try simp only [rFin, Fin.val_mk] at h1
    have h3 : D (st.sizeReduce row) ⟨n, Nat.lt_succ_self n⟩ = D st ⟨n, Nat.lt_succ_self n⟩ := hD_eq _
    unfold D at h3; omega
  have hlat_eq : ∀ v, Hex.Matrix.memLattice (st.sizeReduce row).b v ↔ Hex.Matrix.memLattice st.b v := fun v =>
    Hex.Internal.LLLState.sizeReduce_memLattice_iff st row v
  refine ⟨t, steps, cycles, measured, cRed, ht_pc, ht_28, ht_29, ht_30, ht_real, hmv, hpb, hmc3,
    hsr_red, hD_eq, hca_eq, hgd_eq, hlat_eq,
    fun lo bound hlo hrb hbn => sizeReduce_blockSubspaceSpan st hlo hrb hbn,
    ht_slots, ht_ext, hSB, hCB⟩

/-- **5-Line Dual-Lift Ceiling Lemma (no size-reduction required!):**
If `[pos, pos + r)` (`r ≥ 2`) satisfies a universal `C`-approximate dual-SVP inequality with `C ≤ 101 / 100`,
evaluating on `y_full = e_{r-2} + round(μ_{r-1, r-2}) * e_{r-1}` gives `caBSq st pos (r-2) ≤ (100/74) * caBSq st pos (r-1)`! -/
theorem w14_dual_svp_prev_gs_le {n pos r : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hr2 : 2 ≤ r) (hposr : pos + r ≤ n)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 101 / 100)
    (hfull : ∀ y_full : Fin r → ℤ, (∃ u : Fin r, y_full u ≠ 0) →
      (caBSq st pos (r - 1))⁻¹ ≤ C * ‖action ((hostBlockR st pos r hposr)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) :
    caBSq st pos (r - 2) ≤ (100 / 74 : ℝ) * caBSq st pos (r - 1) := by
  let A := hostBlockR st pos r hposr
  have hAtri := hostBlockR_isUpperTriangular st pos r hposr
  have hApos := fun i => (hostBlockR_diag_sq hbdry hposr i).1
  have hAdet := hostBlockR_det_ne_zero hbdry hposr
  have hinv := inv_isUpperTriangular_and_diag A hAtri (fun i => (hApos i).ne')
  have hb0_pos : 0 < caBSq st pos (r - 2) := by
    rw [← (hostBlockR_diag_sq hbdry hposr ⟨r - 2, by omega⟩).2]; exact pow_pos (hApos _) 2
  have hb1_pos : 0 < caBSq st pos (r - 1) := by
    rw [← (hostBlockR_diag_sq hbdry hposr ⟨r - 1, by omega⟩).2]; exact pow_pos (hApos _) 2
  let μ : ℝ := caMu st pos (r - 1) (r - 2)
  let k_rnd : ℤ := Int.floor (μ + 1 / 2)
  have hdiff_le : |(k_rnd : ℝ) - μ| ≤ 1 / 2 := by
    have h1 : (k_rnd : ℝ) ≤ μ + 1 / 2 := Int.floor_le (μ + 1 / 2)
    have h2 : μ + 1 / 2 < (k_rnd : ℝ) + 1 := Int.lt_floor_add_one (μ + 1 / 2)
    rw [abs_le]; constructor <;> linarith
  let y : Fin r → ℤ := fun u =>
    if u.val = r - 2 then 1 else if u.val = r - 1 then k_rnd else 0
  have hy_nz : ∃ u : Fin r, y u ≠ 0 := ⟨⟨r - 2, by omega⟩, by simp [y]⟩
  have hent_off : (A⁻¹)ᵀ ⟨r - 1, by omega⟩ ⟨r - 2, by omega⟩ =
      -μ / A ⟨r - 1, by omega⟩ ⟨r - 1, by omega⟩ := by
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet))
      ⟨r - 2, by omega⟩) ⟨r - 1, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] at hmul
    have hsub : ∑ u : Fin r, A ⟨r - 2, by omega⟩ u * A⁻¹ u ⟨r - 1, by omega⟩ =
        A ⟨r - 2, by omega⟩ ⟨r - 2, by omega⟩ * A⁻¹ ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ +
        A ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ * A⁻¹ ⟨r - 1, by omega⟩ ⟨r - 1, by omega⟩ := by
      rw [← Finset.sum_subset (Finset.subset_univ ({⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin r)))]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      · intro u _ hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        have hlt : u < ⟨r - 2, by omega⟩ := Fin.mk_lt_mk.mpr (by
          have h1 : u.val ≠ r - 2 := fun h => hu.1 (Fin.ext h)
          have h2 : u.val ≠ r - 1 := fun h => hu.2 (Fin.ext h); omega)
        rw [show A ⟨r - 2, by omega⟩ u = 0 from hAtri hlt, zero_mul]
    rw [hsub, hinv.2 ⟨r - 1, by omega⟩] at hmul
    have hA_ent : A ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ = A ⟨r - 2, by omega⟩ ⟨r - 2, by omega⟩ * μ := by
      simp only [A, hostBlockR, Matrix.of_apply, if_pos (show (⟨r - 2, by omega⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)), if_pos le_rfl]
      have hμ1 : caMu st pos (r - 2) (r - 2) = 1 := by
        unfold caMu; rw [dif_pos (by omega), dif_pos (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one]
      rw [hμ1, mul_one]
    rw [hA_ent] at hmul
    rw [Matrix.transpose_apply]
    have hp0 := (hApos ⟨r - 2, by omega⟩).ne'
    have hdiv : A⁻¹ ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ = -μ * (A ⟨r - 1, by omega⟩ ⟨r - 1, by omega⟩)⁻¹ := by
      apply mul_left_cancel₀ hp0; linarith
    rw [hdiv, div_eq_mul_inv]
  have hact_le : ‖action (A⁻¹)ᵀ (intCoords y)‖ ^ 2 ≤ (caBSq st pos (r - 2))⁻¹ + (1 / 4 : ℝ) * (caBSq st pos (r - 1))⁻¹ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsplit : ∑ i : Fin r, (action (A⁻¹)ᵀ (intCoords y) i) ^ 2 =
        (action (A⁻¹)ᵀ (intCoords y) ⟨r - 2, by omega⟩) ^ 2 +
        (action (A⁻¹)ᵀ (intCoords y) ⟨r - 1, by omega⟩) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin r)))]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hlt : i.val < r - 2 := by
          have h1 : i.val ≠ r - 2 := fun h => hi.1 (Fin.ext h)
          have h2 : i.val ≠ r - 1 := fun h => hi.2 (Fin.ext h); omega
        have h0 : action (A⁻¹)ᵀ (intCoords y) i = 0 := by
          rw [action_apply]; refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hij : i < j
          · rw [Matrix.transpose_apply, hinv.1 hij, zero_mul]
          · simp [intCoords, y, show j.val ≠ r - 2 by omega, show j.val ≠ r - 1 by omega]
        rw [h0, zero_pow (by decide)]
    rw [hsplit]
    have hc0 : action (A⁻¹)ᵀ (intCoords y) ⟨r - 2, by omega⟩ = (A ⟨r - 2, by omega⟩ ⟨r - 2, by omega⟩)⁻¹ := by
      rw [action_apply, Finset.sum_eq_single ⟨r - 2, by omega⟩]
      · rw [Matrix.transpose_apply, hinv.2]; simp [intCoords, y]
      · intro j _ hne
        by_cases hj : (⟨r - 2, by omega⟩ : Fin r) < j
        · rw [Matrix.transpose_apply, hinv.1 hj, zero_mul]
        · have hjlt : j.val < r - 2 := by have : j.val ≠ r - 2 := fun h => hne (Fin.ext h); omega
          simp [intCoords, y, show j.val ≠ r - 2 by omega, show j.val ≠ r - 1 by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc1 : action (A⁻¹)ᵀ (intCoords y) ⟨r - 1, by omega⟩ =
        ((k_rnd : ℝ) - μ) / A ⟨r - 1, by omega⟩ ⟨r - 1, by omega⟩ := by
      rw [action_apply]
      rw [← Finset.sum_subset (Finset.subset_univ ({⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin r)))]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        rw [hent_off, Matrix.transpose_apply, hinv.2]
        simp only [intCoords, y, ↓reduceIte, Int.cast_one, show r - 1 ≠ r - 2 by omega]
        ring
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj1 : j.val ≠ r - 2 := fun h => hj.1 (Fin.ext h)
        have hj2 : j.val ≠ r - 1 := fun h => hj.2 (Fin.ext h)
        simp [intCoords, y, hj1, hj2]
    rw [hc0, hc1, inv_pow, div_pow, (hostBlockR_diag_sq hbdry hposr ⟨r - 2, by omega⟩).2,
        (hostBlockR_diag_sq hbdry hposr ⟨r - 1, by omega⟩).2]
    have hsq : ((k_rnd : ℝ) - μ) ^ 2 ≤ 1 / 4 := by
      have h := abs_le.mp hdiff_le
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (by linarith [h.1] : (0 : ℝ) ≤ ((k_rnd : ℝ) - μ) + 1 / 2)]
    have h2 : ((k_rnd : ℝ) - μ) ^ 2 / caBSq st pos (r - 1) ≤ (1 / 4 : ℝ) * (caBSq st pos (r - 1))⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hb1_pos.le)
    linarith
  have h1 := (hfull y hy_nz).trans (mul_le_mul_of_nonneg_left hact_le hC0)
  have h2 : (caBSq st pos (r - 1))⁻¹ * (1 - C / 4) ≤ C * (caBSq st pos (r - 2))⁻¹ := by linarith
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hb0_pos.le) hb1_pos.le
  have hsimp : caBSq st pos (r - 2) * (1 - C / 4) ≤ C * caBSq st pos (r - 1) := by
    have ha : caBSq st pos (r - 2) * ((caBSq st pos (r - 1))⁻¹ * (1 - C / 4)) * caBSq st pos (r - 1) =
        caBSq st pos (r - 2) * (1 - C / 4) := by field_simp [hb1_pos.ne']
    have hb : caBSq st pos (r - 2) * (C * (caBSq st pos (r - 2))⁻¹) * caBSq st pos (r - 1) =
        C * caBSq st pos (r - 1) := by field_simp [hb0_pos.ne']
    linarith
  have h1mC : (74 / 100 : ℝ) * C ≤ 1 - C / 4 := by linarith
  nlinarith

/-- **Unimodular Symmetry of `BlockSubspaceSpan`:**
If `BlockSubspaceSpan st1.b st2.b pos r hposr` holds and the leading `(pos + r)`-Gram determinant is
preserved (`D st2 ⟨pos + r, _⟩ = D st1 ⟨pos + r, _⟩`), then the `(pos + r) × (pos + r)` integer
transition matrix `T` satisfies `T.det² = 1`, yielding `BlockSubspaceSpan st2.b st1.b pos r hposr`! -/
theorem w14_blockSubspaceSpan_symm_of_D {n pos r : Nat} {st1 st2 : Core.State n n}
    (hbdry1 : TargetBounds.Boundary st1) (hbdry2 : TargetBounds.Boundary st2)
    (hposr : pos + r ≤ n)
    (hspan : BlockSubspaceSpan st1.b st2.b pos r hposr)
    (hD : D st2 ⟨pos + r, by omega⟩ = D st1 ⟨pos + r, by omega⟩) :
    BlockSubspaceSpan st2.b st1.b pos r hposr := by
  have hrow : ∀ i : Fin (pos + r), ∃ c : Fin (pos + r) → ℤ, ∀ col : Fin n,
      (st2.b.row ⟨i.val, by omega⟩)[col] = ∑ j : Fin (pos + r), c j * (st1.b.row ⟨j.val, by omega⟩)[col] := by
    intro i
    by_cases hip : i.val < pos
    · refine ⟨fun j => if j = i then 1 else 0, fun col => ?_⟩
      rw [hspan.1 ⟨i.val, by omega⟩ hip, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact hspan.2 ⟨i.val, by omega⟩ (by dsimp; omega) i.isLt
  choose cT hcT using hrow
  let T : Matrix (Fin (pos + r)) (Fin (pos + r)) ℤ := Matrix.of cT
  let M1 : Matrix (Fin (pos + r)) (Fin n) ℤ := Matrix.of fun i col => (st1.b.row ⟨i.val, by omega⟩)[col]
  let M2 : Matrix (Fin (pos + r)) (Fin n) ℤ := Matrix.of fun i col => (st2.b.row ⟨i.val, by omega⟩)[col]
  have hM2 : M2 = T * M1 := by
    ext i col; simp only [M1, M2, T, Matrix.mul_apply, Matrix.of_apply]; exact hcT i col
  have hgram_eq : ∀ (b : Hex.Matrix Int n n), b.independent →
      (Hex.GramSchmidt.Int.gramDet b (pos + r) hposr : ℤ) =
        ((Matrix.of fun i (col : Fin n) => (b.row ⟨i.val, by omega⟩)[col]) *
         (Matrix.of fun i (col : Fin n) => (b.row ⟨i.val, by omega⟩)[col])ᵀ : Matrix (Fin (pos + r)) (Fin (pos + r)) ℤ).det := by
    intro b hind
    have key : ∀ k (hk : k ≤ n), (Hex.GramSchmidt.Int.gramDet b k hk : ℤ) =
        Matrix.det (HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt b k hk)) := by
      intro k hk
      cases k with
      | zero => simp [Hex.GramSchmidt.Int.gramDet_zero]
      | succ k' =>
        rw [← HexMatrixTheory.bareissDet_eq_det]
        have hpos := Hex.GramSchmidt.Int.gramDet_pos b hind (k' + 1) hk (Nat.succ_pos _)
        unfold Hex.GramSchmidt.Int.gramDet at hpos ⊢; omega
    have hdot : ∀ (u v : _root_.Vector Int n), u.dotProduct v = ∑ c : Fin n, u[c] * v[c] := fun u v => by
      have hfold : ∀ (f : Fin n → ℤ), Fin.foldl n (fun acc i => acc + f i) 0 = ∑ i, f i := fun f => by
        have h := List.sum_ofFn (f := f)
        rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
        simpa only [Fin.foldl_eq_finRange_foldl] using h
      simpa only [Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using hfold (fun c : Fin n => u[c] * v[c])
    have hent : ∀ i j : Fin (pos + r), (HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt b (pos + r) hposr)) i j =
        (b.row ⟨i.val, by omega⟩).dotProduct (b.row ⟨j.val, by omega⟩) := fun i j => by
      simp [Hex.GramSchmidt.leadingGramMatrixInt, Hex.GramSchmidt.liftFinLE]
      try simp only [Hex.Matrix.getElem_getRow_nat]
      have h := Hex.Matrix.getElem_ofFn (fun (i j : Fin (pos + r)) => (b.row ⟨i.val, by omega⟩).dotProduct (b.row ⟨j.val, by omega⟩)) i j
      rw [Hex.Matrix.getElem_eq_getRow, Hex.Matrix.getElem_getRow] at h
      exact h
    rw [key (pos + r) hposr]; congr 1; ext i j
    rw [hent]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact hdot _ _
  have hdet_mul : (M2 * M2ᵀ).det = T.det * T.det * (M1 * M1ᵀ).det := by
    have hmat : M2 * M2ᵀ = T * (M1 * M1ᵀ) * Tᵀ := by
      rw [hM2, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hd1_eq : (M1 * M1ᵀ).det = D st1 ⟨pos + r, by omega⟩ := by
    unfold D; rw [hbdry1.valid.d_eq (pos + r) (by omega)]; exact (hgram_eq st1.b hbdry1.independent).symm
  have hd2_eq : (M2 * M2ᵀ).det = D st2 ⟨pos + r, by omega⟩ := by
    unfold D; rw [hbdry2.valid.d_eq (pos + r) (by omega)]; exact (hgram_eq st2.b hbdry2.independent).symm
  have hGpos : ∀ (b : Hex.Matrix Int n n), b.independent → ∀ k (hk : k ≤ n),
      (0 : ℤ) < (Hex.GramSchmidt.Int.gramDet b k hk : ℤ) := fun b hind k hk => by
    cases k with
    | zero => simp [Hex.GramSchmidt.Int.gramDet_zero]
    | succ j => exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos b hind (j + 1) hk (Nat.succ_pos _)
  have hd1_pos : (0 : ℤ) < D st1 ⟨pos + r, by omega⟩ := by
    unfold D; rw [hbdry1.valid.d_eq (pos + r) (by omega)]
    exact_mod_cast hGpos st1.b hbdry1.independent _ _
  have hTdet_sq : T.det * T.det = 1 := by
    rw [hd1_eq, hd2_eq, hD] at hdet_mul
    have h0 : (T.det * T.det - 1) * D st1 ⟨pos + r, by omega⟩ = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · linarith
    · omega
  have hTdet : T.det = 1 ∨ T.det = -1 := by
    have : T.det * T.det = 1 * 1 := by omega
    rcases mul_self_eq_mul_self_iff.mp this with h | h <;> [exact Or.inl h; exact Or.inr h]
  let Tinv : Matrix (Fin (pos + r)) (Fin (pos + r)) ℤ := T.det • T.adjugate
  have hTinv_mul : Tinv * T = 1 := by
    dsimp only [Tinv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
    rcases hTdet with h | h <;> rw [h] <;> simp
  have hM1_eq : M1 = Tinv * M2 := by rw [hM2, ← Matrix.mul_assoc, hTinv_mul, Matrix.one_mul]
  refine ⟨fun u hu => (hspan.1 u hu).symm, fun u hu1 hu2 => ⟨fun j => Tinv ⟨u.val, hu2⟩ j, fun col => ?_⟩⟩
  have h := congrFun (congrFun hM1_eq ⟨u.val, hu2⟩) col
  simpa only [M1, M2, Matrix.mul_apply, Matrix.of_apply] using h

/-- **Universal Dual-SVP Invariance under `BlockSubspaceSpan` (`[pos, pos + r)`):**
Transfers any universal dual-SVP inequality on `[pos, pos + r)` from `st1` to `st2` whenever
`BlockSubspaceSpan st1.b st2.b pos r hposr` and `D` agrees at `pos + r - 1` and `pos + r` (using pure
Bessel's inequality on the orthonormal GS basis `e1_i := gsVec st1.b i / √(gsNormSq st1.b i)`!). -/
theorem w14_dual_svp_preserved_by_prefix_span {n pos r : Nat} {st1 st2 : Core.State n n}
    (hbdry1 : TargetBounds.Boundary st1) (hbdry2 : TargetBounds.Boundary st2)
    (hr1 : 1 ≤ r) (hposr : pos + r ≤ n)
    (hspan : BlockSubspaceSpan st1.b st2.b pos r hposr)
    (hD1 : D st2 ⟨pos + r - 1, by omega⟩ = D st1 ⟨pos + r - 1, by omega⟩)
    (hD2 : D st2 ⟨pos + r, by omega⟩ = D st1 ⟨pos + r, by omega⟩)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hfull : ∀ y1 : Fin r → ℤ, (∃ u : Fin r, y1 u ≠ 0) →
      (caBSq st1 pos (r - 1))⁻¹ ≤ C * ‖action ((hostBlockR st1 pos r hposr)⁻¹)ᵀ (intCoords y1)‖ ^ 2) :
    ∀ y2 : Fin r → ℤ, (∃ u : Fin r, y2 u ≠ 0) →
      (caBSq st2 pos (r - 1))⁻¹ ≤ C * ‖action ((hostBlockR st2 pos r hposr)⁻¹)ᵀ (intCoords y2)‖ ^ 2 := by
  have hspan_symm := w14_blockSubspaceSpan_symm_of_D hbdry1 hbdry2 hposr hspan hD2
  have hbsq_eq : caBSq st2 pos (r - 1) = caBSq st1 pos (r - 1) := by
    unfold caBSq; rw [dif_pos (by omega), dif_pos (by omega)]
    have ha : pos + (r - 1) = pos + r - 1 := by omega
    have hb : pos + (r - 1) + 1 = pos + r := by omega
    have hc : pos + r - 1 + 1 = pos + r := by omega
    simp only [ha, hb, hc, hD1, hD2]
  rw [hbsq_eq]
  intro y2 hy2_nz
  let B1 : IntMat n := Matrix.of fun i j => (st1.b.row i)[j]
  let B2 : IntMat n := Matrix.of fun i j => (st2.b.row i)[j]
  obtain ⟨y_dual, hy_pre, hy_blk, hy_norm⟩ := w14_host_y_dual_exists hbdry2 hposr y2
  have hy_pre1 : ∀ j : Fin n, j.val < pos → ⟪y_dual, rowVec B1 j⟫ = 0 := fun j hj => by
    have heq : rowVec B1 j = rowVec B2 j := by
      apply PiLp.ext; intro col; simp only [rowVec, B1, B2, Matrix.of_apply]; rw [hspan_symm.1 j hj]
    rw [heq]; exact hy_pre j hj
  have hy1_ex : ∀ t : Fin r, ∃ val : ℤ, ⟪y_dual, rowVec B1 ⟨pos + t.val, by omega⟩⟫ = (val : ℝ) := fun t => by
    obtain ⟨c, hc⟩ := hspan_symm.2 ⟨pos + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    refine ⟨∑ u : Fin r, c ⟨pos + u.val, by omega⟩ * y2 u, ?_⟩
    have hrow : rowVec B1 ⟨pos + t.val, by omega⟩ =
        ∑ j : Fin (pos + r), (c j : ℝ) • rowVec B2 ⟨j.val, by omega⟩ := by
      apply PiLp.ext; intro col
      simp only [rowVec, B1, B2, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hcol := congrArg (Int.cast (R := ℝ)) (hc col)
      simpa only [Int.cast_sum, Int.cast_mul] using hcol
    rw [hrow, inner_sum]
    have hfilt : ∑ j : Fin (pos + r), ⟪y_dual, (c j : ℝ) • rowVec B2 ⟨j.val, by omega⟩⟫ =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (pos + r) => pos ≤ j.val),
          (c j : ℝ) * ⟪y_dual, rowVec B2 ⟨j.val, by omega⟩⟫ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right]
      by_cases hj : pos ≤ j.val
      · rw [if_pos hj]
      · rw [if_neg hj, hy_pre ⟨j.val, by omega⟩ (by dsimp; omega), mul_zero]
    rw [hfilt, Int.cast_sum]
    refine Finset.sum_bij (fun j _ => ⟨j.val - pos, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => Fin.ext (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; have := congrArg Fin.val h; dsimp at this; omega))
      (fun u _ => ⟨⟨pos + u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun j hj => ?_)
    have hj_ge := (Finset.mem_filter.mp hj).2
    have hidx : (⟨j.val, by omega⟩ : Fin n) = ⟨pos + (j.val - pos), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hy_blk ⟨j.val - pos, by omega⟩, Int.cast_mul]
    congr 2
    all_goals (try exact Fin.ext (by dsimp; omega))
    all_goals (try (congr 1; exact Fin.ext (by dsimp; omega)))
  choose y1 hy1 using hy1_ex
  have hy1_nz : ∃ u : Fin r, y1 u ≠ 0 := by
    by_contra h0; push_neg at h0
    obtain ⟨u, hu⟩ := hy2_nz
    obtain ⟨c, hc⟩ := hspan.2 ⟨pos + u.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hrow : rowVec B2 ⟨pos + u.val, by omega⟩ =
        ∑ j : Fin (pos + r), (c j : ℝ) • rowVec B1 ⟨j.val, by omega⟩ := by
      apply PiLp.ext; intro col
      simp only [rowVec, B1, B2, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hcol := congrArg (Int.cast (R := ℝ)) (hc col)
      simpa only [Int.cast_sum, Int.cast_mul] using hcol
    have hzero : (y2 u : ℝ) = 0 := by
      rw [← hy_blk u, hrow, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [real_inner_smul_right]
      by_cases hj : j.val < pos
      · rw [hy_pre1 ⟨j.val, by omega⟩ hj, mul_zero]
      · have hidx : (⟨j.val, by omega⟩ : Fin n) = ⟨pos + (j.val - pos), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hy1 ⟨j.val - pos, by omega⟩, h0 _, Int.cast_zero, mul_zero]
    exact hu (by exact_mod_cast hzero)
  -- Orthonormal GS basis `e1` of `st1.b`: prove `action A1ᵀ w = intCoords y1` where `w u = ⟪y_dual, e1 (pos + u)⟫`!
  let e1 : Fin n → Compressor.Primal.Space n := fun i =>
    WithLp.toLp 2 fun c : Fin n =>
      ((Submission.W6.EuclidMath.gsVec st1.b i)[c] : ℝ) /
        Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b i : Rat) : ℝ)
  have hgs_pos : ∀ i : Fin n, (0 : ℝ) < ((Submission.W6.EuclidMath.gsNormSq st1.b i : Rat) : ℝ) := fun i => by
    exact_mod_cast Submission.W6.EuclidMath.gsNormSq_pos hbdry1.independent i
  have hgs_eq_bsq : ∀ u : Fin r,
      ((Submission.W6.EuclidMath.gsNormSq st1.b ⟨pos + u.val, by omega⟩ : Rat) : ℝ) = caBSq st1 pos u.val := fun u => by
    rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hbdry1.independent]
    have hD0' := hbdry1.valid.d_eq (pos + u.val) (by omega)
    have hD1' := hbdry1.valid.d_eq (pos + u.val + 1) (by omega)
    unfold caBSq; rw [dif_pos (by omega)]
    have h0R : ((D st1 ⟨pos + u.val, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st1.b (pos + u.val) (by omega) : ℝ) := by
      unfold D; exact_mod_cast hD0'
    have h1R : ((D st1 ⟨pos + u.val + 1, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st1.b (pos + u.val + 1) (by omega) : ℝ) := by
      unfold D; exact_mod_cast hD1'
    rw [h0R, h1R]; push_cast; rfl
  have he1_ortho : ∀ i j : Fin n, ⟪e1 i, e1 j⟫ = if i = j then 1 else 0 := fun i j => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hsum : (∑ c : Fin n, e1 j c * e1 i c) =
        (((Submission.W6.EuclidMath.gsVec st1.b j).dotProduct (Submission.W6.EuclidMath.gsVec st1.b i) : Rat) : ℝ) /
          (Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b j : Rat) : ℝ) *
           Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b i : Rat) : ℝ)) := by
      rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      simp only [e1, Rat.cast_sum, Rat.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => by ring
    change (∑ c : Fin n, (e1 j).ofLp c * star ((e1 i).ofLp c)) = _
    have hrew : (∑ c : Fin n, (e1 j).ofLp c * star ((e1 i).ofLp c)) = ∑ c : Fin n, e1 j c * e1 i c :=
      Finset.sum_congr rfl fun c _ => by simp
    rw [hrew, hsum]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, Real.mul_self_sqrt (hgs_pos i).le]
      change ((Submission.W6.EuclidMath.gsNormSq st1.b i : Rat) : ℝ) / _ = 1
      exact div_self (hgs_pos i).ne'
    · rw [if_neg hij, Submission.W6.EuclidMath.gsVec_orthogonal st1.b (Ne.symm hij), Rat.cast_zero, zero_div]
  have hrow_decomp : ∀ i : Fin n,
      rowVec B1 i = ∑ j : Fin n,
        (((Submission.W6.EuclidMath.gsMu st1.b i j : Rat) : ℝ) *
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b j : Rat) : ℝ)) • e1 j := fun i => by
    apply PiLp.ext; intro c
    have hortho_eq : ∀ x : Compressor.Primal.Space n, x = ∑ j : Fin n, ⟪e1 j, x⟫ • e1 j := by
      intro x
      -- Let `M : Matrix (Fin n) (Fin n) ℝ` have rows `e1 j`: `M * Mᵀ = 1`, hence `Mᵀ * M = 1`, so `∑ j, (e1 j c) * ⟪e1 j, x⟫ = x c`!
      let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j col => e1 j col
      have hMMT : M * Mᵀ = 1 := by
        ext j1 j2; rw [Matrix.mul_apply, Matrix.one_apply]
        have h := he1_ortho j1 j2
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h
        simpa [M, Matrix.transpose_apply, dotProduct, mul_comm] using h
      have hMTM : Mᵀ * M = 1 := mul_eq_one_comm.mp hMMT
      apply PiLp.ext; intro col
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hcol := congrFun (congrFun hMTM col)
      have hact : ∑ col2 : Fin n, (Mᵀ * M) col col2 * x col2 = x col := by
        rw [hMTM]; simp [Matrix.one_apply]
      rw [← hact]
      have hswap : ∑ col2 : Fin n, (Mᵀ * M) col col2 * x col2 =
          ∑ j : Fin n, (∑ col2 : Fin n, e1 j col2 * x col2) * e1 j col := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun col2 _ => ?_
        simp only [Matrix.of_apply]; ring
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    have hdot : ∀ j : Fin n, ⟪e1 j, rowVec B1 i⟫ =
        ((Submission.W6.EuclidMath.gsMu st1.b i j : Rat) : ℝ) *
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b j : Rat) : ℝ) := fun j => by
      have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hbdry1.independent i j
      unfold Submission.W6.EuclidMath.gsCoord at hcoord
      have hdotQ : (Submission.W6.EuclidMath.castRow st1.b i).dotProduct (Submission.W6.EuclidMath.gsVec st1.b j) =
          Submission.W6.EuclidMath.gsMu st1.b i j * Submission.W6.EuclidMath.gsNormSq st1.b j :=
        (div_eq_iff (Submission.W6.EuclidMath.gsNormSq_pos hbdry1.independent j).ne').mp hcoord
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      show (∑ col : Fin n, (rowVec B1 i).ofLp col * star ((e1 j).ofLp col)) = _
      have hsum : (∑ col : Fin n, (rowVec B1 i).ofLp col * star ((e1 j).ofLp col)) =
          (((Submission.W6.EuclidMath.castRow st1.b i).dotProduct (Submission.W6.EuclidMath.gsVec st1.b j) : Rat) : ℝ) /
            Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b j : Rat) : ℝ) := by
        rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
        simp only [e1, rowVec, B1, Matrix.of_apply, Submission.W6.EuclidMath.castRow, Vector.getElem_ofFn,
          Submission.W6.EuclidMath.castVec, Vector.getElem_map, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_div, star_trivial]
        refine Finset.sum_congr rfl fun col _ => by (try simp only [Vector.getElem_map, Fin.getElem_fin, Rat.cast_intCast]); ring
      rw [hsum, hdotQ, Rat.cast_mul, mul_div_assoc]
      congr 1
      exact (div_eq_iff (Real.sqrt_pos.mpr (hgs_pos j)).ne').mpr (Real.mul_self_sqrt (hgs_pos j).le).symm
    have hxi := congrArg (fun v : Compressor.Primal.Space n => v c) (hortho_eq (rowVec B1 i))
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hxi
    simp only [hdot] at hxi
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, rowVec, B1, Matrix.of_apply, e1] using hxi
  -- Strong induction: `∀ j < pos, ⟪y_dual, e1 j⟫ = 0`!
  have hy_e1_zero : ∀ k (hkn : k < n), k < pos → ⟪y_dual, e1 ⟨k, hkn⟩⟫ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn hkpos
      have h0 := hy_pre1 ⟨k, hkn⟩ hkpos
      rw [hrow_decomp ⟨k, hkn⟩, inner_sum] at h0
      have hsingle : ∑ j : Fin n, ⟪y_dual, (((Submission.W6.EuclidMath.gsMu st1.b ⟨k, hkn⟩ j : Rat) : ℝ) *
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b j : Rat) : ℝ)) • e1 j⟫ =
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b ⟨k, hkn⟩ : Rat) : ℝ) * ⟪y_dual, e1 ⟨k, hkn⟩⟫ := by
        rw [Finset.sum_eq_single ⟨k, hkn⟩]
        · rw [real_inner_smul_right, Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_diag st1.b k hkn,
              Rat.cast_one, one_mul]
        · intro j _ hne
          rw [real_inner_smul_right]
          by_cases hlt : j.val < k
          · rw [ih j.val hlt j.isLt (by omega), mul_zero]
          · have hgt : k < j.val := by have : j.val ≠ k := fun h => hne (Fin.ext h); omega
            rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st1.b k j.val hkn j.isLt hgt,
                Rat.cast_zero, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr (hgs_pos ⟨k, hkn⟩)).ne'
  -- Now prove `action A1ᵀ w = intCoords y1` where `w u = ⟪y_dual, e1 (pos + u)⟫`!
  let A1 := hostBlockR st1 pos r hposr
  let w : Compressor.Primal.Space r := WithLp.toLp 2 fun u : Fin r => ⟪y_dual, e1 ⟨pos + u.val, by omega⟩⟫
  have hA1w : action A1ᵀ w = intCoords y1 := by
    apply PiLp.ext; intro t
    rw [action_apply]
    have hyt := hy1 t
    rw [hrow_decomp ⟨pos + t.val, by omega⟩, inner_sum] at hyt
    have hfilt : ∑ j : Fin n, ⟪y_dual, (((Submission.W6.EuclidMath.gsMu st1.b ⟨pos + t.val, by omega⟩ j : Rat) : ℝ) *
        Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b j : Rat) : ℝ)) • e1 j⟫ =
        ∑ u : Fin r, A1 u t * w u := by
      have hsub : ∑ j : Fin n, ⟪y_dual, (((Submission.W6.EuclidMath.gsMu st1.b ⟨pos + t.val, by omega⟩ j : Rat) : ℝ) *
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b j : Rat) : ℝ)) • e1 j⟫ =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => pos ≤ j.val ∧ j.val < pos + r),
            ⟪y_dual, (((Submission.W6.EuclidMath.gsMu st1.b ⟨pos + t.val, by omega⟩ j : Rat) : ℝ) *
              Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st1.b j : Rat) : ℝ)) • e1 j⟫ := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : pos ≤ j.val ∧ j.val < pos + r
        · rw [if_pos hj]
        · rw [if_neg hj, real_inner_smul_right]
          by_cases hlt : j.val < pos
          · rw [hy_e1_zero j.val j.isLt hlt, mul_zero]
          · have hgt : pos + t.val < j.val := by omega
            rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st1.b (pos + t.val) j.val (by omega) j.isLt hgt,
                Rat.cast_zero, zero_mul, zero_mul]
      rw [hsub]
      refine Finset.sum_bij (fun j hjm => ⟨j.val - pos, by have := (Finset.mem_filter.mp hjm).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; have := congrArg Fin.val h; dsimp at this; omega))
        (fun u _ => ⟨⟨pos + u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, Fin.ext (by dsimp; omega)⟩)
        (fun j hj => ?_)
      have hj_b := (Finset.mem_filter.mp hj).2
      rw [real_inner_smul_right]
      have hidx : (⟨pos + (j.val - pos), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simp only [w, A1, hostBlockR, Matrix.of_apply, hidx]
      by_cases hle : (⟨j.val - pos, by omega⟩ : Fin r) ≤ t
      · rw [if_pos hle, ← hgs_eq_bsq ⟨j.val - pos, by omega⟩, hidx]
        have hmu_eq : caMu st1 pos t.val (j.val - pos) = ((Submission.W6.EuclidMath.gsMu st1.b ⟨pos + t.val, by omega⟩ j : Rat) : ℝ) := by
          unfold caMu; rw [dif_pos (by omega), dif_pos (by omega)]
          simp only [Submission.W6.EuclidMath.gsMu, hidx]
        rw [hmu_eq]; ring
      · rw [if_neg hle, zero_mul]
        have hgt : pos + t.val < j.val := by have : ¬ j.val - pos ≤ t.val := hle; omega
        rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st1.b (pos + t.val) j.val (by omega) j.isLt hgt,
            Rat.cast_zero, zero_mul, zero_mul]
    rw [hfilt] at hyt
    simpa only [Matrix.transpose_apply, intCoords] using hyt
  have hw_eq : action (A1⁻¹)ᵀ (intCoords y1) = w := by
    rw [← hA1w, ← action_mul_apply]
    have hmul : (A1⁻¹)ᵀ * A1ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A1 (isUnit_iff_ne_zero.mpr (hostBlockR_det_ne_zero hbdry1 hposr)), Matrix.transpose_one]
    rw [hmul, action_one]
  -- Bessel's inequality: `‖w‖^2 ≤ ‖y_dual‖^2`!
  have hbessel : ‖w‖ ^ 2 ≤ ‖y_dual‖ ^ 2 := by
    let proj : Compressor.Primal.Space n := ∑ u : Fin r, (w u) • e1 ⟨pos + u.val, by omega⟩
    have hnn : 0 ≤ ‖y_dual - proj‖ ^ 2 := sq_nonneg _
    have h1 : ‖y_dual - proj‖ ^ 2 = ‖y_dual‖ ^ 2 - 2 * ⟪y_dual, proj⟫ + ‖proj‖ ^ 2 := by
      rw [norm_sub_sq_real]
    have h2 : ⟪y_dual, proj⟫ = ‖w‖ ^ 2 := by
      simp only [proj, inner_sum, real_inner_smul_right, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun u _ => by simp only [w]; ring
    have h3 : ‖proj‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
      simp only [proj, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u]
      · rw [he1_ortho, if_pos rfl, mul_one]; ring
      · intro v _ hvu
        rw [he1_ortho, if_neg (fun h => hvu (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))), mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  have hstep := hfull y1 hy1_nz
  rw [hw_eq] at hstep
  rw [← hy_norm]
  exact hstep.trans (mul_le_mul_of_nonneg_left hbessel hC0)

/-- Relaxed 1-shift `s_trim` tail domination (`C * (A j j)^2 ≤ (A (q-1) (q-1))^2` for `j < s_trim`):
suffices for BOTH Stage 4 (`s_trim < q - 1`) AND Stage 1 early exit (`s_trim = q - 1`), absorbing the
`≤ 3 / 2^{321}` Bareiss rounding slack cleanly whenever `b_j ≥ 2^{-245}` and `C ≤ 101 / 100`! -/
theorem w14_strim_tail_of_bareiss {n pos q s_trim : Nat} {st0 : Core.State n n}
    (hbdry : TargetBounds.Boundary st0) (hposq : pos + q ≤ n) (hs_lt : s_trim < q)
    (hfloor : ∀ t < q, ((2 : ℝ) ^ (245 : Nat))⁻¹ ≤ caBSq st0 pos t)
    (hstrim_lt : ∀ i (hi : i < s_trim),
      2 * bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩)
            (st0.d.get ⟨pos + i, by omega⟩) <
          bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + (q - 1) + 1, by omega⟩)
            (st0.d.get ⟨pos + (q - 1), by omega⟩))
    {C : ℝ} (hC : C ≤ 101 / 100) :
    ∀ j : Fin q, j.val < s_trim →
      C * (hostBlockR st0 pos q hposq j j) ^ 2 ≤
        (hostBlockR st0 pos q hposq ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2 := by
  intro j hj
  rw [(hostBlockR_diag_sq hbdry hposq j).2, (hostBlockR_diag_sq hbdry hposq ⟨q - 1, by omega⟩).2]
  have hd_pos : ∀ idx (hi : idx < q), 0 < (st0.d.get ⟨pos + idx, by omega⟩) := fun idx hi => by
    have := (hbdry.determinant ⟨pos + idx, by omega⟩).1
    exact_mod_cast this
  have hbsq_eq : ∀ idx (hi : idx < q),
      caBSq st0 pos idx = ((st0.d.get ⟨pos + idx + 1, by omega⟩) : ℝ) / ((st0.d.get ⟨pos + idx, by omega⟩) : ℝ) := fun idx hi => by
    unfold caBSq; rw [dif_pos (by omega)]
    simp only [LLLBounds.D, Int.cast_natCast]
  have hfl := hfloor j.val j.isLt
  rw [hbsq_eq j.val j.isLt] at hfl
  rw [hbsq_eq j.val j.isLt, hbsq_eq (q - 1) (by omega)]
  have he1 := bareissRoundU_err_le W14_P_WORDS (st0.d.get ⟨pos + j.val + 1, by omega⟩) (hd_pos j.val j.isLt)
  have he2 := bareissRoundU_err_le W14_P_WORDS (st0.d.get ⟨pos + (q - 1) + 1, by omega⟩) (hd_pos (q - 1) (by omega))
  have hlt := hstrim_lt j.val hj
  have hltR : (2 : ℝ) * ((bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + j.val + 1, by omega⟩) (st0.d.get ⟨pos + j.val, by omega⟩) : Nat) : ℝ) ≤
      ((bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + (q - 1) + 1, by omega⟩) (st0.d.get ⟨pos + (q - 1), by omega⟩) : Nat) : ℝ) := by
    exact_mod_cast (show 2 * bareissRoundU W14_P_WORDS _ _ ≤ bareissRoundU W14_P_WORDS _ _ by omega)
  have hsc : (0 : ℝ) < (2 : ℝ) ^ (64 * W14_P_WORDS) := by positivity
  have hdiv := div_le_div_of_nonneg_right hltR hsc.le
  rw [mul_div_assoc] at hdiv
  have h1 := (abs_le.mp he1).1
  have h2 := (abs_le.mp he2).2
  have hslack : 3 * (1 / (2 * (2 : ℝ) ^ (64 * W14_P_WORDS))) ≤ (99 / 100 : ℝ) * ((2 : ℝ) ^ (245 : Nat))⁻¹ := by
    unfold W14_P_WORDS
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    set_option exponentiation.threshold 1024 in norm_num
  have hbj_nn : 0 ≤ ((st0.d.get ⟨pos + j.val + 1, by omega⟩) : ℝ) / ((st0.d.get ⟨pos + j.val, by omega⟩) : ℝ) := by positivity
  have hC_le : C * (((st0.d.get ⟨pos + j.val + 1, by omega⟩) : ℝ) / ((st0.d.get ⟨pos + j.val, by omega⟩) : ℝ)) ≤
      (101 / 100 : ℝ) * (((st0.d.get ⟨pos + j.val + 1, by omega⟩) : ℝ) / ((st0.d.get ⟨pos + j.val, by omega⟩) : ℝ)) :=
    mul_le_mul_of_nonneg_right hC hbj_nn
  linarith

/-- Full-block tail domination from `C * (A j j)^2 ≤ (A (q-1) (q-1))^2` (`j < s_trim`) and suffix `C`-SVP! -/
theorem w14_strim_tail_to_full_dual_C {q s_trim : ℕ} (hs_lt : s_trim < q)
    (A : Compressor.Dual.Square q) (htri : A.IsUpperTriangular) (hpos : ∀ i : Fin q, 0 < A i i)
    {C : ℝ} (hC1 : 1 ≤ C)
    (htail : ∀ j : Fin q, j.val < s_trim → C * (A j j) ^ 2 ≤ (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2)
    (y : Fin (q - s_trim) → ℤ)
    (hsuf : ∀ y_suf : Fin (q - s_trim) → ℤ, (∃ r, y_suf r ≠ 0) →
      ‖action ((suffixBlock A s_trim hs_lt.le)⁻¹)ᵀ (intCoords y)‖ ^ 2 ≤
        C * ‖action ((suffixBlock A s_trim hs_lt.le)⁻¹)ᵀ (intCoords y_suf)‖ ^ 2) :
    let y_pad := padSuffixInt s_trim hs_lt.le y
    ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      ‖action (A⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 ≤ C * ‖action (A⁻¹)ᵀ (intCoords y_full)‖ ^ 2 := by
  intro y_pad y_full hyf_nz
  have hinv := inv_isUpperTriangular_and_diag A htri (fun i => (hpos i).ne')
  have hsuf_inv : suffixBlock A⁻¹ s_trim hs_lt.le = (suffixBlock A s_trim hs_lt.le)⁻¹ := by
    have hAdet : A.det ≠ 0 := htri.det_ne_zero_iff.mpr fun i => (hpos i).ne'
    have hAsuf_tri : (suffixBlock A s_trim hs_lt.le).IsUpperTriangular := fun i j hij => by
      simp only [suffixBlock, Matrix.submatrix_apply, suffixIdx]; exact htri (Fin.mk_lt_mk.mpr (by first | omega | (simp only [id] at *; omega)))
    have hAsuf_det : (suffixBlock A s_trim hs_lt.le).det ≠ 0 :=
      hAsuf_tri.det_ne_zero_iff.mpr fun i => (hpos _).ne'
    have hmul : suffixBlock A s_trim hs_lt.le * suffixBlock A⁻¹ s_trim hs_lt.le = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hfull := congrFun (congrFun (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet))
        (suffixIdx s_trim hs_lt.le i)) (suffixIdx s_trim hs_lt.le j)
      rw [Matrix.mul_apply, Matrix.one_apply] at hfull
      have heq_iff : suffixIdx s_trim hs_lt.le i = suffixIdx s_trim hs_lt.le j ↔ i = j :=
        ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [suffixIdx] at this; omega), fun h => h ▸ rfl⟩
      simp only [heq_iff] at hfull; rw [← hfull]
      have hfilt : ∑ r : Fin q, A (suffixIdx s_trim hs_lt.le i) r * A⁻¹ r (suffixIdx s_trim hs_lt.le j) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin q => s_trim ≤ r.val),
            A (suffixIdx s_trim hs_lt.le i) r * A⁻¹ r (suffixIdx s_trim hs_lt.le j) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : s_trim ≤ r.val
        · rw [if_pos hr]
        · have hlt : r < suffixIdx s_trim hs_lt.le i := by change r.val < s_trim + i.val; omega
          rw [if_neg hr, show A (suffixIdx s_trim hs_lt.le i) r = 0 from htri hlt, zero_mul]
      rw [hfilt]
      refine Finset.sum_bij (fun r _ => suffixIdx s_trim hs_lt.le r)
        (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change s_trim ≤ s_trim + r.val; omega⟩)
        (fun r1 _ r2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [suffixIdx] at this; omega))
        (fun r hr => ⟨⟨r.val - s_trim, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [suffixIdx]; have := (Finset.mem_filter.mp hr).2; omega)⟩)
        (fun _ _ => rfl)
    calc suffixBlock A⁻¹ s_trim hs_lt.le
        = ((suffixBlock A s_trim hs_lt.le)⁻¹ * suffixBlock A s_trim hs_lt.le) * suffixBlock A⁻¹ s_trim hs_lt.le := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAsuf_det), Matrix.one_mul]
      _ = (suffixBlock A s_trim hs_lt.le)⁻¹ * (suffixBlock A s_trim hs_lt.le * suffixBlock A⁻¹ s_trim hs_lt.le) := Matrix.mul_assoc _ _ _
      _ = (suffixBlock A s_trim hs_lt.le)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hpad_norm : ∀ u : Fin (q - s_trim) → ℤ,
      ‖action (A⁻¹)ᵀ (intCoords (padSuffixInt s_trim hs_lt.le u))‖ =
        ‖action ((suffixBlock A s_trim hs_lt.le)⁻¹)ᵀ (intCoords u)‖ := fun u => by
    rw [intCoords_padSuffixInt, action_transpose_padSuffix A⁻¹ hinv.1 s_trim hs_lt.le (intCoords u), hsuf_inv, norm_padSuffix]
  rw [hpad_norm y]
  by_cases hpref0 : ∀ j : Fin q, j.val < s_trim → y_full j = 0
  · let y_suf : Fin (q - s_trim) → ℤ := fun i => y_full ⟨s_trim + i.val, by omega⟩
    have hyf_eq : y_full = padSuffixInt s_trim hs_lt.le y_suf := by
      funext i; unfold padSuffixInt y_suf
      by_cases hi : s_trim ≤ i.val
      · rw [dif_pos hi]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dif_neg hi]; exact hpref0 i (by omega)
    have hys_nz : ∃ r, y_suf r ≠ 0 := by
      obtain ⟨r, hr⟩ := hyf_nz
      have hge : s_trim ≤ r.val := by by_contra h; exact hr (hpref0 r (by omega))
      exact ⟨⟨r.val - s_trim, by omega⟩, by simpa [y_suf, show s_trim + (r.val - s_trim) = r.val by omega] using hr⟩
    rw [hyf_eq, hpad_norm y_suf]; exact hsuf y_suf hys_nz
  · push_neg at hpref0
    have hex_nat : ∃ m : ℕ, ∃ hm : m < s_trim, y_full ⟨m, by omega⟩ ≠ 0 := by
      obtain ⟨j, hj, hnz⟩ := hpref0; exact ⟨j.val, hj, hnz⟩
    let j0 := Nat.find hex_nat
    obtain ⟨hj0_lt, hj0_nz⟩ := Nat.find_spec hex_nat
    have hj0_min : ∀ m (hm : m < j0), y_full ⟨m, by omega⟩ = 0 := fun m hm => by
      by_contra hnz; exact Nat.find_min hex_nat hm ⟨by omega, hnz⟩
    have hfull_ge : ((A ⟨j0, by omega⟩ ⟨j0, by omega⟩) ^ 2)⁻¹ ≤ ‖action (A⁻¹)ᵀ (intCoords y_full)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsingle := Finset.single_le_sum (f := fun i : Fin q => (action (A⁻¹)ᵀ (intCoords y_full) i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨j0, by omega⟩ : Fin q))
      have hent : action (A⁻¹)ᵀ (intCoords y_full) ⟨j0, by omega⟩ =
          (A ⟨j0, by omega⟩ ⟨j0, by omega⟩)⁻¹ * (y_full ⟨j0, by omega⟩ : ℝ) := by
        rw [action_apply, Finset.sum_eq_single ⟨j0, by omega⟩]
        · rw [Matrix.transpose_apply, hinv.2]; rfl
        · intro r _ hr
          by_cases hlt : r.val < j0
          · simp [intCoords, hj0_min r.val hlt]
          · have hgt : (⟨j0, by omega⟩ : Fin q) < r := Fin.mk_lt_mk.mpr (by have : r.val ≠ j0 := fun h => hr (Fin.ext h); omega)
            rw [Matrix.transpose_apply, hinv.1 hgt, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hent, mul_pow, inv_pow] at hsingle
      have hy1 : (1 : ℝ) ≤ (y_full ⟨j0, by omega⟩ : ℝ) ^ 2 := by
        have : (1 : Int) ≤ (y_full ⟨j0, by omega⟩) ^ 2 := by have := Int.one_le_abs hj0_nz; nlinarith [sq_abs (y_full ⟨j0, by omega⟩)]
        exact_mod_cast this
      exact (le_mul_of_one_le_right (inv_nonneg.mpr (sq_nonneg _)) hy1).trans hsingle
    let el : Fin (q - s_trim) → ℤ := fun u => if u.val = q - s_trim - 1 then 1 else 0
    have hel_nz : ∃ u, el u ≠ 0 := ⟨⟨q - s_trim - 1, by omega⟩, by simp [el]⟩
    have hel_norm : ‖action ((suffixBlock A s_trim hs_lt.le)⁻¹)ᵀ (intCoords el)‖ ^ 2 =
        ((A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2)⁻¹ := by
      rw [← hpad_norm el, EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single ⟨q - 1, by omega⟩]
      · rw [action_apply, Finset.sum_eq_single ⟨q - 1, by omega⟩]
        · rw [Matrix.transpose_apply, hinv.2]; simp [intCoords, padSuffixInt, el, show s_trim ≤ q - 1 by omega, show q - 1 - s_trim = q - s_trim - 1 by omega, inv_pow]
        · intro r _ hr
          have hlt : r.val < q - 1 := by have : r.val ≠ q - 1 := fun h => hr (Fin.ext h); omega
          simp only [intCoords, padSuffixInt, el]
          by_cases hle : s_trim ≤ r.val
          · rw [dif_pos hle, if_neg (by omega), Int.cast_zero, mul_zero]
          · rw [dif_neg hle, Int.cast_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        have hlt : i.val < q - 1 := by have : i.val ≠ q - 1 := fun h => hi (Fin.ext h); omega
        have h0 : action (A⁻¹)ᵀ (intCoords (padSuffixInt s_trim hs_lt.le el)) i = 0 := by
          rw [action_apply]; refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hir : i < r
          · rw [Matrix.transpose_apply, hinv.1 hir, zero_mul]
          · have hrlt : r.val < q - 1 := by omega
            simp only [intCoords, padSuffixInt, el]
            by_cases hle : s_trim ≤ r.val
            · rw [dif_pos hle, if_neg (by omega), Int.cast_zero, mul_zero]
            · rw [dif_neg hle, Int.cast_zero, mul_zero]
        rw [h0, zero_pow (by decide)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hy_ub := hsuf el hel_nz
    rw [hel_norm] at hy_ub
    have ht := htail ⟨j0, by omega⟩ hj0_lt
    have hp0 : 0 < (A ⟨j0, by omega⟩ ⟨j0, by omega⟩) ^ 2 := pow_pos (hpos _) 2
    have hpq : 0 < (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2 := pow_pos (hpos _) 2
    have hj0ne : A ⟨j0, by omega⟩ ⟨j0, by omega⟩ ≠ 0 := (hpos _).ne'
    have hq1ne : A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩ ≠ 0 := (hpos _).ne'
    have hcomp : C * ((A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2)⁻¹ ≤ ((A ⟨j0, by omega⟩ ⟨j0, by omega⟩) ^ 2)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr hp0.le)) (inv_nonneg.mpr hpq.le)
      have ha : C * (A ⟨j0, by omega⟩ ⟨j0, by omega⟩) ^ 2 * ((A ⟨j0, by omega⟩ ⟨j0, by omega⟩) ^ 2)⁻¹ *
          ((A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2)⁻¹ = C * ((A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2)⁻¹ := by
        field_simp [hp0.ne', hj0ne, hq1ne]
      have hb : (A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2 * ((A ⟨j0, by omega⟩ ⟨j0, by omega⟩) ^ 2)⁻¹ *
          ((A ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2)⁻¹ = ((A ⟨j0, by omega⟩ ⟨j0, by omega⟩) ^ 2)⁻¹ := by
        field_simp [hpq.ne', hj0ne, hq1ne]
      linarith
    have h1 : ((A ⟨j0, by omega⟩ ⟨j0, by omega⟩) ^ 2)⁻¹ ≤ C * ((A ⟨j0, by omega⟩ ⟨j0, by omega⟩) ^ 2)⁻¹ :=
      le_mul_of_one_le_left (inv_nonneg.mpr hp0.le) hC1
    exact hy_ub.trans (hcomp.trans (h1.trans (mul_le_mul_of_nonneg_left hfull_ge (by linarith))))

/-! ## Section 1: Stage 4 Execution (`217..275` → `276` or `343`) -/

/-- **Stage 4 Master Theorem (`217..275` → `276` or `343`):**
Reloads host registers, runs `triBacksub_spec` (`Z' *ᵥ z = v`), `dualLiftModeB_spec` (`y = revVec (U *ᵥ z)`),
`dualZeroPad_spec` (`y_pad = padSuffixInt s_trim _ y`), and `w14IsTrivialDual_spec` + `BNE 343`, proving:
1. `y_pad ≠ 0` and `uMax y_pad < 2^12`,
2. Full-block `C`-approximate dual-SVP on `st0` at `η_tot = 2^{-30}` (`C = ((1+η)/(1-η))^2 * (1 + 1/16384)`),
3. If trivial (`y_pad[0..q-2] = 0`): lands at `343` with `(caBSq st0 pos (q-1))⁻¹ ≤ C * ‖action (A⁻¹)ᵀ y_full‖²`,
4. If nontrivial: lands at `276` with `y_pad` stored in `ca_y_pad` (`L_y = 4`). -/
private theorem svpB_s4_tb_at {maxDim S a b p k n pos q s_trim : Nat} {cfg1 : W6Config}
    {s217 : State} {z : Fin (q - s_trim) → ℤ}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hq47 : q ≤ 47) (hs_lt : s_trim < q) (hk2 : 2 ≤ q - s_trim)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hpc : s217.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 217))
    (hx28 : s217.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s217.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hctrlS : rdW s217 (w6Heap cfg1 p k a b + W6_BASE_OFF + 296) = BitVec.ofNat 64 s_trim)
    (hctrlKP : rdW s217 (w6Heap cfg1 p k a b + W6_BASE_OFF + 336) = BitVec.ofNat 64 (q - s_trim))
    (hctrlQ : rdW s217 (w6Heap cfg1 p k a b + W6_BASE_OFF + 328) = BitVec.ofNat 64 q)
    (hZtri : (Matrix.of fun i j : Fin (q - s_trim) =>
      getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val j.val) 1).IsUpperTriangular)
    (hZbd : ∀ i j : Fin (q - s_trim),
      |getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val j.val) 1| < (2 : Int) ^ 56)
    (hZdiag : ∀ i : Fin (q - s_trim),
      (2 : ℝ) ^ (35 : Nat) ≤ (getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val i.val) 1 : ℝ))
    (hv_mem : ∀ i (hi : i < q - s_trim),
      getS s217 (caPtr (w6Heap cfg1 p k a b) CA_YUKON_OUT_OFF + 32 * i) 4 =
        ∑ j : Fin (q - s_trim),
          getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i j.val) 1 * z j)
    (hz_coord : ∀ r : Fin (q - s_trim), |z r| < (2 : Int) ^ 60) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let k' := q - s_trim
    ∃ s252 : State,
      GuardedRunsLe regs1 (w6Image cfg1) s217 s252
        (35 + triBacksubTotalCyc (w14TriBacksubCfg k'))
        (35 + triBacksubTotalCyc (w14TriBacksubCfg k')) ∧
      s252.pc = pcAt (base + 252) ∧
      s252.getReg .x8 = BitVec.ofNat 64 s_trim ∧
      s252.getReg .x9 = BitVec.ofNat 64 k' ∧
      s252.getReg .x18 = BitVec.ofNat 64 q ∧
      s252.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s252.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s252.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      MemOnlyIn s217 s252 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) ∧
      readUnitUpperH16Mat s252 (caPtr heap1 CA_U_H16_OFF) k' =
        readUnitUpperH16Mat s217 (caPtr heap1 CA_U_H16_OFF) k' ∧
      readVecS s252 (caPtr heap1 CA_Z_VEC_OFF) 4 k' = z := by
  intro heap1 regs1 base k'
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hk44' : k' ≤ 47 := by omega
  have hk'Q : k' ≤ W14_MAX_Q := by unfold W14_MAX_Q; omega
  let Z' : Matrix (Fin k') (Fin k') ℤ :=
    Matrix.of fun i j => getS s217 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1
  -- Execute RV64IM instructions `217..275`!
  have hf : ∀ idx (h1 : 217 ≤ idx) (h2 : idx < 330) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some (svpB_p1_instr (idx - 217)) :=
    fun idx h1 h2 _ hpu => svpB_fetch_p1 hslSvp h1 h2 hpu
  have hfa : ∀ idx (h1 : 217 ≤ idx) (h2 : idx < 330),
      fetchAt (w6Image cfg1) (pcAt (base + idx)) = some (svpB_p1_instr (idx - 217)) :=
    fun idx h1 h2 => svpB_fetch_p1 hslSvp h1 h2 (u := { s217 with pc := pcAt (base + idx) }) rfl
  have hbuf_ca : ∀ off words (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) words w := fun off words hal hle w => by
    rw [hregs_eq, hheap_eq]; exact w14_arena_bufOk hscr_le hal hle (by rw [← hheap_eq]; exact hsp_lt)
  -- `217..224`: reload `x26, x27, x24, x8 = s_trim, x9 = k', x18 = q`
  obtain ⟨a1, ra1, ha1, hma1, hx26_1, hra1⟩ := step_mv_ex (regions := regs1) (hf 217 (by decide) (by decide) s217 hpc) hpc (by decide)
  obtain ⟨a2, ra2, ha2, hma2, hx27_2, hra2⟩ := step_mv_ex (regions := regs1) (hf 218 (by decide) (by decide) a1 (by simpa only [Nat.add_assoc, base] using ha1)) (by simpa only [Nat.add_assoc, base] using ha1) (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx5_3, hra3⟩ := step_lui_ex (regions := regs1) (hf 219 (by decide) (by decide) a2 (by simpa only [Nat.add_assoc, base] using ha2)) (by simpa only [Nat.add_assoc, base] using ha2) (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx5_4, hra4⟩ := step_addi_ex (regions := regs1) (hf 220 (by decide) (by decide) a3 (by simpa only [Nat.add_assoc, base] using ha3)) (by simpa only [Nat.add_assoc, base] using ha3) (by decide)
  obtain ⟨a5, ra5, ha5, hma5, hx24_5, hra5⟩ := step_add_ex (regions := regs1) (hf 221 (by decide) (by decide) a4 (by simpa only [Nat.add_assoc, base] using ha4)) (by simpa only [Nat.add_assoc, base] using ha4) (by decide)
  have hx26_5 : a5.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) := by
    rw [hra5 .x26 (by decide), hra4 .x26 (by decide), hra3 .x26 (by decide), hra2 .x26 (by decide), hx26_1, hx28]
  have hx27_5 : a5.getReg .x27 = BitVec.ofNat 64 heap1 := by
    rw [hra5 .x27 (by decide), hra4 .x27 (by decide), hra3 .x27 (by decide), hx27_2, hra1 .x29 (by decide), hx29]
  have hx24_5' : a5.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) := by
    rw [hx24_5, hra4 .x26 (by decide), hra3 .x26 (by decide), hra2 .x26 (by decide), hx26_1, hx28,
        hx5_4, hx5_3, svp_const_w6Extra, bv64_add]; refine congrArg (BitVec.ofNat 64) ?_; unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega
  obtain ⟨a6, ra6, ha6, hma6, hx8_6, hra6⟩ := step_ld_buf_ex (regions := regs1) (hf 222 (by decide) (by decide) a5 (by simpa only [Nat.add_assoc, base] using ha5))
    (by simpa only [Nat.add_assoc, base] using ha5) (w14_ctrl_buf hw hkp hp 296 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hx26_5, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a7, ra7, ha7, hma7, hx9_7, hra7⟩ := step_ld_buf_ex (regions := regs1) (hf 223 (by decide) (by decide) a6 (by simpa only [Nat.add_assoc, base] using ha6))
    (by simpa only [Nat.add_assoc, base] using ha6) (w14_ctrl_buf hw hkp hp 336 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hra6 .x26 (by decide), hx26_5, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a8, ra8, ha8, hma8, hx18_8, hra8⟩ := step_ld_buf_ex (regions := regs1) (hf 224 (by decide) (by decide) a7 (by simpa only [Nat.add_assoc, base] using ha7))
    (by simpa only [Nat.add_assoc, base] using ha7) (w14_ctrl_buf hw hkp hp 328 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hra7 .x26 (by decide), hra6 .x26 (by decide), hx26_5, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hma8_eq : a8.mem = s217.mem := hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))
  have hx8_8 : a8.getReg .x8 = BitVec.ofNat 64 s_trim := by
    rw [hra8 .x8 (by decide), hra7 .x8 (by decide), hx8_6, Nat.mul_zero, Nat.add_zero]
    rw [show rdW a5 _ = rdW s217 _ by unfold rdW MachineState.getMem; rw [hma5, hma4, hma3, hma2, hma1], hctrlS]
  have hx9_8 : a8.getReg .x9 = BitVec.ofNat 64 k' := by
    rw [hra8 .x9 (by decide), hx9_7, Nat.mul_zero, Nat.add_zero]
    rw [show rdW a6 _ = rdW s217 _ by unfold rdW MachineState.getMem; rw [hma6, hma5, hma4, hma3, hma2, hma1], hctrlKP]
  have hx18_8' : a8.getReg .x18 = BitVec.ofNat 64 q := by
    rw [hx18_8, Nat.mul_zero, Nat.add_zero]
    rw [show rdW a7 _ = rdW s217 _ by unfold rdW MachineState.getMem; rw [hma7, hma6, hma5, hma4, hma3, hma2, hma1], hctrlQ]
  have hx24_8 : a8.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) :=
    (hra8 .x24 (by decide)).trans ((hra7 .x24 (by decide)).trans ((hra6 .x24 (by decide)).trans hx24_5'))
  have hx26_8 : a8.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hra8 .x26 (by decide)).trans ((hra7 .x26 (by decide)).trans ((hra6 .x26 (by decide)).trans hx26_5))
  have hx27_8 : a8.getReg .x27 = BitVec.ofNat 64 heap1 :=
    (hra8 .x27 (by decide)).trans ((hra7 .x27 (by decide)).trans ((hra6 .x27 (by decide)).trans hx27_5))
  -- `225..251`: fill `ca_desc_tb[0..9]` and call `triBacksub_spec` (`251 → 252`)!
  have htb_buf := hbuf_ca CA_DESC_TB_OFF 10 (by decide) (by decide) true
  obtain ⟨b1, rb1, hb1, hmb1, hx5_b1, hrb1⟩ := step_lui_ex (regions := regs1) (hf 225 (by decide) (by decide) a8 (by simpa only [Nat.add_assoc, base] using ha8)) (by simpa only [Nat.add_assoc, base] using ha8) (by decide)
  obtain ⟨b2, rb2, hb2, hmb2, hx5_b2, hrb2⟩ := step_addi_ex (regions := regs1) (hf 226 (by decide) (by decide) b1 (by simpa only [Nat.add_assoc, base] using hb1)) (by simpa only [Nat.add_assoc, base] using hb1) (by decide)
  obtain ⟨b3, rb3, hb3, hmb3, hx10_b3, hrb3⟩ := step_add_ex (regions := regs1) (hf 227 (by decide) (by decide) b2 (by simpa only [Nat.add_assoc, base] using hb2)) (by simpa only [Nat.add_assoc, base] using hb2) (by decide)
  have hx10_tb : b3.getReg .x10 = BitVec.ofNat 64 (caPtr heap1 CA_DESC_TB_OFF) := by
    rw [hx10_b3, hrb2 .x24 (by decide), hrb1 .x24 (by decide), hx24_8, hx5_b2, hx5_b1, svp_const_descTbOff, bv64_add]
    unfold caPtr; refine congrArg (BitVec.ofNat 64) ?_ <;> omega
  obtain ⟨b4, rb4, hb4, hw_tb0, hfr_tb0, hrb4⟩ := step_sd_buf_ex (regions := regs1) (hf 228 (by decide) (by decide) b3 (by simpa only [Nat.add_assoc, base] using hb3))
    (by simpa only [Nat.add_assoc, base] using hb3) htb_buf (i := 0) (by decide) (by rw [hx10_tb, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨b6, rb46, hb6, hw_tb1, hfr_tb1, hrb46⟩ := step_li_sd_ex (hf 229 (by decide) (by decide) b4 (by simpa only [Nat.add_assoc, base] using hb4))
    (hfa 230 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hb4) (by decide) (by decide) htb_buf (idx := 1) (by decide) rfl (by decide) (by decide) ((hrb4 .x10).trans hx10_tb)
  obtain ⟨b8, rb68, hb8, hw_tb2, hfr_tb2, hrb68⟩ := step_li_sd_ex (hf 231 (by decide) (by decide) b6 (by simpa only [Nat.add_assoc, base] using hb6))
    (hfa 232 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hb6) (by decide) (by decide) htb_buf (idx := 2) (by decide) rfl (by decide) (by decide) ((hrb46 .x10 (by decide)).trans ((hrb4 .x10).trans hx10_tb))
  obtain ⟨b10, rb810, hb10, hw_tb3, hfr_tb3, hrb810⟩ := step_li_sd_ex (hf 233 (by decide) (by decide) b8 (by simpa only [Nat.add_assoc, base] using hb8))
    (hfa 234 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hb8) (by decide) (by decide) htb_buf (idx := 3) (by decide) rfl (by decide) (by decide) ((hrb68 .x10 (by decide)).trans ((hrb46 .x10 (by decide)).trans ((hrb4 .x10).trans hx10_tb)))
  obtain ⟨b12, rb1012, hb12, hw_tb4, hfr_tb4, hrb1012⟩ := step_li_sd_ex (hf 235 (by decide) (by decide) b10 (by simpa only [Nat.add_assoc, base] using hb10))
    (hfa 236 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hb10) (by decide) (by decide) htb_buf (idx := 4) (by decide) rfl (by decide) (by decide) ((hrb810 .x10 (by decide)).trans ((hrb68 .x10 (by decide)).trans ((hrb46 .x10 (by decide)).trans ((hrb4 .x10).trans hx10_tb))))
  obtain ⟨b14, rb1214, hb14, hw_tb5, hfr_tb5, hrb1214⟩ := step_li_sd_ex (hf 237 (by decide) (by decide) b12 (by simpa only [Nat.add_assoc, base] using hb12))
    (hfa 238 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hb12) (by decide) (by decide) htb_buf (idx := 5) (by decide) rfl (by decide) (by decide) ((hrb1012 .x10 (by decide)).trans ((hrb810 .x10 (by decide)).trans ((hrb68 .x10 (by decide)).trans ((hrb46 .x10 (by decide)).trans ((hrb4 .x10).trans hx10_tb)))))
  have hb14_keep : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x10 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → b14.getReg r = b3.getReg r := fun r hr => by
    have hne : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrb1214 r hne).trans ((hrb1012 r hne).trans ((hrb810 r hne).trans ((hrb68 r hne).trans ((hrb46 r hne).trans (hrb4 r)))))
  have hb3_keep : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → b3.getReg r = a8.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrb3 r hne.2).trans ((hrb2 r hne.1).trans (hrb1 r hne.1))
  obtain ⟨b17, rb1417, hb17, hw_tb6, hfr_tb6, hrb1417⟩ := step_lui_add_sd_ex (hf 239 (by decide) (by decide) b14 (by simpa only [Nat.add_assoc, base] using hb14))
    (hfa 240 (by decide) (by decide)) (hfa 241 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hb14)
    (by decide) (by decide) (by decide) (by decide) (by decide) htb_buf (idx := 6) (by decide) rfl (by decide) (by decide)
    ((hb14_keep .x24 (by simp)).trans ((hb3_keep .x24 (by simp)).trans hx24_8)) ((hb14_keep .x10 (by simp)).trans hx10_tb)
  obtain ⟨b20, rb1720, hb20, hw_tb7, hfr_tb7, hrb1720⟩ := step_lui_add_sd_ex (hf 242 (by decide) (by decide) b17 (by simpa only [Nat.add_assoc, base] using hb17))
    (hfa 243 (by decide) (by decide)) (hfa 244 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hb17)
    (by decide) (by decide) (by decide) (by decide) (by decide) htb_buf (idx := 7) (by decide) rfl (by decide) (by decide)
    ((hrb1417 .x24 (by decide) (by decide)).trans ((hb14_keep .x24 (by simp)).trans ((hb3_keep .x24 (by simp)).trans hx24_8)))
    ((hrb1417 .x10 (by decide) (by decide)).trans ((hb14_keep .x10 (by simp)).trans hx10_tb))
  obtain ⟨b23, rb2023, hb23, hw_tb8, hfr_tb8, hrb2023⟩ := step_lui_add_sd_ex (hf 245 (by decide) (by decide) b20 (by simpa only [Nat.add_assoc, base] using hb20))
    (hfa 246 (by decide) (by decide)) (hfa 247 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hb20)
    (by decide) (by decide) (by decide) (by decide) (by decide) htb_buf (idx := 8) (by decide) rfl (by decide) (by decide)
    ((hrb1720 .x24 (by decide) (by decide)).trans ((hrb1417 .x24 (by decide) (by decide)).trans ((hb14_keep .x24 (by simp)).trans ((hb3_keep .x24 (by simp)).trans hx24_8))))
    ((hrb1720 .x10 (by decide) (by decide)).trans ((hrb1417 .x10 (by decide) (by decide)).trans ((hb14_keep .x10 (by simp)).trans hx10_tb)))
  obtain ⟨b26, rb2326, hb26, hw_tb9, hfr_tb9, hrb2326⟩ := step_lui_add_sd_ex (hf 248 (by decide) (by decide) b23 (by simpa only [Nat.add_assoc, base] using hb23))
    (hfa 249 (by decide) (by decide)) (hfa 250 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hb23)
    (by decide) (by decide) (by decide) (by decide) (by decide) htb_buf (idx := 9) (by decide) rfl (by decide) (by decide)
    ((hrb2023 .x24 (by decide) (by decide)).trans ((hrb1720 .x24 (by decide) (by decide)).trans ((hrb1417 .x24 (by decide) (by decide)).trans ((hb14_keep .x24 (by simp)).trans ((hb3_keep .x24 (by simp)).trans hx24_8)))))
    ((hrb2023 .x10 (by decide) (by decide)).trans ((hrb1720 .x10 (by decide) (by decide)).trans ((hrb1417 .x10 (by decide) (by decide)).trans ((hb14_keep .x10 (by simp)).trans hx10_tb))))
  have hjl251 : pcAt (base + 251) + signExtend21 (relJalOff 3284 1989) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffTriBacksub) := by
    rw [show base + 251 = w14EntryBase cfg1 + 3284 by unfold base w14OffDualSvp; omega,
        show w14EntryBase cfg1 + w14OffLib + w14OffTriBacksub = w14EntryBase cfg1 + 1989 by unfold w14OffLib w14OffTriBacksub; omega]
    exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨b27, rb26, hb27, hmb27, hx1_b27, hrb26⟩ := step_jal_ex (regions := regs1) (hf 251 (by decide) (by decide) b26 (by simpa only [Nat.add_assoc, base] using hb26))
    (by simpa only [Nat.add_assoc, base] using hb26) hjl251 (by decide)
  have hmb27_ca : MemOnlyIn s217 b27 (caPtr heap1 CA_DESC_TB_OFF) (caPtr heap1 (CA_DESC_TB_OFF + 80)) := fun addr ha hdisj => by
    have hne : ∀ i < 10, addr ≠ caPtr heap1 CA_DESC_TB_OFF + 8 * i := fun i hi => by unfold caPtr at *; omega
    exact (svpB_rdW_mem hmb27 addr).trans ((hfr_tb9 addr ha (hne 9 (by decide))).trans
      ((hfr_tb8 addr ha (hne 8 (by decide))).trans ((hfr_tb7 addr ha (hne 7 (by decide))).trans
      ((hfr_tb6 addr ha (hne 6 (by decide))).trans ((hfr_tb5 addr ha (hne 5 (by decide))).trans
      ((hfr_tb4 addr ha (hne 4 (by decide))).trans ((hfr_tb3 addr ha (hne 3 (by decide))).trans
      ((hfr_tb2 addr ha (hne 2 (by decide))).trans ((hfr_tb1 addr ha (hne 1 (by decide))).trans
      ((hfr_tb0 addr ha (hne 0 (by decide))).trans (svpB_rdW_mem (hmb3.trans (hmb2.trans (hmb1.trans hma8_eq))) addr)))))))))))
  have hlt64_tb : ∀ i < 10, caPtr heap1 CA_DESC_TB_OFF + 8 * i < 2 ^ 64 := fun i hi =>
    w14B_caPtr_lt64 hw hkp hp (by unfold CA_DESC_TB_OFF COMP_ARENA_BYTES; omega)
  have htb_desc : (w14TriBacksubMem heap1).DescMatches (w14TriBacksubCfg k') b27 := by
    have hr := svpB_tb_rd10 hlt64_tb hmb27 hfr_tb9 hfr_tb8 hfr_tb7 hfr_tb6 hfr_tb5 hfr_tb4 hfr_tb3 hfr_tb2 hfr_tb1
    dsimp only [TriBacksubMem.DescMatches, w14TriBacksubMem, w14TriBacksubCfg, TriBacksubCfg.L_m]
    refine ⟨hr.1.trans (hw_tb0.trans ((hb3_keep .x9 (by simp)).trans hx9_8)),
      hr.2.1.trans hw_tb1, hr.2.2.1.trans hw_tb2, hr.2.2.2.1.trans hw_tb3,
      hr.2.2.2.2.1.trans hw_tb4, hr.2.2.2.2.2.1.trans hw_tb5,
      hr.2.2.2.2.2.2.1.trans (hw_tb6.trans (congrArg (BitVec.ofNat 64) (by unfold caPtr CA_Z_PRIME_OFF; omega))),
      hr.2.2.2.2.2.2.2.1.trans (hw_tb7.trans (congrArg (BitVec.ofNat 64) (by unfold caPtr CA_YUKON_OUT_OFF; omega))),
      hr.2.2.2.2.2.2.2.2.1.trans (hw_tb8.trans (congrArg (BitVec.ofNat 64) (by unfold caPtr CA_Z_VEC_OFF; omega))),
      hr.2.2.2.2.2.2.2.2.2.trans (hw_tb9.trans (congrArg (BitVec.ofNat 64) (by unfold caPtr CA_COMP_SCR_OFF; omega)))⟩
  have htb_ok : (w14TriBacksubMem heap1).Ok regs1 (w6Image cfg1) (w14TriBacksubCfg k') := by
    rw [hregs_eq, hheap_eq]; exact w14TriBacksubMem_ok hscr_le (by rw [← hheap_eq]; exact hsp_lt) hk'Q
  let z_ex : Nat → Int := fun j => if hj : j < k' then z ⟨j, hj⟩ else 0
  have hZ_b27 : ∀ i (hi : i < k') j (hj : j < k'),
      getS b27 ((w14TriBacksubMem heap1).zMatEntry (w14TriBacksubCfg k') i j) 1 = Z' ⟨i, hi⟩ ⟨j, hj⟩ := fun i hi j hj =>
    getS_congr_ptr fun l hl => hmb27_ca _ (by have := (htb_ok.zMatEntry_buf hi hj).lt_pow64; have hLZ : (w14TriBacksubCfg k').L_Z = 1 := rfl; omega) (by
      right; dsimp only [TriBacksubMem.zMatEntry, w14TriBacksubMem, w14TriBacksubCfg, W14_L_Z]; unfold caPtr CA_DESC_TB_OFF CA_Z_PRIME_OFF; omega)
  have hv_b27 : ∀ i (hi : i < k'),
      getS b27 ((w14TriBacksubMem heap1).vEntry (w14TriBacksubCfg k') i) 4 =
        ∑ j : Fin k', Z' ⟨i, hi⟩ j * z j := fun i hi => by
    have heq : (w14TriBacksubMem heap1).vEntry (w14TriBacksubCfg k') i = caPtr heap1 CA_YUKON_OUT_OFF + 32 * i := by
      dsimp only [TriBacksubMem.vEntry, w14TriBacksubMem, w14TriBacksubCfg, W14_L_V]; omega
    rw [heq]
    exact (getS_congr_ptr fun l hl => hmb27_ca _ (by have := (htb_ok.vEntry_buf hi).lt_pow64; rw [heq] at this; have hLV : (w14TriBacksubCfg k').L_v = 4 := rfl; omega) (by
      right; unfold caPtr CA_DESC_TB_OFF CA_YUKON_OUT_OFF; omega)).trans (hv_mem i hi)
  obtain ⟨s252, rTB, hp252, hcs252, hm252_tb, hz_252⟩ :=
    triBacksub_spec (ret := base + 252) (z_ex := z_ex) hslLib.slTriBacksub (w14TriBacksubCfg_valid (by omega) hk'Q)
      htb_ok htb_desc (by unfold w14EntryBase LBL_w6_entry w14OffLib w14OffTriBacksub; rw [triBacksubCode_length]; omega)
      (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega) hb27 (by simpa only [Nat.add_assoc, base] using hx1_b27)
      (by rw [hrb26 .x10 (by decide), hrb2326 .x10 (by decide) (by decide), hrb2023 .x10 (by decide) (by decide),
              hrb1720 .x10 (by decide) (by decide), hrb1417 .x10 (by decide) (by decide), hb14_keep .x10 (by simp), hx10_tb]; rfl)
      (fun i hi => by
        erw [hZ_b27 i hi i hi]
        have h := hZdiag ⟨i, hi⟩
        have hposR : (0 : ℝ) < (Z' ⟨i, hi⟩ ⟨i, hi⟩ : ℝ) := lt_of_lt_of_le (by positivity) h
        exact_mod_cast hposR)
      (fun i hi => by
        erw [hv_b27 i hi]
        have hsub : ∑ j : Fin k', Z' ⟨i, hi⟩ j * z j = ∑ j ∈ Finset.Ici (⟨i, hi⟩ : Fin k'), Z' ⟨i, hi⟩ j * z j := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hlt : j < ⟨i, hi⟩ := not_le.mp (by simpa using hj)
          rw [show Z' ⟨i, hi⟩ j = 0 from hZtri hlt, zero_mul]
        rw [hsub]
        refine Finset.sum_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_Ico.mpr ⟨Fin.le_iff_val_le_val.mp (Finset.mem_Ici.mp hj), j.isLt⟩)
          (fun a _ b _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (Finset.mem_Ico.mp hj).1), rfl⟩)
          (fun j _ => by erw [hZ_b27 i hi j.val j.isLt]; simp only [z_ex, dif_pos j.isLt]; try rfl))
      (fun i hi m' hm' => by
        dsimp only [w14TriBacksubCfg] at *
        have hterm_bd : ∀ j : Fin k', |Z' ⟨i, hi⟩ j * z j| < (2 : Int) ^ 116 := fun j => by
          rw [abs_mul]
          have h1 := hZbd ⟨i, hi⟩ j
          have h2 := hz_coord j
          have h3 : |Z' ⟨i, hi⟩ j| * |z j| < (2 : Int) ^ 56 * (2 : Int) ^ 60 :=
            mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
          simpa only [← pow_add] using h3
        have hv_abs : |getS b27 ((w14TriBacksubMem heap1).vEntry (w14TriBacksubCfg k') i) 4| < (47 : Int) * (2 : Int) ^ 116 := by
          erw [hv_b27 i hi]
          have h1 : |∑ j : Fin k', Z' ⟨i, hi⟩ j * z j| ≤ ∑ j : Fin k', |Z' ⟨i, hi⟩ j * z j| := Finset.abs_sum_le_sum_abs _ _
          have h2 : ∑ j : Fin k', |Z' ⟨i, hi⟩ j * z j| < ∑ _j : Fin k', (2 : Int) ^ 116 := by
            apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j _ => hterm_bd j)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
          have hk44 : (k' : Int) ≤ 47 := by exact_mod_cast hk44'
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right hk44 (by positivity)))
        have hs_abs : |∑ t ∈ Finset.range m', getS b27 ((w14TriBacksubMem heap1).zMatEntry (w14TriBacksubCfg k') i (i + 1 + t)) 1 * z_ex (i + 1 + t)| ≤
            (47 : Int) * (2 : Int) ^ 116 := by
          have h1 := Finset.abs_sum_le_sum_abs (fun t => getS b27 ((w14TriBacksubMem heap1).zMatEntry (w14TriBacksubCfg k') i (i + 1 + t)) 1 * z_ex (i + 1 + t)) (Finset.range m')
          have h2 : ∑ t ∈ Finset.range m', |getS b27 ((w14TriBacksubMem heap1).zMatEntry (w14TriBacksubCfg k') i (i + 1 + t)) 1 * z_ex (i + 1 + t)| ≤
              ∑ _t ∈ Finset.range m', (2 : Int) ^ 116 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht_lt : i + 1 + t < k' := by have := Finset.mem_range.mp ht; omega
            erw [hZ_b27 i hi (i + 1 + t) ht_lt]; simp only [z_ex, dif_pos ht_lt]
            exact (hterm_bd ⟨i + 1 + t, ht_lt⟩).le
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
          have hm47 : (m' : Int) ≤ 47 := by exact_mod_cast (show m' ≤ 47 by have := hk44'; omega)
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hm47 (by positivity)))
        have htot := (abs_sub _ _).trans (add_le_add hv_abs.le hs_abs)
        have hbig : (47 : Int) * (2 : Int) ^ 116 + (47 : Int) * (2 : Int) ^ 116 < (2 : Int) ^ (64 * 9 - 1) := by decide
        have habs_lt : |getS b27 ((w14TriBacksubMem heap1).vEntry (w14TriBacksubCfg k') i) 4 -
            ∑ t ∈ Finset.range m', getS b27 ((w14TriBacksubMem heap1).zMatEntry (w14TriBacksubCfg k') i (i + 1 + t)) 1 * z_ex (i + 1 + t)| <
            (2 : Int) ^ (64 * 9 - 1) := lt_of_le_of_lt htot hbig
        exact abs_lt.mp habs_lt)
      (fun i hi => by
        dsimp only [z_ex, w14TriBacksubCfg]; have hi' : i < k' := hi; rw [dif_pos hi']
        have h1 := hz_coord ⟨i, hi'⟩
        have h2 : (2 : Int) ^ 60 ≤ (2 : Int) ^ (64 * 4 - 1) := by decide
        have h3 := abs_lt.mp (lt_of_lt_of_le h1 h2)
        exact ⟨h3.1.le, h3.2⟩)
  have hkeep252 : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s252.getReg r = a8.getReg r := fun r hr => by
    have hcs : IsCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved]
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hcs252 r hcs).trans ((hrb26 r hne.1).trans ((hrb2326 r hne.2.2 hne.2.1).trans ((hrb2023 r hne.2.2 hne.2.1).trans
      ((hrb1720 r hne.2.2 hne.2.1).trans ((hrb1417 r hne.2.2 hne.2.1).trans ((hb14_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans (hb3_keep r hr)))))))
  have hm252_ca : MemOnlyIn s217 s252 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) :=
    (hmb27_ca.mono (by unfold caPtr CA_DESC_TB_OFF; omega) (by unfold caPtr CA_DESC_TB_OFF COMP_ARENA_BYTES; omega)).trans
      (fun addr ha hdisj => hm252_tb.rdW_eq ha (fun hm => by
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [w14TriBacksubMem, w14TriBacksubCfg, W14_L_Y] at h1 h2; unfold caPtr CA_Z_VEC_OFF COMP_ARENA_BYTES at *; omega
        · have hscr : (w14TriBacksubCfg k').scratchWords = 65 := rfl
          rw [hscr] at h2; dsimp only [w14TriBacksubMem] at h1 h2; unfold caPtr CA_COMP_SCR_OFF COMP_ARENA_BYTES at *; omega))
  have hU_252 : readUnitUpperH16Mat s252 (caPtr heap1 CA_U_H16_OFF) k' =
      readUnitUpperH16Mat s217 (caPtr heap1 CA_U_H16_OFF) k' := by
    have hcnt_le : colUpperCount k' ≤ 47 * 46 / 2 := by unfold colUpperCount; have h := Nat.mul_le_mul hk44' (show k' - 1 ≤ 46 by omega); omega
    have hmod8 : caPtr heap1 CA_U_H16_OFF % 8 = 0 := by unfold caPtr CA_U_H16_OFF; have := ca_base_off_mod8; have := (w6Heap_aligned cfg1 (by simp [hw.hoff0]) p k a b : heap1 % 8 = 0); omega
    have hlt64U : caPtr heap1 CA_U_H16_OFF + 2 * colUpperCount k' < 2 ^ 64 :=
      w14B_caPtr_lt64 hw hkp hp (x := 2 * colUpperCount k') (off := CA_U_H16_OFF) (by unfold CA_U_H16_OFF COMP_ARENA_BYTES; omega)
    refine w14B_readU_c262 hm252_tb rfl hmb27_ca hlt64U hmod8 (fun a h1 h2 => ?_) (by unfold caPtr CA_DESC_TB_OFF CA_U_H16_OFF; omega)
    have ha2 : a < caPtr heap1 (CA_U_H16_OFF + 8 * 4584) := lt_of_lt_of_le h2 (by unfold caPtr; omega)
    exact fun h => h.elim (fun h => absurd h.1 (not_le.mpr (w14B_U_below_tb heap1 ha2).1)) (fun h => absurd h.1 (not_le.mpr (w14B_U_below_tb heap1 ha2).2))
  have hz_252_vec : readVecS s252 (caPtr heap1 CA_Z_VEC_OFF) 4 k' = z := by
    funext i; unfold readVecS
    have h1 := hz_252 i.val i.isLt
    dsimp only [TriBacksubMem.zVecEntry, w14TriBacksubMem, w14TriBacksubCfg, z_ex, W14_L_Y] at h1
    rw [dif_pos i.isLt] at h1
    rw [show caPtr heap1 CA_Z_VEC_OFF + 8 * 4 * i.val = caPtr heap1 CA_Z_VEC_OFF + 8 * (i.val * 4) by ring]
    exact h1
  have r1 : GuardedRuns regs1 (w6Image cfg1) s217 a8 8 8 :=
    ((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8
  have r2 : GuardedRuns regs1 (w6Image cfg1) a8 b27 27 27 :=
    ((((((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb46).thenDo rb68).thenDo rb810).thenDo rb1012).thenDo rb1214).thenDo rb1417).thenDo rb1720).thenDo rb2023).thenDo rb2326).thenDo rb26
  exact ⟨s252, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rTB).mono (by omega) (by omega),
    hp252, (hkeep252 .x8 (by simp)).trans hx8_8, (hkeep252 .x9 (by simp)).trans hx9_8,
    (hkeep252 .x18 (by simp)).trans hx18_8', (hkeep252 .x24 (by simp)).trans hx24_8,
    (hkeep252 .x26 (by simp)).trans hx26_8, (hkeep252 .x27 (by simp)).trans hx27_8,
    hm252_ca, hU_252, hz_252_vec⟩

private theorem svpB_s4_lift_pad_triv_at {maxDim S a b p k q s_trim : Nat} {cfg1 : W6Config}
    {s252 : State} {U : Matrix (Fin (q - s_trim)) (Fin (q - s_trim)) ℤ} {z : Fin (q - s_trim) → ℤ}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hq47 : q ≤ 47) (hs_lt : s_trim < q) (hk2 : 2 ≤ q - s_trim)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hp252 : s252.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 252))
    (hx8_252 : s252.getReg .x8 = BitVec.ofNat 64 s_trim)
    (hx9_252 : s252.getReg .x9 = BitVec.ofNat 64 (q - s_trim))
    (hx18_252 : s252.getReg .x18 = BitVec.ofNat 64 q)
    (hx24_252 : s252.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0))
    (hx26_252 : s252.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27_252 : s252.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hU_252 : readUnitUpperH16Mat s252 (caPtr (w6Heap cfg1 p k a b) CA_U_H16_OFF) (q - s_trim) = U)
    (hz_252_vec : readVecS s252 (caPtr (w6Heap cfg1 p k a b) CA_Z_VEC_OFF) 4 (q - s_trim) = z)
    (hypad_coord : ∀ i : Fin q, |padSuffixInt s_trim (le_of_lt hs_lt) (revVec (U *ᵥ z)) i| < (2 : Int) ^ 13) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let k' := q - s_trim
    let y_pad : Fin q → ℤ := padSuffixInt s_trim (le_of_lt hs_lt) (revVec (U *ᵥ z))
    ∃ sf : State,
      GuardedRunsLe regs1 (w6Image cfg1) s252 sf
        (45 + (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
          (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4)))
        (45 + (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
          (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4))) ∧
      sf.pc = (if ∀ i (hi : i < q - 1), y_pad ⟨i, by omega⟩ = 0 then pcAt (base + 343) else pcAt (base + 276)) ∧
      sf.getReg .x18 = BitVec.ofNat 64 q ∧
      sf.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      sf.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      MemOnlyIn s252 sf (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) ∧
      readVecS sf (caPtr heap1 CA_Y_PAD_OFF) 4 q = y_pad := by
  intro heap1 regs1 base k' y_pad
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hk44' : k' ≤ 47 := by omega
  have hf : ∀ idx (h1 : 217 ≤ idx) (h2 : idx < 330) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some (svpB_p1_instr (idx - 217)) :=
    fun idx h1 h2 _ hpu => svpB_fetch_p1 hslSvp h1 h2 hpu
  have hfa : ∀ idx (h1 : 217 ≤ idx) (h2 : idx < 330),
      fetchAt (w6Image cfg1) (pcAt (base + idx)) = some (svpB_p1_instr (idx - 217)) :=
    fun idx h1 h2 => svpB_fetch_p1 hslSvp h1 h2 (u := { s252 with pc := pcAt (base + idx) }) rfl
  have hbuf_ca : ∀ off words (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) words w := fun off words hal hle w => by
    rw [hregs_eq, hheap_eq]; exact w14_arena_bufOk hscr_le hal hle (by rw [← hheap_eq]; exact hsp_lt)
  -- `252..261`: call `dualLiftModeB_spec(ca_y_vec, ca_U_h16, ca_z_vec, k', 4, ca_regSave)` (`261 → 262`)!
  obtain ⟨c254, rc252, hc254, hmc254, hx10_254, hrc252⟩ := step_lui_add_ex (hf 252 (by decide) (by decide) s252 hp252) (hfa 253 (by decide) (by decide)) hp252 (by decide) (by decide) (by decide) hx24_252 (by decide)
  obtain ⟨c256, rc254, hc256, hmc256, hx11_256, hrc254⟩ := step_lui_add_ex (hf 254 (by decide) (by decide) c254 (by simpa only [Nat.add_assoc, base] using hc254)) (hfa 255 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hc254) (by decide) (by decide) (by decide) ((hrc252 .x24 (by decide) (by decide)).trans hx24_252) (by decide)
  obtain ⟨c258, rc256, hc258, hmc258, hx12_258, hrc256⟩ := step_lui_add_ex (hf 256 (by decide) (by decide) c256 (by simpa only [Nat.add_assoc, base] using hc256)) (hfa 257 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hc256) (by decide) (by decide) (by decide) ((hrc254 .x24 (by decide) (by decide)).trans ((hrc252 .x24 (by decide) (by decide)).trans hx24_252)) (by decide)
  obtain ⟨c259, rc258, hc259, hmc259, hx13_259, hrc258⟩ := step_mv_ex (regions := regs1) (hf 258 (by decide) (by decide) c258 (by simpa only [Nat.add_assoc, base] using hc258)) (by simpa only [Nat.add_assoc, base] using hc258) (by decide)
  obtain ⟨c260, rc259, hc260, hmc260, hx14_260, hrc259⟩ := step_li12_ex (regions := regs1) (hf 259 (by decide) (by decide) c259 (by simpa only [Nat.add_assoc, base] using hc259)) (by simpa only [Nat.add_assoc, base] using hc259) (by decide)
  obtain ⟨c261, rc260, hc261, hmc261, hx15_261, hrc260⟩ := step_addi_ex (regions := regs1) (hf 260 (by decide) (by decide) c260 (by simpa only [Nat.add_assoc, base] using hc260)) (by simpa only [Nat.add_assoc, base] using hc260) (by decide)
  have hjl261 : pcAt (base + 261) + signExtend21 (relJalOff 3294 1854) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffModeB + Compressor.Dual.modeBOffLift) := by
    rw [show base + 261 = w14EntryBase cfg1 + 3294 by unfold base w14OffDualSvp; omega,
        show w14EntryBase cfg1 + w14OffLib + w14OffModeB + Compressor.Dual.modeBOffLift = w14EntryBase cfg1 + 1854 by unfold w14OffLib w14OffModeB Compressor.Dual.modeBOffLift; omega]
    exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨c262, rc261, hc262, hmc262, hx1_262, hrc261⟩ := step_jal_ex (regions := regs1) (hf 261 (by decide) (by decide) c261 (by simpa only [Nat.add_assoc, base] using hc261)) (by simpa only [Nat.add_assoc, base] using hc261) hjl261 (by decide)
  have hmc262_252 : c262.mem = s252.mem := hmc262.trans (hmc261.trans (hmc260.trans (hmc259.trans (hmc258.trans (hmc256.trans hmc254)))))
  have hU_c262 : readUnitUpperH16Mat c262 (caPtr heap1 CA_U_H16_OFF) k' = U := by
    have hcnt_le : colUpperCount k' ≤ 47 * 46 / 2 := by unfold colUpperCount; have h := Nat.mul_le_mul hk44' (show k' - 1 ≤ 46 by omega); omega
    have hmod8 : caPtr heap1 CA_U_H16_OFF % 8 = 0 := by unfold caPtr CA_U_H16_OFF; have := ca_base_off_mod8; have := (w6Heap_aligned cfg1 (by simp [hw.hoff0]) p k a b : heap1 % 8 = 0); omega
    have hlt64U : caPtr heap1 CA_U_H16_OFF + 2 * colUpperCount k' < 2 ^ 64 :=
      w14B_caPtr_lt64 hw hkp hp (x := 2 * colUpperCount k') (off := CA_U_H16_OFF) (by unfold CA_U_H16_OFF COMP_ARENA_BYTES; omega)
    exact (w14B_readU_eq hlt64U hmod8 fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmc262_252]).trans hU_252
  have hz_c262 : readVecS c262 (caPtr heap1 CA_Z_VEC_OFF) 4 k' = z := by
    refine Eq.trans ?_ hz_252_vec
    funext i; exact getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc262_252]
  have hcol_le : halfWordsFor (colUpperCount k') ≤ 4584 := by
    unfold halfWordsFor colUpperCount; have : k' * (k' - 1) ≤ 47 * 46 := Nat.mul_le_mul hk44' (by have := hk44'; omega); omega
  obtain ⟨s262, rLift, hp262, hcs262, hm262_lift, hy_262⟩ :=
    dualLiftModeB_spec (ret := base + 262) hslLib.modeB.slLift
      (hbuf_ca CA_Y_VEC_OFF (k' * 4) (by decide) (by unfold CA_Y_VEC_OFF COMP_ARENA_BYTES; omega) true)
      (Compressor.Dual.BufOk.toHalfBuf (hbuf_ca CA_U_H16_OFF (halfWordsFor (colUpperCount k')) (by decide) (by unfold CA_U_H16_OFF COMP_ARENA_BYTES; omega) false))
      (hbuf_ca CA_Z_VEC_OFF (k' * 4) (by decide) (by unfold CA_Z_VEC_OFF COMP_ARENA_BYTES; omega) false)
      (hbuf_ca CA_REGSAVE_OFF 9 (by decide) (by decide) true)
      (Or.inr (by unfold caPtr CA_Z_VEC_OFF CA_Y_VEC_OFF; omega))
      (Or.inr (by unfold caPtr CA_U_H16_OFF CA_Y_VEC_OFF; omega))
      (Or.inr (by unfold caPtr CA_REGSAVE_OFF CA_Y_VEC_OFF; omega))
      (Or.inr (by unfold caPtr CA_REGSAVE_OFF CA_Z_VEC_OFF; omega))
      (Or.inr (by unfold caPtr CA_REGSAVE_OFF CA_U_H16_OFF; omega))
      (by omega) (by decide) (by omega)
      (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega)
      (by simp only [w14EntryBase, LBL_w6_entry, w14OffLib, w14OffModeB, Compressor.Dual.ModeBBases.fromBundle, Compressor.Dual.modeBOffLift]; omega)
      (fun r => by
        rw [hU_c262, hz_c262]
        have heq : (U *ᵥ z) r = y_pad ⟨s_trim + (Fin.rev r).val, by omega⟩ := by
          simp only [y_pad, padSuffixInt, dif_pos (show s_trim ≤ s_trim + (Fin.rev r).val by omega),
            Nat.add_sub_cancel_left, revVec, Fin.rev_rev]
          try exact congrArg (U *ᵥ z) (Fin.rev_rev r).symm
        rw [heq]
        have h1 := hypad_coord ⟨s_trim + (Fin.rev r).val, by omega⟩
        have h2 : (2 : Int) ^ 13 ≤ (2 : Int) ^ (64 * 4 - 1) := by decide
        have h3 := abs_lt.mp (lt_of_lt_of_le h1 h2)
        exact ⟨h3.1.le, h3.2⟩)
      hc262 (by simpa only [Nat.add_assoc, base] using hx1_262)
      (by rw [hrc261 .x10 (by decide), hrc260 .x10 (by decide), hrc259 .x10 (by decide), hrc258 .x10 (by decide),
              hrc256 .x10 (by decide) (by decide), hrc254 .x10 (by decide) (by decide), hx10_254]; unfold caPtr CA_Y_VEC_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega)
      (by rw [hrc261 .x11 (by decide), hrc260 .x11 (by decide), hrc259 .x11 (by decide), hrc258 .x11 (by decide),
              hrc256 .x11 (by decide) (by decide), hx11_256]; unfold caPtr CA_U_H16_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega)
      (by rw [hrc261 .x12 (by decide), hrc260 .x12 (by decide), hrc259 .x12 (by decide), hrc258 .x12 (by decide), hx12_258]; unfold caPtr CA_Z_VEC_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega)
      (by rw [hrc261 .x13 (by decide), hrc260 .x13 (by decide), hrc259 .x13 (by decide), hx13_259,
              hrc256 .x9 (by decide) (by decide), hrc254 .x9 (by decide) (by decide), hrc252 .x9 (by decide) (by decide), hx9_252])
      (by rw [hrc261 .x14 (by decide), hrc260 .x14 (by decide), hx14_260]; exact signExtend12_ofNat_lt (by decide))
      (by rw [hrc261 .x15 (by decide), hx15_261, hrc259 .x24 (by decide), hrc258 .x24 (by decide),
              hrc256 .x24 (by decide) (by decide), hrc254 .x24 (by decide) (by decide), hrc252 .x24 (by decide) (by decide),
              hx24_252, (show signExtend12 (768 : BitVec 12) = BitVec.ofNat 64 768 by decide), bv64_add]; unfold caPtr CA_REGSAVE_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega)
  rw [hU_c262, hz_c262] at hy_262
  have hkeep262 : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s262.getReg r = s252.getReg r := fun r hr => by
    have hcs : IsCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved]
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hcs262 r hcs).trans ((hrc261 r hne.1).trans ((hrc260 r hne.2.2.2.2.2.2.2).trans ((hrc259 r hne.2.2.2.2.2.2.1).trans
      ((hrc258 r hne.2.2.2.2.2.1).trans ((hrc256 r hne.2.1 hne.2.2.2.2.1).trans ((hrc254 r hne.2.1 hne.2.2.2.1).trans
        (hrc252 r hne.2.1 hne.2.2.1)))))))
  have hm262_ca : MemOnlyIn s252 s262 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) :=
    (MemOnlyIn.of_mem_eq hmc262_252 _ _).trans (fun addr ha hdisj =>
      hm262_lift addr ha (by unfold caPtr CA_Y_VEC_OFF COMP_ARENA_BYTES at *; omega)
        (by unfold caPtr CA_REGSAVE_OFF COMP_ARENA_BYTES at *; omega))
  -- `262..269`: call `dualZeroPad_spec(ca_y_pad, ca_y_vec, s_trim, k', 4)` (`269 → 270`)!
  obtain ⟨d264, rd262, hd264, hmd264, hx10_264, hrd262⟩ := step_lui_add_ex (hf 262 (by decide) (by decide) s262 hp262) (hfa 263 (by decide) (by decide)) hp262 (by decide) (by decide) (by decide) ((hkeep262 .x24 (by simp)).trans hx24_252) (by decide)
  obtain ⟨d266, rd264, hd266, hmd266, hx11_266, hrd264⟩ := step_lui_add_ex (hf 264 (by decide) (by decide) d264 (by simpa only [Nat.add_assoc, base] using hd264)) (hfa 265 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using hd264) (by decide) (by decide) (by decide) ((hrd262 .x24 (by decide) (by decide)).trans ((hkeep262 .x24 (by simp)).trans hx24_252)) (by decide)
  obtain ⟨d267, rd266, hd267, hmd267, hx12_267, hrd266⟩ := step_mv_ex (regions := regs1) (hf 266 (by decide) (by decide) d266 (by simpa only [Nat.add_assoc, base] using hd266)) (by simpa only [Nat.add_assoc, base] using hd266) (by decide)
  obtain ⟨d268, rd267, hd268, hmd268, hx13_268, hrd267⟩ := step_mv_ex (regions := regs1) (hf 267 (by decide) (by decide) d267 (by simpa only [Nat.add_assoc, base] using hd267)) (by simpa only [Nat.add_assoc, base] using hd267) (by decide)
  obtain ⟨d269, rd268, hd269, hmd269, hx14_269, hrd268⟩ := step_li12_ex (regions := regs1) (hf 268 (by decide) (by decide) d268 (by simpa only [Nat.add_assoc, base] using hd268)) (by simpa only [Nat.add_assoc, base] using hd268) (by decide)
  have hjl269 : pcAt (base + 269) + signExtend21 (relJalOff 3302 1968) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffModeB + Compressor.Dual.modeBOffPad) := by
    rw [show base + 269 = w14EntryBase cfg1 + 3302 by unfold base w14OffDualSvp; omega,
        show w14EntryBase cfg1 + w14OffLib + w14OffModeB + Compressor.Dual.modeBOffPad = w14EntryBase cfg1 + 1968 by unfold w14OffLib w14OffModeB Compressor.Dual.modeBOffPad; omega]
    exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨d270, rd269, hd270, hmd270, hx1_270, hrd269⟩ := step_jal_ex (regions := regs1) (hf 269 (by decide) (by decide) d269 (by simpa only [Nat.add_assoc, base] using hd269)) (by simpa only [Nat.add_assoc, base] using hd269) hjl269 (by decide)
  have hmd270_262 : d270.mem = s262.mem := hmd270.trans (hmd269.trans (hmd268.trans (hmd267.trans (hmd266.trans hmd264))))
  obtain ⟨s270, rZP, hp270, hcs270, hm270_zp, hypad_270⟩ :=
    dualZeroPad_spec (ret := base + 270) hslLib.modeB.slPad (le_of_lt hs_lt)
      (hbuf_ca CA_Y_PAD_OFF (q * 4) (by decide) (by unfold CA_Y_PAD_OFF COMP_ARENA_BYTES; omega) true)
      (hbuf_ca CA_Y_VEC_OFF (k' * 4) (by decide) (by unfold CA_Y_VEC_OFF COMP_ARENA_BYTES; omega) false)
      (Or.inr (by unfold caPtr CA_Y_VEC_OFF CA_Y_PAD_OFF; omega))
      (by decide) (by omega) (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega)
      hd270 (by simpa only [Nat.add_assoc, base] using hx1_270)
      (by rw [hrd269 .x10 (by decide), hrd268 .x10 (by decide), hrd267 .x10 (by decide), hrd266 .x10 (by decide), hrd264 .x10 (by decide) (by decide), hx10_264]; unfold caPtr CA_Y_PAD_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega)
      (by rw [hrd269 .x11 (by decide), hrd268 .x11 (by decide), hrd267 .x11 (by decide), hrd266 .x11 (by decide), hx11_266]; unfold caPtr CA_Y_VEC_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega)
      (by rw [hrd269 .x12 (by decide), hrd268 .x12 (by decide), hrd267 .x12 (by decide), hx12_267, hrd264 .x8 (by decide) (by decide), hrd262 .x8 (by decide) (by decide), hkeep262 .x8 (by simp), hx8_252])
      (by rw [hrd269 .x13 (by decide), hrd268 .x13 (by decide), hx13_268, hrd266 .x9 (by decide), hrd264 .x9 (by decide) (by decide), hrd262 .x9 (by decide) (by decide), hkeep262 .x9 (by simp), hx9_252])
      (by rw [hrd269 .x14 (by decide), hx14_269]; exact signExtend12_ofNat_lt (by decide))
  have hypad_270' : readVecS s270 (caPtr heap1 CA_Y_PAD_OFF) 4 q = y_pad := by
    rw [hypad_270]
    have heq : readVecS d270 (caPtr heap1 CA_Y_VEC_OFF) 4 k' = readVecS s262 (caPtr heap1 CA_Y_VEC_OFF) 4 k' := by
      funext i; exact getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd270_262]
    rw [heq, hy_262]
  have hkeep270 : ∀ r, r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s270.getReg r = s252.getReg r := fun r hr => by
    have hcs : IsCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved]
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
    exact (hcs270 r hcs).trans ((hrd269 r hne.1).trans ((hrd268 r hne.2.2.2.2.2.2).trans ((hrd267 r hne.2.2.2.2.2.1).trans
      ((hrd266 r hne.2.2.2.2.1).trans ((hrd264 r hne.2.1 hne.2.2.2.1).trans ((hrd262 r hne.2.1 hne.2.2.1).trans
        (hkeep262 r (by rcases hr with rfl|rfl|rfl|rfl <;> simp))))))))
  have hm270_ca : MemOnlyIn s252 s270 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) :=
    hm262_ca.trans ((MemOnlyIn.of_mem_eq hmd270_262 _ _).trans
      (hm270_zp.mono (by unfold caPtr CA_Y_PAD_OFF; omega) (by unfold caPtr CA_Y_PAD_OFF COMP_ARENA_BYTES; omega)))
  -- `270..275`: call `w14IsTrivialDual_spec(ca_y_pad, q, 4)` + `BNE x10 x0 343`!
  obtain ⟨e272, re270, he272, hme272, hx10_272, hre270⟩ := step_lui_add_ex (hf 270 (by decide) (by decide) s270 hp270) (hfa 271 (by decide) (by decide)) hp270 (by decide) (by decide) (by decide) ((hkeep270 .x24 (by simp)).trans hx24_252) (by decide)
  obtain ⟨e273, re272, he273, hme273, hx11_273, hre272⟩ := step_mv_ex (regions := regs1) (hf 272 (by decide) (by decide) e272 (by simpa only [Nat.add_assoc, base] using he272)) (by simpa only [Nat.add_assoc, base] using he272) (by decide)
  obtain ⟨e274, re273, he274, hme274, hx12_274, hre273⟩ := step_li12_ex (regions := regs1) (hf 273 (by decide) (by decide) e273 (by simpa only [Nat.add_assoc, base] using he273)) (by simpa only [Nat.add_assoc, base] using he273) (by decide)
  have hjl274 : pcAt (base + 274) + signExtend21 (relJalOff 3307 77) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffTriv) := by
    rw [show base + 274 = w14EntryBase cfg1 + 3307 by unfold base w14OffDualSvp; omega,
        show w14EntryBase cfg1 + w14OffLib + w14OffTriv = w14EntryBase cfg1 + 77 by unfold w14OffLib w14OffTriv; omega]
    exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨e275, re274, he275, hme275, hx1_275, hre274⟩ := step_jal_ex (regions := regs1) (hf 274 (by decide) (by decide) e274 (by simpa only [Nat.add_assoc, base] using he274)) (by simpa only [Nat.add_assoc, base] using he274) hjl274 (by decide)
  have hme275_270 : e275.mem = s270.mem := hme275.trans (hme274.trans (hme273.trans hme272))
  obtain ⟨s275, rTriv, hp275, hm275_e, hcs275, hx10_triv⟩ :=
    w14IsTrivialDual_spec hslLib.slTriv
      (hbuf_ca CA_Y_PAD_OFF ((q - 1) * 4) (by decide) (by unfold CA_Y_PAD_OFF COMP_ARENA_BYTES; omega) false)
      (by omega) (by decide) (by omega) (by decide) (pcAt_aligned4 _)
      he275 (by simpa only [Nat.add_assoc, base] using hx1_275)
      (by rw [hre274 .x10 (by decide), hre273 .x10 (by decide), hre272 .x10 (by decide), hx10_272]; unfold caPtr CA_Y_PAD_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega)
      (by rw [hre274 .x11 (by decide), hre273 .x11 (by decide), hx11_273, hre270 .x18 (by decide) (by decide), hkeep270 .x18 (by simp), hx18_252])
      (by rw [hre274 .x12 (by decide), hx12_274]; exact signExtend12_ofNat_lt (by decide))
  have hm275_270 : s275.mem = s270.mem := hm275_e.trans hme275_270
  have hkeep275 : ∀ r, r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s275.getReg r = s252.getReg r := fun r hr => by
    have hcs : IsFullCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl <;> (right; simp [IsCalleeSaved])
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
    exact (hcs275 r hcs).trans ((hre274 r hne.1).trans ((hre273 r hne.2.2.2.2).trans ((hre272 r hne.2.2.2.1).trans
      ((hre270 r hne.2.1 hne.2.2.1).trans (hkeep270 r hr)))))
  have htriv_iff : (∀ i < q - 1, getS e275 (caPtr heap1 CA_Y_PAD_OFF + 8 * (i * 4)) 4 = 0) ↔
      (∀ i (hi : i < q - 1), y_pad ⟨i, by omega⟩ = 0) := by
    have hget : ∀ i (hi : i < q - 1), getS e275 (caPtr heap1 CA_Y_PAD_OFF + 8 * (i * 4)) 4 = y_pad ⟨i, by omega⟩ := fun i hi => by
      have h := congrFun hypad_270' ⟨i, by omega⟩
      unfold readVecS at h
      rw [show caPtr heap1 CA_Y_PAD_OFF + 8 * (i * 4) = caPtr heap1 CA_Y_PAD_OFF + 8 * 4 * i by ring]
      exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme275_270]).trans h
    exact ⟨fun h i hi => (hget i hi).symm.trans (h i hi), fun h i hi => (hget i hi).trans (h i hi)⟩
  have hpre_lpt : GuardedRunsLe regs1 (w6Image cfg1) s252 s275
      (40 + (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
        (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4)))
      (40 + (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
        (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4))) := by
    have r3 : GuardedRuns regs1 (w6Image cfg1) s252 c262 10 10 :=
      (((((rc252.thenDo rc254).thenDo rc256).thenDo rc258).thenDo rc259).thenDo rc260).thenDo rc261
    have r4 : GuardedRuns regs1 (w6Image cfg1) s262 d270 8 8 :=
      ((((rd262.thenDo rd264).thenDo rd266).thenDo rd267).thenDo rd268).thenDo rd269
    have r5 : GuardedRuns regs1 (w6Image cfg1) s270 e275 5 5 :=
      (((re270.thenDo re272).thenDo re273).thenDo re274)
    have rtot := (((((GuardedRunsLe.of_exact r3).thenDo rLift).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo rZP).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo rTriv
    exact rtot.mono (by omega) (by omega)
  by_cases htriv : ∀ i (hi : i < q - 1), y_pad ⟨i, by omega⟩ = 0
  · have hx10_1 : s275.getReg .x10 = 1#64 := by rw [hx10_triv, if_pos (htriv_iff.mpr htriv)]
    obtain ⟨sf, rbr, hpf, hmf, hrf⟩ := step_bne_taken_ex (regions := regs1) (hf 275 (by decide) (by decide) s275 hp275) hp275
      (by rw [hx10_1, Compressor.Common.getReg_x0]; decide) (svp_pcAt_br base rfl (by decide) (by decide))
    refine ⟨sf, (hpre_lpt.thenDo (GuardedRunsLe.of_exact rbr)).mono (by omega) (by omega),
      by rw [if_pos htriv]; exact hpf,
      (hrf .x18).trans ((hkeep275 .x18 (by simp)).trans hx18_252),
      (hrf .x24).trans ((hkeep275 .x24 (by simp)).trans hx24_252),
      (hrf .x26).trans ((hkeep275 .x26 (by simp)).trans hx26_252),
      (hrf .x27).trans ((hkeep275 .x27 (by simp)).trans hx27_252),
      hm270_ca.trans (MemOnlyIn.of_mem_eq (hmf.trans hm275_270) _ _),
      by funext i; exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm275_270]).trans (congrFun hypad_270' i)⟩
  · have hx10_0 : s275.getReg .x10 = 0#64 := by rw [hx10_triv, if_neg (fun h => htriv (htriv_iff.mp h))]
    obtain ⟨sf, rbr, hpf, hmf, hrf⟩ := step_bne_nt_ex (regions := regs1) (hf 275 (by decide) (by decide) s275 hp275) hp275
      (by rw [hx10_0, Compressor.Common.getReg_x0])
    refine ⟨sf, (hpre_lpt.thenDo (GuardedRunsLe.of_exact rbr)).mono (by omega) (by omega),
      by rw [if_neg htriv]; simpa only [Nat.add_assoc, base] using hpf,
      (hrf .x18).trans ((hkeep275 .x18 (by simp)).trans hx18_252),
      (hrf .x24).trans ((hkeep275 .x24 (by simp)).trans hx24_252),
      (hrf .x26).trans ((hkeep275 .x26 (by simp)).trans hx26_252),
      (hrf .x27).trans ((hkeep275 .x27 (by simp)).trans hx27_252),
      hm270_ca.trans (MemOnlyIn.of_mem_eq (hmf.trans hm275_270) _ _),
      by funext i; exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm275_270]).trans (congrFun hypad_270' i)⟩

theorem w14_dual_svp_stage4_at {maxDim S a b p k n pos q s_trim : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {s217 : State} {s_sc : ℝ} {D'_hat E_fp F_eff : Compressor.Dual.Square (q - s_trim)}
    {z : Fin (q - s_trim) → ℤ}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hq47 : q ≤ 47) (hposq : pos + q ≤ n)
    (hs_lt : s_trim < q) (hk2 : 2 ≤ q - s_trim)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hbdry : TargetBounds.Boundary st0)
    (hred : PrefixSizeReduced st0.b (pos + q))
    (hfloor : ∀ t < q, ((2 : ℝ) ^ (245 : Nat))⁻¹ ≤ caBSq st0 pos t)
    (hlll : ∀ t, t + 1 < q → caBSq st0 pos t ≤ (100 / 74 : ℝ) * caBSq st0 pos (t + 1))
    (hstrim_lt : ∀ i (hi : i < s_trim),
      2 * bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩)
            (st0.d.get ⟨pos + i, by omega⟩) <
          bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + (q - 1) + 1, by omega⟩)
            (st0.d.get ⟨pos + (q - 1), by omega⟩))
    (hpc : s217.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 217))
    (hx28 : s217.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s217.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hctrlS : rdW s217 (w6Heap cfg1 p k a b + W6_BASE_OFF + 296) = BitVec.ofNat 64 s_trim)
    (hctrlKP : rdW s217 (w6Heap cfg1 p k a b + W6_BASE_OFF + 336) = BitVec.ofNat 64 (q - s_trim))
    (hctrlQ : rdW s217 (w6Heap cfg1 p k a b + W6_BASE_OFF + 328) = BitVec.ofNat 64 q)
    (hs_pos : 0 < s_sc)
    (hZtri : (Matrix.of fun i j : Fin (q - s_trim) =>
      getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val j.val) 1).IsUpperTriangular)
    (hZbd : ∀ i j : Fin (q - s_trim),
      |getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val j.val) 1| < (2 : Int) ^ 56)
    (hZdiag : ∀ i : Fin (q - s_trim),
      (2 : ℝ) ^ (35 : Nat) ≤ (getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val i.val) 1 : ℝ))
    (hZoff : ∀ i j : Fin (q - s_trim), i < j →
      |(getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val j.val) 1 : ℝ)| ≤
        (3 / 4 : ℝ) * (getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val i.val) 1 : ℝ))
    (hUdet : (readUnitUpperH16Mat s217 (caPtr (w6Heap cfg1 p k a b) CA_U_H16_OFF) (q - s_trim)).det = 1)
    (hDhat : D'_hat = (1 + E_fp) * (reversedDual (suffixBlock (hostBlockR st0 pos q hposq) s_trim (le_of_lt hs_lt)) *
      castBasis (readUnitUpperH16Mat s217 (caPtr (w6Heap cfg1 p k a b) CA_U_H16_OFF) (q - s_trim))))
    (hZfact : castBasis (Matrix.of fun i j : Fin (q - s_trim) =>
      getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val j.val) 1) =
      (1 + F_eff) * (s_sc • D'_hat))
    (hEfp : ‖action E_fp‖ ≤ (2 : ℝ) ^ (-73 : Int))
    (hFeff : ‖action F_eff‖ ≤ (2 : ℝ) ^ (-31 : Int))
    (hz_nz : ∃ r : Fin (q - s_trim), z r ≠ 0)
    (hv_mem : ∀ i (hi : i < q - s_trim),
      getS s217 (caPtr (w6Heap cfg1 p k a b) CA_YUKON_OUT_OFF + 32 * i) 4 =
        ∑ j : Fin (q - s_trim),
          getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i j.val) 1 * z j)
    (hsvp : ∀ c : Fin (q - s_trim) → ℤ, (∃ r : Fin (q - s_trim), c r ≠ 0) →
      ((squaredNorm (fun i : Fin (q - s_trim) =>
        ∑ j : Fin (q - s_trim),
          getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val j.val) 1 * z j) : Int) : ℝ) ≤
        (1 + (1 : ℝ) / 16384) *
          ((squaredNorm (fun i : Fin (q - s_trim) =>
            ∑ j : Fin (q - s_trim),
              getS s217 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val j.val) 1 * c j) : Int) : ℝ)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let k' := q - s_trim
    let U := readUnitUpperH16Mat s217 (caPtr heap1 CA_U_H16_OFF) k'
    let y_pad : Fin q → ℤ := padSuffixInt s_trim (le_of_lt hs_lt) (revVec (U *ᵥ z))
    let η : ℝ := (2 : ℝ) ^ (-30 : Int)
    let C : ℝ := ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384)
    ∃ sf : State,
      GuardedRunsLe regs1 (w6Image cfg1) s217 sf
        (120 + triBacksubTotalCyc (w14TriBacksubCfg k') +
          (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
          (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4)))
        (120 + triBacksubTotalCyc (w14TriBacksubCfg k') +
          (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
          (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4))) ∧
      sf.pc = (if ∀ i (hi : i < q - 1), y_pad ⟨i, by omega⟩ = 0 then pcAt (base + 343) else pcAt (base + 276)) ∧
      sf.getReg .x18 = BitVec.ofNat 64 q ∧
      sf.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      sf.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      MemOnlyIn s217 sf (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) ∧
      readVecS sf (caPtr heap1 CA_Y_PAD_OFF) 4 q = y_pad ∧
      (∃ r : Fin q, y_pad r ≠ 0) ∧
      uMax y_pad < 2 ^ 13 ∧
      (∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
        ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 ≤
          C * ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) ∧
      ((∀ i (hi : i < q - 1), y_pad ⟨i, by omega⟩ = 0) →
        ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
          (caBSq st0 pos (q - 1))⁻¹ ≤ C * ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) := by
  intro heap1 regs1 base k' U y_pad η C
  have hsb : CellLayout64.scratchBytes = 297132359760 := (by decide)
  have hh1 : heap1 = w6Heap cfg1 p k a b := rfl
  have htotS := w14TotalScratchBytes_val
  have hexb : W6_EXTRA_BYTES = 621240 := by decide
  have hMQ : W14_MAX_Q = 180 := rfl
  have hLY : W14_L_Y = 4 := rfl
  have hLB : W14_L_B = 10 := rfl
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hk'Q : k' ≤ W14_MAX_Q := by unfold W14_MAX_Q; omega
  have hk44' : k' ≤ 47 := by omega
  have hqQ : q ≤ W14_MAX_Q := by unfold W14_MAX_Q; omega
  let Z' : Basis k' := Matrix.of fun i j => getS s217 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1
  -- Pure math: combine `E_fp` + `F_eff` → `E_tot`, deduce `y_pad` SVP bound, `|y_pad| < 2^12`, `|z| < 2^60`!
  let E_tot : Compressor.Dual.Square k' := E_fp + F_eff + F_eff * E_fp
  have hEtot_norm : ‖action E_tot‖ ≤ η := by
    have hmul : ‖action (F_eff * E_fp)‖ ≤ ‖action F_eff‖ * ‖action E_fp‖ := by
      rw [w14B_action_mul]; exact ContinuousLinearMap.opNorm_comp_le _ _
    have htri : ‖action E_tot‖ ≤ ‖action E_fp‖ + ‖action F_eff‖ + ‖action (F_eff * E_fp)‖ := by
      dsimp only [E_tot]; rw [w14B_action_add, w14B_action_add]
      have h1 := norm_add_le (action E_fp + action F_eff) (action (F_eff * E_fp))
      have h2 := norm_add_le (action E_fp) (action F_eff)
      linarith
    have hprod : ‖action F_eff‖ * ‖action E_fp‖ ≤ (2 : ℝ) ^ (-31 : Int) * (2 : ℝ) ^ (-73 : Int) :=
      mul_le_mul hFeff hEfp (norm_nonneg _) (by positivity)
    have hnum : (2 : ℝ) ^ (-73 : Int) + (2 : ℝ) ^ (-31 : Int) + (2 : ℝ) ^ (-31 : Int) * (2 : ℝ) ^ (-73 : Int) ≤ η := by
      dsimp only [η]; norm_num
    linarith
  have hZ'_etot : castBasis Z' = (1 + E_tot) * (s_sc • (reversedDual (suffixBlock (hostBlockR st0 pos q hposq) s_trim (le_of_lt hs_lt)) * castBasis U)) := by
    rw [hZfact, hDhat, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc]
    congr 1; dsimp only [E_tot]; noncomm_ring
  obtain ⟨hy_nz, hy_suf_svp⟩ :=
    w14_modeB_approx_svp_to_dual_suffix (suffixBlock (hostBlockR st0 pos q hposq) s_trim (le_of_lt hs_lt))
      E_tot U Z' hs_pos (by dsimp only [η]; positivity) (by dsimp only [η]; norm_num) hEtot_norm hUdet hZ'_etot z hz_nz hsvp
  have hC1 : 1 ≤ C := by
    dsimp only [C, η]
    have h1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-30 : Int)) / (1 - (2 : ℝ) ^ (-30 : Int)) := by norm_num
    have h2 : (1 : ℝ) ≤ 1 + (1 : ℝ) / 16384 := by norm_num
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h2
  have hC101 : C ≤ 101 / 100 := by dsimp only [C, η]; norm_num
  have htail := w14_strim_tail_of_bareiss hbdry hposq hs_lt hfloor hstrim_lt hC101
  have hy_pad_svp : ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 ≤
        C * ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2 :=
    w14_strim_tail_to_full_dual_C hs_lt (hostBlockR st0 pos q hposq)
      (hostBlockR_isUpperTriangular st0 pos q hposq)
      (fun i => (hostBlockR_diag_sq hbdry hposq i).1) hC1 htail _ hy_suf_svp
  have hypad_nz : ∃ r : Fin q, y_pad r ≠ 0 := by
    obtain ⟨r, hr⟩ := hy_nz
    exact ⟨⟨s_trim + r.val, by omega⟩, by simp [y_pad, padSuffixInt, hr]⟩
  have hypad_norm_le : ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 ≤ 2 * (caBSq st0 pos (q - 1))⁻¹ := by
    let eq1 : Fin q → ℤ := fun u => if u.val = q - 1 then 1 else 0
    have heq1_nz : ∃ u : Fin q, eq1 u ≠ 0 := ⟨⟨q - 1, by omega⟩, by simp [eq1]⟩
    have hnorm_eq1 : ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords eq1)‖ ^ 2 = (caBSq st0 pos (q - 1))⁻¹ := by
      have hinv := inv_isUpperTriangular_and_diag (hostBlockR st0 pos q hposq)
        (hostBlockR_isUpperTriangular st0 pos q hposq) (fun i => (hostBlockR_diag_sq hbdry hposq i).1.ne')
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single ⟨q - 1, by omega⟩]
      · rw [action_apply, Finset.sum_eq_single ⟨q - 1, by omega⟩]
        · rw [Matrix.transpose_apply, hinv.2, intCoords]; simp [eq1, inv_pow, (hostBlockR_diag_sq hbdry hposq ⟨q - 1, by omega⟩).2]
        · intro j _ hne
          have hjq : j.val ≠ q - 1 := fun h => hne (Fin.ext h)
          simp [intCoords, eq1, hjq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne
        have h0 : action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords eq1) i = 0 := by
          rw [action_apply, Finset.sum_eq_single ⟨q - 1, by omega⟩]
          · rw [Matrix.transpose_apply, hinv.1 (Fin.mk_lt_mk.mpr (by have : i.val ≠ q - 1 := fun h => hne (Fin.ext h); omega)), zero_mul]
          · intro j _ hj
            have hjq : j.val ≠ q - 1 := fun h => hj (Fin.ext h)
            simp [intCoords, eq1, hjq]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h0, zero_pow (by decide)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 := hy_pad_svp eq1 heq1_nz
    rw [hnorm_eq1] at h1
    have hbp : 0 < caBSq st0 pos (q - 1) := by
      rw [← (hostBlockR_diag_sq hbdry hposq ⟨q - 1, by omega⟩).2]; exact pow_pos (hostBlockR_diag_sq hbdry hposq _).1 2
    exact h1.trans (mul_le_mul_of_nonneg_right (le_trans hC101 (by norm_num)) (inv_nonneg.mpr hbp.le))
  obtain ⟨hypad_coord, hypad_umax⟩ := w14_y_pad_coord_bound hbdry (by omega) hq47 hposq hred hlll y_pad hypad_norm_le
  have hz_coord : ∀ r : Fin k', |z r| < (2 : Int) ^ 60 := by
    apply w14_z_vec_coord_bound (by omega) Z' hZtri hZdiag hZoff z
    intro i
    let e0 : Fin k' → ℤ := fun u => if u.val = 0 then 1 else 0
    have he0_nz : ∃ u : Fin k', e0 u ≠ 0 := ⟨⟨0, by omega⟩, by simp [e0]⟩
    have hsq_le := hsvp e0 he0_nz
    have hsq_e0 : ((squaredNorm (fun r : Fin k' => ∑ j : Fin k', Z' r j * e0 j) : Int) : ℝ) ≤ ((2 : ℝ) ^ (56 : Nat)) ^ 2 := by
      have heval : ∀ r : Fin k', (∑ j : Fin k', Z' r j * e0 j) = if r.val = 0 then Z' ⟨0, by omega⟩ ⟨0, by omega⟩ else 0 := fun r => by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp only [e0, ↓reduceIte, mul_one]
          by_cases hr0 : r.val = 0
          · rw [if_pos hr0]; congr 1; exact Fin.ext hr0
          · rw [if_neg hr0]; exact hZtri (Fin.mk_lt_mk.mpr (by omega))
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          simp [e0, hj0]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold squaredNorm; rw [Int.cast_sum]; simp only [Int.cast_pow]
      have hsum : (∑ r : Fin k', ((∑ j : Fin k', Z' r j * e0 j : Int) : ℝ) ^ 2) = (Z' ⟨0, by omega⟩ ⟨0, by omega⟩ : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [heval ⟨0, by omega⟩, if_pos rfl]
        · intro r _ hr; rw [heval r, if_neg (fun h => hr (Fin.ext h)), Int.cast_zero, zero_pow (by decide)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hbd0 : |(Z' ⟨0, by omega⟩ ⟨0, by omega⟩ : ℝ)| < (2 : ℝ) ^ (56 : Nat) := by
        have := hZbd ⟨0, by omega⟩ ⟨0, by omega⟩; exact_mod_cast this
      exact sq_le_sq' (abs_lt.mp hbd0).1.le (abs_lt.mp hbd0).2.le
    have hsingle : ((∑ j : Fin k', Z' i j * z j : Int) : ℝ) ^ 2 ≤
        ((squaredNorm (fun r : Fin k' => ∑ j : Fin k', Z' r j * z j) : Int) : ℝ) := by
      have hsl := Finset.single_le_sum (f := fun r : Fin k' => ((∑ j : Fin k', Z' r j * z j : Int) : ℝ) ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ i)
      unfold squaredNorm
      simpa only [Int.cast_sum, Int.cast_pow, Int.cast_mul] using hsl
    have hlt57 : ((∑ j : Fin k', Z' i j * z j : Int) : ℝ) ^ 2 < ((2 : ℝ) ^ (57 : Nat)) ^ 2 := by
      have h1 : (1 + (1 : ℝ) / 16384) * ((2 : ℝ) ^ (56 : Nat)) ^ 2 < ((2 : ℝ) ^ (57 : Nat)) ^ 2 := by norm_num
      have h2 := hsingle.trans (hsq_le.trans (mul_le_mul_of_nonneg_left hsq_e0 (by norm_num)))
      linarith
    have habs : |(∑ j : Fin k', (Z' i j : ℝ) * (z j : ℝ))| < (2 : ℝ) ^ (57 : Nat) := by
      have hcast : ((∑ j : Fin k', Z' i j * z j : Int) : ℝ) = ∑ j : Fin k', (Z' i j : ℝ) * (z j : ℝ) := by push_cast; rfl
      rw [hcast] at hlt57; exact abs_lt_of_sq_lt_sq hlt57 (by positivity)
    simpa only [Int.cast_sum, Int.cast_mul] using habs
  have htriv_math : (∀ i (hi : i < q - 1), y_pad ⟨i, by omega⟩ = 0) →
      ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
        (caBSq st0 pos (q - 1))⁻¹ ≤ C * ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2 := by
    intro htriv y_full hyf_nz
    have hlast_nz : y_pad ⟨q - 1, by omega⟩ ≠ 0 := by
      obtain ⟨r, hr⟩ := hypad_nz
      by_cases hrl : r.val < q - 1
      · exact absurd (htriv r.val hrl) hr
      · have heq : r = ⟨q - 1, by omega⟩ := Fin.ext (by have := r.isLt; dsimp only; omega)
        rwa [← heq]
    have hinv := inv_isUpperTriangular_and_diag (hostBlockR st0 pos q hposq)
      (hostBlockR_isUpperTriangular st0 pos q hposq) (fun i => (hostBlockR_diag_sq hbdry hposq i).1.ne')
    have hge : (caBSq st0 pos (q - 1))⁻¹ ≤ ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsingle := Finset.single_le_sum (f := fun i : Fin q => (action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_pad) i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨q - 1, by omega⟩ : Fin q))
      have hlast : action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_pad) ⟨q - 1, by omega⟩ =
          (hostBlockR st0 pos q hposq ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩)⁻¹ * (y_pad ⟨q - 1, by omega⟩ : ℝ) := by
        rw [action_apply, Finset.sum_eq_single ⟨q - 1, by omega⟩]
        · rw [Matrix.transpose_apply, hinv.2]; rfl
        · intro j _ hne
          have hjlt : j.val < q - 1 := by have : j.val ≠ q - 1 := fun h => hne (Fin.ext h); omega
          simp [intCoords, htriv j.val hjlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hlast, mul_pow, inv_pow, (hostBlockR_diag_sq hbdry hposq ⟨q - 1, by omega⟩).2] at hsingle
      have hy1 : (1 : ℝ) ≤ (y_pad ⟨q - 1, by omega⟩ : ℝ) ^ 2 := by
        have : (1 : Int) ≤ (y_pad ⟨q - 1, by omega⟩) ^ 2 := by have h := Int.one_le_abs hlast_nz; rw [← sq_abs]; exact one_le_pow₀ h
        exact_mod_cast this
      have hbp : 0 < caBSq st0 pos (q - 1) := by
        rw [← (hostBlockR_diag_sq hbdry hposq ⟨q - 1, by omega⟩).2]; exact pow_pos (hostBlockR_diag_sq hbdry hposq _).1 2
      exact (le_mul_of_one_le_right (inv_nonneg.mpr hbp.le) hy1).trans hsingle
    exact hge.trans (hy_pad_svp y_full hyf_nz)
  obtain ⟨s252, rTB, hp252, hx8_252, hx9_252, hx18_252, hx24_252, hx26_252, hx27_252, hm252_ca, hU_252, hz_252⟩ :=
    svpB_s4_tb_at (n := n) (pos := pos) hw hkp hp hq47 hs_lt hk2 hslSvp hslLib hpc hx28 hx29 hctrlS hctrlKP hctrlQ hZtri hZbd hZdiag hv_mem hz_coord
  obtain ⟨sf, rLPT, hpf, hx18_f, hx24_f, hx26_f, hx27_f, hmf_ca, hypad_f⟩ :=
    svpB_s4_lift_pad_triv_at hw hkp hp hq47 hs_lt hk2 hslSvp hslLib hp252 hx8_252 hx9_252 hx18_252 hx24_252 hx26_252 hx27_252 hU_252 hz_252 hypad_coord
  exact ⟨sf, (rTB.thenDo rLPT).mono (by dsimp only [k']; omega) (by dsimp only [k']; omega), hpf, hx18_f, hx24_f, hx26_f, hx27_f,
    hm252_ca.trans hmf_ca, hypad_f, hypad_nz, hypad_umax, hy_pad_svp, htriv_math⟩

private theorem w14_svp_sr_loop_at {maxDim S a b p k n pos q : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hposq : pos + q ≤ n)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (rem : Nat) :
    ∀ (i : Nat) (hi1 : 1 ≤ i) (hile : i ≤ n) (hrem : n - i = rem)
      (vals : Heap) (st : Core.State n n) (u : State) (retPC : Word),
      u.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 335) →
      u.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF) →
      u.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b) →
      u.getReg .x30 = BitVec.ofNat 64 n →
      u.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n →
      rdW u (w6Heap cfg1 p k a b + W6_BASE_OFF + 48) = BitVec.ofNat 64 n →
      rdW u (w6Heap cfg1 p k a b + W6_BASE_OFF + 304) = retPC →
      rdW u (w6Heap cfg1 p k a b + W6_BASE_OFF + 344) = BitVec.ofNat 64 i →
      Realizes u (w6Heap cfg1 p k a b) vals →
      Controller64.NativeView (project vals) st →
      TargetBounds.Boundary st →
      CellLovasz64.Constants vals →
      PrefixSizeReduced st.b i →
      (pos ≤ i) →
      ∃ sf steps cycles valsOut stOut,
        Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k S a b)) u sf steps cycles ∧
        sf.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 346) ∧
        sf.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF) ∧
        sf.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b) ∧
        sf.getReg .x30 = BitVec.ofNat 64 n ∧
        sf.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n ∧
        rdW sf (w6Heap cfg1 p k a b + W6_BASE_OFF + 304) = retPC ∧
        Realizes sf (w6Heap cfg1 p k a b) valsOut ∧
        Controller64.NativeView (project valsOut) stOut ∧
        TargetBounds.Boundary stOut ∧
        CellLovasz64.Constants valsOut ∧
        PrefixSizeReduced stOut.b n ∧
        (∀ j : Fin (n + 1), D stOut j = D st j) ∧
        Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st.b n le_rfl ∧
        (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st.b v) ∧
        (∀ bound (hb1 : pos + q ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st.b stOut.b pos (bound - pos) (by omega)) ∧
        (∀ slot ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress (w6Heap cfg1 p k a b) slot) = u.getMem (slotAddress (w6Heap cfg1 p k a b) slot)) ∧
        W6ExtraPreservedExcept (w6Heap cfg1 p k a b) u sf [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_DP_SR_I] ∧
        steps ≤ rem * (CapacityBudget.phaseCap + 60) + 5 ∧
        cycles ≤ rem * (CapacityBudget.phaseCap + 60) + 5 := by
  let heap1 := w6Heap cfg1 p k a b
  let regs1 := w6ExtRegs cfg1 p k S a b
  let base := w14EntryBase cfg1 + w14OffDualSvp
  have hf2 : ∀ idx (h1 : 331 ≤ idx) (h2 : idx < 338) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some (svpB_p2_instr (idx - 331)) :=
    fun idx h1 h2 _ hpu => svpB_fetch_p2 hslSvp h1 h2 hpu
  have hf3 : ∀ idx (h1 : 339 ≤ idx) (h2 : idx < 348) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some ((w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) :=
    fun idx h1 h2 u hpu => by
      have h := fetch_of_slice hslSvp (k := idx) (by rw [w14DualSvpModeBCode_length]; omega) hpu
      rwa [svp_p3_idx_eq (w14EntryBase cfg1) idx h1 h2] at h
  induction rem with
  | zero =>
    intro i hi1 hile hrem vals st u retPC hpc hx28 hx29 hx30 hslot2 hctrlN hret hsrI hreal hview hbdry hconst hred hposi
    have hin : i = n := by omega
    subst hin
    obtain ⟨u1, r1, hp1, hm1, hx10_1, hr1⟩ := step_ld_buf_ex (regions := regs1) (hf2 335 (by decide) (by decide) u hpc) hpc
      (w14_ctrl_buf hw hkp hp 344 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨u2, r2, hp2, hm2, hx6_2, hr2⟩ := step_ld_buf_ex (regions := regs1) (hf2 336 (by decide) (by decide) u1 (by simpa only [Nat.add_assoc, base] using hp1))
      (by simpa only [Nat.add_assoc, base] using hp1) (w14_ctrl_buf hw hkp hp 48 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hr1 .x28 (by decide), hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    have hx10_n : u2.getReg .x10 = BitVec.ofNat 64 i := by
      rw [hr2 .x10 (by decide), hx10_1, Nat.mul_zero, Nat.add_zero, hsrI]
    have hx6_n : u2.getReg .x6 = BitVec.ofNat 64 i := by
      rw [hx6_2, Nat.mul_zero, Nat.add_zero, show rdW u1 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hm1], hctrlN]
    have hge_s : (u2.getReg .x6).toInt ≤ (u2.getReg .x10).toInt := by rw [hx10_n, hx6_n]
    obtain ⟨sf, r3, hpf, hmf, hrf⟩ := step_bge_taken_ex (regions := regs1) (hf2 337 (by decide) (by decide) u2 (by simpa only [Nat.add_assoc, base] using hp2))
      (by simpa only [Nat.add_assoc, base] using hp2) hge_s (svp_pcAt_br base rfl (by decide) (by decide))
    have hmeq : sf.mem = u.mem := hmf.trans (hm2.trans hm1)
    exact ⟨sf, 3, 3, vals, st, guardedRuns_to_cps ((r1.thenDo r2).thenDo r3), hpf,
      (hrf .x28).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide)).trans hx28)),
      (hrf .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29)),
      (hrf .x30).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans hx30)),
      by unfold MachineState.getMem; rw [hmeq]; exact hslot2,
      by unfold rdW MachineState.getMem; rw [hmeq]; exact hret,
      realizes_of_memory hreal hmeq, hview, hbdry, hconst, hred,
      fun _ => rfl, rfl, fun _ => Iff.rfl, fun bound hb1 hb2 => BlockSubspaceSpan.refl st.b pos (bound - pos) (by omega),
      fun _ _ => by unfold MachineState.getMem; rw [hmeq],
      fun _ _ _ _ => by unfold MachineState.getMem; rw [hmeq], by omega, by omega⟩
  | succ rem' ih =>
    intro i hi1 hile hrem vals st u retPC hpc hx28 hx29 hx30 hslot2 hctrlN hret hsrI hreal hview hbdry hconst hred hposi
    have hilt : i < n := by omega
    obtain ⟨u1, r1, hp1, hm1, hx10_1, hr1⟩ := step_ld_buf_ex (regions := regs1) (hf2 335 (by decide) (by decide) u hpc) hpc
      (w14_ctrl_buf hw hkp hp 344 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨u2, r2, hp2, hm2, hx6_2, hr2⟩ := step_ld_buf_ex (regions := regs1) (hf2 336 (by decide) (by decide) u1 (by simpa only [Nat.add_assoc, base] using hp1))
      (by simpa only [Nat.add_assoc, base] using hp1) (w14_ctrl_buf hw hkp hp 48 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hr1 .x28 (by decide), hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    have hx10_i : u2.getReg .x10 = BitVec.ofNat 64 i := by
      rw [hr2 .x10 (by decide), hx10_1, Nat.mul_zero, Nat.add_zero, hsrI]
    have hx6_n : u2.getReg .x6 = BitVec.ofNat 64 n := by
      rw [hx6_2, Nat.mul_zero, Nat.add_zero, show rdW u1 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hm1], hctrlN]
    have hlt_s : (u2.getReg .x10).toInt < (u2.getReg .x6).toInt := by
      rw [hx10_i, hx6_n, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
          bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          if_pos (by omega), if_pos (by omega)]; exact_mod_cast hilt
    obtain ⟨u3, r3, hp3, hm3, hr3⟩ := step_bge_nt_ex (regions := regs1) (hf2 337 (by decide) (by decide) u2 (by simpa only [Nat.add_assoc, base] using hp2))
      (by simpa only [Nat.add_assoc, base] using hp2) hlt_s
    have hf338 : fetchAt (w6Image cfg1) u3.pc = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3371) LBL_fn_call_reduce_test) := by
      have h := fetch_of_slice hslSvp (k := 338) (by rw [w14DualSvpModeBCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hp3)
      rwa [svp_338_eq (w14EntryBase cfg1)] at h
    have hjl338 : pcAt (base + 338) + signExtend21 (relJalOff (w14EntryBase cfg1 + 3371) LBL_fn_call_reduce_test) = pcAt LBL_fn_call_reduce_test := by
      rw [show base + 338 = w14EntryBase cfg1 + 3371 by unfold base w14OffDualSvp; omega]
      exact w14JalAbs_target _ _ (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_call_reduce_test; decide)
    obtain ⟨u4, r4, hp4, hm4, hx1_4, hr4⟩ := step_jal_ex (regions := regs1) hf338 (by simpa only [Nat.add_assoc, base] using hp3) hjl338 (by decide)
    have hmu4 : u4.mem = u.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    obtain ⟨u5, stS, cyS, vals1, cRed, hp5, hx28_5, hx29_5, hx30_5, hreal5, hview5, hbdry5, hconst5, hred5,
            hD5, _, hgd5, hlat5, hspan5, hslots5, hext5, hstSB, hcySB⟩ :=
      w14_sizeReduce_step_preserved hw.hs1 hkp hp hn hi1 hilt hp4 (by have h := hx1_4; simp only [Nat.add_assoc, base] at h ⊢; exact h)
        (pcAt_even _) ((hr4 .x10 (by decide)).trans ((hr3 .x10).trans hx10_i))
        ((hr4 .x28 (by decide)).trans ((hr3 .x28).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide)).trans hx28))))
        ((hr4 .x29 (by decide)).trans ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29))))
        (by unfold MachineState.getMem; rw [hmu4]; exact hslot2) (realizes_of_memory hreal hmu4) hview hbdry hconst hred
    have hx30_5' : u5.getReg .x30 = BitVec.ofNat 64 n :=
      hx30_5.trans ((hr4 .x30 (by decide)).trans ((hr3 .x30).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans hx30))))
    -- `339..342`: increment `CTRL_DP_SR_I := i + 1` and jump back to `335`!
    have hu5_ctrl : ∀ off (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hal : off % 8 = 0),
        off ≠ 0 → off ≠ 8 → off ≠ 16 → rdW u5 (heap1 + W6_BASE_OFF + off) = rdW u (heap1 + W6_BASE_OFF + off) := fun off hoff hal h0 h8 h16 => by
      have h1 := hext5 off hoff hal (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl|rfl|rfl <;> simp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] <;> omega)
      unfold w6Addr at h1; exact h1.trans (by unfold rdW MachineState.getMem; rw [hmu4])
    obtain ⟨v1, rv1, hv1, hmv1, hx5_v1, hrv1⟩ := step_ld_buf_ex (regions := regs1) (hf3 339 (by decide) (by decide) u5 hp5) hp5
      (w14_ctrl_buf hw hkp hp 344 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hx28_5, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨v2, rv2, hv2, hmv2, hx5_v2, hrv2⟩ := step_addi_ex (regions := regs1) (hf3 340 (by decide) (by decide) v1 (by simpa only [Nat.add_assoc, base] using hv1))
      (by simpa only [Nat.add_assoc, base] using hv1) (by decide)
    obtain ⟨v3, rv3, hv3, hwv3, hfrv3, hrv3⟩ := step_sd_buf_ex (regions := regs1) (hf3 341 (by decide) (by decide) v2 (by simpa only [Nat.add_assoc, base] using hv2))
      (by simpa only [Nat.add_assoc, base] using hv2) (w14_ctrl_buf hw hkp hp 344 (by decide) (by decide) true) (i := 0) (by decide)
      (by rw [hrv2 .x28 (by decide), hrv1 .x28 (by decide), hx28_5, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
    obtain ⟨v4, rv4, hv4, hmv4, hrv4⟩ := step_j_ex (regions := regs1) (hf3 342 (by decide) (by decide) v3 (by simpa only [Nat.add_assoc, base] using hv3))
      (by simpa only [Nat.add_assoc, base] using hv3) (svp_pcAt_jl base rfl (by decide) (by decide))
    have hmv4_u5 : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF + 344 → rdW v4 addr = rdW u5 addr := fun addr ha hne => by
      rw [show rdW v4 addr = rdW v3 addr by unfold rdW MachineState.getMem; rw [hmv4],
          hfrv3 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]
      unfold rdW MachineState.getMem; rw [hmv2, hmv1]
    have hsp_lt := hw.w14_space_lt hkp hp
    have hlt64_ctrl : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
      simp only [heap1, w6Heap, w14TotalScratchBytes, W6_BASE2_OFF, HEAP2_OFF, COMP_ARENA_BYTES, CA_BASE_OFF, W6_BASE_OFF] at hsp_lt ⊢
      rw [hw.hoff0, Nat.add_zero]; omega
    have hreal_v4 : Realizes v4 heap1 vals1 := by
      have hsame : ∀ a : Word, a.toNat < heap1 + CellLayout64.scratchBytes → v4.getMem a = u5.getMem a := fun a ha => by
        have hlt64 : a.toNat < 2 ^ 64 := by
          have := hw.hs1.layout_facts hkp hp; exact a.isLt
        have hne : a.toNat ≠ heap1 + W6_BASE_OFF + 344 := by unfold W6_BASE_OFF; omega
        have := hmv4_u5 a.toNat hlt64 hne
        unfold rdW at this; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using this
      intro cell hpl
      have hhold := hreal5 cell hpl
      have hfr : CellHeap64.Frame u5 v4 heap1 cell := by
        intro idx hidx
        have hhf := (hw.hs1.layout_facts hkp hp).2.2.2.2
        exact hsame _ (w14_wordAddress_bounds hpl hidx hhf).2
      exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
    have hv4_srI : rdW v4 (heap1 + W6_BASE_OFF + 344) = BitVec.ofNat 64 (i + 1) := by
      rw [show rdW v4 _ = rdW v3 _ by unfold rdW MachineState.getMem; rw [hmv4]]
      rw [show heap1 + W6_BASE_OFF + 344 = heap1 + W6_BASE_OFF + 344 + 8 * 0 by omega, hwv3, hx5_v2, hx5_v1]
      rw [Nat.mul_zero, Nat.add_zero, hu5_ctrl 344 (by decide) (by decide) (by decide) (by decide) (by decide), hsrI,
          (show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide), bv64_add]
    have hspan_step : ∀ bound (hb1 : pos + q ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st.b (st.sizeReduce i).b pos (bound - pos) (by omega) := fun bound hb1 hb2 => by
      by_cases hib : i < bound
      · exact hspan5 pos bound hposi hib hb2
      · have hsub := hspan5 bound n (by omega) hilt le_rfl
        refine ⟨fun r hr => hsub.1 r (by omega), fun r _ hr2 => ⟨fun j => if j.val = r.val then 1 else 0, fun col => ?_⟩⟩
        rw [Finset.sum_eq_single ⟨r.val, hr2⟩]
        · simp only [↓reduceIte, one_mul, hsub.1 r (by omega)]
        · intro j _ hj; have hjr : j.val ≠ r.val := fun h => hj (Fin.ext h)
          simp [hjr]
        · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨sf, stRest, cyRest, valsOut, stOut, cRest, hpf, hx28_f, hx29_f, hx30_f, hslot2_f, hret_f,
            hreal_f, hview_f, hbdry_f, hconst_f, hred_f, hD_f, hgd_f, hlat_f, hspan_f, hslots_f, hext_f, hstR, hcyR⟩ :=
      ih (i + 1) (by omega) (by omega) (by omega) vals1 (st.sizeReduce i) v4 retPC hv4
        ((hrv4 .x28).trans ((hrv3 .x28).trans ((hrv2 .x28 (by decide)).trans ((hrv1 .x28 (by decide)).trans hx28_5))))
        ((hrv4 .x29).trans ((hrv3 .x29).trans ((hrv2 .x29 (by decide)).trans ((hrv1 .x29 (by decide)).trans hx29_5))))
        ((hrv4 .x30).trans ((hrv3 .x30).trans ((hrv2 .x30 (by decide)).trans ((hrv1 .x30 (by decide)).trans hx30_5'))))
        (by
          have hslot_lt : (slotAddress heap1 2).toNat < 2 ^ 64 := (slotAddress heap1 2).isLt
          have hne : (slotAddress heap1 2).toNat ≠ heap1 + W6_BASE_OFF + 344 := by
            have := (hw.hs1.layout_facts hkp hp).2.2.2.1
            have h1 := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_SR_I) (slot := 2) (by decide) (by decide) this
            intro heq; apply h1; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_SR_I
            rw [bv64_toNat_eq (hlt64_ctrl 344 (by decide))]; exact heq.symm
          have h1 := hmv4_u5 _ hslot_lt hne; unfold rdW at h1; rw [BitVec.ofNat_toNat] at h1
          exact h1.trans ((hslots5 2 (by simp)).trans (by unfold MachineState.getMem; rw [hmu4]; exact hslot2)))
        (by rw [hmv4_u5 _ (hlt64_ctrl 48 (by decide)) (by omega), hu5_ctrl 48 (by decide) (by decide) (by decide) (by decide) (by decide), hctrlN])
        (by rw [hmv4_u5 _ (hlt64_ctrl 304 (by decide)) (by omega), hu5_ctrl 304 (by decide) (by decide) (by decide) (by decide) (by decide), hret])
        hv4_srI hreal_v4 hview5 hbdry5 hconst5 hred5 (by omega)
    have cStep := ((guardedRuns_to_cps (((r1.thenDo r2).thenDo r3).thenDo r4)).trans cRed).trans
      (guardedRuns_to_cps (((rv1.thenDo rv2).thenDo rv3).thenDo rv4))
    refine ⟨sf, 4 + stS + 4 + stRest, 4 + cyS + 4 + cyRest, valsOut, stOut, cStep.trans cRest,
      hpf, hx28_f, hx29_f, hx30_f, hslot2_f, hret_f, hreal_f, hview_f, hbdry_f, hconst_f, hred_f,
      fun j => (hD_f j).trans (hD5 j), hgd_f.trans hgd5, fun v => (hlat_f v).trans (hlat5 v),
      fun bound hb1 hb2 => (hspan_step bound hb1 hb2).trans (hspan_f bound hb1 hb2),
      fun sl hsl => (hslots_f sl hsl).trans (by
        have hne : (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + 344 := by
          have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
          have h1 := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_SR_I) (slot := sl) (by decide) hsl64 (hw.hs1.layout_facts hkp hp).2.2.2.1
          intro heq; apply h1; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_SR_I
          rw [bv64_toNat_eq (hlt64_ctrl 344 (by decide))]; exact heq.symm
        have h1 := hmv4_u5 _ (slotAddress heap1 sl).isLt hne; unfold rdW at h1; rw [BitVec.ofNat_toNat] at h1
        exact h1.trans ((hslots5 sl hsl).trans (by unfold MachineState.getMem; rw [hmu4]))),
      fun off hoff hal hnc => by
        rw [hext_f off hoff hal hnc]
        have hne344 : off ≠ 344 := by have := hnc CTRL_DP_SR_I (by simp); unfold CTRL_DP_SR_I at this; omega
        have h1 := hmv4_u5 _ (hlt64_ctrl off hoff) (by omega)
        have h2 := hu5_ctrl off hoff hal
          (by have := hnc CTRL_MODE (by simp); unfold CTRL_MODE at this; omega)
          (by have := hnc CTRL_RET_PC (by simp); unfold CTRL_RET_PC at this; omega)
          (by have := hnc CTRL_LOVASZ_RES (by simp); unfold CTRL_LOVASZ_RES at this; omega)
        unfold w6Addr; exact h1.trans h2,
      by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega⟩

/-- **Stage 5 Master Theorem (`276..347` → `retPC`):**
Unpacks `CellLayout64.basis[pos..pos+q-1]` → runs Sorting-GCD `dualEuclid_spec` (`Bu = 12`) → packs
`B'` back into host `CellLayout64.basis` → runs `w6_call_init_at` + `sr_loop` (`max(1, pos)..n-1`) →
returns cleanly to `retPC` with universal dual-SVP on `stOut`, `TargetBounds.Boundary stOut`,
`PrefixSizeReduced stOut.b n`, `BlockSubspaceSpan st0.b stOut.b pos q`, and `D` unchanged outside `(pos, pos + q)`! -/
private theorem svpB_bessel_norm_le {n pos q : Nat} (st0 : Core.State n n) (hposq : pos + q ≤ n)
    (hbdry : TargetBounds.Boundary st0) (y_d : Compressor.Primal.Space n) (y0' : Fin q → ℤ)
    (hyd_b0_pre : ∀ j : Fin n, j.val < pos → ⟪y_d, rowVec (Matrix.of fun i j => (st0.b.row i)[j]) j⟫ = 0)
    (hyd_b0_blk : ∀ t : Fin q, ⟪y_d, rowVec (Matrix.of fun i j => (st0.b.row i)[j]) ⟨pos + t.val, by omega⟩⟫ = (y0' t : ℝ)) :
    ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y0')‖ ^ 2 ≤ ‖y_d‖ ^ 2 := by
  let B_host0 : IntMat n := Matrix.of fun i j => (st0.b.row i)[j]
  let e0 : Fin n → Compressor.Primal.Space n := fun i =>
    WithLp.toLp 2 fun c : Fin n =>
      ((Submission.W6.EuclidMath.gsVec st0.b i)[c] : ℝ) /
        Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st0.b i : Rat) : ℝ)
  have hgp : ∀ i : Fin n, (0 : ℝ) < ((Submission.W6.EuclidMath.gsNormSq st0.b i : Rat) : ℝ) := fun i => by
    exact_mod_cast Submission.W6.EuclidMath.gsNormSq_pos hbdry.independent i
  have hgs_eq_bsq : ∀ u : Fin q,
      ((Submission.W6.EuclidMath.gsNormSq st0.b ⟨pos + u.val, by omega⟩ : Rat) : ℝ) = caBSq st0 pos u.val := fun u => by
    rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hbdry.independent]
    have hD0' := hbdry.valid.d_eq (pos + u.val) (by omega)
    have hD1' := hbdry.valid.d_eq (pos + u.val + 1) (by omega)
    unfold caBSq; rw [dif_pos (by omega)]
    have h0R : ((D st0 ⟨pos + u.val, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st0.b (pos + u.val) (by omega) : ℝ) := by unfold D; exact_mod_cast hD0'
    have h1R : ((D st0 ⟨pos + u.val + 1, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st0.b (pos + u.val + 1) (by omega) : ℝ) := by unfold D; exact_mod_cast hD1'
    rw [h0R, h1R]; push_cast; rfl
  have he0_ortho : ∀ i j : Fin n, ⟪e0 i, e0 j⟫ = if i = j then 1 else 0 := fun i j => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hsum : (∑ c : Fin n, e0 j c * e0 i c) =
        (((Submission.W6.EuclidMath.gsVec st0.b j).dotProduct (Submission.W6.EuclidMath.gsVec st0.b i) : Rat) : ℝ) /
          (Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st0.b j : Rat) : ℝ) *
           Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st0.b i : Rat) : ℝ)) := by
      rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]; simp only [e0, Rat.cast_sum, Rat.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun _ _ => by ring
    change ∑ c : Fin n, e0 j c * star (e0 i c) = _
    have hrew : ∑ c : Fin n, e0 j c * star (e0 i c) = ∑ c : Fin n, e0 j c * e0 i c :=
      Finset.sum_congr rfl fun _ _ => by simp
    rw [hrew, hsum]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, Real.mul_self_sqrt (hgp i).le]; exact div_self (hgp i).ne'
    · rw [if_neg hij, Submission.W6.EuclidMath.gsVec_orthogonal st0.b (Ne.symm hij), Rat.cast_zero, zero_div]
  have hrow_decomp : ∀ i : Fin n,
      rowVec B_host0 i = ∑ j : Fin n,
        (((Submission.W6.EuclidMath.gsMu st0.b i j : Rat) : ℝ) *
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st0.b j : Rat) : ℝ)) • e0 j := fun i => by
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j col => e0 j col
    have hMMT : M * Mᵀ = 1 := by
      ext j1 j2; rw [Matrix.mul_apply, Matrix.one_apply]
      have h := he0_ortho j1 j2; rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [M, Matrix.transpose_apply, dotProduct, mul_comm] using h
    have hMTM := mul_eq_one_comm.mp hMMT
    have hortho_eq : rowVec B_host0 i = ∑ j : Fin n, ⟪e0 j, rowVec B_host0 i⟫ • e0 j := by
      apply PiLp.ext; intro col; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hact : ∑ col2 : Fin n, (Mᵀ * M) col col2 * (rowVec B_host0 i) col2 = (rowVec B_host0 i) col := by rw [hMTM]; simp [Matrix.one_apply]
      rw [← hact]
      have hswap : ∑ col2 : Fin n, (Mᵀ * M) col col2 * (rowVec B_host0 i) col2 =
          ∑ j : Fin n, (∑ col2 : Fin n, e0 j col2 * (rowVec B_host0 i) col2) * e0 j col := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hswap]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    rw [hortho_eq]; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
    have hcoord := Submission.W6.EuclidMath.gsCoord_castRow hbdry.independent i j
    unfold Submission.W6.EuclidMath.gsCoord at hcoord
    have hdotQ := (div_eq_iff (Submission.W6.EuclidMath.gsNormSq_pos hbdry.independent j).ne').mp hcoord
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ col : Fin n, (rowVec B_host0 i) col * star (e0 j col) = _
    have hsum : ∑ col : Fin n, (rowVec B_host0 i) col * star (e0 j col) =
        (((Submission.W6.EuclidMath.castRow st0.b i).dotProduct (Submission.W6.EuclidMath.gsVec st0.b j) : Rat) : ℝ) /
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st0.b j : Rat) : ℝ) := by
      rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      simp only [e0, rowVec, B_host0, Matrix.of_apply, Submission.W6.EuclidMath.castRow, Submission.W6.EuclidMath.castVec, Vector.getElem_ofFn, Vector.getElem_map,
        Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_div, star_trivial]
      refine Finset.sum_congr rfl fun _ _ => by first | ring1 | (simp; ring1) | (simp [Vector.getElem_map]; ring1) | (simp [Vector.getElem_map])
    rw [hsum, hdotQ, Rat.cast_mul, mul_div_assoc]; congr 1
    exact (div_eq_iff (Real.sqrt_pos.mpr (hgp j)).ne').mpr (Real.mul_self_sqrt (hgp j).le).symm
  have hy_e0_zero : ∀ k (hkn : k < n), k < pos → ⟪y_d, e0 ⟨k, hkn⟩⟫ = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn hkpos
      have h0 := hyd_b0_pre ⟨k, hkn⟩ hkpos
      rw [hrow_decomp ⟨k, hkn⟩, inner_sum] at h0
      have hsingle : ∑ j : Fin n, ⟪y_d, (((Submission.W6.EuclidMath.gsMu st0.b ⟨k, hkn⟩ j : Rat) : ℝ) *
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st0.b j : Rat) : ℝ)) • e0 j⟫ =
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st0.b ⟨k, hkn⟩ : Rat) : ℝ) * ⟪y_d, e0 ⟨k, hkn⟩⟫ := by
        rw [Finset.sum_eq_single ⟨k, hkn⟩]
        · rw [real_inner_smul_right, Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_diag st0.b k hkn, Rat.cast_one, one_mul]
        · intro j _ hne; rw [real_inner_smul_right]
          by_cases hlt : j.val < k
          · rw [ih j.val hlt j.isLt (by omega), mul_zero]
          · rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st0.b k j.val hkn j.isLt (by have : j.val ≠ k := fun h => hne (Fin.ext h); omega), Rat.cast_zero, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle] at h0; exact (mul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr (hgp ⟨k, hkn⟩)).ne'
  let A0 := hostBlockR st0 pos q hposq
  let w : Compressor.Primal.Space q := WithLp.toLp 2 fun u : Fin q => ⟪y_d, e0 ⟨pos + u.val, by omega⟩⟫
  have hA0w : action A0ᵀ w = intCoords y0' := by
    apply PiLp.ext; intro t; rw [action_apply]
    have hyt := hyd_b0_blk t; rw [hrow_decomp ⟨pos + t.val, by omega⟩, inner_sum] at hyt
    have hfilt : ∑ j : Fin n, ⟪y_d, (((Submission.W6.EuclidMath.gsMu st0.b ⟨pos + t.val, by omega⟩ j : Rat) : ℝ) *
        Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st0.b j : Rat) : ℝ)) • e0 j⟫ = ∑ u : Fin q, A0 u t * w u := by
      have hsub : ∑ j : Fin n, ⟪y_d, (((Submission.W6.EuclidMath.gsMu st0.b ⟨pos + t.val, by omega⟩ j : Rat) : ℝ) *
          Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st0.b j : Rat) : ℝ)) • e0 j⟫ =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => pos ≤ j.val ∧ j.val < pos + q),
            ⟪y_d, (((Submission.W6.EuclidMath.gsMu st0.b ⟨pos + t.val, by omega⟩ j : Rat) : ℝ) *
              Real.sqrt ((Submission.W6.EuclidMath.gsNormSq st0.b j : Rat) : ℝ)) • e0 j⟫ := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : pos ≤ j.val ∧ j.val < pos + q
        · rw [if_pos hj]
        · rw [if_neg hj, real_inner_smul_right]
          by_cases hlt : j.val < pos
          · rw [hy_e0_zero j.val j.isLt hlt, mul_zero]
          · rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st0.b (pos + t.val) j.val (by omega) j.isLt (by omega), Rat.cast_zero, zero_mul, zero_mul]
      rw [hsub]
      refine Finset.sum_bij (fun j hj => ⟨j.val - pos, by have := (Finset.mem_filter.mp hj).2; omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; have := congrArg Fin.val h; dsimp at this; omega))
        (fun u _ => ⟨⟨pos + u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, Fin.ext (by dsimp; omega)⟩)
        (fun j hj => ?_)
      have hj_b := (Finset.mem_filter.mp hj).2
      rw [real_inner_smul_right]
      have hidx : (⟨pos + (j.val - pos), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simp only [w, A0, hostBlockR, Matrix.of_apply, hidx]
      by_cases hle : (⟨j.val - pos, by omega⟩ : Fin q) ≤ t
      · rw [if_pos hle, ← hgs_eq_bsq ⟨j.val - pos, by omega⟩, hidx]
        have hmu_eq : caMu st0 pos t.val (j.val - pos) = ((Submission.W6.EuclidMath.gsMu st0.b ⟨pos + t.val, by omega⟩ j : Rat) : ℝ) := by
          unfold caMu; rw [dif_pos (by omega), dif_pos (by omega)]; simp only [Submission.W6.EuclidMath.gsMu, hidx]
        rw [hmu_eq]; ring
      · rw [if_neg hle, zero_mul, Submission.W6.EuclidMath.gsMu,
            Hex.GramSchmidt.Int.coeffs_upper st0.b (pos + t.val) j.val (by omega) j.isLt (by have : ¬ j.val - pos ≤ t.val := hle; omega),
            Rat.cast_zero, zero_mul, zero_mul]
    rw [hfilt] at hyt; simpa only [Matrix.transpose_apply, intCoords] using hyt
  have hw_eq : action (A0⁻¹)ᵀ (intCoords y0') = w := by
    rw [← hA0w]
    have hmul : (A0⁻¹)ᵀ * A0ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A0 (isUnit_iff_ne_zero.mpr (hostBlockR_det_ne_zero hbdry hposq)), Matrix.transpose_one]
    rw [← action_mul_apply, hmul, action_one]
  rw [hw_eq]
  let proj : Compressor.Primal.Space n := ∑ u : Fin q, (w u) • e0 ⟨pos + u.val, by omega⟩
  have hnn : 0 ≤ ‖y_d - proj‖ ^ 2 := sq_nonneg _
  have h1 : ‖y_d - proj‖ ^ 2 = ‖y_d‖ ^ 2 - 2 * ⟪y_d, proj⟫ + ‖proj‖ ^ 2 := norm_sub_sq_real y_d proj
  have h2 : ⟪y_d, proj⟫ = ‖w‖ ^ 2 := by
    simp only [proj, inner_sum, real_inner_smul_right, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun u _ => by simp only [w]; ring
  have h3 : ‖proj‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simp only [proj, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · rw [he0_ortho, if_pos rfl, mul_one]; ring
    · intro v _ hvu; rw [he0_ortho, if_neg (fun h => hvu (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))), mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  linarith

theorem w14B_s5t_full_init_self {n pos q : Nat} (st0 : Core.State n n) (hposq : pos + q ≤ n)
    (hbdry : TargetBounds.Boundary st0) (W : IntMat q) (hW_det : |W.det| = 1) {C : ℝ} (hC0 : 0 ≤ C)
    (hbdry_init : TargetBounds.Boundary (Core.initial (Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b)))
    (hfull_init : ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      (caBSq (Core.initial (Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b)) pos (q - 1))⁻¹ ≤
        C * ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) :
    ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      (caBSq (Core.initial (Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b)) pos (q - 1))⁻¹ ≤
        C * ‖action ((hostBlockR (Core.initial (Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b)) pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2 := by
  obtain ⟨_, hbFinal_entry', _, _, hbFinal_outer', _⟩ := w14B_euclid_facts hposq W hW_det st0.b hbdry.independent
  let U_full : IntMat n := embedBlock pos q hposq W
  let B_host0 : IntMat n := Matrix.of fun i j => (st0.b.row i)[j]
  let B_host' : IntMat n := U_full * B_host0
  let bFinal : Hex.Matrix Int n n := Submission.W6.EuclidMath.matApply U_full st0.b
  have hbFinal_entry : ∀ i j : Fin n, (bFinal.row i)[j] = B_host' i j := hbFinal_entry'
  have hbFinal_outer : ∀ i : Fin n, (i.val < pos ∨ pos + q ≤ i.val) → bFinal.row i = st0.b.row i := hbFinal_outer'
  -- Wait: transfer `‖action (A0⁻¹)ᵀ y‖` to `‖action (A_init⁻¹)ᵀ y‖` via `w14_dual_svp_preserved_by_prefix_span`!
  -- Even better: `hfull_init` ALREADY has LHS `= (caBSq (Core.initial bFinal) pos (q-1))⁻¹`, so apply `w14_dual_svp_preserved_by_prefix_span`
  -- directly to `stOut` using `hbFinal_span.trans hspan_sr`!
  intro y_full hyf
  -- Build `y1` for `st0` from `y_full` on `Core.initial bFinal` via `w14_dual_svp_preserved_by_prefix_span`'s exact Bessel argument:
  -- Notice: if we define a 1-line helper `hfull_scale` replacing `(caBSq st1 pos (q-1))⁻¹` with any `lhs : ℝ`, wait:
  -- `w14_dual_svp_preserved_by_prefix_span` proved `‖action (A1⁻¹)ᵀ y1‖² ≤ ‖action (A2⁻¹)ᵀ y2‖²`!
  -- Let's just scale `hfull_init` by `caBSq st0 pos (q-1) / caBSq (Core.initial bFinal) pos (q-1)`!
  -- Use `w14_dual_svp_preserved_by_prefix_span` with `st1 := st0`, `st2 := Core.initial bFinal`? No, `D (pos + q - 1)` CHANGED!
  -- Instead, prove directly in 10 lines: for ANY `y_full` on `bFinal`, `y0 := Wᵀ *ᵥ y_full` is a nonzero vector on `st0`
  -- with `‖action (A0⁻¹)ᵀ (intCoords y0)‖ = ‖action (A_init⁻¹)ᵀ (intCoords y_full)‖`!
  obtain ⟨y_d, hyd_pre0, hyd_blk0, hyd_norm⟩ := w14_host_y_dual_exists hbdry_init hposq y_full
  have hBinit : (Matrix.of fun i j => ((Core.initial bFinal).b.row i)[j] : IntMat n) = B_host' := by
    ext i j; exact hbFinal_entry i j
  have hyd_pre : ∀ j : Fin n, j.val < pos → ⟪y_d, rowVec B_host' j⟫ = 0 := fun j hj =>
    (congrArg (fun M => ⟪y_d, rowVec M j⟫) hBinit).symm.trans (hyd_pre0 j hj)
  have hyd_blk : ∀ r : Fin q, ⟪y_d, rowVec B_host' ⟨pos + r.val, by omega⟩⟫ = (y_full r : ℝ) := fun r =>
    (congrArg (fun M => ⟪y_d, rowVec M ⟨pos + r.val, by omega⟩⟫) hBinit).symm.trans (hyd_blk0 r)
  -- Wait: `W * B_host0 = B_host'`, so `⟪y_d, rowVec B_host0 (pos + t)⟫` is `(W⁻¹)ᵀ *ᵥ y_full`, NOT `Wᵀ *ᵥ y_full`!
  -- Specifically `B_host0 = (embedBlock Winv) * B_host'`, so `⟪y_d, rowVec B_host0 (pos + t)⟫ = (Winv *ᵥ y_full) t`!
  let Winv : IntMat q := W.det • W.adjugate
  have hW_inv : Winv * W = 1 := by
    dsimp only [Winv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
    rcases abs_eq (by decide : (0 : Int) ≤ 1) |>.mp hW_det with h | h <;> rw [h] <;> simp
  have hW_invR : W * Winv = 1 := by
    dsimp only [Winv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rcases abs_eq (by decide : (0 : Int) ≤ 1) |>.mp hW_det with h | h <;> rw [h] <;> simp
  let y0' : Fin q → ℤ := Winv *ᵥ y_full
  have hy0'_nz : ∃ r : Fin q, y0' r ≠ 0 := by
    by_contra h0; push_neg at h0
    have hy0_eq : y0' = 0 := funext h0
    have hyf0 : y_full = 0 := by
      have := congrArg (W *ᵥ ·) hy0_eq
      rwa [Matrix.mulVec_mulVec, hW_invR, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    obtain ⟨r, hr⟩ := hyf; exact hr (congrFun hyf0 r)
  have hyd_b0_pre : ∀ j : Fin n, j.val < pos → ⟪y_d, rowVec B_host0 j⟫ = 0 := fun j hj => by
    have heq : rowVec B_host0 j = rowVec B_host' j := by
      apply PiLp.ext; intro col; simp only [rowVec, B_host0, Matrix.of_apply, ← hbFinal_entry, hbFinal_outer j (Or.inl hj)]
    rw [heq]; exact hyd_pre j hj
  have hyd_b0_blk : ∀ t : Fin q, ⟪y_d, rowVec B_host0 ⟨pos + t.val, by omega⟩⟫ = (y0' t : ℝ) := fun t => by
    have hrow : rowVec B_host0 ⟨pos + t.val, by omega⟩ =
        ∑ u : Fin q, (Winv t u : ℝ) • rowVec B_host' ⟨pos + u.val, by omega⟩ := by
      apply PiLp.ext; intro col
      simp only [rowVec, B_host0, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hsum : ∑ u : Fin q, (Winv t u : ℝ) * B_host' ⟨pos + u.val, by omega⟩ col =
          ∑ v : Fin q, ((Winv * W) t v : ℝ) * (st0.b.row ⟨pos + v.val, by omega⟩)[col] := by
        have h1 : ∀ u : Fin q, B_host' ⟨pos + u.val, by omega⟩ col =
            ∑ v : Fin q, W u v * (st0.b.row ⟨pos + v.val, by omega⟩)[col] := fun u =>
          embedBlock_mul_row_in pos q hposq W B_host0 u col
        simp_rw [h1, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Matrix.mul_apply, Int.cast_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by rw [Int.cast_mul]; ring
      rw [hsum, hW_inv, Finset.sum_eq_single t]
      · simp [Matrix.one_apply_eq]
      · intro v _ hv; rw [Matrix.one_apply_ne (Ne.symm hv), Int.cast_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrow, inner_sum]; dsimp only [y0', Matrix.mulVec, dotProduct]; rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by rw [real_inner_smul_right, hyd_blk u, Int.cast_mul]
  -- Apply Bessel to `y_d` on `st0`'s orthonormal GS basis: `‖action (A0⁻¹)ᵀ y0'‖² ≤ ‖y_d‖² = ‖action (A_init⁻¹)ᵀ y_full‖²`!
  -- Reuse `w14_dual_svp_preserved_by_prefix_span`? Actually we just need `‖action (A0⁻¹)ᵀ y0'‖² ≤ ‖y_d‖²` (5 lines via `w14_host_y_dual_exists` or Bessel):
  -- Even better: `w14_dual_svp_preserved_by_prefix_span` DOESN'T EVEN NEED `hD1, hD2` if we apply it to `1`!
  -- Wait: `(caBSq st0 pos (q-1))⁻¹ ≤ (caBSq st0 pos (q-1))⁻¹ / ‖action (A0⁻¹)ᵀ y0'‖² * ‖action (A0⁻¹)ᵀ y0'‖²` —
  -- NO! Just apply `w14_dual_svp_preserved_by_prefix_span` with `st1 := st0, st2 := st0`? No, we have `B_host0` and `bFinal`!
  -- Look: `w14_dual_svp_preserved_by_prefix_span` literally ONLY uses `hD1, hD2` in its FIRST 4 lines (`rw [hbsq_eq]`)!
  -- Better yet: in `w14_dual_svp_preserved_by_prefix_span`, `y_dual` had `‖y_dual‖ = ‖action (A2⁻¹)ᵀ y2‖`, and Bessel gave `‖action (A1⁻¹)ᵀ y1‖² ≤ ‖y_dual‖²`!
  -- Wait: if we apply `w14_dual_svp_preserved_by_prefix_span` with `st1 := st0, st2 := Core.initial bFinal`? We can't because `D` changed!
  -- Let's factor out the 5-line Bessel lemma right before Stage 5 (`w14_blockSpan_dual_norm_le`) so BOTH `w14_dual_svp_preserved_by_prefix_span` AND Stage 5 call it in 1 LINE!!
  have hnorm_le := svpB_bessel_norm_le st0 hposq hbdry y_d y0' hyd_b0_pre hyd_b0_blk
  rw [← hyd_norm]
  exact (hfull_init y0' hy0'_nz).trans (mul_le_mul_of_nonneg_left hnorm_le hC0)

theorem w14B_s5t_basis_below (heap basisBase r c : Nat) (hb : basisBase = heap + Kind.basis.base + 16)
    (hr : r < 1024) (hc : c < 1024) :
    16 ≤ basisEntryPtr basisBase r c ∧ basisEntryPtr basisBase r c + 8 * 19 + 8 ≤ heap + W6_BASE_OFF := by
  rw [hb, basisEntryPtr_eq_basisCellPtr]; unfold basisCellPtr
  have h1 : Kind.basis.base = 432538256 := by decide
  have h2 : Kind.basis.stride = 168 := by decide
  have h3 : W6_BASE_OFF = 297132359760 := by decide
  rw [h1, h2, h3]; omega

theorem w14B_s5t_budget_ineq (q n a : Nat) (hn : 1 ≤ n) : q * (5 + n * a) ≤ q * (4 + n * (a + 1)) := by
  have h := Nat.mul_le_mul_left q hn
  nlinarith [h]

theorem w14B_s5t_q5 (q n a : Nat) : q * (5 + n * a) = q * (4 + n * a) + q := by ring

private theorem svpB_s5a1_unpack_at {maxDim S a b p k n pos q : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {vals0 : Heap} {s276 : State} {y_pad : Fin q → ℤ}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hq2 : 2 ≤ q) (hq47 : q ≤ 47) (hposq : pos + q ≤ n)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hpc : s276.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 276))
    (hx18 : s276.getReg .x18 = BitVec.ofNat 64 q)
    (hx24 : s276.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0))
    (hx26 : s276.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27 : s276.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hctrlN : rdW s276 (w6Heap cfg1 p k a b + W6_BASE_OFF + 48) = BitVec.ofNat 64 n)
    (hctrlA : rdW s276 (w6Heap cfg1 p k a b + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos)
    (hreal : Realizes s276 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hpre_entry : ∀ r (hr : r < q), ∀ c (hc : c < n), |(st0.b.row ⟨pos + r, by omega⟩)[c]'hc| < (2 : Int) ^ 516)
    (hypad_mem : readVecS s276 (caPtr (w6Heap cfg1 p k a b) CA_Y_PAD_OFF) 4 q = y_pad) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let bBlockPtr : Nat := caPtr heap1 CA_B_BLOCK_OFF + 8 * (pos * n * 10)
    ∃ s292 : State,
      GuardedRunsLe regs1 (w6Image cfg1) s276 s292
        (16 + (28 + q * (4 + n * (15 + digit32UnpackCyc 10))))
        (18 + q + (28 + q * (4 + n * (15 + digit32UnpackCyc 10)))) ∧
      s292.pc = pcAt (base + 292) ∧
      s292.getReg .x18 = BitVec.ofNat 64 q ∧
      s292.getReg .x21 = BitVec.ofNat 64 bBlockPtr ∧
      s292.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s292.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s292.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      MemOnlyIn s276 s292 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) ∧
      readVecS s292 (caPtr heap1 CA_Y_PAD_OFF) 4 q = y_pad ∧
      (∀ r (hr : r < q), ∀ c (hc : c < n),
        getS s292 (bBlockPtr + 8 * ((r * n + c) * 10)) 10 = (st0.b.row ⟨pos + r, by omega⟩)[c]'hc) := by
  intro heap1 regs1 base bBlockPtr'
  have hsb : CellLayout64.scratchBytes = 297132359760 := (by decide)
  have htotS := w14TotalScratchBytes_val
  have hexb : W6_EXTRA_BYTES = 621240 := by decide
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hf1 : ∀ idx (h1 : 217 ≤ idx) (h2 : idx < 330) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some (svpB_p1_instr (idx - 217)) :=
    fun idx h1 h2 _ hpu => svpB_fetch_p1 hslSvp h1 h2 hpu
  have hbuf_ca : ∀ off words (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) words w := fun off words hal hle w => by
    rw [hregs_eq, hheap_eq]; exact w14_arena_bufOk hscr_le hal hle (by rw [← hheap_eq]; exact hsp_lt)
  -- Basis cell `BufOk` helper (`heap1 + Kind.basis.base + (1024*r + c) * 168`, `2 + 19 = 21` words)!
  let basisBase : Nat := heap1 + Kind.basis.base + 16
  have hbasis_buf : ∀ r < q, ∀ c < n,
      16 ≤ basisEntryPtr basisBase (pos + r) c ∧
      BufOk regs1 (w6Image cfg1) (basisEntryPtr basisBase (pos + r) c - 16) (2 + 19) true := fun r hr c hc => by
    have heq : basisEntryPtr basisBase (pos + r) c = basisCellPtr heap1 (pos + r) c :=
      basisEntryPtr_eq_basisCellPtr heap1 (pos + r) c
    refine ⟨by rw [heq]; unfold basisCellPtr; omega, ?_⟩
    rw [heq, hregs_eq, hheap_eq]
    have hptr : basisCellPtr (riscvDimensionOutputBase p k + outputBytes p k a b) (pos + r) c - 16 =
        (riscvDimensionOutputBase p k + outputBytes p k a b) + (Kind.basis.base + (1024 * (pos + r) + c) * Kind.basis.stride) := by
      unfold basisCellPtr; omega
    rw [hptr]
    have hcnt : 1024 * (pos + r) + c < 1048576 := by omega
    exact w14_scratch_bufOk hscr_le
      (by have h1 : Kind.basis.base % 8 = 0 := (by decide); have h2 : Kind.basis.stride = 168 := (by decide); rw [h2]; omega)
      (by have h1 : Kind.basis.base = 432538256 := by decide
          have h2 : Kind.basis.stride = 168 := by decide
          have h3 : w14TotalScratchBytes = 297267280648 := w14TotalScratchBytes_val
          rw [h1, h2, h3]; omega)
      (by rw [← hheap_eq]; exact hsp_lt)
  have hbasis_lt_ca : ∀ r < q, ∀ c < n, basisEntryPtr basisBase (pos + r) c + 8 * 19 ≤ caPtr heap1 0 := fun r hr c hc => by
    rw [basisEntryPtr_eq_basisCellPtr]; unfold basisCellPtr caPtr
    have h1 : Kind.basis.base = 432538256 := by decide
    have h2 : Kind.basis.stride = 168 := by decide
    have h3 : CA_BASE_OFF = 297175005960 := ca_base_off_val
    rw [h1, h2, h3]; omega
  -- Step 5a (`276..291`): compute `bBlockPtr = ca_B_block + 8 * (pos * n * 10)` and call `w14UnpackBlockRows_spec`!
  let bBlockPtr : Nat := caPtr heap1 CA_B_BLOCK_OFF + 8 * (pos * n * 10)
  have hprod : pos * n * 10 + q * n * 10 ≤ 10485760 := by
    have h1 : (pos + q) * n ≤ 1024 * 1024 := Nat.mul_le_mul (le_trans hposq hn) hn
    have h2 : pos * n * 10 + q * n * 10 = ((pos + q) * n) * 10 := by ring
    omega
  have hnn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hn hn
  have hposn_le : (pos + q) * n ≤ n * n := Nat.mul_le_mul_right n hposq
  have hbBlock_ok : BufOk regs1 (w6Image cfg1) bBlockPtr (q * n * 10) true := by
    have hsub := (hbuf_ca CA_B_BLOCK_OFF (n * n * 10) (by decide)
      (by unfold CA_B_BLOCK_OFF COMP_ARENA_BYTES; omega) true).sub (off := pos * n * 10) (n := q * n * 10) (by have e : pos * n * 10 + q * n * 10 = (pos + q) * n * 10 := (by ring); omega)
    exact hsub
  obtain ⟨u1, ru1, hu1, hmu1, hx12_1, hru1⟩ := step_ld_buf_ex (regions := regs1) (hf1 276 (by decide) (by decide) s276 hpc) hpc
    (w14_ctrl_buf hw hkp hp 320 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hx26, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨u2, ru2, hu2, hmu2, hx14_2, hru2⟩ := step_ld_buf_ex (regions := regs1) (hf1 277 (by decide) (by decide) u1 (by simpa only [Nat.add_assoc, base] using hu1))
    (by simpa only [Nat.add_assoc, base] using hu1) (w14_ctrl_buf hw hkp hp 48 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hru1 .x26 (by decide), hx26, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨u3, ru3, hu3, hmu3, hx15_3, hru3⟩ := step_li12_ex (regions := regs1) (hf1 278 (by decide) (by decide) u2 (by simpa only [Nat.add_assoc, base] using hu2)) (by simpa only [Nat.add_assoc, base] using hu2) (by decide)
  obtain ⟨u4, ru4, hu4, hmu4, hx5_4, hru4⟩ := step_mul_ex (regions := regs1) (hf1 279 (by decide) (by decide) u3 (by simpa only [Nat.add_assoc, base] using hu3)) (by simpa only [Nat.add_assoc, base] using hu3) (by decide)
  obtain ⟨u5, ru5, hu5, hmu5, hx5_5, hru5⟩ := step_mul_ex (regions := regs1) (hf1 280 (by decide) (by decide) u4 (by simpa only [Nat.add_assoc, base] using hu4)) (by simpa only [Nat.add_assoc, base] using hu4) (by decide)
  obtain ⟨u6, ru6, hu6, hmu6, hx5_6, hru6⟩ := step_slli_ex (regions := regs1) (hf1 281 (by decide) (by decide) u5 (by simpa only [Nat.add_assoc, base] using hu5)) (by simpa only [Nat.add_assoc, base] using hu5) (by decide)
  obtain ⟨u7, ru7, hu7, hmu7, hx6_7, hru7⟩ := step_lui_ex (regions := regs1) (hf1 282 (by decide) (by decide) u6 (by simpa only [Nat.add_assoc, base] using hu6)) (by simpa only [Nat.add_assoc, base] using hu6) (by decide)
  obtain ⟨u8, ru8, hu8, hmu8, hx21_8, hru8⟩ := step_add_ex (regions := regs1) (hf1 283 (by decide) (by decide) u7 (by simpa only [Nat.add_assoc, base] using hu7)) (by simpa only [Nat.add_assoc, base] using hu7) (by decide)
  obtain ⟨u9, ru9, hu9, hmu9, hx21_9, hru9⟩ := step_add_ex (regions := regs1) (hf1 284 (by decide) (by decide) u8 (by simpa only [Nat.add_assoc, base] using hu8)) (by simpa only [Nat.add_assoc, base] using hu8) (by decide)
  obtain ⟨u10, ru10, hu10, hmu10, hx10_10, hru10⟩ := step_mv_ex (regions := regs1) (hf1 285 (by decide) (by decide) u9 (by simpa only [Nat.add_assoc, base] using hu9)) (by simpa only [Nat.add_assoc, base] using hu9) (by decide)
  obtain ⟨u11, ru11, hu11, hmu11, hx5_11, hru11⟩ := step_lui_ex (regions := regs1) (hf1 286 (by decide) (by decide) u10 (by simpa only [Nat.add_assoc, base] using hu10)) (by simpa only [Nat.add_assoc, base] using hu10) (by decide)
  obtain ⟨u12, ru12, hu12, hmu12, hx5_12, hru12⟩ := step_addi_ex (regions := regs1) (hf1 287 (by decide) (by decide) u11 (by simpa only [Nat.add_assoc, base] using hu11)) (by simpa only [Nat.add_assoc, base] using hu11) (by decide)
  obtain ⟨u13, ru13, hu13, hmu13, hx11_13, hru13⟩ := step_add_ex (regions := regs1) (hf1 288 (by decide) (by decide) u12 (by simpa only [Nat.add_assoc, base] using hu12)) (by simpa only [Nat.add_assoc, base] using hu12) (by decide)
  obtain ⟨u14, ru14, hu14, hmu14, hx13_14, hru14⟩ := step_mv_ex (regions := regs1) (hf1 289 (by decide) (by decide) u13 (by simpa only [Nat.add_assoc, base] using hu13)) (by simpa only [Nat.add_assoc, base] using hu13) (by decide)
  obtain ⟨u15, ru15, hu15, hmu15, hx16_15, hru15⟩ := step_addi_ex (regions := regs1) (hf1 290 (by decide) (by decide) u14 (by simpa only [Nat.add_assoc, base] using hu14)) (by simpa only [Nat.add_assoc, base] using hu14) (by decide)
  have hjl291 : pcAt (base + 291) + signExtend21 (relJalOff 3324 2944) = pcAt (w14EntryBase cfg1 + w14OffUnpackRows) := by
    rw [show base + 291 = w14EntryBase cfg1 + 3324 by unfold base w14OffDualSvp; omega]
    exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨u16, ru16, hu16, hmu16, hx1_16, hru16⟩ := step_jal_ex (regions := regs1) (hf1 291 (by decide) (by decide) u15 (by simpa only [Nat.add_assoc, base] using hu15)) (by simpa only [Nat.add_assoc, base] using hu15) hjl291 (by decide)
  have hmu16_276 : u16.mem = s276.mem :=
    hmu16.trans (hmu15.trans (hmu14.trans (hmu13.trans (hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))))))))
  have hx12_u3 : u3.getReg .x12 = BitVec.ofNat 64 pos := by
    rw [hru3 .x12 (by decide), hru2 .x12 (by decide), hx12_1, Nat.mul_zero, Nat.add_zero, hctrlA]
  have hx14_u3 : u3.getReg .x14 = BitVec.ofNat 64 n := by
    rw [hru3 .x14 (by decide), hx14_2, Nat.mul_zero, Nat.add_zero, show rdW u1 _ = rdW s276 _ by unfold rdW MachineState.getMem; rw [hmu1], hctrlN]
  have hx15_u3 : u3.getReg .x15 = BitVec.ofNat 64 10 := by rw [hx15_3]; exact signExtend12_ofNat_lt (by decide)
  have hx5_u6 : u6.getReg .x5 = BitVec.ofNat 64 (8 * (pos * n * 10)) := by
    rw [hx5_6, hx5_5, hru4 .x15 (by decide), hx15_u3, hx5_4, hx12_u3, hx14_u3, Compressor.Adapters.bv64_mul_nat, Compressor.Adapters.bv64_mul_nat]
    have hpn : pos * n * 10 ≤ 10485760 := by
      have h1 : pos * n ≤ (pos + q) * n := Nat.mul_le_mul_right n (by omega)
      omega
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    change ((pos * n * 10) <<< 3) % 2 ^ 64 = 8 * (pos * n * 10); rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have hx21_u9 : u9.getReg .x21 = BitVec.ofNat 64 bBlockPtr := by
    rw [hx21_9, hx21_8, hru7 .x24 (by decide), hru6 .x24 (by decide), hru5 .x24 (by decide), hru4 .x24 (by decide),
        hru3 .x24 (by decide), hru2 .x24 (by decide), hru1 .x24 (by decide), hx24, hx6_7,
        svp_lui_add 1230 (by decide) rfl, hru8 .x5 (by decide), hru7 .x5 (by decide), hx5_u6, bv64_add]
    unfold bBlockPtr caPtr CA_B_BLOCK_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega
  have hkeep_u16 : ∀ r, r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → u16.getReg r = s276.getReg r := fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x21 := by
      rcases hr with rfl|rfl|rfl|rfl <;> decide
    exact (hru16 r hne.1).trans ((hru15 r hne.2.2.2.2.2.2.2.2.2.1).trans ((hru14 r hne.2.2.2.2.2.2.1).trans
      ((hru13 r hne.2.2.2.2.1).trans ((hru12 r hne.2.1).trans ((hru11 r hne.2.1).trans ((hru10 r hne.2.2.2.1).trans
        ((hru9 r hne.2.2.2.2.2.2.2.2.2.2).trans ((hru8 r hne.2.2.2.2.2.2.2.2.2.2).trans ((hru7 r hne.2.2.1).trans
          ((hru6 r hne.2.1).trans ((hru5 r hne.2.1).trans ((hru4 r hne.2.1).trans ((hru3 r hne.2.2.2.2.2.2.2.2.1).trans
            ((hru2 r hne.2.2.2.2.2.2.2.1).trans (hru1 r hne.2.2.2.2.2.1)))))))))))))))
  have hx21_u16 : u16.getReg .x21 = BitVec.ofNat 64 bBlockPtr :=
    (hru16 .x21 (by decide)).trans ((hru15 .x21 (by decide)).trans ((hru14 .x21 (by decide)).trans
      ((hru13 .x21 (by decide)).trans ((hru12 .x21 (by decide)).trans ((hru11 .x21 (by decide)).trans
        ((hru10 .x21 (by decide)).trans hx21_u9))))))
  have hcell_u16 : ∀ r (hr : r < q), ∀ c (hc : c < n),
      Digit32CellValid u16 (basisEntryPtr basisBase (pos + r) c) 19 ∧
      cellIntVal u16 (basisEntryPtr basisBase (pos + r) c) = (st0.b.row ⟨pos + r, by omega⟩)[c]'hc := fun r hr c hc => by
    rw [basisEntryPtr_eq_basisCellPtr]
    obtain ⟨hv, hci, _⟩ := digit32CellValid_of_realizes_basis (realizes_of_memory hreal hmu16_276) (r := pos + r) (c := c) (by omega) (by omega)
      (by omega)
    exact ⟨hv, hci.trans (hview.basis ⟨pos + r, by omega⟩ (⟨c, hc⟩ : Fin n))⟩
  obtain ⟨s292, rUnpk, hp292, hcs292, hm292_unpk, hunpk_vals⟩ :=
    w14UnpackBlockRows_spec hslLib.slUnpack hslUnpkR hbBlock_ok (hbuf_ca CA_REGSAVE_OFF 9 (by decide) (by decide) true)
      (fun r hr c hc => ⟨(hbasis_buf r hr c hc).1, (hbasis_buf r hr c hc).2.toRead⟩)
      (fun r hr c hc => (hcell_u16 r hr c hc).1)
      (fun r hr c hc => by
        refine ⟨(hcell_u16 r hr c hc).1.hlen_le.trans (by decide), ?_, ?_⟩
        · rw [(hcell_u16 r hr c hc).2]; have h1 := hpre_entry r hr c hc; have h2 : (2 : Int) ^ 516 ≤ (2 : Int) ^ (64 * 10 - 1) := (by decide); exact (abs_lt.mp (lt_of_lt_of_le h1 h2)).1.le
        · rw [(hcell_u16 r hr c hc).2]; have h1 := hpre_entry r hr c hc; have h2 : (2 : Int) ^ 516 ≤ (2 : Int) ^ (64 * 10 - 1) := (by decide); exact (abs_lt.mp (lt_of_lt_of_le h1 h2)).2)
      (Or.inr (by unfold bBlockPtr caPtr CA_REGSAVE_OFF CA_B_BLOCK_OFF; omega))
      (fun r hr c hc => Or.inr (le_trans (hbasis_lt_ca r hr c hc) (by unfold bBlockPtr caPtr CA_B_BLOCK_OFF; omega)))
      (fun r hr c hc => Or.inr (le_trans (hbasis_lt_ca r hr c hc) (by unfold caPtr CA_REGSAVE_OFF; omega)))
      hposq hn (by decide) (by decide)
      (by unfold w14EntryBase LBL_w6_entry w14OffUnpackRows; omega) (pcAt_aligned4 _)
      hu16 (by simpa only [Nat.add_assoc, base] using hx1_16)
      (by rw [hru16 .x10 (by decide), hru15 .x10 (by decide), hru14 .x10 (by decide), hru13 .x10 (by decide), hru12 .x10 (by decide), hru11 .x10 (by decide), hx10_10, hx21_u9])
      (by rw [hru16 .x11 (by decide), hru15 .x11 (by decide), hru14 .x11 (by decide), hx11_13,
              hru12 .x27 (by decide), hru11 .x27 (by decide), hru10 .x27 (by decide), hru9 .x27 (by decide),
              hru8 .x27 (by decide), hru7 .x27 (by decide), hru6 .x27 (by decide), hru5 .x27 (by decide),
              hru4 .x27 (by decide), hru3 .x27 (by decide), hru2 .x27 (by decide), hru1 .x27 (by decide), hx27,
              hx5_12, hx5_11, svp_const_basisOff, bv64_add]; exact congrArg (BitVec.ofNat 64) (Nat.add_assoc _ _ _).symm)
      (by rw [hru16 .x12 (by decide), hru15 .x12 (by decide), hru14 .x12 (by decide), hru13 .x12 (by decide), hru12 .x12 (by decide),
              hru11 .x12 (by decide), hru10 .x12 (by decide), hru9 .x12 (by decide), hru8 .x12 (by decide), hru7 .x12 (by decide),
              hru6 .x12 (by decide), hru5 .x12 (by decide), hru4 .x12 (by decide), hx12_u3])
      (by rw [hru16 .x13 (by decide), hru15 .x13 (by decide), hx13_14,
              hru13 .x18 (by decide), hru12 .x18 (by decide), hru11 .x18 (by decide), hru10 .x18 (by decide), hru9 .x18 (by decide),
              hru8 .x18 (by decide), hru7 .x18 (by decide), hru6 .x18 (by decide), hru5 .x18 (by decide), hru4 .x18 (by decide),
              hru3 .x18 (by decide), hru2 .x18 (by decide), hru1 .x18 (by decide), hx18])
      (by rw [hru16 .x14 (by decide), hru15 .x14 (by decide), hru14 .x14 (by decide), hru13 .x14 (by decide), hru12 .x14 (by decide),
              hru11 .x14 (by decide), hru10 .x14 (by decide), hru9 .x14 (by decide), hru8 .x14 (by decide), hru7 .x14 (by decide),
              hru6 .x14 (by decide), hru5 .x14 (by decide), hru4 .x14 (by decide), hx14_u3])
      (by rw [hru16 .x15 (by decide), hru15 .x15 (by decide), hru14 .x15 (by decide), hru13 .x15 (by decide), hru12 .x15 (by decide),
              hru11 .x15 (by decide), hru10 .x15 (by decide), hru9 .x15 (by decide), hru8 .x15 (by decide), hru7 .x15 (by decide),
              hru6 .x15 (by decide), hru5 .x15 (by decide), hru4 .x15 (by decide), hx15_u3])
      (by rw [hru16 .x16 (by decide), hx16_15, hru14 .x24 (by decide), hru13 .x24 (by decide), hru12 .x24 (by decide),
              hru11 .x24 (by decide), hru10 .x24 (by decide), hru9 .x24 (by decide), hru8 .x24 (by decide), hru7 .x24 (by decide),
              hru6 .x24 (by decide), hru5 .x24 (by decide), hru4 .x24 (by decide), hru3 .x24 (by decide), hru2 .x24 (by decide),
              hru1 .x24 (by decide), hx24, (show signExtend12 (768 : BitVec 12) = BitVec.ofNat 64 768 from signExtend12_ofNat_lt (by decide)), bv64_add]; unfold caPtr CA_REGSAVE_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega)
  have hm292_ca : MemOnlyIn s276 s292 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) :=
    (MemOnlyIn.of_mem_eq hmu16_276 _ _).trans (fun addr ha hdisj => hm292_unpk.rdW_eq ha (fun hm => by
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [bBlockPtr, caPtr, CA_B_BLOCK_OFF, COMP_ARENA_BYTES] at h1 h2 hdisj; omega
      · simp only [caPtr, CA_REGSAVE_OFF, COMP_ARENA_BYTES] at h1 h2 hdisj; omega))
  have hkeep292 : ∀ r, r = .x18 ∨ r = .x21 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s292.getReg r = u16.getReg r := fun r hr =>
    hcs292 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> (right; simp [IsCalleeSaved]))
  have hy292 : readVecS s292 (caPtr heap1 CA_Y_PAD_OFF) 4 q = y_pad := by
    funext r; unfold readVecS
    have hy := congrFun hypad_mem r; unfold readVecS at hy
    refine (getS_congr_ptr fun l hl => ?_).trans hy
    have hrq : r.val < q := r.isLt
    have hl4 : l < 4 := hl
    have hlt64 : caPtr heap1 CA_Y_PAD_OFF + 8 * 4 * r.val + 8 * l < 2 ^ 64 := by
      have h : caPtr heap1 CA_Y_PAD_OFF + (8 * 4 * r.val + 8 * l) < 2 ^ 64 :=
        w14B_caPtr_lt64 hw hkp hp (off := CA_Y_PAD_OFF) (x := 8 * 4 * r.val + 8 * l) (by unfold CA_Y_PAD_OFF COMP_ARENA_BYTES; omega)
      omega
    exact (hm292_unpk.rdW_eq hlt64 (fun hm => by
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [bBlockPtr, caPtr, CA_B_BLOCK_OFF, CA_Y_PAD_OFF] at h1 h2 hlt64 ⊢; omega
      · simp only [caPtr, CA_REGSAVE_OFF, CA_Y_PAD_OFF] at h1 h2 hlt64 ⊢; omega)).trans (by unfold rdW MachineState.getMem; rw [hmu16_276])
  have hb292 : ∀ r (hr : r < q), ∀ c (hc : c < n),
      getS s292 (bBlockPtr + 8 * ((r * n + c) * 10)) 10 = (st0.b.row ⟨pos + r, by omega⟩)[c]'hc := fun r hr c hc =>
    (hunpk_vals r hr c hc).trans (hcell_u16 r hr c hc).2
  have r_pre_unpk : GuardedRuns regs1 (w6Image cfg1) s276 u16 16 18 :=
    (((((((((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12).thenDo ru13).thenDo ru14).thenDo ru15).thenDo ru16)
  have hUb : 28 + q * (5 + n * (14 + digit32UnpackCyc 10)) ≤ 28 + q * (4 + n * (15 + digit32UnpackCyc 10)) := by
    have := w14B_s5t_budget_ineq q n (14 + digit32UnpackCyc 10) (by omega)
    rw [show 14 + digit32UnpackCyc 10 + 1 = 15 + digit32UnpackCyc 10 by omega] at this; omega
  have hUc := w14B_s5t_q5 q n (15 + digit32UnpackCyc 10)
  exact ⟨s292, ((GuardedRunsLe.of_exact r_pre_unpk).thenDo rUnpk).mono (by omega) (by omega), hp292,
    (hkeep292 .x18 (by simp)).trans ((hkeep_u16 .x18 (by simp)).trans hx18),
    (hkeep292 .x21 (by simp)).trans hx21_u16,
    (hkeep292 .x24 (by simp)).trans ((hkeep_u16 .x24 (by simp)).trans hx24),
    (hkeep292 .x26 (by simp)).trans ((hkeep_u16 .x26 (by simp)).trans hx26),
    (hkeep292 .x27 (by simp)).trans ((hkeep_u16 .x27 (by simp)).trans hx27),
    hm292_ca, hy292, hb292⟩

private theorem svpB_s5a2_euclid_at {maxDim S a b p k n pos q : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {s276 s292 : State} {y_pad : Fin q → ℤ}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hq2 : 2 ≤ q) (hq47 : q ≤ 47) (hposq : pos + q ≤ n)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (hp292 : s292.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 292))
    (hx18_292 : s292.getReg .x18 = BitVec.ofNat 64 q)
    (hx21_292 : s292.getReg .x21 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) CA_B_BLOCK_OFF + 8 * (pos * n * 10)))
    (hx24_292 : s292.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0))
    (hx26_292 : s292.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27_292 : s292.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hctrlN : rdW s276 (w6Heap cfg1 p k a b + W6_BASE_OFF + 48) = BitVec.ofNat 64 n)
    (hctrlA : rdW s276 (w6Heap cfg1 p k a b + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos)
    (hm292_ca : MemOnlyIn s276 s292 (caPtr (w6Heap cfg1 p k a b) 0) (caPtr (w6Heap cfg1 p k a b) COMP_ARENA_BYTES))
    (hbdry : TargetBounds.Boundary st0)
    (hpre_entry : ∀ r (hr : r < q), ∀ c (hc : c < n), |(st0.b.row ⟨pos + r, by omega⟩)[c]'hc| < (2 : Int) ^ 516)
    (hy292 : readVecS s292 (caPtr (w6Heap cfg1 p k a b) CA_Y_PAD_OFF) 4 q = y_pad)
    (hb292 : ∀ r (hr : r < q), ∀ c (hc : c < n),
      getS s292 ((caPtr (w6Heap cfg1 p k a b) CA_B_BLOCK_OFF + 8 * (pos * n * 10)) + 8 * ((r * n + c) * 10)) 10 =
        (st0.b.row ⟨pos + r, by omega⟩)[c]'hc)
    (hypad_nz : ∃ r : Fin q, y_pad r ≠ 0)
    (hypad_umax : uMax y_pad < 2 ^ 13) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let bBlockPtr : Nat := caPtr heap1 CA_B_BLOCK_OFF + 8 * (pos * n * 10)
    ∃ (s317 : State) (W : IntMat q),
      GuardedRunsLe regs1 (w6Image cfg1) s292 s317
        (25 + dualEuclidCyc (w14EuclidCfg n pos q) 13)
        (25 + dualEuclidCyc (w14EuclidCfg n pos q) 13) ∧
      s317.pc = pcAt (base + 317) ∧
      s317.getReg .x18 = BitVec.ofNat 64 q ∧
      s317.getReg .x21 = BitVec.ofNat 64 bBlockPtr ∧
      s317.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s317.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s317.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      MemOnlyIn s276 s317 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) ∧
      |W.det| = 1 ∧
      W *ᵥ y_pad = (fun r : Fin q => if r.val = q - 1 then ((vecGcd y_pad : ℕ) : ℤ) else 0) ∧
      (∀ r : Fin q, ∑ t : Fin q, (W r t).natAbs ≤ 2 * uMax y_pad) ∧
      (∀ r (hr : r < q), ∀ c (hc : c < n),
        getS s317 (bBlockPtr + 8 * ((r * n + c) * 10)) 10 =
          ((Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b).row ⟨pos + r, by omega⟩)[c]'hc) := by
  intro heap1 regs1 base bBlockPtr
  have hsb : CellLayout64.scratchBytes = 297132359760 := (by decide)
  have htotS := w14TotalScratchBytes_val
  have hexb : W6_EXTRA_BYTES = 621240 := by decide
  have hMQ : W14_MAX_Q = 180 := rfl
  have hLY : W14_L_Y = 4 := rfl
  have hLB : W14_L_B = 10 := rfl
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hqQ : q ≤ W14_MAX_Q := by unfold W14_MAX_Q; omega
  have hf1 : ∀ idx (h1 : 217 ≤ idx) (h2 : idx < 330) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some (svpB_p1_instr (idx - 217)) :=
    fun idx h1 h2 _ hpu => svpB_fetch_p1 hslSvp h1 h2 hpu
  have hfa1 : ∀ idx (h1 : 217 ≤ idx) (h2 : idx < 330),
      fetchAt (w6Image cfg1) (pcAt (base + idx)) = some (svpB_p1_instr (idx - 217)) :=
    fun idx h1 h2 => svpB_fetch_p1 hslSvp h1 h2 (u := { s292 with pc := pcAt (base + idx) }) rfl
  have hbuf_ca : ∀ off words (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) words w := fun off words hal hle w => by
    rw [hregs_eq, hheap_eq]; exact w14_arena_bufOk hscr_le hal hle (by rw [← hheap_eq]; exact hsp_lt)
  have hprod : pos * n * 10 + q * n * 10 ≤ 10485760 := by
    have h1 : (pos + q) * n ≤ 1024 * 1024 := Nat.mul_le_mul (le_trans hposq hn) hn
    have h2 : pos * n * 10 + q * n * 10 = ((pos + q) * n) * 10 := by ring
    omega
  have hnn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hn hn
  have hposn_le : (pos + q) * n ≤ n * n := Nat.mul_le_mul_right n hposq
  have hbBlock_ok : BufOk regs1 (w6Image cfg1) bBlockPtr (q * n * 10) true := by
    have hsub := (hbuf_ca CA_B_BLOCK_OFF (n * n * 10) (by decide)
      (by unfold CA_B_BLOCK_OFF COMP_ARENA_BYTES; omega) true).sub (off := pos * n * 10) (n := q * n * 10) (by have e : pos * n * 10 + q * n * 10 = (pos + q) * n * 10 := (by ring); omega)
    exact hsub
  -- Step 5b (`292..316`): fill `ca_desc_eu[0..9]` and call `dualEuclid_spec` (`Bu = 12`)!
  have heu_buf := hbuf_ca CA_DESC_EU_OFF 10 (by decide) (by decide) true
  obtain ⟨e1, re1, he1, hme1, hx10_e1, hre1⟩ := step_addi_ex (regions := regs1) (hf1 292 (by decide) (by decide) s292 hp292) hp292 (by decide)
  have hx10_eu : e1.getReg .x10 = BitVec.ofNat 64 (caPtr heap1 CA_DESC_EU_OFF) := by
    rw [hx10_e1, hx24_292, (show signExtend12 (640 : BitVec 12) = BitVec.ofNat 64 640 from signExtend12_ofNat_lt (by decide)), bv64_add]
    unfold caPtr CA_DESC_EU_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega
  have hlt64_ctrl : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    simp only [heap1, w6Heap, w14TotalScratchBytes, W6_BASE2_OFF, HEAP2_OFF, COMP_ARENA_BYTES, CA_BASE_OFF, W6_BASE_OFF] at hsp_lt ⊢
    rw [hw.hoff0, Nat.add_zero]; omega
  obtain ⟨e2, re2, he2, hme2, hx5_e2, hre2⟩ := step_ld_buf_ex (regions := regs1) (hf1 293 (by decide) (by decide) e1 (by simpa only [Nat.add_assoc, base] using he1))
    (by simpa only [Nat.add_assoc, base] using he1) (w14_ctrl_buf hw hkp hp 48 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hre1 .x26 (by decide), hx26_292, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨e3, re3, he3, hw_eu0, hfr_eu0, hre3⟩ := step_sd_buf_ex (regions := regs1) (hf1 294 (by decide) (by decide) e2 (by simpa only [Nat.add_assoc, base] using he2))
    (by simpa only [Nat.add_assoc, base] using he2) heu_buf (i := 0) (by decide) (by rw [hre2 .x10 (by decide), hx10_eu, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨e4, re4, he4, hme4, hx5_e4, hre4⟩ := step_ld_buf_ex (regions := regs1) (hf1 295 (by decide) (by decide) e3 (by simpa only [Nat.add_assoc, base] using he3))
    (by simpa only [Nat.add_assoc, base] using he3) (w14_ctrl_buf hw hkp hp 320 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hre3 .x26, hre2 .x26 (by decide), hre1 .x26 (by decide), hx26_292, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨e5, re5, he5, hw_eu1, hfr_eu1, hre5⟩ := step_sd_buf_ex (regions := regs1) (hf1 296 (by decide) (by decide) e4 (by simpa only [Nat.add_assoc, base] using he4))
    (by simpa only [Nat.add_assoc, base] using he4) heu_buf (i := 1) (by decide) (by rw [hre4 .x10 (by decide), hre3 .x10, hre2 .x10 (by decide), hx10_eu]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨e6, re6, he6, hw_eu2, hfr_eu2, hre6⟩ := step_sd_buf_ex (regions := regs1) (hf1 297 (by decide) (by decide) e5 (by simpa only [Nat.add_assoc, base] using he5))
    (by simpa only [Nat.add_assoc, base] using he5) heu_buf (i := 2) (by decide) (by rw [hre5 .x10, hre4 .x10 (by decide), hre3 .x10, hre2 .x10 (by decide), hx10_eu]; exact bv64_add_sext12_nat (by decide))
  have hx10_e6 : e6.getReg .x10 = BitVec.ofNat 64 (caPtr heap1 CA_DESC_EU_OFF) :=
    (hre6 .x10).trans ((hre5 .x10).trans ((hre4 .x10 (by decide)).trans ((hre3 .x10).trans ((hre2 .x10 (by decide)).trans hx10_eu))))
  obtain ⟨e8, re68, he8, hw_eu3, hfr_eu3, hre68⟩ := step_li_sd_ex (hf1 298 (by decide) (by decide) e6 (by simpa only [Nat.add_assoc, base] using he6))
    (hfa1 299 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using he6) (by decide) (by decide) heu_buf (idx := 3) (by decide) rfl (by decide) (by decide) hx10_e6
  obtain ⟨e10, re810, he10, hw_eu4, hfr_eu4, hre810⟩ := step_li_sd_ex (hf1 300 (by decide) (by decide) e8 (by simpa only [Nat.add_assoc, base] using he8))
    (hfa1 301 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using he8) (by decide) (by decide) heu_buf (idx := 4) (by decide) rfl (by decide) (by decide) ((hre68 .x10 (by decide)).trans hx10_e6)
  obtain ⟨e12, re1012, he12, hw_eu5, hfr_eu5, hre1012⟩ := step_li_sd_ex (hf1 302 (by decide) (by decide) e10 (by simpa only [Nat.add_assoc, base] using he10))
    (hfa1 303 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using he10) (by decide) (by decide) heu_buf (idx := 5) (by decide) rfl (by decide) (by decide) ((hre810 .x10 (by decide)).trans ((hre68 .x10 (by decide)).trans hx10_e6))
  have he12_keep : ∀ r, r = .x18 ∨ r = .x21 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → e12.getReg r = s292.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hre1012 r hne.1).trans ((hre810 r hne.1).trans ((hre68 r hne.1).trans ((hre6 r).trans ((hre5 r).trans ((hre4 r hne.1).trans ((hre3 r).trans ((hre2 r hne.1).trans (hre1 r hne.2))))))))
  have hx10_e12 : e12.getReg .x10 = BitVec.ofNat 64 (caPtr heap1 CA_DESC_EU_OFF) :=
    (hre1012 .x10 (by decide)).trans ((hre810 .x10 (by decide)).trans ((hre68 .x10 (by decide)).trans hx10_e6))
  obtain ⟨e15, re1215, he15, hw_eu6, hfr_eu6, hre1215⟩ := step_lui_add_sd_ex (hf1 304 (by decide) (by decide) e12 (by simpa only [Nat.add_assoc, base] using he12))
    (hfa1 305 (by decide) (by decide)) (hfa1 306 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using he12)
    (by decide) (by decide) (by decide) (by decide) (by decide) heu_buf (idx := 6) (by decide) rfl (by decide) (by decide)
    ((he12_keep .x24 (by simp)).trans hx24_292) hx10_e12
  obtain ⟨e18, re1518, he18, hw_eu7, hfr_eu7, hre1518⟩ := step_lui_add_sd_ex (hf1 307 (by decide) (by decide) e15 (by simpa only [Nat.add_assoc, base] using he15))
    (hfa1 308 (by decide) (by decide)) (hfa1 309 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using he15)
    (by decide) (by decide) (by decide) (by decide) (by decide) heu_buf (idx := 7) (by decide) rfl (by decide) (by decide)
    ((hre1215 .x24 (by decide) (by decide)).trans ((he12_keep .x24 (by simp)).trans hx24_292))
    ((hre1215 .x10 (by decide) (by decide)).trans hx10_e12)
  obtain ⟨e21, re1821, he21, hw_eu8, hfr_eu8, hre1821⟩ := step_lui_add_sd_ex (hf1 310 (by decide) (by decide) e18 (by simpa only [Nat.add_assoc, base] using he18))
    (hfa1 311 (by decide) (by decide)) (hfa1 312 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using he18)
    (by decide) (by decide) (by decide) (by decide) (by decide) heu_buf (idx := 8) (by decide) rfl (by decide) (by decide)
    ((hre1518 .x24 (by decide) (by decide)).trans ((hre1215 .x24 (by decide) (by decide)).trans ((he12_keep .x24 (by simp)).trans hx24_292)))
    ((hre1518 .x10 (by decide) (by decide)).trans ((hre1215 .x10 (by decide) (by decide)).trans hx10_e12))
  obtain ⟨e24, re2124, he24, hw_eu9, hfr_eu9, hre2124⟩ := step_lui_add_sd_ex (hf1 313 (by decide) (by decide) e21 (by simpa only [Nat.add_assoc, base] using he21))
    (hfa1 314 (by decide) (by decide)) (hfa1 315 (by decide) (by decide)) (by simpa only [Nat.add_assoc, base] using he21)
    (by decide) (by decide) (by decide) (by decide) (by decide) heu_buf (idx := 9) (by decide) rfl (by decide) (by decide)
    ((hre1821 .x24 (by decide) (by decide)).trans ((hre1518 .x24 (by decide) (by decide)).trans ((hre1215 .x24 (by decide) (by decide)).trans ((he12_keep .x24 (by simp)).trans hx24_292))))
    ((hre1821 .x10 (by decide) (by decide)).trans ((hre1518 .x10 (by decide) (by decide)).trans ((hre1215 .x10 (by decide) (by decide)).trans hx10_e12)))
  have hjl316 : pcAt (base + 316) + signExtend21 (relJalOff 3349 2365) = pcAt (w14EntryBase cfg1 + w14OffEuclid) := by
    rw [show base + 316 = w14EntryBase cfg1 + 3349 by unfold base w14OffDualSvp; omega,
        show w14EntryBase cfg1 + w14OffEuclid = w14EntryBase cfg1 + 2365 by unfold w14OffEuclid; omega]
    exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨e25, re24, he25, hme25, hx1_e25, hre24⟩ := step_jal_ex (regions := regs1) (hf1 316 (by decide) (by decide) e24 (by simpa only [Nat.add_assoc, base] using he24)) (by simpa only [Nat.add_assoc, base] using he24) hjl316 (by decide)
  have hme25_292 : MemOnlyIn s292 e25 (caPtr heap1 CA_DESC_EU_OFF) (caPtr heap1 (CA_DESC_EU_OFF + 80)) := fun addr ha hdisj => by
    have hne : ∀ i < 10, addr ≠ caPtr heap1 CA_DESC_EU_OFF + 8 * i := fun i hi => by unfold caPtr at *; omega
    exact (svpB_rdW_mem hme25 addr).trans ((hfr_eu9 addr ha (hne 9 (by decide))).trans
      ((hfr_eu8 addr ha (hne 8 (by decide))).trans ((hfr_eu7 addr ha (hne 7 (by decide))).trans
      ((hfr_eu6 addr ha (hne 6 (by decide))).trans ((hfr_eu5 addr ha (hne 5 (by decide))).trans
      ((hfr_eu4 addr ha (hne 4 (by decide))).trans ((hfr_eu3 addr ha (hne 3 (by decide))).trans
      ((hfr_eu2 addr ha (hne 2 (by decide))).trans ((hfr_eu1 addr ha (hne 1 (by decide))).trans
      ((svpB_rdW_mem hme4 addr).trans ((hfr_eu0 addr ha (hne 0 (by decide))).trans
      (svpB_rdW_mem (hme2.trans hme1) addr))))))))))))
  have hlt64_eu : ∀ i < 10, caPtr heap1 CA_DESC_EU_OFF + 8 * i < 2 ^ 64 := fun i hi =>
    w14B_caPtr_lt64 hw hkp hp (by unfold CA_DESC_EU_OFF COMP_ARENA_BYTES; omega)
  let cEu := w14EuclidCfg n pos q
  let mEu := w14EuclidMem heap1
  have heu_desc : EuclidMem.DescMatches e25 cEu mEu := by
    have hr := svpB_eu_rd10 hlt64_eu hme25 hme4 hfr_eu9 hfr_eu8 hfr_eu7 hfr_eu6 hfr_eu5 hfr_eu4 hfr_eu3 hfr_eu2 hfr_eu1
    have h0val : rdW e3 (caPtr heap1 CA_DESC_EU_OFF + 8 * 0) = BitVec.ofNat 64 n := by
      rw [hw_eu0, hx5_e2, Nat.mul_zero, Nat.add_zero, svpB_rdW_mem hme1,
          hm292_ca _ (hlt64_ctrl 48 (by decide)) (by left; unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega), hctrlN]
    have h1val : rdW e5 (caPtr heap1 CA_DESC_EU_OFF + 8 * 1) = BitVec.ofNat 64 pos := by
      rw [hw_eu1, hx5_e4, Nat.mul_zero, Nat.add_zero,
          hfr_eu0 _ (hlt64_ctrl 320 (by decide)) (by unfold caPtr CA_DESC_EU_OFF CA_BASE_OFF W6_BASE_OFF; omega),
          svpB_rdW_mem (hme2.trans hme1),
          hm292_ca _ (hlt64_ctrl 320 (by decide)) (by left; unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega), hctrlA]
    have h2val : rdW e6 (caPtr heap1 CA_DESC_EU_OFF + 8 * 2) = BitVec.ofNat 64 q :=
      hw_eu2.trans ((hre5 .x18).trans ((hre4 .x18 (by decide)).trans ((hre3 .x18).trans
        ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans
          hx18_292)))))
    dsimp only [EuclidMem.DescMatches, cEu, mEu, w14EuclidCfg, w14EuclidMem, EuclidCfg.L_m, W14_L_B, W14_L_Y]
    refine ⟨hr.1.trans h0val, hr.2.1.trans h1val, hr.2.2.1.trans h2val,
      hr.2.2.2.1.trans hw_eu3, hr.2.2.2.2.1.trans hw_eu4, hr.2.2.2.2.2.1.trans hw_eu5,
      hr.2.2.2.2.2.2.1.trans (hw_eu6.trans (congrArg (BitVec.ofNat 64) (by dsimp only; unfold caPtr CA_B_BLOCK_OFF; omega))),
      hr.2.2.2.2.2.2.2.1.trans (hw_eu7.trans (congrArg (BitVec.ofNat 64) (by dsimp only; unfold caPtr CA_Y_PAD_OFF; omega))),
      hr.2.2.2.2.2.2.2.2.1.trans (hw_eu8.trans (congrArg (BitVec.ofNat 64) (by dsimp only; unfold caPtr CA_U_WORK_OFF; omega))),
      hr.2.2.2.2.2.2.2.2.2.trans (hw_eu9.trans (congrArg (BitVec.ofNat 64) (by dsimp only; unfold caPtr CA_COMP_SCR_OFF; omega)))⟩
  have heu_val := w14EuclidCfg_valid (by omega) hn (by omega) hposq
  have heu_ok : mEu.Ok regs1 (w6Image cfg1) cEu := by
    have hmEu : mEu = w14EuclidMem (riscvDimensionOutputBase p k + outputBytes p k a b) := by
      show w14EuclidMem heap1 = _; rw [hheap_eq]
    rw [hregs_eq, hmEu]; exact w14EuclidMem_ok (pos := pos) hscr_le (by rw [← hheap_eq]; exact hsp_lt) hn hqQ
  have he25_z : readZBlock e25 cEu mEu = y_pad := by
    funext r; unfold readZBlock EuclidMem.zElemPtr cEu mEu w14EuclidCfg w14EuclidMem W14_L_Y
    have hy := congrFun hy292 r; unfold readVecS at hy
    rw [show caPtr heap1 CA_Y_PAD_OFF + 8 * r.val * 4 = caPtr heap1 CA_Y_PAD_OFF + 8 * 4 * r.val by ring]
    refine (getS_congr_ptr fun l hl => ?_).trans hy
    have hrq : r.val < q := r.isLt
    have hl4 : l < 4 := hl
    have hlt64 : caPtr heap1 CA_Y_PAD_OFF + 8 * 4 * r.val + 8 * l < 2 ^ 64 := by
      have h : caPtr heap1 CA_Y_PAD_OFF + (8 * 4 * r.val + 8 * l) < 2 ^ 64 :=
        w14B_caPtr_lt64 hw hkp hp (off := CA_Y_PAD_OFF) (x := 8 * 4 * r.val + 8 * l) (by unfold CA_Y_PAD_OFF COMP_ARENA_BYTES; omega)
      omega
    exact hme25_292 _ hlt64 (by right; unfold caPtr CA_DESC_EU_OFF CA_Y_PAD_OFF; omega)
  have he25_b : ∀ r : Fin q, ∀ c : Fin n,
      readBasisMat e25 cEu mEu ⟨pos + r.val, by have := r.isLt; have h1 : cEu.n = n := rfl; omega⟩ c = (st0.b.row ⟨pos + r.val, by have := r.isLt; omega⟩)[c.val]'c.isLt := fun r c => by
    unfold readBasisMat EuclidMem.bEntryPtr cEu mEu w14EuclidCfg w14EuclidMem W14_L_B
    have hu := hb292 r.val r.isLt c.val c.isLt
    have haddr : caPtr heap1 CA_B_BLOCK_OFF + 8 * ((pos + r.val) * n + c.val) * 10 =
        bBlockPtr + 8 * ((r.val * n + c.val) * 10) := by unfold bBlockPtr; ring
    dsimp only
    rw [haddr]
    refine (getS_congr_ptr fun l hl => hme25_292 _ (by
      have := hbBlock_ok.lt_pow64
      have hl10 : l < 10 := hl
      have : (r.val * n + c.val) * 10 + l < q * n * 10 := by
        have h1 := Nat.mul_le_mul_right n (show r.val + 1 ≤ q from r.isLt)
        have h2 : (r.val + 1) * n = r.val * n + n := by ring
        have := c.isLt; omega
      omega) (by right; unfold bBlockPtr caPtr CA_DESC_EU_OFF CA_B_BLOCK_OFF; omega)).trans hu
  have hblkmax_e25 : blockMax (readBasisMat e25 cEu mEu) pos q hposq < 2 ^ 516 := by
    unfold blockMax; refine Finset.sup_lt_iff (Nat.pow_pos (by decide)) |>.mpr fun r _ => ?_
    unfold rowMax; refine Finset.sup_lt_iff (Nat.pow_pos (by decide)) |>.mpr fun c _ => ?_
    rw [he25_b r c]
    have h := hpre_entry r.val r.isLt c.val c.isLt
    exact_mod_cast (Int.natCast_natAbs _ ▸ h)
  have hu_pos : 1 ≤ uMax y_pad := by
    obtain ⟨r, hr⟩ := hypad_nz
    have h1 := natAbs_le_uMax y_pad r; omega
  have hmax_eq : max (2 * uMax y_pad) 1 = 2 * uMax y_pad := Nat.max_eq_left (by omega)
  obtain ⟨s317, W, rEu, hp317, hcs317, hm317_eu, hW_det, hB_eu, hWy_eu, _, hWl1, _⟩ :=
    dualEuclid_spec (Bu := 13) hslEucl heu_val heu_ok heu_desc
      (by unfold w14EntryBase LBL_w6_entry w14OffEuclid; omega)
      he25 (by simpa only [Nat.add_assoc, base] using hx1_e25) (pcAt_aligned4 _)
      (by rw [hre24 .x10 (by decide), hre2124 .x10 (by decide) (by decide), hre1821 .x10 (by decide) (by decide),
              hre1518 .x10 (by decide) (by decide), hre1215 .x10 (by decide) (by decide), hx10_e12]; rfl)
      (by rw [he25_z]; exact hypad_umax)
      (by rw [he25_z]; exact lt_trans hypad_umax (by dsimp only [cEu, w14EuclidCfg, W14_L_Y]; decide))
      (by rw [he25_z]; erw [hmax_eq]; dsimp only [cEu, w14EuclidCfg, W14_L_B]
          have h1 : 2 * uMax y_pad < 2 ^ 14 := by omega
          have h2 := Nat.mul_lt_mul'' h1 hblkmax_e25
          exact lt_trans h2 (by decide))
  rw [he25_z] at hWy_eu hWl1
  erw [hmax_eq] at hWl1
  -- Pure math on the REAL host basis `bFinal := matApply (embedBlock pos q hposq W) st0.b`!
  let U_full : IntMat n := embedBlock pos q hposq W
  let B_host0 : IntMat n := Matrix.of fun i j => (st0.b.row i)[j.val]'j.isLt
  let B_host' : IntMat n := U_full * B_host0
  let bFinal : Hex.Matrix Int n n := Submission.W6.EuclidMath.matApply U_full st0.b
  have hUfull_det : U_full.det = 1 ∨ U_full.det = -1 :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).1
  have hbFinal_entry : ∀ i j : Fin n, (bFinal.row i)[j.val]'j.isLt = B_host' i j :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.1
  have hbFinal_s317 : ∀ r (hr : r < q), ∀ c (hc : c < n),
      getS s317 (bBlockPtr + 8 * ((r * n + c) * 10)) 10 = (bFinal.row ⟨pos + r, by omega⟩)[c]'hc := fun r hr c hc => by
    have haddr : bBlockPtr + 8 * ((r * n + c) * 10) = mEu.bEntryPtr cEu (pos + r) c := by
      unfold bBlockPtr EuclidMem.bEntryPtr mEu cEu w14EuclidMem w14EuclidCfg W14_L_B; ring
    rw [haddr, show getS s317 (mEu.bEntryPtr cEu (pos + r) c) 10 = readBasisMat s317 cEu mEu ⟨pos + r, by have : cEu.n = n := rfl; omega⟩ ⟨c, hc⟩ from rfl]
    rw [hB_eu]
    refine Eq.trans ?_ (hbFinal_entry ⟨pos + r, by omega⟩ ⟨c, hc⟩).symm
    exact (embedBlock_mul_row_in pos q hposq W (readBasisMat e25 cEu mEu) ⟨r, hr⟩ ⟨c, hc⟩).trans
      ((Finset.sum_congr rfl fun t _ => congrArg (W ⟨r, hr⟩ t * ·) (he25_b t ⟨c, hc⟩)).trans
        (embedBlock_mul_row_in pos q hposq W B_host0 ⟨r, hr⟩ ⟨c, hc⟩).symm)
  have hbFinal_ind : bFinal.independent :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.1
  have hbFinal_lat : ∀ v, Hex.Matrix.memLattice bFinal v ↔ Hex.Matrix.memLattice st0.b v :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.2.1
  have hbFinal_outer : ∀ i : Fin n, (i.val < pos ∨ pos + q ≤ i.val) → bFinal.row i = st0.b.row i :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.2.2.1
  have hbFinal_det_outer : ∀ j (hj : j ≤ n), (j ≤ pos ∨ pos + q ≤ j) →
      Hex.GramSchmidt.Int.gramDet bFinal j hj = Hex.GramSchmidt.Int.gramDet st0.b j hj :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.2.2.2.1
  have hbFinal_span : ∀ bound (hb1 : pos + q ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b bFinal pos (bound - pos) (by omega) :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.2.2.2.2
  -- Step 5c (`317..326`): call `w14PackBlockRows_spec` + `realizes_of_pack_basis_rows`!
  have hkeep317 : ∀ r, r = .x18 ∨ r = .x21 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s317.getReg r = s292.getReg r := fun r hr => by
    have hcs : IsFullCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> (right; simp [IsCalleeSaved])
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hcs317 r hcs).trans ((hre24 r hne.1).trans ((hre2124 r hne.2.2 hne.2.1).trans ((hre1821 r hne.2.2 hne.2.1).trans
      ((hre1518 r hne.2.2 hne.2.1).trans ((hre1215 r hne.2.2 hne.2.1).trans (he12_keep r hr))))))
  have hm317_ca : MemOnlyIn s276 s317 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) :=
    (hm292_ca.trans (hme25_292.mono (by unfold caPtr CA_DESC_EU_OFF; omega) (by unfold caPtr CA_DESC_EU_OFF COMP_ARENA_BYTES; omega))).trans
      (fun addr ha hdisj => hm317_eu.rdW_eq ha (fun hm => by
        have hscr : cEu.scratchWords = 85 := by
          unfold cEu w14EuclidCfg EuclidCfg.scratchWords EuclidCfg.L_m W14_L_B W14_L_Y; dsimp only; decide
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [mEu, cEu, w14EuclidMem, w14EuclidCfg, EuclidCfg.rowBytes, W14_L_B] at h1 h2
          simp only [Compressor.Adapters.EuclidMem.bBlockPtr, EuclidCfg.rowBytes] at h1 h2
          have e1 : q * (8 * n * 10) = 80 * (q * n) := by ring
          have e2 : pos * (8 * n * 10) = 80 * (pos * n) := by ring
          have e3 : pos * n * 10 = 10 * (pos * n) := by ring
          have e4 : q * n * 10 = 10 * (q * n) := by ring
          simp only [CA_B_BLOCK_OFF, COMP_ARENA_BYTES, caPtr] at hdisj h1 h2
          omega
        · dsimp only [mEu, cEu, w14EuclidMem, w14EuclidCfg, W14_L_Y] at h1 h2
          unfold caPtr CA_U_WORK_OFF COMP_ARENA_BYTES at *; omega
        · rw [hscr] at h2; dsimp only [mEu, w14EuclidMem] at h1 h2
          unfold caPtr CA_COMP_SCR_OFF COMP_ARENA_BYTES at *; omega))
  have r_pre_eu : GuardedRuns regs1 (w6Image cfg1) s292 e25 25 25 :=
    (((((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re68).thenDo re810).thenDo re1012).thenDo re1215).thenDo re1518).thenDo re1821).thenDo re2124).thenDo re24)
  have hcE : dualEuclidCyc cEu 13 = dualEuclidCyc (w14EuclidCfg n pos q) 13 := rfl
  exact ⟨s317, W, ((GuardedRunsLe.of_exact r_pre_eu).thenDo rEu).mono (by omega) (by omega), hp317,
    (hkeep317 .x18 (by simp)).trans hx18_292,
    (hkeep317 .x21 (by simp)).trans hx21_292,
    (hkeep317 .x24 (by simp)).trans hx24_292,
    (hkeep317 .x26 (by simp)).trans hx26_292,
    (hkeep317 .x27 (by simp)).trans hx27_292,
    hm317_ca, hW_det, hWy_eu, hWl1, hbFinal_s317⟩

private theorem svpB_s5b_pack_sr_at {maxDim S a b p k n pos q : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {vals0 : Heap} {s276 s317 : State} {retPC : Word} {W : IntMat q} {C : ℝ}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hq2 : 2 ≤ q) (hq47 : q ≤ 47) (hposq : pos + q ≤ n)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hp317 : s317.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 317))
    (halign : retPC.toNat % 4 = 0)
    (hx18_317 : s317.getReg .x18 = BitVec.ofNat 64 q)
    (hx21_317 : s317.getReg .x21 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) CA_B_BLOCK_OFF + 8 * (pos * n * 10)))
    (hx24_317 : s317.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0))
    (hx26_317 : s317.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27_317 : s317.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s276.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : rdW s276 (w6Heap cfg1 p k a b + W6_BASE_OFF + 48) = BitVec.ofNat 64 n)
    (hctrlRA : rdW s276 (w6Heap cfg1 p k a b + W6_BASE_OFF + 304) = retPC)
    (hctrlA : rdW s276 (w6Heap cfg1 p k a b + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos)
    (hreal : Realizes s276 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hred : PrefixSizeReduced st0.b (pos + q))
    (hm317_ca : MemOnlyIn s276 s317 (caPtr (w6Heap cfg1 p k a b) 0) (caPtr (w6Heap cfg1 p k a b) COMP_ARENA_BYTES))
    (hW_det : |W.det| = 1)
    (hbFinal_s317 : ∀ r (hr : r < q), ∀ c (hc : c < n),
      getS s317 ((caPtr (w6Heap cfg1 p k a b) CA_B_BLOCK_OFF + 8 * (pos * n * 10)) + 8 * ((r * n + c) * 10)) 10 =
        ((Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b).row ⟨pos + r, by omega⟩)[c]'hc)
    (hbdry_init : TargetBounds.Boundary (Core.initial (Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b)))
    (hbFinal_520 : ∀ r : Fin q, ∀ c : Fin n,
      |((Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b).row ⟨pos + r.val, by omega⟩)[c]| < (2 : Int) ^ 530)
    (hC0 : 0 ≤ C)
    (hfull_init : ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      (caBSq (Core.initial (Submission.W6.EuclidMath.matApply (embedBlock pos q hposq W) st0.b)) pos (q - 1))⁻¹ ≤
        C * ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ sf st cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s317 sf st cy ∧
      sf.pc = retPC ∧
      sf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      sf.getReg .x30 = BitVec.ofNat 64 n ∧
      Realizes sf heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b n ∧
      (∀ j : Fin (n + 1), (j.val ≤ pos ∨ pos + q ≤ j.val) → D stOut j = D st0 j) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ bound (hb1 : pos + q ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos) (by omega)) ∧
      (∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
        (caBSq stOut pos (q - 1))⁻¹ ≤ C * ‖action ((hostBlockR stOut pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress heap1 slot) = s276.getMem (slotAddress heap1 slot)) ∧
      W6ExtraPreservedExcept heap1 s276 sf [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_DP_SR_I] ∧
      st ≤ 30 + (28 + q * (4 + n * (16 + (16 + 28 * 10)))) + (CapacityBudget.initCap + 19) + n * (CapacityBudget.phaseCap + 60) ∧
      cy ≤ 30 + q + (28 + q * (4 + n * (16 + (16 + 28 * 10)))) + (CapacityBudget.initCap + 19) + n * (CapacityBudget.phaseCap + 60) := by
  intro heap1 regs1
  have hsb : CellLayout64.scratchBytes = 297132359760 := (by decide)
  have htotS := w14TotalScratchBytes_val
  have hexb : W6_EXTRA_BYTES = 621240 := by decide
  let base := w14EntryBase cfg1 + w14OffDualSvp
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hf1 : ∀ idx (h1 : 217 ≤ idx) (h2 : idx < 330) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some (svpB_p1_instr (idx - 217)) :=
    fun idx h1 h2 _ hpu => svpB_fetch_p1 hslSvp h1 h2 hpu
  have hf2 : ∀ idx (h1 : 331 ≤ idx) (h2 : idx < 338) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some (svpB_p2_instr (idx - 331)) :=
    fun idx h1 h2 _ hpu => svpB_fetch_p2 hslSvp h1 h2 hpu
  have hbuf_ca : ∀ off words (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) words w := fun off words hal hle w => by
    rw [hregs_eq, hheap_eq]; exact w14_arena_bufOk hscr_le hal hle (by rw [← hheap_eq]; exact hsp_lt)
  have hlt64_ctrl : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    simp only [heap1, w6Heap, w14TotalScratchBytes, W6_BASE2_OFF, HEAP2_OFF, COMP_ARENA_BYTES, CA_BASE_OFF, W6_BASE_OFF] at hsp_lt ⊢
    rw [hw.hoff0, Nat.add_zero]; omega
  let basisBase : Nat := heap1 + Kind.basis.base + 16
  have hbasis_buf : ∀ r < q, ∀ c < n,
      16 ≤ basisEntryPtr basisBase (pos + r) c ∧
      BufOk regs1 (w6Image cfg1) (basisEntryPtr basisBase (pos + r) c - 16) (2 + 19) true := fun r hr c hc => by
    have heq : basisEntryPtr basisBase (pos + r) c = basisCellPtr heap1 (pos + r) c :=
      basisEntryPtr_eq_basisCellPtr heap1 (pos + r) c
    refine ⟨by rw [heq]; unfold basisCellPtr; omega, ?_⟩
    rw [heq, hregs_eq, hheap_eq]
    have hptr : basisCellPtr (riscvDimensionOutputBase p k + outputBytes p k a b) (pos + r) c - 16 =
        (riscvDimensionOutputBase p k + outputBytes p k a b) + (Kind.basis.base + (1024 * (pos + r) + c) * Kind.basis.stride) := by
      unfold basisCellPtr; omega
    rw [hptr]
    exact w14_scratch_bufOk hscr_le
      (by have h1 : Kind.basis.base % 8 = 0 := (by decide); have h2 : Kind.basis.stride = 168 := (by decide); rw [h2]; omega)
      (by have h1 : Kind.basis.base = 432538256 := by decide
          have h2 : Kind.basis.stride = 168 := by decide
          have h3 : w14TotalScratchBytes = 297267280648 := w14TotalScratchBytes_val
          rw [h1, h2, h3]; omega)
      (by rw [← hheap_eq]; exact hsp_lt)
  have hbasis_lt_ca : ∀ r < q, ∀ c < n, basisEntryPtr basisBase (pos + r) c + 8 * 19 ≤ caPtr heap1 0 := fun r hr c hc => by
    rw [basisEntryPtr_eq_basisCellPtr]; unfold basisCellPtr caPtr
    have h1 : Kind.basis.base = 432538256 := by decide
    have h2 : Kind.basis.stride = 168 := by decide
    have h3 : CA_BASE_OFF = 297175005960 := ca_base_off_val
    rw [h1, h2, h3]; omega
  let bBlockPtr : Nat := caPtr heap1 CA_B_BLOCK_OFF + 8 * (pos * n * 10)
  have hnn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hn hn
  have hposn_le : (pos + q) * n ≤ n * n := Nat.mul_le_mul_right n hposq
  have hbBlock_ok : BufOk regs1 (w6Image cfg1) bBlockPtr (q * n * 10) true := by
    have hsub := (hbuf_ca CA_B_BLOCK_OFF (n * n * 10) (by decide)
      (by unfold CA_B_BLOCK_OFF COMP_ARENA_BYTES; omega) true).sub (off := pos * n * 10) (n := q * n * 10) (by have e : pos * n * 10 + q * n * 10 = (pos + q) * n * 10 := (by ring); omega)
    exact hsub
  let U_full : IntMat n := embedBlock pos q hposq W
  let bFinal : Hex.Matrix Int n n := Submission.W6.EuclidMath.matApply U_full st0.b
  have hbFinal_ind : bFinal.independent :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.1
  have hbFinal_lat : ∀ v, Hex.Matrix.memLattice bFinal v ↔ Hex.Matrix.memLattice st0.b v :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.2.1
  have hbFinal_outer : ∀ i : Fin n, (i.val < pos ∨ pos + q ≤ i.val) → bFinal.row i = st0.b.row i :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.2.2.1
  have hbFinal_det_outer : ∀ j (hj : j ≤ n), (j ≤ pos ∨ pos + q ≤ j) →
      Hex.GramSchmidt.Int.gramDet bFinal j hj = Hex.GramSchmidt.Int.gramDet st0.b j hj :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.2.2.2.1
  have hbFinal_span : ∀ bound (hb1 : pos + q ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b bFinal pos (bound - pos) (by omega) :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.2.2.2.2
  obtain ⟨p1, rp1, hp1, hmp1, hx10_p1, hrp1⟩ := step_mv_ex (regions := regs1) (hf1 317 (by decide) (by decide) s317 hp317) hp317 (by decide)
  obtain ⟨p2, rp2, hp2, hmp2, hx5_p2, hrp2⟩ := step_lui_ex (regions := regs1) (hf1 318 (by decide) (by decide) p1 (by simpa only [Nat.add_assoc, base] using hp1)) (by simpa only [Nat.add_assoc, base] using hp1) (by decide)
  obtain ⟨p3, rp3, hp3, hmp3, hx5_p3, hrp3⟩ := step_addi_ex (regions := regs1) (hf1 319 (by decide) (by decide) p2 (by simpa only [Nat.add_assoc, base] using hp2)) (by simpa only [Nat.add_assoc, base] using hp2) (by decide)
  obtain ⟨p4, rp4, hp4, hmp4, hx11_p4, hrp4⟩ := step_add_ex (regions := regs1) (hf1 320 (by decide) (by decide) p3 (by simpa only [Nat.add_assoc, base] using hp3)) (by simpa only [Nat.add_assoc, base] using hp3) (by decide)
  obtain ⟨p5, rp5, hp5, hmp5, hx12_p5, hrp5⟩ := step_ld_buf_ex (regions := regs1) (hf1 321 (by decide) (by decide) p4 (by simpa only [Nat.add_assoc, base] using hp4))
    (by simpa only [Nat.add_assoc, base] using hp4) (w14_ctrl_buf hw hkp hp 320 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hrp4 .x26 (by decide), hrp3 .x26 (by decide), hrp2 .x26 (by decide), hrp1 .x26 (by decide), hx26_317, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨p6, rp6, hp6, hmp6, hx13_p6, hrp6⟩ := step_mv_ex (regions := regs1) (hf1 322 (by decide) (by decide) p5 (by simpa only [Nat.add_assoc, base] using hp5)) (by simpa only [Nat.add_assoc, base] using hp5) (by decide)
  obtain ⟨p7, rp7, hp7, hmp7, hx14_p7, hrp7⟩ := step_ld_buf_ex (regions := regs1) (hf1 323 (by decide) (by decide) p6 (by simpa only [Nat.add_assoc, base] using hp6))
    (by simpa only [Nat.add_assoc, base] using hp6) (w14_ctrl_buf hw hkp hp 48 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hrp6 .x26 (by decide), hrp5 .x26 (by decide), hrp4 .x26 (by decide), hrp3 .x26 (by decide), hrp2 .x26 (by decide), hrp1 .x26 (by decide), hx26_317, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨p8, rp8, hp8, hmp8, hx15_p8, hrp8⟩ := step_li12_ex (regions := regs1) (hf1 324 (by decide) (by decide) p7 (by simpa only [Nat.add_assoc, base] using hp7)) (by simpa only [Nat.add_assoc, base] using hp7) (by decide)
  obtain ⟨p9, rp9, hp9, hmp9, hx16_p9, hrp9⟩ := step_addi_ex (regions := regs1) (hf1 325 (by decide) (by decide) p8 (by simpa only [Nat.add_assoc, base] using hp8)) (by simpa only [Nat.add_assoc, base] using hp8) (by decide)
  have hjl326 : pcAt (base + 326) + signExtend21 (relJalOff 3359 2988) = pcAt (w14EntryBase cfg1 + w14OffPackRows) := by
    rw [show base + 326 = w14EntryBase cfg1 + 3359 by unfold base w14OffDualSvp; omega]
    exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨p10, rp10, hp10, hmp10, hx1_p10, hrp10⟩ := step_jal_ex (regions := regs1) (hf1 326 (by decide) (by decide) p9 (by simpa only [Nat.add_assoc, base] using hp9)) (by simpa only [Nat.add_assoc, base] using hp9) hjl326 (by decide)
  have hmp10_317 : p10.mem = s317.mem := hmp10.trans (hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1))))))))
  obtain ⟨s327, rPack, hp327, hcs327, hm327_pack, hpack_vals⟩ :=
    w14PackBlockRows_spec hslLib.slPack hslPackR hbBlock_ok.toRead (hbuf_ca CA_REGSAVE_OFF 9 (by decide) (by decide) true)
      hbasis_buf
      (fun r hr c hc => by
        rw [show getS p10 (bBlockPtr + 8 * ((r * n + c) * 10)) 10 = getS s317 (bBlockPtr + 8 * ((r * n + c) * 10)) 10 from
          getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmp10_317], hbFinal_s317 r hr c hc]
        have h1 := hbFinal_520 ⟨r, hr⟩ ⟨c, hc⟩
        have h2 : (2 : Int) ^ 530 ≤ (2 : Int) ^ (32 * 19) := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h3 : |(bFinal.row ⟨pos + r, by omega⟩)[c]'hc| < (2 : Int) ^ (32 * 19) := lt_of_lt_of_le h1 h2
        exact_mod_cast (Int.natCast_natAbs _ ▸ h3))
      (Or.inr (by unfold bBlockPtr caPtr CA_REGSAVE_OFF CA_B_BLOCK_OFF; omega))
      (fun r hr c hc => Or.inl (le_trans (hbasis_lt_ca r hr c hc) (by unfold bBlockPtr caPtr CA_B_BLOCK_OFF; omega)))
      (fun r hr c hc => Or.inl (le_trans (hbasis_lt_ca r hr c hc) (by unfold caPtr CA_REGSAVE_OFF; omega)))
      hposq hn (by decide) (by decide)
      (by unfold w14EntryBase LBL_w6_entry w14OffPackRows; omega) (pcAt_aligned4 _)
      hp10 (by simpa only [Nat.add_assoc, base] using hx1_p10)
      (by rw [hrp10 .x10 (by decide), hrp9 .x10 (by decide), hrp8 .x10 (by decide), hrp7 .x10 (by decide), hrp6 .x10 (by decide),
              hrp5 .x10 (by decide), hrp4 .x10 (by decide), hrp3 .x10 (by decide), hrp2 .x10 (by decide), hx10_p1,
              hx21_317])
      (by rw [hrp10 .x11 (by decide), hrp9 .x11 (by decide), hrp8 .x11 (by decide), hrp7 .x11 (by decide), hrp6 .x11 (by decide),
              hrp5 .x11 (by decide), hx11_p4, hrp3 .x27 (by decide), hrp2 .x27 (by decide), hrp1 .x27 (by decide),
              hx27_317, hx5_p3, hx5_p2, svp_const_basisOff, bv64_add]; exact congrArg (BitVec.ofNat 64) (Nat.add_assoc _ _ _).symm)
      (by rw [hrp10 .x12 (by decide), hrp9 .x12 (by decide), hrp8 .x12 (by decide), hrp7 .x12 (by decide), hrp6 .x12 (by decide),
              hx12_p5, Nat.mul_zero, Nat.add_zero, show rdW p4 _ = rdW s317 _ by unfold rdW MachineState.getMem; rw [hmp4, hmp3, hmp2, hmp1],
              hm317_ca _ (hlt64_ctrl 320 (by decide)) (by left; unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega), hctrlA])
      (by rw [hrp10 .x13 (by decide), hrp9 .x13 (by decide), hrp8 .x13 (by decide), hrp7 .x13 (by decide), hx13_p6,
              hrp5 .x18 (by decide), hrp4 .x18 (by decide), hrp3 .x18 (by decide), hrp2 .x18 (by decide), hrp1 .x18 (by decide),
              hx18_317])
      (by rw [hrp10 .x14 (by decide), hrp9 .x14 (by decide), hrp8 .x14 (by decide), hx14_p7, Nat.mul_zero, Nat.add_zero,
              show rdW p6 _ = rdW s317 _ by unfold rdW MachineState.getMem; rw [hmp6, hmp5, hmp4, hmp3, hmp2, hmp1],
              hm317_ca _ (hlt64_ctrl 48 (by decide)) (by left; unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega), hctrlN])
      (by rw [hrp10 .x15 (by decide), hrp9 .x15 (by decide), hx15_p8]; exact signExtend12_ofNat_lt (by decide))
      (by rw [hrp10 .x16 (by decide), hx16_p9, hrp8 .x24 (by decide), hrp7 .x24 (by decide), hrp6 .x24 (by decide), hrp5 .x24 (by decide),
              hrp4 .x24 (by decide), hrp3 .x24 (by decide), hrp2 .x24 (by decide), hrp1 .x24 (by decide), hx24_317, (show signExtend12 (768 : BitVec 12) = BitVec.ofNat 64 768 from signExtend12_ofNat_lt (by decide)), bv64_add]; unfold caPtr CA_REGSAVE_OFF; refine congrArg (BitVec.ofNat 64) ?_ <;> omega)
  -- Reconstruct `Realizes s327 heap1 vals1`, `StoresBasis`, `Constants`!
  let newRow : Nat → Nat → Int := fun r c => if hr : r < q then if hc : c < n then (bFinal.row ⟨pos + r, by omega⟩)[c]'hc else 0 else 0
  let vals1 : Heap := fun cell =>
    match cell.kind with
    | .basis =>
      let r0 := cell.index / 1024
      let c0 := cell.index % 1024
      if h : pos ≤ r0 ∧ r0 < pos + q ∧ c0 < n then newRow (r0 - pos) c0 else vals0 cell
    | _ => vals0 cell
  have hm327_out_ctrl : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → rdW s327 (heap1 + W6_BASE_OFF + off) = rdW s276 (heap1 + W6_BASE_OFF + off) := fun off hoff => by
    have hlt := hlt64_ctrl off hoff
    rw [hm327_pack.rdW_eq hlt (by
      unfold PackRowsMod; rintro (⟨r0, hr0, c0, hc0, hrg⟩ | hrg)
      · have := (w14B_s5t_basis_below heap1 basisBase (pos + r0) c0 rfl (by omega) (by omega)).2
        simp only [InRange] at hrg; omega
      · simp only [InRange, caPtr, CA_REGSAVE_OFF, CA_BASE_OFF, W6_BASE_OFF] at hrg ⊢; omega)]
    rw [show rdW p10 _ = rdW s317 _ by unfold rdW MachineState.getMem; rw [hmp10_317]]
    exact hm317_ca _ hlt (by left; unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega)
  have hm327_slot : ∀ sl < 64, s327.getMem (slotAddress heap1 sl) = s276.getMem (slotAddress heap1 sl) := fun sl hsl => by
    have hsl_lt : (slotAddress heap1 sl).toNat < 2 ^ 64 := (slotAddress heap1 sl).isLt
    have hsl_eq : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
      unfold slotAddress; rw [bv64_toNat_eq (by omega)]
    have h1 : rdW s327 (slotAddress heap1 sl).toNat = rdW s276 (slotAddress heap1 sl).toNat := by
      rw [hm327_pack.rdW_eq hsl_lt (by
        unfold PackRowsMod; rintro (⟨r0, hr0, c0, hc0, hrg⟩ | hrg)
        · rw [basisEntryPtr_eq_basisCellPtr] at hrg; unfold InRange basisCellPtr at hrg
          have : Kind.basis.base = 432538256 := (by decide); omega
        · unfold InRange caPtr CA_REGSAVE_OFF CA_BASE_OFF W6_BASE_OFF at hrg; omega)]
      rw [show rdW p10 _ = rdW s317 _ by unfold rdW MachineState.getMem; rw [hmp10_317]]
      exact hm317_ca _ hsl_lt (by left; unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega)
    unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
  have hreal_327 : Realizes s327 heap1 vals1 := by
    apply realizes_of_pack_basis_rows hreal hn hposq
      (by omega)
    · intro r hr c hc
      have hp := hpack_vals r hr c hc
      rw [basisEntryPtr_eq_basisCellPtr] at hp
      refine ⟨by have hcap : Kind.basis.capacity = 19 := (by decide); rw [hcap]; exact hp.2.1, ?_⟩
      rw [hp.2.2, show getS p10 (bBlockPtr + 8 * ((r * n + c) * 10)) 10 = getS s317 (bBlockPtr + 8 * ((r * n + c) * 10)) 10 from
        getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmp10_317], hbFinal_s317 r hr c hc]
      simp only [newRow, dif_pos hr, dif_pos hc]; rfl
    · intro cell hpl hne idx hidx
      have hhf := (hw.hs1.layout_facts hkp hp).2.2.2.2
      have haddr_lt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := (w14_wordAddress_bounds hpl hidx hhf).2
      have hlt64 : (cell.wordAddress heap1 idx).toNat < 2 ^ 64 := (cell.wordAddress heap1 idx).isLt
      have hnot_pack : ¬ PackRowsMod basisBase (caPtr heap1 CA_REGSAVE_OFF) pos q n (cell.wordAddress heap1 idx).toNat := by
        unfold PackRowsMod; rintro (⟨r0, hr0, c0, hc0, hrg⟩ | hrg)
        · rw [basisEntryPtr_eq_basisCellPtr] at hrg
          let bcell : Cell := Cell.mk .basis (1024 * (pos + r0) + c0)
          have hbpl : bcell.placed := by
            change 1024 * (pos + r0) + c0 < Kind.basis.count; have : Kind.basis.count = 1048576 := (by decide); omega
          have hdisj := cell.apart bcell hpl hbpl (hne r0 hr0 c0 hc0)
          have h1 : heap1 + cell.offset ≤ (cell.wordAddress heap1 idx).toNat ∧
              (cell.wordAddress heap1 idx).toNat + 8 ≤ heap1 + cell.finish := w14_wordAddress_in_cell_range hpl hidx hhf
          have hs168 : Kind.basis.stride = 168 := (by decide)
          have h2 : basisCellPtr heap1 (pos + r0) c0 - 16 = heap1 + bcell.offset := by
            dsimp only [bcell]; simp only [basisCellPtr, Cell.offset, hs168]; omega
          have h3 : basisCellPtr heap1 (pos + r0) c0 + 8 * 19 = heap1 + bcell.finish := by
            dsimp only [bcell]; simp only [basisCellPtr, Cell.finish, Cell.offset, hs168]; omega
          unfold InRange at hrg; rcases hdisj with hd | hd <;> omega
        · unfold InRange caPtr CA_REGSAVE_OFF CA_BASE_OFF W6_BASE_OFF at hrg; omega
      have h1 := hm327_pack.rdW_eq hlt64 hnot_pack
      have h2 : rdW p10 (cell.wordAddress heap1 idx).toNat = rdW s276 (cell.wordAddress heap1 idx).toNat := by
        rw [show rdW p10 _ = rdW s317 _ by unfold rdW MachineState.getMem; rw [hmp10_317]]
        exact hm317_ca _ hlt64 (by left; unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega)
      have h3 := h1.trans h2; unfold rdW at h3; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h3
  have hstored : Initializer64.StoresBasis (project vals1) bFinal := fun r c => by
    change vals1 (Cell.mk .basis (1024 * r.val + c.val)) = (bFinal.row r)[c.val]'c.isLt
    dsimp only [vals1]
    have hr0 : (1024 * r.val + c.val) / 1024 = r.val := by have := c.isLt; omega
    have hc0 : (1024 * r.val + c.val) % 1024 = c.val := by have := c.isLt; omega
    rw [hr0, hc0]
    by_cases hcond : pos ≤ r.val ∧ r.val < pos + q ∧ c.val < n
    · rw [dif_pos hcond]; simp only [newRow, dif_pos (show r.val - pos < q by omega), dif_pos c.isLt]
      congr 2; exact Fin.ext (by dsimp; omega)
    · rw [dif_neg hcond]
      have hout : r.val < pos ∨ pos + q ≤ r.val := by have := c.isLt; omega
      rw [hbFinal_outer r hout]; exact hview.basis r c
  have hconst1 : CellLovasz64.Constants vals1 := hconst
  -- Step 5d (`327..330`): `x28 = w6Base1, x29 = heap1, x30 = n`, `JAL x1 LBL_fn_call_init` → `w6_call_init_at`!
  have hx26_327 : s327.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hcs327 .x26 (Or.inr (by simp [IsCalleeSaved]))).trans ((hrp10 .x26 (by decide)).trans ((hrp9 .x26 (by decide)).trans ((hrp8 .x26 (by decide)).trans
      ((hrp7 .x26 (by decide)).trans ((hrp6 .x26 (by decide)).trans ((hrp5 .x26 (by decide)).trans ((hrp4 .x26 (by decide)).trans
        ((hrp3 .x26 (by decide)).trans ((hrp2 .x26 (by decide)).trans ((hrp1 .x26 (by decide)).trans hx26_317))))))))))
  have hx27_327 : s327.getReg .x27 = BitVec.ofNat 64 heap1 :=
    (hcs327 .x27 (Or.inr (by simp [IsCalleeSaved]))).trans ((hrp10 .x27 (by decide)).trans ((hrp9 .x27 (by decide)).trans ((hrp8 .x27 (by decide)).trans
      ((hrp7 .x27 (by decide)).trans ((hrp6 .x27 (by decide)).trans ((hrp5 .x27 (by decide)).trans ((hrp4 .x27 (by decide)).trans
        ((hrp3 .x27 (by decide)).trans ((hrp2 .x27 (by decide)).trans ((hrp1 .x27 (by decide)).trans hx27_317))))))))))
  obtain ⟨q1, rq1, hq1, hmq1, hx28_q1, hrq1⟩ := step_mv_ex (regions := regs1) (hf1 327 (by decide) (by decide) s327 hp327) hp327 (by decide)
  obtain ⟨q2, rq2, hq2, hmq2, hx29_q2, hrq2⟩ := step_mv_ex (regions := regs1) (hf1 328 (by decide) (by decide) q1 (by simpa only [Nat.add_assoc, base] using hq1)) (by simpa only [Nat.add_assoc, base] using hq1) (by decide)
  obtain ⟨q3, rq3, hq3, hmq3, hx30_q3, hrq3⟩ := step_ld_buf_ex (regions := regs1) (hf1 329 (by decide) (by decide) q2 (by simpa only [Nat.add_assoc, base] using hq2))
    (by simpa only [Nat.add_assoc, base] using hq2) (w14_ctrl_buf hw hkp hp 48 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hrq2 .x28 (by decide), hx28_q1, hx26_327, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hf330 : fetchAt (w6Image cfg1) q3.pc = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3363) LBL_fn_call_init) := by
    have h := fetch_of_slice hslSvp (k := 330) (by rw [w14DualSvpModeBCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hq3)
    rwa [svp_330_eq (w14EntryBase cfg1)] at h
  have hjl330 : pcAt (base + 330) + signExtend21 (relJalOff (w14EntryBase cfg1 + 3363) LBL_fn_call_init) = pcAt LBL_fn_call_init := by
    rw [show base + 330 = w14EntryBase cfg1 + 3363 by unfold base w14OffDualSvp; omega]
    exact w14JalAbs_target _ _ (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_call_init; decide)
  obtain ⟨q4, rq4, hq4, hmq4, hx1_q4, hrq4⟩ := step_jal_ex (regions := regs1) hf330 (by simpa only [Nat.add_assoc, base] using hq3) hjl330 (by decide)
  have hmq4_327 : q4.mem = s327.mem := hmq4.trans (hmq3.trans (hmq2.trans hmq1))
  obtain ⟨s331, stInit, cyInit, cInit, hp331, hx28_331, hx29_331, hx30_331, hreal_331, hslots_331, hext_331, hstInit, hcyInit⟩ :=
    w6_call_init_at hw.hs1 hkp hp n vals1 q4 (pcAt (base + 331)) hq4 (by simpa only [Nat.add_assoc, base] using hx1_q4) (pcAt_even _)
      ((hrq4 .x28 (by decide)).trans ((hrq3 .x28 (by decide)).trans ((hrq2 .x28 (by decide)).trans (hx28_q1.trans hx26_327))))
      ((hrq4 .x29 (by decide)).trans ((hrq3 .x29 (by decide)).trans (hx29_q2.trans ((hrq1 .x27 (by decide)).trans hx27_327))))
      hn (by unfold MachineState.getMem; rw [hmq4_327]; exact (hm327_slot 2 (by decide)).trans hslot2)
      (realizes_of_memory hreal_327 hmq4_327) (w6_initializer_safe_of_boundary vals1 bFinal hn hbdry_init hstored)
  have hx30_331' : s331.getReg .x30 = BitVec.ofNat 64 n :=
    hx30_331.trans ((hrq4 .x30 (by decide)).trans (by
      rw [hx30_q3, Nat.mul_zero, Nat.add_zero, show rdW q2 _ = rdW s327 _ by unfold rdW MachineState.getMem; rw [hmq2, hmq1],
          hm327_out_ctrl 48 (by decide), hctrlN]))
  have hs331_ctrl : ∀ off (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hal : off % 8 = 0),
      off ≠ 0 → off ≠ 8 → rdW s331 (heap1 + W6_BASE_OFF + off) = rdW s276 (heap1 + W6_BASE_OFF + off) := fun off hoff hal h0 h16 => by
    have h1 := hext_331 off hoff hal (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl
      · unfold CTRL_MODE; omega
      · unfold CTRL_RET_PC; omega)
    have h2 : rdW s331 (heap1 + W6_BASE_OFF + off) = rdW q4 (heap1 + W6_BASE_OFF + off) := h1
    rw [h2, show rdW q4 _ = rdW s327 _ by unfold rdW MachineState.getMem; rw [hmq4_327]]
    exact hm327_out_ctrl off hoff
  -- Step 5e (`331..334`): set `CTRL_DP_SR_I := max 1 pos` and run `w14_svp_sr_loop_at` (`335..342 → 346`)!
  obtain ⟨r1, rr1, hr1_pc, hmr1, hx5_r1, hrr1⟩ := step_ld_buf_ex (regions := regs1) (hf2 331 (by decide) (by decide) s331 hp331) hp331
    (w14_ctrl_buf hw hkp hp 320 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hx28_331, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hx5_pos : r1.getReg .x5 = BitVec.ofNat 64 pos := by
    rw [hx5_r1, Nat.mul_zero, Nat.add_zero, hs331_ctrl 320 (by decide) (by decide) (by decide) (by decide), hctrlA]
  have hmax_init : ∃ r3 : State, GuardedRunsLe regs1 (w6Image cfg1) r1 r3 2 2 ∧
      r3.pc = pcAt (base + 334) ∧ r3.mem = r1.mem ∧
      r3.getReg .x5 = BitVec.ofNat 64 (max 1 pos) ∧
      r3.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      r3.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      r3.getReg .x30 = BitVec.ofNat 64 n := by
    by_cases hp0 : pos = 0
    · obtain ⟨r2, rr2, hr2_pc, hmr2, hrr2⟩ := step_bne_nt_ex (regions := regs1) (hf2 332 (by decide) (by decide) r1 (by simpa only [Nat.add_assoc, base] using hr1_pc))
        (by simpa only [Nat.add_assoc, base] using hr1_pc) (by rw [hx5_pos, hp0, Compressor.Common.getReg_x0])
      obtain ⟨r3, rr3, hr3_pc, hmr3, hx5_r3, hrr3⟩ := step_li12_ex (regions := regs1) (hf2 333 (by decide) (by decide) r2 (by simpa only [Nat.add_assoc, base] using hr2_pc))
        (by simpa only [Nat.add_assoc, base] using hr2_pc) (by decide)
      exact ⟨r3, GuardedRunsLe.of_exact (rr2.thenDo rr3), by simpa only [Nat.add_assoc, base] using hr3_pc, hmr3.trans hmr2,
        by rw [hx5_r3, hp0]; decide,
        (hrr3 .x28 (by decide)).trans ((hrr2 .x28).trans ((hrr1 .x28 (by decide)).trans hx28_331)),
        (hrr3 .x29 (by decide)).trans ((hrr2 .x29).trans ((hrr1 .x29 (by decide)).trans hx29_331)),
        (hrr3 .x30 (by decide)).trans ((hrr2 .x30).trans ((hrr1 .x30 (by decide)).trans hx30_331'))⟩
    · obtain ⟨r3, rr2, hr3_pc, hmr2, hrr2⟩ := step_bne_taken_ex (regions := regs1) (hf2 332 (by decide) (by decide) r1 (by simpa only [Nat.add_assoc, base] using hr1_pc))
        (by simpa only [Nat.add_assoc, base] using hr1_pc)
        (by rw [hx5_pos, Compressor.Common.getReg_x0]; intro h; have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at this; exact hp0 this)
        (svp_pcAt_br base rfl (by decide) (by decide))
      exact ⟨r3, (GuardedRunsLe.of_exact rr2).mono (by omega) (by omega), hr3_pc, hmr2,
        by rw [hrr2 .x5, hx5_pos, Nat.max_eq_right (by omega)],
        (hrr2 .x28).trans ((hrr1 .x28 (by decide)).trans hx28_331),
        (hrr2 .x29).trans ((hrr1 .x29 (by decide)).trans hx29_331),
        (hrr2 .x30).trans ((hrr1 .x30 (by decide)).trans hx30_331')⟩
  obtain ⟨r3, rr13, hr3_pc, hmr3, hx5_r3, hx28_r3, hx29_r3, hx30_r3⟩ := hmax_init
  obtain ⟨s335, rr34, hs335_pc, hw_srI, hfr_srI, hrr34⟩ := step_sd_buf_ex (regions := regs1) (hf2 334 (by decide) (by decide) r3 hr3_pc) hr3_pc
    (w14_ctrl_buf hw hkp hp 344 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hx28_r3, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  have hm335_331 : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF + 344 → rdW s335 addr = rdW s331 addr := fun addr ha hne => by
    rw [hfr_srI addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]
    unfold rdW MachineState.getMem; rw [hmr3, hmr1]
  have hreal_335 : Realizes s335 heap1 (executeCalls ((Initializer64.plan n).map liftCall) vals1) := by
    intro cell hpl
    have hhold := hreal_331 cell hpl
    have hfr : CellHeap64.Frame s331 s335 heap1 cell := by
      intro idx hidx
      have hhf := (hw.hs1.layout_facts hkp hp).2.2.2.2
      have haddr_lt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := (w14_wordAddress_bounds hpl hidx hhf).2
      have h1 := hm335_331 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  have hred_init : PrefixSizeReduced bFinal (max 1 pos) := by
    by_cases hp0 : pos = 0
    · rw [hp0, show max 1 0 = 1 by decide]
      intro i j _ hi hji; omega
    · rw [Nat.max_eq_right (by omega)]
      exact eu_prefixSizeReduced_of_pref_row hbdry.independent hbFinal_ind (by omega : pos ≤ pos + q) hred
        (fun r hr => hbFinal_outer r (Or.inl hr))
  obtain ⟨s346, stSr, cySr, valsOut, stOut, cSr, hp346, hx28_346, hx29_346, hx30_346, _, hret_346,
          hreal_346, hview_346, hbdry_346, hconst_346, hred_346, hD_sr, hgd_sr, hlat_sr, hspan_sr, hslots_sr, hext_sr, hstSr, hcySr⟩ :=
    w14_svp_sr_loop_at hw hkp hp hn hposq hslSvp (n - max 1 pos) (max 1 pos) (le_max_left _ _) (by omega) rfl
      (executeCalls ((Initializer64.plan n).map liftCall) vals1) (Core.initial bFinal) s335 retPC
      (by simpa only [Nat.add_assoc, base] using hs335_pc) ((hrr34 .x28).trans hx28_r3) ((hrr34 .x29).trans hx29_r3) ((hrr34 .x30).trans hx30_r3)
      (by
        have hne : (slotAddress heap1 2).toNat ≠ heap1 + W6_BASE_OFF + 344 := by
          have h1 := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_SR_I) (slot := 2) (by decide) (by decide) (hw.hs1.layout_facts hkp hp).2.2.2.1
          intro heq; apply h1; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_SR_I
          rw [bv64_toNat_eq (hlt64_ctrl 344 (by decide))]; exact heq.symm
        have h1 := hm335_331 _ (slotAddress heap1 2).isLt hne; unfold rdW at h1; rw [BitVec.ofNat_toNat] at h1
        exact h1.trans ((hslots_331 2 (by simp)).trans (by unfold MachineState.getMem; rw [hmq4_327]; exact (hm327_slot 2 (by decide)).trans hslot2)))
      (by rw [hm335_331 _ (hlt64_ctrl 48 (by decide)) (by omega), hs331_ctrl 48 (by decide) (by decide) (by decide) (by decide), hctrlN])
      (by rw [hm335_331 _ (hlt64_ctrl 304 (by decide)) (by omega), hs331_ctrl 304 (by decide) (by decide) (by decide) (by decide), hctrlRA])
      (by rw [show heap1 + W6_BASE_OFF + 344 = heap1 + W6_BASE_OFF + 344 + 8 * 0 by omega, hw_srI, hx5_r3])
      hreal_335 (CellPlan64.initializer_native vals1 hn bFinal hstored) hbdry_init (eu_init_constants vals1 hconst1)
      hred_init (le_max_right _ _)
  -- Step 5f (`346..347 → retPC`): `w14_svp_ret346_at`!
  obtain ⟨sf, rRet, hpf, hmf, hrf⟩ := w14_svp_ret346_at hw hkp hp hslSvp hp346 hx28_346 hret_346 halign
  have r_pre_pk : GuardedRuns regs1 (w6Image cfg1) s317 p10 10 10 :=
    (((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7).thenDo rp8).thenDo rp9).thenDo rp10)
  have r_pre_in : GuardedRuns regs1 (w6Image cfg1) s327 q4 4 4 := (((rq1.thenDo rq2).thenDo rq3).thenDo rq4)
  have hPb : 28 + q * (5 + n * (15 + (16 + 28 * 10))) ≤ 28 + q * (4 + n * (16 + (16 + 28 * 10))) := by
    have := w14B_s5t_budget_ineq q n (15 + (16 + 28 * 10)) (by omega)
    rw [show 15 + (16 + 28 * 10) + 1 = 16 + (16 + 28 * 10) by omega] at this; omega
  have hPc := w14B_s5t_q5 q n (16 + (16 + 28 * 10))
  have r_pk_to_init : GuardedRunsLe regs1 (w6Image cfg1) s317 q4
      (14 + (28 + q * (4 + n * (16 + (16 + 28 * 10)))))
      (14 + q + (28 + q * (4 + n * (16 + (16 + 28 * 10))))) :=
    (((GuardedRunsLe.of_exact r_pre_pk).thenDo rPack).thenDo (GuardedRunsLe.of_exact r_pre_in)).mono (by omega) (by omega)
  obtain ⟨stP, cyP, cP, hstP, hcyP⟩ := guardedRunsLe_to_cps r_pk_to_init
  obtain ⟨stB, cyB, cB, hstB, hcyB⟩ := guardedRunsLe_to_cps (((GuardedRunsLe.of_exact rr1).thenDo rr13).thenDo (GuardedRunsLe.of_exact rr34))
  have cTot := (((cP.trans cInit).trans cB).trans cSr).trans (guardedRuns_to_cps rRet)
  -- Transfer universal dual-SVP from `st0` → `Core.initial bFinal` → `stOut`!
  have hD_out_outer : ∀ j : Fin (n + 1), (j.val ≤ pos ∨ pos + q ≤ j.val) → D stOut j = D st0 j := fun j hj => by
    rw [hD_sr j]; unfold D
    rw [(Core.initial_valid bFinal).d_eq j.val j.isLt, hbdry.valid.d_eq j.val j.isLt]
    exact_mod_cast hbFinal_det_outer j.val (Nat.lt_succ_iff.mp j.isLt) hj
  have hfull_init_self : ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      (caBSq (Core.initial bFinal) pos (q - 1))⁻¹ ≤ C * ‖action ((hostBlockR (Core.initial bFinal) pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2 :=
    w14B_s5t_full_init_self st0 hposq hbdry W hW_det hC0 hbdry_init hfull_init
  have hspan_sr_q : BlockSubspaceSpan (Core.initial bFinal).b stOut.b pos q hposq := by
    simpa only [Nat.add_sub_cancel_left] using hspan_sr (pos + q) le_rfl hposq
  have hfull_out := w14_dual_svp_preserved_by_prefix_span hbdry_init hbdry_346 (by omega) hposq hspan_sr_q
    (hD_sr ⟨pos + q - 1, by omega⟩) (hD_sr ⟨pos + q, by omega⟩) hC0 hfull_init_self
  have hmulK : (n - max 1 pos) * (CapacityBudget.phaseCap + 60) ≤ n * (CapacityBudget.phaseCap + 60) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨sf, stP + stInit + stB + stSr + 2, cyP + cyInit + cyB + cySr + 2, valsOut, stOut, cTot,
    hpf, (hrf .x28 (by decide)).trans hx28_346, (hrf .x29 (by decide)).trans hx29_346, (hrf .x30 (by decide)).trans hx30_346,
    realizes_of_memory hreal_346 hmf, hview_346, hbdry_346, hconst_346, hred_346,
    hD_out_outer, hgd_sr.trans (hbFinal_det_outer n le_rfl (Or.inr hposq)),
    fun v => (hlat_sr v).trans (hbFinal_lat v),
    fun bound hb1 hb2 => (hbFinal_span bound hb1 hb2).trans (hspan_sr bound hb1 hb2), hfull_out,
    fun sl hsl => by
      rw [show sf.getMem (slotAddress heap1 sl) = s346.getMem (slotAddress heap1 sl) by unfold MachineState.getMem; rw [hmf]]
      rw [hslots_sr sl hsl]
      have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
      have hne : (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + 344 := by
        have h1 := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_SR_I) (slot := sl) (by decide) hsl64 (hw.hs1.layout_facts hkp hp).2.2.2.1
        intro heq; apply h1; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_SR_I
        rw [bv64_toNat_eq (hlt64_ctrl 344 (by decide))]; exact heq.symm
      have h1 := hm335_331 _ (slotAddress heap1 sl).isLt hne; unfold rdW at h1; rw [BitVec.ofNat_toNat] at h1
      exact h1.trans ((hslots_331 sl hsl).trans (by unfold MachineState.getMem; rw [hmq4_327]; exact hm327_slot sl hsl64)),
    fun off hoff hal hnc => by
      rw [show sf.getMem (w6Addr heap1 off) = s346.getMem (w6Addr heap1 off) by unfold MachineState.getMem; rw [hmf]]
      rw [hext_sr off hoff hal hnc]
      have hne344 : off ≠ 344 := by have := hnc CTRL_DP_SR_I (by simp); unfold CTRL_DP_SR_I at this; omega
      have hne0 : off ≠ 0 := by have := hnc CTRL_MODE (by simp); unfold CTRL_MODE at this; omega
      have hne16 : off ≠ 8 := by have := hnc CTRL_RET_PC (by simp); unfold CTRL_RET_PC at this; omega
      unfold w6Addr; exact (hm335_331 _ (hlt64_ctrl off hoff) (by omega)).trans (hs331_ctrl off hoff hal hne0 hne16),
    by omega, by omega⟩

/-! ## Section 3: Master End-to-End Theorem `w14_dual_svp_modeB_at` (`0..347` → `retPC`) -/

/-- Generous closed-form cycle budget for one `fn_dual_svp_modeB(pos, q)` call (`q ≤ 47`, `n ≤ 1024`). -/
def w14DualSvpBudget (cBound : Nat → Nat) (beta : Nat) : Nat :=
  1000000 + cellBareissCyc 47 W14_L_IN W14_P_WORDS W14_L_D W14_L_INV +
  reverseWCyc 47 W14_L_INV + wtuTotalCyc (w14WtuCfg 47) + findExtremumCyc 47 W14_L_D +
  scaleTotalCyc (w14ScaleCfg 47) + prepULoCyc 47 W14_L_MU_LO +
  compRoundTotalCyc (w14CompRoundCfg 47) + formatYukonInputCyc 47 1 1 +
  12 * CellRiscv64.coreBudget + 12 * beta + cBound 47 + 47 * (digit32UnpackCyc 4 + 10) +
  triBacksubTotalCyc (w14TriBacksubCfg 47) +
  (47 * (4 + 1024 * (15 + digit32UnpackCyc 10))) + dualEuclidCyc (w14EuclidCfg 1024 0 47) 13 +
  (47 * (4 + 1024 * (16 + (16 + 28 * 10)))) + CapacityBudget.initCap + 1024 * (CapacityBudget.phaseCap + 60)

/-! ### Pure cycle-budget monotonicity lemmas (kept out of the master theorem to avoid deep recursion) -/

theorem w14_dual_svp_stage5_at {maxDim S a b p k n pos q : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {vals0 : Heap} {s276 : State} {retPC : Word} {y_pad : Fin q → ℤ} {C : ℝ}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hq2 : 2 ≤ q) (hq47 : q ≤ 47) (hposq : pos + q ≤ n)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (hpc : s276.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 276))
    (halign : retPC.toNat % 4 = 0)
    (hx18 : s276.getReg .x18 = BitVec.ofNat 64 q)
    (hx24 : s276.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0))
    (hx26 : s276.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27 : s276.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s276.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : rdW s276 (w6Heap cfg1 p k a b + W6_BASE_OFF + 48) = BitVec.ofNat 64 n)
    (hctrlRA : rdW s276 (w6Heap cfg1 p k a b + W6_BASE_OFF + 304) = retPC)
    (hctrlA : rdW s276 (w6Heap cfg1 p k a b + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos)
    (hreal : Realizes s276 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hred : PrefixSizeReduced st0.b (pos + q))
    (hceil : ∀ j < n, caBSq st0 0 j ≤ (2 : ℝ) ^ (1020 : Nat))
    (hypad_mem : readVecS s276 (caPtr (w6Heap cfg1 p k a b) CA_Y_PAD_OFF) 4 q = y_pad)
    (hypad_nz : ∃ r : Fin q, y_pad r ≠ 0)
    (hypad_umax : uMax y_pad < 2 ^ 13)
    (hC0 : 0 ≤ C)
    (hy_pad_svp : ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 ≤
        C * ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ sf st cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s276 sf st cy ∧
      sf.pc = retPC ∧
      sf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      sf.getReg .x30 = BitVec.ofNat 64 n ∧
      Realizes sf heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b n ∧
      (∀ j : Fin (n + 1), (j.val ≤ pos ∨ pos + q ≤ j.val) → D stOut j = D st0 j) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ bound (hb1 : pos + q ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos) (by omega)) ∧
      (∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
        (caBSq stOut pos (q - 1))⁻¹ ≤ C * ‖action ((hostBlockR stOut pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress heap1 slot) = s276.getMem (slotAddress heap1 slot)) ∧
      W6ExtraPreservedExcept heap1 s276 sf [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_DP_SR_I] ∧
      st ≤ 200 + (28 + q * (4 + n * (15 + digit32UnpackCyc 10))) + dualEuclidCyc (w14EuclidCfg n pos q) 13 +
            (28 + q * (4 + n * (16 + (16 + 28 * 10)))) + (CapacityBudget.initCap + 19) + n * (CapacityBudget.phaseCap + 60) ∧
      cy ≤ 200 + (28 + q * (4 + n * (15 + digit32UnpackCyc 10))) + dualEuclidCyc (w14EuclidCfg n pos q) 13 +
            (28 + q * (4 + n * (16 + (16 + 28 * 10)))) + (CapacityBudget.initCap + 19) + n * (CapacityBudget.phaseCap + 60) := by
  intro heap1 regs1
  have hsb : CellLayout64.scratchBytes = 297132359760 := (by decide)
  have hh1 : heap1 = w6Heap cfg1 p k a b := rfl
  have htotS := w14TotalScratchBytes_val
  have hexb : W6_EXTRA_BYTES = 621240 := by decide
  have hMQ : W14_MAX_Q = 180 := rfl
  have hLY : W14_L_Y = 4 := rfl
  have hLB : W14_L_B = 10 := rfl
  let base := w14EntryBase cfg1 + w14OffDualSvp
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hqQ : q ≤ W14_MAX_Q := by unfold W14_MAX_Q; omega
  have hf1 : ∀ idx (h1 : 217 ≤ idx) (h2 : idx < 330) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some (svpB_p1_instr (idx - 217)) :=
    fun idx h1 h2 _ hpu => svpB_fetch_p1 hslSvp h1 h2 hpu
  have hfa1 : ∀ idx (h1 : 217 ≤ idx) (h2 : idx < 330),
      fetchAt (w6Image cfg1) (pcAt (base + idx)) = some (svpB_p1_instr (idx - 217)) :=
    fun idx h1 h2 => svpB_fetch_p1 hslSvp h1 h2 (u := { s276 with pc := pcAt (base + idx) }) rfl
  have hf2 : ∀ idx (h1 : 331 ≤ idx) (h2 : idx < 338) (u : State), u.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) u.pc = some (svpB_p2_instr (idx - 331)) :=
    fun idx h1 h2 _ hpu => svpB_fetch_p2 hslSvp h1 h2 hpu
  have hbuf_ca : ∀ off words (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) words w := fun off words hal hle w => by
    rw [hregs_eq, hheap_eq]; exact w14_arena_bufOk hscr_le hal hle (by rw [← hheap_eq]; exact hsp_lt)
  -- Pre-insertion row norm bound `≤ 2^{1031}` → entry bound `< 2^{516}`!
  have hpre_row : ∀ t : Fin n, t.val < pos + q → LLLGeometry.rowNorm st0.b t ≤ 2 ^ 1031 := fun t ht => by
    have hnorm_Q : ∀ j : Fin n, ((Hex.GramSchmidt.Int.basis st0.b).row j).normSq ≤ ((2 ^ 1020 : Int) : Rat) := fun j => by
      have h1 := hceil j.val j.isLt
      have heq : ((Submission.W6.EuclidMath.gsNormSq st0.b j : Rat) : ℝ) = caBSq st0 0 j.val := by
        rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hbdry.independent]
        have hD0 := hbdry.valid.d_eq j.val (by omega)
        have hD1 := hbdry.valid.d_eq (j.val + 1) (by omega)
        unfold caBSq; rw [dif_pos (by omega)]
        have h0R : ((D st0 ⟨0 + j.val, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st0.b j.val (by omega) : ℝ) := by
          unfold D; simp only [Nat.zero_add]; exact_mod_cast hD0
        have h1R : ((D st0 ⟨0 + j.val + 1, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet st0.b (j.val + 1) (by omega) : ℝ) := by
          unfold D; simp only [Nat.zero_add]; exact_mod_cast hD1
        rw [h0R, h1R]; push_cast; rfl
      have h2 : ((Submission.W6.EuclidMath.gsNormSq st0.b j : Rat) : ℝ) ≤ ((2 ^ 1020 : Int) : ℝ) := by rw [heq]; simpa using h1
      have h3 : Submission.W6.EuclidMath.gsNormSq st0.b j ≤ ((2 ^ 1020 : Int) : Rat) := by exact_mod_cast h2
      simpa [Submission.W6.EuclidMath.gsNormSq, Submission.W6.EuclidMath.gsVec, Vector.normSq] using h3
    exact (TargetBounds.reduced_row_norm st0.b hn (2 ^ 1020) (by positivity) t hnorm_Q
      (fun j hji => hred t.val j.val ht t.isLt hji)).trans (le_of_eq (by rw [show (2048:ℤ) = 2 ^ 11 by norm_num, ← pow_add]))
  have hpre_entry : ∀ r (hr : r < q), ∀ c (hc : c < n), |(st0.b.row ⟨pos + r, by omega⟩)[c]'hc| < (2 : Int) ^ 516 := fun r hr c hc => by
    have hsq := LLLBounds.row_coordinate_square st0.b ⟨pos + r, by omega⟩ ⟨c, hc⟩
    have hrn := hpre_row ⟨pos + r, by omega⟩ (by dsimp; omega)
    have h2 : (2 : Int) ^ 1031 < ((2 : Int) ^ 516) ^ 2 := by decide
    have hlt : ((st0.b.row ⟨pos + r, by omega⟩)[c]'hc) ^ 2 < ((2 : Int) ^ 516) ^ 2 := lt_of_le_of_lt (hsq.trans hrn) h2
    exact abs_lt_of_sq_lt_sq hlt (by positivity)
  obtain ⟨s292, r5a1, hp292, hx18_292, hx21_292, hx24_292, hx26_292, hx27_292, hm292_ca, hy292, hb292⟩ :=
    svpB_s5a1_unpack_at hw hkp hp hn hq2 hq47 hposq hslSvp hslUnpkR hslLib hpc hx18 hx24 hx26 hx27 hctrlN hctrlA hreal hview hpre_entry hypad_mem
  obtain ⟨s317, W, r5a2, hp317, hx18_317, hx21_317, hx24_317, hx26_317, hx27_317, hm317_ca, hW_det, hWy_eu, hWl1, hbFinal_s317⟩ :=
    svpB_s5a2_euclid_at hw hkp hp hn hq2 hq47 hposq hslSvp hslEucl hp292 hx18_292 hx21_292 hx24_292 hx26_292 hx27_292 hctrlN hctrlA hm292_ca hbdry hpre_entry hy292 hb292 hypad_nz hypad_umax
  have r5a := r5a1.thenDo r5a2
  let U_full : IntMat n := embedBlock pos q hposq W
  let B_host0 : IntMat n := Matrix.of fun i j => (st0.b.row i)[j.val]'j.isLt
  let B_host' : IntMat n := U_full * B_host0
  let bFinal : Hex.Matrix Int n n := Submission.W6.EuclidMath.matApply U_full st0.b
  have hbFinal_entry : ∀ i j : Fin n, (bFinal.row i)[j.val]'j.isLt = B_host' i j :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.1
  have hbFinal_ind : bFinal.independent :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.1
  have hbFinal_outer : ∀ i : Fin n, (i.val < pos ∨ pos + q ≤ i.val) → bFinal.row i = st0.b.row i :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.2.2.1
  have hbFinal_det_outer : ∀ j (hj : j ≤ n), (j ≤ pos ∨ pos + q ≤ j) →
      Hex.GramSchmidt.Int.gramDet bFinal j hj = Hex.GramSchmidt.Int.gramDet st0.b j hj :=
    (w14B_euclid_facts hposq W hW_det st0.b hbdry.independent).2.2.2.2.2.1
  -- Post-Euclid boundary & entry `< 2^520` via `w14_post_euclid_boundary`!
  obtain ⟨_, hbdry_init, hbFinal_520⟩ :=
    w14_post_euclid_boundary hbdry hn (by omega) hposq hred hceil hbFinal_ind hbFinal_outer hbFinal_det_outer (fun r => by
      have hR_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun t : Fin q => ∑ c : Fin n, ((st0.b.row ⟨pos + t.val, by omega⟩)[c.val]'c.isLt : ℝ) ^ 2) :=
        le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.le_sup' (f := fun t : Fin q => ∑ c : Fin n, ((st0.b.row ⟨pos + t.val, by omega⟩)[c.val]'c.isLt : ℝ) ^ 2) (Finset.mem_univ ⟨0, by omega⟩))
      have hrow_bd := rowVec_norm_sq_le_of_l1_bound hposq B_host0 W r (hWl1 r) hR_nn (fun t => by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.le_sup' (f := fun u : Fin q => ∑ c : Fin n, ((st0.b.row ⟨pos + u.val, by omega⟩)[c.val]'c.isLt : ℝ) ^ 2) (Finset.mem_univ t))
      have hlhs : (∑ c : Fin n, ((bFinal.row ⟨pos + r.val, by have := r.isLt; omega⟩)[c.val]'c.isLt : ℝ) ^ 2) = ‖rowVec B_host' ⟨pos + r.val, by have := r.isLt; omega⟩‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun c _ => by simp only [rowVec, hbFinal_entry]
      have hu_le : ((2 * uMax y_pad : ℕ) : ℝ) ^ 2 ≤ ((2 * (2 ^ 13 : Nat) : ℝ)) ^ 2 := by
        have h1 : ((2 * uMax y_pad : ℕ) : ℝ) ≤ (2 * (2 ^ 13 : Nat) : ℝ) := by exact_mod_cast (show 2 * uMax y_pad ≤ 2 * 2 ^ 13 by omega)
        exact pow_le_pow_left₀ (by positivity) h1 2
      exact hlhs.trans_le (hrow_bd.trans (mul_le_mul_of_nonneg_right hu_le hR_nn)))
  -- Cauchy–Schwarz dual GS lower bound on `Core.initial bFinal`: `(caBSq (Core.initial bFinal) pos (q-1))⁻¹ ≤ ‖action (A0⁻¹)ᵀ y_pad‖²`!
  have hdual_init : (caBSq (Core.initial bFinal) pos (q - 1))⁻¹ ≤
      ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_pad)‖ ^ 2 :=
    w14B_hdual_init st0 hq2 hposq hbdry y_pad hypad_nz W hW_det hWy_eu hbdry_init
  have hfull_init : ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
      (caBSq (Core.initial bFinal) pos (q - 1))⁻¹ ≤ C * ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2 :=
    fun y_full hyf => hdual_init.trans (hy_pad_svp y_full hyf)
  obtain ⟨stA, cyA, cA, hstA, hcyA⟩ := guardedRunsLe_to_cps r5a
  obtain ⟨sf, stB, cyB, valsOut, stOut, cB, hpf, hx28f, hx29f, hx30f, hrealf, hviewf, hbdryf, hconstf, hredf,
          hDout, hgdout, hlatout, hspanout, hfullout, hslotsout, hextout, hstB, hcyB⟩ :=
    svpB_s5b_pack_sr_at hw hkp hp hn hq2 hq47 hposq hslSvp hslPackR hslLib hp317 halign
      hx18_317 hx21_317 hx24_317 hx26_317 hx27_317 hslot2 hctrlN hctrlRA hctrlA hreal hview hbdry hconst hred hm317_ca
      hW_det hbFinal_s317 hbdry_init hbFinal_520 hC0 hfull_init
  exact ⟨sf, stA + stB, cyA + cyB, valsOut, stOut, cA.trans cB,
    hpf, hx28f, hx29f, hx30f, hrealf, hviewf, hbdryf, hconstf, hredf,
    hDout, hgdout, hlatout, hspanout, hfullout, hslotsout, hextout,
    by omega, by omega⟩

theorem w14B_mb_mono_cb {q : Nat} (hq : q ≤ 47) :
    cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV ≤ cellBareissCyc 47 W14_L_IN W14_P_WORDS W14_L_D W14_L_INV := by
  unfold cellBareissCyc; gcongr

theorem w14B_mb_mono_rw {k' : Nat} (hq : k' ≤ 47) : reverseWCyc k' W14_L_INV ≤ reverseWCyc 47 W14_L_INV := by
  unfold reverseWCyc; gcongr

theorem w14B_mb_mono_wtu {k' : Nat} (hq : k' ≤ 47) : wtuTotalCyc (w14WtuCfg k') ≤ wtuTotalCyc (w14WtuCfg 47) := by
  unfold wtuTotalCyc wtuColCyc wtuRowCyc wtuDotCyc w14WtuCfg; dsimp only; gcongr <;> first | exact le_rfl | assumption

theorem w14B_mb_mono_fe {k' : Nat} (hq : k' ≤ 47) : findExtremumCyc k' W14_L_D ≤ findExtremumCyc 47 W14_L_D := by
  unfold findExtremumCyc; gcongr

theorem w14B_mb_mono_sc {k' : Nat} (hq : k' ≤ 47) : scaleTotalCyc (w14ScaleCfg k') ≤ scaleTotalCyc (w14ScaleCfg 47) := by
  unfold scaleTotalCyc scaleIterCyc w14ScaleCfg; dsimp only; gcongr <;> first | exact le_rfl | assumption

theorem w14B_mb_mono_pl {k' : Nat} (hq : k' ≤ 47) : prepULoCyc k' W14_L_MU_LO ≤ prepULoCyc 47 W14_L_MU_LO := by
  unfold prepULoCyc; gcongr

theorem w14B_mb_mono_cr {k' : Nat} (hq : k' ≤ 47) : compRoundTotalCyc (w14CompRoundCfg k') ≤ compRoundTotalCyc (w14CompRoundCfg 47) := by
  unfold compRoundTotalCyc compRoundRowCyc compRoundOffDiagCyc compRoundAccStepCyc w14CompRoundCfg; dsimp only; gcongr

theorem w14B_mb_mono_yf {k' : Nat} (hq : k' ≤ 47) : formatYukonInputCyc k' 1 1 ≤ formatYukonInputCyc 47 1 1 := by
  unfold formatYukonInputCyc formatYukonCoreCyc formatYukonRowCyc; gcongr

theorem w14B_mb_mono_tb {k' : Nat} (hq : k' ≤ 47) : triBacksubTotalCyc (w14TriBacksubCfg k') ≤ triBacksubTotalCyc (w14TriBacksubCfg 47) := by
  unfold triBacksubTotalCyc triBacksubRowCyc triBacksubInnerCyc triBacksubDivCyc w14TriBacksubCfg; dsimp only; gcongr

theorem w14B_mb_mono_eu {n pos q : Nat} (hq : q ≤ 47) (hn : n ≤ 1024) :
    dualEuclidCyc (w14EuclidCfg n pos q) 13 ≤ dualEuclidCyc (w14EuclidCfg 1024 0 47) 13 := by
  unfold dualEuclidCyc dualGcdStepCyc dualNormRowCyc euclidRowAddmulCyc dualTop2ScanCyc w14EuclidCfg Compressor.Adapters.EuclidCfg.rowWords; dsimp only; gcongr <;> first | exact le_rfl | assumption

theorem w14B_mb_budget_mono {q n pos s_trim k' beta : Nat} (cBound : Nat → Nat)
    (hq47 : q ≤ 47) (hn : n ≤ 1024) (hs_lt : s_trim < q) (hk' : k' = q - s_trim)
    (hcMono : ∀ a b, a ≤ b → b ≤ 47 → cBound a ≤ cBound b) :
    (71 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV + q * (10 + 15 * W14_L_D)) +
      (200 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k') + findExtremumCyc k' W14_L_D +
        scaleTotalCyc (w14ScaleCfg k') + prepULoCyc k' W14_L_MU_LO +
        compRoundTotalCyc (w14CompRoundCfg k') + formatYukonInputCyc k' 1 1) +
      (12 * CellRiscv64.coreBudget + 12 * beta + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 100) +
      (120 + triBacksubTotalCyc (w14TriBacksubCfg k') +
        (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
        (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4))) +
      (200 + (28 + q * (4 + n * (15 + digit32UnpackCyc 10))) + dualEuclidCyc (w14EuclidCfg n pos q) 13 +
        (28 + q * (4 + n * (16 + (16 + 28 * 10)))) + (CapacityBudget.initCap + 19) + n * (CapacityBudget.phaseCap + 60)) ≤
      w14DualSvpBudget cBound beta := by
  have hq47' : k' ≤ 47 := by omega
  have h1 := w14B_mb_mono_cb hq47
  have h2 := w14B_mb_mono_rw hq47'
  have h3 := w14B_mb_mono_wtu hq47'
  have h4 := w14B_mb_mono_fe hq47'
  have h5 := w14B_mb_mono_sc hq47'
  have h6 := w14B_mb_mono_pl hq47'
  have h7 := w14B_mb_mono_cr hq47'
  have h8 := w14B_mb_mono_yf hq47'
  have h9 : cBound k' ≤ cBound 47 := hcMono k' 47 hq47' le_rfl
  have h10 := w14B_mb_mono_tb hq47'
  have h11 := w14B_mb_mono_eu (pos := pos) hq47 hn
  have h12 : q * (4 + n * (15 + digit32UnpackCyc 10)) ≤ 47 * (4 + 1024 * (15 + digit32UnpackCyc 10)) := by gcongr
  have h13 : q * (4 + n * (16 + (16 + 28 * 10))) ≤ 47 * (4 + 1024 * (16 + (16 + 28 * 10))) := by gcongr
  have h14 : n * (CapacityBudget.phaseCap + 60) ≤ 1024 * (CapacityBudget.phaseCap + 60) := by gcongr
  have h15 : k' * (digit32UnpackCyc 4 + 10) ≤ 47 * (digit32UnpackCyc 4 + 10) := by gcongr
  have h16 : colUpperCount k' ≤ 47 * 46 / 2 := by
    unfold colUpperCount
    exact Nat.div_le_div_right (Nat.mul_le_mul hq47' (by omega))
  have h17 : k' * (23 + 8 * 4) ≤ 47 * (23 + 8 * 4) := by gcongr
  have hLD : W14_L_D = 24 := rfl
  have h18 : q * (10 + 15 * W14_L_D) ≤ 47 * (10 + 15 * W14_L_D) := by gcongr
  have h19 : 47 * (10 + 15 * W14_L_D) = 17390 := by rw [hLD]
  unfold w14DualSvpBudget
  omega

theorem w14B_mb_budget_early {q : Nat} (cBound : Nat → Nat) (beta : Nat) (hq47 : q ≤ 47) :
    (70 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV + q * (10 + 15 * W14_L_D)) + 5 ≤ w14DualSvpBudget cBound beta ∧
    (71 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV + q * (10 + 15 * W14_L_D)) + 5 ≤ w14DualSvpBudget cBound beta := by
  have h1 := w14B_mb_mono_cb hq47
  have hLD : W14_L_D = 24 := rfl
  have h18 : q * (10 + 15 * W14_L_D) ≤ 47 * (10 + 15 * W14_L_D) := by gcongr
  have h19 : 47 * (10 + 15 * W14_L_D) = 17390 := by rw [hLD]
  unfold w14DualSvpBudget
  constructor <;> omega

theorem w14B_mb_budget_triv {q n pos s_trim k' beta st12 st3 st4 cy12 cy3 cy4 : Nat} (cBound : Nat → Nat)
    (hq47 : q ≤ 47) (hn : n ≤ 1024) (hs_lt : s_trim < q) (hk' : k' = q - s_trim)
    (hcMono : ∀ a b, a ≤ b → b ≤ 47 → cBound a ≤ cBound b)
    (hst12 : st12 ≤ (70 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV + q * (10 + 15 * W14_L_D)) +
      (200 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k') + findExtremumCyc k' W14_L_D +
        scaleTotalCyc (w14ScaleCfg k') + prepULoCyc k' W14_L_MU_LO +
        compRoundTotalCyc (w14CompRoundCfg k') + formatYukonInputCyc k' 1 1))
    (hcy12 : cy12 ≤ (71 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV + q * (10 + 15 * W14_L_D)) +
      (200 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k') + findExtremumCyc k' W14_L_D +
        scaleTotalCyc (w14ScaleCfg k') + prepULoCyc k' W14_L_MU_LO +
        compRoundTotalCyc (w14CompRoundCfg k') + formatYukonInputCyc k' 1 1))
    (hst3 : st3 ≤ 12 * CellRiscv64.coreBudget + 12 * beta + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 100)
    (hcy3 : cy3 ≤ 12 * CellRiscv64.coreBudget + 12 * beta + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 100)
    (hst4 : st4 ≤ 120 + triBacksubTotalCyc (w14TriBacksubCfg k') +
        (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
        (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4)))
    (hcy4 : cy4 ≤ 120 + triBacksubTotalCyc (w14TriBacksubCfg k') +
        (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
        (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4))) :
    st12 + st3 + st4 + 5 ≤ w14DualSvpBudget cBound beta ∧ cy12 + cy3 + cy4 + 5 ≤ w14DualSvpBudget cBound beta := by
  have hm := w14B_mb_budget_mono (n := n) (pos := pos) cBound hq47 hn hs_lt hk' hcMono (beta := beta)
  have hx : 0 ≤ 200 + (28 + q * (4 + n * (15 + digit32UnpackCyc 10))) + dualEuclidCyc (w14EuclidCfg n pos q) 13 +
        (28 + q * (4 + n * (16 + (16 + 28 * 10)))) + (CapacityBudget.initCap + 19) + n * (CapacityBudget.phaseCap + 60) := Nat.zero_le _
  have hy : 200 ≤ 200 + (28 + q * (4 + n * (15 + digit32UnpackCyc 10))) + dualEuclidCyc (w14EuclidCfg n pos q) 13 +
        (28 + q * (4 + n * (16 + (16 + 28 * 10)))) + (CapacityBudget.initCap + 19) + n * (CapacityBudget.phaseCap + 60) := by omega
  constructor <;> omega

theorem w14B_mb_budget_full {q n pos s_trim k' beta st12 st3 st4 st5 cy12 cy3 cy4 cy5 : Nat} (cBound : Nat → Nat)
    (hq47 : q ≤ 47) (hn : n ≤ 1024) (hs_lt : s_trim < q) (hk' : k' = q - s_trim)
    (hcMono : ∀ a b, a ≤ b → b ≤ 47 → cBound a ≤ cBound b)
    (hst12 : st12 ≤ (70 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV + q * (10 + 15 * W14_L_D)) +
      (200 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k') + findExtremumCyc k' W14_L_D +
        scaleTotalCyc (w14ScaleCfg k') + prepULoCyc k' W14_L_MU_LO +
        compRoundTotalCyc (w14CompRoundCfg k') + formatYukonInputCyc k' 1 1))
    (hcy12 : cy12 ≤ (71 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV + q * (10 + 15 * W14_L_D)) +
      (200 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k') + findExtremumCyc k' W14_L_D +
        scaleTotalCyc (w14ScaleCfg k') + prepULoCyc k' W14_L_MU_LO +
        compRoundTotalCyc (w14CompRoundCfg k') + formatYukonInputCyc k' 1 1))
    (hst3 : st3 ≤ 12 * CellRiscv64.coreBudget + 12 * beta + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 100)
    (hcy3 : cy3 ≤ 12 * CellRiscv64.coreBudget + 12 * beta + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 100)
    (hst4 : st4 ≤ 120 + triBacksubTotalCyc (w14TriBacksubCfg k') +
        (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
        (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4)))
    (hcy4 : cy4 ≤ 120 + triBacksubTotalCyc (w14TriBacksubCfg k') +
        (30 + k' * (23 + 8 * 4) + colUpperCount k' * (25 + 19 * 4)) +
        (11 + 6 * (s_trim * 4) + 8 * (k' * 4)) + (7 + 7 * ((q - 1) * 4)))
    (hst5 : st5 ≤ 200 + (28 + q * (4 + n * (15 + digit32UnpackCyc 10))) + dualEuclidCyc (w14EuclidCfg n pos q) 13 +
        (28 + q * (4 + n * (16 + (16 + 28 * 10)))) + (CapacityBudget.initCap + 19) + n * (CapacityBudget.phaseCap + 60))
    (hcy5 : cy5 ≤ 200 + (28 + q * (4 + n * (15 + digit32UnpackCyc 10))) + dualEuclidCyc (w14EuclidCfg n pos q) 13 +
        (28 + q * (4 + n * (16 + (16 + 28 * 10)))) + (CapacityBudget.initCap + 19) + n * (CapacityBudget.phaseCap + 60)) :
    st12 + st3 + st4 + st5 ≤ w14DualSvpBudget cBound beta ∧ cy12 + cy3 + cy4 + cy5 ≤ w14DualSvpBudget cBound beta := by
  have hm := w14B_mb_budget_mono (n := n) (pos := pos) cBound hq47 hn hs_lt hk' hcMono (beta := beta)
  constructor <;> omega

theorem w14B_mb_hfull0 {n pos q s_trim : Nat} {st0 : Core.State n n} {C : ℝ}
    (hbdry : TargetBounds.Boundary st0) (hposq : pos + q ≤ n) (hseq : s_trim = q - 1) (hq2 : 2 ≤ q) (hC1 : 1 ≤ C)
    (htail : ∀ j : Fin q, j.val < s_trim →
      C * (hostBlockR st0 pos q hposq j j) ^ 2 ≤
        (hostBlockR st0 pos q hposq ⟨q - 1, by omega⟩ ⟨q - 1, by omega⟩) ^ 2) :
    ∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
        (caBSq st0 pos (q - 1))⁻¹ ≤ C * ‖action ((hostBlockR st0 pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2 := by
  let A := hostBlockR st0 pos q hposq
  have hinv := inv_isUpperTriangular_and_diag A (hostBlockR_isUpperTriangular st0 pos q hposq)
    (fun i => (hostBlockR_diag_sq hbdry hposq i).1.ne')
  intro y_full hyf_nz
  have hex : ∃ m : ℕ, ∃ hm : m < q, y_full ⟨m, hm⟩ ≠ 0 := by obtain ⟨r, hr⟩ := hyf_nz; exact ⟨r.val, r.isLt, hr⟩
  let j0 := Nat.find hex
  obtain ⟨hj0_lt, hj0_nz⟩ := Nat.find_spec hex
  have hj0_min : ∀ m (hm : m < j0), y_full ⟨m, by omega⟩ = 0 := fun m hm => by
    by_contra hnz; exact Nat.find_min hex hm ⟨by omega, hnz⟩
  have hfull_ge : (caBSq st0 pos j0)⁻¹ ≤ ‖action (A⁻¹)ᵀ (intCoords y_full)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsingle := Finset.single_le_sum (f := fun i : Fin q => (action (A⁻¹)ᵀ (intCoords y_full) i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨j0, hj0_lt⟩ : Fin q))
    have hent : action (A⁻¹)ᵀ (intCoords y_full) ⟨j0, hj0_lt⟩ = (A ⟨j0, hj0_lt⟩ ⟨j0, hj0_lt⟩)⁻¹ * (y_full ⟨j0, hj0_lt⟩ : ℝ) := by
      rw [action_apply, Finset.sum_eq_single ⟨j0, hj0_lt⟩]
      · rw [Matrix.transpose_apply, hinv.2]; rfl
      · intro r _ hr
        by_cases hlt : r.val < j0
        · simp [intCoords, hj0_min r.val hlt]
        · rw [Matrix.transpose_apply, hinv.1 (Fin.mk_lt_mk.mpr (by have : r.val ≠ j0 := fun h => hr (Fin.ext h); omega)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hent, mul_pow, inv_pow, (hostBlockR_diag_sq hbdry hposq ⟨j0, hj0_lt⟩).2] at hsingle
    have hy1 : (1 : ℝ) ≤ (y_full ⟨j0, hj0_lt⟩ : ℝ) ^ 2 := by
      have : (1 : Int) ≤ (y_full ⟨j0, hj0_lt⟩) ^ 2 := by have := Int.one_le_abs hj0_nz; nlinarith [sq_abs (y_full ⟨j0, hj0_lt⟩)]
      exact_mod_cast this
    have hbp : 0 < caBSq st0 pos j0 := by rw [← (hostBlockR_diag_sq hbdry hposq ⟨j0, hj0_lt⟩).2]; exact pow_pos (hostBlockR_diag_sq hbdry hposq _).1 2
    exact (le_mul_of_one_le_right (inv_nonneg.mpr hbp.le) hy1).trans hsingle
  by_cases hje : j0 = q - 1
  · rw [hje] at hfull_ge
    have hbp : 0 < caBSq st0 pos (q - 1) := by rw [← (hostBlockR_diag_sq hbdry hposq ⟨q - 1, by omega⟩).2]; exact pow_pos (hostBlockR_diag_sq hbdry hposq _).1 2
    exact (le_mul_of_one_le_left (inv_nonneg.mpr hbp.le) hC1).trans (mul_le_mul_of_nonneg_left hfull_ge (by linarith))
  · have ht := htail ⟨j0, hj0_lt⟩ (by show j0 < s_trim; omega)
    rw [(hostBlockR_diag_sq hbdry hposq ⟨j0, hj0_lt⟩).2, (hostBlockR_diag_sq hbdry hposq ⟨q - 1, by omega⟩).2] at ht
    have hp0 : 0 < caBSq st0 pos j0 := by rw [← (hostBlockR_diag_sq hbdry hposq ⟨j0, hj0_lt⟩).2]; exact pow_pos (hostBlockR_diag_sq hbdry hposq _).1 2
    have hpq : 0 < caBSq st0 pos (q - 1) := by rw [← (hostBlockR_diag_sq hbdry hposq ⟨q - 1, by omega⟩).2]; exact pow_pos (hostBlockR_diag_sq hbdry hposq _).1 2
    have hcomp : (caBSq st0 pos (q - 1))⁻¹ ≤ (caBSq st0 pos j0)⁻¹ := by
      have hle : caBSq st0 pos j0 ≤ caBSq st0 pos (q - 1) := by
        have h1 := mul_le_mul_of_nonneg_right hC1 hp0.le
        linarith
      exact (inv_le_inv₀ hpq hp0).mpr hle
    exact hcomp.trans ((le_mul_of_one_le_left (inv_nonneg.mpr hp0.le) hC1).trans (mul_le_mul_of_nonneg_left hfull_ge (by linarith)))

theorem w14B_mb_idx_lt {i j k' : Nat} (hi : i < k') (hj : j < k') (hk : k' ≤ 47) : i * k' + j < 47 * 47 := by
  have h1 : (i + 1) * k' ≤ k' * k' := Nat.mul_le_mul_right k' (Nat.succ_le_of_lt hi)
  have h2 : k' * k' ≤ 47 * 47 := Nat.mul_le_mul hk hk
  rw [Nat.succ_mul] at h1
  omega

theorem w14B_mb_Z_eq {s2 s3 : State} {heap1 n k' : Nat} (hk : k' ≤ 47)
    (h : ∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
      (addr < caPtr heap1 CA_REGSAVE_OFF ∨ caPtr heap1 CA_REGSAVE_OFF + 72 ≤ addr) →
      (addr < caPtr heap1 CA_YUKON_OUT_OFF ∨ caPtr heap1 CA_YUKON_OUT_OFF + 32 * k' ≤ addr) →
      (addr < caPtr heap1 CA_COMP_SCR_OFF ∨ caPtr heap1 CA_COMP_SCR_OFF + 8 * (k' * k') ≤ addr) →
      (addr < caPtr heap1 CA_B_BLOCK_OFF ∨ caPtr heap1 CA_B_BLOCK_OFF + 8 * (n * n * W14_L_B) ≤ addr) →
      (addr < caPtr heap1 CA_HOST_SAVE_OFF ∨ caPtr heap1 CA_HOST_SAVE_OFF + 1320 ≤ addr) →
      rdW s3 addr = rdW s2 addr)
    (i j : Fin k') :
    getS s3 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 =
      getS s2 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 := by
  have hij := w14B_mb_idx_lt i.isLt j.isLt hk
  exact getS_congr_ptr fun l hl => h _
      (by dsimp only [CompRoundMem.zEntry, w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_Z_PRIME_OFF W14_L_Z; omega)
      (by dsimp only [CompRoundMem.zEntry, w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_Z_PRIME_OFF COMP_ARENA_BYTES W14_L_Z; omega)
      (Or.inr (by dsimp only [CompRoundMem.zEntry, w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_Z_PRIME_OFF CA_REGSAVE_OFF W14_L_Z; omega))
      (Or.inl (by dsimp only [CompRoundMem.zEntry, w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_Z_PRIME_OFF CA_YUKON_OUT_OFF W14_L_Z; omega))
      (Or.inl (by dsimp only [CompRoundMem.zEntry, w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_Z_PRIME_OFF CA_COMP_SCR_OFF W14_L_Z; omega))
      (Or.inl (by dsimp only [CompRoundMem.zEntry, w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_Z_PRIME_OFF CA_B_BLOCK_OFF W14_L_Z; omega))
      (Or.inl (by dsimp only [CompRoundMem.zEntry, w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_Z_PRIME_OFF CA_HOST_SAVE_OFF W14_L_Z; omega))

theorem w14B_mb_U_eq {s2 s3 : State} {heap1 n k' : Nat} (hk : k' ≤ 47) (hh8 : heap1 % 8 = 0)
    (hlt64 : w14Heap2 heap1 ≤ 2 ^ 64)
    (h : ∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
      (addr < caPtr heap1 CA_REGSAVE_OFF ∨ caPtr heap1 CA_REGSAVE_OFF + 72 ≤ addr) →
      (addr < caPtr heap1 CA_YUKON_OUT_OFF ∨ caPtr heap1 CA_YUKON_OUT_OFF + 32 * k' ≤ addr) →
      (addr < caPtr heap1 CA_COMP_SCR_OFF ∨ caPtr heap1 CA_COMP_SCR_OFF + 8 * (k' * k') ≤ addr) →
      (addr < caPtr heap1 CA_B_BLOCK_OFF ∨ caPtr heap1 CA_B_BLOCK_OFF + 8 * (n * n * W14_L_B) ≤ addr) →
      (addr < caPtr heap1 CA_HOST_SAVE_OFF ∨ caPtr heap1 CA_HOST_SAVE_OFF + 1320 ≤ addr) →
      rdW s3 addr = rdW s2 addr) :
    readUnitUpperH16Mat s3 (caPtr heap1 CA_U_H16_OFF) k' = readUnitUpperH16Mat s2 (caPtr heap1 CA_U_H16_OFF) k' := by
  ext i j; unfold readUnitUpperH16Mat; dsimp only [Matrix.of_apply]
  split_ifs with hij hlt
  · rfl
  · unfold getH16; congr 1
    have hidx_lt : colUpperIdx i.val j.val < colUpperCount k' := colUpperIdx_lt hlt j.isLt
    have hcnt_le : colUpperCount k' ≤ 47 * 46 / 2 := by
      unfold colUpperCount
      exact Nat.div_le_div_right (Nat.mul_le_mul hk (by omega))
    have hmod8 : caPtr heap1 CA_U_H16_OFF % 8 = 0 := by unfold caPtr CA_U_H16_OFF; have := ca_base_off_mod8; omega
    have halign_eq : (caPtr heap1 CA_U_H16_OFF + 2 * colUpperIdx i.val j.val) / 8 * 8 =
        caPtr heap1 CA_U_H16_OFF + (2 * colUpperIdx i.val j.val) / 8 * 8 := by omega
    have hA : caPtr heap1 CA_U_H16_OFF + 2 * colUpperIdx i.val j.val < w14Heap2 heap1 := by
      unfold w14Heap2 HEAP2_OFF caPtr CA_U_H16_OFF COMP_ARENA_BYTES; omega
    have hA64 : caPtr heap1 CA_U_H16_OFF + 2 * colUpperIdx i.val j.val < 2 ^ 64 := by omega
    have key : rdW s3 ((caPtr heap1 CA_U_H16_OFF + 2 * colUpperIdx i.val j.val) / 8 * 8) =
        rdW s2 ((caPtr heap1 CA_U_H16_OFF + 2 * colUpperIdx i.val j.val) / 8 * 8) := by
      rw [halign_eq]
      exact h _
        (by unfold caPtr CA_U_H16_OFF; omega)
        (by unfold caPtr CA_U_H16_OFF COMP_ARENA_BYTES; omega)
        (Or.inr (by unfold caPtr CA_U_H16_OFF CA_REGSAVE_OFF; omega))
        (Or.inl (by unfold caPtr CA_U_H16_OFF CA_YUKON_OUT_OFF; omega))
        (Or.inl (by unfold caPtr CA_U_H16_OFF CA_COMP_SCR_OFF; omega))
        (Or.inl (by unfold caPtr CA_U_H16_OFF CA_B_BLOCK_OFF; omega))
        (Or.inl (by unfold caPtr CA_U_H16_OFF CA_HOST_SAVE_OFF; omega))
    unfold rdH MachineState.getHalfword
    rw [svpB_alignToDword_ofNat hA64, svpB_byteOffset_ofNat hA64]
    have key' : s3.getMem (BitVec.ofNat 64 ((caPtr heap1 CA_U_H16_OFF + 2 * colUpperIdx i.val j.val) / 8 * 8)) =
        s2.getMem (BitVec.ofNat 64 ((caPtr heap1 CA_U_H16_OFF + 2 * colUpperIdx i.val j.val) / 8 * 8)) := key
    rw [key']
  · rfl

theorem w14B_mb_ctrl_ne {off : Nat}
    (hnc : ∀ c ∈ [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_DP_SSTART, CTRL_DP_SVP_RA, CTRL_DP_KP, CTRL_DP_SR_I], off ≠ c * 8) :
    off ≠ 296 ∧ off ≠ 304 ∧ off ≠ 336 := by
  have h1 := hnc CTRL_DP_SSTART (by simp)
  have h2 := hnc CTRL_DP_SVP_RA (by simp)
  have h3 := hnc CTRL_DP_KP (by simp)
  unfold CTRL_DP_SSTART at h1
  unfold CTRL_DP_SVP_RA at h2
  unfold CTRL_DP_KP at h3
  omega

theorem w14B_mb_ext_sub (a b c e x y z : Nat) :
    ∀ w ∈ [a, b, c, e], w ∈ [a, b, c, x, y, z, e] := by
  intro w hw
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw ⊢
  tauto

theorem w14B_mb_heap_bound {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) :
    w6Heap cfg1 p k a b + 297267280648 ≤ 2 ^ 64 := by
  have h := hw.w14_space_lt hkp hp
  rw [w14TotalScratchBytes_val] at h
  exact h

theorem w14B_mb_addr_facts {heap1 addr : Nat} (h2 : addr < heap1 + CellLayout64.scratchBytes) :
    addr < heap1 + W6_BASE_OFF ∧ addr < caPtr heap1 0 ∧ addr < caPtr heap1 CA_YUKON_OUT_OFF ∧ addr < w14Heap2 heap1 := by
  have hsb : CellLayout64.scratchBytes = 297132359760 := (by decide)
  have hb : W6_BASE_OFF = 297132359760 := rfl
  have hc : CA_BASE_OFF = 297175005960 := ca_base_off_val
  have hd : HEAP2_OFF = 297267280648 := heap2_off_val
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · unfold caPtr; omega
  · unfold caPtr CA_YUKON_OUT_OFF; omega
  · unfold w14Heap2; omega

/-- **Master End-to-End Execution Theorem for `fn_dual_svp_modeB(pos, q)` (`0..347` → `retPC`):**
Unifies Stage 1 (`CellBareiss` + `s_trim`, incl. `k' < 2` early exit), Stage 2 (Mode B compression),
Stage 3 (zero-`heap2` in-place nested primal solver), Stage 4 (`triBacksub` + `dualLiftModeB` + `dualZeroPad` +
`isTrivialDual`, incl. trivial early exit), and Stage 5 (unpack + Sorting-GCD `dualEuclid` + pack +
`fn_call_init` + `sr_loop`) into ONE self-contained theorem with universal full-block dual-SVP at
`η = 2^{-30}` (`C = ((1+η)/(1-η))^2 * (1 + 1/16384) ≤ exp(4096 / D24)`)! -/
theorem w14_dual_svp_modeB_at {maxDim S a b p k n pos q bMax : Nat} {cfg1 : W6Config}
    {cBound : Nat → Nat} {st0 : Core.State n n} {vals0 : Heap} {s0 : State} {retPC : Word}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hq2 : 2 ≤ q) (hq47 : q ≤ 47) (hqMax : q ≤ bMax) (hbMax : bMax ≤ cfg1.beta)
    (hposq : pos + q ≤ n)
    (hcMono : ∀ a b, a ≤ b → b ≤ 47 → cBound a ≤ cBound b)
    (hChild : ∀ k', 2 ≤ k' → k' ≤ q → W6ChildSpec cfg1 maxDim (w14TightS maxDim cfg1 a b) a b p k k' 0 bMax cBound)
    (hslTramp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTramp) w14TrampCode)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp))
    (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hctrlA : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_DP_A) = BitVec.ofNat 64 pos)
    (hctrlQ : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_DP_Q) = BitVec.ofNat 64 q)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) cfg1.beta)
    (hred : PrefixSizeReduced st0.b (pos + q))
    (hceil : ∀ j < n, caBSq st0 0 j ≤ (2 : ℝ) ^ (1020 : Nat))
    (hfloor : ∀ t < q, ((2 : ℝ) ^ (245 : Nat))⁻¹ ≤ caBSq st0 pos t)
    (hlll : ∀ t, t + 1 < q → caBSq st0 pos t ≤ (100 / 74 : ℝ) * caBSq st0 pos (t + 1)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let η : ℝ := (2 : ℝ) ^ (-30 : Int)
    let C : ℝ := ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384)
    ∃ sf st cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s0 sf st cy ∧
      sf.pc = retPC ∧
      sf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      sf.getReg .x30 = BitVec.ofNat 64 n ∧
      Realizes sf heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + q) ∧
      (∀ j : Fin (n + 1), (j.val ≤ pos ∨ pos + q ≤ j.val) → D stOut j = D st0 j) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ bound (hb1 : pos + q ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos) (by omega)) ∧
      (∀ y_full : Fin q → ℤ, (∃ r : Fin q, y_full r ≠ 0) →
        (caBSq stOut pos (q - 1))⁻¹ ≤ C * ‖action ((hostBlockR stOut pos q hposq)⁻¹)ᵀ (intCoords y_full)‖ ^ 2) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress heap1 slot) = s0.getMem (slotAddress heap1 slot)) ∧
      W14ExtraPreservedCore heap1 s0 sf
        [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_DP_SSTART, CTRL_DP_SVP_RA, CTRL_DP_KP, CTRL_DP_SR_I] ∧
      st ≤ w14DualSvpBudget cBound cfg1.beta ∧
      cy ≤ w14DualSvpBudget cBound cfg1.beta := by
  intro heap1 regs1 η C
  have hsb : CellLayout64.scratchBytes = 297132359760 := (by decide)
  have hh1 : heap1 = w6Heap cfg1 p k a b := rfl
  have htotS := w14TotalScratchBytes_val
  have hexb : W6_EXTRA_BYTES = 621240 := by decide
  have hMQ : W14_MAX_Q = 180 := rfl
  have hLY : W14_L_Y = 4 := rfl
  have hLB : W14_L_B = 10 := rfl
  have hHB : heap1 + 297267280648 ≤ 2 ^ 64 := w14B_mb_heap_bound hw hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hlogd_val : W6_LOGD_OFF = 1280 := rfl
  have hce_val : W6_CE_OFF = 9480 := rfl
  have hb_val : W6_B_OFF = 10928 := rfl
  have hcore_ext : ∀ off, (off < W6_LOGD_OFF ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) → off + 8 ≤ W6_EXTRA_BYTES :=
    fun off hcore => by omega
  have hlt64_ctrl : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    simp only [heap1, w6Heap, w14TotalScratchBytes, W6_BASE2_OFF, HEAP2_OFF, COMP_ARENA_BYTES, CA_BASE_OFF, W6_BASE_OFF] at hsp_lt ⊢
    rw [hw.hoff0, Nat.add_zero]; omega
  have hctrlN_rd : rdW s0 (heap1 + W6_BASE_OFF + 48) = BitVec.ofNat 64 n := by
    rw [w6CtrlAddr_eq] at hctrlN; exact hctrlN
  have hctrlA_rd : rdW s0 (heap1 + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos := by
    rw [w6CtrlAddr_eq] at hctrlA; exact hctrlA
  have hctrlQ_rd : rdW s0 (heap1 + W6_BASE_OFF + 328) = BitVec.ofNat 64 q := by
    rw [w6CtrlAddr_eq] at hctrlQ; exact hctrlQ
  -- Stage 1 (`0..58 → 59 or 343`):
  obtain ⟨s1, s_trim, r1, hs_lt, hp1, hx10_1, hx11_1, hx24_1, hx26_1, hx27_1, hra1, hs_1, hkp_1, hmem1, hD1, hMU1, hlt1, hge1⟩ :=
    w14_dual_svp_stage1_at hw hkp hp hn hq2 (by unfold W14_MAX_Q; omega) hposq hslSvp hslLib
      hpc hra hx28 hx29 hctrlA hctrlQ hreal hview hbdry hred hceil
  have hstrim_lt : ∀ i (hi : i < s_trim),
      2 * bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩) (st0.d.get ⟨pos + i, by omega⟩) <
        bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + (q - 1) + 1, by omega⟩) (st0.d.get ⟨pos + (q - 1), by omega⟩) :=
    fun i hi => by have h := hlt1 i hi; rw [hD1 i (by omega), hD1 (q - 1) (by omega)] at h; exact h
  -- Helper: any state `u` agreeing with `s0` on `[heap1, w6Base1 + W6_EXTRA_BYTES) \ {296, 304, 336}` preserves `Realizes`, `slots`, and `ctrl`!
  have hs1_out_ctrl : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ 296 → off ≠ 304 → off ≠ 336 →
      rdW s1 (heap1 + W6_BASE_OFF + off) = rdW s0 (heap1 + W6_BASE_OFF + off) := fun off hoff h1 h2 h3 =>
    hmem1 _ (hlt64_ctrl off hoff) (by omega) (by omega) (by omega) (by left; simp only [caPtr, CA_BASE_OFF, W6_BASE_OFF, W6_EXTRA_BYTES] at hoff ⊢; omega)
  have hs1_cell_eq : ∀ a : Word, a.toNat < heap1 + CellLayout64.scratchBytes → s1.getMem a = s0.getMem a := fun a ha => by
    have h1 := hmem1 a.toNat a.isLt (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega)
      (by left; unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega)
    unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
  have hs1_real : Realizes s1 heap1 vals0 := by
    intro cell hpl; have hhold := hreal cell hpl
    have hfr : CellHeap64.Frame s0 s1 heap1 cell := fun idx hidx =>
      hs1_cell_eq _ (w14_wordAddress_bounds hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2).2
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  have hs1_slot : ∀ sl < 64, s1.getMem (slotAddress heap1 sl) = s0.getMem (slotAddress heap1 sl) := fun sl hsl =>
    hs1_cell_eq _ (by
      unfold slotAddress; rw [bv64_toNat_eq (by omega)]
      have : CellLayout64.scratchBytes = 297132359760 := (by decide); omega)
  have hC1 : 1 ≤ C := by dsimp only [C, η]; norm_num
  have hC101 : C ≤ 101 / 100 := by dsimp only [C, η]; norm_num
  -- Branch 1: `q - s_trim < 2` (i.e. `s_trim = q - 1` → early exit via `343..347`!)
  by_cases hk2 : q - s_trim < 2
  · rw [if_pos hk2] at hp1
    have hseq : s_trim = q - 1 := by omega
    obtain ⟨sf, rEpi, hpf, hmf, hx28_f, hx29_f, hx30_f⟩ :=
      w14_svp_epilogue_at hw hkp hp hslSvp hp1 hx26_1 hx27_1
        ((hs1_out_ctrl 48 (by decide) (by decide) (by decide) (by decide)).trans hctrlN_rd) hra1 halign
    obtain ⟨st1, cy1, c1, hst1, hcy1⟩ := guardedRunsLe_to_cps (r1.thenDo (GuardedRunsLe.of_exact rEpi))
    -- Pure math: since `s_trim = q - 1`, `∀ j < q - 1, C * b_j ≤ b_{q-1}` immediately gives universal dual-SVP on `st0`!
    have htail := w14_strim_tail_of_bareiss hbdry hposq hs_lt hfloor hstrim_lt hC101
    have hfull0 := w14B_mb_hfull0 (C := C) hbdry hposq hseq hq2 hC1 htail
    refine ⟨sf, st1, cy1, vals0, st0, c1, hpf, hx28_f, hx29_f, hx30_f,
      realizes_of_memory hs1_real hmf, hview, hbdry, hconst, hred,
      fun _ _ => rfl, rfl, fun _ => Iff.rfl, fun bound hb1 hb2 => BlockSubspaceSpan.refl st0.b pos (bound - pos) (by omega), hfull0,
      fun sl hsl => by rw [show sf.getMem _ = s1.getMem _ by unfold MachineState.getMem; rw [hmf]]; exact hs1_slot sl (by simp at hsl; omega),
      fun off hcore hal hnc => by
        rw [show sf.getMem _ = s1.getMem _ by unfold MachineState.getMem; rw [hmf]]
        exact hs1_out_ctrl off (hcore_ext off hcore)
          (w14B_mb_ctrl_ne hnc).1 (w14B_mb_ctrl_ne hnc).2.1 (w14B_mb_ctrl_ne hnc).2.2,
      hst1.trans (w14B_mb_budget_early cBound cfg1.beta hq47).1, hcy1.trans (w14B_mb_budget_early cBound cfg1.beta hq47).2⟩
  -- Branch 2: `2 ≤ q - s_trim`: run Stage 2 → Stage 3 → Stage 4 → (trivial exit OR Stage 5)!
  rw [if_neg hk2] at hp1
  have hk2' : 2 ≤ q - s_trim := by omega
  let k' := q - s_trim
  -- Stage 2 (`59..189 → 190`):
  obtain ⟨s2, s_sc, D'_hat, E_fp, F_eff, r2, hp2, hx8_2, hx9_2, hx18_2, hx24_2, hx26_2, hx27_2, hm2_ca, hs_pos,
          hZtri2, hZdet2, hZbd2, hZdiag2, hZoff2, hUdet2, hinZ2, hDhat2, hZfact2, hEfp2, hFeff2⟩ :=
    w14_dual_svp_stage2_at hw hkp hp hn (by omega) hposq hs_lt hk2' hslSvp hslLib hbdry hred hfloor hlll hp1
      hx10_1 hx11_1 hx24_1 hx26_1 hx27_1 ((hs1_out_ctrl 328 (by decide) (by decide) (by decide) (by decide)).trans hctrlQ_rd) hD1 hMU1 hge1
  have hs2_real : Realizes s2 heap1 vals0 := by
    intro cell hpl; have hhold := hs1_real cell hpl
    have hfr : CellHeap64.Frame s1 s2 heap1 cell := fun idx hidx => by
      have hlt := (w14_wordAddress_bounds hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2).2
      have h1 := hm2_ca _ (cell.wordAddress heap1 idx).isLt (Or.inl (w14B_mb_addr_facts hlt).2.1)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  have hs2_slot : ∀ sl < 64, s2.getMem (slotAddress heap1 sl) = s0.getMem (slotAddress heap1 sl) := fun sl hsl => by
    have hto : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
      unfold slotAddress; rw [bv64_toNat_eq (by omega)]
    have h1 := hm2_ca (slotAddress heap1 sl).toNat (slotAddress heap1 sl).isLt
      (Or.inl (w14B_mb_addr_facts (by omega)).2.1)
    have h1' : s2.getMem (slotAddress heap1 sl) = s1.getMem (slotAddress heap1 sl) := by
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact h1'.trans (hs1_slot sl hsl)
  have hs2_ce : W6CEValid s2 heap1 cfg1.beta := fun r hr1 hr2 => by
    unfold w6CEAddr w6Addr
    have hoff : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by omega
    have h1 := hm2_ca _ (hlt64_ctrl _ hoff) (Or.inl (by unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega))
    have h2 := hs1_out_ctrl (W6_CE_OFF + r * 8) hoff (by omega) (by omega) (by omega)
    unfold rdW at h1 h2
    exact (h1.trans h2).trans (hce r hr1 hr2)
  -- Stage 3 (`190..194 → 217`): zero-`heap2` in-place nested primal solver!
  obtain ⟨s3, st3, cy3, valsRest, c3, hp3, hx28_3, hx29_3, hx30_3,
          hrealRest, hviewRest, hconstRest, hslots3, hextra3, hca3, ⟨z, hz_nz, hv_mem3, hsvp3⟩, hst3, hcy3⟩ :=
    w14_dual_svp_stage3_at hw hkp hp (by omega) hn hk2' (by omega) (by unfold W14_MAX_Q; omega) hbMax (hChild k' hk2' (by omega))
      hslNest hslLib.slUnpack hslLib.slPack hslUnpkR hslPackR hslSvp _ hZdet2 hZtri2 hZbd2
      st0 vals0 s2 hp2 hx9_2 hx26_2 hx27_2 ((hs2_slot 2 (by decide)).trans hslot2)
      hs2_real hview hbdry hconst hs2_ce hinZ2
  have hs3_ctrl : ∀ off, (off < W6_LOGD_OFF ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) → off % 8 = 0 →
      rdW s3 (heap1 + W6_BASE_OFF + off) = rdW s1 (heap1 + W6_BASE_OFF + off) := fun off hcore hal => by
    have h1 : s3.getMem (w6Addr heap1 off) = s2.getMem (w6Addr heap1 off) := hextra3 off hcore hal (by simp)
    unfold w6Addr at h1
    change s3.getMem (BitVec.ofNat 64 (heap1 + W6_BASE_OFF + off)) = s1.getMem (BitVec.ofNat 64 (heap1 + W6_BASE_OFF + off))
    rw [h1]
    exact hm2_ca _ (hlt64_ctrl off (hcore_ext off hcore)) (Or.inl (by unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega))
  have hk'47 : k' ≤ 47 := by omega
  have hs3_Z_eq : ∀ i j : Fin k',
      getS s3 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 =
      getS s2 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 :=
    fun i j => w14B_mb_Z_eq hk'47 hca3 i j
  have hh8 : heap1 % 8 = 0 := w6Heap_aligned cfg1 (by simp [hw.hoff0]) p k a b
  have hH2 : w14Heap2 heap1 ≤ 2 ^ 64 := by
    have : HEAP2_OFF = 297267280648 := heap2_off_val
    unfold w14Heap2; omega
  have hs3_U_eq : readUnitUpperH16Mat s3 (caPtr heap1 CA_U_H16_OFF) k' = readUnitUpperH16Mat s2 (caPtr heap1 CA_U_H16_OFF) k' :=
    w14B_mb_U_eq hk'47 hh8 hH2 hca3
  have hZmat_eq : (Matrix.of fun i j : Fin k' => getS s3 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1) =
      (Matrix.of fun i j : Fin k' => getS s2 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1) := by
    ext i j; exact hs3_Z_eq i j
  -- Stage 4 (`217..275 → 276 or 343`):
  obtain ⟨s4, r4, hp4, hx18_4, hx24_4, hx26_4, hx27_4, hm4_ca, hypad4, hypad_nz4, hypad_umax4, hypad_svp4, htriv_math4⟩ :=
    w14_dual_svp_stage4_at (s217 := s3) (s_sc := s_sc) (D'_hat := D'_hat) (E_fp := E_fp) (F_eff := F_eff) (z := z) hw hkp hp hn hq47 hposq hs_lt hk2' hslSvp hslLib hbdry hred hfloor hlll hstrim_lt
      hp3 hx28_3 hx29_3
      ((hs3_ctrl 296 (Or.inl (by decide)) (by decide)).trans hs_1)
      ((hs3_ctrl 336 (Or.inl (by decide)) (by decide)).trans hkp_1)
      ((hs3_ctrl 328 (Or.inl (by decide)) (by decide)).trans ((hs1_out_ctrl 328 (by decide) (by decide) (by decide) (by decide)).trans hctrlQ_rd))
      hs_pos (by rw [hZmat_eq]; exact hZtri2) (fun i j => by rw [hs3_Z_eq i j]; exact hZbd2 i j)
      (fun i => by rw [hs3_Z_eq i i]; exact hZdiag2 i) (fun i j h => by rw [hs3_Z_eq i j, hs3_Z_eq i i]; exact hZoff2 i j h)
      (by rw [hs3_U_eq]; exact hUdet2) (by rw [hs3_U_eq]; exact hDhat2) (by rw [hZmat_eq]; exact hZfact2)
      hEfp2 hFeff2 hz_nz
      (fun i hi => (hv_mem3 i hi).trans (Finset.sum_congr rfl fun j _ => by rw [hs3_Z_eq ⟨i, hi⟩ j]; try rfl))
      (fun c hc => by
        have h1 := hsvp3 c hc
        have heq1 : (fun i : Fin k' => ∑ j : Fin k', getS s3 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 * z j) =
            (fun i : Fin k' => ∑ j : Fin k', getS s2 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 * z j) := by
          funext i; exact Finset.sum_congr rfl fun j _ => by rw [hs3_Z_eq i j]
        have heq2 : (fun i : Fin k' => ∑ j : Fin k', getS s3 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 * c j) =
            (fun i : Fin k' => ∑ j : Fin k', getS s2 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 * c j) := by
          funext i; exact Finset.sum_congr rfl fun j _ => by rw [hs3_Z_eq i j]
        rw [heq1, heq2]; exact h1)
  have hs4_ctrl : ∀ off, (off < W6_LOGD_OFF ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) → off % 8 = 0 →
      rdW s4 (heap1 + W6_BASE_OFF + off) = rdW s1 (heap1 + W6_BASE_OFF + off) := fun off hcore hal =>
    (hm4_ca _ (hlt64_ctrl off (hcore_ext off hcore)) (Or.inl (by unfold caPtr CA_BASE_OFF W6_BASE_OFF; omega))).trans (hs3_ctrl off hcore hal)
  have hs4_real : Realizes s4 heap1 valsRest := by
    intro cell hpl; have hhold := hrealRest cell hpl
    have hfr : CellHeap64.Frame s3 s4 heap1 cell := fun idx hidx => by
      have hhf := (hw.hs1.layout_facts hkp hp).2.2.2.2
      obtain ⟨_, hlt⟩ := w14_wordAddress_bounds hpl hidx hhf
      have h1 := hm4_ca _ (cell.wordAddress heap1 idx).isLt (Or.inl (w14B_mb_addr_facts hlt).2.1)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  have hs4_slot : ∀ sl ∈ ([0, 1, 2] : List Nat), s4.getMem (slotAddress heap1 sl) = s0.getMem (slotAddress heap1 sl) := fun sl hsl => by
    have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
    have hto : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
      unfold slotAddress; rw [bv64_toNat_eq (by omega)]
    have h1 := hm4_ca (slotAddress heap1 sl).toNat (slotAddress heap1 sl).isLt
      (Or.inl (w14B_mb_addr_facts (by omega)).2.1)
    have h1' : s4.getMem (slotAddress heap1 sl) = s3.getMem (slotAddress heap1 sl) := by
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact h1'.trans ((hslots3 sl hsl).trans (hs2_slot sl hsl64))
  obtain ⟨st12, cy12, c12, hst12, hcy12⟩ := guardedRunsLe_to_cps (r1.thenDo r2)
  obtain ⟨st4, cy4, c4, hst4, hcy4⟩ := guardedRunsLe_to_cps r4
  have c1234 := ((c12.trans c3).trans c4)
  -- Split on trivial vs nontrivial dual vector!
  by_cases htriv : ∀ i (hi : i < q - 1), padSuffixInt s_trim (le_of_lt hs_lt) (revVec ((readUnitUpperH16Mat s3 (caPtr heap1 CA_U_H16_OFF) k') *ᵥ z)) ⟨i, by omega⟩ = 0
  · rw [if_pos htriv] at hp4
    obtain ⟨sf, rEpi, hpf, hmf, hx28_f, hx29_f, hx30_f⟩ :=
      w14_svp_epilogue_at hw hkp hp hslSvp hp4 hx26_4 hx27_4
        ((hs4_ctrl 48 (Or.inl (by decide)) (by decide)).trans ((hs1_out_ctrl 48 (by decide) (by decide) (by decide) (by decide)).trans hctrlN_rd))
        ((hs4_ctrl 304 (Or.inl (by decide)) (by decide)).trans hra1) halign
    obtain ⟨hb1, hb2⟩ := w14B_mb_budget_triv (pos := pos) cBound hq47 hn hs_lt rfl hcMono hst12 hcy12 hst3 hcy3 hst4 hcy4
    refine ⟨sf, st12 + st3 + st4 + 5, cy12 + cy3 + cy4 + 5, valsRest, st0,
      c1234.trans (guardedRuns_to_cps rEpi), hpf, hx28_f, hx29_f, hx30_f,
      realizes_of_memory hs4_real hmf, hviewRest, hbdry, hconstRest, hred,
      fun _ _ => rfl, rfl, fun _ => Iff.rfl, fun bound hb1 hb2 => BlockSubspaceSpan.refl st0.b pos (bound - pos) (by omega), htriv_math4 htriv,
      fun sl hsl => by rw [show sf.getMem _ = s4.getMem _ by unfold MachineState.getMem; rw [hmf]]; exact hs4_slot sl hsl,
      fun off hcore hal hnc => by
        rw [show sf.getMem _ = s4.getMem _ by unfold MachineState.getMem; rw [hmf]]
        exact (hs4_ctrl off hcore hal).trans (hs1_out_ctrl off (hcore_ext off hcore)
          (w14B_mb_ctrl_ne hnc).1 (w14B_mb_ctrl_ne hnc).2.1 (w14B_mb_ctrl_ne hnc).2.2),
      hb1, hb2⟩
  · rw [if_neg htriv] at hp4
    obtain ⟨sf, st5, cy5, valsOut, stOut, c5, hpf, hx28_f, hx29_f, hx30_f, hreal_f, hview_f, hbdry_f, hconst_f, hred_f,
            hD_f, hgd_f, hlat_f, hspan_f, hfull_f, hslots_f, hext_f, hst5, hcy5⟩ :=
      w14_dual_svp_stage5_at hw hkp hp hn hq2 hq47 hposq hslSvp hslUnpkR hslPackR hslLib hslEucl hp4 halign
        hx18_4 hx24_4 hx26_4 hx27_4 ((hs4_slot 2 (by simp)).trans hslot2)
        ((hs4_ctrl 48 (Or.inl (by decide)) (by decide)).trans ((hs1_out_ctrl 48 (by decide) (by decide) (by decide) (by decide)).trans hctrlN_rd))
        ((hs4_ctrl 304 (Or.inl (by decide)) (by decide)).trans hra1)
        ((hs4_ctrl 320 (Or.inl (by decide)) (by decide)).trans ((hs1_out_ctrl 320 (by decide) (by decide) (by decide) (by decide)).trans hctrlA_rd))
        hs4_real hviewRest hbdry hconstRest hred hceil hypad4 hypad_nz4 hypad_umax4 (by linarith) hypad_svp4
    obtain ⟨hb1, hb2⟩ := w14B_mb_budget_full cBound hq47 hn hs_lt rfl hcMono hst12 hcy12 hst3 hcy3 hst4 hcy4 hst5 hcy5
    refine ⟨sf, st12 + st3 + st4 + st5, cy12 + cy3 + cy4 + cy5, valsOut, stOut,
      c1234.trans c5, hpf, hx28_f, hx29_f, hx30_f, hreal_f, hview_f, hbdry_f, hconst_f,
      fun i j hik hin hji => hred_f i j (by omega) hin hji,
      hD_f, hgd_f, hlat_f, hspan_f, hfull_f,
      fun sl hsl => (hslots_f sl hsl).trans (hs4_slot sl hsl),
      fun off hcore hal hnc => by
        rw [hext_f off (hcore_ext off hcore) hal (fun c hc => hnc c (w14B_mb_ext_sub CTRL_MODE CTRL_RET_PC CTRL_LOVASZ_RES CTRL_DP_SR_I CTRL_DP_SSTART CTRL_DP_SVP_RA CTRL_DP_KP c hc))]
        exact (hs4_ctrl off hcore hal).trans (hs1_out_ctrl off (hcore_ext off hcore)
          (w14B_mb_ctrl_ne hnc).1 (w14B_mb_ctrl_ne hnc).2.1 (w14B_mb_ctrl_ne hnc).2.2),
      hb1, hb2⟩

#print axioms w14_svp_epilogue_at
#print axioms w14_sizeReduce_step_preserved
#print axioms w14_dual_svp_prev_gs_le
#print axioms w14_dual_svp_preserved_by_prefix_span
#print axioms w14_dual_svp_stage4_at
#print axioms w14_dual_svp_stage5_at
#print axioms w14_dual_svp_modeB_at

end HermiteSVP.W14.DualExecSvpB
