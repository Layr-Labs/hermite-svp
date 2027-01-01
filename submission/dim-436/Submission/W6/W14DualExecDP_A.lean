import Submission.W6.W14DualExecHkz
import Submission.W6.W6Coroutine
import Submission.W6.W13PLZDualPrimal

/-!
# Wave-14 `DP-Pr` Top Solver — Part A: Fetch, Math, Stage A, & `D+P` Loop (`W14DualExecDP_A`)

Parametric in `(b2 tInner : Nat)` (zero hardcoded `b2 = 132` or `W14DPTopCerts` dependency!):
1. **Section 0:** Fetch helpers for `w14SolveBlockTopDPCode` (`225` instrs at
   `w14EntryBase cfg1 + w14OffTopDP`), `w14_dp_load_frame_x4_at` (6-instr stack-frame pointer),
   `w14_top_factor_le_exp` (`2`-tier `73,650 / 268,359`), `w14_dp_drop_le_2p20_21` (`D+P` drop
   via `dual_hkz_half_drop_le` + `hkz_half_drop_le`), and `w14_dp_build_hyp` (`W14DpHkzHyp`).
2. **Section 1 (`w14_dp_stageA_at`):** Stage A (`30..90 → 91`), `tInner` primal `b2`-dim tours
   with `fn_local_lll(pos, pos + s)` after each call, proving
   `∀ r ≤ s, blockPot stOut pos s hstop r ≤ (gsIterUQ24 s b2 tInner).getD r 0 / D24`.
3. **Section 2 (`w14_dp_hkz2_at`, `w14_dp_loop_at`):** Half-2 Primal-HKZ (`118..144 → 145`) and
   full `D+P` loop (`91..182 → 183`: `fn_local_lll` + `w14_dual_hkz_at` + Half-2 Primal-HKZ +
   `99/100` & `3/4` seam check/swap with `K_max = (67 * (m * b2)) / 64` termination via
   `dm2hkz_top34_swaps_le`), outputting ALL `D+P` invariants at `183`!

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

namespace HermiteSVP.W14.DualExecDPA

open scoped BigOperators RealInnerProductSpace
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 CellStaging64
open ControlLoop64 (Cps)
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W8.Poly180
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecLocalSpan HermiteSVP.W6.BlockMath
open HermiteSVP.W6.ExecEnum HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB
open HermiteSVP.W6.Coroutine HermiteSVP.W6.ExecPrep HermiteSVP.W6.PolyTop34
open HermiteSVP.W14.DualPrimal hiding DROP_21_Q24 exp_drop21_le_2p21
open Compressor.Common Compressor.Primal Compressor.Dual
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram
open HermiteSVP.W14.DualExecLeaves HermiteSVP.W14.DualExecRows HermiteSVP.W14.DualExecNested
open HermiteSVP.W14.DualExecMath HermiteSVP.W14.DualExecSvpA HermiteSVP.W14.DualExecSvpB
open HermiteSVP.W14.DualExecHkz

/-! ## Section 0: Preservation Predicate, Fetch/Step Helpers, & `D+P` Math Combinators -/

/-- Host top-level preservation across `DP-Pr` solver calls: preserves slots `[0, 1, 2]`,
outer loop control words (`OUTER_T/I`, `N`, `HEAP`, `PHASE`), stack frames `< sp`, and the CE table. -/
def W14DPPreserved (heap sp : Nat) (s t : State) : Prop :=
  (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
  (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
    (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
     (W6_STACK_OFF ≤ off ∧ off < W6_STACK_OFF + sp * W6_FRAME_WORDS * 8) ∨
     (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
    t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off))

theorem W14DPPreserved.refl (heap sp : Nat) (s : State) : W14DPPreserved heap sp s s :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem W14DPPreserved.trans {heap sp : Nat} {s u t : State}
    (h1 : W14DPPreserved heap sp s u) (h2 : W14DPPreserved heap sp u t) :
    W14DPPreserved heap sp s t :=
  ⟨fun sl hsl => (h2.1 sl hsl).trans (h1.1 sl hsl), fun off ha hb hc => (h2.2 off ha hb hc).trans (h1.2 off ha hb hc)⟩

theorem W14DPPreserved.of_framePreserved {heap sp : Nat} {s t : State}
    (h : W6FramePreserved heap sp s t) : W14DPPreserved heap sp s t :=
  ⟨h.1, fun off ha hb hc => h.2 off ha hb (by
    rcases hc with h1 | ⟨h2a, h2b⟩ | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨by have : W6_STACK_OFF = 512 := rfl; omega, h2b⟩)
    · exact Or.inr (Or.inr h3))⟩

theorem W14DPPreserved.ceValid {heap sp beta : Nat} {s t : State}
    (h : W14DPPreserved heap sp s t) (hbeta : beta ≤ 180) (hce : W6CEValid s heap beta) :
    W6CEValid t heap beta := by
  intro r hr1 hr2
  have h1 : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have := w6_extra_bytes_val; have : W6_CE_OFF = 9480 := rfl; omega
  have h2 : (W6_CE_OFF + r * 8) % 8 = 0 := by have : W6_CE_OFF = 9480 := rfl; omega
  have h3 : W6_CE_OFF ≤ W6_CE_OFF + r * 8 ∧ W6_CE_OFF + r * 8 < W6_B_OFF := by
    have : W6_CE_OFF = 9480 := rfl; have : W6_B_OFF = 10928 := rfl; omega
  exact (h.2 _ h1 h2 (Or.inr (Or.inr h3))).trans (hce r hr1 hr2)

theorem dp_add_neg1 (x : Nat) (h1 : 1 ≤ x) (hlt : x < 2 ^ 64) :
    BitVec.ofNat 64 x + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (x - 1) :=
  bv64_sub_one h1 hlt

theorem dp_hne_stack (sp' f off : Nat) (hsp' : sp' ≤ 4) (hf : f < 16)
    (hcat : off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
      (208 ≤ off ∧ off < W6_STACK_OFF + sp' * W6_FRAME_WORDS * 8) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) :
    off ≠ W6_STACK_OFF + (sp' * W6_FRAME_WORDS + f) * 8 := by
  have e1 : W6_STACK_OFF = 512 := rfl
  have e2 : W6_FRAME_WORDS = 16 := rfl
  have e3 : W6_CE_OFF = 9480 := rfl
  have hc : ∀ x ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat), x < 512 := by decide
  rw [e1, e2]
  rcases hcat with h1 | ⟨_, h2b⟩ | ⟨h3a, _⟩
  · have := hc off h1; omega
  · rw [e1, e2] at h2b; omega
  · omega

theorem dp_wordAddress_lt {heap : Nat} {cell : Cell} {idx : Nat}
    (hpl : cell.placed) (hidx : idx < cell.kind.capacity + 2)
    (hsp : heap + CellLayout64.scratchBytes ≤ 2 ^ 64) :
    (cell.wordAddress heap idx).toNat < heap + CellLayout64.scratchBytes := by
  rw [cell.word_nat heap hpl hsp idx hidx]
  have hb := cell.bounds hpl
  unfold Cell.finish Kind.stride at hb
  omega

theorem dp_ctrl_buf {maxDim S a b p k : Nat} {cfg1 : W6Config}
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
    (by unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega)
    (by rw [← hheap_eq]; exact hw.w14_space_lt hkp hp)

theorem dp_stack_off_ok {sp1 field : Nat} (hsp : sp1 < 6) (hf : field < 16) :
    W6_STACK_OFF + (sp1 * W6_FRAME_WORDS + field) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
    (W6_STACK_OFF + (sp1 * W6_FRAME_WORDS + field) * 8) % 8 = 0 := by
  have := w6_extra_bytes_val
  have h1 : W6_STACK_OFF = 512 := rfl
  have h2 : W6_FRAME_WORDS = 16 := rfl
  rw [h1, h2]
  omega

theorem dp_stack_addr_eq (heap sp1 field : Nat) :
    w6StackAddr heap sp1 field =
      BitVec.ofNat 64 (heap + W6_BASE_OFF + (W6_STACK_OFF + (sp1 * W6_FRAME_WORDS + field) * 8)) := by
  unfold w6StackAddr w6Addr; rfl

/-- Literal-form companion of `signExtend12_ofNat_lt`: `rw` with the `BitVec.ofNat 12 ?x` form does not match a
numeral immediate such as `signExtend12 2` (`OfNat.ofNat 2`), so use this one at literal sites. -/
theorem dp_signExtend12_lit (n : Nat) (hx : n < 2048) :
    signExtend12 (OfNat.ofNat n : BitVec 12) = BitVec.ofNat 64 n :=
  signExtend12_ofNat_lt hx

theorem dp_pcAt_br (base : Nat) {s d : Nat} (hb : base < 2 ^ 40) (hs : s < 256) (hd : d < 256) :
    pcAt (base + s) + signExtend13 (Compressor.Common.relBranchOff s d) = pcAt (base + d) :=
  pcAt_add_signExtend13_rel (by omega) (by omega)

theorem dp_pcAt_jal (base : Nat) {s d : Nat} (hb : base < 2 ^ 40) (hs : s < 256) (hd : d < 256) :
    pcAt (base + s) + signExtend21 (Compressor.Common.relJalOff s d) = pcAt (base + d) :=
  pcAt_add_signExtend21_rel (by omega) (by omega)

theorem dp_jal_to_hkz (entryBase : Nat) (hb : entryBase < 2 ^ 40) :
    pcAt (entryBase + w14OffTopDP + 109) + signExtend21 (Compressor.Common.relJalOff 3525 3381) =
      pcAt (entryBase + w14OffDualHkz) := by
  have h1 : entryBase + w14OffTopDP + 109 = entryBase + 3525 := by unfold w14OffTopDP; omega
  have h2 : entryBase + w14OffDualHkz = entryBase + 3381 := by unfold w14OffDualHkz; omega
  rw [h1, h2]
  exact pcAt_add_signExtend21_rel (by omega) (by omega)

theorem dp_pc_align (k : Nat) (hk : 4 * k < 2 ^ 64) : (pcAt k).toNat % 4 = 0 := by
  unfold pcAt; rw [BitVec.toNat_ofNat]; omega

theorem dp_pc_even (k : Nat) (hk : 4 * k < 2 ^ 64) : pcAt k &&& ~~~1#64 = pcAt k := by
  have hmod : (pcAt k).toNat % 4 = 0 := dp_pc_align k hk
  generalize pcAt k = w at hmod ⊢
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

-- Fast linear peel for `dp_static_idx_eq` (replaces 17 quadratic `dp_seg*_eq` lemmas):
private theorem dp_peel_same {α : Type _} {P L1 L2 : List α} {n off idx : Nat}
    (hn : P.length = n) (hoff : off ≤ idx)
    (h1 : idx - off < (P ++ L1).length) (h2 : idx - off < (P ++ L2).length)
    (htail : ∀ (h : off + n ≤ idx),
      L1[idx - (off + n)]'(by simp only [List.length_append, hn] at h1; omega) =
      L2[idx - (off + n)]'(by simp only [List.length_append, hn] at h2; omega)) :
    (P ++ L1)[idx - off]'h1 = (P ++ L2)[idx - off]'h2 := by
  by_cases hlt : idx - off < n
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have heq : idx - off - P.length = idx - (off + n) := by omega
    simpa only [heq] using htail (by omega)

private theorem dp_peel_slot {α : Type _} {x y : α} {L1 L2 : List α} {off idx : Nat}
    (hoff : off ≤ idx) (hne : idx ≠ off)
    (h1 : idx - off < ([x] ++ L1).length) (h2 : idx - off < ([y] ++ L2).length)
    (htail : ∀ (h : off + 1 ≤ idx),
      L1[idx - (off + 1)]'(by simp only [List.length_append, List.length_singleton] at h1; omega) =
      L2[idx - (off + 1)]'(by simp only [List.length_append, List.length_singleton] at h2; omega)) :
    ([x] ++ L1)[idx - off]'h1 = ([y] ++ L2)[idx - off]'h2 := by
  rw [List.getElem_append_right (by simp only [List.length_singleton]; omega),
      List.getElem_append_right (by simp only [List.length_singleton]; omega)]
  have heq : idx - off - ([x] : List α).length = idx - (off + 1) := by simp only [List.length_singleton]; omega
  have heq2 : idx - off - ([y] : List α).length = idx - (off + 1) := by simp only [List.length_singleton]; omega
  simpa only [heq, heq2] using htail (by omega)

/-- Helper: any static instruction in `w14SolveBlockTopDPCode entryBase b2 tInner` equals its `(0, 0, 0)` value! -/
theorem dp_static_idx_eq (entryBase b2 tInner idx : Nat) (hidx : idx < 225)
    (h1 : idx ≠ 1) (h13 : idx ≠ 13) (h29 : idx ≠ 29) (h44 : idx ≠ 44) (h66 : idx ≠ 66)
    (h76 : idx ≠ 76) (h100 : idx ≠ 100) (h134 : idx ≠ 134) (h148 : idx ≠ 148)
    (h160 : idx ≠ 160) (h171 : idx ≠ 171) (h181 : idx ≠ 181) (h195 : idx ≠ 195)
    (h207 : idx ≠ 207) (h216 : idx ≠ 216) (h221 : idx ≠ 221) (h223 : idx ≠ 223) (h224 : idx ≠ 224) :
    (w14SolveBlockTopDPCode entryBase b2 tInner)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega) =
      (w14SolveBlockTopDPCode 0 0 0)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega) := by
  unfold w14SolveBlockTopDPCode
  simp only [List.append_assoc]
  have h0 : (0 : Nat) ≤ idx := Nat.zero_le _
  change _[idx - 0]'_ = _[idx - 0]'_
  refine dp_peel_same (n := 1) rfl h0 _ _ fun h => ?_
  refine dp_peel_slot h h1 _ _ fun h => ?_
  refine dp_peel_same (n := 11) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h13 _ _ fun h => ?_
  refine dp_peel_same (n := 15) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h29 _ _ fun h => ?_
  refine dp_peel_same (n := 14) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h44 _ _ fun h => ?_
  refine dp_peel_same (n := 21) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h66 _ _ fun h => ?_
  refine dp_peel_same (n := 9) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h76 _ _ fun h => ?_
  refine dp_peel_same (n := 23) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h100 _ _ fun h => ?_
  refine dp_peel_same (n := 33) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h134 _ _ fun h => ?_
  refine dp_peel_same (n := 13) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h148 _ _ fun h => ?_
  refine dp_peel_same (n := 11) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h160 _ _ fun h => ?_
  refine dp_peel_same (n := 10) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h171 _ _ fun h => ?_
  refine dp_peel_same (n := 9) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h181 _ _ fun h => ?_
  refine dp_peel_same (n := 13) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h195 _ _ fun h => ?_
  refine dp_peel_same (n := 11) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h207 _ _ fun h => ?_
  refine dp_peel_same (n := 8) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h216 _ _ fun h => ?_
  refine dp_peel_same (n := 4) rfl h _ _ fun h => ?_
  refine dp_peel_slot h h221 _ _ fun h => ?_
  refine dp_peel_same (n := 1) rfl h _ _ fun h => ?_
  exfalso; omega

theorem dp_slot_1 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[1]'(by rw [w14SolveBlockTopDPCode_length]; decide) = .base (.ADDI .x5 .x0 (BitVec.ofNat 12 b2)) := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_13 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[13]'(by rw [w14SolveBlockTopDPCode_length]; decide) = .base (.ADDI .x8 .x0 (BitVec.ofNat 12 b2)) := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_29 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[29]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x1 (e + 3445) LBL_fn_local_lll := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_44 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[44]'(by rw [w14SolveBlockTopDPCode_length]; decide) = .base (.ADDI .x11 .x0 (BitVec.ofNat 12 t)) := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_66 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[66]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x1 (e + 3482) LBL_fn_solve_block := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_76 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[76]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x1 (e + 3492) LBL_fn_local_lll := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_100 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[100]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x1 (e + 3516) LBL_fn_local_lll := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_134 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[134]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x1 (e + 3550) LBL_fn_solve_block := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_148 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[148]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x1 (e + 3564) LBL_fn_call_reduce_test := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_160 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[160]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x1 (e + 3576) LBL_fn_test_lovasz34 := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_171 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[171]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x1 (e + 3587) LBL_fn_call_swap := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_181 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[181]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x1 (e + 3597) LBL_fn_call_reduce_test := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_195 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[195]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x1 (e + 3611) LBL_fn_fp128_prep := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_207 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[207]'(by rw [w14SolveBlockTopDPCode_length]; decide) = .base (.ADDI .x5 .x0 (BitVec.ofNat 12 b2)) := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_216 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[216]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x0 (e + 3632) LBL_fn_solve_block := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_221 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[221]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x0 (e + 3637) LBL_w6_sb_ret := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_223 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[223]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x0 (e + 3639) LBL_w6_sb_after_prep_top := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl
theorem dp_slot_224 (e b2 t : Nat) : (w14SolveBlockTopDPCode e b2 t)[224]'(by rw [w14SolveBlockTopDPCode_length]; decide) = w14JalAbs .x0 (e + 3640) LBL_fn_solve_block := by unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl

/-- Reusable 6-instruction frame-pointer loader (`LD x2,40(x28); ADDI x2,-1; SLLI x3,x2,7;
ADDI x4,512; ADD x4,x28,x4; ADD x4,x4,x3`), setting `x2 = sp - 1` and `x4 = w6StackAddr heap1 (sp - 1) 0`! -/
theorem w14_dp_load_frame_x4_at {maxDim S a b p k sp idx : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6)
    {s : State}
    (hf0 : fetchAt (w6Image cfg1) (pcAt idx) = some (.base (.LD .x2 .x28 (40 : BitVec 12))))
    (hf1 : fetchAt (w6Image cfg1) (pcAt (idx + 1)) = some (.base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1)))))
    (hf2 : fetchAt (w6Image cfg1) (pcAt (idx + 2)) = some (.base (.SLLI .x3 .x2 (7#6))))
    (hf3 : fetchAt (w6Image cfg1) (pcAt (idx + 3)) = some (.base (.ADDI .x4 .x0 (512 : BitVec 12))))
    (hf4 : fetchAt (w6Image cfg1) (pcAt (idx + 4)) = some (.base (.ADD .x4 .x28 .x4)))
    (hf5 : fetchAt (w6Image cfg1) (pcAt (idx + 5)) = some (.base (.ADD .x4 .x4 .x3)))
    (hpc : s.pc = pcAt idx)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ t,
      GuardedRuns regs1 (w6Image cfg1) s t 6 6 ∧
      t.pc = pcAt (idx + 6) ∧
      t.mem = s.mem ∧
      t.getReg .x2 = BitVec.ofNat 64 (sp - 1) ∧
      t.getReg .x4 = w6StackAddr heap1 (sp - 1) 0 ∧
      (∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → t.getReg r = s.getReg r) := by
  intro heap1 regs1
  obtain ⟨s1, r1, hp1, hm1, hx2_1, hr1⟩ := step_ld_buf_ex (regions := regs1) (hpc ▸ hf0) hpc
    (dp_ctrl_buf hw hkp hp 40 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨s2, r2, hp2, hm2, hx2_2, hr2⟩ := step_addi_ex (regions := regs1) (hp1 ▸ hf1) hp1 (by decide)
  obtain ⟨s3, r3, hp3, hm3, hx3_3, hr3⟩ := step_slli_ex (regions := regs1) (by simpa only [Nat.add_assoc] using hp2 ▸ hf2) (by simpa only [Nat.add_assoc] using hp2) (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx4_4, hr4⟩ := step_li12_ex (regions := regs1) (by simpa only [Nat.add_assoc] using hp3 ▸ hf3) (by simpa only [Nat.add_assoc] using hp3) (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx4_5, hr5⟩ := step_add_ex (regions := regs1) (by simpa only [Nat.add_assoc] using hp4 ▸ hf4) (by simpa only [Nat.add_assoc] using hp4) (by decide)
  obtain ⟨s6, r6, hp6, hm6, hx4_6, hr6⟩ := step_add_ex (regions := regs1) (by simpa only [Nat.add_assoc] using hp5 ▸ hf5) (by simpa only [Nat.add_assoc] using hp5) (by decide)
  have hx2_s2 : s2.getReg .x2 = BitVec.ofNat 64 (sp - 1) := by
    rw [hx2_2, hx2_1, Nat.mul_zero, Nat.add_zero]
    have hsp_rd : rdW s (heap1 + W6_BASE_OFF + 40) = BitVec.ofNat 64 sp := by
      unfold rdW; rw [← show w6CtrlAddr heap1 CTRL_SP = BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 40) by rw [w6CtrlAddr_eq]; rfl]; exact hsp_m
    rw [hsp_rd]; exact dp_add_neg1 sp (by omega) (by omega)
  have hx3_s3 : s3.getReg .x3 = BitVec.ofNat 64 ((sp - 1) * 128) := by
    rw [hx3_3, hx2_s2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    change ((sp - 1) <<< 7) % 2 ^ 64 = (sp - 1) * 128
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] <;> omega
  have hx4_s6 : s6.getReg .x4 = w6StackAddr heap1 (sp - 1) 0 := by
    rw [hx4_6, hx4_5, hr5 .x3 (by decide), hr4 .x3 (by decide), hx3_s3,
        hr4 .x28 (by decide), hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28 (by decide), hx28,
        hx4_4, dp_signExtend12_lit _ (by decide), bv64_add, bv64_add, dp_stack_addr_eq]
    congr 1
    (try simp only [W6_STACK_OFF, W6_FRAME_WORDS, W6_CTRL_OFF, W6_CTRL_WORDS]); omega
  exact ⟨s6, ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6,
    by simpa only [Nat.add_assoc] using hp6,
    hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))),
    (hr6 .x2 (by decide)).trans ((hr5 .x2 (by decide)).trans ((hr4 .x2 (by decide)).trans ((hr3 .x2 (by decide)).trans hx2_s2))),
    hx4_s6,
    fun r h2 h3 h4 => (hr6 r h4).trans ((hr5 r h4).trans ((hr4 r h4).trans ((hr3 r h3).trans ((hr2 r h2).trans (hr1 r h2)))))⟩

/-- **T1 2-Tier TOP Factor Bound (`44,000 / 268,359`):**
`enumTopFactor s * (1 + 2^{-47}) * (4097 / 4096)^2 ≤ Real.exp (enumEpsTopNat s / D24)` for ALL `s`! -/
theorem w14_top_factor_le_exp (s : Nat) :
    enumTopFactor s * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      Real.exp ((enumEpsTopNat s : ℝ) / (D24 : ℝ)) := by
  have hpoly : ∀ x : ℝ, 0 ≤ x → 1 + x + x ^ 2 / 2 ≤ Real.exp x := fun x hx => by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add, Nat.cast_ofNat] at h
    linarith
  unfold enumTopFactor enumEpsTopNat D24
  split_ifs
  · exact (by norm_num : (1 + 140 * (2 : ℝ) ^ (-16 : Int) + (2 : ℝ) ^ (-40 : Int)) *
      (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      1 + (44000 : ℝ) / 16777216 + ((44000 : ℝ) / 16777216) ^ 2 / 2).trans (hpoly _ (by positivity))
  · exact (by norm_num : (1 + (2 : ℝ) ^ (-6 : Int) + (2 : ℝ) ^ (-40 : Int)) *
      (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      1 + (268359 : ℝ) / 16777216 + ((268359 : ℝ) / 16777216) ^ 2 / 2).trans (hpoly _ (by positivity))

/-- **2-Tier `D+P` Block Drop Bound (`≤ 2^20` for `s ≤ 172`, `≤ 2^21` for `s ≥ 173`):**
Combines Dual-HKZ Half-1 (`dual_hkz_half_drop_le` on `[0, m)`) + `3/4` seam (`LN_BDRY34_Q24`) +
Primal-HKZ Half-2 (`hkz_half_drop_le` on `[m, s)`), parametric in `(s, m)`! -/
theorem w14_dp_drop_le_2p20_21 {s m : Nat} {b_sq : Nat → ℝ}
    (hb : ∀ j < s, 0 < b_sq j) (hm1 : 1 ≤ m) (hms : m < s)
    (hm132 : m ≤ 132) (hsm132 : s - m ≤ 132)
    (hcap : hkzDropQ24 m + LN_BDRY34_NAT + hkzDropQ24 (s - m) ≤
      if s ≤ 172 then DROP_20_Q24 else DROP_21_Q24)
    (hce_dual_lo : ∀ j, 2 ≤ j → j ≤ m → ∀ k, 2 ≤ k → k ≤ j →
      (∑ u ∈ Finset.Ico (j - k) (j - 1), Real.log (b_sq u)) -
        ((k - 1 : Nat) : ℝ) * Real.log (b_sq (j - 1)) ≤
          ((k : Int) * ((lnGbCENat180 k : Int) + 4096) : ℝ) / (D24 : ℝ))
    (hce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * Real.log (b_sq i) - ∑ u ∈ Finset.Ico (i + 1) (i + k), Real.log (b_sq u) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hbdry : Real.log (b_sq (m - 1)) - Real.log (b_sq m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) :
    ∀ a b, a ≤ b → b < s → b_sq a ≤ (2 : ℝ) ^ (if s ≤ 172 then 20 else 21 : Nat) * b_sq b := by
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  have h1 := dual_hkz_half_drop_le (a0 := 0) (b0 := m) (epsDualQ24 := 4096) (dropTbl := hkzDropQ24)
    (z := fun j => Real.log (b_sq j))
    (fun d hd2 hdm => by
      have hst := hkzDropQ24_step_ineq hd2 (by omega)
      have heq : lnGbCENat180 d = lnGbCENat160 d := lnGbCENat180_eq_160 (by omega)
      have hR : ((d * (lnGbCENat160 d + EPS_FP_NAT) + ∑ r ∈ Finset.Ico 2 d, hkzDropQ24 r : Nat) : ℝ) ≤
          (((d - 1) * hkzDropQ24 d : Nat) : ℝ) := by exact_mod_cast hst
      rw [heq]; unfold EPS_FP_NAT at hR; push_cast at hR ⊢; linarith)
    (fun j hj1 hj2 k hk2 hkj => hce_dual_lo j (by omega) hj2 k hk2 (by omega))
  have h2 := hkz_half_drop_le (a0 := m) (b0 := s) (z := fun j => Real.log (b_sq j)) (by omega) hce_hi
  have hlog : ∀ a b, a ≤ b → b < s →
      Real.log (b_sq a) - Real.log (b_sq b) ≤
        ((if s ≤ 172 then DROP_20_Q24 else DROP_21_Q24 : Nat) : ℝ) / (D24 : ℝ) := fun a b hab hbs => by
    have hcapR : ((hkzDropQ24 m + LN_BDRY34_NAT + hkzDropQ24 (s - m) : Nat) : ℝ) ≤
        ((if s ≤ 172 then DROP_20_Q24 else DROP_21_Q24 : Nat) : ℝ) := by exact_mod_cast hcap
    by_cases hbm : b < m
    · have hd := h1 a b (Nat.zero_le _) hab hbm
      have hm_le : hkzDropQ24 (b - a + 1) ≤ if s ≤ 172 then DROP_20_Q24 else DROP_21_Q24 :=
        (hkzDropQ24_mono (by omega) hm132).trans (by omega)
      exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hd_pos.le)
    · by_cases ham : m ≤ a
      · have hd := h2 a b ham hab hbs
        have hm_le : hkzDropQ24 (b - a + 1) ≤ if s ≤ 172 then DROP_20_Q24 else DROP_21_Q24 :=
          (hkzDropQ24_mono (by omega) hsm132).trans (by omega)
        exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hd_pos.le)
      · have ha1 := h1 a (m - 1) (Nat.zero_le _) (by omega) (by omega)
        have hb2 := h2 m b le_rfl (by omega) hbs
        have hm1_le : hkzDropQ24 (m - 1 - a + 1) ≤ hkzDropQ24 m := hkzDropQ24_mono (by omega) hm132
        have hm2_le : hkzDropQ24 (b - m + 1) ≤ hkzDropQ24 (s - m) := hkzDropQ24_mono (by omega) hsm132
        have hbdry' : Real.log (b_sq (m - 1)) - Real.log (b_sq m) ≤ (LN_BDRY34_NAT : ℝ) / (D24 : ℝ) := by
          simpa [LN_BDRY34_Q24, LN_BDRY34_NAT] using hbdry
        have htot : ((hkzDropQ24 (m - 1 - a + 1) : ℝ) + (LN_BDRY34_NAT : ℝ) + (hkzDropQ24 (b - m + 1) : ℝ)) / (D24 : ℝ) ≤
            ((if s ≤ 172 then DROP_20_Q24 else DROP_21_Q24 : Nat) : ℝ) / (D24 : ℝ) := by
          apply div_le_div_of_nonneg_right _ hd_pos.le
          have hnat : hkzDropQ24 (m - 1 - a + 1) + LN_BDRY34_NAT + hkzDropQ24 (b - m + 1) ≤
              if s ≤ 172 then DROP_20_Q24 else DROP_21_Q24 := by omega
          exact_mod_cast hnat
        have hadd := add_le_add (add_le_add ha1 hbdry') hb2
        rw [← add_div, ← add_div] at hadd
        linarith
  intro a b hab hbs
  have ha := hb a (by omega); have hbb := hb b hbs
  have h3 := Real.exp_le_exp.mpr (hlog a b hab hbs)
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hbb] at h3
  have hexp : Real.exp (((if s ≤ 172 then DROP_20_Q24 else DROP_21_Q24 : Nat) : ℝ) / (D24 : ℝ)) ≤
      (2 : ℝ) ^ (if s ≤ 172 then 20 else 21 : Nat) := by
    split_ifs
    · exact exp_drop20_le_2p20
    · exact exp_drop21_le_2p21
  exact (div_le_iff₀ hbb).mp (h3.trans hexp)

/-- **Build `W14DpHkzHyp` + `lgsR` Upper Bound** for ANY `(s, b2, tInner)` (`s ≤ 175`, `m = s - b2`)
directly from `w6_fp128_prep_at` (`R0`) and the `D+P` loop exit invariants! -/
theorem w14_dp_build_hyp {s m : Nat} {splitUQ24 : Int} {D : Nat → ℝ} {R0 : ℝ}
    (hs2 : 2 ≤ s) (hs180 : s ≤ 180) (hm1 : 1 ≤ m) (hms : m < s) (hR0 : 0 < R0)
    (hD : ∀ q ≤ s, 0 < D q)
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s : Rat) : ℝ) *
      (D s / D 0) ^ ((1 : ℝ) / (s : ℝ)) ≤ R0)
    (hC_le : ∀ q, 1 ≤ q → q ≤ s →
      R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
        (D q / D 0) ^ ((1 : ℝ) / (q : ℝ)))
    (hsplit_U :
      ((s - m : Nat) : ℝ) * Real.log (D m / D 0) - (m : ℝ) * Real.log (D s / D m) ≤
        ((s : Int) * splitUQ24 : ℝ) / (D24 : ℝ))
    (hlov_lo : ∀ i < m - 1, Real.log (D (i + 1) / D i) - Real.log (D (i + 2) / D (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hlov_hi : ∀ i, m ≤ i → i < s - 1 → Real.log (D (i + 1) / D i) - Real.log (D (i + 2) / D (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce_dual_lo : ∀ j, 2 ≤ j → j ≤ m → ∀ k, 2 ≤ k → k ≤ j →
      (∑ u ∈ Finset.Ico (j - k) (j - 1), Real.log (D (u + 1) / D u)) -
        ((k - 1 : Nat) : ℝ) * Real.log (D j / D (j - 1)) ≤
          ((k : Int) * ((lnGbCENat180 k : Int) + 4096) : ℝ) / (D24 : ℝ))
    (hce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) - ∑ u ∈ Finset.Ico (i + 1) (i + k), Real.log (D (u + 1) / D u) ≤
        ((k : Int) * ((lnGbCENat180 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hbdry : Real.log (D m / D (m - 1)) - Real.log (D (m + 1) / D m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) :
    let avg : ℝ := Real.log (D s / D 0) / (s : ℝ)
    let z : Nat → ℝ := fun j => Real.log (D (j + 1) / D j) - avg
    W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24 4096 0 0 splitUQ24 z ∧
    Real.log ((1 + enumEllipSlack s) * R0) - avg ≤
      ((lnGbCENat180 s + enumEpsTopNat s : Nat) : ℝ) / (D24 : ℝ) := by
  intro avg z
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have htel : ∀ a b, a ≤ b → b ≤ s → ∑ j ∈ Finset.Ico a b, Real.log (D (j + 1) / D j) = Real.log (D b / D a) := by
    intro a b hab hbs
    have haux : ∀ d, a + d ≤ s → ∑ j ∈ Finset.Ico a (a + d), Real.log (D (j + 1) / D j) = Real.log (D (a + d) / D a) := by
      intro d; induction d with
      | zero => intro _; simp [div_self (hD a (by omega)).ne']
      | succ d' ih =>
        intro hd
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega),
            ← Real.log_mul (div_pos (hD _ (by omega)) (hD _ (by omega))).ne'
              (div_pos (hD _ (by omega)) (hD _ (by omega))).ne']
        congr 1; field_simp [(hD (a + d') (by omega)).ne', (hD a (by omega)).ne']
    simpa only [show a + (b - a) = b by omega] using haux (b - a) (by omega)
  have hsum_z : ∀ a b, a ≤ b → b ≤ s →
      ∑ j ∈ Finset.Ico a b, z j = Real.log (D b / D a) - ((b - a : Nat) : ℝ) * avg := fun a b hab hbs => by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, htel a b hab hbs]
  have htot0 : ∑ j ∈ Finset.Ico 0 s, z j = 0 := by
    rw [hsum_z 0 s (Nat.zero_le _) le_rfl, Nat.sub_zero]; dsimp only [avg]; field_simp [hs_pos.ne']; ring
  -- Log bounds for `EPS_TOP_Q24` / `EPS_TOP_LO_Q24` (same 3-line bounds as `W6BlockMath.top_build_W6Top34BlockHyp`):
  have hlog_hi : Real.log ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) ≤ (EPS_TOP_Q24 : ℝ) / (D24 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2)
    have h2 : (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 - 1 ≤ (EPS_TOP_Q24 : ℝ) / (D24 : ℝ) := by
      unfold EPS_TOP_Q24 EPS_TOP_NAT D24; norm_num
    linarith
  have hlog_lo : (EPS_TOP_LO_Q24 : ℝ) / (D24 : ℝ) ≤ Real.log ((1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) := by
    have hx : (0 : ℝ) < (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 := by norm_num
    have h1 : (EPS_TOP_LO_Q24 : ℝ) / (D24 : ℝ) ≤ 1 - ((1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2)⁻¹ := by
      unfold EPS_TOP_LO_Q24 EPS_TOP_LO_NAT D24; norm_num
    have h2 : 1 - ((1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2)⁻¹ ≤ Real.log ((1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
      rw [Real.log_inv] at h; linarith
    linarith
  have hR0_lo_log : ((lnGbLoLit180 s : ℝ) + (EPS_TOP_LO_Q24 : ℝ)) / (D24 : ℝ) + avg ≤ Real.log R0 := by
    have hgb := gammaBarRatCE180_pos_real (by omega) hs180
    have hlog := Real.log_le_log (mul_pos (mul_pos (by norm_num : (0 : ℝ) < (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) hgb)
      (Real.rpow_pos_of_pos (div_pos (hD s le_rfl) (hD 0 (Nat.zero_le _))) _)) hR0_lo
    rw [Real.log_mul (mul_pos (by norm_num) hgb).ne' (Real.rpow_pos_of_pos (div_pos (hD s le_rfl) (hD 0 (Nat.zero_le _))) _).ne',
        Real.log_mul (by norm_num) hgb.ne', Real.log_rpow (div_pos (hD s le_rfl) (hD 0 (Nat.zero_le _)))] at hlog
    have hlo_ce : (lnGbLoLit180 s : ℝ) / (D24 : ℝ) ≤ Real.log ((gammaBarRatCE180 s : Rat) : ℝ) :=
      lnGbCENat180Lo_spec (by omega) hs180
    rw [add_div]; dsimp only [avg]; rw [one_div_mul_eq_div] at hlog; linarith
  constructor
  · refine
      { hm_ge := hm1
        hm_lt := hms
        hprefix := fun r hr1 hrs => by
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          have hgb := gammaBarRatCE180_pos_real hr1 (by omega)
          have hCr := hC_le r hr1 (by omega)
          have hlog := Real.log_le_log hR0 hCr
          rw [Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) hgb).ne'
                (Real.rpow_pos_of_pos (div_pos (hD r (by omega)) (hD 0 (Nat.zero_le _))) _).ne',
              Real.log_mul (by norm_num) hgb.ne',
              Real.log_rpow (div_pos (hD r (by omega)) (hD 0 (Nat.zero_le _)))] at hlog
          have hce_hi_r : Real.log ((gammaBarRatCE180 r : Rat) : ℝ) ≤ (lnGbHiLit180 r : ℝ) / (D24 : ℝ) := by
            rw [lnGbHiLit180_eq_all r]; unfold D24
            by_cases hr2 : 2 ≤ r
            · exact lnGbCENat180_spec hr2 (by omega)
            · have hr_eq : r = 1 := by omega
              subst hr_eq; unfold gammaBarRatCE180; rw [show gammaBarCENum180 1 = 100000 by decide]
              norm_num <;> positivity
          have hcomb : ((lnGbLoLit180 s : ℝ) + (EPS_TOP_LO_Q24 : ℝ)) / (D24 : ℝ) + avg ≤
              ((lnGbHiLit180 r : ℝ) + (EPS_TOP_Q24 : ℝ)) / (D24 : ℝ) + Real.log (D r / D 0) / (r : ℝ) := by
            have e1 : 1 / (r : ℝ) * Real.log (D r / D 0) = Real.log (D r / D 0) / (r : ℝ) := one_div_mul_eq_div _ _
            have e2 : ((lnGbHiLit180 r : ℝ) + (EPS_TOP_Q24 : ℝ)) / (D24 : ℝ) = (lnGbHiLit180 r : ℝ) / (D24 : ℝ) + (EPS_TOP_Q24 : ℝ) / (D24 : ℝ) := add_div _ _ _
            have e3 : ((lnGbLoLit180 s : ℝ) + (EPS_TOP_LO_Q24 : ℝ)) / (D24 : ℝ) = (lnGbLoLit180 s : ℝ) / (D24 : ℝ) + (EPS_TOP_LO_Q24 : ℝ) / (D24 : ℝ) := add_div _ _ _
            rw [e2]; rw [e3] at hR0_lo_log ⊢; rw [e1] at hlog; linarith [hR0_lo_log, hlog, hlog_hi, hce_hi_r]
          have hmul := mul_le_mul_of_nonneg_left hcomb hr_pos.le
          rw [hsum_z 0 r (Nat.zero_le _) (by omega), Nat.sub_zero]
          have h1 : (r : ℝ) * (Real.log (D r / D 0) / (r : ℝ)) = Real.log (D r / D 0) := mul_div_cancel₀ _ hr_pos.ne'
          push_cast at hmul ⊢
          have h2 : (r : ℝ) * (((lnGbHiLit180 r : ℝ) + (EPS_TOP_Q24 : ℝ)) / (D24 : ℝ)) -
              (r : ℝ) * (((lnGbLoLit180 s : ℝ) + (EPS_TOP_LO_Q24 : ℝ)) / (D24 : ℝ)) =
              ((r : ℝ) * ((lnGbHiLit180 r : ℝ) + (EPS_TOP_Q24 : ℝ) - ((lnGbLoLit180 s : ℝ) + (EPS_TOP_LO_Q24 : ℝ)))) / (D24 : ℝ) := by ring
          linarith
        hsplit_U := by
          rw [hsum_z 0 m (Nat.zero_le _) (by omega), hsum_z m s (by omega) le_rfl, Nat.sub_zero]
          have hcancel : ((s - m : Nat) : ℝ) * ((m : ℝ) * avg) = (m : ℝ) * (((s - m : Nat) : ℝ) * avg) := by ring
          linarith
        hlov_lo := fun i hi => by dsimp only [z]; linarith [hlov_lo i hi]
        hlov_hi := fun i hi1 hi2 => by dsimp only [z]; linarith [hlov_hi i hi1 hi2]
        hce_dual_lo := fun j hj1 hj2 k hk1 hk2 => by
          rw [lnGbHiLit180_eq_all k]
          have hsum : ∑ u ∈ Finset.Ico (j - k) (j - 1), z u =
              (∑ u ∈ Finset.Ico (j - k) (j - 1), Real.log (D (u + 1) / D u)) - ((k - 1 : Nat) : ℝ) * avg := by
            simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
              show j - 1 - (j - k) = k - 1 by omega]
          rw [hsum]; dsimp only [z]
          have hsub : j - 1 + 1 = j := by omega
          rw [hsub]
          linarith [hce_dual_lo j hj1 hj2 k hk1 hk2]
        hce_hi := fun i hi1 hi2 k hk1 hk2 => by
          rw [lnGbHiLit180_eq_all k]
          have hsum : ∑ u ∈ Finset.Ico (i + 1) (i + k), z u =
              (∑ u ∈ Finset.Ico (i + 1) (i + k), Real.log (D (u + 1) / D u)) - ((k - 1 : Nat) : ℝ) * avg := by
            simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
              show i + k - (i + 1) = k - 1 by omega]
          rw [hsum]; dsimp only [z]; linarith [hce_hi i hi1 hi2 k hk1 hk2]
        hbdry := by dsimp only [z]; rw [show m - 1 + 1 = m by omega]; linarith
        htot_lo := by rw [htot0]; simp
        htot_hi := by rw [htot0]; simp }
  · -- `Real.log ((1 + enumEllipSlack s) * R0) - avg ≤ (lnGbCENat180 s + enumEpsTopNat s) / D24`!
    have hCs := hC_le s (by omega) le_rfl
    have hgb := gammaBarRatCE180_pos_real (by omega) hs180
    have htf : (1 + enumEllipSlack s) * R0 ≤
        Real.exp ((enumEpsTopNat s : ℝ) / (D24 : ℝ)) * ((gammaBarRatCE180 s : Rat) : ℝ) *
          (D s / D 0) ^ ((1 : ℝ) / (s : ℝ)) := by
      have h1 := one_add_enumEllipSlack_le_topFactor s
      have h2 := w14_top_factor_le_exp s
      have h3 := mul_le_mul h1 hCs hR0.le (enumTopFactor_pos s).le
      have h4 : enumTopFactor s * (((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) *
          ((gammaBarRatCE180 s : Rat) : ℝ) * (D s / D 0) ^ ((1 : ℝ) / (s : ℝ))) =
          (enumTopFactor s * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) *
            (((gammaBarRatCE180 s : Rat) : ℝ) * (D s / D 0) ^ ((1 : ℝ) / (s : ℝ))) := by ring
      rw [h4] at h3
      exact h3.trans (by
        have hpos : 0 ≤ ((gammaBarRatCE180 s : Rat) : ℝ) * (D s / D 0) ^ ((1 : ℝ) / (s : ℝ)) :=
          mul_nonneg hgb.le (Real.rpow_pos_of_pos (div_pos (hD s le_rfl) (hD 0 (Nat.zero_le _))) _).le
        have h5 := mul_le_mul_of_nonneg_right h2 hpos
        linarith)
    have hlog := Real.log_le_log (mul_pos (by linarith [enumEllipSlack_pos s]) hR0) htf
    rw [Real.log_mul (mul_pos (Real.exp_pos _) hgb).ne' (Real.rpow_pos_of_pos (div_pos (hD s le_rfl) (hD 0 (Nat.zero_le _))) _).ne',
        Real.log_mul (Real.exp_pos _).ne' hgb.ne', Real.log_exp,
        Real.log_rpow (div_pos (hD s le_rfl) (hD 0 (Nat.zero_le _))), one_div_mul_eq_div] at hlog
    have hce_s : Real.log ((gammaBarRatCE180 s : Rat) : ℝ) ≤ (lnGbCENat180 s : ℝ) / (D24 : ℝ) := by
      unfold D24; exact lnGbCENat180_spec hs2 hs180
    push_cast; rw [add_div]; dsimp only [avg]; linarith

/-! ## Section 1: Stage A (`30..90 → 91`) -/

private theorem dp_gsTourFastAux_spec (s b_prev : Nat) :
    ∀ (rem i prev : Nat) (tail acc : List Nat),
      i + rem + 1 = s →
      acc.length = i + 1 →
      acc.headD 0 = prev →
      (∀ r ≤ i, acc.reverse.getD r 0 = acc.reverse.getD r 0) →
      let out := gsTourFastAux s b_prev rem i prev tail acc
      out.length = s + 1 ∧
      out.getD s 0 = 0 ∧
      (∀ r ≤ i, out.getD r 0 = acc.reverse.getD r 0) ∧
      (∀ k < rem,
        let j := i + k
        let L := min b_prev (s - j)
        let sTail := if j + b_prev < s then tail.getD k 0 else 0
        out.getD (j + 1) 0 = ((L - 1) * out.getD j 0 + sTail + L - 1) / L + lnGbCENat160 L + EPS_TOP_NAT)
  := by
  intro rem
  induction rem with
  | zero =>
    intro i prev tail acc hsum hlen _ _
    unfold gsTourFastAux; dsimp only
    have hi_eq : i + 1 = s := by omega
    have hrev_len : acc.reverse.length = s := by simp [hlen, hi_eq]
    refine ⟨by simp [hlen, hi_eq], ?_, ?_, fun k hk => by omega⟩
    · simp only [List.reverse_cons, List.getD, List.getElem?_append_right (by rw [hrev_len])]
      simp [hrev_len]
    · intro r hr
      simp only [List.reverse_cons, List.getD]
      rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
  | succ r ih =>
    intro i prev tail acc hsum hlen hhead _
    unfold gsTourFastAux; dsimp only
    let L0 := fastMin b_prev (s - i)
    let sTail0 := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val0 := ((L0 - 1) * prev + sTail0 + L0 - 1) / L0 + lnGbHiLit L0 + EPS_TOP_NAT
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    change (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).length = s + 1 ∧
      (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD s 0 = 0 ∧
      (∀ r_1 ≤ i, (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD r_1 0 = acc.reverse.getD r_1 0) ∧
      (∀ k < r + 1,
        let j := i + k
        let L := min b_prev (s - j)
        let sTail := if j + b_prev < s then tail.getD k 0 else 0
        (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD (j + 1) 0 =
          ((L - 1) * (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD j 0 + sTail + L - 1) / L +
            lnGbCENat160 L + EPS_TOP_NAT)
    have hih := ih (i + 1) val0 tail' (val0 :: acc)
      (by omega) (by simp [hlen]) rfl (fun _ _ => rfl)
    obtain ⟨hout_len, hout_s, hout_pre, hout_rec⟩ := hih
    have hacc_rev : (val0 :: acc).reverse = acc.reverse ++ [val0] := by simp
    have hrev_len : acc.reverse.length = i + 1 := by simp [hlen]
    have hprev_eq : acc.reverse.getD i 0 = prev := by
      cases acc with
      | nil => simp at hlen
      | cons hd tl =>
        simp only [List.headD] at hhead; subst hhead
        simp only [List.reverse_cons, List.length_cons] at hlen ⊢
        have htl : tl.reverse.length = i := by simp; omega
        simp only [List.getD, List.getElem?_append_right (by rw [htl])]
        simp [htl]
    refine ⟨hout_len, hout_s, ?_, ?_⟩
    · intro idx hidx
      rw [hout_pre idx (by omega), hacc_rev]
      simp only [List.getD]
      rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        have h1 := hout_pre (i + 1) (le_refl _)
        have h2 := hout_pre i (by omega)
        rw [hacc_rev] at h1 h2
        have hget1 : (acc.reverse ++ [val0]).getD (i + 1) 0 = val0 := by
          simp only [List.getD, List.getElem?_append_right (by rw [hrev_len])]
          simp [hrev_len]
        have hget2 : (acc.reverse ++ [val0]).getD i 0 = prev := by
          rw [← hprev_eq]
          simp only [List.getD]
          rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
        rw [h1, hget1, h2, hget2]
        dsimp only [val0, sTail0, L0]
        rw [fastMin_eq, lnGbHiLit_eq_all]
        by_cases hlt : i + b_prev < s
        · have hb : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt
          simp only [hb, hlt, ↓reduceIte]
          have hhd : tail.headD 0 = tail.getD 0 0 := by cases tail <;> rfl
          rw [hhd]
        · have hb : Nat.blt (i + b_prev) s = false := by
            cases h : Nat.blt (i + b_prev) s
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true h) hlt
          simp only [hb, hlt, Bool.false_eq_true, ↓reduceIte]
      | succ k' =>
        have hrec := hout_rec k' (by omega)
        have hidx : i + 1 + k' = i + (k' + 1) := by omega
        rw [hidx] at hrec
        by_cases hlt : i + (k' + 1) + b_prev < s
        · have hlt0 : i + b_prev < s := by omega
          have hb0 : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt0
          have hdrop : tail'.getD k' 0 = tail.getD (k' + 1) 0 := by
            dsimp only [tail']; simp only [hb0]
            simp only [List.getD, List.getElem?_drop, Nat.add_comm 1 k']
          simp only [hlt, ↓reduceIte, hdrop] at hrec ⊢
          exact hrec
        · simp only [hlt, ↓reduceIte] at hrec ⊢
          exact hrec

private theorem dp_gsTour_single_step_le {s b2 i : Nat} {S : List Nat}
    (hs2 : 2 ≤ s) (hb2 : 2 ≤ b2) (hi : i < s - 1)
    {gi gtail gnext : ℝ}
    (hout : let out := gsTourFastAux s b2 (s - 1) 0 0 (S.drop b2) [0]
      gi ≤ (out.getD i 0 : ℝ) / (D24 : ℝ))
    (htail : gtail ≤ (if i + b2 < s then (S.getD (i + b2) 0 : ℝ) / (D24 : ℝ) else 0))
    (hstep : let L := min b2 (s - i)
      gnext ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * gi + (1 : ℝ) / (L : ℝ) * gtail +
        ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    gnext ≤ ((gsTourFastAux s b2 (s - 1) 0 0 (S.drop b2) [0]).getD (i + 1) 0 : ℝ) / (D24 : ℝ) := by
  have hspec := dp_gsTourFastAux_spec s b2 (s - 1) 0 0 (S.drop b2) [0] (by omega) rfl rfl (fun _ _ => rfl)
  set out := gsTourFastAux s b2 (s - 1) 0 0 (S.drop b2) [0]
  have hrec := hspec.2.2.2 i hi; simp only [Nat.zero_add] at hrec
  set L := min b2 (s - i)
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  set sTail := if i + b2 < s then (S.drop b2).getD i 0 else 0
  have hgtail : gtail ≤ (sTail : ℝ) / (D24 : ℝ) := by
    dsimp only [sTail]
    by_cases hlt : i + b2 < s
    · simp only [hlt, ↓reduceIte] at htail ⊢
      have hget : (S.drop b2).getD i 0 = S.getD (i + b2) 0 := by simp [List.getD, List.getElem?_drop, Nat.add_comm]
      rw [hget]; exact htail
    · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_div] at htail ⊢; exact htail
  have hceil : (((L - 1 : Nat) : ℝ) * (out.getD i 0 : ℝ) + (sTail : ℝ)) / (L : ℝ) ≤
      ((((L - 1) * out.getD i 0 + sTail + L - 1) / L : Nat) : ℝ) := by
    rw [div_le_iff₀ hL_R]
    have hnat : (L - 1) * out.getD i 0 + sTail ≤ (((L - 1) * out.getD i 0 + sTail + L - 1) / L) * L := by
      have hdm := Nat.div_add_mod ((L - 1) * out.getD i 0 + sTail + L - 1) L
      have hmod := Nat.mod_lt ((L - 1) * out.getD i 0 + sTail + L - 1) hL_pos
      rw [Nat.mul_comm] at hdm; omega
    exact_mod_cast hnat
  have hm1 : ((L - 1 : Nat) : ℝ) / (L : ℝ) * gi ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((out.getD i 0 : ℝ) / (D24 : ℝ)) :=
    mul_le_mul_of_nonneg_left hout (div_nonneg (Nat.cast_nonneg _) hL_R.le)
  have hm2 : (1 : ℝ) / (L : ℝ) * gtail ≤ (1 : ℝ) / (L : ℝ) * ((sTail : ℝ) / (D24 : ℝ)) :=
    mul_le_mul_of_nonneg_left hgtail (div_nonneg zero_le_one hL_R.le)
  have hrew : ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((out.getD i 0 : ℝ) / (D24 : ℝ)) +
      (1 : ℝ) / (L : ℝ) * ((sTail : ℝ) / (D24 : ℝ)) =
      ((((L - 1 : Nat) : ℝ) * (out.getD i 0 : ℝ) + (sTail : ℝ)) / (L : ℝ)) / (D24 : ℝ) := by ring
  have hdiv := div_le_div_of_nonneg_right hceil hd_pos.le
  rw [hrec]; push_cast at hstep ⊢; rw [add_div] at hstep; rw [add_div, add_div]
  linarith only [hstep, hm1, hm2, hrew, hdiv]

theorem w14DA_fp_mono {heap sp sp' : Nat} {s t : State} (h : sp' ≤ sp) (hf : W6FramePreserved heap sp s t) :
    W6FramePreserved heap sp' s t := by
  refine ⟨hf.1, fun off h1 h2 h3 => hf.2 off h1 h2 ?_⟩
  rcases h3 with c | ⟨c1, c2⟩ | c
  · exact Or.inl c
  · refine Or.inr (Or.inl ⟨c1, lt_of_lt_of_le c2 ?_⟩)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right _ h)) _
  · exact Or.inr (Or.inr c)

theorem w14DA_fp_of_mem_eq_left {heap sp : Nat} {s s' t : State} (h : W6FramePreserved heap sp s t)
    (hm : s.mem = s'.mem) : W6FramePreserved heap sp s' t := by
  refine ⟨fun sl hsl => ?_, fun off h1 h2 h3 => ?_⟩
  · have h1 := h.1 sl hsl; unfold MachineState.getMem at h1 ⊢; rw [← hm]; exact h1
  · have h1 := h.2 off h1 h2 h3; unfold MachineState.getMem at h1 ⊢; rw [← hm]; exact h1

/-! ### O(1) 2-Level Instruction Table for Stage A (`30..90`) -/

private def dpA_b0 : Fin 16 → Instruction
  | ⟨0, _⟩  => .base (.LD .x2 .x28 (40 : BitVec 12))                                    -- 30
  | ⟨1, _⟩  => .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1)))                            -- 31
  | ⟨2, _⟩  => .base (.SLLI .x3 .x2 (7#6))                                             -- 32
  | ⟨3, _⟩  => .base (.ADDI .x4 .x0 (512 : BitVec 12))                                 -- 33
  | ⟨4, _⟩  => .base (.ADD .x4 .x28 .x4)                                               -- 34
  | ⟨5, _⟩  => .base (.ADD .x4 .x4 .x3)                                                -- 35
  | ⟨6, _⟩  => .base (.SD .x4 .x0 (48 : BitVec 12))                                    -- 36
  | ⟨7, _⟩  => .base (.LD .x2 .x28 (40 : BitVec 12))                                   -- 37
  | ⟨8, _⟩  => .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1)))                            -- 38
  | ⟨9, _⟩  => .base (.SLLI .x3 .x2 (7#6))                                             -- 39
  | ⟨10, _⟩ => .base (.ADDI .x4 .x0 (512 : BitVec 12))                                 -- 40
  | ⟨11, _⟩ => .base (.ADD .x4 .x28 .x4)                                               -- 41
  | ⟨12, _⟩ => .base (.ADD .x4 .x4 .x3)                                                -- 42
  | ⟨13, _⟩ => .base (.LD .x10 .x4 (48 : BitVec 12))                                   -- 43
  | ⟨14, _⟩ => .base (.ADDI .x11 .x0 (BitVec.ofNat 12 0))                              -- 44 (dynamic)
  | _       => .base (.BGE .x10 .x11 (Compressor.Common.relBranchOff 45 91))           -- 45

private def dpA_b1 : Fin 16 → Instruction
  | ⟨0, _⟩  => .base (.SD .x4 .x0 (56 : BitVec 12))                                    -- 46
  | ⟨1, _⟩  => .base (.LD .x2 .x28 (40 : BitVec 12))                                   -- 47
  | ⟨2, _⟩  => .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1)))                            -- 48
  | ⟨3, _⟩  => .base (.SLLI .x3 .x2 (7#6))                                             -- 49
  | ⟨4, _⟩  => .base (.ADDI .x4 .x0 (512 : BitVec 12))                                 -- 50
  | ⟨5, _⟩  => .base (.ADD .x4 .x28 .x4)                                               -- 51
  | ⟨6, _⟩  => .base (.ADD .x4 .x4 .x3)                                                -- 52
  | ⟨7, _⟩  => .base (.LD .x5 .x4 (0 : BitVec 12))                                     -- 53
  | ⟨8, _⟩  => .base (.LD .x6 .x4 (8 : BitVec 12))                                     -- 54
  | ⟨9, _⟩  => .base (.LD .x8 .x4 (24 : BitVec 12))                                    -- 55
  | ⟨10, _⟩ => .base (.LD .x10 .x4 (56 : BitVec 12))                                   -- 56
  | ⟨11, _⟩ => .base (.ADDI .x11 .x6 (BitVec.ofInt 12 (-1)))                           -- 57
  | ⟨12, _⟩ => .base (.BGE .x10 .x11 (Compressor.Common.relBranchOff 58 87))           -- 58
  | ⟨13, _⟩ => .base (.ADD .x12 .x5 .x10)                                              -- 59
  | ⟨14, _⟩ => .base (.SD .x28 .x12 (64 : BitVec 12))                                  -- 60
  | _       => .base (.SUB .x13 .x6 .x10)                                              -- 61

private def dpA_b2 : Fin 16 → Instruction
  | ⟨0, _⟩  => .base (.BLT .x13 .x8 (Compressor.Common.relBranchOff 62 64))            -- 62
  | ⟨1, _⟩  => .base (.ADDI .x13 .x8 (0 : BitVec 12))                                  -- 63
  | ⟨2, _⟩  => .base (.SD .x28 .x13 (72 : BitVec 12))                                  -- 64
  | ⟨3, _⟩  => .base (.SD .x28 .x0 (88 : BitVec 12))                                   -- 65
  | ⟨4, _⟩  => w14JalAbs .x1 (0 + 3482) LBL_fn_solve_block                             -- 66 (dynamic)
  | ⟨5, _⟩  => .base (.LD .x2 .x28 (40 : BitVec 12))                                   -- 67
  | ⟨6, _⟩  => .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1)))                            -- 68
  | ⟨7, _⟩  => .base (.SLLI .x3 .x2 (7#6))                                             -- 69
  | ⟨8, _⟩  => .base (.ADDI .x4 .x0 (512 : BitVec 12))                                 -- 70
  | ⟨9, _⟩  => .base (.ADD .x4 .x28 .x4)                                               -- 71
  | ⟨10, _⟩ => .base (.ADD .x4 .x4 .x3)                                                -- 72
  | ⟨11, _⟩ => .base (.LD .x10 .x4 (0 : BitVec 12))                                    -- 73
  | ⟨12, _⟩ => .base (.LD .x6 .x4 (8 : BitVec 12))                                     -- 74
  | ⟨13, _⟩ => .base (.ADD .x11 .x10 .x6)                                              -- 75
  | ⟨14, _⟩ => w14JalAbs .x1 (0 + 3492) LBL_fn_local_lll                               -- 76 (dynamic)
  | _       => .base (.LD .x2 .x28 (40 : BitVec 12))                                   -- 77

private def dpA_b3 : Fin 16 → Instruction
  | ⟨0, _⟩  => .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1)))                            -- 78
  | ⟨1, _⟩  => .base (.SLLI .x3 .x2 (7#6))                                             -- 79
  | ⟨2, _⟩  => .base (.ADDI .x4 .x0 (512 : BitVec 12))                                 -- 80
  | ⟨3, _⟩  => .base (.ADD .x4 .x28 .x4)                                               -- 81
  | ⟨4, _⟩  => .base (.ADD .x4 .x4 .x3)                                                -- 82
  | ⟨5, _⟩  => .base (.LD .x10 .x4 (56 : BitVec 12))                                   -- 83
  | ⟨6, _⟩  => .base (.ADDI .x10 .x10 (1 : BitVec 12))                                 -- 84
  | ⟨7, _⟩  => .base (.SD .x4 .x10 (56 : BitVec 12))                                   -- 85
  | ⟨8, _⟩  => .base (.JAL .x0 (Compressor.Common.relJalOff 86 47))                    -- 86
  | ⟨9, _⟩  => .base (.LD .x10 .x4 (48 : BitVec 12))                                   -- 87
  | ⟨10, _⟩ => .base (.ADDI .x10 .x10 (1 : BitVec 12))                                 -- 88
  | ⟨11, _⟩ => .base (.SD .x4 .x10 (48 : BitVec 12))                                   -- 89
  | ⟨12, _⟩ => .base (.JAL .x0 (Compressor.Common.relJalOff 90 37))                    -- 90
  | _       => .base (.ADDI .x0 .x0 (0 : BitVec 12))

private def dpA_instr (k : Nat) : Instruction :=
  match k / 16 with
  | 0 => dpA_b0 ⟨k % 16, Nat.mod_lt _ (by decide)⟩
  | 1 => dpA_b1 ⟨k % 16, Nat.mod_lt _ (by decide)⟩
  | 2 => dpA_b2 ⟨k % 16, Nat.mod_lt _ (by decide)⟩
  | _ => dpA_b3 ⟨k % 16, Nat.mod_lt _ (by decide)⟩

private theorem dpA_slice30_90_eq :
    ((w14SolveBlockTopDPCode 0 0 0).drop 30).take 61 = List.ofFn (fun j : Fin 61 => dpA_instr j.1) := by
  unfold w14SolveBlockTopDPCode; rfl

private theorem dpA_code0_eq (idx : Nat) (h1 : 30 ≤ idx) (h2 : idx < 91) :
    (w14SolveBlockTopDPCode 0 0 0)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega) =
      dpA_instr (idx - 30) := by
  have h := congrArg (fun L => L[idx - 30]?) dpA_slice30_90_eq
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      show 30 + (idx - 30) = idx by omega,
      List.getElem?_eq_getElem (by rw [w14SolveBlockTopDPCode_length]; omega),
      List.getElem?_ofFn, dite_eq_left (by omega)] at h
  exact Option.some.inj h

private theorem dpA_fetch {cfg1 : W6Config} {b2 tInner : Nat}
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP)
      (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (idx : Nat) (hok : 30 ≤ idx ∧ idx < 91 ∧ idx ≠ 44 ∧ idx ≠ 66 ∧ idx ≠ 76)
    {u : State} (hpu : u.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + idx)) :
    fetchAt (w6Image cfg1) u.pc = some (dpA_instr (idx - 30)) := by
  have h := fetch_of_slice hslTop (k := idx) (by rw [w14SolveBlockTopDPCode_length]; omega) hpu
  rw [dp_static_idx_eq (w14EntryBase cfg1) b2 tInner idx (by omega)
        (by omega) (by omega) (by omega) hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      dpA_code0_eq idx hok.1 hok.2.1] at h
  exact h

private theorem dpA_fetch_pc {cfg1 : W6Config} {b2 tInner : Nat}
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP)
      (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (u0 : State) (idx : Nat) (hok : 30 ≤ idx ∧ idx < 91 ∧ idx ≠ 44 ∧ idx ≠ 66 ∧ idx ≠ 76) :
    fetchAt (w6Image cfg1) (pcAt (w14EntryBase cfg1 + w14OffTopDP + idx)) = some (dpA_instr (idx - 30)) :=
  dpA_fetch hslTop idx hok (u := { u0 with pc := pcAt (w14EntryBase cfg1 + w14OffTopDP + idx) }) rfl

private theorem dpA_hlt64_c {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (off : Nat) (hoff : off + 8 ≤ W6_EXTRA_BYTES) :
    w6Heap cfg1 p k a b + W6_BASE_OFF + off < 2 ^ 64 := by
  have h1 := hw.w14_space_lt hkp hp
  have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
    unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
  omega

private theorem dpA_realizes_of_single_ctrl_write {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {vals : Heap} {u v : State} {bad : Nat}
    (hreal : Realizes u (w6Heap cfg1 p k a b) vals)
    (hbad : w6Heap cfg1 p k a b + W6_BASE_OFF ≤ bad)
    (hm : ∀ a0, a0 < 2 ^ 64 → a0 ≠ bad → rdW v a0 = rdW u a0) :
    Realizes v (w6Heap cfg1 p k a b) vals := by
  intro cell hpl; have hhold := hreal cell hpl
  have hfr : CellHeap64.Frame u v (w6Heap cfg1 p k a b) cell := fun idx hidx => by
    have hlt := dp_wordAddress_lt (heap := w6Heap cfg1 p k a b) hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
    have hsb : CellLayout64.scratchBytes = 297132359760 := rfl
    have h1 := hm _ (cell.wordAddress (w6Heap cfg1 p k a b) idx).isLt (by unfold W6_BASE_OFF at hbad; omega)
    unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
  exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩

private theorem dpA_fp_of_single_stack_write {maxDim S a b p k sp f : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5) (hf : f < 16) {u v : State}
    (hm : ∀ a0, a0 < 2 ^ 64 →
      a0 ≠ w6Heap cfg1 p k a b + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) →
      rdW v a0 = rdW u a0) :
    W6FramePreserved (w6Heap cfg1 p k a b) (sp - 1) u v :=
  ⟨fun sl hsl => by
    have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
    have hne : (slotAddress (w6Heap cfg1 p k a b) sl).toNat ≠
        w6Heap cfg1 p k a b + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) := by
      have : (slotAddress (w6Heap cfg1 p k a b) sl).toNat = w6Heap cfg1 p k a b + 8 * sl := by
        unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; omega)]
      have : W6_BASE_OFF = 297132359760 := rfl; omega
    have h1 := hm _ (slotAddress (w6Heap cfg1 p k a b) sl).isLt hne
    unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1,
  fun off hoff _ hcat => by
    have hne : off ≠ W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 :=
      dp_hne_stack (sp - 1) f off (by omega) hf hcat
    have h1 := hm _ (dpA_hlt64_c hw hkp hp off hoff) (by omega); unfold rdW at h1; exact h1⟩

/-! ### Micro-lemmas for Stage A Inner Loop (`47..86 → 87`) -/

private theorem dpA_inner_pre_at {maxDim S a b p k pos s_len b2 tInner sp i' : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hs2 : 2 ≤ s_len) (hs175 : s_len ≤ 175) (hb160 : b2 ≤ 160) (hpos : pos ≤ 1024)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5) (hi' : i' < s_len - 1)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP)
      (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (vals : Heap) (u : State)
    (hpu : u.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 47))
    (hx28u : u.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29u : u.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hspu : u.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr0 : u.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr1 : u.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr3 : u.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 3) = BitVec.ofNat 64 b2)
    (hfr7 : u.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 7) = BitVec.ofNat 64 i')
    (hrealu : Realizes u (w6Heap cfg1 p k a b) vals) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffTopDP
    ∃ u15 stPre cyPre,
      Cps (w6Image cfg1) (some regs1) u u15 stPre cyPre ∧
      u15.pc = pcAt LBL_fn_solve_block ∧
      u15.getReg .x1 = pcAt (base + 67) ∧
      u15.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      u15.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      u15.getReg .x30 = u.getReg .x30 ∧
      Realizes u15 heap1 vals ∧
      W6FramePreserved heap1 (sp - 1) u u15 ∧
      u15.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      u15.getMem (w6CtrlAddr heap1 CTRL_CUR_POS) = BitVec.ofNat 64 (pos + i') ∧
      u15.getMem (w6CtrlAddr heap1 CTRL_CUR_S) = BitVec.ofNat 64 (min b2 (s_len - i')) ∧
      u15.getMem (w6CtrlAddr heap1 CTRL_CUR_IS_TOP) = 0#64 ∧
      (∀ f < 16, u15.getMem (w6StackAddr heap1 (sp - 1) f) = u.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
      stPre ≤ 20 ∧ cyPre ≤ 20 := by
  intro heap1 regs1 base
  have hb40 : base < 2 ^ 40 := by have := hw.hs1.entry_lt_2p20; unfold base w14EntryBase w14OffTopDP at *; omega
  have hsp_lt := (hw.hs1.layout_facts hkp hp).2.2.2.1
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf => dp_stack_off_ok (by omega) hf
  obtain ⟨u1, rFr1, hp1, hm1, _, hx4_1, hr1⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 47)
      (dpA_fetch_pc hslTop u 47 (by decide)) (dpA_fetch_pc hslTop u 48 (by decide))
      (dpA_fetch_pc hslTop u 49 (by decide)) (dpA_fetch_pc hslTop u 50 (by decide))
      (dpA_fetch_pc hslTop u 51 (by decide)) (dpA_fetch_pc hslTop u 52 (by decide))
      hpu hx28u hspu
  have hstack_rd : ∀ f < 16, rdW u1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8)) =
      u.getMem (w6StackAddr heap1 (sp - 1) f) := fun f _ => by
    unfold rdW MachineState.getMem; rw [hm1, dp_stack_addr_eq]
  obtain ⟨u2, r53, hp2, hm2, hx5_2, hr2⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 53 (by decide) (by simpa only [Nat.add_assoc, base] using hp1))
    (by simpa only [Nat.add_assoc, base] using hp1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨u3, r54, hp3, hm3, hx6_3, hr3⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 54 (by decide) (by simpa only [Nat.add_assoc, base] using hp2))
    (by simpa only [Nat.add_assoc, base] using hp2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hr2 .x4 (by decide), hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 8) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  obtain ⟨u4, r55, hp4, hm4, hx8_4, hr4⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 55 (by decide) (by simpa only [Nat.add_assoc, base] using hp3))
    (by simpa only [Nat.add_assoc, base] using hp3) (dp_ctrl_buf hw hkp hp _ (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hr3 .x4 (by decide), hr2 .x4 (by decide), hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 24) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  obtain ⟨u5, r56, hp5, hm5, hx10_5, hr5⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 56 (by decide) (by simpa only [Nat.add_assoc, base] using hp4))
    (by simpa only [Nat.add_assoc, base] using hp4) (dp_ctrl_buf hw hkp hp _ (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hr4 .x4 (by decide), hr3 .x4 (by decide), hr2 .x4 (by decide), hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 56) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  obtain ⟨u6, r57, hp6, hm6, hx11_6, hr6⟩ := step_addi_ex (regions := regs1)
    (dpA_fetch hslTop 57 (by decide) (by simpa only [Nat.add_assoc, base] using hp5))
    (by simpa only [Nat.add_assoc, base] using hp5) (by decide)
  have hmu6 : u6.mem = u.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hx5_v : u6.getReg .x5 = BitVec.ofNat 64 pos := by
    rw [hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hx5_2, Nat.mul_zero, Nat.add_zero, hstack_rd 0 (by decide), hfr0]
  have hx6_v : u6.getReg .x6 = BitVec.ofNat 64 s_len := by
    rw [hr6 .x6 (by decide), hr5 .x6 (by decide), hr4 .x6 (by decide), hx6_3, Nat.mul_zero, Nat.add_zero,
        show rdW u2 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hm2], hstack_rd 1 (by decide), hfr1]
  have hx8_v : u6.getReg .x8 = BitVec.ofNat 64 b2 := by
    rw [hr6 .x8 (by decide), hr5 .x8 (by decide), hx8_4, Nat.mul_zero, Nat.add_zero,
        show rdW u3 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hm3, hm2], hstack_rd 3 (by decide), hfr3]
  have hx10_v : u6.getReg .x10 = BitVec.ofNat 64 i' := by
    rw [hr6 .x10 (by decide), hx10_5, Nat.mul_zero, Nat.add_zero,
        show rdW u4 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2], hstack_rd 7 (by decide), hfr7]
  have hx11_v : u6.getReg .x11 = BitVec.ofNat 64 (s_len - 1) := by
    rw [hx11_6, hr5 .x6 (by decide), hr4 .x6 (by decide), hx6_3, Nat.mul_zero, Nat.add_zero,
        show rdW u2 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hm2], hstack_rd 1 (by decide), hfr1,
        dp_add_neg1 s_len (Nat.le_trans (by decide) hs2) (Nat.lt_of_le_of_lt hs175 (by decide))]
  obtain ⟨u7, r58, hp7, hm7, hr7⟩ := step_bge_nt_ex (regions := regs1)
    (dpA_fetch hslTop 58 (by decide) (by simpa only [Nat.add_assoc, base] using hp6))
    (by simpa only [Nat.add_assoc, base] using hp6)
    (by rw [hx10_v, hx11_v, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
  obtain ⟨u8, r59, hp8, hm8, hx12_8, hr8⟩ := step_add_ex (regions := regs1)
    (dpA_fetch hslTop 59 (by decide) (by simpa only [Nat.add_assoc, base] using hp7))
    (by simpa only [Nat.add_assoc, base] using hp7) (by decide)
  have hx28_u8 : u8.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hr8 .x28 (by decide)).trans ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide) (by decide) (by decide)).trans hx28u)))))))
  obtain ⟨u9, r60, hp9, hwu9, hfu9, hr9⟩ := step_sd_buf_ex (regions := regs1)
    (dpA_fetch hslTop 60 (by decide) (by simpa only [Nat.add_assoc, base] using hp8))
    (by simpa only [Nat.add_assoc, base] using hp8) (dp_ctrl_buf hw hkp hp 64 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hx28_u8, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨u10, r61, hp10, hm10, hx13_10, hr10⟩ := step_sub_ex (regions := regs1)
    (dpA_fetch hslTop 61 (by decide) (by simpa only [Nat.add_assoc, base] using hp9))
    (by simpa only [Nat.add_assoc, base] using hp9) (by decide)
  have hx13_v : u10.getReg .x13 = BitVec.ofNat 64 (s_len - i') := by
    rw [hx13_10, hr9 .x6, hr8 .x6 (by decide), hr7 .x6, hx6_v, hr9 .x10, hr8 .x10 (by decide), hr7 .x10, hx10_v]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  have hx8_u10 : u10.getReg .x8 = BitVec.ofNat 64 b2 :=
    (hr10 .x8 (by decide)).trans ((hr9 .x8).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8).trans hx8_v)))
  let L := min b2 (s_len - i')
  have hmin_step : ∃ u12, GuardedRunsLe regs1 (w6Image cfg1) u10 u12 2 2 ∧
      u12.pc = pcAt (base + 64) ∧ u12.mem = u10.mem ∧
      u12.getReg .x13 = BitVec.ofNat 64 L ∧
      (∀ r, r ≠ .x13 → u12.getReg r = u10.getReg r) := by
    by_cases hlt : s_len - i' < b2
    · obtain ⟨u11, r62, hp11, hm11, hr11⟩ := step_blt_taken_ex (regions := regs1)
        (dpA_fetch hslTop 62 (by decide) (by simpa only [Nat.add_assoc, base] using hp10))
        (by simpa only [Nat.add_assoc, base] using hp10)
        (by rw [hx13_v, hx8_u10, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
        (dp_pcAt_br base hb40 (by decide) (by decide))
      exact ⟨u11, (GuardedRunsLe.of_exact r62).mono (by omega) (by omega), hp11, hm11,
        by rw [hr11 .x13, hx13_v]; congr 1; dsimp only [L]; omega, fun r _ => hr11 r⟩
    · obtain ⟨u11, r62, hp11, hm11, hr11⟩ := step_blt_nt_ex (regions := regs1)
        (dpA_fetch hslTop 62 (by decide) (by simpa only [Nat.add_assoc, base] using hp10))
        (by simpa only [Nat.add_assoc, base] using hp10)
        (by rw [hx13_v, hx8_u10, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
      obtain ⟨u12, r63, hp12, hm12, hx13_12, hr12⟩ := step_addi_ex (regions := regs1)
        (dpA_fetch hslTop 63 (by decide) (by simpa only [Nat.add_assoc, base] using hp11))
        (by simpa only [Nat.add_assoc, base] using hp11) (by decide)
      exact ⟨u12, GuardedRunsLe.of_exact (r62.thenDo r63), by simpa only [Nat.add_assoc, base] using hp12, hm12.trans hm11,
        by rw [hx13_12, hr11 .x8, hx8_u10, sext12_zero, BitVec.add_zero]; congr 1; dsimp only [L]; omega,
        fun r hr => (hr12 r hr).trans (hr11 r)⟩
  obtain ⟨u12, rMin, hp12, hm12, hx13_12, hr12⟩ := hmin_step
  have hx28_u12 : u12.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hr12 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans ((hr9 .x28).trans hx28_u8))
  obtain ⟨u13, r64, hp13, hwu13, hfu13, hr13⟩ := step_sd_buf_ex (regions := regs1)
    (dpA_fetch hslTop 64 (by decide) hp12)
    hp12 (dp_ctrl_buf hw hkp hp 72 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hx28_u12, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨u14, r65, hp14, hwu14, hfu14, hr14⟩ := step_sd_buf_ex (regions := regs1)
    (dpA_fetch hslTop 65 (by decide) (by simpa only [Nat.add_assoc, base] using hp13))
    (by simpa only [Nat.add_assoc, base] using hp13) (dp_ctrl_buf hw hkp hp 88 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hr13 .x28, hx28_u12, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  have hf66 : fetchAt (w6Image cfg1) u14.pc = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3482) LBL_fn_solve_block) := by
    have h := fetch_of_slice hslTop (k := 66) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hp14)
    rwa [dp_slot_66 (w14EntryBase cfg1) b2 tInner] at h
  have hu14_pc : u14.pc = pcAt (w14EntryBase cfg1 + 3482) := by
    rw [hp14]; refine congrArg pcAt ?_; show w14EntryBase cfg1 + w14OffTopDP + 64 + 1 + 1 = _; unfold w14OffTopDP; omega
  obtain ⟨u15, r66, hp15, hm15, hx1_15, hr15⟩ := step_jal_ex (regions := regs1) hf66 hu14_pc
    (w14JalAbs_target (w14EntryBase cfg1 + 3482) LBL_fn_solve_block (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_solve_block; decide)) (by decide)
  have hmu15 : ∀ a0, a0 < 2 ^ 64 → a0 ≠ heap1 + W6_BASE_OFF + 64 → a0 ≠ heap1 + W6_BASE_OFF + 72 → a0 ≠ heap1 + W6_BASE_OFF + 88 →
      rdW u15 a0 = rdW u a0 := fun a0 ha h64 h72 h88 => by
    rw [show rdW u15 a0 = rdW u14 a0 by unfold rdW MachineState.getMem; rw [hm15],
        hfu14 a0 ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h88),
        hfu13 a0 ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h72),
        show rdW u12 a0 = rdW u9 a0 by unfold rdW MachineState.getMem; rw [hm12, hm10],
        hfu9 a0 ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h64)]
    unfold rdW MachineState.getMem; rw [hm8, hm7, hmu6]
  have hfp_u15 : W6FramePreserved heap1 (sp - 1) u u15 :=
    ⟨fun sl hsl => by
      have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
      have h1 := hmu15 (slotAddress heap1 sl).toNat (slotAddress heap1 sl).isLt
        (by have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_CUR_POS) (slot := sl) (by decide) hsl64 hsp_lt
            intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_CUR_POS; rw [bv64_toNat_eq (dpA_hlt64_c hw hkp hp 64 (by decide))]; exact heq.symm)
        (by have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_CUR_S) (slot := sl) (by decide) hsl64 hsp_lt
            intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_CUR_S; rw [bv64_toNat_eq (dpA_hlt64_c hw hkp hp 72 (by decide))]; exact heq.symm)
        (by have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_CUR_IS_TOP) (slot := sl) (by decide) hsl64 hsp_lt
            intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_CUR_IS_TOP; rw [bv64_toNat_eq (dpA_hlt64_c hw hkp hp 88 (by decide))]; exact heq.symm)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1,
    fun off hoff _ hcat => by
      have hne : off ≠ 64 ∧ off ≠ 72 ∧ off ≠ 88 := by
        rcases hcat with h1 | ⟨h2a, _⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl|rfl|rfl|rfl|rfl <;> decide
        · omega
        · have : W6_CE_OFF = 9480 := rfl; omega
      have h1 := hmu15 _ (dpA_hlt64_c hw hkp hp off hoff) (by omega) (by omega) (by omega); unfold rdW at h1; exact h1⟩
  have hreal_u15 : Realizes u15 heap1 vals := by
    intro cell hpl; have hhold := hrealu cell hpl
    have hfr : CellHeap64.Frame u u15 heap1 cell := fun idx hidx => by
      have hlt := dp_wordAddress_lt (heap := heap1) hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
      have hsb : CellLayout64.scratchBytes = 297132359760 := rfl
      have h1 := hmu15 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  have hret67 : pcAt (w14EntryBase cfg1 + 3482 + 1) = pcAt (base + 67) := by
    refine congrArg pcAt ?_; show _ = w14EntryBase cfg1 + w14OffTopDP + 67; unfold w14OffTopDP; omega
  obtain ⟨stM, cyM, cMin, hstM, hcyM⟩ := guardedRunsLe_to_cps rMin
  have cPre1 := guardedRuns_to_cps (((((((((rFr1.thenDo r53).thenDo r54).thenDo r55).thenDo r56).thenDo r57).thenDo r58).thenDo r59).thenDo r60).thenDo r61)
  have cPre2 := guardedRuns_to_cps ((r64.thenDo r65).thenDo r66)
  refine ⟨u15, _, _, (cPre1.trans cMin).trans cPre2, hp15, by rw [hx1_15, hret67],
    (hr15 .x28 (by decide)).trans ((hr14 .x28).trans ((hr13 .x28).trans hx28_u12)),
    (hr15 .x29 (by decide)).trans ((hr14 .x29).trans ((hr13 .x29).trans ((hr12 .x29 (by decide)).trans ((hr10 .x29 (by decide)).trans ((hr9 .x29).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide) (by decide) (by decide)).trans hx29u))))))))))))),
    (hr15 .x30 (by decide)).trans ((hr14 .x30).trans ((hr13 .x30).trans ((hr12 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans ((hr9 .x30).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30).trans ((hr6 .x30 (by decide)).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide) (by decide) (by decide)))))))))))))),
    hreal_u15, hfp_u15,
    by rw [w6CtrlAddr_eq]; change rdW u15 (heap1 + W6_BASE_OFF + 40) = _; rw [hmu15 _ (dpA_hlt64_c hw hkp hp 40 (by decide)) (by omega) (by omega) (by omega)]; exact hspu,
    by rw [w6CtrlAddr_eq]; change rdW u15 (heap1 + W6_BASE_OFF + 64) = _; rw [show rdW u15 _ = rdW u14 _ by unfold rdW MachineState.getMem; rw [hm15], hfu14 _ (dpA_hlt64_c hw hkp hp 64 (by decide)) (by omega), hfu13 _ (dpA_hlt64_c hw hkp hp 64 (by decide)) (by omega), show rdW u12 _ = rdW u9 _ by unfold rdW MachineState.getMem; rw [hm12, hm10], show heap1 + W6_BASE_OFF + 64 = heap1 + W6_BASE_OFF + 64 + 8 * 0 by omega, hwu9, hx12_8, hr7 .x5, hx5_v, hr7 .x10, hx10_v, bv64_add],
    by rw [w6CtrlAddr_eq]; change rdW u15 (heap1 + W6_BASE_OFF + 72) = _; rw [show rdW u15 _ = rdW u14 _ by unfold rdW MachineState.getMem; rw [hm15], hfu14 _ (dpA_hlt64_c hw hkp hp 72 (by decide)) (by omega), show heap1 + W6_BASE_OFF + 72 = heap1 + W6_BASE_OFF + 72 + 8 * 0 by omega, hwu13, hx13_12],
    by rw [w6CtrlAddr_eq]; change rdW u15 (heap1 + W6_BASE_OFF + 88) = _; rw [show rdW u15 _ = rdW u14 _ by unfold rdW MachineState.getMem; rw [hm15], show heap1 + W6_BASE_OFF + 88 = heap1 + W6_BASE_OFF + 88 + 8 * 0 by omega, hwu14, Compressor.Common.getReg_x0],
    fun f hf => by
      have hok := hfr_ok f hf
      rw [dp_stack_addr_eq]; change rdW u15 _ = _
      have h1 := hmu15 _ (dpA_hlt64_c hw hkp hp _ hok.1) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega)
      unfold rdW at h1; exact h1,
    by omega, by omega⟩

private theorem dpA_inner_mid_at {maxDim S a b p k pos s_len b2 tInner sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP)
      (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (v0 : State)
    (hpv0 : v0.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 67))
    (hx28_v0 : v0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29_v0 : v0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hsp_v0 : v0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr0 : v0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr1 : v0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffTopDP
    ∃ v5,
      GuardedRuns regs1 (w6Image cfg1) v0 v5 10 10 ∧
      v5.pc = pcAt LBL_fn_local_lll ∧
      v5.mem = v0.mem ∧
      v5.getReg .x1 = pcAt (base + 77) ∧
      v5.getReg .x10 = BitVec.ofNat 64 pos ∧
      v5.getReg .x11 = BitVec.ofNat 64 (pos + s_len) ∧
      v5.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      v5.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      v5.getReg .x30 = v0.getReg .x30 := by
  intro heap1 regs1 base
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf => dp_stack_off_ok (by omega) hf
  obtain ⟨v1, rFr2, hpv1, hmv1, _, hx4_v1, hrv1⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 67)
      (dpA_fetch_pc hslTop v0 67 (by decide)) (dpA_fetch_pc hslTop v0 68 (by decide))
      (dpA_fetch_pc hslTop v0 69 (by decide)) (dpA_fetch_pc hslTop v0 70 (by decide))
      (dpA_fetch_pc hslTop v0 71 (by decide)) (dpA_fetch_pc hslTop v0 72 (by decide))
      hpv0 hx28_v0 hsp_v0
  obtain ⟨v2, r73, hpv2, hmv2, hx10_v2, hrv2⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 73 (by decide) (by simpa only [Nat.add_assoc, base] using hpv1))
    (by simpa only [Nat.add_assoc, base] using hpv1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hx4_v1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨v3, r74, hpv3, hmv3, hx6_v3, hrv3⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 74 (by decide) (by simpa only [Nat.add_assoc, base] using hpv2))
    (by simpa only [Nat.add_assoc, base] using hpv2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hrv2 .x4 (by decide), hx4_v1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 8) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  obtain ⟨v4, r75, hpv4, hmv4, hx11_v4, hrv4⟩ := step_add_ex (regions := regs1)
    (dpA_fetch hslTop 75 (by decide) (by simpa only [Nat.add_assoc, base] using hpv3))
    (by simpa only [Nat.add_assoc, base] using hpv3) (by decide)
  have hf76 : fetchAt (w6Image cfg1) v4.pc = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3492) LBL_fn_local_lll) := by
    have h := fetch_of_slice hslTop (k := 76) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hpv4)
    rwa [dp_slot_76 (w14EntryBase cfg1) b2 tInner] at h
  have hv4_pc : v4.pc = pcAt (w14EntryBase cfg1 + 3492) := by
    rw [hpv4]; refine congrArg pcAt ?_; unfold w14OffTopDP; omega
  obtain ⟨v5, r76, hpv5, hmv5, hx1_v5, hrv5⟩ := step_jal_ex (regions := regs1) hf76 hv4_pc
    (w14JalAbs_target (w14EntryBase cfg1 + 3492) LBL_fn_local_lll (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_local_lll; decide)) (by decide)
  have hret77 : pcAt (w14EntryBase cfg1 + 3492 + 1) = pcAt (base + 77) := by
    refine congrArg pcAt ?_; show _ = w14EntryBase cfg1 + w14OffTopDP + 77; unfold w14OffTopDP; omega
  have h1 : rdW v1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 0) * 8)) = v0.getMem (w6StackAddr heap1 (sp - 1) 0) := by
    unfold rdW MachineState.getMem; rw [hmv1, dp_stack_addr_eq]
  have h2 : rdW v2 (w6Heap cfg1 p k a b + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8) + 0) = v0.getMem (w6StackAddr heap1 (sp - 1) 1) := by
    unfold rdW MachineState.getMem; rw [hmv2, hmv1, dp_stack_addr_eq]; rfl
  refine ⟨v5, (((rFr2.thenDo r73).thenDo r74).thenDo r75).thenDo r76, hpv5,
    hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1))),
    by rw [hx1_v5, hret77],
    by rw [hrv5 .x10 (by decide), hrv4 .x10 (by decide), hrv3 .x10 (by decide), hx10_v2, Nat.mul_zero, Nat.add_zero, h1, hfr0],
    by rw [hrv5 .x11 (by decide), hx11_v4, hrv3 .x10 (by decide), hx10_v2, hx6_v3, Nat.mul_zero, Nat.add_zero, h1, h2, hfr0, hfr1, bv64_add],
    (hrv5 .x28 (by decide)).trans ((hrv4 .x28 (by decide)).trans ((hrv3 .x28 (by decide)).trans ((hrv2 .x28 (by decide)).trans ((hrv1 .x28 (by decide) (by decide) (by decide)).trans hx28_v0)))),
    (hrv5 .x29 (by decide)).trans ((hrv4 .x29 (by decide)).trans ((hrv3 .x29 (by decide)).trans ((hrv2 .x29 (by decide)).trans ((hrv1 .x29 (by decide) (by decide) (by decide)).trans hx29_v0)))),
    (hrv5 .x30 (by decide)).trans ((hrv4 .x30 (by decide)).trans ((hrv3 .x30 (by decide)).trans ((hrv2 .x30 (by decide)).trans (hrv1 .x30 (by decide) (by decide) (by decide)))))⟩

private theorem dpA_inner_post_at {maxDim S a b p k b2 tInner sp i' : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP)
      (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (vals2 : Heap) (w0 : State)
    (hpw0 : w0.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 77))
    (hx28_w0 : w0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29_w0 : w0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hw0_sp : w0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hw0_i : w0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 7) = BitVec.ofNat 64 i')
    (hreal2 : Realizes w0 (w6Heap cfg1 p k a b) vals2) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffTopDP
    ∃ w5,
      GuardedRuns regs1 (w6Image cfg1) w0 w5 10 10 ∧
      w5.pc = pcAt (base + 47) ∧
      w5.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      w5.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      w5.getReg .x30 = w0.getReg .x30 ∧
      Realizes w5 heap1 vals2 ∧
      w5.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      w5.getMem (w6StackAddr heap1 (sp - 1) 7) = BitVec.ofNat 64 (i' + 1) ∧
      (∀ f < 16, f ≠ 7 → w5.getMem (w6StackAddr heap1 (sp - 1) f) = w0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
      W6FramePreserved heap1 (sp - 1) w0 w5 := by
  intro heap1 regs1 base
  have hb40 : base < 2 ^ 40 := by have := hw.hs1.entry_lt_2p20; unfold base w14EntryBase w14OffTopDP at *; omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf => dp_stack_off_ok (by omega) hf
  obtain ⟨w1, rFr3, hpw1, hmw1, _, hx4_w1, hrw1⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 77)
      (dpA_fetch_pc hslTop w0 77 (by decide)) (dpA_fetch_pc hslTop w0 78 (by decide))
      (dpA_fetch_pc hslTop w0 79 (by decide)) (dpA_fetch_pc hslTop w0 80 (by decide))
      (dpA_fetch_pc hslTop w0 81 (by decide)) (dpA_fetch_pc hslTop w0 82 (by decide))
      hpw0 hx28_w0 hw0_sp
  obtain ⟨w2, r83, hpw2, hmw2, hx10_w2, hrw2⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 83 (by decide) (by simpa only [Nat.add_assoc, base] using hpw1))
    (by simpa only [Nat.add_assoc, base] using hpw1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hx4_w1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 56) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  obtain ⟨w3, r84, hpw3, hmw3, hx10_w3, hrw3⟩ := step_addi_ex (regions := regs1)
    (dpA_fetch hslTop 84 (by decide) (by simpa only [Nat.add_assoc, base] using hpw2))
    (by simpa only [Nat.add_assoc, base] using hpw2) (by decide)
  obtain ⟨w4, r85, hpw4, hww4, hfw4, hrw4⟩ := step_sd_buf_ex (regions := regs1)
    (dpA_fetch hslTop 85 (by decide) (by simpa only [Nat.add_assoc, base] using hpw3))
    (by simpa only [Nat.add_assoc, base] using hpw3) (dp_ctrl_buf hw hkp hp _ (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 true) (i := 0) (by decide)
    (by rw [hrw3 .x4 (by decide), hrw2 .x4 (by decide), hx4_w1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 56) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega)
  obtain ⟨w5, r86, hpw5, hmw5, hrw5⟩ := step_j_ex (regions := regs1)
    (dpA_fetch hslTop 86 (by decide) (by simpa only [Nat.add_assoc, base] using hpw4))
    (by simpa only [Nat.add_assoc, base] using hpw4) (dp_pcAt_jal base hb40 (by decide) (by decide))
  have hmw5_w0 : ∀ a0, a0 < 2 ^ 64 → a0 ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) → rdW w5 a0 = rdW w0 a0 := fun a0 ha hne => by
    rw [show rdW w5 a0 = rdW w4 a0 by unfold rdW MachineState.getMem; rw [hmw5],
        hfw4 a0 ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]
    unfold rdW MachineState.getMem; rw [hmw3, hmw2, hmw1]
  refine ⟨w5, (((rFr3.thenDo r83).thenDo r84).thenDo r85).thenDo r86, hpw5,
    (hrw5 .x28).trans ((hrw4 .x28).trans ((hrw3 .x28 (by decide)).trans ((hrw2 .x28 (by decide)).trans ((hrw1 .x28 (by decide) (by decide) (by decide)).trans hx28_w0)))),
    (hrw5 .x29).trans ((hrw4 .x29).trans ((hrw3 .x29 (by decide)).trans ((hrw2 .x29 (by decide)).trans ((hrw1 .x29 (by decide) (by decide) (by decide)).trans hx29_w0)))),
    (hrw5 .x30).trans ((hrw4 .x30).trans ((hrw3 .x30 (by decide)).trans ((hrw2 .x30 (by decide)).trans (hrw1 .x30 (by decide) (by decide) (by decide))))),
    dpA_realizes_of_single_ctrl_write hw hkp hp hreal2 (Nat.le_add_right _ _) hmw5_w0,
    by rw [w6CtrlAddr_eq]; change rdW w5 (heap1 + W6_BASE_OFF + 40) = _; rw [hmw5_w0 _ (dpA_hlt64_c hw hkp hp 40 (by decide)) (by have : W6_STACK_OFF = 512 := rfl; omega)]; exact hw0_sp,
    by rw [dp_stack_addr_eq]; change rdW w5 _ = _
       rw [show rdW w5 _ = rdW w4 _ by unfold rdW MachineState.getMem; rw [hmw5],
           show heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) =
                heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) + 8 * 0 by omega,
           hww4, hx10_w3, hx10_w2, Nat.mul_zero, Nat.add_zero]
       have h1 : rdW w1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8)) = w0.getMem (w6StackAddr heap1 (sp - 1) 7) := by
         unfold rdW MachineState.getMem; rw [hmw1, dp_stack_addr_eq]
       rw [h1, hw0_i, dp_signExtend12_lit _ (by decide), bv64_add],
    fun f hf h7 => by
      rw [dp_stack_addr_eq]; change rdW w5 _ = _
      rw [hmw5_w0 _ (dpA_hlt64_c hw hkp hp _ (hfr_ok f hf).1) (by omega)],
    dpA_fp_of_single_stack_write hw hkp hp hsp1 hsp5 (by decide) hmw5_w0⟩

private theorem dpA_inner_exit_at {maxDim S a b p k s_len b2 tInner sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hs2 : 2 ≤ s_len) (hs175 : s_len ≤ 175) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP)
      (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (u : State)
    (hpu : u.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 47))
    (hx28u : u.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29u : u.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hspu : u.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr1 : u.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr7 : u.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 7) = BitVec.ofNat 64 (s_len - 1)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffTopDP
    ∃ tf,
      GuardedRuns regs1 (w6Image cfg1) u tf 12 12 ∧
      tf.pc = pcAt (base + 87) ∧
      tf.mem = u.mem ∧
      tf.getReg .x4 = w6StackAddr heap1 (sp - 1) 0 ∧
      tf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      tf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      tf.getReg .x30 = u.getReg .x30 := by
  intro heap1 regs1 base
  have hb40 : base < 2 ^ 40 := by have := hw.hs1.entry_lt_2p20; unfold base w14EntryBase w14OffTopDP at *; omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf => dp_stack_off_ok (by omega) hf
  obtain ⟨u1, rFr, hp1, hm1, _, hx4_1, hr1⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 47)
      (dpA_fetch_pc hslTop u 47 (by decide)) (dpA_fetch_pc hslTop u 48 (by decide))
      (dpA_fetch_pc hslTop u 49 (by decide)) (dpA_fetch_pc hslTop u 50 (by decide))
      (dpA_fetch_pc hslTop u 51 (by decide)) (dpA_fetch_pc hslTop u 52 (by decide))
      hpu hx28u hspu
  obtain ⟨u2, r53, hp2, hm2, _, hr2⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 53 (by decide) (by simpa only [Nat.add_assoc, base] using hp1))
    (by simpa only [Nat.add_assoc, base] using hp1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨u3, r54, hp3, hm3, hx6_3, hr3⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 54 (by decide) (by simpa only [Nat.add_assoc, base] using hp2))
    (by simpa only [Nat.add_assoc, base] using hp2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hr2 .x4 (by decide), hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 8) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  obtain ⟨u4, r55, hp4, hm4, _, hr4⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 55 (by decide) (by simpa only [Nat.add_assoc, base] using hp3))
    (by simpa only [Nat.add_assoc, base] using hp3) (dp_ctrl_buf hw hkp hp _ (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hr3 .x4 (by decide), hr2 .x4 (by decide), hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 24) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  obtain ⟨u5, r56, hp5, hm5, hx10_5, hr5⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 56 (by decide) (by simpa only [Nat.add_assoc, base] using hp4))
    (by simpa only [Nat.add_assoc, base] using hp4) (dp_ctrl_buf hw hkp hp _ (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hr4 .x4 (by decide), hr3 .x4 (by decide), hr2 .x4 (by decide), hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 56) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  obtain ⟨u6, r57, hp6, hm6, hx11_6, hr6⟩ := step_addi_ex (regions := regs1)
    (dpA_fetch hslTop 57 (by decide) (by simpa only [Nat.add_assoc, base] using hp5))
    (by simpa only [Nat.add_assoc, base] using hp5) (by decide)
  have hx10_u6 : u6.getReg .x10 = BitVec.ofNat 64 (s_len - 1) := by
    rw [hr6 .x10 (by decide), hx10_5, Nat.mul_zero, Nat.add_zero]
    have : rdW u4 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8)) = u.getMem (w6StackAddr heap1 (sp - 1) 7) := by
      unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1, dp_stack_addr_eq]
    rw [this, hfr7]
  have hx11_u6 : u6.getReg .x11 = BitVec.ofNat 64 (s_len - 1) := by
    rw [hx11_6, hr5 .x6 (by decide), hr4 .x6 (by decide), hx6_3, Nat.mul_zero, Nat.add_zero]
    have : rdW u2 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8)) = u.getMem (w6StackAddr heap1 (sp - 1) 1) := by
      unfold rdW MachineState.getMem; rw [hm2, hm1, dp_stack_addr_eq]
    rw [this, hfr1, dp_add_neg1 s_len (Nat.le_trans (by decide) hs2) (Nat.lt_of_le_of_lt hs175 (by decide))]
  obtain ⟨tf, r58, hptf, hmtf, hrtf⟩ := step_bge_taken_ex (regions := regs1)
    (dpA_fetch hslTop 58 (by decide) (by simpa only [Nat.add_assoc, base] using hp6))
    (by simpa only [Nat.add_assoc, base] using hp6) (by rw [hx10_u6, hx11_u6]) (dp_pcAt_br base hb40 (by decide) (by decide))
  refine ⟨tf, (((((rFr.thenDo r53).thenDo r54).thenDo r55).thenDo r56).thenDo r57).thenDo r58, hptf,
    hmtf.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
    (hrtf .x4).trans ((hr6 .x4 (by decide)).trans ((hr5 .x4 (by decide)).trans ((hr4 .x4 (by decide)).trans ((hr3 .x4 (by decide)).trans ((hr2 .x4 (by decide)).trans hx4_1))))),
    (hrtf .x28).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide) (by decide) (by decide)).trans hx28u)))))),
    (hrtf .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide) (by decide) (by decide)).trans hx29u)))))),
    (hrtf .x30).trans ((hr6 .x30 (by decide)).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide) (by decide) (by decide)))))))⟩

private theorem dpA_inner_pot_step {n pos s_len b2 i' : Nat} {S_in : List Nat}
    {st0 st st1 st2 : Core.State n n}
    (hs2 : 2 ≤ s_len) (hstop : pos + s_len ≤ n) (hb2 : 2 ≤ b2) (hb160 : b2 ≤ 160) (hi' : i' < s_len - 1)
    (hbdry : TargetBounds.Boundary st0) (hbdryu : TargetBounds.Boundary st)
    (hbdry1 : TargetBounds.Boundary st1) (hbdry2 : TargetBounds.Boundary st2)
    (hDoutu : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st j = D st0 j)
    (hDout1 : ∀ j : Fin (n + 1), (j.1 ≤ pos + i' ∨ pos + i' + min b2 (s_len - i') ≤ j.1) → D st1 j = D st j)
    (hDout2 : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st2 j = D st1 j)
    (hDle2 : ∀ j : Fin (n + 1), D st2 j ≤ D st1 j)
    (hpot0 : ∀ r ≤ s_len, blockPot st0 pos s_len hstop r ≤ (S_in.getD r 0 : ℝ) / (D24 : ℝ))
    (hpotu : ∀ r ≤ i', blockPot st pos s_len hstop r ≤
      ((gsTourFastAux s_len b2 (s_len - 1) 0 0 (S_in.drop b2) [0]).getD r 0 : ℝ) / (D24 : ℝ))
    (hDtailu : ∀ r (_hr1 : min (i' + b2) s_len ≤ r) (hr2 : r ≤ s_len), D st ⟨pos + r, by omega⟩ ≤ D st0 ⟨pos + r, by omega⟩)
    (hsvp1 : W6ApproxSVP st1 (pos + i') (min b2 (s_len - i'))) :
    let out := gsTourFastAux s_len b2 (s_len - 1) 0 0 (S_in.drop b2) [0]
    (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st2 j = D st0 j) ∧
    (∀ r ≤ i' + 1, blockPot st2 pos s_len hstop r ≤ (out.getD r 0 : ℝ) / (D24 : ℝ)) ∧
    (∀ r (_hr1 : min (i' + 1 + b2) s_len ≤ r) (hr2 : r ≤ s_len), D st2 ⟨pos + r, by omega⟩ ≤ D st0 ⟨pos + r, by omega⟩) := by
  intro out
  let L := min b2 (s_len - i')
  have hD_st2_out : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st2 j = D st0 j := fun j hj =>
    (hDout2 j hj).trans ((hDout1 j (by rcases hj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))).trans (hDoutu j hj))
  have hD_st1_end : D st1 ⟨pos, by omega⟩ = D st ⟨pos, by omega⟩ ∧ D st1 ⟨pos + s_len, by omega⟩ = D st ⟨pos + s_len, by omega⟩ :=
    ⟨hDout1 ⟨pos, by omega⟩ (Or.inl (by dsimp; omega)), hDout1 ⟨pos + s_len, by omega⟩ (Or.inr (by dsimp; omega))⟩
  have hD_st2_end : D st2 ⟨pos, by omega⟩ = D st1 ⟨pos, by omega⟩ ∧ D st2 ⟨pos + s_len, by omega⟩ = D st1 ⟨pos + s_len, by omega⟩ :=
    ⟨hDout2 ⟨pos, by omega⟩ (Or.inl le_rfl), hDout2 ⟨pos + s_len, by omega⟩ (Or.inr le_rfl)⟩
  refine ⟨hD_st2_out, fun r hr => ?_, fun r hr1 hr2 =>
    (hDle2 ⟨pos + r, by omega⟩).trans (by
      rw [hDout1 ⟨pos + r, by omega⟩ (Or.inr (by dsimp; omega))]
      exact hDtailu r (by omega) hr2)⟩
  by_cases hri : r ≤ i'
  · have hDle_r : D st2 ⟨pos + r, by omega⟩ ≤ D st ⟨pos + r, by omega⟩ :=
      (hDle2 ⟨pos + r, by omega⟩).trans (by rw [hDout1 ⟨pos + r, by omega⟩ (Or.inl (by dsimp; omega))])
    exact (blockPot_mono_D hbdryu hbdry2 hstop (by omega) (hD_st2_end.1.trans hD_st1_end.1) (hD_st2_end.2.trans hD_st1_end.2) hDle_r).trans (hpotu r hri)
  · have hreq : r = i' + 1 := by omega
    subst hreq
    have hstep1 := approxSVP_to_blockPot_step (i := i') hbdry1 hs2 hb2 hb160 hstop (by omega) hsvp1
    have hstep2 : blockPot st2 pos s_len hstop (i' + 1) ≤ blockPot st1 pos s_len hstop (i' + 1) :=
      blockPot_mono_D hbdry1 hbdry2 hstop (by omega) hD_st2_end.1 hD_st2_end.2 (hDle2 ⟨pos + (i' + 1), by omega⟩)
    have hpot_st1_i' : blockPot st1 pos s_len hstop i' = blockPot st pos s_len hstop i' := by
      have hD1 := hDout1 ⟨pos + i', by omega⟩ (Or.inl (by dsimp; omega))
      exact le_antisymm (blockPot_mono_D hbdryu hbdry1 hstop (by omega) hD_st1_end.1 hD_st1_end.2 (le_of_eq hD1))
        (blockPot_mono_D hbdry1 hbdryu hstop (by omega) hD_st1_end.1.symm hD_st1_end.2.symm (le_of_eq hD1.symm))
    have hpot_st1_tail : blockPot st1 pos s_len hstop (i' + L) ≤
        (if i' + b2 < s_len then (S_in.getD (i' + b2) 0 : ℝ) / (D24 : ℝ) else 0) := by
      by_cases hlt : i' + b2 < s_len
      · rw [ite_eq_left hlt]
        have hLeq : i' + L = i' + b2 := by dsimp only [L]; omega
        rw [hLeq]
        have hD_le0 : D st1 ⟨pos + (i' + b2), by omega⟩ ≤ D st0 ⟨pos + (i' + b2), by omega⟩ := by
          rw [hDout1 ⟨pos + (i' + b2), by omega⟩ (Or.inr (by dsimp; omega))]
          exact hDtailu (i' + b2) (by omega) (by omega)
        exact (blockPot_mono_D hbdry hbdry1 hstop (by omega) (hD_st1_end.1.trans (hDoutu ⟨pos, by omega⟩ (Or.inl le_rfl)))
          (hD_st1_end.2.trans (hDoutu ⟨pos + s_len, by omega⟩ (Or.inr le_rfl))) hD_le0).trans (hpot0 (i' + b2) (by omega))
      · rw [ite_eq_right hlt]
        have hLeq : i' + L = s_len := by dsimp only [L]; omega
        rw [hLeq, blockPot_s (Nat.le_trans (by decide) hs2) hstop]
    exact dp_gsTour_single_step_le hs2 hb2 (by omega) (hpot_st1_i'.symm ▸ hpotu i' le_rfl) hpot_st1_tail (hstep2.trans hstep1)

/-- Inner tour loop of Stage A (`47..86 → 87`): runs `i = 0 .. s_len - 2`, calling
`hChild(pos + i, min(s_len - i, b2))` + `fn_local_lll(pos, pos + s_len)`! -/
theorem w14_dp_stageA_inner_at {maxDim S a b p k n pos s_len b2 tInner sp : Nat} {cfg1 : W6Config}
    {cBound : Nat → Nat}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs175 : s_len ≤ 175) (hstop : pos + s_len ≤ n)
    (hb2 : 2 ≤ b2) (hbs : b2 < s_len) (hb160 : b2 ≤ 160) (htIn : tInner < 2048)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hChild : W6ChildSpec cfg1 maxDim S a b p k n sp b2 cBound)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (S_in : List Nat) (hS_len : S_in.length = s_len + 1)
    (st0 : Core.State n n) (vals0 : Heap) (s0 : State)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 47))
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_b2 : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 3) = BitVec.ofNat 64 b2)
    (hfr_i0 : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 7) = 0#64)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hred0 : PrefixSizeReduced st0.b (pos + s_len))
    (hlov0 : ∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz st0 ⟨r, hrn⟩ (by first | omega | (dsimp; omega)))
    (hpot0 : ∀ r ≤ s_len, blockPot st0 pos s_len hstop r ≤ (S_in.getD r 0 : ℝ) / (D24 : ℝ))
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) b2) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let tourCy := ((List.range (s_len - 1)).map fun i => cBound (min b2 (s_len - i)) + localLLLBudget + 100).sum
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s0 t stp cy ∧
      t.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 87) ∧
      t.getReg .x4 = w6StackAddr heap1 (sp - 1) 0 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz stOut ⟨r, hrn⟩ (by first | omega | (dsimp; omega))) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      (∀ r ≤ s_len, blockPot stOut pos s_len hstop r ≤
        ((gsTourFastAux s_len b2 (s_len - 1) 0 0 (S_in.drop b2) [0]).getD r 0 : ℝ) / (D24 : ℝ)) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → t.getMem (w6StackAddr heap1 (sp - 1) f) = s0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
      W6FramePreserved heap1 (sp - 1) s0 t ∧
      stp ≤ tourCy + 20 ∧ cy ≤ tourCy + 20 := by
  intro heap1 regs1 tourCy
  let base := w14EntryBase cfg1 + w14OffTopDP
  let out := gsTourFastAux s_len b2 (s_len - 1) 0 0 (S_in.drop b2) [0]
  have hout_spec := dp_gsTourFastAux_spec s_len b2 (s_len - 1) 0 0 (S_in.drop b2) [0] (by omega) rfl rfl (fun _ _ => rfl)
  have hb40 : base < 2 ^ 40 := by have := hw.hs1.entry_lt_2p20; unfold base w14EntryBase w14OffTopDP at *; omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf => dp_stack_off_ok (by omega) hf
  have hloop : ∀ (i : Nat), i ≤ s_len - 1 →
      ∃ (u : State) (stp cy : Nat) (vals : Heap) (st : Core.State n n),
        Cps (w6Image cfg1) (some regs1) s0 u stp cy ∧
        u.pc = pcAt (base + 47) ∧
        u.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
        u.getReg .x29 = BitVec.ofNat 64 heap1 ∧
        u.getReg .x30 = s0.getReg .x30 ∧
        Realizes u heap1 vals ∧
        Controller64.NativeView (project vals) st ∧
        TargetBounds.Boundary st ∧
        CellLovasz64.Constants vals ∧
        PrefixSizeReduced st.b (pos + s_len) ∧
        (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz st ⟨r, hrn⟩ (by first | omega | (dsimp; omega))) ∧
        (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b st.b pos (bound - pos)) ∧
        Hex.GramSchmidt.Int.gramDet st.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
        (∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
        (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st j = D st0 j) ∧
        (∀ r ≤ i, blockPot st pos s_len hstop r ≤ (out.getD r 0 : ℝ) / (D24 : ℝ)) ∧
        (∀ r (hr1 : min (i + b2) s_len ≤ r) (hr2 : r ≤ s_len), D st ⟨pos + r, by omega⟩ ≤ D st0 ⟨pos + r, by omega⟩) ∧
        u.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
        u.getMem (w6StackAddr heap1 (sp - 1) 7) = BitVec.ofNat 64 i ∧
        (∀ f < 16, f ≠ 7 → u.getMem (w6StackAddr heap1 (sp - 1) f) = s0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
        W6FramePreserved heap1 (sp - 1) s0 u ∧
        stp ≤ ((List.range i).map fun j => cBound (min b2 (s_len - j)) + localLLLBudget + 100).sum ∧
        cy ≤ ((List.range i).map fun j => cBound (min b2 (s_len - j)) + localLLLBudget + 100).sum := by
    intro i; induction i with
    | zero =>
      intro _
      exact ⟨s0, 0, 0, vals0, st0, (fun fuel => by rw [Nat.zero_add, charge_zero]), hpc, hx28, hx29, rfl, hreal, hview, hbdry, hconst, hred0, hlov0,
        fun bound hb1 hb2' => BlockSubspaceSpan.refl st0.b pos (bound - pos) (by omega),
        rfl, fun _ => Iff.rfl, fun _ _ => rfl,
        fun r hr => by
          have hr0 : r = 0 := by omega
          subst hr0; rw [blockPot_zero hbdry hstop]
          exact div_nonneg (Nat.cast_nonneg _) (by unfold D24; positivity),
        fun _ _ _ => le_rfl,
        hsp_m, hfr_i0, fun _ _ _ => rfl, ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩, le_rfl, le_rfl⟩
    | succ i' ih =>
      intro hi
      obtain ⟨u, stP, cyP, vals, st, cPrev, hpu, hx28u, hx29u, hx30u, hrealu, hviewu, hbdryu, hconstu, hredu, hlovu,
              hspanu, hgdu, hlatu, hDoutu, hpotu, hDtailu, hspu, hfriu, hfr_othu, hfpu, hstP, hcyP⟩ := ih (by omega)
      let L := min b2 (s_len - i')
      obtain ⟨u15, stPre, cyPre, cPre, hp15, hx1_15, hx28_u15, hx29_u15, hx30_u15, hreal_u15, hfp_u15,
              hu15_sp, hu15_pos, hu15_s, hu15_top, hu15_fr, hstPre, hcyPre⟩ :=
        dpA_inner_pre_at hw hkp hp hs2 hs175 hb160 (by omega) hsp1 hsp5 (by omega) hslTop vals u hpu hx28u hx29u hspu
          ((hfr_othu 0 (by decide) (by decide)).trans hfr_pos)
          ((hfr_othu 1 (by decide) (by decide)).trans hfr_s)
          ((hfr_othu 3 (by decide) (by decide)).trans hfr_b2)
          hfriu hrealu
      obtain ⟨v0, stCh, cyCh, vals1, st1, cCh, hpv0, hx28_v0, hx29_v0, hx30_v0, hreal1, hview1, hbdry1, hconst1, hred1,
              hspan1, hgd1, hlat1, hDout1, hsvp1, hsp_v0, hslots_v0, hext_v0, hstCh, hcyCh⟩ :=
        hChild.call (pos + i') L (by dsimp only [L]; omega) (by dsimp only [L]; omega) (by dsimp only [L]; omega)
          st vals u15 (pcAt (base + 67)) hp15 hx1_15 (dp_pc_even (base + 67) (by omega))
          hx28_u15 hx29_u15
          ((hfp_u15.1 2 (by simp)).trans ((hfpu.1 2 (by simp)).trans hslot2))
          ((hfp_u15.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans ((hfpu.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN))
          hu15_sp hu15_pos hu15_s hu15_top
          hreal_u15 hviewu hbdryu hconstu (fun r j hr hrn hjr => hredu r j (by omega) hrn hjr)
          ((hfpu.trans hfp_u15).ceValid (by omega) hce)
      have hv0_fr : ∀ f < 16, v0.getMem (w6StackAddr heap1 (sp - 1) f) = u.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf => by
        have hok := hfr_ok f hf
        have h1 := hext_v0 _ hok.1 hok.2 (Or.inr (Or.inl ⟨by have : W6_STACK_OFF = 512 := rfl; omega, by simp only [W6_STACK_OFF, W6_FRAME_WORDS]; omega⟩))
        exact h1.trans (hu15_fr f hf)
      obtain ⟨v5, rMid, hpv5, hmv5_v0, hx1_v5, hx10_v5, hx11_v5, hx28_v5, hx29_v5, hx30_v5⟩ :=
        dpA_inner_mid_at hw hkp hp hsp1 hsp5 hslTop v0 hpv0 hx28_v0 hx29_v0 hsp_v0
          ((hv0_fr 0 (by decide)).trans ((hfr_othu 0 (by decide) (by decide)).trans hfr_pos))
          ((hv0_fr 1 (by decide)).trans ((hfr_othu 1 (by decide) (by decide)).trans hfr_s))
      obtain ⟨w0, stLll, cyLll, vals2, st2, cLll, hpw0, hx28_w0, hx29_w0, hx30_w0, hreal2, hview2, hbdry2, hconst2, hred2,
              hlov2, hDle2, hDout2, hgd2, hlat2, hspan2, hslots_w0, hext_w0, hstLll, hcyLll⟩ :=
        w6_local_lll_span_at hw.hs1 hkp hp n pos (pos + s_len) vals1 st1 v5 (pcAt (base + 77)) hpv5
          hx1_v5 (dp_pc_even (base + 77) (by omega)) hx10_v5 hx11_v5 hx28_v5 hx29_v5
          (by omega) hstop hn
          (by unfold MachineState.getMem; rw [hmv5_v0]; exact (hslots_v0 2 (by simp)).trans ((hfp_u15.1 2 (by simp)).trans ((hfpu.1 2 (by simp)).trans hslot2)))
          (realizes_of_memory hreal1 hmv5_v0) hview1 hbdry1 hconst1
          (fun r j hr hrn hjr => hred1 r j (by omega) hrn hjr)
      have hfp_w0 : W6FramePreserved heap1 (sp - 1) u w0 :=
        hfp_u15.trans (W6FramePreserved.trans (w14DA_fp_mono (Nat.sub_le sp 1) ⟨hslots_v0, hext_v0⟩)
          (w14DA_fp_of_mem_eq_left (localLLL_preserves_frame (sp := sp - 1) (by omega) hslots_w0 hext_w0).1 hmv5_v0))
      have hw0_sp : w0.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp := by
        rw [w6CtrlAddr_eq]; exact (hext_w0 (CTRL_SP * 8) (by decide) (by decide) (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (by unfold MachineState.getMem; rw [hmv5_v0]; exact hsp_v0)
      have hw0_fr : ∀ f < 16, w0.getMem (w6StackAddr heap1 (sp - 1) f) = u.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf => by
        have hok := hfr_ok f hf; unfold w6StackAddr
        exact (hext_w0 _ hok.1 hok.2 (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; have : W6_STACK_OFF = 512 := rfl; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE]; omega))).trans (by unfold MachineState.getMem; rw [hmv5_v0]; exact hv0_fr f hf)
      obtain ⟨w5, rPost, hpw5, hx28_w5, hx29_w5, hx30_w5, hreal_w5, hw5_sp, hw5_i, hw5_fr0, hfp_post⟩ :=
        dpA_inner_post_at hw hkp hp hsp1 hsp5 hslTop vals2 w0 hpw0 hx28_w0 hx29_w0 hw0_sp
          ((hw0_fr 7 (by decide)).trans hfriu) hreal2
      obtain ⟨hD_st2_out, hpot2, hDtail2⟩ :=
        dpA_inner_pot_step hs2 hstop hb2 hb160 (by omega) hbdry hbdryu hbdry1 hbdry2
          hDoutu hDout1 hDout2 hDle2 hpot0 hpotu hDtailu hsvp1
      have hsum_succ : ((List.range (i' + 1)).map fun j => cBound (min b2 (s_len - j)) + localLLLBudget + 100).sum =
          ((List.range i').map fun j => cBound (min b2 (s_len - j)) + localLLLBudget + 100).sum +
            (cBound (min b2 (s_len - i')) + localLLLBudget + 100) := by
        rw [List.range_succ, List.map_append, List.sum_append]; simp
      refine ⟨w5, _, _, vals2, st2,
        ((((cPrev.trans cPre).trans cCh).trans (guardedRuns_to_cps rMid)).trans cLll).trans (guardedRuns_to_cps rPost),
        hpw5, hx28_w5, hx29_w5,
        hx30_w5.trans (hx30_w0.trans (hx30_v5.trans (hx30_v0.trans (hx30_u15.trans hx30u)))),
        hreal_w5, hview2, hbdry2, hconst2, hred2, hlov2,
        fun bound hb1 hb2' => ((hspanu bound hb1 hb2').trans (blockSubspaceSpan_lift_subblock (pos := pos) (s := s_len) (pos' := pos + i') (s' := L) (by omega) (by dsimp only [L]; omega) hspan1 bound hb1 hb2')).trans (hspan2 bound hb1 hb2'),
        hgd2.trans (hgd1.trans hgdu), fun v => (hlat2 v).trans ((hlat1 v).trans (hlatu v)),
        hD_st2_out, hpot2, hDtail2, hw5_sp, hw5_i,
        fun f hf h7 => (hw5_fr0 f hf h7).trans ((hw0_fr f hf).trans (hfr_othu f hf h7)),
        (hfpu.trans hfp_w0).trans hfp_post,
        by rw [hsum_succ]; dsimp only [L] at hstCh; omega,
        by rw [hsum_succ]; dsimp only [L] at hcyCh; omega⟩
  obtain ⟨u, stL, cyL, valsOut, stOut, cL, hpu, hx28u, hx29u, hx30u, hrealu, hviewu, hbdryu, hconstu, hredu, hlovu,
          hspanu, hgdu, hlatu, hDoutu, hpotu, _, hspu, hfriu, hfr_othu, hfpu, hstL, hcyL⟩ := hloop (s_len - 1) le_rfl
  obtain ⟨tf, rExit, hptf, hmeq, hx4_tf, hx28_tf, hx29_tf, hx30_tf⟩ :=
    dpA_inner_exit_at hw hkp hp hs2 hs175 hsp1 hsp5 hslTop u hpu hx28u hx29u hspu
      ((hfr_othu 1 (by decide) (by decide)).trans hfr_s) hfriu
  refine ⟨tf, stL + 12, cyL + 12, valsOut, stOut, cL.trans (guardedRuns_to_cps rExit), hptf,
    hx4_tf, hx28_tf, hx29_tf, hx30_tf.trans hx30u,
    realizes_of_memory hrealu hmeq, hviewu, hbdryu, hconstu, hredu, hlovu, hspanu, hgdu, hlatu, hDoutu,
    fun r hr => by
      by_cases hrs : r = s_len
      · subst hrs; rw [blockPot_s (Nat.le_trans (by decide) hs2) hstop, hout_spec.2.1]; simp
      · exact hpotu r (by omega),
    by unfold MachineState.getMem; rw [hmeq]; exact hspu,
    fun f hf h7 => by unfold MachineState.getMem; rw [hmeq]; exact hfr_othu f hf h7,
    hfpu.trans ⟨fun _ _ => by unfold MachineState.getMem; rw [hmeq], fun _ _ _ _ => by unfold MachineState.getMem; rw [hmeq]⟩,
    by omega, by omega⟩

/-! ### Micro-lemmas for Stage A Outer Loop (`30..90 → 91`) -/

private theorem dpA_outer_init_at {maxDim S a b p k b2 tInner sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP)
      (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (vals0 : Heap) (s0 : State)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 30))
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hsp_m : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffTopDP
    ∃ p2,
      GuardedRuns regs1 (w6Image cfg1) s0 p2 7 7 ∧
      p2.pc = pcAt (base + 37) ∧
      p2.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      p2.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      p2.getReg .x30 = s0.getReg .x30 ∧
      Realizes p2 heap1 vals0 ∧
      p2.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      p2.getMem (w6StackAddr heap1 (sp - 1) 6) = 0#64 ∧
      (∀ f < 16, f ≠ 6 → p2.getMem (w6StackAddr heap1 (sp - 1) f) = s0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
      W6FramePreserved heap1 (sp - 1) s0 p2 := by
  intro heap1 regs1 base
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf => dp_stack_off_ok (by omega) hf
  obtain ⟨p1, rFr0, hpp1, hmp1, _, hx4_p1, hrp1⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 30)
      (dpA_fetch_pc hslTop s0 30 (by decide)) (dpA_fetch_pc hslTop s0 31 (by decide))
      (dpA_fetch_pc hslTop s0 32 (by decide)) (dpA_fetch_pc hslTop s0 33 (by decide))
      (dpA_fetch_pc hslTop s0 34 (by decide)) (dpA_fetch_pc hslTop s0 35 (by decide))
      hpc hx28 hsp_m
  obtain ⟨p2, r36, hpp2, hwp2, hfp2, hrp2⟩ := step_sd_buf_ex (regions := regs1)
    (dpA_fetch hslTop 36 (by decide) (by simpa only [Nat.add_assoc, base] using hpp1))
    (by simpa only [Nat.add_assoc, base] using hpp1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2 true) (i := 0) (by decide)
    (by rw [hx4_p1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 48) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega)
  have hmp2_s0 : ∀ a0, a0 < 2 ^ 64 → a0 ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8) → rdW p2 a0 = rdW s0 a0 := fun a0 ha hne => by
    rw [hfp2 a0 ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]; unfold rdW MachineState.getMem; rw [hmp1]
  refine ⟨p2, rFr0.thenDo r36, by simpa only [Nat.add_assoc, base] using hpp2,
    (hrp2 .x28).trans ((hrp1 .x28 (by decide) (by decide) (by decide)).trans hx28),
    (hrp2 .x29).trans ((hrp1 .x29 (by decide) (by decide) (by decide)).trans hx29),
    (hrp2 .x30).trans (hrp1 .x30 (by decide) (by decide) (by decide)),
    dpA_realizes_of_single_ctrl_write hw hkp hp hreal (Nat.le_add_right _ _) hmp2_s0,
    by rw [w6CtrlAddr_eq]; change rdW p2 (heap1 + W6_BASE_OFF + 40) = _; rw [hmp2_s0 _ (dpA_hlt64_c hw hkp hp 40 (by decide)) (by have : W6_STACK_OFF = 512 := rfl; omega)]; exact hsp_m,
    by rw [dp_stack_addr_eq]; change rdW p2 _ = _; rw [show heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8) = heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8) + 8 * 0 by omega, hwp2, Compressor.Common.getReg_x0],
    fun f hf h6 => by rw [dp_stack_addr_eq]; change rdW p2 _ = _; rw [hmp2_s0 _ (dpA_hlt64_c hw hkp hp _ (hfr_ok f hf).1) (by omega)],
    dpA_fp_of_single_stack_write hw hkp hp hsp1 hsp5 (by decide) hmp2_s0⟩

private theorem dpA_outer_pre_at {maxDim S a b p k b2 tInner sp t' : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (htIn : tInner < 2048) (ht' : t' < tInner) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP)
      (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (vals : Heap) (u : State)
    (hpu : u.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 37))
    (hx28u : u.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29u : u.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hspu : u.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfrtu : u.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 6) = BitVec.ofNat 64 t')
    (hrealu : Realizes u (w6Heap cfg1 p k a b) vals) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffTopDP
    ∃ u5,
      GuardedRuns regs1 (w6Image cfg1) u u5 10 10 ∧
      u5.pc = pcAt (base + 47) ∧
      u5.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      u5.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      u5.getReg .x30 = u.getReg .x30 ∧
      Realizes u5 heap1 vals ∧
      u5.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      u5.getMem (w6StackAddr heap1 (sp - 1) 7) = 0#64 ∧
      (∀ f < 16, f ≠ 7 → u5.getMem (w6StackAddr heap1 (sp - 1) f) = u.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
      W6FramePreserved heap1 (sp - 1) u u5 := by
  intro heap1 regs1 base
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf => dp_stack_off_ok (by omega) hf
  obtain ⟨u1, rFr, hp1, hm1, _, hx4_1, hr1⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 37)
      (dpA_fetch_pc hslTop u 37 (by decide)) (dpA_fetch_pc hslTop u 38 (by decide))
      (dpA_fetch_pc hslTop u 39 (by decide)) (dpA_fetch_pc hslTop u 40 (by decide))
      (dpA_fetch_pc hslTop u 41 (by decide)) (dpA_fetch_pc hslTop u 42 (by decide))
      hpu hx28u hspu
  obtain ⟨u2, r43, hp2, hm2, hx10_2, hr2⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 43 (by decide) (by simpa only [Nat.add_assoc, base] using hp1))
    (by simpa only [Nat.add_assoc, base] using hp1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 48) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  have hf44 : fetchAt (w6Image cfg1) u2.pc = some (.base (.ADDI .x11 .x0 (BitVec.ofNat 12 tInner))) := by
    have h := fetch_of_slice hslTop (k := 44) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hp2)
    rwa [dp_slot_44 (w14EntryBase cfg1) b2 tInner] at h
  obtain ⟨u3, r44, hp3, hm3, hx11_3, hr3⟩ := step_li12_ex (regions := regs1) hf44 (by simpa only [Nat.add_assoc, base] using hp2) (by decide)
  have hx10_u3 : u3.getReg .x10 = BitVec.ofNat 64 t' := by
    rw [hr3 .x10 (by decide), hx10_2, Nat.mul_zero, Nat.add_zero]
    have : rdW u1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8)) = u.getMem (w6StackAddr heap1 (sp - 1) 6) := by
      unfold rdW MachineState.getMem; rw [hm1, dp_stack_addr_eq]
    rw [this, hfrtu]
  have hx11_u3 : u3.getReg .x11 = BitVec.ofNat 64 tInner := by rw [hx11_3, signExtend12_ofNat_lt htIn]
  obtain ⟨u4, r45, hp4, hm4, hr4⟩ := step_bge_nt_ex (regions := regs1)
    (dpA_fetch hslTop 45 (by decide) (by simpa only [Nat.add_assoc, base] using hp3))
    (by simpa only [Nat.add_assoc, base] using hp3) (by rw [hx10_u3, hx11_u3, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
  obtain ⟨u5, r46, hp5, hwu5, hfu5, hr5⟩ := step_sd_buf_ex (regions := regs1)
    (dpA_fetch hslTop 46 (by decide) (by simpa only [Nat.add_assoc, base] using hp4))
    (by simpa only [Nat.add_assoc, base] using hp4) (dp_ctrl_buf hw hkp hp _ (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 true) (i := 0) (by decide)
    (by rw [hr4 .x4, hr3 .x4 (by decide), hr2 .x4 (by decide), hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 56) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega)
  have hmu5_u : ∀ a0, a0 < 2 ^ 64 → a0 ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) → rdW u5 a0 = rdW u a0 := fun a0 ha hne => by
    rw [hfu5 a0 ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]
  refine ⟨u5, (((rFr.thenDo r43).thenDo r44).thenDo r45).thenDo r46, by simpa only [Nat.add_assoc, base] using hp5,
    (hr5 .x28).trans ((hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide) (by decide) (by decide)).trans hx28u)))),
    (hr5 .x29).trans ((hr4 .x29).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide) (by decide) (by decide)).trans hx29u)))),
    (hr5 .x30).trans ((hr4 .x30).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide) (by decide) (by decide))))),
    dpA_realizes_of_single_ctrl_write hw hkp hp hrealu (Nat.le_add_right _ _) hmu5_u,
    by rw [w6CtrlAddr_eq]; change rdW u5 (heap1 + W6_BASE_OFF + 40) = _; rw [hmu5_u _ (dpA_hlt64_c hw hkp hp 40 (by decide)) (by have : W6_STACK_OFF = 512 := rfl; omega)]; exact hspu,
    by rw [dp_stack_addr_eq]; change rdW u5 _ = _; rw [show heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) = heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) + 8 * 0 by omega, hwu5, Compressor.Common.getReg_x0],
    fun f hf h7 => by rw [dp_stack_addr_eq]; change rdW u5 _ = _; rw [hmu5_u _ (dpA_hlt64_c hw hkp hp _ (hfr_ok f hf).1) (by omega)],
    dpA_fp_of_single_stack_write hw hkp hp hsp1 hsp5 (by decide) hmu5_u⟩

private theorem dpA_outer_post_at {maxDim S a b p k b2 tInner sp t' : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP)
      (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (vals1 : Heap) (v0 : State)
    (hpv0 : v0.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 87))
    (hx4_v0 : v0.getReg .x4 = w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0)
    (hx28_v0 : v0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29_v0 : v0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hsp_v0 : v0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hv0_t : v0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 6) = BitVec.ofNat 64 t')
    (hreal1 : Realizes v0 (w6Heap cfg1 p k a b) vals1) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffTopDP
    ∃ v4,
      GuardedRuns regs1 (w6Image cfg1) v0 v4 4 4 ∧
      v4.pc = pcAt (base + 37) ∧
      v4.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      v4.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      v4.getReg .x30 = v0.getReg .x30 ∧
      Realizes v4 heap1 vals1 ∧
      v4.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      v4.getMem (w6StackAddr heap1 (sp - 1) 6) = BitVec.ofNat 64 (t' + 1) ∧
      (∀ f < 16, f ≠ 6 → v4.getMem (w6StackAddr heap1 (sp - 1) f) = v0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
      W6FramePreserved heap1 (sp - 1) v0 v4 := by
  intro heap1 regs1 base
  have hb40 : base < 2 ^ 40 := by have := hw.hs1.entry_lt_2p20; unfold base w14EntryBase w14OffTopDP at *; omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf => dp_stack_off_ok (by omega) hf
  obtain ⟨v1, r87, hpv1, hmv1, hx10_v1, hrv1⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 87 (by decide) hpv0)
    hpv0 (dp_ctrl_buf hw hkp hp _ (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hx4_v0, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 48) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  obtain ⟨v2, r88, hpv2, hmv2, hx10_v2, hrv2⟩ := step_addi_ex (regions := regs1)
    (dpA_fetch hslTop 88 (by decide) (by simpa only [Nat.add_assoc, base] using hpv1))
    (by simpa only [Nat.add_assoc, base] using hpv1) (by decide)
  obtain ⟨v3, r89, hpv3, hwv3, hfv3, hrv3⟩ := step_sd_buf_ex (regions := regs1)
    (dpA_fetch hslTop 89 (by decide) (by simpa only [Nat.add_assoc, base] using hpv2))
    (by simpa only [Nat.add_assoc, base] using hpv2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2 true) (i := 0) (by decide)
    (by rw [hrv2 .x4 (by decide), hrv1 .x4 (by decide), hx4_v0, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 48) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega)
  obtain ⟨v4, r90, hpv4, hmv4, hrv4⟩ := step_j_ex (regions := regs1)
    (dpA_fetch hslTop 90 (by decide) (by simpa only [Nat.add_assoc, base] using hpv3))
    (by simpa only [Nat.add_assoc, base] using hpv3) (dp_pcAt_jal base hb40 (by decide) (by decide))
  have hmv4_v0 : ∀ a0, a0 < 2 ^ 64 → a0 ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8) → rdW v4 a0 = rdW v0 a0 := fun a0 ha hne => by
    rw [show rdW v4 a0 = rdW v3 a0 by unfold rdW MachineState.getMem; rw [hmv4],
        hfv3 a0 ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]
    unfold rdW MachineState.getMem; rw [hmv2, hmv1]
  refine ⟨v4, ((r87.thenDo r88).thenDo r89).thenDo r90, hpv4,
    (hrv4 .x28).trans ((hrv3 .x28).trans ((hrv2 .x28 (by decide)).trans ((hrv1 .x28 (by decide)).trans hx28_v0))),
    (hrv4 .x29).trans ((hrv3 .x29).trans ((hrv2 .x29 (by decide)).trans ((hrv1 .x29 (by decide)).trans hx29_v0))),
    (hrv4 .x30).trans ((hrv3 .x30).trans ((hrv2 .x30 (by decide)).trans (hrv1 .x30 (by decide)))),
    dpA_realizes_of_single_ctrl_write hw hkp hp hreal1 (Nat.le_add_right _ _) hmv4_v0,
    by rw [w6CtrlAddr_eq]; change rdW v4 (heap1 + W6_BASE_OFF + 40) = _; rw [hmv4_v0 _ (dpA_hlt64_c hw hkp hp 40 (by decide)) (by have : W6_STACK_OFF = 512 := rfl; omega)]; exact hsp_v0,
    by rw [dp_stack_addr_eq]; change rdW v4 _ = _
       rw [show rdW v4 _ = rdW v3 _ by unfold rdW MachineState.getMem; rw [hmv4],
           show heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8) =
                heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8) + 8 * 0 by omega,
           hwv3, hx10_v2, hx10_v1, Nat.mul_zero, Nat.add_zero]
       have h1 : rdW v0 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8)) = v0.getMem (w6StackAddr heap1 (sp - 1) 6) := by
         unfold rdW; rw [dp_stack_addr_eq]
       rw [h1, hv0_t, dp_signExtend12_lit _ (by decide), bv64_add],
    fun f hf h6 => by rw [dp_stack_addr_eq]; change rdW v4 _ = _; rw [hmv4_v0 _ (dpA_hlt64_c hw hkp hp _ (hfr_ok f hf).1) (by omega)],
    dpA_fp_of_single_stack_write hw hkp hp hsp1 hsp5 (by decide) hmv4_v0⟩

private theorem dpA_outer_exit_at {maxDim S a b p k b2 tInner sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (htIn : tInner < 2048) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP)
      (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (u : State)
    (hpu : u.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 37))
    (hx28u : u.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29u : u.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hspu : u.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfrtu : u.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 6) = BitVec.ofNat 64 tInner) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffTopDP
    ∃ tf,
      GuardedRuns regs1 (w6Image cfg1) u tf 9 9 ∧
      tf.pc = pcAt (base + 91) ∧
      tf.mem = u.mem ∧
      tf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      tf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      tf.getReg .x30 = u.getReg .x30 := by
  intro heap1 regs1 base
  have hb40 : base < 2 ^ 40 := by have := hw.hs1.entry_lt_2p20; unfold base w14EntryBase w14OffTopDP at *; omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf => dp_stack_off_ok (by omega) hf
  obtain ⟨u1, rFr, hp1, hm1, _, hx4_1, hr1⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 37)
      (dpA_fetch_pc hslTop u 37 (by decide)) (dpA_fetch_pc hslTop u 38 (by decide))
      (dpA_fetch_pc hslTop u 39 (by decide)) (dpA_fetch_pc hslTop u 40 (by decide))
      (dpA_fetch_pc hslTop u 41 (by decide)) (dpA_fetch_pc hslTop u 42 (by decide))
      hpu hx28u hspu
  obtain ⟨u2, r43, hp2, hm2, hx10_2, hr2⟩ := step_ld_buf_ex (regions := regs1)
    (dpA_fetch hslTop 43 (by decide) (by simpa only [Nat.add_assoc, base] using hp1))
    (by simpa only [Nat.add_assoc, base] using hp1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 48) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) (by decide)
  have hf44 : fetchAt (w6Image cfg1) u2.pc = some (.base (.ADDI .x11 .x0 (BitVec.ofNat 12 tInner))) := by
    have h := fetch_of_slice hslTop (k := 44) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hp2)
    rwa [dp_slot_44 (w14EntryBase cfg1) b2 tInner] at h
  obtain ⟨u3, r44, hp3, hm3, hx11_3, hr3⟩ := step_li12_ex (regions := regs1) hf44 (by simpa only [Nat.add_assoc, base] using hp2) (by decide)
  have hx10_u3 : u3.getReg .x10 = BitVec.ofNat 64 tInner := by
    rw [hr3 .x10 (by decide), hx10_2, Nat.mul_zero, Nat.add_zero]
    have : rdW u1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8)) = u.getMem (w6StackAddr heap1 (sp - 1) 6) := by
      unfold rdW MachineState.getMem; rw [hm1, dp_stack_addr_eq]
    rw [this, hfrtu]
  have hx11_u3 : u3.getReg .x11 = BitVec.ofNat 64 tInner := by rw [hx11_3, signExtend12_ofNat_lt htIn]
  obtain ⟨tf, r45, hptf, hmtf, hrtf⟩ := step_bge_taken_ex (regions := regs1)
    (dpA_fetch hslTop 45 (by decide) (by simpa only [Nat.add_assoc, base] using hp3))
    (by simpa only [Nat.add_assoc, base] using hp3) (by rw [hx10_u3, hx11_u3]) (dp_pcAt_br base hb40 (by decide) (by decide))
  refine ⟨tf, ((rFr.thenDo r43).thenDo r44).thenDo r45, hptf,
    hmtf.trans (hm3.trans (hm2.trans hm1)),
    (hrtf .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide) (by decide) (by decide)).trans hx28u))),
    (hrtf .x29).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide) (by decide) (by decide)).trans hx29u))),
    (hrtf .x30).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide) (by decide) (by decide))))⟩

/-- Complete Stage A (`30..90 → 91`): runs `tInner` outer primal `b2`-dim tours with
`fn_local_lll(pos, pos + s_len)`, proving `blockPot stOut pos s_len hstop r ≤ (gsIterUQ24 s_len b2 tInner).getD r 0 / D24`! -/
theorem w14_dp_stageA_at {maxDim S a b p k n pos s_len b2 tInner sp : Nat} {cfg1 : W6Config}
    {cBound : Nat → Nat}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs175 : s_len ≤ 175) (hstop : pos + s_len ≤ n)
    (hb2 : 2 ≤ b2) (hbs : b2 < s_len) (hb160 : b2 ≤ 160) (htIn : tInner < 2048)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hChild : W6ChildSpec cfg1 maxDim S a b p k n sp b2 cBound)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (st0 : Core.State n n) (vals0 : Heap) (s0 : State)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 30))
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_b2 : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 3) = BitVec.ofNat 64 b2)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hred0 : PrefixSizeReduced st0.b (pos + s_len))
    (hlov0 : ∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz st0 ⟨r, hrn⟩ (by first | omega | (dsimp; omega)))
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) b2) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let tour1 := ((List.range (s_len - 1)).map fun i => cBound (min b2 (s_len - i)) + localLLLBudget + 100).sum
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s0 t stp cy ∧
      t.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 91) ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz stOut ⟨r, hrn⟩ (by first | omega | (dsimp; omega))) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      (∀ r ≤ s_len, blockPot stOut pos s_len hstop r ≤ ((gsIterUQ24 s_len b2 tInner).getD r 0 : ℝ) / (D24 : ℝ)) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 6 → f ≠ 7 → t.getMem (w6StackAddr heap1 (sp - 1) f) = s0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
      W6FramePreserved heap1 (sp - 1) s0 t ∧
      stp ≤ tInner * (tour1 + 50) + 25 ∧ cy ≤ tInner * (tour1 + 50) + 25 := by
  intro heap1 regs1 tour1
  let base := w14EntryBase cfg1 + w14OffTopDP
  have hpot_init : ∀ r ≤ s_len, blockPot st0 pos s_len hstop r ≤ ((gsIterUQ24 s_len b2 0).getD r 0 : ℝ) / (D24 : ℝ) := by
    intro r hr; unfold blockPot; rw [dite_eq_left hr]
    unfold gsIterUQ24; rw [gsIterUQ24Aux.eq_1]
    exact lll_to_gsInitUQ24 hbdry (by omega) hstop (fun i hi =>
      (lovasz_to_50_37_and_log hbdry (by omega) (by omega) (hred0.mono (by omega))
        (hlov0 (pos + i + 1) (by omega) (by omega) (by omega))).2) r hr
  obtain ⟨p2, rInit, hpp2, hx28_p2, hx29_p2, hx30_p2, hreal_p2, hp2_sp, hp2_t0, hp2_fr, hfp_p2⟩ :=
    dpA_outer_init_at hw hkp hp hsp1 hsp5 hslTop vals0 s0 hpc hx28 hx29 hsp_m hreal
  have htloop : ∀ (t : Nat), t ≤ tInner →
      ∃ (u : State) (stp cy : Nat) (vals : Heap) (st : Core.State n n),
        Cps (w6Image cfg1) (some regs1) p2 u stp cy ∧
        u.pc = pcAt (base + 37) ∧
        u.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
        u.getReg .x29 = BitVec.ofNat 64 heap1 ∧
        u.getReg .x30 = s0.getReg .x30 ∧
        Realizes u heap1 vals ∧
        Controller64.NativeView (project vals) st ∧
        TargetBounds.Boundary st ∧
        CellLovasz64.Constants vals ∧
        PrefixSizeReduced st.b (pos + s_len) ∧
        (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz st ⟨r, hrn⟩ (by first | omega | (dsimp; omega))) ∧
        (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b st.b pos (bound - pos)) ∧
        Hex.GramSchmidt.Int.gramDet st.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
        (∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
        (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st j = D st0 j) ∧
        (∀ r ≤ s_len, blockPot st pos s_len hstop r ≤ ((gsIterUQ24 s_len b2 t).getD r 0 : ℝ) / (D24 : ℝ)) ∧
        u.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
        u.getMem (w6StackAddr heap1 (sp - 1) 6) = BitVec.ofNat 64 t ∧
        (∀ f < 16, f ≠ 6 → f ≠ 7 → u.getMem (w6StackAddr heap1 (sp - 1) f) = s0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
        W6FramePreserved heap1 (sp - 1) s0 u ∧
        stp ≤ t * (tour1 + 50) ∧ cy ≤ t * (tour1 + 50) := by
    intro t; induction t with
    | zero =>
      intro _
      exact ⟨p2, 0, 0, vals0, st0, (fun fuel => by rw [Nat.zero_add, charge_zero]), hpp2,
        hx28_p2, hx29_p2, hx30_p2, hreal_p2, hview, hbdry, hconst, hred0, hlov0,
        fun bound hb1 hb2' => BlockSubspaceSpan.refl st0.b pos (bound - pos) (by omega),
        rfl, fun _ => Iff.rfl, fun _ _ => rfl, hpot_init,
        hp2_sp, hp2_t0, fun f hf h6 _ => hp2_fr f hf h6, hfp_p2, Nat.zero_le _, Nat.zero_le _⟩
    | succ t' ih =>
      intro ht
      obtain ⟨u, stP, cyP, vals, st, cPrev, hpu, hx28u, hx29u, hx30u, hrealu, hviewu, hbdryu, hconstu, hredu, hlovu,
              hspanu, hgdu, hlatu, hDoutu, hpotu, hspu, hfrtu, hfr_othu, hfpu, hstP, hcyP⟩ := ih (by omega)
      obtain ⟨u5, rPre, hp5, hx28_u5, hx29_u5, hx30_u5, hreal_u5, hu5_sp, hu5_i0, hu5_fr, hfp_u5⟩ :=
        dpA_outer_pre_at hw hkp hp htIn (by omega) hsp1 hsp5 hslTop vals u hpu hx28u hx29u hspu hfrtu hrealu
      obtain ⟨v0, stIn, cyIn, vals1, st1, cIn, hpv0, hx4_v0, hx28_v0, hx29_v0, hx30_v0, hreal1, hview1, hbdry1, hconst1, hred1,
              hlov1, hspan1, hgd1, hlat1, hDout1, hpot1, hsp_v0, hfr_v0, hfp_v0, hstIn, hcyIn⟩ :=
        w14_dp_stageA_inner_at hw hkp hp hn hs2 hs175 hstop hb2 hbs hb160 htIn hsp1 hsp5 hChild hslTop
          (gsIterUQ24 s_len b2 t') (gsIterUQ24_length hs2) st vals u5 hp5 hx28_u5 hx29_u5
          ((hfp_u5.1 2 (by simp)).trans ((hfpu.1 2 (by simp)).trans hslot2))
          ((hfp_u5.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans ((hfpu.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN))
          hu5_sp
          ((hu5_fr 0 (by decide) (by decide)).trans ((hfr_othu 0 (by decide) (by decide) (by decide)).trans hfr_pos))
          ((hu5_fr 1 (by decide) (by decide)).trans ((hfr_othu 1 (by decide) (by decide) (by decide)).trans hfr_s))
          ((hu5_fr 3 (by decide) (by decide)).trans ((hfr_othu 3 (by decide) (by decide) (by decide)).trans hfr_b2))
          hu5_i0 hreal_u5 hviewu hbdryu hconstu hredu hlovu hpotu ((hfpu.trans hfp_u5).ceValid (by omega) hce)
      obtain ⟨v4, rPost, hpv4, hx28_v4, hx29_v4, hx30_v4, hreal_v4, hv4_sp, hv4_t, hv4_fr, hfp_post⟩ :=
        dpA_outer_post_at hw hkp hp hsp1 hsp5 hslTop vals1 v0 hpv0 hx4_v0 hx28_v0 hx29_v0 hsp_v0
          ((hfr_v0 6 (by decide) (by decide)).trans ((hu5_fr 6 (by decide) (by decide)).trans hfrtu)) hreal1
      have hiter_succ : gsIterUQ24 s_len b2 (t' + 1) =
          gsTourFastAux s_len b2 (s_len - 1) 0 0 ((gsIterUQ24 s_len b2 t').drop b2) [0] := by
        unfold gsIterUQ24
        have haux : ∀ k (S : List Nat), gsIterUQ24Aux s_len b2 (k + 1) S =
            gsTourFastAux s_len b2 (s_len - 1) 0 0 ((gsIterUQ24Aux s_len b2 k S).drop b2) [0] := by
          intro k; induction k with
          | zero => intro S; rw [gsIterUQ24Aux.eq_2, gsIterUQ24Aux.eq_1, gsIterUQ24Aux.eq_1]
          | succ k' ihk => intro S; rw [gsIterUQ24Aux.eq_2, gsIterUQ24Aux.eq_2]; exact ihk _
        exact haux t' _
      refine ⟨v4, _, _, vals1, st1, ((cPrev.trans (guardedRuns_to_cps rPre)).trans cIn).trans (guardedRuns_to_cps rPost),
        hpv4, hx28_v4, hx29_v4,
        hx30_v4.trans (hx30_v0.trans (hx30_u5.trans hx30u)),
        hreal_v4, hview1, hbdry1, hconst1, hred1, hlov1,
        fun bound hb1 hb2' => (hspanu bound hb1 hb2').trans (hspan1 bound hb1 hb2'),
        hgd1.trans hgdu, fun v => (hlat1 v).trans (hlatu v),
        fun j hj => (hDout1 j hj).trans (hDoutu j hj),
        fun r hr => by rw [hiter_succ]; exact hpot1 r hr,
        hv4_sp, hv4_t,
        fun f hf h6 h7 => (hv4_fr f hf h6).trans ((hfr_v0 f hf h7).trans ((hu5_fr f hf h7).trans (hfr_othu f hf h6 h7))),
        ((hfpu.trans hfp_u5).trans hfp_v0).trans hfp_post,
        by rw [Nat.add_mul, Nat.one_mul]; omega,
        by rw [Nat.add_mul, Nat.one_mul]; omega⟩
  obtain ⟨u, stT, cyT, valsOut, stOut, cT, hpu, hx28u, hx29u, hx30u, hrealu, hviewu, hbdryu, hconstu, hredu, hlovu,
          hspanu, hgdu, hlatu, hDoutu, hpotu, hspu, hfrtu, hfr_othu, hfpu, hstT, hcyT⟩ := htloop tInner le_rfl
  obtain ⟨tf, rExit, hptf, hmeq, hx28_tf, hx29_tf, hx30_tf⟩ :=
    dpA_outer_exit_at hw hkp hp htIn hsp1 hsp5 hslTop u hpu hx28u hx29u hspu hfrtu
  refine ⟨tf, 7 + stT + 9, 7 + cyT + 9, valsOut, stOut,
    ((guardedRuns_to_cps rInit).trans cT).trans (guardedRuns_to_cps rExit),
    hptf, hx28_tf, hx29_tf, hx30_tf.trans hx30u,
    realizes_of_memory hrealu hmeq, hviewu, hbdryu, hconstu, hredu, hlovu, hspanu, hgdu, hlatu, hDoutu, hpotu,
    by unfold MachineState.getMem; rw [hmeq]; exact hspu,
    fun f hf h6 h7 => by unfold MachineState.getMem; rw [hmeq]; exact hfr_othu f hf h6 h7,
    hfpu.trans ⟨fun _ _ => by unfold MachineState.getMem; rw [hmeq], fun _ _ _ _ => by unfold MachineState.getMem; rw [hmeq]⟩,
    by omega, by omega⟩


theorem dp_t47a : (w14SolveBlockTopDPCode 0 0 0)[47]'(by rw [w14SolveBlockTopDPCode_length]; decide) = .base (.LD .x2 .x28 (40 : BitVec 12)) := by
  rfl

theorem dp_t47b : (w14SolveBlockTopDPCode 0 0 0)[47]'(by rw [w14SolveBlockTopDPCode_length]; decide) = .base (.LD .x2 .x28 (40 : BitVec 12)) := by
  unfold w14SolveBlockTopDPCode; simp only [List.append_assoc]; rfl

#print axioms w14_dp_load_frame_x4_at
#print axioms w14_top_factor_le_exp
#print axioms w14_dp_drop_le_2p20_21
#print axioms w14_dp_build_hyp
#print axioms w14_dp_stageA_inner_at
#print axioms w14_dp_stageA_at

end HermiteSVP.W14.DualExecDPA
