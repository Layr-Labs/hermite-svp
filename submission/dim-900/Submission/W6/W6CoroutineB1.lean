import Submission.W6.W6CoroutineA1
import Submission.W6.W6EuclidMath
import Submission.W6.W6ExecLocalSpan

/-!
# Wave-6 `fn_solve_block` Part 1: Code Slices, Approx-SVP Transfer, Prologue & Dispatch (`W6CoroutineB1`)

Provides:
1. Code lookup lemmas for `blkSolveBlock_p0/p1/p2/p3` and the 4 `cfg` ADDI slots (`6270, 6272, 6275, 6289`),
   plus a single universal 6-instruction helper `w6_sb_load_frame_x4_at` covering all 14 frame-pointer loads!
2. Pure-math helpers:
   - `w6_projectedNormSq_transfer`: transfers `(1 + 1/16384)`-approx-SVP across any `BlockSubspaceSpan`!
   - `approxSVP_to_hce`, `approxSVP_to_hlovasz`, `approxSVP_to_gsTour_step`, `lll_to_gsInitUQ24`,
     `lovasz_to_log_lll`, `lovasz34_to_log_bdry34`!
3. `W6ChildSpec` (abstract recursive child solver spec) + `w6_sb_prologue_at` (`6234..6249`) +
   `w6_sb_lll_and_dispatch_at` (`6250..6281`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.CoroutineB

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecLocalSpan
open HermiteSVP.W6.ExecPrep HermiteSVP.W6.ExecEnum
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.PolyTop34 HermiteSVP.W6.MathBase
open HermiteSVP.W6.BlockMath HermiteSVP.W6.CoroutineA

/-! ## Section 0: `blkSolveBlock` Code Lookup & Universal Frame Loader -/

theorem w6_code_solveBlock_p0_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 6234 + k)
    (hk : k < blkSolveBlock_p0.length) (op : Instr) (hop : blkSolveBlock_p0[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have hp0 : (blkSolveBlock cfg)[k]'(by rw [blkSolveBlock_length]; have : blkSolveBlock_p0.length = 36 := rfl; omega) =
      blkSolveBlock_p0[k] := by
    apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    unfold blkSolveBlock; simp only [List.append_assoc]; rw [List.getElem?_append_left hk]
  exact w6_code_solveBlock_at cfg idx k (by omega)
    (by rw [blkSolveBlock_length]; have : blkSolveBlock_p0.length = 36 := rfl; omega) _ hp0

theorem w6_code_solveBlock_b0_at (cfg : W6Config) :
    ((w6Image cfg).code[6270]?).bind decodeInstruction = some (.base (.ADDI .x8 .x0 (BitVec.ofNat 12 cfg.b0))) := by
  have h : (blkSolveBlock cfg)[36]'(by rw [blkSolveBlock_length]; decide) = .ADDI .x8 .x0 (BitVec.ofNat 12 cfg.b0) := by
    apply Option.some.inj; rw [← List.getElem?_eq_getElem]
    unfold blkSolveBlock; have h0 : blkSolveBlock_p0.length = 36 := rfl
    simp only [List.append_assoc]; rw [List.getElem?_append_right (by omega), h0, Nat.sub_self]; rfl
  exact w6_code_solveBlock_at cfg 6270 36 rfl (by rw [blkSolveBlock_length]; decide) _ h

theorem w6_code_solveBlock_p1_at (cfg : W6Config) :
    ((w6Image cfg).code[6271]?).bind decodeInstruction = some (.base (.BGE .x8 .x6 (BitVec.ofNat 13 668))) := by
  have h : (blkSolveBlock cfg)[37]'(by rw [blkSolveBlock_length]; decide) = .BGE .x8 .x6 (BitVec.ofNat 13 668) := by
    apply Option.some.inj; rw [← List.getElem?_eq_getElem]
    unfold blkSolveBlock; have h0 : blkSolveBlock_p0.length = 36 := rfl
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), h0, List.getElem?_append_right (by simp), List.length_singleton]; rfl
  exact w6_code_solveBlock_at cfg 6271 37 rfl (by rw [blkSolveBlock_length]; decide) _ h

theorem w6_code_solveBlock_b1_at (cfg : W6Config) :
    ((w6Image cfg).code[6272]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (BitVec.ofNat 12 cfg.b1))) := by
  have h : (blkSolveBlock cfg)[38]'(by rw [blkSolveBlock_length]; decide) = .ADDI .x9 .x0 (BitVec.ofNat 12 cfg.b1) := by
    apply Option.some.inj; rw [← List.getElem?_eq_getElem]
    unfold blkSolveBlock; have h0 : blkSolveBlock_p0.length = 36 := rfl; have h1 : blkSolveBlock_p1.length = 1 := rfl
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), h0, List.getElem?_append_right (by simp), List.length_singleton,
      List.getElem?_append_right (by omega), h1]; rfl
  exact w6_code_solveBlock_at cfg 6272 38 rfl (by rw [blkSolveBlock_length]; decide) _ h

theorem w6_code_solveBlock_p2_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 6273 + k)
    (hk : k < blkSolveBlock_p2.length) (op : Instr) (hop : blkSolveBlock_p2[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have hp2 : (blkSolveBlock cfg)[39 + k]'(by rw [blkSolveBlock_length]; have : blkSolveBlock_p2.length = 2 := rfl; omega) =
      blkSolveBlock_p2[k] := by
    apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    unfold blkSolveBlock; have h0 : blkSolveBlock_p0.length = 36 := rfl; have h1 : blkSolveBlock_p1.length = 1 := rfl
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), h0, List.getElem?_append_right (by simp; omega), List.length_singleton,
      List.getElem?_append_right (by omega), h1, List.getElem?_append_right (by simp; omega), List.length_singleton,
      show 39 + k - 36 - 1 - 1 - 1 = k by omega, List.getElem?_append_left hk]
  exact w6_code_solveBlock_at cfg idx (39 + k) (by omega)
    (by rw [blkSolveBlock_length]; have : blkSolveBlock_p2.length = 2 := rfl; omega) _ hp2

theorem w6_code_solveBlock_b2_at (cfg : W6Config) :
    ((w6Image cfg).code[6275]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (BitVec.ofNat 12 cfg.b2))) := by
  have h : (blkSolveBlock cfg)[41]'(by rw [blkSolveBlock_length]; decide) = .ADDI .x9 .x0 (BitVec.ofNat 12 cfg.b2) := by
    apply Option.some.inj; rw [← List.getElem?_eq_getElem]
    unfold blkSolveBlock; have h0 : blkSolveBlock_p0.length = 36 := rfl
    have h1 : blkSolveBlock_p1.length = 1 := rfl; have h2 : blkSolveBlock_p2.length = 2 := rfl
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), h0, List.getElem?_append_right (by simp), List.length_singleton,
      List.getElem?_append_right (by omega), h1, List.getElem?_append_right (by simp), List.length_singleton,
      List.getElem?_append_right (by omega), h2]; rfl
  exact w6_code_solveBlock_at cfg 6275 41 rfl (by rw [blkSolveBlock_length]; decide) _ h

theorem w6_code_solveBlock_p3_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 6276 + k)
    (hk : k < blkSolveBlock_p3.length) (op : Instr) (hop : blkSolveBlock_p3[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have hp3 : (blkSolveBlock cfg)[42 + k]'(by rw [blkSolveBlock_length]; have : blkSolveBlock_p3.length = 13 := rfl; omega) =
      blkSolveBlock_p3[k] := by
    apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    unfold blkSolveBlock; have h0 : blkSolveBlock_p0.length = 36 := rfl
    have h1 : blkSolveBlock_p1.length = 1 := rfl; have h2 : blkSolveBlock_p2.length = 2 := rfl
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), h0, List.getElem?_append_right (by simp; omega), List.length_singleton,
      List.getElem?_append_right (by omega), h1, List.getElem?_append_right (by simp; omega), List.length_singleton,
      List.getElem?_append_right (by omega), h2, List.getElem?_append_right (by simp; omega), List.length_singleton,
      show 42 + k - 36 - 1 - 1 - 1 - 2 - 1 = k by omega, List.getElem?_append_left hk]
  exact w6_code_solveBlock_at cfg idx (42 + k) (by omega)
    (by rw [blkSolveBlock_length]; have : blkSolveBlock_p3.length = 13 := rfl; omega) _ hp3

theorem w6_code_solveBlock_tInner_at (cfg : W6Config) :
    ((w6Image cfg).code[6289]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (BitVec.ofNat 12 cfg.tInner))) := by
  have h : (blkSolveBlock cfg)[55]'(by rw [blkSolveBlock_length]; decide) = .ADDI .x11 .x0 (BitVec.ofNat 12 cfg.tInner) := by
    apply Option.some.inj; rw [← List.getElem?_eq_getElem]
    unfold blkSolveBlock; have h0 : blkSolveBlock_p0.length = 36 := rfl
    have h1 : blkSolveBlock_p1.length = 1 := rfl; have h2 : blkSolveBlock_p2.length = 2 := rfl
    have h3 : blkSolveBlock_p3.length = 13 := rfl
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), h0, List.getElem?_append_right (by simp), List.length_singleton,
      List.getElem?_append_right (by omega), h1, List.getElem?_append_right (by simp), List.length_singleton,
      List.getElem?_append_right (by omega), h2, List.getElem?_append_right (by simp), List.length_singleton,
      List.getElem?_append_right (by omega), h3]; rfl
  exact w6_code_solveBlock_at cfg 6289 55 rfl (by rw [blkSolveBlock_length]; decide) _ h

theorem w6_code_slice_solveBlock_p0 (cfg : W6Config) (off len : Nat)
    (hlen : off + len ≤ blkSolveBlock_p0.length) (ops : List Instr)
    (heq : (blkSolveBlock_p0.drop off).take len = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(6234 + off) + j]?).bind decodeInstruction = some (.base ops[j]) :=
  AluFast.w6_code_slice_of_block cfg 6234 off len blkSolveBlock_p0
    (w6_code_solveBlock_p0_at cfg) hlen ops heq

theorem w6_code_slice_solveBlock_p3 (cfg : W6Config) (off len : Nat)
    (hlen : off + len ≤ blkSolveBlock_p3.length) (ops : List Instr)
    (heq : (blkSolveBlock_p3.drop off).take len = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(6276 + off) + j]?).bind decodeInstruction = some (.base ops[j]) :=
  AluFast.w6_code_slice_of_block cfg 6276 off len blkSolveBlock_p3
    (w6_code_solveBlock_p3_at cfg) hlen ops heq

def cb_push_frame : List Instr :=
  [.SLLI .x3 .x2 (BitVec.ofNat 6 7), .ADDI .x4 .x0 (BitVec.ofNat 12 512), .ADD .x4 .x28 .x4, .ADD .x4 .x4 .x3]
theorem cb_push_frame_eq : (blkSolveBlock_p0.drop 1).take 4 = cb_push_frame := rfl

/-- Universal 6-instruction frame loader (`LD x2, CTRL_SP; ADDI x2, x2, -1; SLLI x3, x2, 7; ADDI x4, x0, 512; ADD x4, x28, x4; ADD x4, x4, x3`),
used at ALL 14 frame-load PCs in `blkSolveBlock`! -/
theorem w6_sb_load_frame_x4_at {maxDim S a b p k sp idx : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6) (hidx : idx + 6 < (w6Image cfg).code.length)
    (hld : ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base (.LD .x2 .x28 (BitVec.ofNat 12 40))))
    (hslice : ∀ j (hj : j < ca_frame_x4.length),
      ((w6Image cfg).code[(idx + 1) + j]?).bind decodeInstruction = some (.base ca_frame_x4[j]))
    (s : State) (hpc : s.pc = pcAt idx)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp) :
    let heap := w6Heap p k a b
    ∃ t,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t 6 6 ∧
      t.pc = pcAt (idx + 6) ∧
      t.mem = s.mem ∧
      t.getReg .x4 = w6StackAddr heap (sp - 1) 0 ∧
      (∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → t.getReg r = s.getReg r) := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hcode_lt : (w6Image cfg).code.length < 2 ^ 40 := by
    have hbeta : cfg.beta ≤ 180 := hs.cfg_valid.2.2.2.2.2.2.1
    rw [w6Image_code_length]; omega
  have c0 := w6_step_ld (regions := regs) (by omega) .x2 .x28 _ hld s hpc
    (addr := w6CtrlAddr heap CTRL_SP) (val := BitVec.ofNat 64 sp)
    (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_SP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_SP * 8) (by decide) (by decide)) hsp_m
  let u1 := (s.setReg .x2 (BitVec.ofNat 64 sp)).setPC (pcAt (idx + 1))
  have c1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := idx + 1)
    ca_frame_x4 (by have : ca_frame_x4.length = 5 := rfl; omega) hslice (by decide) u1 rfl
  obtain ⟨t, ht_def⟩ : ∃ t : State, t = (AluFast.execAluList u1 ca_frame_x4).setPC (pcAt (idx + 1 + 5)) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u1 ca_frame_x4).setPC (pcAt (idx + 1 + 5))) _ _ at c1; rw [← ht_def] at c1
  have hcy : AluFast.aluCycles ca_frame_x4 = 5 := by decide
  refine ⟨t, cps_finish (c0.trans c1) rfl (by simp [ca_frame_x4]) (by rw [hcy]),
    by rw [ht_def, pc_setPC],
    by rw [ht_def, mem_setPC, AluFast.mem_execAluList]; simp only [u1, mem_setPC, mem_setReg_eq],
    ?_, fun r h2 h3 h4 => ?_⟩
  · rw [ht_def]; simp only [ca_frame_x4, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
      AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 7).toNat = 7 from rfl]
    simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, ca_ofNat_sub1 hsp1 (by omega)]
    exact ca_frame_base_eq heap (sp - 1) (by omega)
  · rw [ht_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by simp [ca_frame_x4, AluFast.aluDestReg, h2, h3, h4])]
    simp only [u1, getReg_setPC, getReg_setReg_ite, ite_eq_right h2]
    by_cases hr0 : r = .x0
    · subst hr0; simp [getReg_x0]
    · rw [ite_eq_right hr0]

theorem w6_frame_x4_slice_p0 (cfg : W6Config) (off : Nat) (h1 : off + 5 ≤ blkSolveBlock_p0.length)
    (heq : (blkSolveBlock_p0.drop off).take 5 = ca_frame_x4) :
    ∀ j (hj : j < ca_frame_x4.length),
      ((w6Image cfg).code[(6234 + off) + j]?).bind decodeInstruction = some (.base ca_frame_x4[j]) :=
  w6_code_slice_solveBlock_p0 cfg off 5 h1 ca_frame_x4 heq

theorem w6_frame_x4_slice_p3 (cfg : W6Config) (off : Nat) (h1 : off + 5 ≤ blkSolveBlock_p3.length)
    (heq : (blkSolveBlock_p3.drop off).take 5 = ca_frame_x4) :
    ∀ j (hj : j < ca_frame_x4.length),
      ((w6Image cfg).code[(6276 + off) + j]?).bind decodeInstruction = some (.base ca_frame_x4[j]) :=
  w6_code_slice_solveBlock_p3 cfg off 5 h1 ca_frame_x4 heq

theorem w6_frame_x4_slice_p4 (cfg : W6Config) (off : Nat) (h1 : off + 5 ≤ blkSolveBlock_p4.length)
    (heq : (blkSolveBlock_p4.drop off).take 5 = ca_frame_x4) :
    ∀ j (hj : j < ca_frame_x4.length),
      ((w6Image cfg).code[(6290 + off) + j]?).bind decodeInstruction = some (.base ca_frame_x4[j]) :=
  w6_code_slice_solveBlock_p4 cfg off 5 h1 ca_frame_x4 heq

/-! ## Section 0B: Pure-Math Approx-SVP Transfer, CE/Lovász/Tour Bounds -/

/-- Convenience shorthand for the `(1 + 1/16384)`-approximate SVP property at `(pos, s)`. -/
def W6ApproxSVP {n : Nat} (st : Core.State n n) (pos s : Nat) : Prop :=
  ∀ (hstop : pos + s ≤ n) (v : Fin s → Int) (hnz : ∃ r : Fin s, v r ≠ 0),
    ((D st ⟨pos + 1, by obtain ⟨r, _⟩ := hnz; have := r.isLt; omega⟩ : Int) : ℝ) /
      ((D st ⟨pos, by omega⟩ : Int) : ℝ) ≤
      (1 + (1 : ℝ) / 16384) * (projectedNormSq st.b pos (pos + s) (fun u => v ⟨u.1, by omega⟩) : ℝ)

private def ratLinComb {ι : Type*} {n : Nat} (S : Finset ι) (c : ι → Rat) (rows : ι → _root_.Vector Rat n) : _root_.Vector Rat n :=
  _root_.Vector.ofFn fun col : Fin n => ∑ u ∈ S, c u * (rows u)[col]

private theorem gsCoord_ratLinComb {ι : Type*} {n : Nat} (b : Hex.Matrix Int n n)
    (S : Finset ι) (c : ι → Rat) (rows : ι → _root_.Vector Rat n) (j : Fin n) :
    Submission.W6.EuclidMath.gsCoord b (ratLinComb S c rows) j =
    ∑ u ∈ S, c u * Submission.W6.EuclidMath.gsCoord b (rows u) j := by
  unfold Submission.W6.EuclidMath.gsCoord
  rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum, Finset.sum_div]
  have h1 : ∀ i : Fin n, (ratLinComb S c rows)[i] * (Submission.W6.EuclidMath.gsVec b j)[i] / Submission.W6.EuclidMath.gsNormSq b j =
      ∑ u ∈ S, c u * ((rows u)[i] * (Submission.W6.EuclidMath.gsVec b j)[i] / Submission.W6.EuclidMath.gsNormSq b j) := fun i => by
    have hget : (ratLinComb S c rows)[i] = ∑ u ∈ S, c u * (rows u)[i] := by
      simp only [ratLinComb, Fin.getElem_fin, _root_.Vector.getElem_ofFn]
    rw [hget, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum, Finset.sum_div, Finset.mul_sum]

theorem projectedNormSq_eq_gsProjNormSq {n pos s : Nat} {b : Hex.Matrix Int n n}
    (hind : b.independent) (hs1 : 1 ≤ s) (hstop : pos + s ≤ n) (w : Fin s → Int) :
    projectedNormSq b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) =
      Submission.W6.EuclidMath.gsProjNormSq b pos
        (_root_.Vector.ofFn fun col : Fin n =>
          ∑ u : Fin s, (w u : Rat) * (Submission.W6.EuclidMath.castRow b ⟨pos + u.1, by omega⟩)[col]) := by
  let x : _root_.Vector Rat n := ratLinComb Finset.univ (fun u : Fin s => (w u : Rat))
    (fun u : Fin s => Submission.W6.EuclidMath.castRow b ⟨pos + u.1, by omega⟩)
  change projectedNormSq b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) =
    Submission.W6.EuclidMath.gsProjNormSq b pos x
  have hx_coord : ∀ j : Fin n, Submission.W6.EuclidMath.gsCoord b x j =
      ∑ u : Fin s, (w u : Rat) * Submission.W6.EuclidMath.gsMu b ⟨pos + u.1, by omega⟩ j := by
    intro j
    rw [gsCoord_ratLinComb]
    exact Finset.sum_congr rfl fun u _ => by rw [Submission.W6.EuclidMath.gsCoord_castRow hind]
  unfold projectedNormSq Submission.W6.EuclidMath.gsProjNormSq
  rw [dite_eq_left ⟨by omega, hstop⟩]
  have hsub : Finset.univ.filter (fun j : Fin n => pos ≤ j.1 ∧ j.1 < pos + s) ⊆
      Finset.univ.filter (fun j : Fin n => pos ≤ j.1) := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun t _ => ⟨pos + t.1, by omega⟩)
      (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      (fun a _ b' _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
      (fun j hj => by
        have hj' := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1 - pos, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun t _ => by
        rw [hx_coord ⟨pos + t.1, by omega⟩]
        simp only [Submission.W6.EuclidMath.gsNormSq, Submission.W6.EuclidMath.gsVec]
        congr 1; congr 1
        refine Finset.sum_bij (fun u _ => ⟨u.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b' _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
          (fun u _ => ⟨⟨u.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun u _ => by rfl))
  · intro j hj1 hj2
    have hlo := (Finset.mem_filter.mp hj1).2
    have hhi : pos + s ≤ j.1 := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj2; omega
    rw [hx_coord j]
    have h0 : ∑ u : Fin s, (w u : Rat) * Submission.W6.EuclidMath.gsMu b ⟨pos + u.1, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun u _ => by
        rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper b (pos + u.1) j.1 (by omega) j.isLt (by omega), mul_zero]
    rw [h0, zero_pow (by decide), zero_mul]

private theorem gs_expansion {n : Nat} {M : Hex.Matrix Int n n} (hM : M.independent)
    (x : _root_.Vector Rat n) (c : Fin n) :
    x[c] = ∑ j : Fin n, Submission.W6.EuclidMath.gsCoord M x j * (Submission.W6.EuclidMath.gsVec M j)[c] := by
  let G : Matrix (Fin n) (Fin n) Rat := Matrix.of fun i col => (Submission.W6.EuclidMath.gsVec M i)[col]
  let Dinv : Matrix (Fin n) (Fin n) Rat := Matrix.diagonal fun i => (Submission.W6.EuclidMath.gsNormSq M i)⁻¹
  have hright : G * (G.transpose * Dinv) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, G, Dinv, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    have hsum : ∑ k : Fin n, (Submission.W6.EuclidMath.gsVec M i)[k] *
        ∑ l : Fin n, (Submission.W6.EuclidMath.gsVec M l)[k] * (if l = j then (Submission.W6.EuclidMath.gsNormSq M l)⁻¹ else 0) =
        ((Submission.W6.EuclidMath.gsVec M i).dotProduct (Submission.W6.EuclidMath.gsVec M j)) *
          (Submission.W6.EuclidMath.gsNormSq M j)⁻¹ := by
      rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]; ring
      · intro l _ hlj; simp [hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]
      exact mul_inv_cancel₀ (Submission.W6.EuclidMath.gsNormSq_pos hM i).ne'
    · rw [ite_eq_right hij, Submission.W6.EuclidMath.gsVec_orthogonal M hij, zero_mul]
  have hleft : (G.transpose * Dinv) * G = 1 := by
    let H := G.transpose * Dinv
    have hGH : G * H = 1 := hright
    have hdet : G.det * H.det = 1 := by rw [← Matrix.det_mul, hGH, Matrix.det_one]
    have hGne : G.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have hLG : (G.det⁻¹ • G.adjugate) * G = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hGne, one_smul]
    have hHeq : H = G.det⁻¹ • G.adjugate := by
      calc H = 1 * H := (Matrix.one_mul H).symm
        _ = ((G.det⁻¹ • G.adjugate) * G) * H := by rw [hLG]
        _ = (G.det⁻¹ • G.adjugate) * (G * H) := Matrix.mul_assoc _ _ _
        _ = G.det⁻¹ • G.adjugate := by rw [hGH, Matrix.mul_one]
    change H * G = 1
    rw [hHeq, hLG]
  have hident : ∀ col' : Fin n,
      ∑ j : Fin n, (Submission.W6.EuclidMath.gsVec M j)[c] * (Submission.W6.EuclidMath.gsNormSq M j)⁻¹ *
        (Submission.W6.EuclidMath.gsVec M j)[col'] = if c = col' then 1 else 0 := fun col' => by
    have h := congrFun (congrFun hleft c) col'
    simp only [Matrix.mul_apply, G, Dinv, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
    · intro l _ hlj; simp [hlj]
    · intro h'; exact absurd (Finset.mem_univ j) h'
  calc x[c]
      = ∑ col' : Fin n, (if c = col' then 1 else 0) * x[col'] := by
          rw [Finset.sum_eq_single c]
          · simp
          · intro col' _ hne; simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ c) h'
    _ = ∑ col' : Fin n, (∑ j : Fin n, (Submission.W6.EuclidMath.gsVec M j)[c] *
          (Submission.W6.EuclidMath.gsNormSq M j)⁻¹ * (Submission.W6.EuclidMath.gsVec M j)[col']) * x[col'] :=
          Finset.sum_congr rfl fun col' _ => by rw [hident col']
    _ = ∑ col' : Fin n, ∑ j : Fin n,
          (x[col'] * (Submission.W6.EuclidMath.gsVec M j)[col']) * (Submission.W6.EuclidMath.gsNormSq M j)⁻¹ *
            (Submission.W6.EuclidMath.gsVec M j)[c] :=
          Finset.sum_congr rfl fun col' _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin n, Submission.W6.EuclidMath.gsCoord M x j * (Submission.W6.EuclidMath.gsVec M j)[c] := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold Submission.W6.EuclidMath.gsCoord
          rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]

/-- Exact invariance of `gsProjNormSq b pos x` when `b1` agrees with `b0` on all rows `< pos`! -/
theorem gsProjNormSq_eq_of_prefix_rows {n pos : Nat} {b0 b1 : Hex.Matrix Int n n}
    (hind0 : b0.independent) (hind1 : b1.independent) (hpos : pos ≤ n)
    (hpref : ∀ r : Fin n, r.1 < pos → b1.row r = b0.row r) (x : _root_.Vector Rat n) :
    Submission.W6.EuclidMath.gsProjNormSq b1 pos x =
      Submission.W6.EuclidMath.gsProjNormSq b0 pos x := by
  have hdecomp : ∀ (M : Hex.Matrix Int n n), M.independent →
      ∃ uPref uTail : _root_.Vector Rat n,
        (∀ c : Fin n, x[c] = uPref[c] + uTail[c]) ∧
        (∀ j : Fin n, j.1 < pos → (Submission.W6.EuclidMath.gsVec M j).dotProduct uTail = 0) ∧
        uTail.normSq = Submission.W6.EuclidMath.gsProjNormSq M pos x ∧
        (pos = 0 → uPref = 0) ∧
        (∀ hp : pos - 1 < n, pos > 0 → Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis M) (pos - 1) hp uPref) := by
    intro M hM
    let uPref : _root_.Vector Rat n := _root_.Vector.ofFn fun col =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < pos),
        Submission.W6.EuclidMath.gsCoord M x j * (Submission.W6.EuclidMath.gsVec M j)[col]
    let uTail : _root_.Vector Rat n := _root_.Vector.ofFn fun col =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => pos ≤ j.1),
        Submission.W6.EuclidMath.gsCoord M x j * (Submission.W6.EuclidMath.gsVec M j)[col]
    refine ⟨uPref, uTail, fun c => ?_, fun j hj => ?_, ?_, fun hp0 => ?_, fun hp hpg => ?_⟩
    · rw [gs_expansion hM x c]
      simp only [uPref, uTail, Fin.getElem_fin, _root_.Vector.getElem_ofFn]
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => j.1 < pos)) (Finset.univ.filter (fun j : Fin n => pos ≤ j.1)) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : Finset.univ.filter (fun j : Fin n => j.1 < pos) ∪ Finset.univ.filter (fun j : Fin n => pos ≤ j.1) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact Nat.lt_or_ge j.1 pos
      rw [← Finset.sum_union hdisj, hunion]
    · rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      calc ∑ col : Fin n, (Submission.W6.EuclidMath.gsVec M j)[col] * uTail[col]
          = ∑ col : Fin n, ∑ t ∈ Finset.univ.filter (fun t : Fin n => pos ≤ t.1),
              Submission.W6.EuclidMath.gsCoord M x t * ((Submission.W6.EuclidMath.gsVec M j)[col] * (Submission.W6.EuclidMath.gsVec M t)[col]) := by
            refine Finset.sum_congr rfl fun col _ => ?_
            simp only [uTail, Fin.getElem_fin, _root_.Vector.getElem_ofFn, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t ∈ Finset.univ.filter (fun t : Fin n => pos ≤ t.1),
              Submission.W6.EuclidMath.gsCoord M x t * (Submission.W6.EuclidMath.gsVec M j).dotProduct (Submission.W6.EuclidMath.gsVec M t) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => by rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum, Finset.mul_sum]
        _ = 0 := Finset.sum_eq_zero fun t ht => by
            have := (Finset.mem_filter.mp ht).2
            rw [Submission.W6.EuclidMath.gsVec_orthogonal M (by intro h; have := congrArg Fin.val h; omega), mul_zero]
    · rw [_root_.Vector.normSq, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      calc ∑ col : Fin n, uTail[col] * uTail[col]
          = ∑ t ∈ Finset.univ.filter (fun t : Fin n => pos ≤ t.1),
              ∑ s ∈ Finset.univ.filter (fun s : Fin n => pos ≤ s.1),
                Submission.W6.EuclidMath.gsCoord M x t * Submission.W6.EuclidMath.gsCoord M x s *
                  (Submission.W6.EuclidMath.gsVec M t).dotProduct (Submission.W6.EuclidMath.gsVec M s) := by
            simp only [uTail, Fin.getElem_fin, _root_.Vector.getElem_ofFn]
            calc ∑ col : Fin n, (∑ t ∈ _, _) * (∑ s ∈ _, _)
                = ∑ col : Fin n, ∑ t ∈ _, ∑ s ∈ _,
                    (Submission.W6.EuclidMath.gsCoord M x t * Submission.W6.EuclidMath.gsCoord M x s) *
                      ((Submission.W6.EuclidMath.gsVec M t)[col] * (Submission.W6.EuclidMath.gsVec M s)[col]) := by
                  refine Finset.sum_congr rfl fun col _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by simp only [Fin.getElem_fin]; ring
              _ = ∑ t ∈ _, ∑ s ∈ _, (Submission.W6.EuclidMath.gsCoord M x t * Submission.W6.EuclidMath.gsCoord M x s) *
                    (Submission.W6.EuclidMath.gsVec M t).dotProduct (Submission.W6.EuclidMath.gsVec M s) := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => by rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum, Finset.mul_sum]
        _ = Submission.W6.EuclidMath.gsProjNormSq M pos x := by
            unfold Submission.W6.EuclidMath.gsProjNormSq
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [Finset.sum_eq_single t]
            · unfold Submission.W6.EuclidMath.gsNormSq _root_.Vector.normSq; ring
            · intro s _ hne; rw [Submission.W6.EuclidMath.gsVec_orthogonal M hne.symm, mul_zero]
            · intro h; exact absurd ht h
    · apply _root_.Vector.ext; intro col hcol
      simp only [uPref, _root_.Vector.getElem_ofFn, hp0, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
      change 0 = (0 : _root_.Vector Rat n)[col]; simp
    · refine ⟨_root_.Vector.ofFn fun i : Fin (pos - 1 + 1) => Submission.W6.EuclidMath.gsCoord M x ⟨i.1, by omega⟩, ?_⟩
      apply _root_.Vector.ext; intro col hcol
      change ((_root_.Vector.ofFn fun i : Fin (pos - 1 + 1) => Submission.W6.EuclidMath.gsCoord M x ⟨i.1, by omega⟩) *
        Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis M) (pos - 1) hp)[(⟨col, hcol⟩ : Fin n)] = uPref[col]
      rw [Hex.Matrix.getElem_vecMul, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      simp only [uPref, _root_.Vector.getElem_ofFn]
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ b' _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by
          rw [Hex.Matrix.getElem_col, ← Hex.Matrix.getElem_row, mul_comm]
          have hrow : (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis M) (pos - 1) hp).row i =
              Submission.W6.EuclidMath.gsVec M ⟨i.1, by omega⟩ := by
            simp only [Hex.GramSchmidt.prefixRows, Hex.Matrix.row, Hex.Matrix.getRow_ofRows]
            change (_root_.Vector.ofFn _)[i.1] = _; rw [_root_.Vector.getElem_ofFn]; rfl
          rw [hrow]; change (_root_.Vector.ofFn _)[i.1] * _ = _; rw [_root_.Vector.getElem_ofFn])
  obtain ⟨uP0, uT0, h0s, h0o, h0n, h0z, h0sp⟩ := hdecomp b0 hind0
  obtain ⟨uP1, uT1, h1s, h1o, h1n, h1z, h1sp⟩ := hdecomp b1 hind1
  rw [← h0n, ← h1n]
  by_cases hp0 : pos = 0
  · have hEq : uT1 = uT0 := by
      apply _root_.Vector.ext; intro c hc
      have h0 := h0s ⟨c, hc⟩; have h1 := h1s ⟨c, hc⟩
      rw [h0z hp0] at h0; rw [h1z hp0] at h1
      change x[c] = (0 : _root_.Vector Rat n)[c] + uT0[c] at h0
      change x[c] = (0 : _root_.Vector Rat n)[c] + uT1[c] at h1
      simp at h0 h1; linarith
    rw [hEq]
  · have hpg : 0 < pos := by omega
    have hp : pos - 1 < n := by omega
    have hcastEq : Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.castIntMatrix b1) (pos - 1) hp =
        Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.castIntMatrix b0) (pos - 1) hp := by
      apply Hex.Matrix.ext_getElem; intro r col
      have hr := hpref ⟨r.1, by omega⟩ (by dsimp; omega)
      have hrc : (b1.row ⟨r.1, by omega⟩)[col.1] = (b0.row ⟨r.1, by omega⟩)[col.1] := congrArg (fun v : _root_.Vector Int n => v[col.1]) hr
      change ((Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.castIntMatrix b1) (pos - 1) hp).row r)[col.1] =
        ((Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.castIntMatrix b0) (pos - 1) hp).row r)[col.1]
      simp only [Hex.GramSchmidt.prefixRows, Hex.GramSchmidt.castIntMatrix, Hex.Matrix.row, Hex.Matrix.getRow_ofRows]
      change ((_root_.Vector.ofFn fun j : Fin (pos - 1 + 1) => (_root_.Vector.map (fun row => _root_.Vector.map (fun x : Int => (x : Rat)) row) b1.rows)[j.1])[r.1])[col.1] =
        ((_root_.Vector.ofFn fun j : Fin (pos - 1 + 1) => (_root_.Vector.map (fun row => _root_.Vector.map (fun x : Int => (x : Rat)) row) b0.rows)[j.1])[r.1])[col.1]
      rw [_root_.Vector.getElem_ofFn, _root_.Vector.getElem_ofFn, _root_.Vector.getElem_map, _root_.Vector.getElem_map, _root_.Vector.getElem_map, _root_.Vector.getElem_map]
      change (b1.rows[r.1][col.1] : Rat) = (b0.rows[r.1][col.1] : Rat)
      simp only [Hex.Matrix.rows, Hex.Vector.ofFn'_eq_ofFn, _root_.Vector.getElem_ofFn]
      exact congrArg (fun x : Int => (x : Rat)) hrc
    have hspanEq : ∀ y : _root_.Vector Rat n,
        Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b1) (pos - 1) hp y ↔
          Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b0) (pos - 1) hp y := fun y => by
      rw [Hex.GramSchmidt.Int.basis_span b1 (pos - 1) hp y, Hex.GramSchmidt.Int.basis_span b0 (pos - 1) hp y]
      simp only [Hex.GramSchmidt.prefixSpan, hcastEq]
    have hdot_span : ∀ (M : Hex.Matrix Int n n) (y z : _root_.Vector Rat n),
        Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis M) (pos - 1) hp y →
        (∀ j : Fin n, j.1 < pos → (Submission.W6.EuclidMath.gsVec M j).dotProduct z = 0) →
        y.dotProduct z = 0 := fun M y z ⟨cw, hcw⟩ horth => by
      rw [← hcw, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
      have hvm : ∀ col : Fin n, (Hex.Matrix.vecMul cw (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis M) (pos - 1) hp))[col] =
          ∑ i : Fin (pos - 1 + 1), cw[i] * (Submission.W6.EuclidMath.gsVec M ⟨i.1, by omega⟩)[col] := fun col => by
        change (cw * Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis M) (pos - 1) hp)[col] = _
        rw [Hex.Matrix.getElem_vecMul, Submission.W6.EuclidMath.rat_dotProduct_eq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Hex.Matrix.getElem_col, ← Hex.Matrix.getElem_row, mul_comm]
        have hrow : (Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis M) (pos - 1) hp).row i =
            Submission.W6.EuclidMath.gsVec M ⟨i.1, by omega⟩ := by
          simp only [Hex.GramSchmidt.prefixRows, Hex.Matrix.row, Hex.Matrix.getRow_ofRows]
          change (_root_.Vector.ofFn _)[i.1] = _; rw [_root_.Vector.getElem_ofFn]; rfl
        rw [hrow]
      calc ∑ col : Fin n, (Hex.Matrix.vecMul cw _)[col] * z[col]
          = ∑ col : Fin n, ∑ i : Fin (pos - 1 + 1), cw[i] * ((Submission.W6.EuclidMath.gsVec M ⟨i.1, by omega⟩)[col] * z[col]) :=
              Finset.sum_congr rfl fun col _ => by rw [hvm col, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin (pos - 1 + 1), cw[i] * (Submission.W6.EuclidMath.gsVec M ⟨i.1, by omega⟩).dotProduct z := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Submission.W6.EuclidMath.rat_dotProduct_eq_sum, Finset.mul_sum]
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [horth ⟨i.1, by omega⟩ (by dsimp; omega), mul_zero]
    have hdiff_sp0 : Hex.GramSchmidt.prefixSpan (Hex.GramSchmidt.Int.basis b0) (pos - 1) hp (uT1 - uT0) := by
      obtain ⟨c0, hc0⟩ := h0sp hp hpg
      obtain ⟨c1, hc1⟩ := (hspanEq uP1).mp (h1sp hp hpg)
      refine ⟨c0 - c1, ?_⟩
      apply _root_.Vector.ext; intro col hcol
      have h0c := congrArg (fun v : _root_.Vector Rat n => v[col]) hc0
      have h1c := congrArg (fun v : _root_.Vector Rat n => v[col]) hc1
      have hs0 := h0s ⟨col, hcol⟩; have hs1 := h1s ⟨col, hcol⟩
      change ((c0 - c1) * Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b0) (pos - 1) hp)[(⟨col, hcol⟩ : Fin n)] = (uT1 - uT0)[col]
      rw [Hex.Matrix.getElem_vecMul, Submission.W6.EuclidMath.rat_dotProduct_eq_sum, _root_.Vector.getElem_sub]
      have hsub : ∑ i : Fin (pos - 1 + 1), ((Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b0) (pos - 1) hp).col ⟨col, hcol⟩)[i] * (c0 - c1)[i] =
          (c0 * Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b0) (pos - 1) hp)[(⟨col, hcol⟩ : Fin n)] -
          (c1 * Hex.GramSchmidt.prefixRows (Hex.GramSchmidt.Int.basis b0) (pos - 1) hp)[(⟨col, hcol⟩ : Fin n)] := by
        rw [Hex.Matrix.getElem_vecMul, Hex.Matrix.getElem_vecMul, Submission.W6.EuclidMath.rat_dotProduct_eq_sum,
          Submission.W6.EuclidMath.rat_dotProduct_eq_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by change _ * (c0 - c1)[i.1] = _; rw [_root_.Vector.getElem_sub]; simp only [Fin.getElem_fin]; ring
      rw [hsub]; change (Hex.Matrix.vecMul c0 _)[col] - (Hex.Matrix.vecMul c1 _)[col] = uT1[col] - uT0[col]
      rw [h0c, h1c]; simp only [Fin.getElem_fin] at hs0 hs1; linarith
    have ho0 := hdot_span b0 (uT1 - uT0) uT0 hdiff_sp0 h0o
    have ho1 := hdot_span b1 (uT1 - uT0) uT1 ((hspanEq _).mpr hdiff_sp0) h1o
    have he0 : (uT1 - uT0).dotProduct uT0 = uT1.dotProduct uT0 - uT0.normSq := by
      simp only [_root_.Vector.normSq, Submission.W6.EuclidMath.rat_dotProduct_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp only [Fin.getElem_fin, _root_.Vector.getElem_sub]; ring
    have he1 : (uT1 - uT0).dotProduct uT1 = uT1.normSq - uT0.dotProduct uT1 := by
      simp only [_root_.Vector.normSq, Submission.W6.EuclidMath.rat_dotProduct_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp only [Fin.getElem_fin, _root_.Vector.getElem_sub]; ring
    have hcomm : uT1.dotProduct uT0 = uT0.dotProduct uT1 := by
      simp only [Submission.W6.EuclidMath.rat_dotProduct_eq_sum]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    linarith

/-- **Approx-SVP Transfer Across `BlockSubspaceSpan`**: if `st0` is `(1 + 1/16384)`-approx-SVP on `[pos, pos + s)`,
`BlockSubspaceSpan st0.b st1.b pos s`, and `D st1 (pos + 1) = D st0 (pos + 1)` and `D st1 pos = D st0 pos`,
then `st1` is ALSO `(1 + 1/16384)`-approx-SVP on `[pos, pos + s)`! -/
theorem w6_approxSVP_transfer {n pos s : Nat} {st0 st1 : Core.State n n}
    (hb0 : TargetBounds.Boundary st0) (hb1 : TargetBounds.Boundary st1)
    (hs1 : 1 ≤ s) (hstop : pos + s ≤ n)
    (hspan : BlockSubspaceSpan st0.b st1.b pos s)
    (hD0 : D st1 ⟨pos, by omega⟩ = D st0 ⟨pos, by omega⟩)
    (hD1 : D st1 ⟨pos + 1, by omega⟩ = D st0 ⟨pos + 1, by omega⟩)
    (hsvp0 : W6ApproxSVP st0 pos s) :
    W6ApproxSVP st1 pos s := by
  intro _ w ⟨r_nz, hr_nz⟩
  -- Expand each `st1.b.row (pos + u)` in `st0.b[0..pos+s)`.
  choose cf hcf using fun u : Fin s => hspan.2 ⟨pos + u.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  let a : Fin (pos + s) → Int := fun j => ∑ u : Fin s, w u * cf u j
  let v : Fin s → Int := fun t => a ⟨pos + t.1, by omega⟩
  let x : _root_.Vector Rat n := ratLinComb Finset.univ (fun u : Fin s => (w u : Rat))
    (fun u : Fin s => Submission.W6.EuclidMath.castRow st1.b ⟨pos + u.1, by omega⟩)
  let x0 : _root_.Vector Rat n := ratLinComb Finset.univ (fun t : Fin s => (v t : Rat))
    (fun t : Fin s => Submission.W6.EuclidMath.castRow st0.b ⟨pos + t.1, by omega⟩)
  -- `gsProjNormSq st0.b pos x = gsProjNormSq st0.b pos x0`!
  have hx_split : x = ratLinComb Finset.univ (fun q : Fin (pos + s) => (a q : Rat))
      (fun q : Fin (pos + s) => Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩) := by
    apply _root_.Vector.ext; intro col hcol
    simp only [x, ratLinComb, _root_.Vector.getElem_ofFn, a]
    calc ∑ u : Fin s, (w u : Rat) * (Submission.W6.EuclidMath.castRow st1.b ⟨pos + u.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)]
        = ∑ u : Fin s, ∑ q : Fin (pos + s), ((w u : Rat) * (cf u q : Rat)) * (Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hc := congrArg (Int.cast (R := Rat)) (hcf u ⟨col, hcol⟩)
          have hcast1 : (Submission.W6.EuclidMath.castRow st1.b ⟨pos + u.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] =
              ∑ q : Fin (pos + s), (cf u q : Rat) * (Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] := by
            unfold Submission.W6.EuclidMath.castRow Submission.W6.EuclidMath.castVec
            change (_root_.Vector.map (fun z : Int => (z : Rat)) (st1.b.row ⟨pos + u.1, by omega⟩))[col] = _
            rw [_root_.Vector.getElem_map]; change ((st1.b.row ⟨pos + u.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] : Rat) = _
            rw [hc, Int.cast_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            change ((cf u q * (st0.b.row ⟨q.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] : Int) : Rat) =
              (cf u q : Rat) * (_root_.Vector.map (fun z : Int => (z : Rat)) (st0.b.row ⟨q.1, by omega⟩))[col]
            rw [_root_.Vector.getElem_map, Int.cast_mul]; rfl
          rw [hcast1, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ q : Fin (pos + s), ((∑ u : Fin s, w u * cf u q : Int) : Rat) *
            (Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Int.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by rw [Int.cast_mul]
  have hx_eq : ∀ j : Fin n, pos ≤ j.1 → Submission.W6.EuclidMath.gsCoord st0.b x j = Submission.W6.EuclidMath.gsCoord st0.b x0 j := by
    intro j hj
    rw [hx_split, gsCoord_ratLinComb, gsCoord_ratLinComb]
    have hlinQ : ∑ q : Fin (pos + s), (a q : Rat) * Submission.W6.EuclidMath.gsCoord st0.b (Submission.W6.EuclidMath.castRow st0.b ⟨q.1, by omega⟩) j =
        ∑ q : Fin (pos + s), (a q : Rat) * Submission.W6.EuclidMath.gsMu st0.b ⟨q.1, by omega⟩ j :=
      Finset.sum_congr rfl fun q _ => by rw [Submission.W6.EuclidMath.gsCoord_castRow hb0.independent]
    have hlinT : ∑ t : Fin s, (v t : Rat) * Submission.W6.EuclidMath.gsCoord st0.b (Submission.W6.EuclidMath.castRow st0.b ⟨pos + t.1, by omega⟩) j =
        ∑ t : Fin s, (v t : Rat) * Submission.W6.EuclidMath.gsMu st0.b ⟨pos + t.1, by omega⟩ j :=
      Finset.sum_congr rfl fun t _ => by rw [Submission.W6.EuclidMath.gsCoord_castRow hb0.independent]
    rw [hlinQ, hlinT]
    have hsub : Finset.univ.filter (fun q : Fin (pos + s) => pos ≤ q.1) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun q hq => ⟨q.1 - pos, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun q1 hq1 q2 hq2 h => Fin.ext (by have h1 := (Finset.mem_filter.mp hq1).2; have h2 := (Finset.mem_filter.mp hq2).2; have := congrArg Fin.val h; dsimp at this; omega))
        (fun t _ => ⟨⟨pos + t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
        (fun q hq => by
          have h1 := (Finset.mem_filter.mp hq).2
          have hfeq : (⟨pos + (q.1 - pos), by omega⟩ : Fin (pos + s)) = q := Fin.ext (by dsimp; omega)
          have hfeqn : (⟨pos + (q.1 - pos), by omega⟩ : Fin n) = ⟨q.1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [v, hfeq, hfeqn])
    · intro q _ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
      rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st0.b q.1 j.1 (by omega) j.isLt (by omega), mul_zero]
  have hp_eq : projectedNormSq st1.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) =
      projectedNormSq st0.b pos (pos + s) (fun u => v ⟨u.1, by omega⟩) := by
    rw [projectedNormSq_eq_gsProjNormSq hb1.independent hs1 hstop w,
      projectedNormSq_eq_gsProjNormSq hb0.independent hs1 hstop v]
    change Submission.W6.EuclidMath.gsProjNormSq st1.b pos x =
      Submission.W6.EuclidMath.gsProjNormSq st0.b pos x0
    rw [gsProjNormSq_eq_of_prefix_rows hb0.independent hb1.independent (by omega) hspan.1 x]
    unfold Submission.W6.EuclidMath.gsProjNormSq
    exact Finset.sum_congr rfl fun j hj => by rw [hx_eq j (Finset.mem_filter.mp hj).2]
  -- Show `projectedNormSq st1.b pos (pos + s) w > 0` via max nonzero coordinate, forcing `v ≠ 0`!
  have hv_nz : ∃ t : Fin s, v t ≠ 0 := by
    by_contra hall; push Not at hall
    have hv0 : projectedNormSq st0.b pos (pos + s) (fun u => v ⟨u.1, by omega⟩) = 0 := by
      rw [projectedNormSq_eq_gsProjNormSq hb0.independent hs1 hstop v]
      have hx0_zero : x0 = (0 : _root_.Vector Rat n) := by
        apply _root_.Vector.ext; intro col hcol
        simp only [x0, ratLinComb, _root_.Vector.getElem_ofFn]
        have hsum0 : ∑ t : Fin s, (v t : Rat) * (Submission.W6.EuclidMath.castRow st0.b ⟨pos + t.1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] = 0 :=
          Finset.sum_eq_zero fun t _ => by rw [hall t, Int.cast_zero, zero_mul]
        rw [hsum0]; change (0 : Rat) = (0 : _root_.Vector Rat n)[col]; simp
      change Submission.W6.EuclidMath.gsProjNormSq st0.b pos x0 = 0
      rw [hx0_zero]; unfold Submission.W6.EuclidMath.gsProjNormSq
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Submission.W6.EuclidMath.gsCoord_zero st0.b j, zero_pow (by decide), zero_mul]
    have hpos_w : 0 < projectedNormSq st1.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) := by
      have hne : (Finset.univ.filter (fun u : Fin s => w u ≠ 0)).Nonempty :=
        ⟨r_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_nz⟩⟩
      let qFin : Fin s := (Finset.univ.filter (fun u : Fin s => w u ≠ 0)).max' hne
      have hq_nz : w qFin ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hq_hi : ∀ u : Fin s, qFin.1 < u.1 → w u = 0 := fun u hu => by
        by_contra hnz
        have hle' : u ≤ qFin := Finset.le_max' (Finset.univ.filter (fun u : Fin s => w u ≠ 0)) u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
        exact Nat.not_lt_of_ge hle' hu
      rw [projectedNormSq_eq_gsProjNormSq hb1.independent hs1 hstop w]
      unfold Submission.W6.EuclidMath.gsProjNormSq
      have hq_mem : (⟨pos + qFin.1, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n => pos ≤ j.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hnn : ∀ j ∈ Finset.univ.filter (fun j : Fin n => pos ≤ j.1),
          0 ≤ (Submission.W6.EuclidMath.gsCoord st1.b x j) ^ 2 * Submission.W6.EuclidMath.gsNormSq st1.b j := fun j _ =>
        mul_nonneg (sq_nonneg _) (Submission.W6.EuclidMath.gsNormSq_pos hb1.independent j).le
      have hle := Finset.single_le_sum hnn hq_mem
      have hcq : Submission.W6.EuclidMath.gsCoord st1.b x ⟨pos + qFin.1, by omega⟩ = (w qFin : Rat) := by
        have hx_c : Submission.W6.EuclidMath.gsCoord st1.b x ⟨pos + qFin.1, by omega⟩ =
            ∑ u : Fin s, (w u : Rat) * Submission.W6.EuclidMath.gsMu st1.b ⟨pos + u.1, by omega⟩ ⟨pos + qFin.1, by omega⟩ := by
          rw [gsCoord_ratLinComb]
          exact Finset.sum_congr rfl fun u _ => by rw [Submission.W6.EuclidMath.gsCoord_castRow hb1.independent]
        rw [hx_c, Finset.sum_eq_single qFin]
        · rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_diag st1.b (pos + qFin.1) (by omega), mul_one]
        · intro u _ hne'
          by_cases hlt : u.1 < qFin.1
          · rw [Submission.W6.EuclidMath.gsMu, Hex.GramSchmidt.Int.coeffs_upper st1.b (pos + u.1) (pos + qFin.1) (by omega) (by omega) (by omega), mul_zero]
          · rw [hq_hi u (by have : u.1 ≠ qFin.1 := fun h => hne' (Fin.ext h); omega), Int.cast_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ qFin) h
      have hterm_pos : 0 < (Submission.W6.EuclidMath.gsCoord st1.b x ⟨pos + qFin.1, by omega⟩) ^ 2 *
          Submission.W6.EuclidMath.gsNormSq st1.b ⟨pos + qFin.1, by omega⟩ := by
        rw [hcq]; exact mul_pos (sq_pos_of_ne_zero (by exact_mod_cast hq_nz)) (Submission.W6.EuclidMath.gsNormSq_pos hb1.independent _)
      exact lt_of_lt_of_le hterm_pos hle
    linarith [hp_eq, hv0, hpos_w]
  rw [hD0, hD1, hp_eq]
  exact hsvp0 hstop v hv_nz

/-- From `W6ApproxSVP st pos s` (`s ≥ 2`), deduce the Cohn–Elkies log inequality for EVERY sub-length `2 ≤ k ≤ s` (`k ≤ 160`)! -/
theorem approxSVP_to_hce {n pos s k : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hstop : pos + s ≤ n) (hk2 : 2 ≤ k) (hks : k ≤ s) (hk160 : k ≤ 160)
    (hsvp : W6ApproxSVP st pos s) :
    let b_sq (j : Nat) : ℝ := if hj : pos + j + 1 ≤ n then
      ((D st ⟨pos + j + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + j, by omega⟩ : Int) : ℝ) else 1
    ((k - 1 : Nat) : ℝ) * Real.log (b_sq 0) - ∑ u ∈ Finset.Ico 1 k, Real.log (b_sq u) ≤
      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) := by
  intro b_sq
  have hD_pos : ∀ r (_hr : r ≤ s), (0 : ℝ) < ((D st ⟨pos + r, by omega⟩ : Int) : ℝ) := fun r hr =>
    by exact_mod_cast (hbdry.determinant ⟨pos + r, by omega⟩).1
  have hb_pos : ∀ j < k, 0 < b_sq j := fun j hj => by
    dsimp only [b_sq]; rw [dite_eq_left (by omega)]
    exact div_pos (hD_pos (j + 1) (by omega)) (hD_pos j (by omega))
  let μ : Nat → Nat → ℝ := fun j i => if hj : pos + j < n then if hi : pos + i < n then
    ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨pos + j, hj⟩ ⟨pos + i, hi⟩ : Rat) : ℝ) else 0 else 0
  let R2 : ℝ := ((gammaBarRatCE160 k : Rat) : ℝ) * (∏ i ∈ Finset.range k, b_sq i) ^ ((1 : ℝ) / (k : ℝ))
  obtain ⟨v0, ⟨r0, hr0, hv0_nz⟩, hv0_le⟩ := exists_short_enum_vector_ce160 (by omega) hk160 (b_sq := b_sq) (μ := μ)
    hb_pos (fun i hi => by dsimp only [μ]; rw [dite_eq_left (by omega), dite_eq_left (by omega), Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one])
    (R2 := R2) le_rfl
  let w : Fin s → Int := fun u => if hu : u.1 < k then v0 u.1 else 0
  have hw_nz : ∃ r : Fin s, w r ≠ 0 := ⟨⟨r0, by omega⟩, by simp [w, hr0, hv0_nz]⟩
  have hR2_pos : 0 < R2 := by
    dsimp only [R2]
    exact mul_pos (gammaBarRatCE160_pos_real (by omega) hk160)
      (Real.rpow_pos_of_pos (Finset.prod_pos fun i hi => hb_pos i (Finset.mem_range.mp hi)) _)
  have hp_eq : (projectedNormSq st.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) : ℝ) =
      ∑ i ∈ Finset.Ico 0 k, b_sq i * ((v0 i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) k, μ l i * (v0 l : ℝ)) ^ 2 := by
    have h1 := enumTruePartial_mul_eq_projectedNormSq (st0 := st) (pos := pos) (s_eff := s)
      hbdry (by omega) hstop hR2_pos (fun u => if hu : u < k then v0 u else 0)
    dsimp only at h1
    change R2 * enumTruePartial b_sq R2 μ (fun u => if hu : u < k then v0 u else 0) 0 s =
      (projectedNormSq st.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) : ℝ) at h1
    rw [← h1]; unfold enumTruePartial enumTrueResidual; rw [Finset.mul_sum]
    have hsub : Finset.Ico 0 k ⊆ Finset.Ico 0 s := fun i hi => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, by have := (Finset.mem_Ico.mp hi).2; omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hik := (Finset.mem_Ico.mp hi).2
      have hsub2 : Finset.Ico (i + 1) k ⊆ Finset.Ico (i + 1) s := fun l hl => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl).1, by have := (Finset.mem_Ico.mp hl).2; omega⟩
      have hsum2 : ∑ l ∈ Finset.Ico (i + 1) s, μ l i * ((if hl : l < k then v0 l else 0 : Int) : ℝ) =
          ∑ l ∈ Finset.Ico (i + 1) k, μ l i * (v0 l : ℝ) := by
        rw [← Finset.sum_subset hsub2]
        · exact Finset.sum_congr rfl fun l hl => by rw [dite_eq_left (Finset.mem_Ico.mp hl).2]
        · intro l hl1 hl2; simp only [Finset.mem_Ico] at hl1 hl2; rw [dite_eq_right (by omega), Int.cast_zero, mul_zero]
      dsimp only
      rw [dite_eq_left hik, hsum2]; dsimp only [b_sq]; rw [dite_eq_left (by omega)]; field_simp [hR2_pos.ne']
    · intro i hi1 hi2
      simp only [Finset.mem_Ico] at hi1 hi2
      have hsum0 : ∑ l ∈ Finset.Ico (i + 1) s, μ l i * ((if hl : l < k then v0 l else 0 : Int) : ℝ) = 0 :=
        Finset.sum_eq_zero fun l hl => by have := (Finset.mem_Ico.mp hl).1; rw [dite_eq_right (by omega), Int.cast_zero, mul_zero]
      dsimp only
      rw [dite_eq_right (by omega), Int.cast_zero, hsum0, add_zero, zero_pow (by decide), mul_zero, mul_zero]
  have hb0_le : b_sq 0 ≤ (1 + (1 : ℝ) / 16384) * R2 := by
    have h1 := hsvp hstop w hw_nz
    have hb0_eq : b_sq 0 = ((D st ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ) := by
      dsimp only [b_sq]; rw [dite_eq_left (by omega)]; simp only [Nat.add_zero]
    rw [hb0_eq]; exact h1.trans (mul_le_mul_of_nonneg_left (hp_eq ▸ hv0_le) (by positivity))
  -- Take `Real.log` and multiply by `k`!
  have hlog_le : Real.log (b_sq 0) ≤ Real.log (1 + (1 : ℝ) / 16384) + Real.log ((gammaBarRatCE160 k : Rat) : ℝ) +
      (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, Real.log (b_sq i) := by
    have h1 := Real.log_le_log (hb_pos 0 (by omega)) hb0_le
    have hprod_pos : 0 < ∏ i ∈ Finset.range k, b_sq i := Finset.prod_pos fun i hi => hb_pos i (Finset.mem_range.mp hi)
    have hce_pos := gammaBarRatCE160_pos_real (by omega) hk160
    rw [Real.log_mul (by positivity) hR2_pos.ne', Real.log_mul hce_pos.ne' (Real.rpow_pos_of_pos hprod_pos _).ne',
      Real.log_rpow hprod_pos, Real.log_prod (fun i hi => (hb_pos i (Finset.mem_range.mp hi)).ne')] at h1
    linarith only [h1]
  have hlog_ce := lnGbCENat160_spec hk2 hk160
  have hlog_14 := log_1p14_le_eps_fp
  have hsplit : ∑ i ∈ Finset.range k, Real.log (b_sq i) = Real.log (b_sq 0) + ∑ u ∈ Finset.Ico 1 k, Real.log (b_sq u) := by
    have hr : Finset.range k = insert 0 (Finset.Ico 1 k) := by ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp)]
  rw [hsplit] at hlog_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left hlog_le hk_pos.le
  have hcancel : (k : ℝ) * ((1 / (k : ℝ)) * (Real.log (b_sq 0) + ∑ u ∈ Finset.Ico 1 k, Real.log (b_sq u))) =
      Real.log (b_sq 0) + ∑ u ∈ Finset.Ico 1 k, Real.log (b_sq u) := by field_simp [hk_pos.ne']
  have hkm1 : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hrhs : (k : ℝ) * ((EPS_FP_NAT : ℝ) / (D24 : ℝ) + (lnGbCENat160 k : ℝ) / (D24 : ℝ)) =
      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) := by
    unfold EPS_FP_Q24; push_cast; ring
  have hcomb : (k : ℝ) * (Real.log (1 + (1 : ℝ) / 16384) + Real.log ((gammaBarRatCE160 k : Rat) : ℝ)) ≤
      (k : ℝ) * ((EPS_FP_NAT : ℝ) / (D24 : ℝ) + (lnGbCENat160 k : ℝ) / (D24 : ℝ)) :=
    mul_le_mul_of_nonneg_left (add_le_add hlog_14 hlog_ce) hk_pos.le
  rw [mul_add, mul_add, hcancel] at hmul
  rw [hkm1, ← hrhs]; linarith only [hmul, hcomb]

/-- From `W6ApproxSVP st pos s` (`s ≥ 2`) + `PrefixSizeReduced st.b (pos + 2)`, deduce `log b_0^{*2} - log b_1^{*2} ≤ LN_LOVASZ_Q24 / D24`! -/
theorem approxSVP_to_hlovasz {n pos s : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hs2 : 2 ≤ s) (hstop : pos + s ≤ n)
    (hred : PrefixSizeReduced st.b (pos + 2))
    (hsvp : W6ApproxSVP st pos s) :
    Real.log (((D st ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) -
    Real.log (((D st ⟨pos + 2, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + 1, by omega⟩ : Int) : ℝ)) ≤
      (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := by
  let b0 : ℝ := ((D st ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)
  let b1 : ℝ := ((D st ⟨pos + 2, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + 1, by omega⟩ : Int) : ℝ)
  have hb0_pos : 0 < b0 := div_pos (by exact_mod_cast (hbdry.determinant ⟨pos + 1, by omega⟩).1) (by exact_mod_cast (hbdry.determinant ⟨pos, by omega⟩).1)
  have hb1_pos : 0 < b1 := div_pos (by exact_mod_cast (hbdry.determinant ⟨pos + 2, by omega⟩).1) (by exact_mod_cast (hbdry.determinant ⟨pos + 1, by omega⟩).1)
  let w : Fin s → Int := fun u => if u.1 = 1 then 1 else 0
  have hw_nz : ∃ r : Fin s, w r ≠ 0 := ⟨⟨1, by omega⟩, by simp [w]⟩
  have h1 := hsvp hstop w hw_nz
  let μ10 : ℝ := ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨pos + 1, by omega⟩ ⟨pos, by omega⟩ : Rat) : ℝ)
  have hμ_sq : μ10 ^ 2 ≤ 1 / 4 := by
    have h4 : (4 : Rat) * (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨pos + 1, by omega⟩ ⟨pos, by omega⟩) ^ 2 ≤ 1 := by
      have h := hred (pos + 1) pos (by omega) (by omega) (by omega)
      simpa only [sq, mul_assoc] using h
    have h4R : (4 : ℝ) * μ10 ^ 2 ≤ 1 := by dsimp only [μ10]; exact_mod_cast h4
    linarith only [h4R]
  have hp_eq : (projectedNormSq st.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) : ℝ) = μ10 ^ 2 * b0 + b1 := by
    have hmul := enumTruePartial_mul_eq_projectedNormSq (st0 := st) (pos := pos) (s_eff := s)
      hbdry (by omega) hstop (by norm_num : (0 : ℝ) < 1) (fun u => if u = 1 then 1 else 0)
    dsimp only at hmul
    rw [one_mul] at hmul
    change enumTruePartial _ 1 _ (fun u => if u = 1 then 1 else 0) 0 s =
      (projectedNormSq st.b pos (pos + s) (fun u => w ⟨u.1, by omega⟩) : ℝ) at hmul
    rw [← hmul]; unfold enumTruePartial enumTrueResidual
    have hsub : ({0, 1} : Finset Nat) ⊆ Finset.Ico 0 s := fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rw [Finset.mem_Ico]; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide : (0 : Nat) ≠ 1)]
      dsimp only
      have hs0 : ∑ l ∈ Finset.Ico 1 s, (if hl : pos + l < n then if hi : pos + 0 < n then
            ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨pos + l, hl⟩ ⟨pos + 0, hi⟩ : Rat) : ℝ) else 0 else 0) *
            (((if l = 1 then (1 : Int) else 0 : Int)) : ℝ) = μ10 := by
        rw [Finset.sum_eq_single 1]
        · simp [μ10, show pos + 1 < n by omega, show pos < n by omega]
        · intro l _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hs2⟩) h
      have hs1 : ∑ l ∈ Finset.Ico 2 s, (if hl : pos + l < n then if hi : pos + 1 < n then
            ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨pos + l, hl⟩ ⟨pos + 1, hi⟩ : Rat) : ℝ) else 0 else 0) *
            (((if l = 1 then (1 : Int) else 0 : Int)) : ℝ) = 0 :=
        Finset.sum_eq_zero fun l hl => by have := (Finset.mem_Ico.mp hl).1; simp [show l ≠ 1 by omega]
      rw [hs0, hs1]
      simp only [show ¬(0 : Nat) = 1 by decide, ↓reduceIte, Int.cast_zero, Int.cast_one, zero_add, add_zero,
        div_one, show pos + 0 + 1 ≤ n by omega, show pos + 1 + 1 ≤ n by omega, ↓reduceDIte]
      dsimp only [b0, b1]; ring
    · intro i hi1 hi2
      simp only [Finset.mem_Ico] at hi1; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi2
      dsimp only
      have hsum0 : ∑ l ∈ Finset.Ico (i + 1) s, (if hl : pos + l < n then if hi' : pos + i < n then
            ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨pos + l, hl⟩ ⟨pos + i, hi'⟩ : Rat) : ℝ) else 0 else 0) *
            (((if l = 1 then (1 : Int) else 0 : Int)) : ℝ) = 0 :=
        Finset.sum_eq_zero fun l hl => by have := (Finset.mem_Ico.mp hl).1; simp [show l ≠ 1 by omega]
      rw [ite_eq_right hi2.2, Int.cast_zero, hsum0, add_zero, zero_pow (by decide), mul_zero]
  rw [hp_eq] at h1
  have hratio : b0 / b1 ≤ (1 + (1 : ℝ) / 16384) / (1 - (1 + (1 : ℝ) / 16384) / 4) := by
    have hden_pos : (0 : ℝ) < 1 - (1 + (1 : ℝ) / 16384) / 4 := by norm_num
    rw [div_le_div_iff₀ hb1_pos hden_pos]
    have h2 : b0 ≤ (1 + (1 : ℝ) / 16384) * ((1 / 4 : ℝ) * b0 + b1) :=
      h1.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hμ_sq hb0_pos.le) le_rfl) (by positivity))
    linarith only [h2]
  rw [← Real.log_div hb0_pos.ne' hb1_pos.ne']
  exact (Real.log_le_log (div_pos hb0_pos hb1_pos) hratio).trans (by
    have hnum : (1 - (1 + (1 : ℝ) / 16384) / 4) = 3 / 4 - 1 / 65536 := by norm_num
    rw [hnum]; unfold LN_LOVASZ_Q24
    simpa only [Int.cast_natCast] using log_lovasz_hkz_le)

/-- Convert `δ = 99/100` `LLLBounds.Lovasz st ⟨r, _⟩` + `PrefixSizeReduced` into `b_{r-1}^{*2} ≤ (50/37) * b_r^{*2}` AND `log` bound! -/
theorem lovasz_to_50_37_and_log {n r : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hr1 : 1 ≤ r) (hrn : r < n)
    (hred : PrefixSizeReduced st.b (r + 1))
    (hlov : LLLBounds.Lovasz st ⟨r, hrn⟩ hr1) :
    let bm : ℝ := ((D st ⟨r, by omega⟩ : Int) : ℝ) / ((D st ⟨r - 1, by omega⟩ : Int) : ℝ)
    let br : ℝ := ((D st ⟨r + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨r, by omega⟩ : Int) : ℝ)
    bm ≤ ((50 : ℝ) / 37) * br ∧ Real.log bm - Real.log br ≤ (LN_LLL_NAT : ℝ) / (D24 : ℝ) := by
  intro bm br
  have hDm_pos : (0 : ℝ) < ((D st ⟨r - 1, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hbdry.determinant ⟨r - 1, by omega⟩).1
  have hDr_pos : (0 : ℝ) < ((D st ⟨r, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hbdry.determinant ⟨r, by omega⟩).1
  have hDp_pos : (0 : ℝ) < ((D st ⟨r + 1, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hbdry.determinant ⟨r + 1, by omega⟩).1
  have hbm_pos : 0 < bm := div_pos hDr_pos hDm_pos
  have hbr_pos : 0 < br := div_pos hDp_pos hDr_pos
  have hnu : ((Nu st ⟨r, hrn⟩ ⟨r - 1, by omega⟩ : Int) : ℝ) =
      ((D st ⟨r, by omega⟩ : Int) : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨r, hrn⟩ ⟨r - 1, by omega⟩ : Rat) : ℝ) := by
    have h := HexLLLTheory.lllState_ν_eq_coeffs st hbdry.valid r (r - 1) hrn (by omega) (by omega)
    have hR := congrArg (Rat.cast (K := ℝ)) h
    simpa only [D, Nu, Hex.GramSchmidt.entry, Hex.Matrix.row, _root_.Vector.get_eq_getElem, Fin.getElem_fin, show r - 1 + 1 = r by omega, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, Int.cast_natCast] using hR
  have hmu4 : (4 : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨r, hrn⟩ ⟨r - 1, by omega⟩ : Rat) : ℝ) ^ 2 ≤ 1 := by
    have h := hred r (r - 1) (by omega) hrn (by omega)
    have h' : (4 : Rat) * (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨r, hrn⟩ ⟨r - 1, by omega⟩) ^ 2 ≤ 1 := by
      simpa only [sq, mul_assoc] using h
    exact_mod_cast h'
  have hlovR : (99 : ℝ) * ((D st ⟨r, by omega⟩ : Int) : ℝ) ^ 2 ≤
      100 * (((D st ⟨r + 1, by omega⟩ : Int) : ℝ) * ((D st ⟨r - 1, by omega⟩ : Int) : ℝ) +
        ((Nu st ⟨r, hrn⟩ ⟨r - 1, by omega⟩ : Int) : ℝ) ^ 2) := by
    have h : (99 : Int) * (D st ⟨r, by omega⟩) ^ 2 ≤
        100 * (D st ⟨r + 1, by omega⟩ * D st ⟨r - 1, by omega⟩ + Nu st ⟨r, hrn⟩ ⟨r - 1, by omega⟩ ^ 2) := hlov
    exact_mod_cast h
  have h50 : bm ≤ ((50 : ℝ) / 37) * br := by
    rw [hnu, mul_pow] at hlovR
    have h74 : (74 : ℝ) * ((D st ⟨r, by omega⟩ : Int) : ℝ) ^ 2 ≤
        100 * (((D st ⟨r + 1, by omega⟩ : Int) : ℝ) * ((D st ⟨r - 1, by omega⟩ : Int) : ℝ)) := by
      have hsq_nn : (0 : ℝ) ≤ ((D st ⟨r, by omega⟩ : Int) : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hlovR, hmu4, hsq_nn]
    have hdiv := div_le_div_of_nonneg_right h74 (mul_pos hDm_pos hDr_pos).le
    have hL : (74 : ℝ) * ((D st ⟨r, by omega⟩ : Int) : ℝ) ^ 2 / (((D st ⟨r - 1, by omega⟩ : Int) : ℝ) * ((D st ⟨r, by omega⟩ : Int) : ℝ)) =
        74 * bm := by dsimp only [bm]; field_simp [hDm_pos.ne', hDr_pos.ne']
    have hR : (100 : ℝ) * (((D st ⟨r + 1, by omega⟩ : Int) : ℝ) * ((D st ⟨r - 1, by omega⟩ : Int) : ℝ)) /
        (((D st ⟨r - 1, by omega⟩ : Int) : ℝ) * ((D st ⟨r, by omega⟩ : Int) : ℝ)) = 100 * br := by
      dsimp only [br]; field_simp [hDm_pos.ne', hDr_pos.ne']
    rw [hL, hR] at hdiv; linarith only [hdiv]
  refine ⟨h50, ?_⟩
  rw [← Real.log_div hbm_pos.ne' hbr_pos.ne']
  exact (Real.log_le_log (div_pos hbm_pos hbr_pos) ((div_le_iff₀ hbr_pos).mpr h50)).trans log_lll_50_37_le

/-- Convert `δ = 3/4` Lovász pass + `PrefixSizeReduced` into `log b_{r-1}^{*2} - log b_r^{*2} ≤ LN_BDRY34_NAT / D24`! -/
theorem lovasz34_to_log {n r : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hr1 : 1 ≤ r) (hrn : r < n)
    (hred : PrefixSizeReduced st.b (r + 1))
    (hlov34 : ¬ (4 * (D st ⟨r + 1, by omega⟩ * D st ⟨r - 1, by omega⟩ + Nu st ⟨r, hrn⟩ ⟨r - 1, by omega⟩ ^ 2) <
      3 * (D st ⟨r, by omega⟩) ^ 2)) :
    Real.log (((D st ⟨r, by omega⟩ : Int) : ℝ) / ((D st ⟨r - 1, by omega⟩ : Int) : ℝ)) -
    Real.log (((D st ⟨r + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨r, by omega⟩ : Int) : ℝ)) ≤
      (LN_BDRY34_NAT : ℝ) / (D24 : ℝ) := by
  let bm : ℝ := ((D st ⟨r, by omega⟩ : Int) : ℝ) / ((D st ⟨r - 1, by omega⟩ : Int) : ℝ)
  let br : ℝ := ((D st ⟨r + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨r, by omega⟩ : Int) : ℝ)
  have hDm_pos : (0 : ℝ) < ((D st ⟨r - 1, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hbdry.determinant ⟨r - 1, by omega⟩).1
  have hDr_pos : (0 : ℝ) < ((D st ⟨r, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hbdry.determinant ⟨r, by omega⟩).1
  have hDp_pos : (0 : ℝ) < ((D st ⟨r + 1, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hbdry.determinant ⟨r + 1, by omega⟩).1
  have hbm_pos : 0 < bm := div_pos hDr_pos hDm_pos
  have hbr_pos : 0 < br := div_pos hDp_pos hDr_pos
  have hnu : ((Nu st ⟨r, hrn⟩ ⟨r - 1, by omega⟩ : Int) : ℝ) =
      ((D st ⟨r, by omega⟩ : Int) : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨r, hrn⟩ ⟨r - 1, by omega⟩ : Rat) : ℝ) := by
    have h := HexLLLTheory.lllState_ν_eq_coeffs st hbdry.valid r (r - 1) hrn (by omega) (by omega)
    have hR := congrArg (Rat.cast (K := ℝ)) h
    simpa only [D, Nu, Hex.GramSchmidt.entry, Hex.Matrix.row, _root_.Vector.get_eq_getElem, Fin.getElem_fin, show r - 1 + 1 = r by omega, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, Int.cast_natCast] using hR
  have hmu4 : (4 : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨r, hrn⟩ ⟨r - 1, by omega⟩ : Rat) : ℝ) ^ 2 ≤ 1 := by
    have h := hred r (r - 1) (by omega) hrn (by omega)
    have h' : (4 : Rat) * (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨r, hrn⟩ ⟨r - 1, by omega⟩) ^ 2 ≤ 1 := by
      simpa only [sq, mul_assoc] using h
    exact_mod_cast h'
  have hlovR : (3 : ℝ) * ((D st ⟨r, by omega⟩ : Int) : ℝ) ^ 2 ≤
      4 * (((D st ⟨r + 1, by omega⟩ : Int) : ℝ) * ((D st ⟨r - 1, by omega⟩ : Int) : ℝ) +
        ((Nu st ⟨r, hrn⟩ ⟨r - 1, by omega⟩ : Int) : ℝ) ^ 2) := by
    have h : (3 : Int) * (D st ⟨r, by omega⟩) ^ 2 ≤
        4 * (D st ⟨r + 1, by omega⟩ * D st ⟨r - 1, by omega⟩ + Nu st ⟨r, hrn⟩ ⟨r - 1, by omega⟩ ^ 2) := by omega
    exact_mod_cast h
  have h2 : bm ≤ 2 * br := by
    rw [hnu, mul_pow] at hlovR
    have h1 : (2 : ℝ) * ((D st ⟨r, by omega⟩ : Int) : ℝ) ^ 2 ≤
        4 * (((D st ⟨r + 1, by omega⟩ : Int) : ℝ) * ((D st ⟨r - 1, by omega⟩ : Int) : ℝ)) := by
      have hsq_nn : (0 : ℝ) ≤ ((D st ⟨r, by omega⟩ : Int) : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hlovR, hmu4, hsq_nn]
    have hdiv := div_le_div_of_nonneg_right h1 (mul_pos hDm_pos hDr_pos).le
    have hL : (2 : ℝ) * ((D st ⟨r, by omega⟩ : Int) : ℝ) ^ 2 / (((D st ⟨r - 1, by omega⟩ : Int) : ℝ) * ((D st ⟨r, by omega⟩ : Int) : ℝ)) =
        2 * bm := by dsimp only [bm]; field_simp [hDm_pos.ne', hDr_pos.ne']
    have hR : (4 : ℝ) * (((D st ⟨r + 1, by omega⟩ : Int) : ℝ) * ((D st ⟨r - 1, by omega⟩ : Int) : ℝ)) /
        (((D st ⟨r - 1, by omega⟩ : Int) : ℝ) * ((D st ⟨r, by omega⟩ : Int) : ℝ)) = 4 * br := by
      dsimp only [br]; field_simp [hDm_pos.ne', hDr_pos.ne']
    rw [hL, hR] at hdiv; linarith only [hdiv]
  rw [← Real.log_div hbm_pos.ne' hbr_pos.ne']
  exact (Real.log_le_log (div_pos hbm_pos hbr_pos) ((div_le_iff₀ hbr_pos).mpr h2)).trans PolyTop34.ln_two_le_bdry34

/-- After `w6_local_lll_span_at` on `[pos, pos + s)` (`s ≥ 2`), the initial potential `g(r)` satisfies
`g(r) ≤ ((r * (s - r) * LN_LLL_NAT + 1) / 2) / D24` for all `r ≤ s`! -/
theorem lll_to_gsInitUQ24 {n pos s : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hs2 : 2 ≤ s) (hstop : pos + s ≤ n)
    (hlll : ∀ i (_hi : i < s - 1),
      Real.log (((D st ⟨pos + i + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + i, by omega⟩ : Int) : ℝ)) -
      Real.log (((D st ⟨pos + i + 2, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + i + 1, by omega⟩ : Int) : ℝ)) ≤
        (LN_LLL_NAT : ℝ) / (D24 : ℝ)) :
    ∀ r (_hr : r ≤ s),
      Real.log (((D st ⟨pos + r, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) -
        ((r : ℝ) / (s : ℝ)) * Real.log (((D st ⟨pos + s, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) ≤
      ((((List.range (s + 1)).map fun r' => (r' * (s - r') * LN_LLL_NAT + 1) / 2).getD r 0 : Nat) : ℝ) / (D24 : ℝ) := by
  have hD_pos : ∀ q (_hq : q ≤ s), (0 : ℝ) < ((D st ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq =>
    by exact_mod_cast (hbdry.determinant ⟨pos + q, by omega⟩).1
  have hD0 : (0 : ℝ) < ((D st ⟨pos, by omega⟩ : Int) : ℝ) := by
    simpa only [Nat.add_zero] using hD_pos 0 (Nat.zero_le _)
  let z (i : Nat) : ℝ := if hi : i < s then
    Real.log (((D st ⟨pos + i + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + i, by omega⟩ : Int) : ℝ)) else 0
  have htel : ∀ r (_hr : r ≤ s), ∑ i ∈ Finset.range r, z i =
      Real.log (((D st ⟨pos + r, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) := fun r hr => by
    induction r with
    | zero => simp
    | succ r' ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      dsimp only [z]; rw [dite_eq_left (by omega)]
      have hD_next : (0 : ℝ) < ((D st ⟨pos + r' + 1, by omega⟩ : Int) : ℝ) := by
        simpa only [Nat.add_assoc] using hD_pos (r' + 1) (by omega)
      rw [← Real.log_mul (div_pos (hD_pos r' (by omega)) hD0).ne'
        (div_pos hD_next (hD_pos r' (by omega))).ne']
      congr 1
      have hfin : (⟨pos + r' + 1, by omega⟩ : Fin (n + 1)) = ⟨pos + (r' + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, mul_comm, div_mul_div_cancel₀ (hD_pos r' (by omega)).ne']
  have hpair : ∀ a b, a ≤ b → b < s → z a - z b ≤ ((b - a : Nat) : ℝ) * ((LN_LLL_NAT : ℝ) / (D24 : ℝ)) := by
    intro a b hab hbs
    generalize hd : b - a = d
    induction d generalizing b with
    | zero =>
      have hab' : a = b := by omega
      subst hab'; simp
    | succ d' ih =>
      have h1 := ih (b - 1) (by omega) (by omega) (by omega)
      have h2 := hlll (b - 1) (by omega)
      have hz1 : z (b - 1) - z b ≤ (LN_LLL_NAT : ℝ) / (D24 : ℝ) := by
        dsimp only [z]; rw [dite_eq_left (by omega), dite_eq_left hbs]
        simpa only [show pos + (b - 1) + 1 = pos + b by omega, show pos + (b - 1) + 2 = pos + b + 1 by omega] using h2
      have hcast : ((d' + 1 : Nat) : ℝ) = (d' : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith only [h1, hz1]
  intro r hr
  have hget : (((List.range (s + 1)).map fun r' => (r' * (s - r') * LN_LLL_NAT + 1) / 2).getD r 0) =
      (r * (s - r) * LN_LLL_NAT + 1) / 2 := by
    have hlt : r < ((List.range (s + 1)).map fun r' => (r' * (s - r') * LN_LLL_NAT + 1) / 2).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range]
  rw [hget, ← htel r hr, ← htel s le_rfl]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : ∑ i ∈ Finset.range s, z i = (∑ a ∈ Finset.range r, z a) + (∑ b ∈ Finset.Ico r s, z b) := by
    have h1 : Finset.range s = Finset.range r ∪ Finset.Ico r s := by ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
  have hdiff_eq : (s : ℝ) * ((∑ a ∈ Finset.range r, z a) - ((r : ℝ) / (s : ℝ)) * (∑ i ∈ Finset.range s, z i)) =
      ∑ a ∈ Finset.range r, ∑ b ∈ Finset.Ico r s, (z a - z b) := by
    rw [hsplit]
    have h1 : ∑ a ∈ Finset.range r, ∑ b ∈ Finset.Ico r s, (z a - z b) =
        ((s - r : Nat) : ℝ) * (∑ a ∈ Finset.range r, z a) - (r : ℝ) * (∑ b ∈ Finset.Ico r s, z b) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    rw [h1, Nat.cast_sub hr]; field_simp [hs_pos.ne']; ring
  have hsum_bd : ∑ a ∈ Finset.range r, ∑ b ∈ Finset.Ico r s, (z a - z b) ≤
      ((r * (s - r) * s : Nat) : ℝ) / 2 * ((LN_LLL_NAT : ℝ) / (D24 : ℝ)) := by
    have h1 : ∑ a ∈ Finset.range r, ∑ b ∈ Finset.Ico r s, (z a - z b) ≤
        ∑ a ∈ Finset.range r, ∑ b ∈ Finset.Ico r s, ((b - a : Nat) : ℝ) * ((LN_LLL_NAT : ℝ) / (D24 : ℝ)) :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
        hpair a b (by have := Finset.mem_range.mp ha; have := (Finset.mem_Ico.mp hb).1; omega) (Finset.mem_Ico.mp hb).2
    refine h1.trans_eq ?_
    have h2 : ∑ a ∈ Finset.range r, ∑ b ∈ Finset.Ico r s, ((b - a : Nat) : ℝ) = ((r * (s - r) * s : Nat) : ℝ) / 2 := by
      have hba : ∀ a ∈ Finset.range r, ∀ b ∈ Finset.Ico r s, ((b - a : Nat) : ℝ) = (b : ℝ) - (a : ℝ) := fun a ha b hb =>
        Nat.cast_sub (by have := Finset.mem_range.mp ha; have := (Finset.mem_Ico.mp hb).1; omega)
      have heq : ∑ a ∈ Finset.range r, ∑ b ∈ Finset.Ico r s, ((b - a : Nat) : ℝ) =
          (r : ℝ) * (∑ b ∈ Finset.Ico r s, (b : ℝ)) - ((s - r : Nat) : ℝ) * (∑ a ∈ Finset.range r, (a : ℝ)) := by
        calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.Ico r s, ((b - a : Nat) : ℝ)
            = ∑ a ∈ Finset.range r, ∑ b ∈ Finset.Ico r s, ((b : ℝ) - (a : ℝ)) :=
              Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hba a ha b hb
          _ = _ := by
              simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Finset.card_range, nsmul_eq_mul]
              rw [← Finset.mul_sum]
      have hsum_nat : ∀ m : Nat, 2 * ∑ i ∈ Finset.range m, i = m * (m - 1) := fun m => by
        induction m with
        | zero => simp
        | succ m' ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          cases m' with | zero => simp | succ m'' => simp; ring
      have hsum_R : ∀ m : Nat, ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := fun m => by
        have h := congrArg (Nat.cast (R := ℝ)) (hsum_nat m)
        rw [Nat.cast_mul, Nat.cast_sum] at h
        cases m with | zero => simp | succ m' => simp only [Nat.add_sub_cancel] at h; push_cast at h ⊢; linarith only [h]
      have hIco_R : ∑ b ∈ Finset.Ico r s, (b : ℝ) = (∑ i ∈ Finset.range s, (i : ℝ)) - (∑ i ∈ Finset.range r, (i : ℝ)) := by
        have h1' : Finset.range s = Finset.range r ∪ Finset.Ico r s := by ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [h1', Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]; ring
      rw [heq, hIco_R, hsum_R s, hsum_R r, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr]; ring
    simp only [← Finset.sum_mul, h2]
  have hdiv := (le_div_iff₀' hs_pos).mpr (hdiff_eq ▸ hsum_bd)
  have hhalf : ((r * (s - r) * s : Nat) : ℝ) / 2 * ((LN_LLL_NAT : ℝ) / (D24 : ℝ)) / (s : ℝ) =
      (((r * (s - r) * LN_LLL_NAT : Nat) : ℝ) / 2) / (D24 : ℝ) := by
    push_cast; field_simp [hs_pos.ne']
  rw [hhalf] at hdiv
  refine hdiv.trans (div_le_div_of_nonneg_right ?_ (by unfold D24; positivity))
  have hnat : r * (s - r) * LN_LLL_NAT ≤ 2 * ((r * (s - r) * LN_LLL_NAT + 1) / 2) := by omega
  have hR : ((r * (s - r) * LN_LLL_NAT : Nat) : ℝ) ≤ 2 * (((r * (s - r) * LN_LLL_NAT + 1) / 2 : Nat) : ℝ) := by exact_mod_cast hnat
  linarith only [hR]

/-! ## Section 1: `W6ChildSpec`, `w6_sb_prologue_at` (`6234..6249`), `w6_sb_lll_and_dispatch_at` (`6250..6281`) -/

/-- Abstract recursive specification for `fn_solve_block` (`LBL_fn_solve_block = 6234`) with `isTop = false`,
stack depth `sp`, and block sizes `2 ≤ s_c ≤ maxS`! -/
structure W6ChildSpec (cfg : W6Config) (maxDim S a b p k n sp maxS : Nat) (cBound : Nat → Nat) : Prop where
  call : ∀ (pos_c s_c : Nat) (hs2 : 2 ≤ s_c) (hsMax : s_c ≤ maxS) (hstop : pos_c + s_c ≤ n)
      (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word),
      s.pc = pcAt LBL_fn_solve_block →
      s.getReg .x1 = retPC → retPC &&& ~~~1#64 = retPC →
      s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF) →
      s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b) →
      s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n →
      s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n →
      s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp →
      s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos_c →
      s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_S) = BitVec.ofNat 64 s_c →
      s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_IS_TOP) = 0#64 →
      Realizes s (w6Heap p k a b) vals →
      Controller64.NativeView (project vals) st0 →
      TargetBounds.Boundary st0 →
      CellLovasz64.Constants vals →
      PrefixSizeReduced st0.b pos_c →
      W6CEValid s (w6Heap p k a b) maxS →
      ∃ t stp cy valsOut stOut,
        let heap := w6Heap p k a b
        Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
        t.pc = retPC ∧
        t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        t.getReg .x29 = BitVec.ofNat 64 heap ∧
        t.getReg .x30 = s.getReg .x30 ∧
        Realizes t heap valsOut ∧
        Controller64.NativeView (project valsOut) stOut ∧
        TargetBounds.Boundary stOut ∧
        CellLovasz64.Constants valsOut ∧
        PrefixSizeReduced stOut.b (pos_c + 2) ∧
        (∀ bound (hb1 : pos_c + s_c ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos_c (bound - pos_c)) ∧
        Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
        (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
        (∀ j : Fin (n + 1), (j.1 ≤ pos_c ∨ pos_c + s_c ≤ j.1) → D stOut j = D st0 j) ∧
        W6ApproxSVP stOut pos_c s_c ∧
        t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
        (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
        (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
          (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
           (W6_STACK_OFF ≤ off ∧ off < W6_STACK_OFF + sp * W6_FRAME_WORDS * 8) ∨
           (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
          t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
        stp ≤ cBound s_c ∧ cy ≤ cBound s_c

/-- Helper: frame preservation predicate for everything outside frame `sp` (`< sp` frames, outer ctrl, CE table). -/
def W6FramePreserved (heap sp : Nat) (s t : State) : Prop :=
  (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
  (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
    (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
     (W6_STACK_OFF ≤ off ∧ off < W6_STACK_OFF + sp * W6_FRAME_WORDS * 8) ∨
     (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
    t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off))

theorem W6FramePreserved.trans {heap sp : Nat} {s u t : State}
    (h1 : W6FramePreserved heap sp s u) (h2 : W6FramePreserved heap sp u t) :
    W6FramePreserved heap sp s t :=
  ⟨fun sl hsl => (h2.1 sl hsl).trans (h1.1 sl hsl), fun off ha hb hc => (h2.2 off ha hb hc).trans (h1.2 off ha hb hc)⟩

/-- Helper: `W6FramePreserved` preserves `W6CEValid`! -/
theorem W6FramePreserved.ceValid {heap sp beta : Nat} {s t : State}
    (h : W6FramePreserved heap sp s t) (hbeta : beta ≤ 180) (hce : W6CEValid s heap beta) :
    W6CEValid t heap beta := by
  intro r hr1 hr2
  have h1 : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have := w6_extra_bytes_val; have : W6_CE_OFF = 9480 := rfl; omega
  have h2 : (W6_CE_OFF + r * 8) % 8 = 0 := by have : W6_CE_OFF = 9480 := rfl; omega
  have h3 : W6_CE_OFF ≤ W6_CE_OFF + r * 8 ∧ W6_CE_OFF + r * 8 < W6_B_OFF := by
    have : W6_CE_OFF = 9480 := rfl; have : W6_B_OFF = 10928 := rfl; omega
  exact (h.2 _ h1 h2 (Or.inr (Or.inr h3))).trans (hce r hr1 hr2)

/-- `fn_solve_block` Prologue (`6234..6249`): pushes frame `(pos, s_len, isTop, retPC)` into `frame[sp]`,
increments `CTRL_SP := sp + 1`, and for `2 ≤ s_len ≤ 155` reaches `pcAt 6250` (`sb_local_lll`) in `19` cycles! -/
theorem w6_sb_prologue_at {maxDim S a b p k pos s_len sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hs2 : 2 ≤ s_len) (hs155 : s_len ≤ 168) (hsp5 : sp ≤ 5) (isTop : Bool)
    (s : State) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_solve_block)
    (hx1 : s.getReg .x1 = retPC)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hpos_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hs_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_S) = BitVec.ofNat 64 s_len)
    (htop_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_IS_TOP) = if isTop then 1#64 else 0#64) :
    let heap := w6Heap p k a b
    ∃ t,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t 16 16 ∧
      t.pc = pcAt 6250 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      W6OnlyWrites heap s t (fun off => off = CTRL_SP * 8 ∨
        (W6_STACK_OFF + sp * W6_FRAME_WORDS * 8 ≤ off ∧ off < W6_STACK_OFF + (sp + 1) * W6_FRAME_WORDS * 8)) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp + 1) ∧
      t.getMem (w6StackAddr heap sp 0) = BitVec.ofNat 64 pos ∧
      t.getMem (w6StackAddr heap sp 1) = BitVec.ofNat 64 s_len ∧
      t.getMem (w6StackAddr heap sp 2) = (if isTop then 1#64 else 0#64) ∧
      t.getMem (w6StackAddr heap sp 8) = retPC := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  let PW (off : Nat) : Prop := off = CTRL_SP * 8 ∨
    (W6_STACK_OFF + sp * W6_FRAME_WORDS * 8 ≤ off ∧ off < W6_STACK_OFF + (sp + 1) * W6_FRAME_WORDS * 8)
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + (sp * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + (sp * W6_FRAME_WORDS + f) * 8) % 8 = 0 ∧ PW (W6_STACK_OFF + (sp * W6_FRAME_WORDS + f) * 8) := fun f hf => by
    have h1 := ca_stack_off_ok (sp1 := sp) (field := f) (by omega) hf
    refine ⟨h1.1, h1.2, Or.inr ?_⟩
    dsimp only [W6_FRAME_WORDS]; omega
  have hne_c_st : ∀ c < 64, ∀ f < 16, w6CtrlAddr heap c ≠ w6StackAddr heap sp f := fun c hc f hf => by
    rw [w6CtrlAddr_eq]; unfold w6StackAddr
    exact ExecCell.w6Addr_ne_of_off_ne (by have := w6_extra_bytes_val; omega) (hfr_ok f hf).1
      (by have : W6_STACK_OFF = 512 := rfl; omega) hsp_lt
  have hne_st : ∀ f1 f2, f1 < 16 → f2 < 16 → f1 ≠ f2 → w6StackAddr heap sp f1 ≠ w6StackAddr heap sp f2 := fun f1 f2 h1 h2 hne => by
    unfold w6StackAddr; exact ExecCell.w6Addr_ne_of_off_ne (hfr_ok f1 h1).1 (hfr_ok f2 h2).1 (by omega) hsp_lt
  -- `6234`: LD x2, CTRL_SP; `6235..6238`: `cb_push_frame` → `x4 = frame[sp]`
  have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (w6_code_solveBlock_p0_at cfg 6234 0 rfl (by decide) _ rfl) s hpc
    (addr := w6CtrlAddr heap CTRL_SP) (val := BitVec.ofNat 64 sp)
    (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_SP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_SP * 8) (by decide) (by decide)) hsp_m
  let u1 := (s.setReg .x2 (BitVec.ofNat 64 sp)).setPC (pcAt 6235)
  have c1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6235)
    cb_push_frame (by decide) (w6_code_slice_solveBlock_p0 cfg 1 4 (by decide) _ cb_push_frame_eq) (by decide) u1 rfl
  obtain ⟨u2, hu2_def⟩ : ∃ u2 : State, u2 = (AluFast.execAluList u1 cb_push_frame).setPC (pcAt 6239) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u1 cb_push_frame).setPC (pcAt 6239)) _ _ at c1; rw [← hu2_def] at c1
  have hu2_mem : u2.mem = s.mem := by rw [hu2_def, mem_setPC, AluFast.mem_execAluList]; simp only [u1, mem_setPC, mem_setReg_eq]
  have hu2_4 : u2.getReg .x4 = w6StackAddr heap sp 0 := by
    rw [hu2_def]; simp only [cb_push_frame, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
      AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 7).toNat = 7 from rfl]
    simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]
    exact ca_frame_base_eq heap sp (by omega)
  have hu2_keep : ∀ r, r = .x1 ∨ r = .x2 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)]
  have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    rw [hu2_keep .x28 (by simp)]; simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; rfl
  -- `6239..6240`: pos
  have c2 := w6_step_ld (regions := regs) (by decide) .x5 .x28 _
    (w6_code_solveBlock_p0_at cfg 6239 5 rfl (by decide) _ rfl) u2 (by rw [hu2_def, pc_setPC])
    (addr := w6CtrlAddr heap CTRL_CUR_POS) (val := BitVec.ofNat 64 pos)
    (by rw [hu2_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide)) ((enum_getMem_of_mem_eq hu2_mem _).trans hpos_m)
  let u3 := (u2.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6240)
  have c3 := w6_step_sd (regions := regs) (by decide) .x4 .x5 _
    (w6_code_solveBlock_p0_at cfg 6240 6 rfl (by decide) _ rfl) u3 rfl
    (addr := w6StackAddr heap sp 0) (val := BitVec.ofNat 64 pos)
    (by simp only [u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_4]; exact ca_stack_field_eq heap sp 0 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2.1)
    (by simp only [u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let u4 := (u3.setMem (w6StackAddr heap sp 0) (BitVec.ofNat 64 pos)).setPC (pcAt 6241)
  -- `6241..6242`: s_len
  have c4 := w6_step_ld (regions := regs) (by decide) .x6 .x28 _
    (w6_code_solveBlock_p0_at cfg 6241 7 rfl (by decide) _ rfl) u4 rfl
    (addr := w6CtrlAddr heap CTRL_CUR_S) (val := BitVec.ofNat 64 s_len)
    (by simp only [u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_S (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_S * 8) (by decide) (by decide))
    (by simp only [u4, u3, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ (hne_c_st CTRL_CUR_S (by decide) 0 (by decide)), getMem_setPC, getMem_setReg, enum_getMem_of_mem_eq hu2_mem]; exact hs_m)
  let u5 := (u4.setReg .x6 (BitVec.ofNat 64 s_len)).setPC (pcAt 6242)
  have c5 := w6_step_sd (regions := regs) (by decide) .x4 .x6 _
    (w6_code_solveBlock_p0_at cfg 6242 8 rfl (by decide) _ rfl) u5 rfl
    (addr := w6StackAddr heap sp 1) (val := BitVec.ofNat 64 s_len)
    (by simp only [u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_4]; exact ca_stack_field_eq heap sp 1 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2.1)
    (by simp only [u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let u6 := (u5.setMem (w6StackAddr heap sp 1) (BitVec.ofNat 64 s_len)).setPC (pcAt 6243)
  -- `6243..6244`: isTop
  have c6 := w6_step_ld (regions := regs) (by decide) .x7 .x28 _
    (w6_code_solveBlock_p0_at cfg 6243 9 rfl (by decide) _ rfl) u6 rfl
    (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := if isTop then 1#64 else 0#64)
    (by simp only [u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide))
    (by simp only [u6, u5, u4, u3, getMem_setPC]
        rw [getMem_setMem_ne _ _ _ _ (hne_c_st CTRL_CUR_IS_TOP (by decide) 1 (by decide)), getMem_setPC, getMem_setReg, getMem_setPC,
          getMem_setMem_ne _ _ _ _ (hne_c_st CTRL_CUR_IS_TOP (by decide) 0 (by decide)), getMem_setPC, getMem_setReg, enum_getMem_of_mem_eq hu2_mem]; exact htop_m)
  let u7 := (u6.setReg .x7 (if isTop then 1#64 else 0#64)).setPC (pcAt 6244)
  have c7 := w6_step_sd (regions := regs) (by decide) .x4 .x7 _
    (w6_code_solveBlock_p0_at cfg 6244 10 rfl (by decide) _ rfl) u7 rfl
    (addr := w6StackAddr heap sp 2) (val := if isTop then 1#64 else 0#64)
    (by simp only [u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_4]; exact ca_stack_field_eq heap sp 2 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 2 (by decide)).1 (hfr_ok 2 (by decide)).2.1)
    (by simp only [u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let u8 := (u7.setMem (w6StackAddr heap sp 2) (if isTop then 1#64 else 0#64)).setPC (pcAt 6245)
  -- `6245`: retPC
  have c8 := w6_step_sd (regions := regs) (by decide) .x4 .x1 _
    (w6_code_solveBlock_p0_at cfg 6245 11 rfl (by decide) _ rfl) u8 rfl
    (addr := w6StackAddr heap sp 8) (val := retPC)
    (by simp only [u8, u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_4]; exact ca_stack_field_eq heap sp 8 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 8 (by decide)).1 (hfr_ok 8 (by decide)).2.1)
    (by simp only [u8, u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        rw [hu2_keep .x1 (Or.inl rfl)]; simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx1])
  let u9 := (u8.setMem (w6StackAddr heap sp 8) retPC).setPC (pcAt 6246)
  -- `6246..6247`: `CTRL_SP := sp + 1`
  have c9 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
    (w6_code_solveBlock_p0_at cfg 6246 12 rfl (by decide) _ rfl) u9 rfl
    (val := BitVec.ofNat 64 (sp + 1))
    (by simp only [u9, u8, u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        rw [hu2_keep .x2 (by simp)]; simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_add1)
  let u10 := (u9.setReg .x2 (BitVec.ofNat 64 (sp + 1))).setPC (pcAt 6247)
  have c10 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
    (w6_code_solveBlock_p0_at cfg 6247 13 rfl (by decide) _ rfl) u10 rfl
    (addr := w6CtrlAddr heap CTRL_SP) (val := BitVec.ofNat 64 (sp + 1))
    (by simp only [u10, u9, u8, u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_28]; exact w6_ctrl_addr_eq heap CTRL_SP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_SP * 8) (by decide) (by decide))
    (by simp only [u10, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let u11 := (u10.setMem (w6CtrlAddr heap CTRL_SP) (BitVec.ofNat 64 (sp + 1))).setPC (pcAt 6248)
  -- `6248..6249`: `ADDI x8, x0, 1; BGE x8, x6, +1156` (not taken since `2 ≤ s_len`!)
  have c11 := w6_step_addi (regions := regs) (by decide) .x8 .x0 _
    (w6_code_solveBlock_p0_at cfg 6248 14 rfl (by decide) _ rfl) u11 rfl
    (val := BitVec.ofNat 64 1) (by rw [getReg_x0]; decide)
  let u12 := (u11.setReg .x8 (BitVec.ofNat 64 1)).setPC (pcAt 6249)
  have c12 := w6_step_bge_lt (regions := regs) (by decide) .x8 .x6 _
    (w6_code_solveBlock_p0_at cfg 6249 15 rfl (by decide) _ rfl) u12 rfl
    (by simp only [u12, u11, u10, u9, u8, u7, u6, u5, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true (by omega))
  let t := u12.setPC (pcAt 6250)
  have hcy_p : AluFast.aluCycles cb_push_frame = 4 := by decide
  have hfw : W6OnlyWrites heap s t PW := by
    have h0 : W6OnlyWrites heap s u3 PW := W6OnlyWrites.of_mem_eq (s := s) (t := u3) (by simp only [u3, mem_setPC, mem_setReg_eq, hu2_mem])
    have h1 : W6OnlyWrites heap u3 u5 PW :=
      (W6OnlyWrites.setMem_w6 (s := u3) (P := PW) (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2.1 (hfr_ok 0 (by decide)).2.2).trans
        (W6OnlyWrites.of_mem_eq (t := u5) (by simp only [u5, u4, mem_setPC, mem_setReg_eq]; rfl))
    have h2 : W6OnlyWrites heap u5 u7 PW :=
      (W6OnlyWrites.setMem_w6 (s := u5) (P := PW) (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2.1 (hfr_ok 1 (by decide)).2.2).trans
        (W6OnlyWrites.of_mem_eq (t := u7) (by simp only [u7, u6, mem_setPC, mem_setReg_eq]; rfl))
    have h3 : W6OnlyWrites heap u7 u8 PW :=
      (W6OnlyWrites.setMem_w6 (s := u7) (P := PW) (hfr_ok 2 (by decide)).1 (hfr_ok 2 (by decide)).2.1 (hfr_ok 2 (by decide)).2.2).trans
        (W6OnlyWrites.of_mem_eq (t := u8) (by simp only [u8, mem_setPC]; rfl))
    have h4 : W6OnlyWrites heap u8 u10 PW :=
      (W6OnlyWrites.setMem_w6 (s := u8) (P := PW) (hfr_ok 8 (by decide)).1 (hfr_ok 8 (by decide)).2.1 (hfr_ok 8 (by decide)).2.2).trans
        (W6OnlyWrites.of_mem_eq (t := u10) (by simp only [u10, u9, mem_setPC, mem_setReg_eq]; rfl))
    have h5 : W6OnlyWrites heap u10 t PW :=
      (W6OnlyWrites.setMem_ctrl (s := u10) (P := PW) (idx := CTRL_SP) (by decide) (Or.inl rfl)).trans
        (W6OnlyWrites.of_mem_eq (t := t) (by simp only [t, u12, u11, mem_setPC, mem_setReg_eq]; rfl))
    exact ((((h0.trans h1).trans h2).trans h3).trans h4).trans h5
  refine ⟨t, cps_finish ((((((((((((c0.trans c1).trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12)
      rfl (by simp [cb_push_frame]) (by rw [hcy_p]),
    rfl,
    by simp only [t, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_28],
    by simp only [t, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
       rw [hu2_keep .x29 (by simp)]; simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29]; rfl,
    by simp only [t, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
       rw [hu2_keep .x30 (by simp)]; simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    hfw,
    by simp only [t, u12, u11, getMem_setPC, getMem_setReg, MachineState.getMem_setMem_eq],
    by simp only [t, u12, u11, u10, u9, u8, u7, u6, u5, u4, getMem_setPC, getMem_setReg]
       rw [getMem_setMem_ne _ _ _ _ (hne_c_st CTRL_SP (by decide) 0 (by decide)).symm, getMem_setPC, getMem_setReg, getMem_setPC,
         getMem_setMem_ne _ _ _ _ (hne_st 0 8 (by decide) (by decide) (by decide)), getMem_setPC,
         getMem_setMem_ne _ _ _ _ (hne_st 0 2 (by decide) (by decide) (by decide)), getMem_setPC, getMem_setReg, getMem_setPC,
         getMem_setMem_ne _ _ _ _ (hne_st 0 1 (by decide) (by decide) (by decide)), getMem_setPC, getMem_setReg, getMem_setPC, MachineState.getMem_setMem_eq],
    by simp only [t, u12, u11, u10, u9, u8, u7, u6, getMem_setPC, getMem_setReg]
       rw [getMem_setMem_ne _ _ _ _ (hne_c_st CTRL_SP (by decide) 1 (by decide)).symm, getMem_setPC, getMem_setReg, getMem_setPC,
         getMem_setMem_ne _ _ _ _ (hne_st 1 8 (by decide) (by decide) (by decide)), getMem_setPC,
         getMem_setMem_ne _ _ _ _ (hne_st 1 2 (by decide) (by decide) (by decide)), getMem_setPC, getMem_setReg, getMem_setPC, MachineState.getMem_setMem_eq],
    by simp only [t, u12, u11, u10, u9, u8, getMem_setPC, getMem_setReg]
       rw [getMem_setMem_ne _ _ _ _ (hne_c_st CTRL_SP (by decide) 2 (by decide)).symm, getMem_setPC, getMem_setReg, getMem_setPC,
         getMem_setMem_ne _ _ _ _ (hne_st 2 8 (by decide) (by decide) (by decide)), getMem_setPC, MachineState.getMem_setMem_eq],
    by simp only [t, u12, u11, u10, u9, getMem_setPC, getMem_setReg]
       rw [getMem_setMem_ne _ _ _ _ (hne_c_st CTRL_SP (by decide) 8 (by decide)).symm, getMem_setPC, getMem_setReg, getMem_setPC, MachineState.getMem_setMem_eq]⟩

/-- `sb_local_lll` + `sb_dispatch` (`6250..6281`):
runs `w6_local_lll_span_at` on `[pos, pos + s_len)`, then dispatches:
- if `s_len ≤ 44`: jumps to `6438` (`sb_enum`) with `frame[sp - 1][3] = 0` (`b_prev = 0`) and `hdrop_19`!
- if `45 ≤ s_len ≤ 146`: sets `b_prev = if s_len ≤ 76 then 44 else if s_len ≤ 109 then 76 else 109`,
  `m = s_len - b_prev`, `frame[sp - 1][3] = b_prev`, `frame[sp - 1][4] = m`, `frame[sp - 1][6] = 0`,
  and enters `6282` (`sb_pre_tour`) with `δ = 99/100` Lovász across `[pos, pos + s_len)`! -/
theorem w6_sb_lll_and_dispatch_at {maxDim S a b p k n pos s_len sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg.b0 = 45) (hb1 : cfg.b1 = 90) (hb2 : cfg.b2 = 114)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs155 : s_len ≤ 168) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6)
    (st0 : Core.State n n) (vals : Heap) (s : State)
    (hpc : s.pc = pcAt 6250)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b pos) :
    let heap := w6Heap p k a b
    let b_prev : Nat := if s_len ≤ 45 then 0 else if s_len ≤ 90 then 45 else if s_len ≤ 114 then 90 else if s_len ≤ 130 then 114 else 130
    ∃ t stp cy vals1 st1,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = (if s_len ≤ 45 then pcAt 6438 else pcAt 6282) ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap vals1 ∧
      Controller64.NativeView (project vals1) st1 ∧
      TargetBounds.Boundary st1 ∧
      CellLovasz64.Constants vals1 ∧
      PrefixSizeReduced st1.b (pos + s_len) ∧
      (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz st1 ⟨r, hrn⟩ (by dsimp; omega)) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b st1.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet st1.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice st1.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), D st1 j ≤ D st0 j) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st1 j = D st0 j) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      t.getMem (w6StackAddr heap (sp - 1) 0) = BitVec.ofNat 64 pos ∧
      t.getMem (w6StackAddr heap (sp - 1) 1) = BitVec.ofNat 64 s_len ∧
      t.getMem (w6StackAddr heap (sp - 1) 2) = s.getMem (w6StackAddr heap (sp - 1) 2) ∧
      t.getMem (w6StackAddr heap (sp - 1) 3) = BitVec.ofNat 64 b_prev ∧
      (46 ≤ s_len → t.getMem (w6StackAddr heap (sp - 1) 4) = BitVec.ofNat 64 (s_len - b_prev) ∧
        t.getMem (w6StackAddr heap (sp - 1) 6) = 0#64) ∧
      t.getMem (w6StackAddr heap (sp - 1) 8) = s.getMem (w6StackAddr heap (sp - 1) 8) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ localLLLBudget + 50 ∧ cy ≤ localLLLBudget + 50 := by
  intro heap b_prev
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    ca_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  -- 1. `6250..6260`: load `(pos, s_len)` from `frame[sp - 1]`, call `fn_local_lll(pos, pos + s_len)`!
  obtain ⟨u1, cFr1, hu1_pc, hu1_mem, hu1_4, hu1_keep⟩ :=
    w6_sb_load_frame_x4_at hs hkp hp hsp1 hsp6 (idx := 6250) (by rw [w6Image_code_length]; omega)
      (w6_code_solveBlock_p0_at cfg 6250 16 rfl (by decide) _ rfl)
      (w6_frame_x4_slice_p0 cfg 17 (by decide) rfl) s hpc hx28 hsp_m
  have cLdPos := w6_step_ld (regions := regs) (by decide) .x5 .x4 _
    (w6_code_solveBlock_p0_at cfg 6256 22 rfl (by decide) _ rfl) u1 hu1_pc
    (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
    (by rw [hu1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hu1_mem _).trans hfr_pos)
  let u2 := (u1.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6257)
  have cLdS := w6_step_ld (regions := regs) (by decide) .x6 .x4 _
    (w6_code_solveBlock_p0_at cfg 6257 23 rfl (by decide) _ rfl) u2 rfl
    (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_len)
    (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_s)
  let u3 := (u2.setReg .x6 (BitVec.ofNat 64 s_len)).setPC (pcAt 6258)
  have cA10 := w6_step_addi (regions := regs) (by decide) .x10 .x5 _
    (w6_code_solveBlock_p0_at cfg 6258 24 rfl (by decide) _ rfl) u3 rfl
    (val := BitVec.ofNat 64 pos)
    (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048), BitVec.add_zero])
  let u4 := (u3.setReg .x10 (BitVec.ofNat 64 pos)).setPC (pcAt 6259)
  have cA11 := w6_step_add (regions := regs) (by decide) .x11 .x5 .x6
    (w6_code_solveBlock_p0_at cfg 6259 25 rfl (by decide) _ rfl) u4 rfl
    (val := BitVec.ofNat 64 (pos + s_len))
    (by simp only [u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_add])
  let u5 := (u4.setReg .x11 (BitVec.ofNat 64 (pos + s_len))).setPC (pcAt 6260)
  have cJalL := w6_step_jal_x1 (regions := regs) (target := LBL_fn_local_lll) (by decide) (BitVec.ofNat 21 2086788)
    (w6_code_solveBlock_p0_at cfg 6260 26 rfl (by decide) _ rfl) u5 rfl (by decide)
  let uCall := (u5.setReg .x1 (pcAt 6261)).setPC (pcAt LBL_fn_local_lll)
  have huC_mem : uCall.mem = s.mem := by simp only [uCall, u5, u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem]
  have huC_28 : uCall.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    simp only [uCall, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    exact (hu1_keep .x28 (by decide) (by decide) (by decide)).trans hx28
  have huC_29 : uCall.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [uCall, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    exact (hu1_keep .x29 (by decide) (by decide) (by decide)).trans hx29
  have huC_30 : uCall.getReg .x30 = s.getReg .x30 := by
    simp only [uCall, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    exact hu1_keep .x30 (by decide) (by decide) (by decide)
  obtain ⟨v0, stL, cyL, vals1, st1, cLLL, hv0_pc, hv0_28, hv0_29, hv0_30, hv0_real, hv0_view, hv0_bdry, hv0_const,
    hv0_red, hv0_lov, hv0_mono, hv0_out, hv0_det, hv0_lat, hv0_span, hv0_slots, hv0_ext, hstL, hcyL⟩ :=
    w6_local_lll_span_at hs hkp hp n pos (pos + s_len) vals st0 uCall (pcAt 6261) rfl
      (by simp only [uCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6261)
      (by simp only [uCall, u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [uCall, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      huC_28 huC_29 (by omega) hstop hn ((enum_getMem_of_mem_eq huC_mem _).trans hslot2)
      (realizes_of_memory hreal huC_mem) hview hbdry hconst hred0
  have cToV0 := (((((cFr1.trans cLdPos).trans cLdS).trans cA10).trans cA11).trans cJalL).trans cLLL
  -- Helper: `v0` preserves all W6 extra words outside `[CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE]`!
  have hv0_pres : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
      (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8, CTRL_SP * 8] : List Nat) ∨
       (W6_STACK_OFF ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
      v0.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off h1 h2 h3 => by
    have hnc : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE] : List Nat), off ≠ c * 8 := by
      intro c hc
      have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl
      rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 hc
        rcases h3 with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE]; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE]; omega)
    exact (hv0_ext off h1 h2 hnc).trans (enum_getMem_of_mem_eq huC_mem _)
  have hv0_sp : v0.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp :=
    (hv0_pres (CTRL_SP * 8) (by decide) (by decide) (Or.inl (by simp))).trans hsp_m
  have hv0_fr : ∀ f < 16, v0.getMem (w6StackAddr heap (sp - 1) f) = s.getMem (w6StackAddr heap (sp - 1) f) := fun f hf =>
    hv0_pres _ (hfr_ok f hf).1 (hfr_ok f hf).2 (Or.inr (Or.inl ⟨by omega, by
      have h1 : W6_STACK_OFF = 512 := rfl; have h2 : W6_FRAME_WORDS = 16 := rfl; have h3 : W6_LOGD_OFF = 1280 := rfl
      rw [h1, h2, h3]; omega⟩))
  -- 2. `6261..6270`: reload `frame[sp - 1]`, store `frame[3] := 0`, `x8 := 44`!
  obtain ⟨v1, cFr2, hv1_pc, hv1_mem, hv1_4, hv1_keep⟩ :=
    w6_sb_load_frame_x4_at hs hkp hp hsp1 hsp6 (idx := 6261) (by rw [w6Image_code_length]; omega)
      (w6_code_solveBlock_p0_at cfg 6261 27 rfl (by decide) _ rfl)
      (w6_frame_x4_slice_p0 cfg 28 (by decide) rfl) v0 hv0_pc hv0_28 hv0_sp
  have cLdP2 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _
    (w6_code_solveBlock_p0_at cfg 6267 33 rfl (by decide) _ rfl) v1 hv1_pc
    (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
    (by rw [hv1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hv1_mem _).trans ((hv0_fr 0 (by decide)).trans hfr_pos))
  let v2 := (v1.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6268)
  have cLdS2 := w6_step_ld (regions := regs) (by decide) .x6 .x4 _
    (w6_code_solveBlock_p0_at cfg 6268 34 rfl (by decide) _ rfl) v2 rfl
    (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_len)
    (by simp only [v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_4]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2) (by simp only [v2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hv1_mem _).trans ((hv0_fr 1 (by decide)).trans hfr_s))
  let v3 := (v2.setReg .x6 (BitVec.ofNat 64 s_len)).setPC (pcAt 6269)
  have cSdBp0 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
    (w6_code_solveBlock_p0_at cfg 6269 35 rfl (by decide) _ rfl) v3 rfl
    (addr := w6StackAddr heap (sp - 1) 3) (val := 0#64)
    (by simp only [v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_4]; exact ca_stack_field_eq heap (sp - 1) 3 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2) (getReg_x0 _)
  let v4 := (v3.setMem (w6StackAddr heap (sp - 1) 3) 0#64).setPC (pcAt 6270)
  have cB0 := w6_step_addi (regions := regs) (by decide) .x8 .x0 _
    (w6_code_solveBlock_b0_at cfg) v4 rfl (val := BitVec.ofNat 64 45) (by rw [getReg_x0, hb0]; decide)
  let v5 := (v4.setReg .x8 (BitVec.ofNat 64 45)).setPC (pcAt 6271)
  have cToV5 := ((((cToV0.trans cFr2).trans cLdP2).trans cLdS2).trans cSdBp0).trans cB0
  have hfw_v5 : W6OnlyWrites heap v0 v5 (fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 3) * 8) :=
    (W6OnlyWrites.of_mem_eq (s := v0) (t := v3) (by simp only [v3, v2, mem_setPC, mem_setReg_eq, hv1_mem])).trans
      ((W6OnlyWrites.setMem_w6 (s := v3) (P := fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 3) * 8) (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2 rfl).trans
        (W6OnlyWrites.of_mem_eq (t := v5) (by simp only [v5, v4, mem_setPC, mem_setReg_eq]; rfl)))
  have hv5_28 : v5.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    simp only [v5, v4, v3, v2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    exact (hv1_keep .x28 (by decide) (by decide) (by decide)).trans hv0_28
  have hv5_29 : v5.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [v5, v4, v3, v2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    exact (hv1_keep .x29 (by decide) (by decide) (by decide)).trans hv0_29
  have hv5_30 : v5.getReg .x30 = s.getReg .x30 := by
    simp only [v5, v4, v3, v2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    exact (hv1_keep .x30 (by decide) (by decide) (by decide)).trans (hv0_30.trans huC_30)
  have hv5_4 : v5.getReg .x4 = w6StackAddr heap (sp - 1) 0 := by
    simp only [v5, v4, v3, v2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_4]; rfl
  have hv5_6 : v5.getReg .x6 = BitVec.ofNat 64 s_len := by
    simp only [v5, v4, v3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  -- 3. Dispatch on `s_len ≤ 45` vs `46 ≤ s_len`!
  by_cases hs52 : s_len ≤ 45
  · have hbp0 : b_prev = 0 := ite_eq_left hs52
    have cBr := w6_step_bge_ge (regions := regs) (target := 6438) (by decide) .x8 .x6 _
      (w6_code_solveBlock_p1_at cfg) v5 rfl
      (by simp only [v5, hv5_6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
    let t := v5.setPC (pcAt 6438)
    have hfw_t : W6OnlyWrites heap v0 t (fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 3) * 8) :=
      hfw_v5.trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _))
    refine ⟨t, _, _, vals1, st1, cToV5.trans cBr, by rw [ite_eq_left hs52]; rfl,
      by simp only [t, getReg_setPC, hv5_28], by simp only [t, getReg_setPC, hv5_29], by simp only [t, getReg_setPC, hv5_30],
      hfw_t.realizes hv0_real hsp_lt, hv0_view, hv0_bdry, hv0_const, hv0_red, hv0_lov, hv0_span, hv0_det, hv0_lat, hv0_mono, hv0_out,
      (hfw_t.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_STACK_OFF = 512 := rfl; unfold CTRL_SP; omega) hsp_lt).trans hv0_sp,
      (hfw_t.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by omega) hsp_lt).trans ((hv0_fr 0 (by decide)).trans hfr_pos),
      (hfw_t.read_w6 (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 (by omega) hsp_lt).trans ((hv0_fr 1 (by decide)).trans hfr_s),
      (hfw_t.read_w6 (hfr_ok 2 (by decide)).1 (hfr_ok 2 (by decide)).2 (by omega) hsp_lt).trans (hv0_fr 2 (by decide)),
      by rw [hbp0]; simp only [t, v5, v4, getMem_setPC, getMem_setReg, MachineState.getMem_setMem_eq],
      fun h => by omega,
      (hfw_t.read_w6 (hfr_ok 8 (by decide)).1 (hfr_ok 8 (by decide)).2 (by omega) hsp_lt).trans (hv0_fr 8 (by decide)),
      ⟨fun sl hsl => (hfw_t.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt).trans
        ((hv0_slots sl hsl).trans (enum_getMem_of_mem_eq huC_mem _)),
       fun off h1 h2 h3 => (hfw_t.read_w6 h1 h2 (by
         have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl
         have hWc : W6_CE_OFF = 9480 := rfl; have hWb : W6_B_OFF = 10928 := rfl
         rw [hWs, hWf] at h3 ⊢; rw [hWc, hWb] at h3
         rcases h3 with h3 | ⟨_, h3b⟩ | ⟨h3a, _⟩
         · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
           rcases h3 with rfl|rfl|rfl|rfl|rfl <;> (dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]; omega)
         · omega
         · omega) hsp_lt).trans (hv0_pres off h1 h2 (by
           rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
           · exact Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢; tauto)
           · exact Or.inr (Or.inl ⟨h3a, by
               have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl; have hWl : W6_LOGD_OFF = 1280 := rfl
               rw [hWs, hWf] at h3b; rw [hWl]; omega⟩)
           · exact Or.inr (Or.inr h3)))⟩,
      by omega, by omega⟩
  · -- `46 ≤ s_len ≤ 169`: compute `b_prev ∈ {45, 90, 114, 130}`, reach `6278` (`sb_set_bp`)!
    have cBr1 := w6_step_bge_lt (regions := regs) (by decide) .x8 .x6 _
      (w6_code_solveBlock_p1_at cfg) v5 rfl
      (by simp only [v5, hv5_6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true (by omega))
    have cB1 := w6_step_addi (regions := regs) (by decide) .x9 .x0 _
      (w6_code_solveBlock_b1_at cfg) (v5.setPC (pcAt 6272)) rfl (val := BitVec.ofNat 64 90) (by rw [getReg_x0, hb1]; decide)
    let v6 := ((v5.setPC (pcAt 6272)).setReg .x9 (BitVec.ofNat 64 90)).setPC (pcAt 6273)
    have hreach6278 : ∃ v7 st7 cy7,
        Cps (w6Image cfg) regs v6 v7 st7 cy7 ∧ v7.pc = pcAt 6278 ∧ v7.mem = v5.mem ∧
        v7.getReg .x4 = w6StackAddr heap (sp - 1) 0 ∧ v7.getReg .x6 = BitVec.ofNat 64 s_len ∧
        v7.getReg .x8 = BitVec.ofNat 64 b_prev ∧
        v7.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        v7.getReg .x29 = BitVec.ofNat 64 heap ∧ v7.getReg .x30 = s.getReg .x30 ∧
        st7 ≤ 10 ∧ cy7 ≤ 10 := by
      by_cases hs97 : s_len ≤ 90
      · have hbp : b_prev = 45 := by dsimp only [b_prev]; rw [ite_eq_right hs52, ite_eq_left hs97]
        have cBr2 := w6_step_bge_ge (regions := regs) (target := 6278) (by decide) .x9 .x6 _
          (w6_code_solveBlock_p2_at cfg 6273 0 rfl (by decide) _ rfl) v6 rfl
          (by simp only [v6, hv5_6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
        exact ⟨v6.setPC (pcAt 6278), 1, 1, cBr2, rfl, by simp only [v6, mem_setPC, mem_setReg_eq],
          by simp only [v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_4],
          by simp only [v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_6],
          by rw [hbp]; simp only [v6, v5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          by simp only [v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_28],
          by simp only [v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_29],
          by simp only [v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_30], by decide, by decide⟩
      · have cBr2 := w6_step_bge_lt (regions := regs) (by decide) .x9 .x6 _
          (w6_code_solveBlock_p2_at cfg 6273 0 rfl (by decide) _ rfl) v6 rfl
          (by simp only [v6, hv5_6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true (by omega))
        have cMv1 := w6_step_addi (regions := regs) (by decide) .x8 .x9 _
          (w6_code_solveBlock_p2_at cfg 6274 1 rfl (by decide) _ rfl) (v6.setPC (pcAt 6274)) rfl (val := BitVec.ofNat 64 90)
          (by simp only [v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048), BitVec.add_zero])
        let v6a := ((v6.setPC (pcAt 6274)).setReg .x8 (BitVec.ofNat 64 90)).setPC (pcAt 6275)
        have cB2 := w6_step_addi (regions := regs) (by decide) .x9 .x0 _
          (w6_code_solveBlock_b2_at cfg) v6a rfl (val := BitVec.ofNat 64 114) (by rw [getReg_x0, hb2]; decide)
        let v6b := (v6a.setReg .x9 (BitVec.ofNat 64 114)).setPC (pcAt 6276)
        by_cases hs114 : s_len ≤ 114
        · have hbp : b_prev = 90 := by dsimp only [b_prev]; rw [ite_eq_right hs52, ite_eq_right hs97, ite_eq_left hs114]
          have cBr3 := w6_step_bge_ge (regions := regs) (target := 6278) (by decide) .x9 .x6 _
            (w6_code_solveBlock_p3_at cfg 6276 0 rfl (by decide) _ rfl) v6b rfl
            (by simp only [v6b, v6a, v6, hv5_6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
          exact ⟨v6b.setPC (pcAt 6278), 4, 4, ((cBr2.trans cMv1).trans cB2).trans cBr3, rfl,
            by simp only [v6b, v6a, v6, mem_setPC, mem_setReg_eq],
            by simp only [v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_4],
            by simp only [v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_6],
            by rw [hbp]; simp only [v6b, v6a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
            by simp only [v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_28],
            by simp only [v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_29],
            by simp only [v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_30], by decide, by decide⟩
        · have cBr3 := w6_step_bge_lt (regions := regs) (by decide) .x9 .x6 _
            (w6_code_solveBlock_p3_at cfg 6276 0 rfl (by decide) _ rfl) v6b rfl
            (by simp only [v6b, v6a, v6, hv5_6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true (by omega))
          have cJalB3 := w6_step_jal_x2 (regions := regs) (target := 6560) (by decide) (BitVec.ofNat 21 1132)
            (w6_code_solveBlock_p3_at cfg 6277 1 rfl (by decide) _ rfl) (v6b.setPC (pcAt 6277)) rfl (by decide)
          let v6c := ((v6b.setPC (pcAt 6277)).setReg .x2 (pcAt 6278)).setPC (pcAt 6560)
          have cMv2 := w6_step_addi (regions := regs) (by decide) .x8 .x9 _
            (w6_code_w8Stubs_at cfg 6560 13 rfl (by decide) _ rfl) v6c rfl (val := BitVec.ofNat 64 114)
            (by simp only [v6c, v6b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048), BitVec.add_zero])
          let v6d := (v6c.setReg .x8 (BitVec.ofNat 64 114)).setPC (pcAt 6561)
          have cB3 := w6_step_addi (regions := regs) (by decide) .x9 .x0 _
            (w6_code_w8Stubs_at cfg 6561 14 rfl (by decide) _ rfl) v6d rfl (val := BitVec.ofNat 64 130)
            (by rw [getReg_x0]; decide)
          let v6e := (v6d.setReg .x9 (BitVec.ofNat 64 130)).setPC (pcAt 6562)
          by_cases hs129 : s_len ≤ 130
          · have hbp : b_prev = 114 := by dsimp only [b_prev]; rw [ite_eq_right hs52, ite_eq_right hs97, ite_eq_right hs114, ite_eq_left hs129]
            have cBr4 := w6_step_bge_ge (regions := regs) (target := 6564) (by decide) .x9 .x6 _
              (w6_code_w8Stubs_at cfg 6562 15 rfl (by decide) _ rfl) v6e rfl
              (by simp only [v6e, v6d, v6c, v6b, v6a, v6, hv5_6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
            have cRet4 := w6_step_jalr_x0 (regions := regs) (by decide) .x2
              (w6_code_w8Stubs_at cfg 6564 17 rfl (by decide) _ rfl) (v6e.setPC (pcAt 6564)) rfl
              (by simp only [v6e, v6d, v6c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6278)
            exact ⟨(v6e.setPC (pcAt 6564)).setPC (pcAt 6278), 9, 9,
              (((((((cBr2.trans cMv1).trans cB2).trans cBr3).trans cJalB3).trans cMv2).trans cB3).trans cBr4).trans cRet4, rfl,
              by simp only [v6e, v6d, v6c, v6b, v6a, v6, mem_setPC, mem_setReg_eq],
              by simp only [v6e, v6d, v6c, v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_4],
              by simp only [v6e, v6d, v6c, v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_6],
              by rw [hbp]; simp only [v6e, v6d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
              by simp only [v6e, v6d, v6c, v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_28],
              by simp only [v6e, v6d, v6c, v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_29],
              by simp only [v6e, v6d, v6c, v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_30], by decide, by decide⟩
          · have hbp : b_prev = 130 := by dsimp only [b_prev]; rw [ite_eq_right hs52, ite_eq_right hs97, ite_eq_right hs114, ite_eq_right hs129]
            have cBr4 := w6_step_bge_lt (regions := regs) (by decide) .x9 .x6 _
              (w6_code_w8Stubs_at cfg 6562 15 rfl (by decide) _ rfl) v6e rfl
              (by simp only [v6e, v6d, v6c, v6b, v6a, v6, hv5_6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true (by omega))
            have cMv3 := w6_step_addi (regions := regs) (by decide) .x8 .x9 _
              (w6_code_w8Stubs_at cfg 6563 16 rfl (by decide) _ rfl) (v6e.setPC (pcAt 6563)) rfl (val := BitVec.ofNat 64 130)
              (by simp only [v6e, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048), BitVec.add_zero])
            let v6f := ((v6e.setPC (pcAt 6563)).setReg .x8 (BitVec.ofNat 64 130)).setPC (pcAt 6564)
            have cRet4 := w6_step_jalr_x0 (regions := regs) (by decide) .x2
              (w6_code_w8Stubs_at cfg 6564 17 rfl (by decide) _ rfl) v6f rfl
              (by simp only [v6f, v6e, v6d, v6c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6278)
            exact ⟨v6f.setPC (pcAt 6278), 10, 10,
              ((((((((cBr2.trans cMv1).trans cB2).trans cBr3).trans cJalB3).trans cMv2).trans cB3).trans cBr4).trans cMv3).trans cRet4, rfl,
              by simp only [v6f, v6e, v6d, v6c, v6b, v6a, v6, mem_setPC, mem_setReg_eq],
              by simp only [v6f, v6e, v6d, v6c, v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_4],
              by simp only [v6f, v6e, v6d, v6c, v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_6],
              by rw [hbp]; simp only [v6f, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
              by simp only [v6f, v6e, v6d, v6c, v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_28],
              by simp only [v6f, v6e, v6d, v6c, v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_29],
              by simp only [v6f, v6e, v6d, v6c, v6b, v6a, v6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv5_30], by decide, by decide⟩
    obtain ⟨v7, st7, cy7, c7, hv7_pc, hv7_mem, hv7_4, hv7_6, hv7_8, hv7_28, hv7_29, hv7_30, hst7, hcy7⟩ := hreach6278
    -- `6278..6281`: `SD x4, x8, 24; SUB x9, x6, x8; SD x4, x9, 32; SD x4, x0, 48` → `6282`!
    have hbp_le_s : b_prev ≤ s_len := by dsimp only [b_prev]; split_ifs <;> omega
    have cSdBp := w6_step_sd (regions := regs) (by decide) .x4 .x8 _
      (w6_code_solveBlock_p3_at cfg 6278 2 rfl (by decide) _ rfl) v7 hv7_pc
      (addr := w6StackAddr heap (sp - 1) 3) (val := BitVec.ofNat 64 b_prev)
      (by rw [hv7_4]; exact ca_stack_field_eq heap (sp - 1) 3 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2) hv7_8
    let v8 := (v7.setMem (w6StackAddr heap (sp - 1) 3) (BitVec.ofNat 64 b_prev)).setPC (pcAt 6279)
    have cSub := w6_step_sub (regions := regs) (by decide) .x9 .x6 .x8
      (w6_code_solveBlock_p3_at cfg 6279 3 rfl (by decide) _ rfl) v8 rfl
      (val := BitVec.ofNat 64 (s_len - b_prev))
      (by simp only [v8, getReg_setPC, getReg_setMem, hv7_6, hv7_8]
          conv_lhs => rw [show s_len = (s_len - b_prev) + b_prev by omega]
          rw [BitVec.ofNat_add, add_sub_cancel_right])
    let v9 := (v8.setReg .x9 (BitVec.ofNat 64 (s_len - b_prev))).setPC (pcAt 6280)
    have cSdM := w6_step_sd (regions := regs) (by decide) .x4 .x9 _
      (w6_code_solveBlock_p3_at cfg 6280 4 rfl (by decide) _ rfl) v9 rfl
      (addr := w6StackAddr heap (sp - 1) 4) (val := BitVec.ofNat 64 (s_len - b_prev))
      (by simp only [v9, v8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv7_4]; exact ca_stack_field_eq heap (sp - 1) 4 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2)
      (by simp only [v9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let v10 := (v9.setMem (w6StackAddr heap (sp - 1) 4) (BitVec.ofNat 64 (s_len - b_prev))).setPC (pcAt 6281)
    have cSdT0 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
      (w6_code_solveBlock_p3_at cfg 6281 5 rfl (by decide) _ rfl) v10 rfl
      (addr := w6StackAddr heap (sp - 1) 6) (val := 0#64)
      (by simp only [v10, v9, v8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv7_4]; exact ca_stack_field_eq heap (sp - 1) 6 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2) (getReg_x0 _)
    let t := (v10.setMem (w6StackAddr heap (sp - 1) 6) 0#64).setPC (pcAt 6282)
    let DW (off : Nat) : Prop :=
      off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 3) * 8 ∨
      off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 4) * 8 ∨
      off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8
    have hfw_t : W6OnlyWrites heap v0 t DW :=
      (hfw_v5.mono (fun _ h => Or.inl h)).trans
        ((W6OnlyWrites.of_mem_eq (s := v5) (t := v7) hv7_mem).trans
          (((W6OnlyWrites.setMem_w6 (s := v7) (P := DW) (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2 (Or.inl rfl))).trans
            ((W6OnlyWrites.of_mem_eq (t := v9) (by simp only [v9, v8, mem_setPC, mem_setReg_eq]; rfl)).trans
              (((W6OnlyWrites.setMem_w6 (s := v9) (P := DW) (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2 (Or.inr (Or.inl rfl)))).trans
                ((W6OnlyWrites.of_mem_eq (t := v10) (by simp only [v10, mem_setPC]; rfl)).trans
                  (((W6OnlyWrites.setMem_w6 (s := v10) (P := DW) (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2 (Or.inr (Or.inr rfl)))).trans
                    (W6OnlyWrites.of_mem_eq (t := t) (by simp only [t, mem_setPC]; rfl))))))))
    have hne_f : ∀ f1 f2, f1 < 16 → f2 < 16 → f1 ≠ f2 → w6StackAddr heap (sp - 1) f1 ≠ w6StackAddr heap (sp - 1) f2 := fun f1 f2 h1 h2 hne => by
      unfold w6StackAddr; exact ExecCell.w6Addr_ne_of_off_ne (hfr_ok f1 h1).1 (hfr_ok f2 h2).1 (by omega) hsp_lt
    refine ⟨t, _, _, vals1, st1, ((((((cToV5.trans cBr1).trans cB1).trans c7).trans cSdBp).trans cSub).trans cSdM).trans cSdT0,
      by rw [ite_eq_right hs52]; rfl,
      by simp only [t, v10, v9, v8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv7_28],
      by simp only [t, v10, v9, v8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv7_29],
      by simp only [t, v10, v9, v8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv7_30],
      hfw_t.realizes hv0_real hsp_lt, hv0_view, hv0_bdry, hv0_const, hv0_red, hv0_lov, hv0_span, hv0_det, hv0_lat, hv0_mono, hv0_out,
      (hfw_t.read_ctrl (idx := CTRL_SP) (by decide) (by rintro (h|h|h) <;> (have : W6_STACK_OFF = 512 := rfl; unfold CTRL_SP at h; omega)) hsp_lt).trans hv0_sp,
      (hfw_t.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by rintro (h|h|h) <;> omega) hsp_lt).trans ((hv0_fr 0 (by decide)).trans hfr_pos),
      (hfw_t.read_w6 (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 (by rintro (h|h|h) <;> omega) hsp_lt).trans ((hv0_fr 1 (by decide)).trans hfr_s),
      (hfw_t.read_w6 (hfr_ok 2 (by decide)).1 (hfr_ok 2 (by decide)).2 (by rintro (h|h|h) <;> omega) hsp_lt).trans (hv0_fr 2 (by decide)),
      by simp only [t, v10, v9, v8, getMem_setPC]
         rw [getMem_setMem_ne _ _ _ _ (hne_f 3 6 (by decide) (by decide) (by decide)), getMem_setPC,
           getMem_setMem_ne _ _ _ _ (hne_f 3 4 (by decide) (by decide) (by decide)), getMem_setPC, getMem_setReg, getMem_setPC, MachineState.getMem_setMem_eq],
      fun _ => ⟨by simp only [t, v10, getMem_setPC]
                   rw [getMem_setMem_ne _ _ _ _ (hne_f 4 6 (by decide) (by decide) (by decide)), getMem_setPC, MachineState.getMem_setMem_eq],
                by simp only [t, getMem_setPC, MachineState.getMem_setMem_eq]⟩,
      (hfw_t.read_w6 (hfr_ok 8 (by decide)).1 (hfr_ok 8 (by decide)).2 (by rintro (h|h|h) <;> omega) hsp_lt).trans (hv0_fr 8 (by decide)),
      ⟨fun sl hsl => (hfw_t.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt).trans
        ((hv0_slots sl hsl).trans (enum_getMem_of_mem_eq huC_mem _)),
       fun off h1 h2 h3 => (hfw_t.read_w6 h1 h2 (by
         dsimp only [DW]
         have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl
         have hWc : W6_CE_OFF = 9480 := rfl; have hWb : W6_B_OFF = 10928 := rfl
         rw [hWs, hWf] at h3 ⊢; rw [hWc, hWb] at h3
         rcases h3 with h3 | ⟨_, h3b⟩ | ⟨h3a, _⟩
         · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
           rintro (h|h|h) <;> (rcases h3 with rfl|rfl|rfl|rfl|rfl <;> (dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE] at h; omega))
         · rintro (h|h|h) <;> omega
         · rintro (h|h|h) <;> omega) hsp_lt).trans (hv0_pres off h1 h2 (by
           rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
           · exact Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢; tauto)
           · exact Or.inr (Or.inl ⟨h3a, by
               have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl; have hWl : W6_LOGD_OFF = 1280 := rfl
               rw [hWs, hWf] at h3b; rw [hWl]; omega⟩)
           · exact Or.inr (Or.inr h3)))⟩,
      by omega, by omega⟩

#print axioms projectedNormSq_eq_gsProjNormSq
#print axioms gsProjNormSq_eq_of_prefix_rows
#print axioms w6_approxSVP_transfer
#print axioms approxSVP_to_hce
#print axioms approxSVP_to_hlovasz
#print axioms lovasz_to_50_37_and_log
#print axioms lovasz34_to_log
#print axioms lll_to_gsInitUQ24
#print axioms w6_sb_prologue_at
#print axioms w6_sb_lll_and_dispatch_at

end HermiteSVP.W6.CoroutineB
