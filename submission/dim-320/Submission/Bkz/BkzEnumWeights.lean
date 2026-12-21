import Submission.Bkz.BkzLiveState
import Submission.BkzMath.BlockEnumeration
import Submission.TargetBounds
import Submission.CellPlan64

/-!
# RV64IM BKZ Weight Algebra, Opaque Step Combinators & Execution of Blocks 3–5

1. Defines the telescoped RV64 weights `rvWeight` computed by `blk03_computeWeights`
   (`(∏_{v < u} d_{pos+v}) * (∏_{v > u} d_{pos+v+1})`) and proves `rvTelFactor * rvWeight u = blockWeight u`,
   giving exact `<` / `≤` equivalence between `rvClearedNorm` and `blockClearedNorm`.
2. Proves all limb/capacity room bounds for any `cfg.valid` on `ref-dim-512-99`.
3. Provides fast opaque existential step combinators (`ex_addi`, `ex_add`, `ex_sub`, `ex_srli`,
   `ex_loadCellPtrConst`, `ex_loadCellPtrReg`, `ex_loadWordAddrConst`, `ex_loadWordAddrReg`,
   `ex_load_slot`, `ex_store_slot`, `ex_load_bkzWord`, `ex_store_bkzWord`, `ex_matrixIdx`,
   `ex_jal_x0`, `ex_isNeg`, `ex_isPos`) preventing nested zeta-reduction in long block proofs.
4. Proves exact RV64IM execution of `blk03_computeWeights`, `blk04_budgetInit`, and `blk05_enumInit`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.EnumWeights

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState

/-! ## Limb & Capacity Room Bounds (`cfg.valid` on `ref-dim-512-99`) -/

/-- Exact 32-bit limb upper bound for any leading Gram determinant `d_j ≤ 2^(297 * cfg.maxDim)`. -/
def detLimbBound (cfg : BkzConfig) : Nat :=
  (1098 * cfg.maxDim) / 32 + 1

theorem detLimbBound_pos (cfg : BkzConfig) : 0 < detLimbBound cfg := by
  unfold detLimbBound; omega

theorem detLimbBound_le_35137 {cfg : BkzConfig} (hm : cfg.maxDim ≤ 1024) :
    detLimbBound cfg ≤ 35137 := by
  unfold detLimbBound; omega

theorem detLimbBound_le_detLimbs {cfg : BkzConfig} (hm : cfg.maxDim ≤ 1024) :
    detLimbBound cfg ≤ cfg.detLimbs := by
  unfold detLimbBound BkzConfig.detLimbs; omega

theorem capW_ge {cfg : BkzConfig} (hm : cfg.maxDim ≤ 1024) :
    (cfg.beta - 1) * detLimbBound cfg + 8 ≤ cfg.capW := by
  have h1 := detLimbBound_le_detLimbs hm
  have hmul : (cfg.beta - 1) * detLimbBound cfg ≤ (cfg.beta - 1) * cfg.detLimbs :=
    Nat.mul_le_mul_left _ h1
  unfold BkzConfig.capW
  omega

theorem capP_ge {cfg : BkzConfig} (hm : cfg.maxDim ≤ 1024) :
    (cfg.beta + 1) * detLimbBound cfg + 24 ≤ cfg.capP := by
  have h1 := detLimbBound_le_detLimbs hm
  have hw := capW_ge hm
  unfold BkzConfig.capP
  rcases Nat.eq_zero_or_pos cfg.beta with h0 | hpos
  · rw [h0]; simp; omega
  · have : cfg.beta + 1 = (cfg.beta - 1) + 2 := by omega
    rw [this, Nat.add_mul]
    omega

theorem capC_ge {cfg : BkzConfig} (hm : cfg.maxDim ≤ 1024) :
    detLimbBound cfg + 16 ≤ cfg.capC := by
  have h1 := detLimbBound_le_detLimbs hm
  have h3 : cfg.detLimbs ≤ 35137 := Nat.min_le_left _ _
  unfold BkzConfig.capC
  omega

theorem wide_ge_capP {cfg : BkzConfig} (hv : cfg.valid) : cfg.capP ≤ Kind.wide.capacity := by
  have h := hv.2.2.2.2
  omega

theorem two_pow_1098_lt_limb {cfg : BkzConfig} {j : Nat} (hj : j ≤ cfg.maxDim) :
    (2 : Int) ^ (1098 * j) < 2 ^ (32 * detLimbBound cfg) := by
  have hexp : 1098 * j < 32 * detLimbBound cfg := by
    unfold detLimbBound; omega
  exact pow_lt_pow_right₀ (by norm_num) hexp

/-! ## Telescoped RV64 Weights & Exact Equivalence with `BlockEnumeration` -/

def rvPrefixProd {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (_hstop : stop ≤ n) (u : Nat) : Int :=
  ∏ v ∈ Finset.range u,
    if h : pos + v ≤ n then (sState.d.get ⟨pos + v, by omega⟩ : Int) else 1

def rvSuffixAcc {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (stop : Nat) (_hstop : stop ≤ n) (r : Nat) : Int :=
  ∏ j ∈ Finset.range r,
    if h : stop - j ≤ n then (sState.d.get ⟨stop - j, by omega⟩ : Int) else 1

def rvSuffixProd {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (u : Nat) : Int :=
  rvSuffixAcc sState stop hstop (stop - pos - 1 - u)

def rvWeight {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - pos)) : Int :=
  rvPrefixProd sState pos stop hstop u.val * rvSuffixProd sState pos stop hstop u.val

def rvTelFactor {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) : Int :=
  ∏ v ∈ Finset.univ.filter (fun v : Fin (stop - pos) => 0 < v.val),
    blockD0 sState pos stop hstop v

def rvSuffixNorm {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (r : Nat) (z : Fin (stop - pos) → Int) : Int :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (stop - pos) => r ≤ u.val),
    rvWeight sState pos stop hstop u * (blockNumer sState pos stop hstop z u) ^ 2

def rvClearedNorm {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int) : Int :=
  ∑ u : Fin (stop - pos),
    rvWeight sState pos stop hstop u * (blockNumer sState pos stop hstop z u) ^ 2

theorem rvPrefixProd_zero {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) :
    rvPrefixProd sState pos stop hstop 0 = 1 := by
  simp [rvPrefixProd]

theorem rvPrefixProd_succ {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) {u : Nat} (hu : pos + u ≤ n) :
    rvPrefixProd sState pos stop hstop (u + 1) =
      rvPrefixProd sState pos stop hstop u * (sState.d.get ⟨pos + u, by omega⟩ : Int) := by
  unfold rvPrefixProd
  rw [Finset.prod_range_succ, dite_eq_left hu]

theorem rvSuffixAcc_zero {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (stop : Nat) (hstop : stop ≤ n) :
    rvSuffixAcc sState stop hstop 0 = 1 := by
  simp [rvSuffixAcc]

theorem rvSuffixAcc_succ {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (stop : Nat) (hstop : stop ≤ n) (r : Nat) :
    rvSuffixAcc sState stop hstop (r + 1) =
      rvSuffixAcc sState stop hstop r * (sState.d.get ⟨stop - r, by omega⟩ : Int) := by
  unfold rvSuffixAcc
  rw [Finset.prod_range_succ, dite_eq_left (by omega)]

theorem rvSuffixProd_top {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) :
    rvSuffixProd sState pos stop hstop (stop - pos - 1) = 1 := by
  simp [rvSuffixProd, rvSuffixAcc]

theorem rvSuffixProd_eq_prod_gt {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - pos)) :
    rvSuffixProd sState pos stop hstop u.val =
      ∏ v ∈ Finset.univ.filter (fun v : Fin (stop - pos) => u.val < v.val),
        blockD1 sState pos stop hstop v := by
  unfold rvSuffixProd rvSuffixAcc
  refine Finset.prod_bij (fun j hj => (⟨stop - pos - 1 - j, by rw [Finset.mem_range] at hj; omega⟩ : Fin (stop - pos)))
    ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · intro v hv; rw [Finset.mem_filter] at hv; refine ⟨stop - pos - 1 - v.val, by rw [Finset.mem_range]; omega, ?_⟩
    ext; dsimp; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [dite_eq_left (by omega)]
    unfold blockD1; congr 2; ext; dsimp; omega

theorem rvPrefixProd_eq_prod_lt {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - pos)) :
    rvPrefixProd sState pos stop hstop u.val =
      ∏ v ∈ Finset.univ.filter (fun v : Fin (stop - pos) => v.val < u.val),
        blockD0 sState pos stop hstop v := by
  unfold rvPrefixProd
  refine Finset.prod_bij (fun j hj => (⟨j, by rw [Finset.mem_range] at hj; omega⟩ : Fin (stop - pos)))
    ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
  · intro j₁ _ j₂ _ heq; exact congrArg Fin.val heq
  · intro v hv; rw [Finset.mem_filter] at hv; exact ⟨v.val, by rw [Finset.mem_range]; exact hv.2, by ext; rfl⟩
  · intro j hj; rw [Finset.mem_range] at hj; rw [dite_eq_left (by omega)]; rfl

theorem rvTelFactor_pos {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hstop : stop ≤ n) :
    0 < rvTelFactor sState pos stop hstop :=
  Finset.prod_pos fun v _ => blockD0_pos sState hvalid hind pos stop hstop v

theorem rvWeight_pos {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - pos)) :
    0 < rvWeight sState pos stop hstop u := by
  unfold rvWeight
  rw [rvPrefixProd_eq_prod_lt, rvSuffixProd_eq_prod_gt]
  exact mul_pos
    (Finset.prod_pos fun v _ => blockD0_pos sState hvalid hind pos stop hstop v)
    (Finset.prod_pos fun v _ => blockD1_pos sState hvalid hind pos stop hstop v)

/-- Key telescoping identity: `rvTelFactor * rvWeight u = blockWeight u`. -/
theorem rvTelFactor_mul_rvWeight {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - pos)) :
    rvTelFactor sState pos stop hstop * rvWeight sState pos stop hstop u =
      blockWeight sState pos stop hstop u := by
  let s := stop - pos
  let fLt : Finset (Fin s) := Finset.univ.filter (fun v : Fin s => v.val < u.val)
  let fGt : Finset (Fin s) := Finset.univ.filter (fun v : Fin s => u.val < v.val)
  have hdisj : Disjoint fLt fGt := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [fLt, fGt, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2; omega
  have hunion : Finset.univ.erase u = fLt ∪ fGt := by
    ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      fLt, fGt, Finset.mem_filter, true_and]; omega
  have hbw : blockWeight sState pos stop hstop u =
      (∏ v ∈ fLt, blockD0 sState pos stop hstop v) *
      (∏ v ∈ fLt, blockD1 sState pos stop hstop v) *
      ((∏ v ∈ fGt, blockD0 sState pos stop hstop v) *
       (∏ v ∈ fGt, blockD1 sState pos stop hstop v)) := by
    unfold blockWeight blockDenom
    rw [hunion, Finset.prod_union hdisj, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  let fMid : Finset (Fin s) := Finset.univ.filter (fun w : Fin s => 0 < w.val ∧ w.val ≤ u.val)
  have hdisj2 : Disjoint fMid fGt := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [fMid, fGt, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2; omega
  have htel_split : Finset.univ.filter (fun w : Fin s => 0 < w.val) = fMid ∪ fGt := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, fMid, fGt]; omega
  have hshift : ∏ v ∈ fLt, blockD1 sState pos stop hstop v =
      ∏ w ∈ fMid, blockD0 sState pos stop hstop w := by
    refine Finset.prod_bij
      (fun v hv => (⟨v.val + 1, by simp only [fLt, Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega⟩ : Fin s))
      ?_ ?_ ?_ ?_
    · intro v hv; simp only [fLt, fMid, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega
    · intro v₁ _ v₂ _ heq; have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
    · intro w hw; simp only [fMid, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨⟨w.val - 1, by omega⟩, by simp only [fLt, Finset.mem_filter, Finset.mem_univ, true_and]; omega, ?_⟩
      ext; dsimp; omega
    · intro v _; unfold blockD0 blockD1; congr 2
  have htel : rvTelFactor sState pos stop hstop =
      (∏ v ∈ fLt, blockD1 sState pos stop hstop v) *
      (∏ v ∈ fGt, blockD0 sState pos stop hstop v) := by
    unfold rvTelFactor; rw [htel_split, Finset.prod_union hdisj2, hshift]
  rw [hbw, htel, rvWeight, rvPrefixProd_eq_prod_lt, rvSuffixProd_eq_prod_gt]; ring

theorem rvTelFactor_mul_rvSuffixNorm {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (r : Nat) (z : Fin (stop - pos) → Int) :
    rvTelFactor sState pos stop hstop * rvSuffixNorm sState pos stop hstop r z =
      suffixClearedNorm sState pos stop hstop r z := by
  unfold rvSuffixNorm suffixClearedNorm
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_assoc, rvTelFactor_mul_rvWeight]

theorem rvTelFactor_mul_rvClearedNorm {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int) :
    rvTelFactor sState pos stop hstop * rvClearedNorm sState pos stop hstop z =
      blockClearedNorm sState pos stop hstop z := by
  unfold rvClearedNorm blockClearedNorm
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_assoc, rvTelFactor_mul_rvWeight]

theorem rvClearedNorm_lt_iff {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hstop : stop ≤ n) (z₁ z₂ : Fin (stop - pos) → Int) :
    rvClearedNorm sState pos stop hstop z₁ < rvClearedNorm sState pos stop hstop z₂ ↔
      blockClearedNorm sState pos stop hstop z₁ < blockClearedNorm sState pos stop hstop z₂ := by
  have ht := rvTelFactor_pos sState hvalid hind pos stop hstop
  rw [← rvTelFactor_mul_rvClearedNorm sState pos stop hstop z₁,
      ← rvTelFactor_mul_rvClearedNorm sState pos stop hstop z₂]
  exact (mul_lt_mul_iff_right₀ ht).symm

theorem rvClearedNorm_le_iff {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hstop : stop ≤ n) (z₁ z₂ : Fin (stop - pos) → Int) :
    rvClearedNorm sState pos stop hstop z₁ ≤ rvClearedNorm sState pos stop hstop z₂ ↔
      blockClearedNorm sState pos stop hstop z₁ ≤ blockClearedNorm sState pos stop hstop z₂ := by
  have ht := rvTelFactor_pos sState hvalid hind pos stop hstop
  rw [← rvTelFactor_mul_rvClearedNorm sState pos stop hstop z₁,
      ← rvTelFactor_mul_rvClearedNorm sState pos stop hstop z₂]
  exact (mul_le_mul_iff_right₀ ht).symm

theorem rvClearedNorm_unit0 {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ n) :
    rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) =
      rvWeight sState pos stop hstop ⟨0, by omega⟩ *
        (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 := by
  have ht := (rvTelFactor_pos sState hvalid hind pos stop hstop).ne'
  apply mul_left_cancel₀ ht
  rw [rvTelFactor_mul_rvClearedNorm, blockClearedNorm_unit0 sState pos stop hpos hstop,
    ← mul_assoc, rvTelFactor_mul_rvWeight]

theorem blockNumer_neg {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) :
    blockNumer sState pos stop hstop (fun i => -z i) u =
      -(blockNumer sState pos stop hstop z u) := by
  unfold blockNumer blockTailSum; simp only [mul_neg, Finset.sum_neg_distrib]; ring

theorem rvClearedNorm_neg {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int) :
    rvClearedNorm sState pos stop hstop (fun i => -z i) =
      rvClearedNorm sState pos stop hstop z := by
  unfold rvClearedNorm; refine Finset.sum_congr rfl fun u _ => ?_; rw [blockNumer_neg, neg_sq]

theorem rvSuffixNorm_top {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int) :
    rvSuffixNorm sState pos stop hstop (stop - pos) z = 0 := by
  unfold rvSuffixNorm
  have hempty : Finset.univ.filter (fun u : Fin (stop - pos) => stop - pos ≤ u.val) = ∅ := by
    ext u; simp; omega
  rw [hempty, Finset.sum_empty]

theorem rvSuffixNorm_zero {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int) :
    rvSuffixNorm sState pos stop hstop 0 z = rvClearedNorm sState pos stop hstop z := by
  unfold rvSuffixNorm rvClearedNorm
  have hall : Finset.univ.filter (fun u : Fin (stop - pos) => 0 ≤ u.val) = Finset.univ := by ext u; simp
  rw [hall]

theorem rvSuffixNorm_step {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (u : Nat) (hu : u < stop - pos)
    (z : Fin (stop - pos) → Int) :
    rvSuffixNorm sState pos stop hstop u z =
      rvSuffixNorm sState pos stop hstop (u + 1) z +
        rvWeight sState pos stop hstop ⟨u, hu⟩ *
          (blockNumer sState pos stop hstop z ⟨u, hu⟩) ^ 2 := by
  unfold rvSuffixNorm
  let uFin : Fin (stop - pos) := ⟨u, hu⟩
  have hsplit :
      Finset.univ.filter (fun v : Fin (stop - pos) => u ≤ v.val) =
        insert uFin (Finset.univ.filter (fun v : Fin (stop - pos) => u + 1 ≤ v.val)) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, uFin]; omega
  have hnotmem : uFin ∉ Finset.univ.filter (fun v : Fin (stop - pos) => u + 1 ≤ v.val) := by simp [uFin]
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

theorem rvSuffixNorm_congr {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (r : Nat)
    {z₁ z₂ : Fin (stop - pos) → Int}
    (hagree : ∀ t : Fin (stop - pos), r ≤ t.val → z₁ t = z₂ t) :
    rvSuffixNorm sState pos stop hstop r z₁ = rvSuffixNorm sState pos stop hstop r z₂ := by
  unfold rvSuffixNorm
  refine Finset.sum_congr rfl fun u hu => ?_
  have hru : r ≤ u.val := (Finset.mem_filter.mp hu).2
  have hnum : blockNumer sState pos stop hstop z₁ u = blockNumer sState pos stop hstop z₂ u := by
    unfold blockNumer
    rw [hagree u hru, blockTailSum_congr_suffix sState pos stop hstop u (fun t ht => hagree t (by omega))]
  rw [hnum]

theorem rvSuffixNorm_nonneg {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hstop : stop ≤ n) (r : Nat) (z : Fin (stop - pos) → Int) :
    0 ≤ rvSuffixNorm sState pos stop hstop r z :=
  Finset.sum_nonneg fun u _ => mul_nonneg (rvWeight_pos sState hvalid hind pos stop hstop u).le (sq_nonneg _)

theorem rvSuffixNorm_le_rvClearedNorm {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hstop : stop ≤ n) (r : Nat) (z : Fin (stop - pos) → Int) :
    rvSuffixNorm sState pos stop hstop r z ≤ rvClearedNorm sState pos stop hstop z := by
  have ht := rvTelFactor_pos sState hvalid hind pos stop hstop
  rw [← mul_le_mul_iff_right₀ ht, rvTelFactor_mul_rvSuffixNorm, rvTelFactor_mul_rvClearedNorm]
  exact suffixClearedNorm_le_blockClearedNorm sState hvalid hind pos stop hstop r z

/-! ## Determinant, Nu, and Weight Limb Bounds under `Boundary` + `isLLLReduced` -/

theorem natAbs_lt_two_pow_of_pos_lt {x : Int} {e : Nat} (hp : 0 < x) (hlt : x < (2 : Int) ^ e) :
    x.natAbs < 2 ^ e := by
  have h1 : (x.natAbs : Int) = x := Int.natAbs_of_nonneg hp.le
  have h2 : (x.natAbs : Int) < ((2 ^ e : Nat) : Int) := by
    rw [h1]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlt
  exact_mod_cast h2

theorem natAbs_lt_two_pow_of_nonneg_lt {x : Int} {e : Nat} (hn : 0 ≤ x) (hlt : x < (2 : Int) ^ e) :
    x.natAbs < 2 ^ e := by
  have h1 : (x.natAbs : Int) = x := Int.natAbs_of_nonneg hn
  have h2 : (x.natAbs : Int) < ((2 ^ e : Nat) : Int) := by
    rw [h1]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlt
  exact_mod_cast h2

theorem det_natAbs_lt_limb {cfg : BkzConfig} {k : Nat} {sState : Hex.Internal.LLLState k k}
    (hk : k ≤ cfg.maxDim) (hb : TargetBounds.Boundary sState) (j : Fin (k + 1)) :
    ((sState.d.get j : Int)).natAbs < 2 ^ (32 * detLimbBound cfg) := by
  have hd := hb.determinant j
  exact natAbs_lt_two_pow_of_pos_lt hd.1 (lt_of_le_of_lt hd.2 (two_pow_1098_lt_limb (by omega)))

theorem nu_abs_le_half_det {k : Nat} {sState : Hex.Internal.LLLState k k} {δ : Rat}
    (hb : TargetBounds.Boundary sState)
    (hred : Hex.isLLLReduced sState.b δ (1 / 2))
    (i j : Fin k) (hlt : j.val < i.val) :
    2 * |((sState.ν.getRow i).get j)| ≤ (sState.d.get ⟨j.val + 1, by omega⟩ : Int) := by
  have hμ := hred.1 i.val j.val i.isLt hlt
  have hν_eq : (((sState.ν.getRow i).get j : Int) : Rat) =
      (sState.d.get ⟨j.val + 1, by omega⟩ : Rat) *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b) i j :=
    HexLLLTheory.lllState_ν_eq_coeffs sState hb.valid i.val j.val i.isLt j.isLt hlt
  have hd_pos : (0 : Rat) < (sState.d.get ⟨j.val + 1, by omega⟩ : Rat) := by
    exact_mod_cast (hb.determinant ⟨j.val + 1, by omega⟩).1
  have hμ_sq : (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b) i j) ^ 2 ≤ (1 / 2 : Rat) ^ 2 := by
    change ((Hex.GramSchmidt.Int.coeffs sState.b)[i][j]) ^ 2 ≤ _; rw [pow_two, pow_two]; exact hμ
  have hν_sq : ((((sState.ν.getRow i).get j : Int) : Rat) * 2) ^ 2 ≤
      ((sState.d.get ⟨j.val + 1, by omega⟩ : Rat)) ^ 2 := by
    rw [hν_eq]
    have hmul : ((sState.d.get ⟨j.val + 1, by omega⟩ : Rat) *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b) i j * 2) ^ 2 =
      ((sState.d.get ⟨j.val + 1, by omega⟩ : Rat)) ^ 2 *
        (4 * (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b) i j) ^ 2) := by ring
    rw [hmul]
    have h4 : 4 * (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b) i j) ^ 2 ≤ 1 := by
      linarith [show (1 / 2 : Rat) ^ 2 = 1 / 4 by norm_num]
    nlinarith [sq_nonneg (sState.d.get ⟨j.val + 1, by omega⟩ : Rat)]
  have hrat : |(2 * (((sState.ν.getRow i).get j : Int) : Rat))| ≤ (sState.d.get ⟨j.val + 1, by omega⟩ : Rat) := by
    nlinarith [sq_abs (2 * (((sState.ν.getRow i).get j : Int) : Rat)),
               abs_nonneg (2 * (((sState.ν.getRow i).get j : Int) : Rat))]
  have hcast : ((2 * |((sState.ν.getRow i).get j)| : Int) : Rat) ≤
      ((sState.d.get ⟨j.val + 1, by omega⟩ : Int) : Rat) := by
    have h2 : |2 * (((sState.ν.getRow i).get j : Int) : Rat)| =
        2 * |(((sState.ν.getRow i).get j : Int) : Rat)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : Rat) < 2)]
    rw [h2] at hrat
    simpa only [Int.cast_mul, Int.cast_abs, Int.cast_ofNat, Int.cast_natCast] using hrat
  exact_mod_cast hcast

theorem nu_natAbs_lt_limb {cfg : BkzConfig} {k : Nat} {sState : Hex.Internal.LLLState k k} {δ : Rat}
    (hk : k ≤ cfg.maxDim) (hb : TargetBounds.Boundary sState)
    (hred : Hex.isLLLReduced sState.b δ (1 / 2))
    (i j : Fin k) (hlt : j.val < i.val) :
    ((sState.ν.getRow i).get j).natAbs < 2 ^ (32 * detLimbBound cfg) := by
  have h1 := nu_abs_le_half_det hb hred i j hlt
  have h2 := det_natAbs_lt_limb hk hb ⟨j.val + 1, by omega⟩
  have h3 : (|((sState.ν.getRow i).get j)| : Int) = (((sState.ν.getRow i).get j).natAbs : Int) :=
    Int.abs_eq_natAbs _
  have h4 : (sState.d.get ⟨j.val + 1, by omega⟩ : Int) =
      (((sState.d.get ⟨j.val + 1, by omega⟩ : Int)).natAbs : Int) := by
    rw [Int.natAbs_of_nonneg (Nat.cast_nonneg _)]
  rw [h3, h4] at h1
  have h5 : 2 * ((sState.ν.getRow i).get j).natAbs ≤ ((sState.d.get ⟨j.val + 1, by omega⟩ : Int)).natAbs := by
    exact_mod_cast h1
  omega

private theorem prod_range_le_pow {f : Nat → Int} {m B : Nat}
    (hB : 0 < B) (hf : ∀ i < m, 0 < f i ∧ f i < (B : Int)) :
    0 < ∏ i ∈ Finset.range m, f i ∧
    (∏ i ∈ Finset.range m, f i ≤ (B : Int) ^ m) ∧
    (0 < m → ∏ i ∈ Finset.range m, f i < (B : Int) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ⟨hp, hle, _⟩ := ih (fun i hi => hf i (by omega))
    have ⟨hfm_pos, hfm_lt⟩ := hf m (by omega)
    rw [Finset.prod_range_succ, pow_succ]
    have hlt : (∏ i ∈ Finset.range m, f i) * f m < (B : Int) ^ m * (B : Int) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hfm_pos.le)
        (mul_lt_mul_of_pos_left hfm_lt (pow_pos (by exact_mod_cast hB) m))
    exact ⟨mul_pos hp hfm_pos, hlt.le, fun _ => hlt⟩

theorem rvPrefixProd_bounds {cfg : BkzConfig} {k pos stop : Nat}
    {sState : Hex.Internal.LLLState k k}
    (hk : k ≤ cfg.maxDim) (hstop : stop ≤ k) (hb : TargetBounds.Boundary sState)
    (u : Nat) (hu : u ≤ stop - pos) :
    0 < rvPrefixProd sState pos stop hstop u ∧
    rvPrefixProd sState pos stop hstop u ≤ (2 : Int) ^ (32 * (u * detLimbBound cfg)) ∧
    (0 < u → rvPrefixProd sState pos stop hstop u < (2 : Int) ^ (32 * (u * detLimbBound cfg))) := by
  have h := prod_range_le_pow (m := u) (B := 2 ^ (32 * detLimbBound cfg)) (by positivity)
    (f := fun v => if h : pos + v ≤ k then (sState.d.get ⟨pos + v, by omega⟩ : Int) else 1)
    (fun v hv => by
      rw [dite_eq_left (by omega)]
      have hd := (hb.determinant ⟨pos + v, by omega⟩).1
      have hlt := det_natAbs_lt_limb hk hb ⟨pos + v, by omega⟩
      refine ⟨hd, ?_⟩
      have hcast : (((sState.d.get ⟨pos + v, by omega⟩ : Int)).natAbs : Int) <
          ((2 ^ (32 * detLimbBound cfg) : Nat) : Int) := by exact_mod_cast hlt
      rw [Int.natAbs_of_nonneg (Nat.cast_nonneg _)] at hcast
      exact hcast)
  have hpow : (((2 ^ (32 * detLimbBound cfg) : Nat) : Int) ^ u) =
      (2 : Int) ^ (32 * (u * detLimbBound cfg)) := by
    push_cast; rw [← pow_mul]; congr 1; ring
  rw [hpow] at h; exact h

theorem rvSuffixAcc_bounds {cfg : BkzConfig} {k pos stop : Nat}
    {sState : Hex.Internal.LLLState k k}
    (hk : k ≤ cfg.maxDim) (hstop : stop ≤ k) (hb : TargetBounds.Boundary sState)
    (r : Nat) (_hr : r ≤ stop - pos - 1) :
    0 < rvSuffixAcc sState stop hstop r ∧
    rvSuffixAcc sState stop hstop r ≤ (2 : Int) ^ (32 * (r * detLimbBound cfg)) ∧
    (0 < r → rvSuffixAcc sState stop hstop r < (2 : Int) ^ (32 * (r * detLimbBound cfg))) := by
  have h := prod_range_le_pow (m := r) (B := 2 ^ (32 * detLimbBound cfg)) (by positivity)
    (f := fun j => if h : stop - j ≤ k then (sState.d.get ⟨stop - j, by omega⟩ : Int) else 1)
    (fun j hj => by
      rw [dite_eq_left (by omega)]
      have hd := (hb.determinant ⟨stop - j, by omega⟩).1
      have hlt := det_natAbs_lt_limb hk hb ⟨stop - j, by omega⟩
      refine ⟨hd, ?_⟩
      have hcast : (((sState.d.get ⟨stop - j, by omega⟩ : Int)).natAbs : Int) <
          ((2 ^ (32 * detLimbBound cfg) : Nat) : Int) := by exact_mod_cast hlt
      rw [Int.natAbs_of_nonneg (Nat.cast_nonneg _)] at hcast
      exact hcast)
  have hpow : (((2 ^ (32 * detLimbBound cfg) : Nat) : Int) ^ r) =
      (2 : Int) ^ (32 * (r * detLimbBound cfg)) := by
    push_cast; rw [← pow_mul]; congr 1; ring
  rw [hpow] at h; exact h

theorem rvWeight_bounds {cfg : BkzConfig} {k pos stop : Nat}
    {sState : Hex.Internal.LLLState k k}
    (hk : k ≤ cfg.maxDim) (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k)
    (hb : TargetBounds.Boundary sState) (u : Fin (stop - pos)) :
    0 < rvWeight sState pos stop hstop u ∧
    rvWeight sState pos stop hstop u < (2 : Int) ^ (32 * ((stop - pos - 1) * detLimbBound cfg)) := by
  have hp := rvPrefixProd_bounds (pos := pos) hk hstop hb u.val (by have := u.isLt; omega)
  have hs := rvSuffixAcc_bounds (pos := pos) hk hstop hb (stop - pos - 1 - u.val) (by omega)
  unfold rvWeight rvSuffixProd
  refine ⟨mul_pos hp.1 hs.1, ?_⟩
  have hmul : rvPrefixProd sState pos stop hstop u.val *
      rvSuffixAcc sState stop hstop (stop - pos - 1 - u.val) <
      (2 : Int) ^ (32 * (u.val * detLimbBound cfg)) *
      (2 : Int) ^ (32 * ((stop - pos - 1 - u.val) * detLimbBound cfg)) := by
    by_cases hu0 : 0 < u.val
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hp.2.2 hu0) hs.1)
        (mul_le_mul_of_nonneg_left hs.2.1 (by positivity))
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp.2.1 hs.1.le)
        (mul_lt_mul_of_pos_left (hs.2.2 (by omega)) (by positivity))
  rw [← pow_add] at hmul
  have hexp : 32 * (u.val * detLimbBound cfg) +
      32 * ((stop - pos - 1 - u.val) * detLimbBound cfg) =
      32 * ((stop - pos - 1) * detLimbBound cfg) := by
    have hu : u.val + (stop - pos - 1 - u.val) = stop - pos - 1 := by omega
    calc 32 * (u.val * detLimbBound cfg) + 32 * ((stop - pos - 1 - u.val) * detLimbBound cfg)
        = 32 * ((u.val + (stop - pos - 1 - u.val)) * detLimbBound cfg) := by ring
      _ = 32 * ((stop - pos - 1) * detLimbBound cfg) := by rw [hu]
  rwa [hexp] at hmul

theorem rvInitNorm_bounds {cfg : BkzConfig} {k pos stop : Nat}
    {sState : Hex.Internal.LLLState k k}
    (hk : k ≤ cfg.maxDim) (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k)
    (hb : TargetBounds.Boundary sState) :
    0 < rvWeight sState pos stop hstop ⟨0, by omega⟩ *
        (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 ∧
    rvWeight sState pos stop hstop ⟨0, by omega⟩ *
        (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 <
      (2 : Int) ^ (32 * ((stop - pos + 1) * detLimbBound cfg)) := by
  have hw := rvWeight_bounds hk hpos hstop hb ⟨0, by omega⟩
  have hd_pos : 0 < blockD1 sState pos stop hstop ⟨0, by omega⟩ :=
    blockD1_pos sState hb.valid hb.independent pos stop hstop ⟨0, by omega⟩
  have hd_lt_nat := det_natAbs_lt_limb hk hb ⟨pos + 1, by omega⟩
  have hd_lt : blockD1 sState pos stop hstop ⟨0, by omega⟩ < (2 : Int) ^ (32 * detLimbBound cfg) := by
    unfold blockD1
    have hcast : (((sState.d.get ⟨pos + 1, by omega⟩ : Int)).natAbs : Int) <
        ((2 ^ (32 * detLimbBound cfg) : Nat) : Int) := by exact_mod_cast hd_lt_nat
    rw [Int.natAbs_of_nonneg (Nat.cast_nonneg _)] at hcast
    simpa only [Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hsq_pos : 0 < (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 := sq_pos_of_pos hd_pos
  have hsq_lt : (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 <
      (2 : Int) ^ (32 * (2 * detLimbBound cfg)) := by
    have h1 : (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 <
        ((2 : Int) ^ (32 * detLimbBound cfg)) ^ 2 :=
      pow_lt_pow_left₀ hd_lt hd_pos.le (by decide)
    rw [← pow_mul] at h1
    have hexp : 32 * detLimbBound cfg * 2 = 32 * (2 * detLimbBound cfg) := by ring
    rwa [hexp] at h1
  refine ⟨mul_pos hw.1 hsq_pos, ?_⟩
  have hmul : rvWeight sState pos stop hstop ⟨0, by omega⟩ *
      (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 <
      (2 : Int) ^ (32 * ((stop - pos - 1) * detLimbBound cfg)) *
      (2 : Int) ^ (32 * (2 * detLimbBound cfg)) :=
    mul_lt_mul'' hw.2 hsq_lt hw.1.le hsq_pos.le
  rw [← pow_add] at hmul
  have hexp : 32 * ((stop - pos - 1) * detLimbBound cfg) + 32 * (2 * detLimbBound cfg) =
      32 * ((stop - pos + 1) * detLimbBound cfg) := by
    have hs : stop - pos - 1 + 2 = stop - pos + 1 := by omega
    calc 32 * ((stop - pos - 1) * detLimbBound cfg) + 32 * (2 * detLimbBound cfg)
        = 32 * ((stop - pos - 1 + 2) * detLimbBound cfg) := by ring
      _ = 32 * ((stop - pos + 1) * detLimbBound cfg) := by rw [hs]
  rwa [hexp] at hmul

/-! ## Shared Context, Frame Predicates & Opaque Step Combinators -/

structure EnumCtx (cfg : BkzConfig) (L : Nat) (regions : Option MemoryRegions)
    (heap k pos stop : Nat) (sState : Hex.Internal.LLLState k k) : Prop where
  cfgValid : cfg.valid
  LPos : 0 < L
  LLe : L ≤ detLimbBound cfg
  kLe : k ≤ cfg.maxDim
  posLt : pos + 2 ≤ stop
  stopLe : stop ≤ k
  sLe : stop - pos ≤ cfg.beta
  boundary : TargetBounds.Boundary sState
  detBound : ∀ j : Fin (k + 1), j.val ≤ stop → ((sState.d.get j : Int)).natAbs < 2 ^ (32 * L)
  reduced : Hex.isLLLReduced sState.b (99 / 100) (1 / 2)
  acc : BkzAccess cfg (bkzImage cfg) regions heap

theorem EnumCtx.s_ge_two {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) : 2 ≤ stop - pos := by
  have := ctx.posLt; omega

theorem EnumCtx.beta_le_512 {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) : cfg.beta ≤ 1024 :=
  le_trans ctx.cfgValid.2.2.2.1 ctx.cfgValid.2.1

theorem EnumCtx.maxDim_le_512 {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) : cfg.maxDim ≤ 1024 :=
  ctx.cfgValid.2.1

theorem EnumCtx.heap_base_space {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) : heap + scratchBytes ≤ 2 ^ 64 := by
  have := ctx.acc.space; have := scratchBytes_le_total cfg; omega

theorem EnumCtx.L_le_35137 {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) : L ≤ 35137 :=
  ctx.LLe.trans (detLimbBound_le_35137 ctx.maxDim_le_512)

theorem EnumCtx.capW_ge_L {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) :
    (cfg.beta - 1) * L + 8 ≤ cfg.capW := by
  have h1 := capW_ge ctx.maxDim_le_512
  have h2 := Nat.mul_le_mul_left (cfg.beta - 1) ctx.LLe
  omega

theorem EnumCtx.capP_ge_L {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) :
    (cfg.beta + 1) * L + 24 ≤ cfg.capP := by
  have h1 := capP_ge ctx.maxDim_le_512
  have h2 := Nat.mul_le_mul_left (cfg.beta + 1) ctx.LLe
  omega

theorem EnumCtx.capC_ge_L {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) :
    L + 16 ≤ cfg.capC := by
  have h1 := capC_ge ctx.maxDim_le_512
  have h2 := ctx.LLe
  omega

theorem EnumCtx.nu_natAbs_lt_L {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState)
    (i j : Fin k) (hlt : j.val < i.val) (hj : j.val + 1 ≤ stop) :
    ((sState.ν.getRow i).get j).natAbs < 2 ^ (32 * L) := by
  have h1 := nu_abs_le_half_det ctx.boundary ctx.reduced i j hlt
  have h2 := ctx.detBound ⟨j.val + 1, by omega⟩ hj
  have h3 : (|((sState.ν.getRow i).get j)| : Int) = (((sState.ν.getRow i).get j).natAbs : Int) :=
    Int.abs_eq_natAbs _
  have h4 : (sState.d.get ⟨j.val + 1, by omega⟩ : Int) =
      (((sState.d.get ⟨j.val + 1, by omega⟩ : Int)).natAbs : Int) := by
    rw [Int.natAbs_of_nonneg (Nat.cast_nonneg _)]
  rw [h3, h4] at h1
  have h5 : 2 * ((sState.ν.getRow i).get j).natAbs ≤ ((sState.d.get ⟨j.val + 1, by omega⟩ : Int)).natAbs := by
    exact_mod_cast h1
  omega

theorem EnumCtx.rvPrefixProd_bounds_L {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState)
    (u : Nat) (hu : u ≤ stop - pos) :
    0 < rvPrefixProd sState pos stop ctx.stopLe u ∧
    rvPrefixProd sState pos stop ctx.stopLe u ≤ (2 : Int) ^ (32 * (u * L)) ∧
    (0 < u → rvPrefixProd sState pos stop ctx.stopLe u < (2 : Int) ^ (32 * (u * L))) := by
  have h := prod_range_le_pow (m := u) (B := 2 ^ (32 * L)) (by positivity)
    (f := fun v => if h : pos + v ≤ k then (sState.d.get ⟨pos + v, by omega⟩ : Int) else 1)
    (fun v hv => by
      rw [dite_eq_left (by have := ctx.stopLe; omega)]
      have hd := (ctx.boundary.determinant ⟨pos + v, by have := ctx.stopLe; omega⟩).1
      have hlt := ctx.detBound ⟨pos + v, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
      refine ⟨hd, ?_⟩
      have hcast : (((sState.d.get ⟨pos + v, by have := ctx.stopLe; omega⟩ : Int)).natAbs : Int) <
          ((2 ^ (32 * L) : Nat) : Int) := by exact_mod_cast hlt
      rw [Int.natAbs_of_nonneg (Nat.cast_nonneg _)] at hcast
      exact hcast)
  have hpow : (((2 ^ (32 * L) : Nat) : Int) ^ u) = (2 : Int) ^ (32 * (u * L)) := by
    push_cast; rw [← pow_mul]; congr 1; ring
  rw [hpow] at h; exact h

theorem EnumCtx.rvSuffixAcc_bounds_L {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState)
    (r : Nat) (hr : r ≤ stop - pos - 1) :
    0 < rvSuffixAcc sState stop ctx.stopLe r ∧
    rvSuffixAcc sState stop ctx.stopLe r ≤ (2 : Int) ^ (32 * (r * L)) ∧
    (0 < r → rvSuffixAcc sState stop ctx.stopLe r < (2 : Int) ^ (32 * (r * L))) := by
  have h := prod_range_le_pow (m := r) (B := 2 ^ (32 * L)) (by positivity)
    (f := fun j => if h : stop - j ≤ k then (sState.d.get ⟨stop - j, by omega⟩ : Int) else 1)
    (fun j hj => by
      rw [dite_eq_left (by have := ctx.stopLe; omega)]
      have hd := (ctx.boundary.determinant ⟨stop - j, by have := ctx.stopLe; omega⟩).1
      have hlt := ctx.detBound ⟨stop - j, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
      refine ⟨hd, ?_⟩
      have hcast : (((sState.d.get ⟨stop - j, by have := ctx.stopLe; omega⟩ : Int)).natAbs : Int) <
          ((2 ^ (32 * L) : Nat) : Int) := by exact_mod_cast hlt
      rw [Int.natAbs_of_nonneg (Nat.cast_nonneg _)] at hcast
      exact hcast)
  have hpow : (((2 ^ (32 * L) : Nat) : Int) ^ r) = (2 : Int) ^ (32 * (r * L)) := by
    push_cast; rw [← pow_mul]; congr 1; ring
  rw [hpow] at h; exact h

theorem EnumCtx.rvWeight_bounds_L {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState)
    (u : Fin (stop - pos)) :
    0 < rvWeight sState pos stop ctx.stopLe u ∧
    rvWeight sState pos stop ctx.stopLe u < (2 : Int) ^ (32 * ((stop - pos - 1) * L)) := by
  have hp := ctx.rvPrefixProd_bounds_L u.val (by have := u.isLt; omega)
  have hs := ctx.rvSuffixAcc_bounds_L (stop - pos - 1 - u.val) (by omega)
  unfold rvWeight rvSuffixProd
  refine ⟨mul_pos hp.1 hs.1, ?_⟩
  have hmul : rvPrefixProd sState pos stop ctx.stopLe u.val *
      rvSuffixAcc sState stop ctx.stopLe (stop - pos - 1 - u.val) <
      (2 : Int) ^ (32 * (u.val * L)) *
      (2 : Int) ^ (32 * ((stop - pos - 1 - u.val) * L)) := by
    by_cases hu0 : 0 < u.val
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hp.2.2 hu0) hs.1)
        (mul_le_mul_of_nonneg_left hs.2.1 (by positivity))
    · have := ctx.posLt
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp.2.1 hs.1.le)
        (mul_lt_mul_of_pos_left (hs.2.2 (by omega)) (by positivity))
  rw [← pow_add] at hmul
  have hexp : 32 * (u.val * L) + 32 * ((stop - pos - 1 - u.val) * L) = 32 * ((stop - pos - 1) * L) := by
    have hu : u.val + (stop - pos - 1 - u.val) = stop - pos - 1 := by have := u.isLt; omega
    calc 32 * (u.val * L) + 32 * ((stop - pos - 1 - u.val) * L)
        = 32 * ((u.val + (stop - pos - 1 - u.val)) * L) := by ring
      _ = 32 * ((stop - pos - 1) * L) := by rw [hu]
  rwa [hexp] at hmul

theorem EnumCtx.rvInitNorm_bounds_L {cfg L regions heap k pos stop sState}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) :
    0 < rvWeight sState pos stop ctx.stopLe ⟨0, by have := ctx.posLt; omega⟩ *
        (blockD1 sState pos stop ctx.stopLe ⟨0, by have := ctx.posLt; omega⟩) ^ 2 ∧
    rvWeight sState pos stop ctx.stopLe ⟨0, by have := ctx.posLt; omega⟩ *
        (blockD1 sState pos stop ctx.stopLe ⟨0, by have := ctx.posLt; omega⟩) ^ 2 <
      (2 : Int) ^ (32 * ((stop - pos + 1) * L)) := by
  have hpos := ctx.posLt
  have hw := ctx.rvWeight_bounds_L ⟨0, by omega⟩
  have hd_pos : 0 < blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩ :=
    blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe ⟨0, by omega⟩
  have hd_lt_nat := ctx.detBound ⟨pos + 1, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
  have hd_lt : blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩ < (2 : Int) ^ (32 * L) := by
    unfold blockD1
    have hcast : (((sState.d.get ⟨pos + 1, by have := ctx.stopLe; omega⟩ : Int)).natAbs : Int) <
        ((2 ^ (32 * L) : Nat) : Int) := by exact_mod_cast hd_lt_nat
    rw [Int.natAbs_of_nonneg (Nat.cast_nonneg _)] at hcast
    simpa only [Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hsq_pos : 0 < (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 := sq_pos_of_pos hd_pos
  have hsq_lt : (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 < (2 : Int) ^ (32 * (2 * L)) := by
    have h1 : (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 < ((2 : Int) ^ (32 * L)) ^ 2 :=
      pow_lt_pow_left₀ hd_lt hd_pos.le (by decide)
    rw [← pow_mul] at h1
    have hexp : 32 * L * 2 = 32 * (2 * L) := by ring
    rwa [hexp] at h1
  refine ⟨mul_pos hw.1 hsq_pos, ?_⟩
  have hmul : rvWeight sState pos stop ctx.stopLe ⟨0, by omega⟩ *
      (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 <
      (2 : Int) ^ (32 * ((stop - pos - 1) * L)) * (2 : Int) ^ (32 * (2 * L)) :=
    mul_lt_mul'' hw.2 hsq_lt hw.1.le hsq_pos.le
  rw [← pow_add] at hmul
  have hexp : 32 * ((stop - pos - 1) * L) + 32 * (2 * L) = 32 * ((stop - pos + 1) * L) := by
    have hs : stop - pos - 1 + 2 = stop - pos + 1 := by omega
    calc 32 * ((stop - pos - 1) * L) + 32 * (2 * L)
        = 32 * ((stop - pos - 1 + 2) * L) := by ring
      _ = 32 * ((stop - pos + 1) * L) := by rw [hs]
  rwa [hexp] at hmul

def BaseNonWideEq (c₁ c₂ : AnyCell → Int) : Prop :=
  ∀ c : Cell, c.kind ≠ .wide → c₂ (.base c) = c₁ (.base c)

theorem BaseNonWideEq.refl (c : AnyCell → Int) : BaseNonWideEq c c := fun _ _ => rfl
theorem BaseNonWideEq.trans {c₁ c₂ c₃ : AnyCell → Int}
    (h1 : BaseNonWideEq c₁ c₂) (h2 : BaseNonWideEq c₂ c₃) : BaseNonWideEq c₁ c₃ :=
  fun c hc => (h2 c hc).trans (h1 c hc)
theorem BaseNonWideEq.update_wide {c : AnyCell → Int} {j : Nat} {v : Int} :
    BaseNonWideEq c (updateMap c (.base ⟨.wide, j⟩) v) := by
  intro x hx; have hne : AnyCell.base x ≠ AnyCell.base ⟨.wide, j⟩ := by
    intro h; apply hx; exact congrArg Cell.kind (AnyCell.base.inj h)
  simp [updateMap, hne]
theorem BaseNonWideEq.update_bkz {c : AnyCell → Int} {bc : BkzCell} {v : Int} :
    BaseNonWideEq c (updateMap c (.bkz bc) v) := by
  intro x _; simp [updateMap]

def HasNativeBase {k : Nat} (cells : AnyCell → Int) (sState : Hex.Internal.LLLState k k) : Prop :=
  Controller64.NativeView (CellPlan64.project (fun c => cells (.base c))) sState ∧
  cells (.base ⟨.constant, 1⟩) = 1

theorem HasNativeBase.of_nonWideEq {k : Nat} {c₁ c₂ : AnyCell → Int}
    {sState : Hex.Internal.LLLState k k}
    (h : HasNativeBase c₁ sState) (heq : BaseNonWideEq c₁ c₂) :
    HasNativeBase c₂ sState :=
  ⟨⟨fun i j => (heq ⟨.basis, 1024 * i.val + j.val⟩ (show Kind.basis ≠ Kind.wide by decide)).trans (h.1.basis i j),
    fun i j hlt => (heq ⟨.nu, 1024 * i.val + j.val⟩ (show Kind.nu ≠ Kind.wide by decide)).trans (h.1.coefficient i j hlt),
    fun i => (heq ⟨.determinant, i.val⟩ (show Kind.determinant ≠ Kind.wide by decide)).trans (h.1.determinant i)⟩,
   (heq ⟨.constant, 1⟩ (show Kind.constant ≠ Kind.wide by decide)).trans h.2⟩

theorem HasNativeBase.det_eq {k : Nat} {cells : AnyCell → Int}
    {sState : Hex.Internal.LLLState k k}
    (h : HasNativeBase cells sState) (j : Nat) (hj : j ≤ k) :
    cells (.base ⟨.determinant, j⟩) = (sState.d.get ⟨j, by omega⟩ : Int) :=
  h.1.determinant ⟨j, by omega⟩

theorem HasNativeBase.nu_eq {k : Nat} {cells : AnyCell → Int}
    {sState : Hex.Internal.LLLState k k}
    (h : HasNativeBase cells sState) (i j : Nat) (hi : i < k) (hlt : j < i) :
    cells (.base ⟨.nu, 1024 * i + j⟩) = (sState.ν.getRow ⟨i, hi⟩).get ⟨j, by omega⟩ :=
  h.1.coefficient ⟨i, hi⟩ ⟨j, by omega⟩ hlt

def SlotsBelowEq (heap limit : Nat) (s t : State) : Prop :=
  ∀ slot < limit, t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)

theorem SlotsBelowEq.refl (heap limit : Nat) (s : State) : SlotsBelowEq heap limit s s := fun _ _ => rfl
theorem SlotsBelowEq.trans {heap limit : Nat} {s₁ s₂ s₃ : State}
    (h1 : SlotsBelowEq heap limit s₁ s₂) (h2 : SlotsBelowEq heap limit s₂ s₃) :
    SlotsBelowEq heap limit s₁ s₃ := fun slot hs => (h2 slot hs).trans (h1 slot hs)
theorem SlotsBelowEq.of_mem_eq {heap limit : Nat} {s t : State} (h : t.mem = s.mem) :
    SlotsBelowEq heap limit s t := fun slot _ => congrFun h (slotAddress heap slot)
theorem SlotsBelowEq.of_controlFrame {heap limit : Nat} {s t : State}
    (hlim : limit ≤ 64) (h : ControlFrame s t heap) : SlotsBelowEq heap limit s t :=
  fun slot hs => h slot (by omega)
theorem SlotsBelowEq.mono {heap l₁ l₂ : Nat} {s t : State}
    (hle : l₁ ≤ l₂) (h : SlotsBelowEq heap l₂ s t) : SlotsBelowEq heap l₁ s t :=
  fun slot hs => h slot (by omega)

theorem slotAddress_ne {heap s1 s2 : Nat} (h1 : s1 < 64) (h2 : s2 < 64) (hne : s1 ≠ s2)
    (hspace : heap + scratchBytes ≤ 2 ^ 64) :
    slotAddress heap s1 ≠ slotAddress heap s2 := by
  intro heq
  have ha : (slotAddress heap s1).toNat = heap + 8 * s1 := by
    unfold slotAddress; rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold scratchBytes at hspace; omega)
  have hb : (slotAddress heap s2).toNat = heap + 8 * s2 := by
    unfold slotAddress; rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold scratchBytes at hspace; omega)
  have hc := congrArg BitVec.toNat heq
  rw [ha, hb] at hc; omega

theorem SlotsBelowEq.of_store_ge {heap limit slot : Nat} {s t : State}
    (_hlim : limit ≤ 64) (hge : limit ≤ slot)
    (hframe : ∀ addr, addr ≠ slotAddress heap slot → t.getMem addr = s.getMem addr)
    (hspace : heap + scratchBytes ≤ 2 ^ 64) (hslot : slot < 64) :
    SlotsBelowEq heap limit s t :=
  fun j hj => hframe _ (slotAddress_ne (by omega) hslot (by omega) hspace)

theorem SlotsBelowEq.of_store_slot {heap limit slot : Nat} {s t : State}
    (hlim : limit ≤ 64) (hge : limit ≤ slot)
    (hframe : ∀ j < 64, j ≠ slot → t.getMem (slotAddress heap j) = s.getMem (slotAddress heap j)) :
    SlotsBelowEq heap limit s t :=
  fun j hj => hframe j (by omega) (by omega)

def PersistEq (w₁ w₂ : BkzWord → Word) : Prop :=
  ∀ i < 8, w₂ ⟨.persist, i⟩ = w₁ ⟨.persist, i⟩

theorem PersistEq.refl (w : BkzWord → Word) : PersistEq w w := fun _ _ => rfl
theorem PersistEq.trans {w₁ w₂ w₃ : BkzWord → Word}
    (h1 : PersistEq w₁ w₂) (h2 : PersistEq w₂ w₃) : PersistEq w₁ w₃ :=
  fun i hi => (h2 i hi).trans (h1 i hi)
theorem PersistEq.update_nonPersist {w : BkzWord → Word} {bw : BkzWord} {v : Word}
    (hne : bw.kind ≠ .persist) : PersistEq w (updateMap w bw v) := by
  intro i _; have h : (⟨.persist, i⟩ : BkzWord) ≠ bw := fun heq => hne (by rw [← heq])
  simp [updateMap, h]

/-! ### BitVec & Constant Layout Helpers -/

theorem bv_sub_one {n : Nat} (hpos : 0 < n) (hsmall : n < 2 ^ 60) :
    BitVec.ofNat 64 n + signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (n - 1) := by
  have hm1 : signExtend12 (-1 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
  rw [hm1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  have h2 : (n - 1) % 2 ^ 64 = n - 1 := Nat.mod_eq_of_lt (by omega)
  have h3 : ((-1 : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 64 - 1 := by decide
  rw [h1, h2, h3]
  have hsum : n + (2 ^ 64 - 1) = (n - 1) + 2 ^ 64 := by omega
  rw [hsum, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

theorem bv_add_one {n : Nat} :
    BitVec.ofNat 64 n + signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (n + 1) := by
  have hp1 : signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 := by decide
  rw [hp1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem bv_add_nat {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem bv_sub_nat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt ha
  have h2 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  have h3 : (a - b) % 2 ^ 64 = a - b := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3]
  have hsum : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [hsum, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

theorem baseCell_const_lt (c : Cell) (hp : c.placed) :
    c.kind.base + 16 + c.kind.stride * c.index < 2 ^ 44 := by
  have hb := c.bounds hp
  unfold Cell.finish Cell.offset scratchBytes at hb
  have hstride : 16 ≤ c.kind.stride := by unfold Kind.stride; omega
  omega

theorem baseKind_base_add_16_lt (k : Kind) : k.base + 16 < 2 ^ 44 := by cases k <;> decide
theorem baseKind_stride_lt (k : Kind) : k.stride < 2 ^ 33 := by cases k <;> decide

theorem getReg_x0 (s : State) : s.getReg .x0 = 0#64 := rfl

theorem digit_zero : Digit32.Digit 0#64 := by unfold Digit32.Digit; decide

theorem digit_one : Digit32.Digit 1#64 := by unfold Digit32.Digit; decide

theorem bkzRegion_base_add_16_lt (cfg : BkzConfig) (hcfg : cfg.valid) (r : BkzRegion) :
    r.base cfg + 16 < 2 ^ 44 :=
  bkzRegion_base_lt cfg hcfg r

theorem bkzRegion_base_lt_bare (cfg : BkzConfig) (hcfg : cfg.valid) (r : BkzRegion) :
    r.base cfg < 2 ^ 44 := by
  have := bkzRegion_base_lt cfg hcfg r; omega

/-! ### Fast Opaque Existential Step Combinators (Zero Zeta-Reduction Blowup) -/

theorem ex_addi {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 : Reg) (hrd0 : rd ≠ .x0) (imm : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 + signExtend12 imm ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.ADDI rd rs1 imm) rfl hcode s hpc
  refine ⟨execInstrBr s (.ADDI rd rs1 imm), h.1, h.2.1, h.2.2, ?_, fun r hr => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq hrd0]
  · simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]

theorem ex_add {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd0 : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 + s.getReg rs2 ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.ADD rd rs1 rs2) rfl hcode s hpc
  refine ⟨execInstrBr s (.ADD rd rs1 rs2), h.1, h.2.1, h.2.2, ?_, fun r hr => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq hrd0]
  · simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]

theorem ex_sub {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd0 : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 - s.getReg rs2 ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.SUB rd rs1 rs2) rfl hcode s hpc
  refine ⟨execInstrBr s (.SUB rd rs1 rs2), h.1, h.2.1, h.2.2, ?_, fun r hr => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq hrd0]
  · simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]

theorem ex_srli {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 : Reg) (hrd0 : rd ≠ .x0) (shamt : BitVec 6)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 shamt)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (s.getReg rs1) >>> shamt.toNat ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.SRLI rd rs1 shamt) rfl hcode s hpc
  refine ⟨execInstrBr s (.SRLI rd rs1 shamt), h.1, h.2.1, h.2.2, ?_, fun r hr => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq hrd0]
  · simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]

theorem ex_jal_x0 {whole : Image} {regions : Option MemoryRegions} {cur tgt : Nat}
    (hc : cur < 2 ^ 18) (ht : tgt < 2 ^ 18)
    (hcode : (whole.code[cur]?).bind decodeInstruction = some (.base (.JAL .x0 (jalOff cur tgt))))
    (s : State) (hpc : s.pc = pcAt cur) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt tgt ∧ t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) :=
  ⟨_, jal_x0_at hc ht hcode s hpc⟩

theorem ex_loadCellPtrConst {whole : Image} {regions : Option MemoryRegions} {start heap : Nat}
    (hb : start + 8 < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29)
    (base stride idx : Nat) (hv : base + 16 + stride * idx < 2 ^ 44)
    (hcode : CodeSlice whole start (loadCellPtrConst rd base stride idx))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap) :
    ∃ t, Cps whole regions s t 8 8 ∧ t.pc = pcAt (start + 8) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + stride * idx) + 16) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, loadCellPtrConst_at hb rd hrd0 hrd29 base stride idx hv hcode s hpc h29⟩

theorem ex_loadCellPtrReg {whole : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    (hb : start + 15 < 2 ^ 40) (rd idxReg : Reg)
    (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd31 : rd ≠ .x31) (hidx31 : idxReg ≠ .x31) (hidxRd : idxReg ≠ rd)
    (base stride : Nat) (hbv : base + 16 < 2 ^ 44) (hsv : stride < 2 ^ 33)
    (hcode : CodeSlice whole start (loadCellPtrReg rd idxReg base stride))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx : s.getReg idxReg = BitVec.ofNat 64 idx) :
    ∃ t, Cps whole regions s t 15 16 ∧ t.pc = pcAt (start + 15) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + stride * idx) + 16) ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) :=
  ⟨_, loadCellPtrReg_at hb rd idxReg hrd0 hrd29 hrd31 hidx31 hidxRd base stride hbv hsv hcode s hpc h29 hidx⟩

theorem ex_loadWordAddrConst {whole : Image} {regions : Option MemoryRegions} {start heap : Nat}
    (hb : start + 8 < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29)
    (base idx : Nat) (hv : base + 8 * idx < 2 ^ 44)
    (hcode : CodeSlice whole start (loadWordAddrConst rd base idx))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap) :
    ∃ t, Cps whole regions s t 8 8 ∧ t.pc = pcAt (start + 8) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + 8 * idx)) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, loadWordAddrConst_at hb rd hrd0 hrd29 base idx hv hcode s hpc h29⟩

theorem ex_loadWordAddrReg {whole : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    (hb : start + 10 < 2 ^ 40) (rd idxReg : Reg)
    (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd31 : rd ≠ .x31) (hidxRd : idxReg ≠ rd)
    (base : Nat) (hbv : base < 2 ^ 44) (hidxBound : idx < 2 ^ 60)
    (hcode : CodeSlice whole start (loadWordAddrReg rd idxReg base))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx : s.getReg idxReg = BitVec.ofNat 64 idx) :
    ∃ t, Cps whole regions s t 10 10 ∧ t.pc = pcAt (start + 10) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + 8 * idx)) ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) :=
  ⟨_, loadWordAddrReg_at hb rd idxReg hrd0 hrd29 hrd31 hidxRd base hbv hidxBound hcode s hpc h29 hidx⟩

theorem ex_matrixIdx {whole : Image} {regions : Option MemoryRegions} {start row col : Nat}
    (hb : start + 2 < 2 ^ 40) (rd rowReg colReg : Reg)
    (hrd0 : rd ≠ .x0) (hcolRd : colReg ≠ rd) (hrow : row < 2 ^ 54)
    (hcode : CodeSlice whole start (matrixIdx rd rowReg colReg))
    (s : State) (hpc : s.pc = pcAt start)
    (hr : s.getReg rowReg = BitVec.ofNat 64 row) (hc : s.getReg colReg = BitVec.ofNat 64 col) :
    ∃ t, Cps whole regions s t 2 2 ∧ t.pc = pcAt (start + 2) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (1024 * row + col) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, matrixIdx_at hb rd rowReg colReg hrd0 hcolRd hrow hcode s hpc hr hc⟩

theorem ex_load_slot {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap slot : Nat}
    (hb : idx < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hslot : slot < 64)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.LD rd .x29 (immediate slot))))
    (s : State) (hpc : s.pc = pcAt idx) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getMem (slotAddress heap slot) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, load_slot_at hb rd hrd0 hslot hcode s hpc h29 acc⟩

theorem ex_store_slot {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap slot : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rs : Reg) (hslot : slot < 64)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.SD .x29 rs (immediate slot))))
    (s : State) (hpc : s.pc = pcAt idx) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      RealizesLive cfg t heap live cells words ∧
      t.getMem (slotAddress heap slot) = s.getReg rs ∧
      (∀ j < 64, j ≠ slot → t.getMem (slotAddress heap j) = s.getMem (slotAddress heap j)) ∧
      (∀ r, t.getReg r = s.getReg r) :=
  ⟨_, store_slot_live hb rs hslot hcode s hpc h29 realizes acc⟩

theorem ex_load_bkzWord {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rd addrReg : Reg) (hrd0 : rd ≠ .x0)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.LD rd addrReg 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (w : BkzWord) (hwp : w.placed cfg) (haddr : s.getReg addrReg = w.address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = words w ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, load_bkzWord_live hb rd addrReg hrd0 hcode s hpc realizes acc w hwp haddr⟩

theorem ex_store_bkzWord {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (addrReg valReg : Reg)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.SD addrReg valReg 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (w : BkzWord) (hwp : w.placed cfg) (haddr : s.getReg addrReg = w.address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      RealizesLive cfg t heap live cells (updateMap words w (s.getReg valReg)) ∧
      ControlFrame s t heap ∧
      (∀ r, t.getReg r = s.getReg r) :=
  ⟨_, store_bkzWord_live hb addrReg valReg hcode s hpc realizes acc w hwp haddr⟩

theorem ex_isNeg {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : start + 7 < 2 ^ 40) (hcode : CodeSlice (bkzImage cfg) start isNegativeX20)
    (s : State) (hpc : s.pc = pcAt start)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (ac : AnyCell) (hp : ac.placed cfg) (hl : IsLive live ac)
    (hptr : s.getReg .x20 = ac.pointer cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 7 7 ∧ t.pc = pcAt (start + 7) ∧ t.mem = s.mem ∧
      t.getReg .x2 = (if cells ac < 0 then 1 else 0) ∧
      (∀ r, r ∉ [.x2, .x3, .x4] → t.getReg r = s.getReg r) :=
  ⟨_, isNegativeX20_live hb hcode s hpc realizes acc ac hp hl hptr⟩

theorem ex_isPos {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : start + 8 < 2 ^ 40) (hcode : CodeSlice (bkzImage cfg) start isPositiveX20)
    (s : State) (hpc : s.pc = pcAt start)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (ac : AnyCell) (hp : ac.placed cfg) (hl : IsLive live ac)
    (hptr : s.getReg .x20 = ac.pointer cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 8 8 ∧ t.pc = pcAt (start + 8) ∧ t.mem = s.mem ∧
      t.getReg .x2 = (if 0 < cells ac then 1 else 0) ∧
      (∀ r, r ∉ [.x2, .x3, .x4] → t.getReg r = s.getReg r) :=
  ⟨_, isPositiveX20_live hb hcode s hpc realizes acc ac hp hl hptr⟩


/-! ## Abstract Enumeration Model (`EnumModel`, `HasBlockMem`, `EnumModelCtx`) -/

/-- Pure algebraic model of a block enumeration instance of size `s`:
determinants `d : Fin (s + 1) → Int` and strict lower-triangular numerators `nu : Fin s → Fin s → Int`.
Instantiates to BOTH Primal-SVP (`d_j = D[pos+j]`, `nu[r,u] = ν[pos+r,pos+u]`)
and Dual-SVP (`d_j = D[stop-j]`, `nu[r,u] = dualNuInt[stop-1-u, stop-1-r]`)! -/
structure EnumModel (s : Nat) where
  d : Fin (s + 1) → Int
  nu : Fin s → Fin s → Int

def mD0 {s : Nat} (m : EnumModel s) (u : Fin s) : Int :=
  m.d ⟨u.val, by omega⟩

def mD1 {s : Nat} (m : EnumModel s) (u : Fin s) : Int :=
  m.d ⟨u.val + 1, by omega⟩

def mPrefixProd {s : Nat} (m : EnumModel s) (u : Nat) : Int :=
  ∏ v ∈ Finset.range u, if h : v ≤ s then m.d ⟨v, by omega⟩ else 1

def mSuffixAcc {s : Nat} (m : EnumModel s) (r : Nat) : Int :=
  ∏ j ∈ Finset.range r, if h : j ≤ s then m.d ⟨s - j, by omega⟩ else 1

def mSuffixProd {s : Nat} (m : EnumModel s) (u : Nat) : Int :=
  mSuffixAcc m (s - 1 - u)

def mWeight {s : Nat} (m : EnumModel s) (u : Fin s) : Int :=
  mPrefixProd m u.val * mSuffixProd m u.val

def mTailSum {s : Nat} (m : EnumModel s) (z : Fin s → Int) (u : Fin s) : Int :=
  ∑ t ∈ Finset.Ioi u, m.nu t u * z t

def mPartialTailSum {s : Nat} (m : EnumModel s) (z : Fin s → Int) (u : Fin s) (r : Nat) : Int :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin s => u.val < t.val ∧ t.val < r), m.nu t u * z t

def mNumer {s : Nat} (m : EnumModel s) (z : Fin s → Int) (u : Fin s) : Int :=
  mD1 m u * z u + mTailSum m z u

def mSuffixNorm {s : Nat} (m : EnumModel s) (r : Nat) (z : Fin s → Int) : Int :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin s => r ≤ u.val),
    mWeight m u * (mNumer m z u) ^ 2

def mClearedNorm {s : Nat} (m : EnumModel s) (z : Fin s → Int) : Int :=
  ∑ u : Fin s, mWeight m u * (mNumer m z u) ^ 2

def mUnit0 (s : Nat) : Fin s → Int :=
  fun u => if u.val = 0 then 1 else 0

theorem mUnit0_ne_zero {s : Nat} (hs : 0 < s) : mUnit0 s ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hs⟩
  simp [mUnit0] at h0

theorem mPrefixProd_zero {s : Nat} (m : EnumModel s) : mPrefixProd m 0 = 1 := by
  simp [mPrefixProd]

theorem mPrefixProd_succ {s : Nat} (m : EnumModel s) {u : Nat} (hu : u ≤ s) :
    mPrefixProd m (u + 1) = mPrefixProd m u * m.d ⟨u, by omega⟩ := by
  unfold mPrefixProd
  rw [Finset.prod_range_succ, dite_eq_left hu]

theorem mSuffixAcc_zero {s : Nat} (m : EnumModel s) : mSuffixAcc m 0 = 1 := by
  simp [mSuffixAcc]

theorem mSuffixAcc_succ {s : Nat} (m : EnumModel s) {r : Nat} (hr : r ≤ s) :
    mSuffixAcc m (r + 1) = mSuffixAcc m r * m.d ⟨s - r, by omega⟩ := by
  unfold mSuffixAcc
  rw [Finset.prod_range_succ, dite_eq_left hr]

theorem mSuffixProd_top {s : Nat} (m : EnumModel s) : mSuffixProd m (s - 1) = 1 := by
  simp [mSuffixProd, mSuffixAcc]

theorem mPrefixProd_pos {s : Nat} (m : EnumModel s) (hd : ∀ j : Fin (s + 1), 0 < m.d j) (u : Nat) :
    0 < mPrefixProd m u := by
  unfold mPrefixProd
  refine Finset.prod_pos fun v _ => ?_
  split_ifs with h
  · exact hd ⟨v, by omega⟩
  · norm_num

theorem mSuffixAcc_pos {s : Nat} (m : EnumModel s) (hd : ∀ j : Fin (s + 1), 0 < m.d j) (r : Nat) :
    0 < mSuffixAcc m r := by
  unfold mSuffixAcc
  refine Finset.prod_pos fun j _ => ?_
  split_ifs with h
  · exact hd ⟨s - j, by omega⟩
  · norm_num

theorem mWeight_pos {s : Nat} (m : EnumModel s) (hd : ∀ j : Fin (s + 1), 0 < m.d j) (u : Fin s) :
    0 < mWeight m u :=
  mul_pos (mPrefixProd_pos m hd u.val) (mSuffixAcc_pos m hd (s - 1 - u.val))

theorem mTailSum_congr_suffix {s : Nat} (m : EnumModel s) (u : Fin s)
    {z₁ z₂ : Fin s → Int} (h : ∀ t : Fin s, u.val < t.val → z₁ t = z₂ t) :
    mTailSum m z₁ u = mTailSum m z₂ u := by
  unfold mTailSum
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [h t (Fin.lt_def.mp (Finset.mem_Ioi.mp ht))]

theorem mTailSum_update_self {s : Nat} (m : EnumModel s) (z : Fin s → Int) (u : Fin s) (v : Int) :
    mTailSum m (Function.update z u v) u = mTailSum m z u :=
  mTailSum_congr_suffix m u fun t ht => by
    have hne : t ≠ u := Fin.ne_of_gt (Fin.lt_def.mpr ht)
    simp [Function.update, hne]

theorem mNumer_update_self {s : Nat} (m : EnumModel s) (z : Fin s → Int) (u : Fin s) (v : Int) :
    mNumer m (Function.update z u v) u = mD1 m u * v + mTailSum m z u := by
  unfold mNumer
  rw [Function.update_self, mTailSum_update_self]

theorem mPartialTailSum_base {s : Nat} (m : EnumModel s) (z : Fin s → Int) (u : Fin s) :
    mPartialTailSum m z u (u.val + 1) = 0 := by
  unfold mPartialTailSum
  have hempty : Finset.univ.filter (fun t : Fin s => u.val < t.val ∧ t.val < u.val + 1) = ∅ := by
    ext t; simp
  rw [hempty, Finset.sum_empty]

theorem mPartialTailSum_succ {s : Nat} (m : EnumModel s) (z : Fin s → Int) (u : Fin s)
    {r : Nat} (hur : u.val < r) (hrs : r < s) :
    mPartialTailSum m z u (r + 1) =
      mPartialTailSum m z u r + m.nu ⟨r, hrs⟩ u * z ⟨r, hrs⟩ := by
  unfold mPartialTailSum
  let rFin : Fin s := ⟨r, hrs⟩
  have hsplit : Finset.univ.filter (fun t : Fin s => u.val < t.val ∧ t.val < r + 1) =
      insert rFin (Finset.univ.filter (fun t : Fin s => u.val < t.val ∧ t.val < r)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, rFin]; omega
  have hnotmem : rFin ∉ Finset.univ.filter (fun t : Fin s => u.val < t.val ∧ t.val < r) := by
    simp [rFin]
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

theorem mPartialTailSum_top {s : Nat} (m : EnumModel s) (z : Fin s → Int) (u : Fin s) :
    mPartialTailSum m z u s = mTailSum m z u := by
  unfold mPartialTailSum mTailSum
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def, t.isLt, and_true]

theorem mClearedNorm_unit0 {s : Nat} (m : EnumModel s) (hs : 0 < s) :
    mClearedNorm m (mUnit0 s) = mWeight m ⟨0, hs⟩ * (mD1 m ⟨0, hs⟩) ^ 2 := by
  unfold mClearedNorm
  rw [Finset.sum_eq_single ⟨0, hs⟩]
  · have htail : mTailSum m (mUnit0 s) ⟨0, hs⟩ = 0 := by
      unfold mTailSum
      refine Finset.sum_eq_zero fun t ht => ?_
      have hgt : 0 < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
      simp [mUnit0, Nat.ne_of_gt hgt]
    unfold mNumer; rw [htail]; simp [mUnit0]
  · intro u _ hne
    have hu0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
    have htail : mTailSum m (mUnit0 s) u = 0 := by
      unfold mTailSum
      refine Finset.sum_eq_zero fun t ht => ?_
      have hgt : 0 < t.val := by have := Fin.lt_def.mp (Finset.mem_Ioi.mp ht); omega
      simp [mUnit0, Nat.ne_of_gt hgt]
    unfold mNumer; rw [htail]; simp [mUnit0, hu0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mNumer_neg {s : Nat} (m : EnumModel s) (z : Fin s → Int) (u : Fin s) :
    mNumer m (fun i => -z i) u = -(mNumer m z u) := by
  unfold mNumer mTailSum; simp only [mul_neg, Finset.sum_neg_distrib]; ring

theorem mClearedNorm_neg {s : Nat} (m : EnumModel s) (z : Fin s → Int) :
    mClearedNorm m (fun i => -z i) = mClearedNorm m z := by
  unfold mClearedNorm; refine Finset.sum_congr rfl fun u _ => ?_; rw [mNumer_neg, neg_sq]

theorem mSuffixNorm_top {s : Nat} (m : EnumModel s) (z : Fin s → Int) :
    mSuffixNorm m s z = 0 := by
  unfold mSuffixNorm
  have hempty : Finset.univ.filter (fun u : Fin s => s ≤ u.val) = ∅ := by
    ext u; simp
  rw [hempty, Finset.sum_empty]

theorem mSuffixNorm_zero {s : Nat} (m : EnumModel s) (z : Fin s → Int) :
    mSuffixNorm m 0 z = mClearedNorm m z := by
  unfold mSuffixNorm mClearedNorm
  have hall : Finset.univ.filter (fun u : Fin s => 0 ≤ u.val) = Finset.univ := by ext u; simp
  rw [hall]

theorem mSuffixNorm_step {s : Nat} (m : EnumModel s) (u : Nat) (hu : u < s) (z : Fin s → Int) :
    mSuffixNorm m u z =
      mSuffixNorm m (u + 1) z + mWeight m ⟨u, hu⟩ * (mNumer m z ⟨u, hu⟩) ^ 2 := by
  unfold mSuffixNorm
  let uFin : Fin s := ⟨u, hu⟩
  have hsplit : Finset.univ.filter (fun v : Fin s => u ≤ v.val) =
      insert uFin (Finset.univ.filter (fun v : Fin s => u + 1 ≤ v.val)) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, uFin]; omega
  have hnotmem : uFin ∉ Finset.univ.filter (fun v : Fin s => u + 1 ≤ v.val) := by simp [uFin]
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

theorem mSuffixNorm_congr {s : Nat} (m : EnumModel s) (r : Nat)
    {z₁ z₂ : Fin s → Int} (hagree : ∀ t : Fin s, r ≤ t.val → z₁ t = z₂ t) :
    mSuffixNorm m r z₁ = mSuffixNorm m r z₂ := by
  unfold mSuffixNorm
  refine Finset.sum_congr rfl fun u hu => ?_
  have hru : r ≤ u.val := (Finset.mem_filter.mp hu).2
  have hnum : mNumer m z₁ u = mNumer m z₂ u := by
    unfold mNumer
    rw [hagree u hru, mTailSum_congr_suffix m u (fun t ht => hagree t (by omega))]
  rw [hnum]

theorem mSuffixNorm_nonneg {s : Nat} (m : EnumModel s) (hd : ∀ j : Fin (s + 1), 0 < m.d j)
    (r : Nat) (z : Fin s → Int) : 0 ≤ mSuffixNorm m r z :=
  Finset.sum_nonneg fun u _ => mul_nonneg (mWeight_pos m hd u).le (sq_nonneg _)

theorem mSuffixNorm_le_mClearedNorm {s : Nat} (m : EnumModel s) (hd : ∀ j : Fin (s + 1), 0 < m.d j)
    (r : Nat) (z : Fin s → Int) : mSuffixNorm m r z ≤ mClearedNorm m z := by
  unfold mSuffixNorm mClearedNorm
  exact Finset.sum_le_univ_sum_of_nonneg fun u => mul_nonneg (mWeight_pos m hd u).le (sq_nonneg _)

theorem mClearedNorm_pos_of_ne_zero {s : Nat} (m : EnumModel s)
    (hd : ∀ j : Fin (s + 1), 0 < m.d j) {z : Fin s → Int} (hz : z ≠ 0) :
    0 < mClearedNorm m z := by
  have hex : ∃ u : Fin s, z u ≠ 0 := by
    by_contra hall; push Not at hall; exact hz (funext hall)
  obtain ⟨u0, hu0⟩ := hex
  let S : Finset (Fin s) := Finset.univ.filter (fun t => z t ≠ 0)
  have hu0_mem : u0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
  let uMax := S.max' ⟨u0, hu0_mem⟩
  have huMax_ne : z uMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S ⟨u0, hu0_mem⟩)).2
  have htail0 : mTailSum m z uMax = 0 := by
    unfold mTailSum
    refine Finset.sum_eq_zero fun t ht => ?_
    have hgt : uMax < t := Finset.mem_Ioi.mp ht
    have hzt : z t = 0 := by
      by_contra hne
      have hle : t ≤ uMax := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact not_lt_of_ge hle hgt
    rw [hzt, mul_zero]
  have hnum_ne : mNumer m z uMax ≠ 0 := by
    unfold mNumer; rw [htail0, add_zero]
    exact mul_ne_zero (hd ⟨uMax.val + 1, by omega⟩).ne' huMax_ne
  have hterm_pos : 0 < mWeight m uMax * (mNumer m z uMax) ^ 2 :=
    mul_pos (mWeight_pos m hd uMax) (sq_pos_of_ne_zero hnum_ne)
  have hle : mWeight m uMax * (mNumer m z uMax) ^ 2 ≤ mClearedNorm m z :=
    Finset.single_le_sum (fun u _ => mul_nonneg (mWeight_pos m hd u).le (sq_nonneg _))
      (Finset.mem_univ uMax)
  linarith

noncomputable def mGsRatio {s : Nat} (m : EnumModel s) (u : Nat) : ℝ :=
  if hu : u < s then
    ((mWeight m ⟨u, hu⟩ : ℝ) * (mD1 m ⟨u, hu⟩ : ℝ) ^ 2) /
    (mClearedNorm m (mUnit0 s) : ℝ)
  else 1

theorem mGsRatio_pos {s : Nat} (m : EnumModel s) (hd : ∀ j : Fin (s + 1), 0 < m.d j)
    (hs : 0 < s) (u : Nat) (hu : u < s) : 0 < mGsRatio m u := by
  unfold mGsRatio; simp only [hu, ↓reduceDIte]
  have hW : 0 < (mWeight m ⟨u, hu⟩ : ℝ) := by exact_mod_cast mWeight_pos m hd ⟨u, hu⟩
  have hD : 0 < (mD1 m ⟨u, hu⟩ : ℝ) := by exact_mod_cast hd ⟨u + 1, by omega⟩
  have hR0 : 0 < (mClearedNorm m (mUnit0 s) : ℝ) := by
    exact_mod_cast mClearedNorm_pos_of_ne_zero m hd (mUnit0_ne_zero hs)
  positivity

theorem mGsRatio_zero {s : Nat} (m : EnumModel s) (hd : ∀ j : Fin (s + 1), 0 < m.d j)
    (hs : 0 < s) : mGsRatio m 0 = 1 := by
  unfold mGsRatio; simp only [hs, ↓reduceDIte]
  rw [mClearedNorm_unit0 m hs]
  have hW : 0 < (mWeight m ⟨0, hs⟩ : ℝ) := by exact_mod_cast mWeight_pos m hd ⟨0, hs⟩
  have hD : 0 < (mD1 m ⟨0, hs⟩ : ℝ) := by exact_mod_cast hd ⟨1, by omega⟩
  push_cast
  exact div_self (by positivity)

/-- Memory-view contract for blocks `blk03..blk14`: only `det[pos..stop]`,
strict lower-triangular `nu[pos+r, pos+u]` (`u < r < stop - pos`), and `constant[1] = 1`. -/
structure HasBlockMem (cells : AnyCell → Int) (pos stop : Nat) (m : EnumModel (stop - pos)) : Prop where
  det_eq : ∀ j : Fin (stop - pos + 1), cells (.base ⟨.determinant, pos + j.val⟩) = m.d j
  nu_eq : ∀ (r u : Fin (stop - pos)), u.val < r.val →
    cells (.base ⟨.nu, 1024 * (pos + r.val) + (pos + u.val)⟩) = m.nu r u
  const_one : cells (.base ⟨.constant, 1⟩) = 1

theorem HasBlockMem.of_nonWideEq {c₁ c₂ : AnyCell → Int} {pos stop : Nat}
    {m : EnumModel (stop - pos)} (h : HasBlockMem c₁ pos stop m) (heq : BaseNonWideEq c₁ c₂) :
    HasBlockMem c₂ pos stop m :=
  ⟨fun j => (heq ⟨.determinant, pos + j.val⟩ (by simp)).trans (h.det_eq j),
   fun r u hlt => (heq ⟨.nu, 1024 * (pos + r.val) + (pos + u.val)⟩ (by simp)).trans (h.nu_eq r u hlt),
   (heq ⟨.constant, 1⟩ (by decide)).trans h.const_one⟩

/-- Unified execution context for blocks `blk03..blk15` supporting BOTH Primal-SVP and Dual-SVP
up to block size `s ≤ 96`. -/
structure EnumModelCtx (cfg : BkzConfig) (L : Nat) (regions : Option MemoryRegions)
    (heap pos stop : Nat) (m : EnumModel (stop - pos)) : Prop where
  cfgValid : cfg.valid
  LPos : 0 < L
  LLe : L ≤ detLimbBound cfg
  posLt : pos + 2 ≤ stop
  stopLe : stop ≤ cfg.maxDim
  sLe : stop - pos ≤ cfg.beta
  sLe96 : stop - pos ≤ 96
  dPos : ∀ j : Fin (stop - pos + 1), 0 < m.d j
  dBoundL : ∀ j : Fin (stop - pos + 1), (m.d j).natAbs < 2 ^ (32 * L)
  nuBoundL : ∀ (r u : Fin (stop - pos)), u.val < r.val →
    (m.nu r u).natAbs < 2 ^ (32 * (L + 2))
  gsRatio_lll : ∀ u : Fin (stop - pos), ((37 : ℝ) / 50) ^ u.val ≤ mGsRatio m u.val
  coordBound : ∀ (r : Nat) (z : Fin (stop - pos) → Int),
    mSuffixNorm m r z ≤ mClearedNorm m (mUnit0 (stop - pos)) →
    ∀ u : Fin (stop - pos), r ≤ u.val → |z u| < 3 * (2 : Int) ^ 60
  tailBound : ∀ (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)),
    mSuffixNorm m (u.val + 1) z ≤ mClearedNorm m (mUnit0 (stop - pos)) →
    |mTailSum m z u| ≤ 3 * (2 : Int) ^ 60 * mD1 m u
  partialTailBound : ∀ (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) (r : Nat),
    mSuffixNorm m (u.val + 1) z ≤ mClearedNorm m (mUnit0 (stop - pos)) →
    (mPartialTailSum m z u r).natAbs < 2 ^ (32 * (L + 4))
  acc : BkzAccess cfg (bkzImage cfg) regions heap

theorem EnumModelCtx.s_ge_two {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) : 2 ≤ stop - pos := by
  have := ctx.posLt; omega

theorem EnumModelCtx.beta_le_512 {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) : cfg.beta ≤ 1024 :=
  le_trans ctx.cfgValid.2.2.2.1 ctx.cfgValid.2.1

theorem EnumModelCtx.maxDim_le_512 {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) : cfg.maxDim ≤ 1024 :=
  ctx.cfgValid.2.1

theorem EnumModelCtx.heap_base_space {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) : heap + scratchBytes ≤ 2 ^ 64 := by
  have := ctx.acc.space; have := scratchBytes_le_total cfg; omega

theorem EnumModelCtx.L_le_35137 {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) : L ≤ 35137 :=
  ctx.LLe.trans (detLimbBound_le_35137 ctx.maxDim_le_512)

theorem EnumModelCtx.capW_ge_L {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) :
    (cfg.beta - 1) * L + 8 ≤ cfg.capW := by
  have h1 := capW_ge ctx.maxDim_le_512
  have h2 := Nat.mul_le_mul_left (cfg.beta - 1) ctx.LLe
  omega

theorem EnumModelCtx.capP_ge_L {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) :
    (cfg.beta + 1) * L + 24 ≤ cfg.capP := by
  have h1 := capP_ge ctx.maxDim_le_512
  have h2 := Nat.mul_le_mul_left (cfg.beta + 1) ctx.LLe
  omega

theorem EnumModelCtx.capC_ge_L {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) :
    L + 16 ≤ cfg.capC := by
  have h1 := capC_ge ctx.maxDim_le_512
  have h2 := ctx.LLe
  omega

theorem EnumModelCtx.dBound_det {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) (j : Fin (stop - pos + 1)) :
    (m.d j).natAbs < 2 ^ (32 * detLimbBound cfg) :=
  lt_of_lt_of_le (ctx.dBoundL j) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 ctx.LLe))

private theorem mPrefixProd_bounds_of {s L' : Nat} {m : EnumModel s}
    (hdPos : ∀ j : Fin (s + 1), 0 < m.d j)
    (hdLt : ∀ j : Fin (s + 1), (m.d j).natAbs < 2 ^ (32 * L'))
    (u : Nat) (hu : u ≤ s) :
    0 < mPrefixProd m u ∧
    mPrefixProd m u ≤ (2 : Int) ^ (32 * (u * L')) ∧
    (0 < u → mPrefixProd m u < (2 : Int) ^ (32 * (u * L'))) := by
  have h := prod_range_le_pow (m := u) (B := 2 ^ (32 * L')) (by positivity)
    (f := fun v => if h : v ≤ s then m.d ⟨v, by omega⟩ else 1)
    (fun v hv => by
      rw [dite_eq_left (by omega)]
      have hd := hdPos ⟨v, by omega⟩
      have hlt := hdLt ⟨v, by omega⟩
      refine ⟨hd, ?_⟩
      have hcast : ((m.d ⟨v, by omega⟩).natAbs : Int) < ((2 ^ (32 * L') : Nat) : Int) := by exact_mod_cast hlt
      rwa [Int.natAbs_of_nonneg hd.le] at hcast)
  have hpow : (((2 ^ (32 * L') : Nat) : Int) ^ u) = (2 : Int) ^ (32 * (u * L')) := by
    push_cast; rw [← pow_mul]; congr 1; ring
  rw [hpow] at h; exact h

private theorem mSuffixAcc_bounds_of {s L' : Nat} {m : EnumModel s}
    (hdPos : ∀ j : Fin (s + 1), 0 < m.d j)
    (hdLt : ∀ j : Fin (s + 1), (m.d j).natAbs < 2 ^ (32 * L'))
    (r : Nat) (hr : r ≤ s - 1) :
    0 < mSuffixAcc m r ∧
    mSuffixAcc m r ≤ (2 : Int) ^ (32 * (r * L')) ∧
    (0 < r → mSuffixAcc m r < (2 : Int) ^ (32 * (r * L'))) := by
  have h := prod_range_le_pow (m := r) (B := 2 ^ (32 * L')) (by positivity)
    (f := fun j => if h : j ≤ s then m.d ⟨s - j, by omega⟩ else 1)
    (fun j hj => by
      rw [dite_eq_left (by omega)]
      have hd := hdPos ⟨s - j, by omega⟩
      have hlt := hdLt ⟨s - j, by omega⟩
      refine ⟨hd, ?_⟩
      have hcast : ((m.d ⟨s - j, by omega⟩).natAbs : Int) < ((2 ^ (32 * L') : Nat) : Int) := by exact_mod_cast hlt
      rwa [Int.natAbs_of_nonneg hd.le] at hcast)
  have hpow : (((2 ^ (32 * L') : Nat) : Int) ^ r) = (2 : Int) ^ (32 * (r * L')) := by
    push_cast; rw [← pow_mul]; congr 1; ring
  rw [hpow] at h; exact h

private theorem mWeight_bounds_of {s L' : Nat} {m : EnumModel s} (hs2 : 2 ≤ s)
    (hdPos : ∀ j : Fin (s + 1), 0 < m.d j)
    (hdLt : ∀ j : Fin (s + 1), (m.d j).natAbs < 2 ^ (32 * L')) (u : Fin s) :
    0 < mWeight m u ∧ mWeight m u < (2 : Int) ^ (32 * ((s - 1) * L')) := by
  have hp := mPrefixProd_bounds_of hdPos hdLt u.val (by omega)
  have hs := mSuffixAcc_bounds_of hdPos hdLt (s - 1 - u.val) (by omega)
  unfold mWeight mSuffixProd
  refine ⟨mul_pos hp.1 hs.1, ?_⟩
  have hmul : mPrefixProd m u.val * mSuffixAcc m (s - 1 - u.val) <
      (2 : Int) ^ (32 * (u.val * L')) * (2 : Int) ^ (32 * ((s - 1 - u.val) * L')) := by
    by_cases hu0 : 0 < u.val
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hp.2.2 hu0) hs.1)
        (mul_le_mul_of_nonneg_left hs.2.1 (by positivity))
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp.2.1 hs.1.le)
        (mul_lt_mul_of_pos_left (hs.2.2 (by omega)) (by positivity))
  rw [← pow_add] at hmul
  have hexp : 32 * (u.val * L') + 32 * ((s - 1 - u.val) * L') = 32 * ((s - 1) * L') := by
    have hu : u.val + (s - 1 - u.val) = s - 1 := by omega
    calc 32 * (u.val * L') + 32 * ((s - 1 - u.val) * L')
        = 32 * ((u.val + (s - 1 - u.val)) * L') := by ring
      _ = 32 * ((s - 1) * L') := by rw [hu]
  rwa [hexp] at hmul

private theorem mInitNorm_bounds_of {s L' : Nat} {m : EnumModel s} (hs2 : 2 ≤ s)
    (hdPos : ∀ j : Fin (s + 1), 0 < m.d j)
    (hdLt : ∀ j : Fin (s + 1), (m.d j).natAbs < 2 ^ (32 * L')) :
    0 < mWeight m ⟨0, by omega⟩ * (mD1 m ⟨0, by omega⟩) ^ 2 ∧
    mWeight m ⟨0, by omega⟩ * (mD1 m ⟨0, by omega⟩) ^ 2 < (2 : Int) ^ (32 * ((s + 1) * L')) := by
  have hw := mWeight_bounds_of hs2 hdPos hdLt ⟨0, by omega⟩
  have hd_pos : 0 < mD1 m ⟨0, by omega⟩ := hdPos ⟨1, by omega⟩
  have hd_lt_nat := hdLt ⟨1, by omega⟩
  have hd_lt : mD1 m ⟨0, by omega⟩ < (2 : Int) ^ (32 * L') := by
    unfold mD1
    have hd_pos' : 0 < m.d ⟨1, by omega⟩ := hd_pos
    have hcast : ((m.d ⟨1, by omega⟩).natAbs : Int) < ((2 ^ (32 * L') : Nat) : Int) := by exact_mod_cast hd_lt_nat
    rwa [Int.natAbs_of_nonneg hd_pos'.le] at hcast
  have hsq_pos : 0 < (mD1 m ⟨0, by omega⟩) ^ 2 := sq_pos_of_pos hd_pos
  have hsq_lt : (mD1 m ⟨0, by omega⟩) ^ 2 < (2 : Int) ^ (32 * (2 * L')) := by
    have h1 : (mD1 m ⟨0, by omega⟩) ^ 2 < ((2 : Int) ^ (32 * L')) ^ 2 :=
      pow_lt_pow_left₀ hd_lt hd_pos.le (by decide)
    rw [← pow_mul] at h1
    rwa [show 32 * L' * 2 = 32 * (2 * L') by ring] at h1
  refine ⟨mul_pos hw.1 hsq_pos, ?_⟩
  have hmul : mWeight m ⟨0, by omega⟩ * (mD1 m ⟨0, by omega⟩) ^ 2 <
      (2 : Int) ^ (32 * ((s - 1) * L')) * (2 : Int) ^ (32 * (2 * L')) :=
    mul_lt_mul'' hw.2 hsq_lt hw.1.le hsq_pos.le
  rw [← pow_add] at hmul
  have hexp : 32 * ((s - 1) * L') + 32 * (2 * L') = 32 * ((s + 1) * L') := by
    have hs : s - 1 + 2 = s + 1 := by omega
    calc 32 * ((s - 1) * L') + 32 * (2 * L') = 32 * ((s - 1 + 2) * L') := by ring
      _ = 32 * ((s + 1) * L') := by rw [hs]
  rwa [hexp] at hmul

theorem EnumModelCtx.mPrefixProd_bounds_det {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) (u : Nat) (hu : u ≤ stop - pos) :
    0 < mPrefixProd m u ∧
    mPrefixProd m u ≤ (2 : Int) ^ (32 * (u * detLimbBound cfg)) ∧
    (0 < u → mPrefixProd m u < (2 : Int) ^ (32 * (u * detLimbBound cfg))) :=
  mPrefixProd_bounds_of ctx.dPos ctx.dBound_det u hu

theorem EnumModelCtx.mSuffixAcc_bounds_det {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) (r : Nat) (hr : r ≤ stop - pos - 1) :
    0 < mSuffixAcc m r ∧
    mSuffixAcc m r ≤ (2 : Int) ^ (32 * (r * detLimbBound cfg)) ∧
    (0 < r → mSuffixAcc m r < (2 : Int) ^ (32 * (r * detLimbBound cfg))) :=
  mSuffixAcc_bounds_of ctx.dPos ctx.dBound_det r hr

theorem EnumModelCtx.mWeight_bounds_det {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) (u : Fin (stop - pos)) :
    0 < mWeight m u ∧ mWeight m u < (2 : Int) ^ (32 * ((stop - pos - 1) * detLimbBound cfg)) :=
  mWeight_bounds_of ctx.s_ge_two ctx.dPos ctx.dBound_det u

theorem EnumModelCtx.mInitNorm_bounds_det {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) :
    0 < mWeight m ⟨0, by have := ctx.s_ge_two; omega⟩ * (mD1 m ⟨0, by have := ctx.s_ge_two; omega⟩) ^ 2 ∧
    mWeight m ⟨0, by have := ctx.s_ge_two; omega⟩ * (mD1 m ⟨0, by have := ctx.s_ge_two; omega⟩) ^ 2 <
      (2 : Int) ^ (32 * ((stop - pos + 1) * detLimbBound cfg)) :=
  mInitNorm_bounds_of ctx.s_ge_two ctx.dPos ctx.dBound_det

theorem EnumModelCtx.mWeight_bounds_L {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) (u : Fin (stop - pos)) :
    0 < mWeight m u ∧ mWeight m u < (2 : Int) ^ (32 * ((stop - pos - 1) * L)) :=
  mWeight_bounds_of ctx.s_ge_two ctx.dPos ctx.dBoundL u

theorem EnumModelCtx.mInitNorm_bounds_L {cfg L regions heap pos stop m}
    (ctx : EnumModelCtx cfg L regions heap pos stop m) :
    0 < mWeight m ⟨0, by have := ctx.s_ge_two; omega⟩ * (mD1 m ⟨0, by have := ctx.s_ge_two; omega⟩) ^ 2 ∧
    mWeight m ⟨0, by have := ctx.s_ge_two; omega⟩ * (mD1 m ⟨0, by have := ctx.s_ge_two; omega⟩) ^ 2 <
      (2 : Int) ^ (32 * ((stop - pos + 1) * L)) :=
  mInitNorm_bounds_of ctx.s_ge_two ctx.dPos ctx.dBoundL

/-! ### Primal Instantiation of `EnumModel` -/

def primalModel {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ n) : EnumModel (stop - pos) where
  d j := (sState.d.get ⟨pos + j.val, by omega⟩ : Int)
  nu t u := blockNu sState pos stop hstop t u

theorem mD1_primal {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ n) (u : Fin (stop - pos)) :
    mD1 (primalModel sState pos stop hpos hstop) u = blockD1 sState pos stop hstop u := rfl

theorem mPrefixProd_primal {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ n) (u : Nat) (hu : u ≤ stop - pos) :
    mPrefixProd (primalModel sState pos stop hpos hstop) u = rvPrefixProd sState pos stop hstop u := by
  unfold mPrefixProd rvPrefixProd primalModel
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvlt : v < u := Finset.mem_range.mp hv
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]

theorem mSuffixAcc_primal {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ n) (r : Nat) (hr : r ≤ stop - pos) :
    mSuffixAcc (primalModel sState pos stop hpos hstop) r = rvSuffixAcc sState stop hstop r := by
  unfold mSuffixAcc rvSuffixAcc primalModel
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjlt : j < r := Finset.mem_range.mp hj
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  dsimp only; congr 2; ext; dsimp; omega

theorem mWeight_primal {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ n) (u : Fin (stop - pos)) :
    mWeight (primalModel sState pos stop hpos hstop) u = rvWeight sState pos stop hstop u := by
  unfold mWeight rvWeight mSuffixProd rvSuffixProd
  rw [mPrefixProd_primal sState pos stop hpos hstop u.val (by omega),
      mSuffixAcc_primal sState pos stop hpos hstop (stop - pos - 1 - u.val) (by omega)]

theorem mTailSum_primal {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) :
    mTailSum (primalModel sState pos stop hpos hstop) z u = blockTailSum sState pos stop hstop z u := rfl

theorem mNumer_primal {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) :
    mNumer (primalModel sState pos stop hpos hstop) z u = blockNumer sState pos stop hstop z u := rfl

theorem mSuffixNorm_primal {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ n) (r : Nat) (z : Fin (stop - pos) → Int) :
    mSuffixNorm (primalModel sState pos stop hpos hstop) r z = rvSuffixNorm sState pos stop hstop r z := by
  unfold mSuffixNorm rvSuffixNorm
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mWeight_primal, mNumer_primal]

theorem mClearedNorm_primal {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int) :
    mClearedNorm (primalModel sState pos stop hpos hstop) z = rvClearedNorm sState pos stop hstop z := by
  unfold mClearedNorm rvClearedNorm
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mWeight_primal, mNumer_primal]

theorem mUnit0_eq_blockUnit0 (pos stop : Nat) :
    mUnit0 (stop - pos) = blockUnit0 pos stop := rfl

theorem HasNativeBase.toBlockMem {k : Nat} {cells : AnyCell → Int}
    {sState : Hex.Internal.LLLState k k} (h : HasNativeBase cells sState)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ k) :
    HasBlockMem cells pos stop (primalModel sState pos stop hpos hstop) :=
  ⟨fun j => h.det_eq (pos + j.val) (by omega),
   fun r u hlt => h.nu_eq (pos + r.val) (pos + u.val) (by omega) (by omega),
   h.2⟩

/-! ## Execution of Block 3: `blk03_computeWeights` (`3621 → 3828`) -/

def blk03CyclesBound (cfg : BkzConfig) : Nat :=
  let L := detLimbBound cfg
  let M := cfg.beta * L + 2
  cfg.beta * (44 * M * M + 200 * M + 500) + 500

def liveWithW (live : BkzCell → Prop) (s : Nat) : BkzCell → Prop :=
  fun bc => live bc ∨ (bc.kind = .bkzW ∧ bc.index < s)

/-- Helper: body of `blk03`'s prefix loop (`3633 → 3677`). -/
private theorem blk03_prefBody_at {cfg : BkzConfig} {L : Nat} {regions : Option MemoryRegions}
    {heap pos stop u : Nat} {m : EnumModel (stop - pos)}
    (ctx : EnumModelCtx cfg L regions heap pos stop m)
    (hu1 : 1 ≤ u) (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hnat : HasBlockMem cells pos stop m)
    (hWprev : cells (.bkz ⟨.bkzW, u - 1⟩) = mPrefixProd m (u - 1))
    (pPref0 : CodeSlice (bkzImage cfg) 3637 [.LD .x21 .x29 (immediate SLOT_U), .ADDI .x22 .x21 (-1)])
    (pPref1 : CodeSlice (bkzImage cfg) 3639 (loadCellPtrReg .x18 .x22 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg)))
    (pPref2 : CodeSlice (bkzImage cfg) 3654 [.LD .x23 .x29 (immediate SLOT_POS), .ADD .x22 .x23 .x22])
    (pPref3 : CodeSlice (bkzImage cfg) 3656 (loadCellPtrReg .x19 .x22 Kind.determinant.base Kind.determinant.stride))
    (pPref4 : CodeSlice (bkzImage cfg) 3671 (loadCellPtrReg .x20 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg)))
    (pPref5 : CodeSlice (bkzImage cfg) 3686 [.JAL .x1 (jalOff 3686 LEAF_MUL)])
    (sB : State) (hpc : sB.pc = pcAt 3637)
    (h29 : sB.getReg .x29 = BitVec.ofNat 64 heap)
    (hU : sB.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hPos : sB.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hreal : RealizesLive cfg sB heap (liveWithW live u) cells words) :
    let L := detLimbBound cfg
    let capCyc := 14 * (cfg.beta * L + 2) * L + 21 * (cfg.beta * L + 2) + 11 * L + 85
    ∃ t steps cycles,
      Cps (bkzImage cfg) regions sB t steps cycles ∧
      steps ≤ capCyc ∧ cycles ≤ capCyc ∧
      t.pc = pcAt IDX_W_PREF_TAIL ∧
      RealizesLive cfg t heap (liveWithW live (u + 1))
        (updateMap cells (.bkz ⟨.bkzW, u⟩) (mPrefixProd m u)) words ∧
      ControlFrame sB t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = sB.getReg .x30 := by
  dsimp only
  have hβ256 := ctx.beta_le_512
  have hm256 := ctx.maxDim_le_512
  have hcapW := capW_ge hm256
  have hL_pos := detLimbBound_pos cfg
  have hW_base_lt := bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzW
  have hW_stride_lt := bkzCellKind_stride_lt cfg ctx.cfgValid .bkzW
  set L := detLimbBound cfg
  obtain ⟨sb0, hc0, hpc0, hm0, hr0_21, hr0⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3637) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) pPref0.head sB hpc h29 ctx.acc
  have h0_21 : sb0.getReg .x21 = BitVec.ofNat 64 u := hr0_21.trans hU
  have h0_29 : sb0.getReg .x29 = BitVec.ofNat 64 heap := (hr0 .x29 (by decide)).trans h29
  have h0_30 : sb0.getReg .x30 = sB.getReg .x30 := hr0 .x30 (by decide)
  obtain ⟨sb1, hc1, hpc1, hm1, hr1_22, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3638) (by omega)
    .x22 .x21 (by decide) (-1) pPref0.tail.head sb0 hpc0
  have h1_22 : sb1.getReg .x22 = BitVec.ofNat 64 (u - 1) := by
    rw [hr1_22, h0_21]; exact bv_sub_one (by omega) (by have := ctx.sLe; omega)
  have h1_21 : sb1.getReg .x21 = BitVec.ofNat 64 u := (hr1 .x21 (by decide)).trans h0_21
  have h1_29 : sb1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h0_29
  have h1_30 : sb1.getReg .x30 = sB.getReg .x30 := (hr1 .x30 (by decide)).trans h0_30
  obtain ⟨sb2, hc2, hpc2, hm2, hr2_18, hr2⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3639) (by omega)
    .x18 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) hW_base_lt hW_stride_lt pPref1 sb1 hpc1 h1_29 h1_22
  have h2_21 : sb2.getReg .x21 = BitVec.ofNat 64 u := (hr2 .x21 (by decide) (by decide)).trans h1_21
  have h2_22 : sb2.getReg .x22 = BitVec.ofNat 64 (u - 1) := (hr2 .x22 (by decide) (by decide)).trans h1_22
  have h2_29 : sb2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide) (by decide)).trans h1_29
  have h2_30 : sb2.getReg .x30 = sB.getReg .x30 := (hr2 .x30 (by decide) (by decide)).trans h1_30
  have hm02 : sb2.mem = sB.mem := hm2.trans (hm1.trans hm0)
  obtain ⟨sb3, hc3, hpc3, hm3, hr3_23, hr3⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3654) (by omega)
    .x23 (by decide) (by unfold SLOT_POS; omega) pPref2.head sb2 hpc2 h2_29 ctx.acc
  have h3_23 : sb3.getReg .x23 = BitVec.ofNat 64 pos := hr3_23.trans ((congrFun hm02 _).trans hPos)
  have h3_18 : sb3.getReg .x18 = (AnyCell.bkz ⟨.bkzW, u - 1⟩).pointer cfg heap := (hr3 .x18 (by decide)).trans hr2_18
  have h3_21 : sb3.getReg .x21 = BitVec.ofNat 64 u := (hr3 .x21 (by decide)).trans h2_21
  have h3_22 : sb3.getReg .x22 = BitVec.ofNat 64 (u - 1) := (hr3 .x22 (by decide)).trans h2_22
  have h3_29 : sb3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : sb3.getReg .x30 = sB.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨sb4, hc4, hpc4, hm4, hr4_22, hr4⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 3655) (by omega)
    .x22 .x23 .x22 (by decide) pPref2.tail.head sb3 hpc3
  have h4_22 : sb4.getReg .x22 = BitVec.ofNat 64 (pos + (u - 1)) := by rw [hr4_22, h3_23, h3_22]; exact bv_add_nat
  have h4_18 : sb4.getReg .x18 = (AnyCell.bkz ⟨.bkzW, u - 1⟩).pointer cfg heap := (hr4 .x18 (by decide)).trans h3_18
  have h4_21 : sb4.getReg .x21 = BitVec.ofNat 64 u := (hr4 .x21 (by decide)).trans h3_21
  have h4_29 : sb4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : sb4.getReg .x30 = sB.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨sb5, hc5, hpc5, hm5, hr5_19, hr5⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3656) (by omega)
    .x19 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant)
    pPref3 sb4 hpc4 h4_29 h4_22
  have h5_18 : sb5.getReg .x18 = (AnyCell.bkz ⟨.bkzW, u - 1⟩).pointer cfg heap := (hr5 .x18 (by decide) (by decide)).trans h4_18
  have h5_21 : sb5.getReg .x21 = BitVec.ofNat 64 u := (hr5 .x21 (by decide) (by decide)).trans h4_21
  have h5_29 : sb5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide) (by decide)).trans h4_29
  have h5_30 : sb5.getReg .x30 = sB.getReg .x30 := (hr5 .x30 (by decide) (by decide)).trans h4_30
  obtain ⟨sb6, hc6, hpc6, hm6, hr6_20, hr6⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3671) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) hW_base_lt hW_stride_lt pPref4 sb5 hpc5 h5_29 h5_21
  have h6_18 : sb6.getReg .x18 = (AnyCell.bkz ⟨.bkzW, u - 1⟩).pointer cfg heap := (hr6 .x18 (by decide) (by decide)).trans h5_18
  have h6_19 : sb6.getReg .x19 = (AnyCell.base ⟨.determinant, pos + (u - 1)⟩).pointer cfg heap := (hr6 .x19 (by decide) (by decide)).trans hr5_19
  have h6_29 : sb6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide) (by decide)).trans h5_29
  have h6_30 : sb6.getReg .x30 = sB.getReg .x30 := (hr6 .x30 (by decide) (by decide)).trans h5_30
  have hm06 : sb6.mem = sB.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans hm02)))
  have hreal6 := hreal.of_mem_eq hm06
  have hWp_prev : (AnyCell.bkz ⟨.bkzW, u - 1⟩).placed cfg := by change u - 1 < cfg.beta; have := ctx.sLe; omega
  have hWp_cur : (AnyCell.bkz ⟨.bkzW, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hDp : (AnyCell.base ⟨.determinant, pos + (u - 1)⟩).placed cfg := by
    change pos + (u - 1) < 1025; have := ctx.stopLe; omega
  have hWl_prev : IsLive (liveWithW live u) (.bkz ⟨.bkzW, u - 1⟩) := Or.inr ⟨rfl, by dsimp; omega⟩
  let mLen := Digit32Cell.usedLength sb6 ((AnyCell.bkz ⟨.bkzW, u - 1⟩).pointer cfg heap)
  let nLen := Digit32Cell.usedLength sb6 ((AnyCell.base ⟨.determinant, pos + (u - 1)⟩).pointer cfg heap)
  have hm_le : mLen ≤ (u - 1) * L + 1 := by
    apply hreal6.usedLength_le hWp_prev hWl_prev (by omega)
    rw [hWprev]
    have hpr := ctx.mPrefixProd_bounds_det (u - 1) (by omega)
    exact natAbs_lt_two_pow_of_pos_lt hpr.1 (lt_of_le_of_lt hpr.2.1 (pow_lt_pow_right₀ (by norm_num) (by dsimp [L]; omega)))
  have hn_le : nLen ≤ L := by
    apply hreal6.usedLength_le hDp trivial hL_pos
    rw [hnat.det_eq ⟨u - 1, by omega⟩]
    exact ctx.dBound_det ⟨u - 1, by omega⟩
  have hfits : mLen + nLen ≤ (AnyCell.bkz ⟨.bkzW, u⟩).capacity cfg := by
    change mLen + nLen ≤ cfg.capW
    have h1 : (u - 1) * L + 1 + L = u * L + 1 := by
      have : (u - 1) + 1 = u := by omega
      calc (u - 1) * L + 1 + L = ((u - 1) + 1) * L + 1 := by ring
        _ = u * L + 1 := by rw [this]
    have h2 : u * L ≤ (cfg.beta - 1) * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
    omega
  obtain ⟨sb7, ms, mc, hmul, hms_le, hmc_le⟩ := call_mul_live (cfg := cfg) (regions := regions)
    (caller := 3686) (by omega) pPref5.head sb6 hpc6 hreal6 ctx.acc
    (.bkz ⟨.bkzW, u - 1⟩) (.base ⟨.determinant, pos + (u - 1)⟩) (.bkz ⟨.bkzW, u⟩)
    hWp_prev hWl_prev hDp trivial hWp_cur
    (by intro h; injection h with h'; injection h'; omega) (by intro h; cases h)
    h6_18 h6_19 hr6_20 mLen nLen rfl rfl hfits
  have hmc_bound : 46 + mc ≤ 14 * (cfg.beta * L + 2) * L + 21 * (cfg.beta * L + 2) + 11 * L + 75 := by
    have hm' : mLen ≤ cfg.beta * L + 2 := by
      have : (u - 1) * L ≤ cfg.beta * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
      omega
    have h1 : 14 * mLen * nLen ≤ 14 * (cfg.beta * L + 2) * L := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm') hn_le
    have h2 : 21 * mLen ≤ 21 * (cfg.beta * L + 2) := Nat.mul_le_mul_left 21 hm'
    have h3 : 11 * nLen ≤ 11 * L := Nat.mul_le_mul_left 11 hn_le
    omega
  have hlive_eq : addLive (liveWithW live u) (.bkz ⟨.bkzW, u⟩) = liveWithW live (u + 1) := by
    funext bc; apply propext; simp only [liveWithW, addLive]
    constructor
    · rintro ((h | ⟨hk, hi⟩) | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨hk, by omega⟩
      · exact Or.inr ⟨rfl, by dsimp; omega⟩
    · rintro (h | ⟨hk, hi⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hlt : bc.index < u
        · exact Or.inl (Or.inr ⟨hk, hlt⟩)
        · right; cases bc; simp_all; omega
  have hval_eq : cells (.bkz ⟨.bkzW, u - 1⟩) * cells (.base ⟨.determinant, pos + (u - 1)⟩) =
      mPrefixProd m u := by
    rw [hWprev, hnat.det_eq ⟨u - 1, by omega⟩]
    have hsub : (u - 1) + 1 = u := by omega
    have hpr := mPrefixProd_succ m (u := u - 1) (by omega)
    rw [hsub] at hpr; exact hpr.symm
  have hcps_all := ((((hc0.trans hc1).trans hc2).trans hc3).trans (hc4.trans (hc5.trans hc6))).trans hmul.execution
  refine ⟨sb7, _, _, hcps_all, by omega, by omega, hmul.pc,
    by rw [← hlive_eq, ← hval_eq]; exact hmul.realizes,
    (CellControl64.of_memory hm06).trans hmul.controls,
    (hmul.registers .x29 (Or.inl rfl)).trans h6_29,
    (hmul.registers .x30 (Or.inr rfl)).trans h6_30⟩

/-- Helper: body of `blk03`'s suffix loop (`3698 → 3792`). -/
private theorem blk03_suffBody_at {cfg : BkzConfig} {L : Nat} {regions : Option MemoryRegions}
    {heap pos stop r : Nat} {m : EnumModel (stop - pos)}
    (ctx : EnumModelCtx cfg L regions heap pos stop m)
    (hr : r < stop - pos - 1)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hnat : HasBlockMem cells pos stop m)
    (hW0 : cells (.base ⟨.wide, 0⟩) = mSuffixAcc m r)
    (hWidx : cells (.bkz ⟨.bkzW, stop - pos - 2 - r⟩) =
      mPrefixProd m (stop - pos - 2 - r))
    (pS0 : CodeSlice (bkzImage cfg) 3710 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0))
    (pS1 : CodeSlice (bkzImage cfg) 3718 [.LD .x21 .x29 (immediate SLOT_STOP), .LD .x22 .x29 (immediate SLOT_R), .SUB .x21 .x21 .x22])
    (pS2 : CodeSlice (bkzImage cfg) 3721 (loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride))
    (pS3 : CodeSlice (bkzImage cfg) 3736 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1))
    (pS4 : CodeSlice (bkzImage cfg) 3744 [.JAL .x1 (jalOff 3744 LEAF_MUL)])
    (pS5 : CodeSlice (bkzImage cfg) 3745 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1))
    (pS6 : CodeSlice (bkzImage cfg) 3753 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0))
    (pS7 : CodeSlice (bkzImage cfg) 3761 [.JAL .x1 (jalOff 3761 LEAF_COPY), .LD .x21 .x29 (immediate SLOT_LIMIT),
      .ADDI .x21 .x21 (-1), .LD .x22 .x29 (immediate SLOT_R), .SUB .x21 .x21 .x22, .SD .x29 .x21 (immediate SLOT_TMP0)])
    (pS8 : CodeSlice (bkzImage cfg) 3767 (loadCellPtrReg .x18 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg)))
    (pS9 : CodeSlice (bkzImage cfg) 3782 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0))
    (pS10 : CodeSlice (bkzImage cfg) 3790 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2))
    (pS11 : CodeSlice (bkzImage cfg) 3798 [.JAL .x1 (jalOff 3798 LEAF_MUL)])
    (pS12 : CodeSlice (bkzImage cfg) 3799 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2))
    (pS13 : CodeSlice (bkzImage cfg) 3807 [.LD .x21 .x29 (immediate SLOT_TMP0)])
    (pS14 : CodeSlice (bkzImage cfg) 3808 (loadCellPtrReg .x20 .x21 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg)))
    (pS15 : CodeSlice (bkzImage cfg) 3823 [.JAL .x1 (jalOff 3823 LEAF_COPY)])
    (sB : State) (hpc : sB.pc = pcAt 3710)
    (h29 : sB.getReg .x29 = BitVec.ofNat 64 heap)
    (hR : sB.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r)
    (hLim : sB.getMem (slotAddress heap SLOT_LIMIT) = BitVec.ofNat 64 (stop - pos - 1))
    (hStop : sB.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop)
    (hreal : RealizesLive cfg sB heap (liveWithW live (stop - pos)) cells words) :
    let s := stop - pos
    let idx := s - 2 - r
    let L := detLimbBound cfg
    let M := cfg.beta * L + 2
    let capCyc := 28 * M * M + 80 * M + 190
    ∃ t steps cycles cells',
      Cps (bkzImage cfg) regions sB t steps cycles ∧
      steps ≤ capCyc ∧ cycles ≤ capCyc ∧
      t.pc = pcAt IDX_W_SUFF_TAIL ∧
      RealizesLive cfg t heap (liveWithW live s) cells' words ∧
      BaseNonWideEq cells cells' ∧
      cells' (.base ⟨.wide, 0⟩) = mSuffixAcc m (r + 1) ∧
      cells' (.bkz ⟨.bkzW, idx⟩) = mWeight m ⟨idx, by omega⟩ ∧
      (∀ bc : BkzCell, bc ≠ ⟨.bkzW, idx⟩ → cells' (.bkz bc) = cells (.bkz bc)) ∧
      SlotsBelowEq heap 58 sB t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = sB.getReg .x30 := by
  dsimp only
  have hβ256 := ctx.beta_le_512
  have hm256 := ctx.maxDim_le_512
  have hs_ge2 := ctx.s_ge_two
  have hcapW := capW_ge hm256
  have hw_le_p := cfg.capW_le_capP
  have hwide := wide_ge_capP ctx.cfgValid
  have hL_pos := detLimbBound_pos cfg
  have hW_base_lt := bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzW
  have hW_stride_lt := bkzCellKind_stride_lt cfg ctx.cfgValid .bkzW
  let s := stop - pos
  let idx := s - 2 - r
  set L := detLimbBound cfg
  -- Step 1 (`3698..3727`): `wide[1] := wide[0] * det[stop - r]`
  obtain ⟨ss0, hc0, hpc0, hm0, hr0_18, hr0⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3710) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) pS0 sB hpc h29
  have h0_29 : ss0.getReg .x29 = BitVec.ofNat 64 heap := (hr0 .x29 (by decide)).trans h29
  have h0_30 : ss0.getReg .x30 = sB.getReg .x30 := hr0 .x30 (by decide)
  obtain ⟨ss1, hc1, hpc1, hm1, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3718) (by omega)
    .x21 (by decide) (by unfold SLOT_STOP; omega) pS1.head ss0 hpc0 h0_29 ctx.acc
  have h1_21 : ss1.getReg .x21 = BitVec.ofNat 64 stop := hr1_21.trans ((congrFun hm0 _).trans hStop)
  have h1_18 : ss1.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr1 .x18 (by decide)).trans hr0_18
  have h1_29 : ss1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h0_29
  have h1_30 : ss1.getReg .x30 = sB.getReg .x30 := (hr1 .x30 (by decide)).trans h0_30
  obtain ⟨ss2, hc2, hpc2, hm2, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3719) (by omega)
    .x22 (by decide) (by unfold SLOT_R; omega) pS1.tail.head ss1 hpc1 h1_29 ctx.acc
  have h2_22 : ss2.getReg .x22 = BitVec.ofNat 64 r := hr2_22.trans ((congrFun (hm1.trans hm0) _).trans hR)
  have h2_21 : ss2.getReg .x21 = BitVec.ofNat 64 stop := (hr2 .x21 (by decide)).trans h1_21
  have h2_18 : ss2.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr2 .x18 (by decide)).trans h1_18
  have h2_29 : ss2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : ss2.getReg .x30 = sB.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨ss3, hc3, hpc3, hm3, hr3_21, hr3⟩ := ex_sub (whole := bkzImage cfg) (regions := regions) (idx := 3720) (by omega)
    .x21 .x21 .x22 (by decide) pS1.tail.tail.head ss2 hpc2
  have h3_21 : ss3.getReg .x21 = BitVec.ofNat 64 (stop - r) := by
    rw [hr3_21, h2_21, h2_22]; exact bv_sub_nat (by omega) (by have := ctx.stopLe; omega)
  have h3_18 : ss3.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr3 .x18 (by decide)).trans h2_18
  have h3_29 : ss3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : ss3.getReg .x30 = sB.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨ss4, hc4, hpc4, hm4, hr4_19, hr4⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3721) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant)
    pS2 ss3 hpc3 h3_29 h3_21
  have h4_18 : ss4.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr4 .x18 (by decide) (by decide)).trans h3_18
  have h4_29 : ss4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide) (by decide)).trans h3_29
  have h4_30 : ss4.getReg .x30 = sB.getReg .x30 := (hr4 .x30 (by decide) (by decide)).trans h3_30
  obtain ⟨ss5, hc5, hpc5, hm5, hr5_20, hr5⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3736) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) pS3 ss4 hpc4 h4_29
  have h5_18 : ss5.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr5 .x18 (by decide)).trans h4_18
  have h5_19 : ss5.getReg .x19 = (AnyCell.base ⟨.determinant, stop - r⟩).pointer cfg heap := (hr5 .x19 (by decide)).trans hr4_19
  have h5_29 : ss5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : ss5.getReg .x30 = sB.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  have hm05 : ss5.mem = sB.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))
  have hreal5 := hreal.of_mem_eq hm05
  have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
  have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
  have hW2_p : (AnyCell.base ⟨.wide, 2⟩).placed cfg := by change 2 < 4; omega
  have hDr_p : (AnyCell.base ⟨.determinant, stop - r⟩).placed cfg := by
    change stop - r < 1025; have := ctx.stopLe; omega
  let m1 := Digit32Cell.usedLength ss5 ((AnyCell.base ⟨.wide, 0⟩).pointer cfg heap)
  let n1 := Digit32Cell.usedLength ss5 ((AnyCell.base ⟨.determinant, stop - r⟩).pointer cfg heap)
  have hm1_le : m1 ≤ r * L + 1 := by
    apply hreal5.usedLength_le hW0_p trivial (by omega); rw [hW0]
    have hsb := ctx.mSuffixAcc_bounds_det r (by omega)
    exact natAbs_lt_two_pow_of_pos_lt hsb.1 (lt_of_le_of_lt hsb.2.1 (pow_lt_pow_right₀ (by norm_num) (by dsimp [L]; omega)))
  have hn1_le : n1 ≤ L := by
    apply hreal5.usedLength_le hDr_p trivial hL_pos
    have hsr : pos + (stop - pos - r) = stop - r := by omega
    rw [← hsr, hnat.det_eq ⟨stop - pos - r, by omega⟩]
    exact ctx.dBound_det ⟨stop - pos - r, by omega⟩
  have hfits1 : m1 + n1 ≤ (AnyCell.base ⟨.wide, 1⟩).capacity cfg := by
    change m1 + n1 ≤ Kind.wide.capacity
    have h1 : r * L + L = (r + 1) * L := by ring
    have h2 : (r + 1) * L ≤ (cfg.beta - 1) * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
    omega
  obtain ⟨ss6, ms1, mc1, hmul1, hms1_le, hmc1_le⟩ := call_mul_live (cfg := cfg) (regions := regions)
    (caller := 3744) (by omega) pS4.head ss5 hpc5 hreal5 ctx.acc
    (.base ⟨.wide, 0⟩) (.base ⟨.determinant, stop - r⟩) (.base ⟨.wide, 1⟩)
    hW0_p trivial hDr_p trivial hW1_p (by intro h; cases h) (by intro h; cases h) h5_18 h5_19 hr5_20 m1 n1 rfl rfl hfits1
  have h6_29 : ss6.getReg .x29 = BitVec.ofNat 64 heap := (hmul1.registers .x29 (Or.inl rfl)).trans h5_29
  have h6_30 : ss6.getReg .x30 = sB.getReg .x30 := (hmul1.registers .x30 (Or.inr rfl)).trans h5_30
  -- Simplify cell map 1 (`cells1`):
  let cells1 := updateMap cells (.base ⟨.wide, 1⟩) (mSuffixAcc m (r + 1))
  have hreal6 : RealizesLive cfg ss6 heap (liveWithW live s) cells1 words := by
    have hmul_eq : cells (.base ⟨.wide, 0⟩) * cells (.base ⟨.determinant, stop - r⟩) =
        mSuffixAcc m (r + 1) := by
      have hsr : pos + (stop - pos - r) = stop - r := by omega
      rw [hW0, ← hsr, hnat.det_eq ⟨stop - pos - r, by omega⟩, mSuffixAcc_succ m (by omega)]
    simpa only [cells1, hmul_eq, addLive] using hmul1.realizes
  -- Step 2 (`3727..3740`): `wide[0] := copy(wide[1])`
  obtain ⟨ss7, hc7, hpc7, hm7, hr7_18, hr7⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3745) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) pS5 ss6 hmul1.pc h6_29
  have h7_29 : ss7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : ss7.getReg .x30 = sB.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨ss8, hc8, hpc8, hm8, hr8_20, hr8⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3753) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) pS6 ss7 hpc7 h7_29
  have h8_18 : ss8.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr8 .x18 (by decide)).trans hr7_18
  have h8_29 : ss8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : ss8.getReg .x30 = sB.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  have hreal8 := (hreal6.of_mem_eq hm7).of_mem_eq hm8
  let c1 := Digit32Cell.usedLength ss8 ((AnyCell.base ⟨.wide, 1⟩).pointer cfg heap)
  have hc1_le : c1 ≤ (r + 1) * L := by
    apply hreal8.usedLength_le hW1_p trivial (Nat.mul_pos (by omega) hL_pos)
    simp only [cells1, updateMap, ↓reduceIte]
    have hsb := ctx.mSuffixAcc_bounds_det (r + 1) (by omega)
    exact natAbs_lt_two_pow_of_pos_lt hsb.1 (hsb.2.2 (by omega))
  have hfits_c1 : c1 ≤ (AnyCell.base ⟨.wide, 0⟩).capacity cfg := by
    change c1 ≤ Kind.wide.capacity
    have : (r + 1) * L ≤ (cfg.beta - 1) * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
    omega
  obtain ⟨ss9, hcopy1, _⟩ := call_copy_live (cfg := cfg) (regions := regions)
    (caller := 3761) (by omega) pS7.head ss8 hpc8 hreal8 ctx.acc
    (.base ⟨.wide, 1⟩) (.base ⟨.wide, 0⟩) hW1_p trivial hW0_p (by decide) h8_18 hr8_20 c1 rfl hfits_c1
  have h9_29 : ss9.getReg .x29 = BitVec.ofNat 64 heap := (hcopy1.registers .x29 (Or.inl rfl)).trans h8_29
  have h9_30 : ss9.getReg .x30 = sB.getReg .x30 := (hcopy1.registers .x30 (Or.inr rfl)).trans h8_30
  let cells2 := updateMap cells1 (.base ⟨.wide, 0⟩) (mSuffixAcc m (r + 1))
  have hreal9 : RealizesLive cfg ss9 heap (liveWithW live s) cells2 words := by
    simpa only [cells2, cells1, updateMap, ↓reduceIte, addLive] using hcopy1.realizes
  have hcf_09 : ControlFrame sB ss9 heap :=
    (((CellControl64.of_memory hm05).trans hmul1.controls).trans
      ((CellControl64.of_memory hm7).trans (CellControl64.of_memory hm8))).trans hcopy1.controls
  -- Step 3 (`3740..3745`): `SLOT_TMP0 := idx`
  obtain ⟨ss10, hc10, hpc10, hm10, hr10_21, hr10⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3762) (by omega)
    .x21 (by decide) (by unfold SLOT_LIMIT; omega) pS7.tail.head ss9 hcopy1.pc h9_29 ctx.acc
  have h10_21 : ss10.getReg .x21 = BitVec.ofNat 64 (s - 1) := hr10_21.trans ((hcf_09 SLOT_LIMIT (by unfold SLOT_LIMIT; omega)).trans hLim)
  have h10_29 : ss10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
  have h10_30 : ss10.getReg .x30 = sB.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
  obtain ⟨ss11, hc11, hpc11, hm11, hr11_21, hr11⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3763) (by omega)
    .x21 .x21 (by decide) (-1) pS7.tail.tail.head ss10 hpc10
  have h11_21 : ss11.getReg .x21 = BitVec.ofNat 64 (s - 2) := by
    rw [hr11_21, h10_21]; exact bv_sub_one (by omega) (by have := ctx.sLe; omega)
  have h11_29 : ss11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 : ss11.getReg .x30 = sB.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
  obtain ⟨ss12, hc12, hpc12, hm12, hr12_22, hr12⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3764) (by omega)
    .x22 (by decide) (by unfold SLOT_R; omega) pS7.tail.tail.tail.head ss11 hpc11 h11_29 ctx.acc
  have h12_22 : ss12.getReg .x22 = BitVec.ofNat 64 r :=
    hr12_22.trans ((congrFun (hm11.trans hm10) _).trans ((hcf_09 SLOT_R (by unfold SLOT_R; omega)).trans hR))
  have h12_21 : ss12.getReg .x21 = BitVec.ofNat 64 (s - 2) := (hr12 .x21 (by decide)).trans h11_21
  have h12_29 : ss12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29 (by decide)).trans h11_29
  have h12_30 : ss12.getReg .x30 = sB.getReg .x30 := (hr12 .x30 (by decide)).trans h11_30
  obtain ⟨ss13, hc13, hpc13, hm13, hr13_21, hr13⟩ := ex_sub (whole := bkzImage cfg) (regions := regions) (idx := 3765) (by omega)
    .x21 .x21 .x22 (by decide) pS7.tail.tail.tail.tail.head ss12 hpc12
  have h13_21 : ss13.getReg .x21 = BitVec.ofNat 64 idx := by
    rw [hr13_21, h12_21, h12_22]; exact bv_sub_nat (by omega) (by have := ctx.sLe; omega)
  have h13_29 : ss13.getReg .x29 = BitVec.ofNat 64 heap := (hr13 .x29 (by decide)).trans h12_29
  have h13_30 : ss13.getReg .x30 = sB.getReg .x30 := (hr13 .x30 (by decide)).trans h12_30
  have hm9_13 : ss13.mem = ss9.mem := hm13.trans (hm12.trans (hm11.trans hm10))
  obtain ⟨ss14, hc14, hpc14, hreal14, h14_tmp0, h14_slots, hr14⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3766) (by omega)
    .x21 (by unfold SLOT_TMP0; omega) pS7.tail.tail.tail.tail.tail.head ss13 hpc13 h13_29 (hreal9.of_mem_eq hm9_13) ctx.acc
  have h14_21 : ss14.getReg .x21 = BitVec.ofNat 64 idx := (hr14 .x21).trans h13_21
  have h14_29 : ss14.getReg .x29 = BitVec.ofNat 64 heap := (hr14 .x29).trans h13_29
  have h14_30 : ss14.getReg .x30 = sB.getReg .x30 := (hr14 .x30).trans h13_30
  have h14_t0 : ss14.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 idx := h14_tmp0.trans h13_21
  -- Step 4 (`3745..3771`): `wide[2] := bkzW[idx] * wide[0]`
  obtain ⟨ss15, hc15, hpc15, hm15, hr15_18, hr15⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3767) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) hW_base_lt hW_stride_lt pS8 ss14 hpc14 h14_29 h14_21
  have h15_29 : ss15.getReg .x29 = BitVec.ofNat 64 heap := (hr15 .x29 (by decide) (by decide)).trans h14_29
  have h15_30 : ss15.getReg .x30 = sB.getReg .x30 := (hr15 .x30 (by decide) (by decide)).trans h14_30
  obtain ⟨ss16, hc16, hpc16, hm16, hr16_19, hr16⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3782) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) pS9 ss15 hpc15 h15_29
  have h16_18 : ss16.getReg .x18 = (AnyCell.bkz ⟨.bkzW, idx⟩).pointer cfg heap := (hr16 .x18 (by decide)).trans hr15_18
  have h16_29 : ss16.getReg .x29 = BitVec.ofNat 64 heap := (hr16 .x29 (by decide)).trans h15_29
  have h16_30 : ss16.getReg .x30 = sB.getReg .x30 := (hr16 .x30 (by decide)).trans h15_30
  obtain ⟨ss17, hc17, hpc17, hm17, hr17_20, hr17⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3790) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) pS10 ss16 hpc16 h16_29
  have h17_18 : ss17.getReg .x18 = (AnyCell.bkz ⟨.bkzW, idx⟩).pointer cfg heap := (hr17 .x18 (by decide)).trans h16_18
  have h17_19 : ss17.getReg .x19 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr17 .x19 (by decide)).trans hr16_19
  have h17_29 : ss17.getReg .x29 = BitVec.ofNat 64 heap := (hr17 .x29 (by decide)).trans h16_29
  have h17_30 : ss17.getReg .x30 = sB.getReg .x30 := (hr17 .x30 (by decide)).trans h16_30
  have hm14_17 : ss17.mem = ss14.mem := hm17.trans (hm16.trans hm15)
  have hreal17 := hreal14.of_mem_eq hm14_17
  have hWidx_p : (AnyCell.bkz ⟨.bkzW, idx⟩).placed cfg := by change idx < cfg.beta; have := ctx.sLe; omega
  have hWidx_l : IsLive (liveWithW live s) (.bkz ⟨.bkzW, idx⟩) := Or.inr ⟨rfl, by dsimp; omega⟩
  have hc2_idx : cells2 (.bkz ⟨.bkzW, idx⟩) = mPrefixProd m idx := by
    simp only [cells2, cells1, updateMap, reduceCtorEq, ↓reduceIte]; exact hWidx
  have hc2_w0 : cells2 (.base ⟨.wide, 0⟩) = mSuffixAcc m (r + 1) := by
    simp only [cells2, updateMap, ↓reduceIte]
  let m2 := Digit32Cell.usedLength ss17 ((AnyCell.bkz ⟨.bkzW, idx⟩).pointer cfg heap)
  let n2 := Digit32Cell.usedLength ss17 ((AnyCell.base ⟨.wide, 0⟩).pointer cfg heap)
  have hm2_le : m2 ≤ idx * L + 1 := by
    apply hreal17.usedLength_le hWidx_p hWidx_l (by omega); rw [hc2_idx]
    have hpr := ctx.mPrefixProd_bounds_det idx (by omega)
    exact natAbs_lt_two_pow_of_pos_lt hpr.1 (lt_of_le_of_lt hpr.2.1 (pow_lt_pow_right₀ (by norm_num) (by dsimp [L]; omega)))
  have hn2_le : n2 ≤ (r + 1) * L := by
    apply hreal17.usedLength_le hW0_p trivial (Nat.mul_pos (by omega) hL_pos); rw [hc2_w0]
    have hsb := ctx.mSuffixAcc_bounds_det (r + 1) (by omega)
    exact natAbs_lt_two_pow_of_pos_lt hsb.1 (hsb.2.2 (by omega))
  have hfits2 : m2 + n2 ≤ (AnyCell.base ⟨.wide, 2⟩).capacity cfg := by
    change m2 + n2 ≤ Kind.wide.capacity
    have hsum : idx * L + (r + 1) * L = (s - 1) * L := by
      have : idx + (r + 1) = s - 1 := by omega
      rw [← Nat.add_mul, this]
    have : (s - 1) * L ≤ (cfg.beta - 1) * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
    omega
  obtain ⟨ss18, ms2, mc2, hmul2, hms2_le, hmc2_le⟩ := call_mul_live (cfg := cfg) (regions := regions)
    (caller := 3798) (by omega) pS11.head ss17 hpc17 hreal17 ctx.acc
    (.bkz ⟨.bkzW, idx⟩) (.base ⟨.wide, 0⟩) (.base ⟨.wide, 2⟩)
    hWidx_p hWidx_l hW0_p trivial hW2_p (by intro h; cases h) (by intro h; cases h) h17_18 h17_19 hr17_20 m2 n2 rfl rfl hfits2
  have h18_29 : ss18.getReg .x29 = BitVec.ofNat 64 heap := (hmul2.registers .x29 (Or.inl rfl)).trans h17_29
  have h18_30 : ss18.getReg .x30 = sB.getReg .x30 := (hmul2.registers .x30 (Or.inr rfl)).trans h17_30
  have hprod_eq : mPrefixProd m idx * mSuffixAcc m (r + 1) =
      mWeight m ⟨idx, by omega⟩ := by
    unfold mWeight mSuffixProd; congr 2; dsimp [idx, s]; omega
  let cells3 := updateMap cells2 (.base ⟨.wide, 2⟩) (mWeight m ⟨idx, by omega⟩)
  have hreal18 : RealizesLive cfg ss18 heap (liveWithW live s) cells3 words := by
    have hmul_eq : cells2 (.bkz ⟨.bkzW, idx⟩) * cells2 (.base ⟨.wide, 0⟩) =
        mWeight m ⟨idx, by omega⟩ := by rw [hc2_idx, hc2_w0, hprod_eq]
    simpa only [cells3, hmul_eq, addLive] using hmul2.realizes
  -- Step 5 (`3771..3792`): `bkzW[idx] := copy(wide[2])`
  obtain ⟨ss19, hc19, hpc19, hm19, hr19_18, hr19⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3799) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) pS12 ss18 hmul2.pc h18_29
  have h19_29 : ss19.getReg .x29 = BitVec.ofNat 64 heap := (hr19 .x29 (by decide)).trans h18_29
  have h19_30 : ss19.getReg .x30 = sB.getReg .x30 := (hr19 .x30 (by decide)).trans h18_30
  obtain ⟨ss20, hc20, hpc20, hm20, hr20_21, hr20⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3807) (by omega)
    .x21 (by decide) (by unfold SLOT_TMP0; omega) pS13.head ss19 hpc19 h19_29 ctx.acc
  have h20_21 : ss20.getReg .x21 = BitVec.ofNat 64 idx :=
    hr20_21.trans ((congrFun hm19 _).trans ((hmul2.controls SLOT_TMP0 (by unfold SLOT_TMP0; omega)).trans ((congrFun hm14_17 _).trans h14_t0)))
  have h20_18 : ss20.getReg .x18 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr20 .x18 (by decide)).trans hr19_18
  have h20_29 : ss20.getReg .x29 = BitVec.ofNat 64 heap := (hr20 .x29 (by decide)).trans h19_29
  have h20_30 : ss20.getReg .x30 = sB.getReg .x30 := (hr20 .x30 (by decide)).trans h19_30
  obtain ⟨ss21, hc21, hpc21, hm21, hr21_20, hr21⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3808) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) hW_base_lt hW_stride_lt pS14 ss20 hpc20 h20_29 h20_21
  have h21_18 : ss21.getReg .x18 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr21 .x18 (by decide) (by decide)).trans h20_18
  have h21_29 : ss21.getReg .x29 = BitVec.ofNat 64 heap := (hr21 .x29 (by decide) (by decide)).trans h20_29
  have h21_30 : ss21.getReg .x30 = sB.getReg .x30 := (hr21 .x30 (by decide) (by decide)).trans h20_30
  have hreal21 := ((hreal18.of_mem_eq hm19).of_mem_eq hm20).of_mem_eq hm21
  let c2 := Digit32Cell.usedLength ss21 ((AnyCell.base ⟨.wide, 2⟩).pointer cfg heap)
  have hc2_le : c2 ≤ (s - 1) * L := by
    apply hreal21.usedLength_le hW2_p trivial (Nat.mul_pos (by omega) hL_pos)
    simp only [cells3, updateMap, ↓reduceIte]
    have hwb := ctx.mWeight_bounds_det ⟨idx, by omega⟩
    exact natAbs_lt_two_pow_of_pos_lt hwb.1 hwb.2
  have hfits_c2 : c2 ≤ (AnyCell.bkz ⟨.bkzW, idx⟩).capacity cfg := by
    change c2 ≤ cfg.capW
    have : (s - 1) * L ≤ (cfg.beta - 1) * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
    omega
  obtain ⟨ss22, hcopy2, _⟩ := call_copy_live (cfg := cfg) (regions := regions)
    (caller := 3823) (by omega) pS15.head ss21 hpc21 hreal21 ctx.acc
    (.base ⟨.wide, 2⟩) (.bkz ⟨.bkzW, idx⟩) hW2_p trivial hWidx_p (by intro h; cases h) h21_18 hr21_20 c2 rfl hfits_c2
  have hlive_eq : addLive (liveWithW live s) (.bkz ⟨.bkzW, idx⟩) = liveWithW live s := by
    funext bc; apply propext; simp only [liveWithW, addLive]
    constructor; · rintro (h | rfl); exact h; exact Or.inr ⟨rfl, by dsimp; omega⟩
    · exact Or.inl
  let cells4 := updateMap cells3 (.bkz ⟨.bkzW, idx⟩) (mWeight m ⟨idx, by omega⟩)
  have hreal22 : RealizesLive cfg ss22 heap (liveWithW live s) cells4 words := by
    have hr := hcopy2.realizes; rw [hlive_eq] at hr
    simpa only [cells4, cells3, updateMap, ↓reduceIte] using hr
  have hcps_all := ((((((hc0.trans hc1).trans hc2).trans hc3).trans (hc4.trans hc5)).trans hmul1.execution).trans
    ((hc7.trans hc8).trans hcopy1.execution)).trans
    ((((((hc10.trans hc11).trans hc12).trans hc13).trans hc14).trans (((hc15.trans hc16).trans hc17).trans hmul2.execution)).trans
      (((hc19.trans hc20).trans hc21).trans hcopy2.execution))
  let totS := 34 + ms1 + (16 + (6 * c1 + 8)) + (36 + ms2) + (24 + (6 * c2 + 8))
  let totC := 35 + mc1 + (16 + (6 * c1 + 8)) + (37 + mc2) + (25 + (6 * c2 + 8))
  have htotC_le : totC ≤ 28 * (cfg.beta * L + 2) * (cfg.beta * L + 2) + 80 * (cfg.beta * L + 2) + 190 := by
    set M := cfg.beta * L + 2
    have hm1' : m1 ≤ M := by have : r * L ≤ cfg.beta * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega); omega
    have hn1' : n1 ≤ M := by have : 1 * L ≤ cfg.beta * L := Nat.mul_le_mul_right L (by have := ctx.cfgValid.2.2.1; omega); omega
    have hm2' : m2 ≤ M := by have : idx * L ≤ cfg.beta * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega); omega
    have hn2' : n2 ≤ M := by have : (r + 1) * L ≤ cfg.beta * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega); omega
    have hc1' : c1 ≤ M := by have : (r + 1) * L ≤ cfg.beta * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega); omega
    have hc2' : c2 ≤ M := by have : (s - 1) * L ≤ cfg.beta * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega); omega
    have hmul1_b : 14 * m1 * n1 ≤ 14 * M * M := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm1') hn1'
    have hmul2_b : 14 * m2 * n2 ≤ 14 * M * M := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm2') hn2'
    have h28 : 14 * M * M + 14 * M * M = 28 * M * M := by ring
    omega
  have hcf_14_22 : ControlFrame ss14 ss22 heap :=
    (((CellControl64.of_memory hm14_17).trans hmul2.controls).trans
      (((CellControl64.of_memory hm19).trans (CellControl64.of_memory hm20)).trans (CellControl64.of_memory hm21))).trans hcopy2.controls
  have hsl_58 : SlotsBelowEq heap 58 sB ss22 := by
    intro slot hslt
    exact (hcf_14_22 slot (by omega)).trans
      ((h14_slots slot (by omega) (by unfold SLOT_TMP0; omega)).trans ((congrFun hm9_13 _).trans (hcf_09 slot (by omega))))
  refine ⟨ss22, _, _, cells4, hcps_all,
    by omega, by omega, hcopy2.pc, hreal22,
    (((BaseNonWideEq.update_wide.trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_bkz),
    by simp only [cells4, cells3, cells2, updateMap, reduceCtorEq, ↓reduceIte]; rfl,
    by simp only [cells4, updateMap, idx, s, ↓reduceIte],
    fun bc hne => by
      have hne' : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzW, idx⟩ := fun h => hne (AnyCell.bkz.inj h)
      simp only [cells4, cells3, cells2, cells1, updateMap, hne', reduceCtorEq, ↓reduceIte],
    hsl_58, (hcopy2.registers .x29 (Or.inl rfl)).trans h21_29, (hcopy2.registers .x30 (Or.inr rfl)).trans h21_30⟩

theorem blk03_computeWeights_at {cfg : BkzConfig} {L : Nat} {regions : Option MemoryRegions}
    {heap pos stop : Nat} {m : EnumModel (stop - pos)}
    (ctx : EnumModelCtx cfg L regions heap pos stop m)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hnat : HasBlockMem cells pos stop m)
    (s0 : State) (hpc : s0.pc = pcAt IDX_COMPUTE_WEIGHTS)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hposSlot : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hstopSlot : s0.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop)
    (hsSlot : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hreal : RealizesLive cfg s0 heap live cells words) :
    ∃ t steps cycles cells',
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ blk03CyclesBound cfg ∧
      cycles ≤ blk03CyclesBound cfg ∧
      t.pc = pcAt IDX_BUDGET_INIT ∧
      RealizesLive cfg t heap (liveWithW live (stop - pos)) cells' words ∧
      BaseNonWideEq cells cells' ∧
      (∀ u : Fin (stop - pos), cells' (.bkz ⟨.bkzW, u.val⟩) = mWeight m u) ∧
      (∀ bc : BkzCell, bc.kind ≠ .bkzW → cells' (.bkz bc) = cells (.bkz bc)) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧
      t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b03
  unfold blk03_computeWeights at hslices
  have hβ256 := ctx.beta_le_512
  have hs_ge2 := ctx.s_ge_two
  have hbs := ctx.heap_base_space
  let s := stop - pos
  set L := detLimbBound cfg
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3629) (by unfold IDX_COMPUTE_WEIGHTS; rw [len_loadCellPtrConst])
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3633) rfl
  have ⟨pPrefHead, hslices⟩ := hslices.seq_cons_eq (next := 3637) (by rw [len_loopHead])
  have ⟨pPref0, hslices⟩ := hslices.seq_cons_eq (next := 3639) rfl
  have ⟨pPref1, hslices⟩ := hslices.seq_cons_eq (next := 3654) (by rw [len_loadCellPtrReg])
  have ⟨pPref2, hslices⟩ := hslices.seq_cons_eq (next := 3656) rfl
  have ⟨pPref3, hslices⟩ := hslices.seq_cons_eq (next := 3671) (by rw [len_loadCellPtrReg])
  have ⟨pPref4, hslices⟩ := hslices.seq_cons_eq (next := 3686) (by rw [len_loadCellPtrReg])
  have ⟨pPref5, hslices⟩ := hslices.seq_cons_eq (next := 3687) rfl
  have ⟨pPrefTail, hslices⟩ := hslices.seq_cons_eq (next := 3691) (by rw [len_loopTail])
  have ⟨pMid0, hslices⟩ := hslices.seq_cons_eq (next := 3699) (by rw [len_loadCellPtrConst])
  have ⟨pMid1, hslices⟩ := hslices.seq_cons_eq (next := 3706) rfl
  have ⟨pSuffHead, hslices⟩ := hslices.seq_cons_eq (next := 3710) (by rw [len_loopHead])
  have ⟨pS0, hslices⟩ := hslices.seq_cons_eq (next := 3718) (by rw [len_loadCellPtrConst])
  have ⟨pS1, hslices⟩ := hslices.seq_cons_eq (next := 3721) rfl
  have ⟨pS2, hslices⟩ := hslices.seq_cons_eq (next := 3736) (by rw [len_loadCellPtrReg])
  have ⟨pS3, hslices⟩ := hslices.seq_cons_eq (next := 3744) (by rw [len_loadCellPtrConst])
  have ⟨pS4, hslices⟩ := hslices.seq_cons_eq (next := 3745) rfl
  have ⟨pS5, hslices⟩ := hslices.seq_cons_eq (next := 3753) (by rw [len_loadCellPtrConst])
  have ⟨pS6, hslices⟩ := hslices.seq_cons_eq (next := 3761) (by rw [len_loadCellPtrConst])
  have ⟨pS7, hslices⟩ := hslices.seq_cons_eq (next := 3767) rfl
  have ⟨pS8, hslices⟩ := hslices.seq_cons_eq (next := 3782) (by rw [len_loadCellPtrReg])
  have ⟨pS9, hslices⟩ := hslices.seq_cons_eq (next := 3790) (by rw [len_loadCellPtrConst])
  have ⟨pS10, hslices⟩ := hslices.seq_cons_eq (next := 3798) (by rw [len_loadCellPtrConst])
  have ⟨pS11, hslices⟩ := hslices.seq_cons_eq (next := 3799) rfl
  have ⟨pS12, hslices⟩ := hslices.seq_cons_eq (next := 3807) (by rw [len_loadCellPtrConst])
  have ⟨pS13, hslices⟩ := hslices.seq_cons_eq (next := 3808) rfl
  have ⟨pS14, hslices⟩ := hslices.seq_cons_eq (next := 3823) (by rw [len_loadCellPtrReg])
  have ⟨pS15, hslices⟩ := hslices.seq_cons_eq (next := 3824) rfl
  have ⟨pSuffTail, _⟩ := hslices.seq_cons_eq (next := 3828) (by rw [len_loopTail])
  -- Part A (`3619..3629`): `bkzW[0] := 1`, `SLOT_U := 1`
  have hW0_p : (BkzCell.mk .bkzW 0).placed cfg := by change 0 < cfg.beta; have := ctx.cfgValid.2.2.1; omega
  obtain ⟨sa0, hca0, hpca0, hma0, hra0_20, hra0⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3621) (by omega)
    .x20 (by decide) (by decide) (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) 0 (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzW, 0⟩ hW0_p) p0 s0 hpc h29
  obtain ⟨sa1, hca1, hpca1, hma1, hra1_10, hra1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3629) (by omega)
    .x10 .x0 (by decide) 1 p1.head sa0 hpca0
  have ha1_10 : sa1.getReg .x10 = BitVec.ofNat 64 1 := by rw [hra1_10, getReg_x0]; decide
  have ha1_20 : sa1.getReg .x20 = (AnyCell.bkz ⟨.bkzW, 0⟩).pointer cfg heap := (hra1 .x20 (by decide)).trans hra0_20
  have ha1_29 : sa1.getReg .x29 = BitVec.ofNat 64 heap := (hra1 .x29 (by decide)).trans ((hra0 .x29 (by decide)).trans h29)
  have ha1_30 : sa1.getReg .x30 = s0.getReg .x30 := (hra1 .x30 (by decide)).trans (hra0 .x30 (by decide))
  obtain ⟨sa2, ha2, _⟩ := call_set_small_live (cfg := cfg) (regions := regions) (caller := 3630) (by omega)
    p1.tail.head sa1 hpca1 ((hreal.of_mem_eq hma0).of_mem_eq hma1) ctx.acc (.bkz ⟨.bkzW, 0⟩) hW0_p ha1_20 (by rw [ha1_10]; exact digit_one)
  have ha2_29 : sa2.getReg .x29 = BitVec.ofNat 64 heap := (ha2.registers .x29 (Or.inl rfl)).trans ha1_29
  have ha2_30 : sa2.getReg .x30 = s0.getReg .x30 := (ha2.registers .x30 (Or.inr rfl)).trans ha1_30
  obtain ⟨sa3, hca3, hpca3, hma3, hra3_21, hra3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3631) (by omega)
    .x21 .x0 (by decide) 1 p1.tail.tail.head sa2 ha2.pc
  have ha3_21 : sa3.getReg .x21 = BitVec.ofNat 64 1 := by rw [hra3_21, getReg_x0]; decide
  have ha3_29 : sa3.getReg .x29 = BitVec.ofNat 64 heap := (hra3 .x29 (by decide)).trans ha2_29
  have ha3_30 : sa3.getReg .x30 = s0.getReg .x30 := (hra3 .x30 (by decide)).trans ha2_30
  obtain ⟨sa4, hca4, hpca4, hreal4, ha4_u, ha4_slots, hra4⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3632) (by omega)
    .x21 (by unfold SLOT_U; omega) p1.tail.tail.tail.head sa3 hpca3 ha3_29 (ha2.realizes.of_mem_eq hma3) ctx.acc
  have hcps_A : Cps (bkzImage cfg) regions s0 sa4 17 17 := (((hca0.trans hca1).trans ha2.execution).trans hca3).trans hca4
  have hslots_A : SlotsBelowEq heap 54 s0 sa4 :=
    (((SlotsBelowEq.of_mem_eq hma0).trans (SlotsBelowEq.of_mem_eq hma1)).trans (SlotsBelowEq.of_controlFrame (by omega) ha2.controls)).trans
      ((SlotsBelowEq.of_mem_eq hma3).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_U; omega) ha4_slots))
  -- Part B (`3629..3681`): Prefix loop via `blk03_prefBody_at`
  let prefBodyCyc : Nat := 14 * (cfg.beta * L + 2) * L + 21 * (cfg.beta * L + 2) + 11 * L + 85
  let InvPref : Nat → State → Prop := fun u st =>
    1 ≤ u ∧
    ∃ cells_u : AnyCell → Int,
      st.pc = pcAt IDX_W_PREF_HEAD ∧ st.getReg .x29 = BitVec.ofNat 64 heap ∧ st.getReg .x30 = s0.getReg .x30 ∧
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u ∧
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s ∧
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos ∧
      st.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop ∧
      RealizesLive cfg st heap (liveWithW live u) cells_u words ∧ BaseNonWideEq cells cells_u ∧
      (∀ v < u, cells_u (.bkz ⟨.bkzW, v⟩) = mPrefixProd m v) ∧
      (∀ bc : BkzCell, bc.kind ≠ .bkzW → cells_u (.bkz bc) = cells (.bkz bc)) ∧
      SlotsBelowEq heap 54 s0 st
  have hInvPref_init : InvPref 1 sa4 := by
    refine ⟨le_rfl, updateMap cells (.bkz ⟨.bkzW, 0⟩) 1, hpca4, (hra4 .x29).trans ha3_29, (hra4 .x30).trans ha3_30,
      ha4_u.trans ha3_21,
      (hslots_A SLOT_S (by unfold SLOT_S; omega)).trans hsSlot,
      (hslots_A SLOT_POS (by unfold SLOT_POS; omega)).trans hposSlot,
      (hslots_A SLOT_STOP (by unfold SLOT_STOP; omega)).trans hstopSlot, ?_, BaseNonWideEq.update_bkz, ?_, ?_, hslots_A⟩
    · rw [ha1_10] at hreal4
      have hlive_eq : liveWithW live 1 = addLive live (.bkz ⟨.bkzW, 0⟩) := by
        funext bc; apply propext; simp only [liveWithW, addLive]
        constructor
        · rintro (h | ⟨hk, hi⟩)
          · exact Or.inl h
          · right; cases bc; simp only [BkzCell.mk.injEq] at *; exact ⟨hk, by omega⟩
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr ⟨rfl, Nat.zero_lt_one⟩
      rw [hlive_eq]; exact hreal4
    · intro v hv; have hv0 : v = 0 := by omega
      subst hv0; simp only [updateMap, ↓reduceIte, mPrefixProd_zero]
    · intro bc hne; have h : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzW, 0⟩ := fun heq => hne (by cases heq; rfl)
      simp [updateMap, h]
  have hPrefLoop := forLoop_at (cfg := cfg) (regions := regions)
    (heap := heap) (slotIdx := SLOT_U) (slotBound := SLOT_S)
    (headIdx := IDX_W_PREF_HEAD) (tailIdx := IDX_W_PREF_TAIL) (exitIdx := IDX_W_PREF_EXIT)
    (bound := s) (bodySteps := prefBodyCyc) (bodyCycles := prefBodyCyc)
    (by unfold IDX_W_PREF_HEAD; omega) (by unfold IDX_W_PREF_TAIL; omega) (by unfold IDX_W_PREF_EXIT; omega)
    (by unfold SLOT_U; omega) (by unfold SLOT_S; omega) (by have := ctx.sLe; have := ctx.beta_le_512; omega)
    pPrefHead pPrefTail ctx.acc InvPref
    (fun i st _ ⟨_, _, hpc', h29', _, hU', hS', _, _, _, _, _, _, _⟩ => ⟨hpc', h29', hU', hS'⟩)
    (fun u st hu ⟨hu1, cells_u, _, _, h30', hU', hS', hPos', hStop', hreal_u, hbnw_u, hW_u, hoth_u, hsl_u⟩
      sB hBpc hBmem hB29 hB30 _ _ => by
      obtain ⟨sb7, ms, mc, hcps_b, hms_b, hmc_b, hpc7, hreal7, hcf7, h7_29, h7_30⟩ :=
        blk03_prefBody_at ctx hu1 hu (hnat.of_nonWideEq hbnw_u) (hW_u (u - 1) (by omega))
          pPref0 pPref1 pPref2 pPref3 pPref4 pPref5 sB hBpc hB29
          ((congrFun hBmem _).trans hU') ((congrFun hBmem _).trans hPos') (hreal_u.of_mem_eq hBmem)
      refine ⟨sb7, ms, mc, hcps_b, hms_b, hmc_b, hpc7, h7_29,
        (hcf7 SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hBmem _).trans hU'),
        (hcf7 SLOT_S (by unfold SLOT_S; omega)).trans ((congrFun hBmem _).trans hS'), ?_⟩
      intro sNext hNpc hN29 hN30 hNU hNframe
      have hsl_step : SlotsBelowEq heap 54 sB sNext :=
        (SlotsBelowEq.of_controlFrame (by omega) hcf7).trans
          (SlotsBelowEq.of_store_ge (by omega) (by unfold SLOT_U; omega) hNframe hbs (by unfold SLOT_U; omega))
      refine ⟨by omega, _, hNpc, hN29, hN30.trans (h7_30.trans (hB30.trans h30')), hNU,
        (hsl_step SLOT_S (by unfold SLOT_S; omega)).trans ((congrFun hBmem _).trans hS'),
        (hsl_step SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hBmem _).trans hPos'),
        (hsl_step SLOT_STOP (by unfold SLOT_STOP; omega)).trans ((congrFun hBmem _).trans hStop'),
        hreal7.of_slot_store ctx.acc.space (by unfold SLOT_U; omega) hNframe,
        hbnw_u.trans BaseNonWideEq.update_bkz, ?_, ?_, (hsl_u.trans (SlotsBelowEq.of_mem_eq hBmem)).trans hsl_step⟩
      · intro v hv
        by_cases hvu : v = u
        · subst hvu; simp [updateMap]
        · have hne : AnyCell.bkz ⟨.bkzW, v⟩ ≠ AnyCell.bkz ⟨.bkzW, u⟩ := by intro h; injection h with h'; injection h'; omega
          simp only [updateMap, hne, ↓reduceIte]; exact hW_u v (by omega)
      · intro bc hne
        have h : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzW, u⟩ := fun heq => hne (by cases heq; rfl)
        simp only [updateMap, h, ↓reduceIte]; exact hoth_u bc hne)
    1 sa4 (by omega) hInvPref_init
  obtain ⟨sbEnd, pSteps, pCyc, hcps_B, hpSteps_le, hpCyc_le, hsbEnd_pc,
    sPEnd, ⟨_, cells_P, _, hPE29, hPE30, _, hPES, _, hPEStop, hreal_P, hbnw_P, hW_P, hoth_P, hsl_P⟩,
    hsbEnd_mem, hsbEnd_29, hsbEnd_30⟩ := hPrefLoop
  have hreal_sbEnd := hreal_P.of_mem_eq hsbEnd_mem
  have hsbEnd_29' : sbEnd.getReg .x29 = BitVec.ofNat 64 heap := hsbEnd_29.trans hPE29
  have hsbEnd_30' : sbEnd.getReg .x30 = s0.getReg .x30 := hsbEnd_30.trans hPE30
  have hsl_B : SlotsBelowEq heap 54 s0 sbEnd := hsl_P.trans (SlotsBelowEq.of_mem_eq hsbEnd_mem)
  -- Part C (`3681..3694`): `wide[0] := 1`, `SLOT_LIMIT := s - 1`, `SLOT_R := 0`
  have hWide0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
  obtain ⟨sm0, hcm0, hpcm0, hmm0, hrm0_20, hrm0⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3691) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) pMid0 sbEnd hsbEnd_pc hsbEnd_29'
  obtain ⟨sm1, hcm1, hpcm1, hmm1, hrm1_10, hrm1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3699) (by omega)
    .x10 .x0 (by decide) 1 pMid1.head sm0 hpcm0
  have hm1_10 : sm1.getReg .x10 = BitVec.ofNat 64 1 := by rw [hrm1_10, getReg_x0]; decide
  have hm1_20 : sm1.getReg .x20 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hrm1 .x20 (by decide)).trans hrm0_20
  have hm1_29 : sm1.getReg .x29 = BitVec.ofNat 64 heap := (hrm1 .x29 (by decide)).trans ((hrm0 .x29 (by decide)).trans hsbEnd_29')
  have hm1_30 : sm1.getReg .x30 = s0.getReg .x30 := (hrm1 .x30 (by decide)).trans ((hrm0 .x30 (by decide)).trans hsbEnd_30')
  obtain ⟨sm2, hm2, _⟩ := call_set_small_live (cfg := cfg) (regions := regions) (caller := 3700) (by omega)
    pMid1.tail.head sm1 hpcm1 ((hreal_sbEnd.of_mem_eq hmm0).of_mem_eq hmm1) ctx.acc (.base ⟨.wide, 0⟩) hWide0_p hm1_20 (by rw [hm1_10]; exact digit_one)
  have hm2_29 : sm2.getReg .x29 = BitVec.ofNat 64 heap := (hm2.registers .x29 (Or.inl rfl)).trans hm1_29
  have hm2_30 : sm2.getReg .x30 = s0.getReg .x30 := (hm2.registers .x30 (Or.inr rfl)).trans hm1_30
  have hcf_m02 : ControlFrame sbEnd sm2 heap := ((CellControl64.of_memory hmm0).trans (CellControl64.of_memory hmm1)).trans hm2.controls
  obtain ⟨sm3, hcm3, hpcm3, hmm3, hrm3_21, hrm3⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3701) (by omega)
    .x21 (by decide) (by unfold SLOT_S; omega) pMid1.tail.tail.head sm2 hm2.pc hm2_29 ctx.acc
  have hm3_21 : sm3.getReg .x21 = BitVec.ofNat 64 s := hrm3_21.trans ((hcf_m02 SLOT_S (by unfold SLOT_S; omega)).trans ((congrFun hsbEnd_mem _).trans hPES))
  have hm3_29 : sm3.getReg .x29 = BitVec.ofNat 64 heap := (hrm3 .x29 (by decide)).trans hm2_29
  have hm3_30 : sm3.getReg .x30 = s0.getReg .x30 := (hrm3 .x30 (by decide)).trans hm2_30
  obtain ⟨sm4, hcm4, hpcm4, hmm4, hrm4_21, hrm4⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3702) (by omega)
    .x21 .x21 (by decide) (-1) pMid1.tail.tail.tail.head sm3 hpcm3
  have hm4_21 : sm4.getReg .x21 = BitVec.ofNat 64 (s - 1) := by rw [hrm4_21, hm3_21]; exact bv_sub_one (by omega) (by have := ctx.sLe; have := ctx.beta_le_512; omega)
  have hm4_29 : sm4.getReg .x29 = BitVec.ofNat 64 heap := (hrm4 .x29 (by decide)).trans hm3_29
  have hm4_30 : sm4.getReg .x30 = s0.getReg .x30 := (hrm4 .x30 (by decide)).trans hm3_30
  obtain ⟨sm5, hcm5, hpcm5, hreal_m5, hm5_lim, hm5_slots, hrm5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3703) (by omega)
    .x21 (by unfold SLOT_LIMIT; omega) pMid1.tail.tail.tail.tail.head sm4 hpcm4 hm4_29 ((hm2.realizes.of_mem_eq hmm3).of_mem_eq hmm4) ctx.acc
  have hm5_29 : sm5.getReg .x29 = BitVec.ofNat 64 heap := (hrm5 .x29).trans hm4_29
  have hm5_30 : sm5.getReg .x30 = s0.getReg .x30 := (hrm5 .x30).trans hm4_30
  obtain ⟨sm6, hcm6, hpcm6, hmm6, hrm6_21, hrm6⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3704) (by omega)
    .x21 .x0 (by decide) 0 pMid1.tail.tail.tail.tail.tail.head sm5 hpcm5
  have hm6_21 : sm6.getReg .x21 = BitVec.ofNat 64 0 := by rw [hrm6_21, getReg_x0]; decide
  have hm6_29 : sm6.getReg .x29 = BitVec.ofNat 64 heap := (hrm6 .x29 (by decide)).trans hm5_29
  have hm6_30 : sm6.getReg .x30 = s0.getReg .x30 := (hrm6 .x30 (by decide)).trans hm5_30
  obtain ⟨sm7, hcm7, hpcm7, hreal_m7, hm7_r, hm7_slots, hrm7⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3705) (by omega)
    .x21 (by unfold SLOT_R; omega) pMid1.tail.tail.tail.tail.tail.tail.head sm6 hpcm6 hm6_29 (hreal_m5.of_mem_eq hmm6) ctx.acc
  have hcps_C : Cps (bkzImage cfg) regions sbEnd sm7 20 20 :=
    ((((((hcm0.trans hcm1).trans hm2.execution).trans hcm3).trans hcm4).trans hcm5).trans hcm6).trans hcm7
  have hsl_C : SlotsBelowEq heap 54 sbEnd sm7 :=
    ((SlotsBelowEq.of_controlFrame (by omega) hcf_m02).trans
      ((SlotsBelowEq.of_mem_eq hmm3).trans (SlotsBelowEq.of_mem_eq hmm4))).trans
      ((SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_LIMIT; omega) hm5_slots).trans
        ((SlotsBelowEq.of_mem_eq hmm6).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_R; omega) hm7_slots)))
  -- Part D (`3694..3796`): Suffix loop via `blk03_suffBody_at`
  let suffBodyCyc : Nat := 28 * (cfg.beta * L + 2) * (cfg.beta * L + 2) + 80 * (cfg.beta * L + 2) + 190
  let InvSuff : Nat → State → Prop := fun r st =>
    ∃ cells_r : AnyCell → Int,
      st.pc = pcAt IDX_W_SUFF_HEAD ∧ st.getReg .x29 = BitVec.ofNat 64 heap ∧ st.getReg .x30 = s0.getReg .x30 ∧
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
      st.getMem (slotAddress heap SLOT_LIMIT) = BitVec.ofNat 64 (s - 1) ∧
      st.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop ∧
      RealizesLive cfg st heap (liveWithW live s) cells_r words ∧ BaseNonWideEq cells cells_r ∧
      cells_r (.base ⟨.wide, 0⟩) = mSuffixAcc m r ∧
      (∀ u : Fin s, cells_r (.bkz ⟨.bkzW, u.val⟩) =
        if u.val < s - 1 - r then mPrefixProd m u.val else mWeight m u) ∧
      (∀ bc : BkzCell, bc.kind ≠ .bkzW → cells_r (.bkz bc) = cells (.bkz bc)) ∧
      SlotsBelowEq heap 54 s0 st
  have hInvSuff_init : InvSuff 0 sm7 := by
    refine ⟨updateMap cells_P (.base ⟨.wide, 0⟩) 1, hpcm7, (hrm7 .x29).trans hm6_29, (hrm7 .x30).trans hm6_30,
      hm7_r.trans hm6_21,
      (hm7_slots SLOT_LIMIT (by unfold SLOT_LIMIT; omega) (by unfold SLOT_LIMIT SLOT_R; omega)).trans
        ((congrFun hmm6 _).trans (hm5_lim.trans hm4_21)),
      ((hsl_B.trans hsl_C) SLOT_STOP (by unfold SLOT_STOP; omega)).trans hstopSlot,
      by rw [hm1_10] at hreal_m7; exact hreal_m7, hbnw_P.trans BaseNonWideEq.update_wide,
      by simp [updateMap, mSuffixAcc_zero], ?_, ?_, hsl_B.trans hsl_C⟩
    · intro u; simp only [updateMap, reduceCtorEq, ↓reduceIte]; rw [hW_P u.val u.isLt]
      split_ifs with hlt; · rfl
      · have hu_top : u.val = s - 1 := by omega
        unfold mWeight; rw [hu_top, mSuffixProd_top, mul_one]
    · intro bc hne; simp only [updateMap, reduceCtorEq, ↓reduceIte]; exact hoth_P bc hne
  have hSuffLoop := forLoop_at (cfg := cfg) (regions := regions)
    (heap := heap) (slotIdx := SLOT_R) (slotBound := SLOT_LIMIT)
    (headIdx := IDX_W_SUFF_HEAD) (tailIdx := IDX_W_SUFF_TAIL) (exitIdx := IDX_W_SUFF_EXIT)
    (bound := s - 1) (bodySteps := suffBodyCyc) (bodyCycles := suffBodyCyc)
    (by unfold IDX_W_SUFF_HEAD; omega) (by unfold IDX_W_SUFF_TAIL; omega) (by unfold IDX_W_SUFF_EXIT; omega)
    (by unfold SLOT_R; omega) (by unfold SLOT_LIMIT; omega) (by have := ctx.sLe; have := ctx.beta_le_512; omega)
    pSuffHead pSuffTail ctx.acc InvSuff
    (fun r st _ ⟨_, hpc', h29', _, hR', hLim', _, _, _, _, _, _, _⟩ => ⟨hpc', h29', hR', hLim'⟩)
    (fun r st hr ⟨cells_r, _, _, h30', hR', hLim', hStop', hreal_r, hbnw_r, hW0_r, hW_r, hoth_r, hsl_r⟩
      sB hBpc hBmem hB29 hB30 _ _ => by
      have hWidx : cells_r (.bkz ⟨.bkzW, s - 2 - r⟩) = mPrefixProd m (s - 2 - r) := by
        have hw := hW_r ⟨s - 2 - r, by omega⟩
        simp only [show s - 2 - r < s - 1 - r by omega, ↓reduceIte] at hw; exact hw
      obtain ⟨ss22, totS, totC, cells', hcps_b, htotS_b, htotC_b, hpc22, hreal22, hbnw', hW0', hWidx', hoth', hsl58, h22_29, h22_30⟩ :=
        blk03_suffBody_at ctx hr (hnat.of_nonWideEq hbnw_r) hW0_r hWidx
          pS0 pS1 pS2 pS3 pS4 pS5 pS6 pS7 pS8 pS9 pS10 pS11 pS12 pS13 pS14 pS15
          sB hBpc hB29 ((congrFun hBmem _).trans hR') ((congrFun hBmem _).trans hLim') ((congrFun hBmem _).trans hStop')
          (hreal_r.of_mem_eq hBmem)
      refine ⟨ss22, totS, totC, hcps_b, htotS_b, htotC_b, hpc22, h22_29,
        (hsl58 SLOT_R (by unfold SLOT_R; omega)).trans ((congrFun hBmem _).trans hR'),
        (hsl58 SLOT_LIMIT (by unfold SLOT_LIMIT; omega)).trans ((congrFun hBmem _).trans hLim'), ?_⟩
      intro sNext hNpc hN29 hN30 hNR hNframe
      have hsl_54 : SlotsBelowEq heap 54 sB sNext :=
        (hsl58.mono (by omega)).trans (SlotsBelowEq.of_store_ge (by omega) (by unfold SLOT_R; omega) hNframe hbs (by unfold SLOT_R; omega))
      have hlim_next : sNext.getMem (slotAddress heap SLOT_LIMIT) = BitVec.ofNat 64 (s - 1) :=
        (hNframe _ (slotAddress_ne (by unfold SLOT_LIMIT; omega) (by unfold SLOT_R; omega) (by unfold SLOT_LIMIT SLOT_R; omega) hbs)).trans
          ((hsl58 SLOT_LIMIT (by unfold SLOT_LIMIT; omega)).trans ((congrFun hBmem _).trans hLim'))
      refine ⟨cells', hNpc, hN29, hN30.trans (h22_30.trans (hB30.trans h30')), hNR, hlim_next,
        (hsl_54 SLOT_STOP (by unfold SLOT_STOP; omega)).trans ((congrFun hBmem _).trans hStop'),
        hreal22.of_slot_store ctx.acc.space (by unfold SLOT_R; omega) hNframe, hbnw_r.trans hbnw', hW0', ?_, ?_,
        (hsl_r.trans (SlotsBelowEq.of_mem_eq hBmem)).trans hsl_54⟩
      · intro u
        by_cases hu_idx : u.val = s - 2 - r
        · have heq : (⟨.bkzW, u.val⟩ : BkzCell) = ⟨.bkzW, s - 2 - r⟩ := by rw [hu_idx]
          rw [heq, hWidx', ite_eq_right (by omega)]; congr 1; exact Fin.ext hu_idx.symm
        · have hne : (⟨.bkzW, u.val⟩ : BkzCell) ≠ ⟨.bkzW, s - 2 - r⟩ := by intro h; injection h; exact hu_idx ‹_›
          rw [hoth' _ hne, hW_r u]
          by_cases hlt : u.val < s - 1 - (r + 1)
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      · intro bc hne
        have hne' : bc ≠ ⟨.bkzW, s - 2 - r⟩ := fun h => hne (by rw [h])
        exact (hoth' bc hne').trans (hoth_r bc hne))
    0 sm7 (Nat.zero_le _) hInvSuff_init
  obtain ⟨sEnd, sSteps, sCyc, hcps_D, hsSteps_le, hsCyc_le, hsEnd_pc,
    sSEnd, ⟨cells_F, _, hSE29, hSE30, _, _, _, hreal_F, hbnw_F, _, hW_F, hoth_F, hsl_F⟩,
    hsEnd_mem, hsEnd_29, hsEnd_30⟩ := hSuffLoop
  have hbound_common : (s - 1) * (prefBodyCyc + 7) + 4 + ((s - 1 - 0) * (suffBodyCyc + 7) + 4) + 37 ≤
      blk03CyclesBound cfg := by
    unfold blk03CyclesBound; dsimp only [prefBodyCyc, suffBodyCyc]
    set M := cfg.beta * detLimbBound cfg + 2
    have hL_le_M : detLimbBound cfg ≤ M := by
      have : 1 * detLimbBound cfg ≤ cfg.beta * detLimbBound cfg := Nat.mul_le_mul_right _ (by have := ctx.cfgValid.2.2.1; omega)
      omega
    have h14 : 14 * M * detLimbBound cfg ≤ 14 * M * M := Nat.mul_le_mul_left (14 * M) hL_le_M
    have h44 : 14 * M * M + 28 * M * M ≤ 44 * M * M := by
      have : 44 * M * M = 14 * M * M + 28 * M * M + 2 * M * M := by ring
      omega
    have hcomb : (14 * M * detLimbBound cfg + 21 * M + 11 * detLimbBound cfg + 85 + 7) +
        (28 * M * M + 80 * M + 190 + 7) ≤ 44 * M * M + 200 * M + 500 := by omega
    have hs1 : s - 1 ≤ cfg.beta := by have := ctx.sLe; omega
    have hmul := Nat.mul_le_mul hs1 hcomb
    have hsub0 : s - 1 - 0 = s - 1 := Nat.sub_zero _
    rw [hsub0]
    have hfac : (s - 1) * (14 * M * detLimbBound cfg + 21 * M + 11 * detLimbBound cfg + 85 + 7) + 4 +
        ((s - 1) * (28 * M * M + 80 * M + 190 + 7) + 4) + 37 =
        (s - 1) * ((14 * M * detLimbBound cfg + 21 * M + 11 * detLimbBound cfg + 85 + 7) +
          (28 * M * M + 80 * M + 190 + 7)) + 45 := by ring
    change (s - 1) * (14 * M * detLimbBound cfg + 21 * M + 11 * detLimbBound cfg + 85 + 7) + 4 +
        ((s - 1) * (28 * M * M + 80 * M + 190 + 7) + 4) + 37 ≤ _
    rw [hfac]
    exact (Nat.add_le_add_right hmul 45).trans (by omega)
  refine ⟨sEnd, _, _, cells_F,
    ((hcps_A.trans hcps_B).trans hcps_C).trans hcps_D, by omega, by omega, hsEnd_pc,
    hreal_F.of_mem_eq hsEnd_mem, hbnw_F,
    fun u => by have hw := hW_F u; rw [ite_eq_right (by omega)] at hw; exact hw,
    hoth_F, hsl_F.trans (SlotsBelowEq.of_mem_eq hsEnd_mem),
    hsEnd_29.trans (hSE29.trans h29.symm), hsEnd_30.trans hSE30⟩

/-! ## Execution of Block 4: `blk04_budgetInit` (`3828 → 3955`) -/

def blk04CyclesBound (cfg : BkzConfig) : Nat :=
  let L := detLimbBound cfg
  let M := (cfg.beta + 1) * L + 2
  14 * (2 * L) * M + 80 * M + 25 * cfg.beta + 300

def liveWithInit (live : BkzCell → Prop) (s : Nat) : BkzCell → Prop :=
  fun bc => liveWithW live s bc ∨ bc = ⟨.bkzBudget, 0⟩ ∨ bc = ⟨.bkzPartial, s⟩

theorem blk04_budgetInit_at {cfg : BkzConfig} {L : Nat} {regions : Option MemoryRegions}
    {heap pos stop : Nat} {m : EnumModel (stop - pos)}
    (ctx : EnumModelCtx cfg L regions heap pos stop m)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hnat : HasBlockMem cells pos stop m)
    (hW : ∀ u : Fin (stop - pos), cells (.bkz ⟨.bkzW, u.val⟩) = mWeight m u)
    (s0 : State) (hpc : s0.pc = pcAt IDX_BUDGET_INIT)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hposSlot : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hsSlot : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hreal : RealizesLive cfg s0 heap (liveWithW live (stop - pos)) cells words) :
    ∃ t steps cycles cells' words',
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ blk04CyclesBound cfg ∧
      cycles ≤ blk04CyclesBound cfg ∧
      t.pc = pcAt IDX_ENUM_INIT ∧
      RealizesLive cfg t heap (liveWithInit live (stop - pos)) cells' words' ∧
      BaseNonWideEq cells cells' ∧
      (∀ u : Fin (stop - pos), cells' (.bkz ⟨.bkzW, u.val⟩) = mWeight m u) ∧
      cells' (.bkz ⟨.bkzBudget, 0⟩) = mClearedNorm m (mUnit0 (stop - pos)) - 1 ∧
      cells' (.bkz ⟨.bkzPartial, stop - pos⟩) = 0 ∧
      (∀ u : Fin (stop - pos),
        words' ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (mUnit0 (stop - pos) u)) ∧
      PersistEq words words' ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧
      t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b04
  unfold blk04_budgetInit at hslices
  have hβ256 := ctx.beta_le_512
  have hm256 := ctx.maxDim_le_512
  have hs_ge2 := ctx.s_ge_two
  have hcapP := capP_ge hm256
  have hwide := wide_ge_capP ctx.cfgValid
  have hL_pos := detLimbBound_pos cfg
  have hL_le := detLimbBound_le_35137 hm256
  have hbs := ctx.heap_base_space
  let s := stop - pos
  set L := detLimbBound cfg
  have ⟨q0, hslices⟩ := hslices.seq_cons_eq (next := 3830) (by unfold IDX_BUDGET_INIT; rfl)
  have ⟨q1, hslices⟩ := hslices.seq_cons_eq (next := 3845) (by rw [len_loadCellPtrReg])
  have ⟨q2, hslices⟩ := hslices.seq_cons_eq (next := 3846) rfl
  have ⟨q3, hslices⟩ := hslices.seq_cons_eq (next := 3854) (by rw [len_loadCellPtrConst])
  have ⟨q4, hslices⟩ := hslices.seq_cons_eq (next := 3855) rfl
  have ⟨q5, hslices⟩ := hslices.seq_cons_eq (next := 3863) (by rw [len_loadCellPtrConst])
  have ⟨q6, hslices⟩ := hslices.seq_cons_eq (next := 3871) (by rw [len_loadCellPtrConst])
  have ⟨q7, hslices⟩ := hslices.seq_cons_eq (next := 3879) (by rw [len_loadCellPtrConst])
  have ⟨q8, hslices⟩ := hslices.seq_cons_eq (next := 3880) rfl
  have ⟨q9, hslices⟩ := hslices.seq_cons_eq (next := 3888) (by rw [len_loadCellPtrConst])
  have ⟨q10, hslices⟩ := hslices.seq_cons_eq (next := 3896) (by rw [len_loadCellPtrConst])
  have ⟨q11, hslices⟩ := hslices.seq_cons_eq (next := 3904) (by rw [len_loadCellPtrConst])
  have ⟨q12, hslices⟩ := hslices.seq_cons_eq (next := 3906) rfl
  have ⟨q13, hslices⟩ := hslices.seq_cons_eq (next := 3921) (by rw [len_loadCellPtrReg])
  have ⟨q14, hslices⟩ := hslices.seq_cons_eq (next := 3925) rfl
  have ⟨qHead, hslices⟩ := hslices.seq_cons_eq (next := 3929) (by rw [len_loopHead])
  have ⟨qB0, hslices⟩ := hslices.seq_cons_eq (next := 3930) rfl
  have ⟨qB1, hslices⟩ := hslices.seq_cons_eq (next := 3940) (by rw [len_loadWordAddrReg])
  have ⟨qB2, hslices⟩ := hslices.seq_cons_eq (next := 3941) rfl
  have ⟨qTail, hslices⟩ := hslices.seq_cons_eq (next := 3945) (by rw [len_loopTail])
  have ⟨qE0, hslices⟩ := hslices.seq_cons_eq (next := 3953) (by rw [len_loadWordAddrConst])
  have ⟨qE1, _⟩ := hslices.seq_cons_eq (next := 3955) rfl
  -- Step 1 (`3796..3819`): `wide[0] := d_{pos+1}^2`
  obtain ⟨sa0, hc0, hpc0, hm0, hr0_21, hr0⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3828) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) q0.head s0 hpc h29 ctx.acc
  have h0_21 : sa0.getReg .x21 = BitVec.ofNat 64 pos := hr0_21.trans hposSlot
  have h0_29 : sa0.getReg .x29 = BitVec.ofNat 64 heap := (hr0 .x29 (by decide)).trans h29
  have h0_30 : sa0.getReg .x30 = s0.getReg .x30 := hr0 .x30 (by decide)
  obtain ⟨sa1, hc1, hpc1, hm1, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3829) (by omega)
    .x21 .x21 (by decide) 1 q0.tail.head sa0 hpc0
  have h1_21 : sa1.getReg .x21 = BitVec.ofNat 64 (pos + 1) := by rw [hr1_21, h0_21]; exact bv_add_one
  have h1_29 : sa1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h0_29
  have h1_30 : sa1.getReg .x30 = s0.getReg .x30 := (hr1 .x30 (by decide)).trans h0_30
  obtain ⟨sa2, hc2, hpc2, hm2, hr2_18, hr2⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3830) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant)
    q1 sa1 hpc1 h1_29 h1_21
  have h2_29 : sa2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide) (by decide)).trans h1_29
  have h2_30 : sa2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide) (by decide)).trans h1_30
  obtain ⟨sa3, hc3, hpc3, hm3, hr3_19, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3845) (by omega)
    .x19 .x18 (by decide) 0 q2.head sa2 hpc2
  have h3_19 : sa3.getReg .x19 = (AnyCell.base ⟨.determinant, pos + 1⟩).pointer cfg heap := by
    rw [hr3_19, hr2_18]; change _ + 0#64 = _; exact BitVec.add_zero _
  have h3_18 : sa3.getReg .x18 = (AnyCell.base ⟨.determinant, pos + 1⟩).pointer cfg heap := (hr3 .x18 (by decide)).trans hr2_18
  have h3_29 : sa3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : sa3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨sa4, hc4, hpc4, hm4, hr4_20, hr4⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3846) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) q3 sa3 hpc3 h3_29
  have h4_18 : sa4.getReg .x18 = (AnyCell.base ⟨.determinant, pos + 1⟩).pointer cfg heap := (hr4 .x18 (by decide)).trans h3_18
  have h4_19 : sa4.getReg .x19 = (AnyCell.base ⟨.determinant, pos + 1⟩).pointer cfg heap := (hr4 .x19 (by decide)).trans h3_19
  have h4_29 : sa4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : sa4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  have hm04 : sa4.mem = s0.mem := hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))
  have hreal4 := hreal.of_mem_eq hm04
  have hD1_p : (AnyCell.base ⟨.determinant, pos + 1⟩).placed cfg := by change pos + 1 < 1025; have := ctx.stopLe; omega
  have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
  have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
  have hC1_p : (AnyCell.base ⟨.constant, 1⟩).placed cfg := by change 1 < 4; omega
  have hBkzW0_p : (AnyCell.bkz ⟨.bkzW, 0⟩).placed cfg := by change 0 < cfg.beta; have := ctx.cfgValid.2.2.1; omega
  have hBkzW0_l : IsLive (liveWithW live s) (.bkz ⟨.bkzW, 0⟩) := Or.inr ⟨rfl, by dsimp; omega⟩
  have hBud_p : (AnyCell.bkz ⟨.bkzBudget, 0⟩).placed cfg := by change 0 < 1; omega
  have hParS_p : (AnyCell.bkz ⟨.bkzPartial, s⟩).placed cfg := by change s < cfg.beta + 1; have := ctx.sLe; omega
  let m1 := Digit32Cell.usedLength sa4 ((AnyCell.base ⟨.determinant, pos + 1⟩).pointer cfg heap)
  have hm1_le : m1 ≤ L := by
    apply hreal4.usedLength_le hD1_p trivial hL_pos
    rw [hnat.det_eq ⟨1, by omega⟩]
    exact ctx.dBound_det ⟨1, by omega⟩
  obtain ⟨sa5, ms1, mc1, hmul1, hms1_le, hmc1_le⟩ := call_mul_live (cfg := cfg) (regions := regions)
    (caller := 3854) (by omega) q4.head sa4 hpc4 hreal4 ctx.acc
    (.base ⟨.determinant, pos + 1⟩) (.base ⟨.determinant, pos + 1⟩) (.base ⟨.wide, 0⟩)
    hD1_p trivial hD1_p trivial hW0_p (by intro h; cases h) (by intro h; cases h) h4_18 h4_19 hr4_20 m1 m1 rfl rfl (by change m1 + m1 ≤ 18022400; omega)
  have h5_29 : sa5.getReg .x29 = BitVec.ofNat 64 heap := (hmul1.registers .x29 (Or.inl rfl)).trans h4_29
  have h5_30 : sa5.getReg .x30 = s0.getReg .x30 := (hmul1.registers .x30 (Or.inr rfl)).trans h4_30
  let cells1 := updateMap cells (.base ⟨.wide, 0⟩) ((mD1 m ⟨0, by omega⟩) ^ 2)
  have hreal5 : RealizesLive cfg sa5 heap (liveWithW live s) cells1 words := by
    have heq : cells (.base ⟨.determinant, pos + 1⟩) * cells (.base ⟨.determinant, pos + 1⟩) =
        (mD1 m ⟨0, by omega⟩) ^ 2 := by
      rw [hnat.det_eq ⟨1, by omega⟩]; unfold mD1; simp [pow_two]
    simpa only [cells1, heq, addLive] using hmul1.realizes
  -- Step 2 (`3819..3838`): `wide[1] := bkzW[0] * wide[0] = initNorm`
  obtain ⟨sa6, hc6, hpc6, hm6, hr6_18, hr6⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3855) (by omega)
    .x18 (by decide) (by decide) (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) 0
    (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzW, 0⟩ hBkzW0_p) q5 sa5 hmul1.pc h5_29
  have h6_29 : sa6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide)).trans h5_29
  have h6_30 : sa6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide)).trans h5_30
  obtain ⟨sa7, hc7, hpc7, hm7, hr7_19, hr7⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3863) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) q6 sa6 hpc6 h6_29
  have h7_18 : sa7.getReg .x18 = (AnyCell.bkz ⟨.bkzW, 0⟩).pointer cfg heap := (hr7 .x18 (by decide)).trans hr6_18
  have h7_29 : sa7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : sa7.getReg .x30 = s0.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨sa8, hc8, hpc8, hm8, hr8_20, hr8⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3871) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) q7 sa7 hpc7 h7_29
  have h8_18 : sa8.getReg .x18 = (AnyCell.bkz ⟨.bkzW, 0⟩).pointer cfg heap := (hr8 .x18 (by decide)).trans h7_18
  have h8_19 : sa8.getReg .x19 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr8 .x19 (by decide)).trans hr7_19
  have h8_29 : sa8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : sa8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  have hreal8 := ((hreal5.of_mem_eq hm6).of_mem_eq hm7).of_mem_eq hm8
  let m2 := Digit32Cell.usedLength sa8 ((AnyCell.bkz ⟨.bkzW, 0⟩).pointer cfg heap)
  let n2 := Digit32Cell.usedLength sa8 ((AnyCell.base ⟨.wide, 0⟩).pointer cfg heap)
  have hm2_le : m2 ≤ (s - 1) * L := by
    apply hreal8.usedLength_le hBkzW0_p hBkzW0_l (Nat.mul_pos (by omega) hL_pos)
    simp only [cells1, updateMap, reduceCtorEq, ↓reduceIte]; rw [hW ⟨0, by omega⟩]
    have hwb := ctx.mWeight_bounds_det ⟨0, by omega⟩
    exact natAbs_lt_two_pow_of_pos_lt hwb.1 hwb.2
  have hn2_le : n2 ≤ 2 * L := by
    apply hreal8.usedLength_le hW0_p trivial (by omega)
    simp only [cells1, updateMap, ↓reduceIte]; unfold mD1; simp only [Nat.zero_add]
    have hd_lt := ctx.dBound_det ⟨1, by omega⟩
    rw [Int.natAbs_pow, pow_two]
    calc (m.d ⟨1, by omega⟩).natAbs * (m.d ⟨1, by omega⟩).natAbs
        < 2 ^ (32 * L) * 2 ^ (32 * L) := Nat.mul_lt_mul'' hd_lt hd_lt
      _ = 2 ^ (32 * (2 * L)) := by rw [← Nat.pow_add]; congr 1; ring
  have hfits2 : m2 + n2 ≤ (AnyCell.base ⟨.wide, 1⟩).capacity cfg := by
    change m2 + n2 ≤ Kind.wide.capacity
    have hsum : (s - 1) * L + 2 * L = (s + 1) * L := by
      have : (s - 1) + 2 = s + 1 := by omega
      rw [← Nat.add_mul, this]
    have : (s + 1) * L ≤ (cfg.beta + 1) * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
    omega
  obtain ⟨sa9, ms2, mc2, hmul2, hms2_le, hmc2_le⟩ := call_mul_live (cfg := cfg) (regions := regions)
    (caller := 3879) (by omega) q8.head sa8 hpc8 hreal8 ctx.acc
    (.bkz ⟨.bkzW, 0⟩) (.base ⟨.wide, 0⟩) (.base ⟨.wide, 1⟩)
    hBkzW0_p hBkzW0_l hW0_p trivial hW1_p (by decide) (by decide) h8_18 h8_19 hr8_20 m2 n2 rfl rfl hfits2
  have h9_29 : sa9.getReg .x29 = BitVec.ofNat 64 heap := (hmul2.registers .x29 (Or.inl rfl)).trans h8_29
  have h9_30 : sa9.getReg .x30 = s0.getReg .x30 := (hmul2.registers .x30 (Or.inr rfl)).trans h8_30
  let initNorm := mClearedNorm m (mUnit0 (stop - pos))
  let cells2 := updateMap cells1 (.base ⟨.wide, 1⟩) initNorm
  have hreal9 : RealizesLive cfg sa9 heap (liveWithW live s) cells2 words := by
    have heq : cells1 (.bkz ⟨.bkzW, 0⟩) * cells1 (.base ⟨.wide, 0⟩) = initNorm := by
      simp only [cells1, updateMap, reduceCtorEq, ↓reduceIte, initNorm]
      rw [hW ⟨0, by omega⟩, mClearedNorm_unit0 m (by omega)]
    simpa only [cells2, heq, addLive] using hmul2.realizes
  -- Step 3 (`3838..3857`): `bkzBudget[0] := wide[1] - constant[1]`
  obtain ⟨sa10, hc10, hpc10, hm10, hr10_18, hr10⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3880) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) q9 sa9 hmul2.pc h9_29
  have h10_29 : sa10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
  have h10_30 : sa10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
  obtain ⟨sa11, hc11, hpc11, hm11, hr11_19, hr11⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3888) (by omega)
    .x19 (by decide) (by decide) Kind.constant.base Kind.constant.stride 1 (baseCell_const_lt ⟨.constant, 1⟩ (by change 1 < 4; omega)) q10 sa10 hpc10 h10_29
  have h11_18 : sa11.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr11 .x18 (by decide)).trans hr10_18
  have h11_29 : sa11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 : sa11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
  obtain ⟨sa12, hc12, hpc12, hm12, hr12_20, hr12⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3896) (by omega)
    .x20 (by decide) (by decide) (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0
    (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzBudget, 0⟩ hBud_p) q11 sa11 hpc11 h11_29
  have h12_18 : sa12.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr12 .x18 (by decide)).trans h11_18
  have h12_19 : sa12.getReg .x19 = (AnyCell.base ⟨.constant, 1⟩).pointer cfg heap := (hr12 .x19 (by decide)).trans hr11_19
  have h12_29 : sa12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29 (by decide)).trans h11_29
  have h12_30 : sa12.getReg .x30 = s0.getReg .x30 := (hr12 .x30 (by decide)).trans h11_30
  have hreal12 := ((hreal9.of_mem_eq hm10).of_mem_eq hm11).of_mem_eq hm12
  let m3 := Digit32Cell.usedLength sa12 ((AnyCell.base ⟨.wide, 1⟩).pointer cfg heap)
  let n3 := Digit32Cell.usedLength sa12 ((AnyCell.base ⟨.constant, 1⟩).pointer cfg heap)
  have hm3_le : m3 ≤ (s + 1) * L := by
    apply hreal12.usedLength_le hW1_p trivial (Nat.mul_pos (by omega) hL_pos)
    simp only [cells2, updateMap, ↓reduceIte, initNorm]
    rw [mClearedNorm_unit0 m (by omega)]
    have hib := ctx.mInitNorm_bounds_det
    exact natAbs_lt_two_pow_of_pos_lt hib.1 hib.2
  have hn3_le : n3 ≤ 1 := (hreal12.cellValid (.base ⟨.constant, 1⟩) hC1_p trivial).1.fits
  have hfits3 : max m3 n3 + 1 ≤ (AnyCell.bkz ⟨.bkzBudget, 0⟩).capacity cfg := by
    change max m3 n3 + 1 ≤ cfg.capP
    have hmul : (s + 1) * L ≤ (cfg.beta + 1) * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
    have hcap := capP_ge hm256
    change (cfg.beta + 1) * L + 24 ≤ cfg.capP at hcap
    omega
  obtain ⟨sa13, cSub, hsub, hcSub_le⟩ := call_add_sub_live (cfg := cfg) (regions := regions)
    true (caller := 3904) (by omega) q12.head sa12 hpc12 hreal12 ctx.acc
    (.base ⟨.wide, 1⟩) (.base ⟨.constant, 1⟩) (.bkz ⟨.bkzBudget, 0⟩)
    hW1_p trivial hC1_p trivial hBud_p (by decide) (by decide) h12_18 h12_19 hr12_20 m3 n3 rfl rfl hfits3
  have h13_29 : sa13.getReg .x29 = BitVec.ofNat 64 heap := (hsub.registers .x29 (Or.inl rfl)).trans h12_29
  have h13_30 : sa13.getReg .x30 = s0.getReg .x30 := (hsub.registers .x30 (Or.inr rfl)).trans h12_30
  let cells3 := updateMap cells2 (.bkz ⟨.bkzBudget, 0⟩) (initNorm - 1)
  have hreal13 : RealizesLive cfg sa13 heap (addLive (liveWithW live s) (.bkz ⟨.bkzBudget, 0⟩)) cells3 words := by
    have heq : cells2 (.base ⟨.wide, 1⟩) - cells2 (.base ⟨.constant, 1⟩) = initNorm - 1 := by
      have hc1 : cells2 (.base ⟨.constant, 1⟩) = 1 := by
        simp only [cells2, cells1, updateMap]
        have h1 : AnyCell.base ⟨.constant, 1⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by decide
        have h2 : AnyCell.base ⟨.constant, 1⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by decide
        simp only [h1, h2, ↓reduceIte]; exact hnat.const_one
      simp only [cells2, updateMap, ↓reduceIte, hc1]
    simpa only [cells3, heq, ↓reduceIte] using hsub.realizes
  have hcf_0_13 : ControlFrame s0 sa13 heap :=
    (((CellControl64.of_memory hm04).trans hmul1.controls).trans
      ((((CellControl64.of_memory hm6).trans (CellControl64.of_memory hm7)).trans (CellControl64.of_memory hm8)).trans hmul2.controls)).trans
      ((((CellControl64.of_memory hm10).trans (CellControl64.of_memory hm11)).trans (CellControl64.of_memory hm12)).trans hsub.controls)
  -- Step 4 (`3857..3875`): `bkzPartial[s] := 0`, `SLOT_R := 0`
  obtain ⟨sa14, hc14, hpc14, hm14, hr14_21, hr14⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3905) (by omega)
    .x21 (by decide) (by unfold SLOT_S; omega) q12.tail.head sa13 hsub.pc h13_29 ctx.acc
  have h14_21 : sa14.getReg .x21 = BitVec.ofNat 64 s := hr14_21.trans ((hcf_0_13 SLOT_S (by unfold SLOT_S; omega)).trans hsSlot)
  have h14_29 : sa14.getReg .x29 = BitVec.ofNat 64 heap := (hr14 .x29 (by decide)).trans h13_29
  have h14_30 : sa14.getReg .x30 = s0.getReg .x30 := (hr14 .x30 (by decide)).trans h13_30
  obtain ⟨sa15, hc15, hpc15, hm15, hr15_20, hr15⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3906) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg)
    (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzPartial) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzPartial)
    q13 sa14 hpc14 h14_29 h14_21
  have h15_29 : sa15.getReg .x29 = BitVec.ofNat 64 heap := (hr15 .x29 (by decide) (by decide)).trans h14_29
  have h15_30 : sa15.getReg .x30 = s0.getReg .x30 := (hr15 .x30 (by decide) (by decide)).trans h14_30
  obtain ⟨sa16, hc16, hpc16, hm16, hr16_10, hr16⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3921) (by omega)
    .x10 .x0 (by decide) 0 q14.head sa15 hpc15
  have h16_10 : sa16.getReg .x10 = BitVec.ofNat 64 0 := by rw [hr16_10, getReg_x0]; decide
  have h16_20 : sa16.getReg .x20 = (AnyCell.bkz ⟨.bkzPartial, s⟩).pointer cfg heap := (hr16 .x20 (by decide)).trans hr15_20
  have h16_29 : sa16.getReg .x29 = BitVec.ofNat 64 heap := (hr16 .x29 (by decide)).trans h15_29
  have h16_30 : sa16.getReg .x30 = s0.getReg .x30 := (hr16 .x30 (by decide)).trans h15_30
  obtain ⟨sa17, hset0, _⟩ := call_set_small_live (cfg := cfg) (regions := regions) (caller := 3922) (by omega)
    q14.tail.head sa16 hpc16 (((hreal13.of_mem_eq hm14).of_mem_eq hm15).of_mem_eq hm16) ctx.acc
    (.bkz ⟨.bkzPartial, s⟩) hParS_p h16_20 (by rw [h16_10]; exact digit_zero)
  have h17_29 : sa17.getReg .x29 = BitVec.ofNat 64 heap := (hset0.registers .x29 (Or.inl rfl)).trans h16_29
  have h17_30 : sa17.getReg .x30 = s0.getReg .x30 := (hset0.registers .x30 (Or.inr rfl)).trans h16_30
  obtain ⟨sa18, hc18, hpc18, hm18, hr18_21, hr18⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3923) (by omega)
    .x21 .x0 (by decide) 0 q14.tail.tail.head sa17 hset0.pc
  have h18_21 : sa18.getReg .x21 = BitVec.ofNat 64 0 := by rw [hr18_21, getReg_x0]; decide
  have h18_29 : sa18.getReg .x29 = BitVec.ofNat 64 heap := (hr18 .x29 (by decide)).trans h17_29
  have h18_30 : sa18.getReg .x30 = s0.getReg .x30 := (hr18 .x30 (by decide)).trans h17_30
  obtain ⟨sa19, hc19, hpc19, hreal19', h19_r, h19_slots, hr19⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3924) (by omega)
    .x21 (by unfold SLOT_R; omega) q14.tail.tail.tail.head sa18 hpc18 h18_29 (hset0.realizes.of_mem_eq hm18) ctx.acc
  have h19_29 : sa19.getReg .x29 = BitVec.ofNat 64 heap := (hr19 .x29).trans h18_29
  have h19_30 : sa19.getReg .x30 = s0.getReg .x30 := (hr19 .x30).trans h18_30
  have hsl_0_19 : SlotsBelowEq heap 54 s0 sa19 :=
    (SlotsBelowEq.of_controlFrame (by omega)
      (hcf_0_13.trans ((((CellControl64.of_memory hm14).trans (CellControl64.of_memory hm15)).trans
        (CellControl64.of_memory hm16)).trans hset0.controls))).trans
      ((SlotsBelowEq.of_mem_eq hm18).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_R; omega) h19_slots))
  have hlive_eq : addLive (addLive (liveWithW live s) (.bkz ⟨.bkzBudget, 0⟩)) (.bkz ⟨.bkzPartial, s⟩) =
      liveWithInit live s := by funext bc; apply propext; simp only [liveWithInit, addLive]; tauto
  let cellsF := updateMap cells3 (.bkz ⟨.bkzPartial, s⟩) 0
  have hreal19 : RealizesLive cfg sa19 heap (liveWithInit live s) cellsF words := by
    rw [h16_10, hlive_eq] at hreal19'; exact hreal19'
  -- Step 5 (`3875..3893`): loop `r = 0 .. s`: `bkzBestZ[r] := 0`
  have hBZ_base_lt := bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzBestZ
  let InvBZ : Nat → State → Prop := fun r st =>
    ∃ words_r : BkzWord → Word,
      st.pc = pcAt IDX_INIT_BZ_HEAD ∧ st.getReg .x29 = BitVec.ofNat 64 heap ∧ st.getReg .x30 = s0.getReg .x30 ∧
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s ∧
      RealizesLive cfg st heap (liveWithInit live s) cellsF words_r ∧
      (∀ v < r, words_r ⟨.bkzBestZ, v⟩ = BitVec.ofNat 64 0) ∧
      PersistEq words words_r ∧ SlotsBelowEq heap 54 s0 st
  have hBZLoop := forLoop_at (cfg := cfg) (regions := regions)
    (heap := heap) (slotIdx := SLOT_R) (slotBound := SLOT_S)
    (headIdx := IDX_INIT_BZ_HEAD) (tailIdx := IDX_INIT_BZ_TAIL) (exitIdx := IDX_INIT_BZ_EXIT)
    (bound := s) (bodySteps := 12) (bodyCycles := 12)
    (by unfold IDX_INIT_BZ_HEAD; omega) (by unfold IDX_INIT_BZ_TAIL; omega) (by unfold IDX_INIT_BZ_EXIT; omega)
    (by unfold SLOT_R; omega) (by unfold SLOT_S; omega) (by have := ctx.sLe; have := ctx.beta_le_512; omega)
    qHead qTail ctx.acc InvBZ
    (fun r st _ ⟨_, hpc', h29', _, hR', hS', _, _, _, _⟩ => ⟨hpc', h29', hR', hS'⟩)
    (fun r st hr ⟨words_r, _, _, h30', hR', hS', hreal_r, hbz_r, hper_r, hsl_r⟩
      sB hBpc hBmem hB29 hB30 _ _ => by
      obtain ⟨sb0, hcb0, hpcb0, hmb0, hrb0_21, hrb0⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3929) (by omega)
        .x21 (by decide) (by unfold SLOT_R; omega) qB0.head sB hBpc hB29 ctx.acc
      have hb0_21 : sb0.getReg .x21 = BitVec.ofNat 64 r := hrb0_21.trans ((congrFun hBmem _).trans hR')
      have hb0_29 : sb0.getReg .x29 = BitVec.ofNat 64 heap := (hrb0 .x29 (by decide)).trans hB29
      have hb0_30 : sb0.getReg .x30 = s0.getReg .x30 := (hrb0 .x30 (by decide)).trans (hB30.trans h30')
      obtain ⟨sb1, hcb1, hpcb1, hmb1, hrb1_20, hrb1⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 3930) (by omega)
        .x20 .x21 (by decide) (by decide) (by decide) (by decide)
        (BkzWordKind.bkzBestZ.base cfg) hBZ_base_lt (by have := ctx.sLe; have := ctx.beta_le_512; omega) qB1 sb0 hpcb0 hb0_29 hb0_21
      have hb1_29 : sb1.getReg .x29 = BitVec.ofNat 64 heap := (hrb1 .x29 (by decide) (by decide)).trans hb0_29
      have hb1_30 : sb1.getReg .x30 = s0.getReg .x30 := (hrb1 .x30 (by decide) (by decide)).trans hb0_30
      have hBZr_p : (BkzWord.mk .bkzBestZ r).placed cfg := by change r < cfg.beta; have := ctx.sLe; omega
      obtain ⟨sb2, hcb2, hpcb2, hreal_b2, hcf_b2, hrb2⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 3940) (by omega)
        .x20 .x0 qB2.head sb1 hpcb1 (((hreal_r.of_mem_eq hBmem).of_mem_eq hmb0).of_mem_eq hmb1) ctx.acc ⟨.bkzBestZ, r⟩ hBZr_p hrb1_20
      have hcf_b : ControlFrame sB sb2 heap := ((CellControl64.of_memory hmb0).trans (CellControl64.of_memory hmb1)).trans hcf_b2
      refine ⟨sb2, 12, 12, (hcb0.trans hcb1).trans hcb2, le_rfl, le_rfl, hpcb2, (hrb2 .x29).trans hb1_29,
        (hcf_b SLOT_R (by unfold SLOT_R; omega)).trans ((congrFun hBmem _).trans hR'),
        (hcf_b SLOT_S (by unfold SLOT_S; omega)).trans ((congrFun hBmem _).trans hS'), ?_⟩
      intro sNext hNpc hN29 hN30 hNR hNframe
      have hsl_step : SlotsBelowEq heap 54 sB sNext :=
        (SlotsBelowEq.of_controlFrame (by omega) hcf_b).trans
          (SlotsBelowEq.of_store_ge (by omega) (by unfold SLOT_R; omega) hNframe hbs (by unfold SLOT_R; omega))
      refine ⟨updateMap words_r ⟨.bkzBestZ, r⟩ (sb1.getReg .x0), hNpc, hN29, hN30.trans ((hrb2 .x30).trans hb1_30), hNR,
        (hsl_step SLOT_S (by unfold SLOT_S; omega)).trans ((congrFun hBmem _).trans hS'),
        hreal_b2.of_slot_store ctx.acc.space (by unfold SLOT_R; omega) hNframe, ?_,
        hper_r.trans (PersistEq.update_nonPersist (by intro h; cases h)), (hsl_r.trans (SlotsBelowEq.of_mem_eq hBmem)).trans hsl_step⟩
      intro v hv; by_cases hvr : v = r
      · subst hvr; simp only [updateMap, ↓reduceIte]; exact getReg_x0 sb1
      · have hne : (⟨.bkzBestZ, v⟩ : BkzWord) ≠ ⟨.bkzBestZ, r⟩ := by intro h; injection h; omega
        simp only [updateMap, hne, ↓reduceIte]; exact hbz_r v (by omega))
    0 sa19 (Nat.zero_le _) ⟨words, hpc19, h19_29, h19_30, h19_r.trans h18_21,
      (hsl_0_19 SLOT_S (by unfold SLOT_S; omega)).trans hsSlot, hreal19,
      fun _ h => absurd h (Nat.not_lt_zero _), PersistEq.refl words, hsl_0_19⟩
  obtain ⟨sbEnd, bSteps, bCyc, hcps_BZ, hbSteps_le, hbCyc_le, hsbEnd_pc,
    sBEnd, ⟨words_B, _, hBE29, hBE30, _, _, hreal_B, hbz_B, hper_B, hsl_B⟩,
    hsbEnd_mem, hsbEnd_29, hsbEnd_30⟩ := hBZLoop
  -- Step 6 (`3893..3901`): `bkzBestZ[0] := 1`
  have hBZ0_p : (BkzWord.mk .bkzBestZ 0).placed cfg := by change 0 < cfg.beta; have := ctx.cfgValid.2.2.1; omega
  obtain ⟨se0, hce0, hpce0, hme0, hre0_20, hre0⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 3945) (by omega)
    .x20 (by decide) (by decide) (BkzWordKind.bkzBestZ.base cfg) 0 (bkzWord_const_lt cfg ctx.cfgValid ⟨.bkzBestZ, 0⟩ hBZ0_p) qE0 sbEnd hsbEnd_pc (hsbEnd_29.trans hBE29)
  have he0_29 : se0.getReg .x29 = BitVec.ofNat 64 heap := (hre0 .x29 (by decide)).trans (hsbEnd_29.trans hBE29)
  have he0_30 : se0.getReg .x30 = s0.getReg .x30 := (hre0 .x30 (by decide)).trans (hsbEnd_30.trans hBE30)
  obtain ⟨se1, hce1, hpce1, hme1, hre1_21, hre1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3953) (by omega)
    .x21 .x0 (by decide) 1 qE1.head se0 hpce0
  have he1_21 : se1.getReg .x21 = BitVec.ofNat 64 1 := by rw [hre1_21, getReg_x0]; decide
  have he1_20 : se1.getReg .x20 = (BkzWord.mk .bkzBestZ 0).address cfg heap := (hre1 .x20 (by decide)).trans hre0_20
  have he1_29 : se1.getReg .x29 = BitVec.ofNat 64 heap := (hre1 .x29 (by decide)).trans he0_29
  have he1_30 : se1.getReg .x30 = s0.getReg .x30 := (hre1 .x30 (by decide)).trans he0_30
  obtain ⟨se2, hce2, hpce2, hreal_e2, hcf_e2, hre2⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 3954) (by omega)
    .x20 .x21 qE1.tail.head se1 hpce1 (((hreal_B.of_mem_eq hsbEnd_mem).of_mem_eq hme0).of_mem_eq hme1) ctx.acc ⟨.bkzBestZ, 0⟩ hBZ0_p he1_20
  have hcps_all := (((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hmul1.execution).trans
    (((hc6.trans hc7).trans hc8).trans hmul2.execution)).trans
    (((hc10.trans hc11).trans hc12).trans hsub.execution)).trans
    (((((hc14.trans hc15).trans hc16).trans hset0.execution).trans hc18).trans hc19)).trans hcps_BZ).trans ((hce0.trans hce1).trans hce2)
  have hbound : 27 + mc1 + (24 + mc2) + (24 + cSub) + 26 + ((s - 0) * (12 + 7) + 4) + 10 ≤ blk04CyclesBound cfg := by
    unfold blk04CyclesBound; dsimp only
    change _ ≤ 14 * (2 * L) * ((cfg.beta + 1) * L + 2) + 80 * ((cfg.beta + 1) * L + 2) + 25 * cfg.beta + 300
    set M := (cfg.beta + 1) * L + 2
    have hm1' : m1 ≤ 2 * L := by omega
    have hm2' : m2 ≤ M := by
      have : (s - 1) * L ≤ (cfg.beta + 1) * L := Nat.mul_le_mul_right _ (by have := ctx.sLe; omega)
      omega
    have hm3' : max m3 n3 ≤ M := by
      have : (s + 1) * L ≤ (cfg.beta + 1) * L := Nat.mul_le_mul_right _ (by have := ctx.sLe; omega)
      omega
    have hmul1_b : 14 * m1 * m1 ≤ 14 * (2 * L) * L :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm1') hm1_le
    have hmul2_b : 14 * m2 * n2 ≤ 14 * (2 * L) * ((s - 1) * L) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm2_le) hn2_le
      have hcomm : 14 * ((s - 1) * L) * (2 * L) = 14 * (2 * L) * ((s - 1) * L) := by ring
      omega
    have hcomb_mul : 14 * (2 * L) * L + 14 * (2 * L) * ((s - 1) * L) ≤ 14 * (2 * L) * M := by
      have hle : L + (s - 1) * L ≤ M := by
        have h1 : 1 * L + (s - 1) * L = s * L := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : s * L ≤ (cfg.beta + 1) * L := Nat.mul_le_mul_right _ (by have := ctx.sLe; omega)
        omega
      calc 14 * (2 * L) * L + 14 * (2 * L) * ((s - 1) * L)
          = 14 * (2 * L) * (L + (s - 1) * L) := by ring
        _ ≤ 14 * (2 * L) * M := Nat.mul_le_mul_left _ hle
    have hb_b : (s - 0) * (12 + 7) ≤ cfg.beta * 19 := by
      have : s - 0 = s := Nat.sub_zero s
      rw [this]; exact Nat.mul_le_mul_right 19 ctx.sLe
    have h2L_le_M : 2 * L ≤ M := by
      have : 2 * L ≤ (cfg.beta + 1) * L := Nat.mul_le_mul_right _ (by have := ctx.cfgValid.2.2.1; omega)
      omega
    omega
  refine ⟨se2, _, _, cellsF, updateMap words_B ⟨.bkzBestZ, 0⟩ (BitVec.ofNat 64 1),
    hcps_all, by omega, by omega, hpce2,
    by rw [← he1_21]; exact hreal_e2,
    (((BaseNonWideEq.update_wide.trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_bkz).trans BaseNonWideEq.update_bkz),
    ?_, ?_, by simp [cellsF, s, updateMap], ?_,
    hper_B.trans (PersistEq.update_nonPersist (by decide)),
    (hsl_B.trans (SlotsBelowEq.of_mem_eq hsbEnd_mem)).trans
      (((SlotsBelowEq.of_mem_eq hme0).trans (SlotsBelowEq.of_mem_eq hme1)).trans (SlotsBelowEq.of_controlFrame (by omega) hcf_e2)),
    ((hre2 .x29).trans he1_29).trans h29.symm, (hre2 .x30).trans he1_30⟩
  · intro u
    simp only [cellsF, cells3, cells2, cells1, updateMap, reduceCtorEq, ↓reduceIte]
    have hne1 : AnyCell.bkz ⟨.bkzW, u.val⟩ ≠ AnyCell.bkz ⟨.bkzPartial, s⟩ := by intro h; cases h
    have hne2 : AnyCell.bkz ⟨.bkzW, u.val⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
    simp only [hne1, hne2, ↓reduceIte]; exact hW u
  · simp only [cellsF, cells3, updateMap, ↓reduceIte]
    have hne : AnyCell.bkz ⟨.bkzBudget, 0⟩ ≠ AnyCell.bkz ⟨.bkzPartial, s⟩ := by intro h; cases h
    simp only [hne, ↓reduceIte]; rfl
  · intro u; by_cases hu0 : u.val = 0
    · simp only [hu0, updateMap, ↓reduceIte, mUnit0]; decide
    · have hne : (⟨.bkzBestZ, u.val⟩ : BkzWord) ≠ ⟨.bkzBestZ, 0⟩ := by intro h; injection h; exact hu0 ‹_›
      simp only [updateMap, hne, ↓reduceIte, mUnit0, hu0]; exact (hbz_B u.val u.isLt).trans (by decide)

/-! ## Execution of Block 5: `blk05_enumInit` (`3955 → 3959`) -/

theorem blk05_enumInit_at {cfg : BkzConfig} {L : Nat} {regions : Option MemoryRegions}
    {heap pos stop : Nat} {m : EnumModel (stop - pos)}
    (ctx : EnumModelCtx cfg L regions heap pos stop m)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_INIT)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hsSlot : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hreal : RealizesLive cfg s0 heap live cells words) :
    ∃ t,
      Cps (bkzImage cfg) regions s0 t 4 4 ∧
      t.pc = pcAt IDX_ENUM_ENTER ∧
      t.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 (stop - pos) ∧
      t.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 (stop - pos - 1) ∧
      RealizesLive cfg t heap live cells words ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧
      t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b05
  unfold blk05_enumInit at hslices
  have hs_ge2 := ctx.s_ge_two
  let s := stop - pos
  obtain ⟨s1, hc0, hpc1, hm0, hr0_21, hr0⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3955) (by omega)
    .x21 (by decide) (by unfold SLOT_S; omega) hslices.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 s := hr0_21.trans hsSlot
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr0 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr0 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hreal2, h2_top, h2_slots, hr1⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3956) (by omega)
    .x21 (by unfold SLOT_TOP_NZ; omega) hslices.tail.head s1 hpc1 h1_29 (hreal.of_mem_eq hm0) ctx.acc
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 s := (hr1 .x21).trans h1_21
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr1 .x30).trans h1_30
  obtain ⟨s3, hc2, hpc3, hm2, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3957) (by omega)
    .x21 .x21 (by decide) (-1) hslices.tail.tail.head s2 hpc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 (s - 1) := by rw [hr2_21, h2_21]; exact bv_sub_one (by omega) (by have := ctx.sLe; have := ctx.beta_le_512; omega)
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h2_30
  obtain ⟨s4, hc3, hpc4, hreal4, h4_u, h4_slots, hr3⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3958) (by omega)
    .x21 (by unfold SLOT_U; omega) hslices.tail.tail.tail.head s3 hpc3 h3_29 (hreal2.of_mem_eq hm2) ctx.acc
  refine ⟨s4, ((hc0.trans hc1).trans hc2).trans hc3, hpc4,
    (h4_slots SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega) (by unfold SLOT_TOP_NZ SLOT_U; omega)).trans ((congrFun hm2 _).trans (h2_top.trans h1_21)),
    h4_u.trans h3_21, hreal4,
    ((SlotsBelowEq.of_mem_eq hm0).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOP_NZ; omega) h2_slots)).trans
      ((SlotsBelowEq.of_mem_eq hm2).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_U; omega) h4_slots)),
    ((hr3 .x29).trans h3_29).trans h29.symm, (hr3 .x30).trans h3_30⟩

end HermiteSVP.Bkz.EnumWeights

#print axioms HermiteSVP.Bkz.EnumWeights.rvTelFactor_mul_rvWeight
#print axioms HermiteSVP.Bkz.EnumWeights.rvClearedNorm_lt_iff
#print axioms HermiteSVP.Bkz.EnumWeights.blk03_computeWeights_at
#print axioms HermiteSVP.Bkz.EnumWeights.blk04_budgetInit_at
#print axioms HermiteSVP.Bkz.EnumWeights.blk05_enumInit_at
