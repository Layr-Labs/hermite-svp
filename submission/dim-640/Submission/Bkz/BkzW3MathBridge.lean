import Submission.BkzMath.BkzHalfExpRowNorm
import Submission.Bkz.BkzW3DualModel
import Submission.Bkz.BkzW2GlobalCoroutine

/-!
# Wave-3 Pure-Math Bridge: Prefix-Span Barriers, Half-Exp Post-Insertion, & `CE96` Quality

Self-contained mathematical layer imported by `BkzW3Coroutine.lean`:
1. **`PrefixSpanEq` & Exact `99/100` Primal/Dual Barriers**:
   - `lllNative_gramDet_eq_or_drop_99_span`: during `Hex.lllNative b (99/100)`, every prefix `r`
     either preserves BOTH `gramDet b r` AND the integer prefix lattice `memPrefixSpan b r`, or
     strictly drops `100 * gramDet b' r < 99 * gramDet b r`.
   - `euclideanInsert_prefixSpanEq_outside` & `dualInsert_prefixSpanEq_outside`: both insertion
     operators preserve `memPrefixSpan` for every `r ≤ a ∨ b ≤ r`.
   - `primalClean99_of_prefixSpanEq` & `dualClean99_of_prefixSpanEq`: whenever `PrefixSpanEq B B' a`,
     `PrefixSpanEq B B' c`, and `D'[target] ≤ D[target]` hold, cleanliness (`PrimalClean99` /
     `DualClean99`) is preserved AND `99 * D[target] ≤ 100 * D'[target]` (forbidding any `99/100`
     LLL swap at the barrier index!).
2. **Trim-Extension Cleanliness**:
   - `primalClean99_extend_of_trim` & `dualClean99_extend_of_trim`: extend cleanliness from the
     trimmed sub-block back to the full `[base, stop)` frame using the trim determinant inequalities.
3. **Half-Exponent Post-Insertion `EntryBound` (`< 2 ^ 544`, ALL `k ≤ 1024`, `s ≤ 96`)**:
   - `halfExp_rowNorm_lt_pow780`: via `BkzHalfExpRowNorm.lll_reduced_rowNorm_half_exp_mul_le_99_100`,
     every `(99/100)`-LLL-reduced row has `bkzRowNorm < 2 ^ 780` (`natAbs < 2 ^ 390`) for ALL
     `k ≤ p ≤ 1024`.
   - `postInsert_primal_halfExp_544` & `postInsert_dual_halfExp_544`: uniform `EntryBound` (`< 2 ^ 544`)
     with 95+ bits of headroom for BOTH Primal (`sweepSum < 2 ^ 60`) and Dual (`|z u| < 2 ^ 28`).
   - `primal_sweepSum_lt_pow60_of_lll64` (`s ≤ 64`) & `primal_sweepSum_lt_pow60_of_slideDual90` (`s ≤ 90`).
4. **Wave-3 Quality Bridges (`gammaBarRatCE96_99`, `β ≤ 96`)**:
   - `GenBkzStepRelW3`, `GenBkzTourRelW3`, `GenBkzToursFromRelW3`, `ProgGenBkzRunRelW3`,
     `goodBlockInv_finish_w3`, `progGenBkzRunRelW3_hermiteShortVector_gs`, and `w3_exact_svp_hermite`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.W3MathBridge

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.DualInsert
open HermiteSVP.Bkz.DualEnumModel HermiteSVP.Bkz.W3DualModel HermiteSVP.Bkz.W2Global
open HermiteSVP.Bkz.W2GlobalBlocks HermiteSVP.Bkz.W2GlobalCoroutine
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Lll

/-! ## Section 1: Prefix-Span Invariance (`PrefixSpanEq`) for LLL, Primal Insert, & Dual Insert -/

def memPrefixSpan {k : Nat} (B : Hex.Matrix Int k k) (r : Nat) (hr : r ≤ k)
    (v : _root_.Vector Int k) : Prop :=
  ∃ c : Fin r → Int, ∀ col : Fin k, v[col] = ∑ i : Fin r, c i * (B.row ⟨i.val, by omega⟩)[col]

def PrefixSpanEq {k : Nat} (B B' : Hex.Matrix Int k k) (r : Nat) (hr : r ≤ k) : Prop :=
  ∀ v : _root_.Vector Int k, memPrefixSpan B r hr v ↔ memPrefixSpan B' r hr v

theorem PrefixSpanEq.refl {k : Nat} (B : Hex.Matrix Int k k) (r : Nat) (hr : r ≤ k) :
    PrefixSpanEq B B r hr := fun _ => Iff.rfl

theorem PrefixSpanEq.symm {k : Nat} {B B' : Hex.Matrix Int k k} {r : Nat} {hr : r ≤ k}
    (h : PrefixSpanEq B B' r hr) : PrefixSpanEq B' B r hr := fun v => (h v).symm

theorem PrefixSpanEq.trans {k : Nat} {B₁ B₂ B₃ : Hex.Matrix Int k k} {r : Nat} {hr : r ≤ k}
    (h12 : PrefixSpanEq B₁ B₂ r hr) (h23 : PrefixSpanEq B₂ B₃ r hr) : PrefixSpanEq B₁ B₃ r hr :=
  fun v => (h12 v).trans (h23 v)

theorem memPrefixSpan_row {k : Nat} (B : Hex.Matrix Int k k) {r : Nat} (hr : r ≤ k)
    (i : Fin r) : memPrefixSpan B r hr (B.row ⟨i.val, by omega⟩) := by
  refine ⟨fun j => if j = i then 1 else 0, fun col => ?_⟩
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact False.elim (h (Finset.mem_univ i))

private theorem rowAdd_memPrefixSpan_imp {k : Nat} (B : Hex.Matrix Int k k)
    (src dst : Fin k) (c : Int) (hne : src ≠ dst)
    {r : Nat} (hr : r ≤ k) (hcond : dst.val < r → src.val < r)
    {v : _root_.Vector Int k} (hv : memPrefixSpan B r hr v) :
    memPrefixSpan (Hex.Matrix.rowAdd B src dst c) r hr v := by
  obtain ⟨coef, hcoef⟩ := hv
  by_cases hdst : dst.val < r
  · have hsrc : src.val < r := hcond hdst
    let srcR : Fin r := ⟨src.val, hsrc⟩
    let dstR : Fin r := ⟨dst.val, hdst⟩
    have hneR : srcR ≠ dstR := fun h => hne (Fin.ext (by simpa [srcR, dstR] using congrArg Fin.val h))
    refine ⟨fun i => if i = srcR then coef srcR - coef dstR * c else coef i, fun col => ?_⟩
    rw [hcoef col]
    have hrow_eq : ∀ i : Fin r, ((Hex.Matrix.rowAdd B src dst c).row ⟨i.val, by omega⟩)[col] =
        if i = dstR then (B.row dst)[col] + c * (B.row src)[col] else (B.row ⟨i.val, by omega⟩)[col] := by
      intro i
      simp only [Hex.Matrix.getElem_row]
      rw [Hex.Matrix.getElem_rowAdd]
      by_cases hi : i = dstR
      · subst hi
        have hfin : (⟨dstR.val, by omega⟩ : Fin k) = dst := Fin.ext rfl
        simp [hfin]
      · have hne' : (⟨i.val, by omega⟩ : Fin k) ≠ dst := fun h => hi (Fin.ext (by simpa [dstR] using congrArg Fin.val h))
        simp [hi, hne']
    have hsum1 : (∑ i : Fin r, (if i = srcR then coef srcR - coef dstR * c else coef i) *
        ((Hex.Matrix.rowAdd B src dst c).row ⟨i.val, by omega⟩)[col]) =
      ∑ i : Fin r, (if i = srcR then (coef srcR - coef dstR * c) * (B.row src)[col]
        else if i = dstR then coef dstR * ((B.row dst)[col] + c * (B.row src)[col])
        else coef i * (B.row ⟨i.val, by omega⟩)[col]) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrow_eq i]
      by_cases hs : i = srcR
      · subst hs; simp [hneR, srcR]
      · by_cases hd : i = dstR
        · subst hd; simp [Ne.symm hneR, dstR]
        · simp [hs, hd]
    rw [hsum1]
    have hpair : ∀ f : Fin r → Int,
        (∑ i : Fin r, f i) = f srcR + f dstR + ∑ i ∈ (Finset.univ.erase srcR).erase dstR, f i := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ srcR)]
      have hmem : dstR ∈ Finset.univ.erase srcR := Finset.mem_erase.mpr ⟨Ne.symm hneR, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]; ring
    rw [hpair, hpair]
    have hrest : (∑ i ∈ (Finset.univ.erase srcR).erase dstR,
          if i = srcR then (coef srcR - coef dstR * c) * (B.row src)[col]
          else if i = dstR then coef dstR * ((B.row dst)[col] + c * (B.row src)[col])
          else coef i * (B.row ⟨i.val, by omega⟩)[col]) =
        ∑ i ∈ (Finset.univ.erase srcR).erase dstR, coef i * (B.row ⟨i.val, by omega⟩)[col] := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hd : i ≠ dstR := (Finset.mem_erase.mp hi).1
      have hs : i ≠ srcR := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hs, hd]
    rw [hrest]; simp [hneR, Ne.symm hneR, srcR, dstR]; ring
  · refine ⟨coef, fun col => ?_⟩
    rw [hcoef col]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Hex.Matrix.getElem_row]
    rw [Hex.Matrix.getElem_rowAdd]
    have hne' : (⟨i.val, by omega⟩ : Fin k) ≠ dst := fun h => hdst (by have := congrArg Fin.val h; dsimp at this; omega)
    simp [hne']

theorem rowAdd_prefixSpanEq {k : Nat} (B : Hex.Matrix Int k k)
    (src dst : Fin k) (c : Int) (hne : src ≠ dst)
    {r : Nat} (hr : r ≤ k) (hcond : dst.val < r → src.val < r) :
    PrefixSpanEq B (Hex.Matrix.rowAdd B src dst c) r hr := by
  intro v
  constructor
  · exact rowAdd_memPrefixSpan_imp B src dst c hne hr hcond
  · intro hv
    have hback := rowAdd_memPrefixSpan_imp (Hex.Matrix.rowAdd B src dst c) src dst (-c) hne hr hcond hv
    have heq : Hex.Matrix.rowAdd (Hex.Matrix.rowAdd B src dst c) src dst (-c) = B := by
      apply Hex.Matrix.ext_getElem; intro i j
      rw [Hex.Matrix.getElem_rowAdd]
      by_cases hdi : i = dst
      · subst hdi
        rw [ite_eq_left rfl, Hex.Matrix.getElem_rowAdd, ite_eq_left rfl, Hex.Matrix.getElem_rowAdd, ite_eq_right hne]; ring
      · rw [ite_eq_right hdi, Hex.Matrix.getElem_rowAdd, ite_eq_right hdi]
    rwa [heq] at hback

theorem rowSwap_prefixSpanEq {k : Nat} (B : Hex.Matrix Int k k)
    (a b : Fin k) {r : Nat} (hr : r ≤ k) (hcond : a.val < r ↔ b.val < r) :
    PrefixSpanEq B (Hex.Matrix.rowSwap B a b) r hr := by
  have himp : ∀ (M : Hex.Matrix Int k k) (v : _root_.Vector Int k),
      memPrefixSpan M r hr v → memPrefixSpan (Hex.Matrix.rowSwap M a b) r hr v := by
    intro M v ⟨coef, hcoef⟩
    by_cases ha : a.val < r
    · have hb : b.val < r := hcond.mp ha
      let aR : Fin r := ⟨a.val, ha⟩
      let bR : Fin r := ⟨b.val, hb⟩
      let perm : Equiv.Perm (Fin r) := Equiv.swap aR bR
      refine ⟨fun i => coef (perm i), fun col => ?_⟩
      rw [hcoef col]
      rw [← Equiv.sum_comp perm (fun i : Fin r => coef i * (M.row ⟨i.val, by omega⟩)[col])]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [Hex.Matrix.getElem_row]
      rw [Hex.Matrix.getElem_rowSwap]
      by_cases hia : i = aR
      · subst hia
        have h1 : (⟨aR.val, by omega⟩ : Fin k) = a := Fin.ext rfl
        have h2 : (⟨bR.val, by omega⟩ : Fin k) = b := Fin.ext rfl
        by_cases hab : a = b
        · subst hab; simp [h1, h2, perm]
        · simp [h1, h2, perm, Equiv.swap_apply_left, hab]
      · by_cases hib : i = bR
        · subst hib
          have h2 : (⟨bR.val, by omega⟩ : Fin k) = b := Fin.ext rfl
          by_cases hab : a = b
          · subst hab; simp [h2, perm, aR, bR]
          · simp [h2, Ne.symm hab, perm, Equiv.swap_apply_right, aR]
        · have h1 : (⟨i.val, by omega⟩ : Fin k) ≠ a := fun h => hia (Fin.ext (by simpa [aR] using congrArg Fin.val h))
          have h2 : (⟨i.val, by omega⟩ : Fin k) ≠ b := fun h => hib (Fin.ext (by simpa [bR] using congrArg Fin.val h))
          simp [h1, h2, perm, Equiv.swap_apply_of_ne_of_ne hia hib]
    · have hb : ¬ (b.val < r) := mt hcond.mpr ha
      refine ⟨coef, fun col => ?_⟩
      rw [hcoef col]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Hex.Matrix.getElem_row]
      rw [Hex.Matrix.getElem_rowSwap]
      have h1 : (⟨i.val, by omega⟩ : Fin k) ≠ a := fun h => ha (by have := congrArg Fin.val h; dsimp at this; omega)
      have h2 : (⟨i.val, by omega⟩ : Fin k) ≠ b := fun h => hb (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [h1, h2]
  intro v
  constructor
  · exact himp B v
  · intro hv
    have hback := himp (Hex.Matrix.rowSwap B a b) v hv
    have heq : Hex.Matrix.rowSwap (Hex.Matrix.rowSwap B a b) a b = B := by
      apply Hex.Matrix.ext_getElem; intro i j
      simp only [Hex.Matrix.getElem_rowSwap]
      by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases hab : a = b <;> simp_all
    rwa [heq] at hback

theorem rowScale_neg_one_prefixSpanEq {k : Nat} (B : Hex.Matrix Int k k)
    (t : Fin k) {r : Nat} (hr : r ≤ k) :
    PrefixSpanEq B (Hex.Matrix.rowScale B t (-1)) r hr := by
  have himp : ∀ (M : Hex.Matrix Int k k) (v : _root_.Vector Int k),
      memPrefixSpan M r hr v → memPrefixSpan (Hex.Matrix.rowScale M t (-1)) r hr v := by
    intro M v ⟨coef, hcoef⟩
    refine ⟨fun i => if i.val = t.val then -coef i else coef i, fun col => ?_⟩
    rw [hcoef col]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Hex.Matrix.getElem_row]
    rw [Hex.Matrix.getElem_rowScale]
    by_cases hi : i.val = t.val
    · have hfin : (⟨i.val, by omega⟩ : Fin k) = t := Fin.ext hi
      simp [hi, hfin]
    · have hfin : (⟨i.val, by omega⟩ : Fin k) ≠ t := fun h => hi (congrArg Fin.val h)
      simp [hi, hfin]
  intro v
  constructor
  · exact himp B v
  · intro hv
    have hback := himp (Hex.Matrix.rowScale B t (-1)) v hv
    have heq : Hex.Matrix.rowScale (Hex.Matrix.rowScale B t (-1)) t (-1) = B := by
      apply Hex.Matrix.ext_getElem; intro i j
      rw [Hex.Matrix.getElem_rowScale]
      by_cases hi' : i = t
      · subst hi'; rw [ite_eq_left rfl, Hex.Matrix.getElem_rowScale, ite_eq_left rfl]; ring
      · rw [ite_eq_right hi', Hex.Matrix.getElem_rowScale, ite_eq_right hi']
    rwa [heq] at hback

private theorem sizeReduceColumn_prefixSpanEq {k : Nat} (s : Hex.Internal.LLLState k k)
    (j idx : Fin k) (hji : j.val < idx.val) (r : Nat) (hr : r ≤ k) :
    PrefixSpanEq s.b (s.sizeReduceColumn j idx hji).b r hr := by
  unfold Hex.Internal.LLLState.sizeReduceColumn
  dsimp only
  split_ifs
  · unfold Hex.GramSchmidt.Int.sizeReduce
    exact rowAdd_prefixSpanEq s.b j idx _ (fun h => by have := congrArg Fin.val h; omega) hr (fun h => by omega)
  · exact PrefixSpanEq.refl s.b r hr

private theorem sizeReduce_prefixSpanEq {k : Nat} (s : Hex.Internal.LLLState k k)
    (idx r : Nat) (hr : r ≤ k) :
    PrefixSpanEq s.b (s.sizeReduce idx).b r hr := by
  unfold Hex.Internal.LLLState.sizeReduce
  split_ifs with hidx
  · have hfold : ∀ (m : Nat) (hm : m ≤ idx) (st : Hex.Internal.LLLState k k),
        PrefixSpanEq st.b
          (Fin.foldr m (fun j acc =>
            let jFin : Fin k := ⟨j.val, by have := j.isLt; omega⟩
            acc.sizeReduceColumn jFin ⟨idx, hidx⟩ (by dsimp [jFin]; have := j.isLt; omega)) st).b r hr := by
      intro m
      induction m with
      | zero => intro _ st; exact PrefixSpanEq.refl st.b r hr
      | succ m ih =>
        intro hm st
        rw [Fin.foldr_succ_last]
        exact (sizeReduceColumn_prefixSpanEq st ⟨m, by omega⟩ ⟨idx, hidx⟩ (by dsimp; omega) r hr).trans
          (ih (by omega) _)
    exact hfold idx le_rfl s
  · exact PrefixSpanEq.refl s.b r hr

private theorem swapStep_prefixSpanEq_of_ne {k : Nat} (s : Hex.Internal.LLLState k k)
    (idx : Nat) (hlt : idx < k) (hpos : 0 < idx) (r : Nat) (hr : r ≤ k) (hne : r ≠ idx) :
    PrefixSpanEq s.b (s.swapStep idx).b r hr := by
  have hb : (s.swapStep idx).b = Hex.Matrix.rowSwap s.b ⟨idx - 1, by omega⟩ ⟨idx, hlt⟩ := by
    unfold Hex.Internal.LLLState.swapStep
    rw [dite_eq_left hlt, dite_eq_left hpos]
    rfl
  rw [hb]
  exact rowSwap_prefixSpanEq s.b ⟨idx - 1, by omega⟩ ⟨idx, hlt⟩ hr (by dsimp; omega)

private theorem lllLoop_gramDet_eq_or_drop_99_span {k : Nat}
    (fuel : Nat) (s : Hex.Internal.LLLState k k) (idx : Nat)
    (hidx : 1 ≤ idx) (hidxk : idx ≤ k) (hvalid : s.Valid) (hind : s.b.independent)
    (r : Nat) (hr : r ≤ k) :
    (Hex.GramSchmidt.Int.gramDet (Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx hidxk fuel) r hr =
      Hex.GramSchmidt.Int.gramDet s.b r hr ∧
      PrefixSpanEq s.b (Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx hidxk fuel) r hr) ∨
    100 * Hex.GramSchmidt.Int.gramDet (Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx hidxk fuel) r hr <
      99 * Hex.GramSchmidt.Int.gramDet s.b r hr := by
  induction fuel generalizing s idx hidx hidxk with
  | zero => exact Or.inl ⟨rfl, PrefixSpanEq.refl s.b r hr⟩
  | succ f ih =>
    simp only [Hex.Internal.lllLoop]
    by_cases hdone : idx = k
    · rw [dite_eq_left hdone]; exact Or.inl ⟨rfl, PrefixSpanEq.refl s.b r hr⟩
    · rw [dite_eq_right hdone]
      have hlt : idx < k := Nat.lt_of_le_of_ne hidxk hdone
      have hidx0 : 0 < idx := Nat.lt_of_lt_of_le Nat.zero_lt_one hidx
      have hsR_valid : (s.sizeReduce idx).Valid := Hex.Internal.LLLState.sizeReduce_valid s idx hvalid
      have hsR_ind : (s.sizeReduce idx).b.independent :=
        Hex.Internal.LLLState.sizeReduce_independent s idx hind hvalid hsR_valid
      have hdetR : Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b r hr =
          Hex.GramSchmidt.Int.gramDet s.b r hr := by
        have hr' : r < k + 1 := Nat.lt_succ_of_le hr
        have hd := congrArg (fun d : _root_.Vector Nat (k + 1) => d.get ⟨r, hr'⟩)
          (Hex.Internal.LLLState.sizeReduce_d s idx)
        rw [← hsR_valid.d_eq r hr', hd, hvalid.d_eq r hr']
      have hspanR := sizeReduce_prefixSpanEq s idx r hr
      split_ifs with hcond
      · rcases ih (s.sizeReduce idx) (idx + 1) (Nat.succ_pos idx) (Nat.succ_le_of_lt hlt) hsR_valid hsR_ind with ⟨heq, hsp⟩ | hdrop
        · exact Or.inl ⟨heq.trans hdetR, hspanR.trans hsp⟩
        · rw [hdetR] at hdrop; exact Or.inr hdrop
      · have hsS_valid : ((s.sizeReduce idx).swapStep idx).Valid :=
          Hex.Internal.LLLState.swapStep_valid (s.sizeReduce idx) idx hsR_ind hsR_valid
        have hsS_ind : ((s.sizeReduce idx).swapStep idx).b.independent :=
          Hex.Internal.LLLState.swapStep_independent (s.sizeReduce idx) idx hsR_ind hsR_valid hidx0 hlt
        have hk'n : max (idx - 1) 1 ≤ k :=
          Nat.max_le.2 ⟨Nat.le_trans (Nat.sub_le idx 1) hidxk, Nat.le_trans hidx hidxk⟩
        by_cases hrk : r = idx
        · subst hrk
          -- Re-use `lllNative_gramDet_eq_or_drop_99`-style direct bound: swap at `r` strictly drops `gramDet`
          have hkm1lt : r - 1 < k := Nat.lt_of_le_of_lt (Nat.sub_le r 1) hlt
          let rFin : Fin k := ⟨r, hlt⟩
          let rm1 : Fin k := ⟨r - 1, hkm1lt⟩
          have hrm1_succ : rm1.val + 1 = rFin.val := Nat.sub_add_cancel hidx0
          have hfail_lt := Int.lt_of_not_ge hcond
          have hden99 : ((99 : Rat) / 100).den = 100 := by norm_num
          have hnum99 : ((99 : Rat) / 100).num = 99 := by norm_num
          rw [hden99, hnum99,
              hsR_valid.d_eq (r + 1) (Nat.succ_lt_succ hlt),
              hsR_valid.d_eq (r - 1) (Nat.lt_trans hkm1lt (Nat.lt_succ_self k)),
              hsR_valid.d_eq r (Nat.lt_succ_of_lt hlt),
              hsR_valid.ν_eq r (r - 1) hlt hkm1lt (by omega)] at hfail_lt
          have hprod := Hex.GramSchmidt.Int.gramDet_rowSwap_adjacent_pivot_product (s.sizeReduce r).b rm1 rFin hrm1_succ
          have hswap_eq : Hex.GramSchmidt.Int.gramDet ((s.sizeReduce r).swapStep r).b r hr =
              Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap (s.sizeReduce r).b rm1 rFin) r hr := by
            unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hlt, dite_eq_left hidx0]; rfl
          have hdk_pos : (0 : Int) < ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr : Nat) : Int) := by
            exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos (s.sizeReduce r).b hsR_ind r hr hidx0
          have hdrop1 : 100 * Hex.GramSchmidt.Int.gramDet ((s.sizeReduce r).swapStep r).b r hr <
              99 * Hex.GramSchmidt.Int.gramDet s.b r hr := by
            rw [← hdetR]
            have hmul_lt : (100 : Int) * ((Hex.GramSchmidt.Int.gramDet ((s.sizeReduce r).swapStep r).b r hr : Nat) : Int) *
                ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr : Nat) : Int) <
                (99 : Int) * ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr : Nat) : Int) *
                ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr : Nat) : Int) := by
              rw [hswap_eq, mul_assoc]
              have hprod' :
                  ((Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap (s.sizeReduce r).b rm1 rFin) r hr : Nat) : Int) *
                    ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr : Nat) : Int) =
                  ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b (r + 1) (Nat.succ_le_of_lt hlt) : Nat) : Int) *
                      ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b rm1.val (Nat.le_of_lt hkm1lt) : Nat) : Int) +
                    (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce r).b) rFin rm1) ^ 2 := hprod
              rw [hprod']
              have hfail' : (100 : Int) * (((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b (r + 1) (Nat.succ_le_of_lt hlt) : Nat) : Int) *
                  ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b rm1.val (Nat.le_of_lt hkm1lt) : Nat) : Int) +
                  (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce r).b) rFin rm1) ^ 2) <
                  (99 : Int) * ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr : Nat) : Int) ^ 2 := by
                have hent : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce r).b) rFin rm1 =
                    ((Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce r).b).getRow rFin).get rm1 := by
                  unfold Hex.GramSchmidt.entry
                  rw [Hex.Matrix.getElem_row, ← Hex.Matrix.getElem_pair_eq_nested, Hex.Matrix.getElem_pair_eq_get]
                rw [hent]
                simpa [Int.ofNat_eq_natCast, rm1, rFin] using hfail_lt
              linarith [sq ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr : Nat) : Int)]
            exact_mod_cast Int.lt_of_mul_lt_mul_right hmul_lt (le_of_lt hdk_pos)
          have hle : Hex.GramSchmidt.Int.gramDet
              (Hex.Internal.lllLoop ((s.sizeReduce r).swapStep r) (max (r - 1) 1) (99 / 100)
                (by norm_num) (by norm_num) (Nat.le_max_right _ _) hk'n f) r hr ≤
              Hex.GramSchmidt.Int.gramDet ((s.sizeReduce r).swapStep r).b r hr := by
            rcases ih ((s.sizeReduce r).swapStep r) (max (r - 1) 1) (Nat.le_max_right _ _) hk'n hsS_valid hsS_ind with ⟨heq, _⟩ | hlt'
            · exact le_of_eq heq
            · omega
          exact Or.inr (lt_of_le_of_lt (Nat.mul_le_mul_left 100 hle) hdrop1)
        · have hdetS : Hex.GramSchmidt.Int.gramDet ((s.sizeReduce idx).swapStep idx).b r hr =
              Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b r hr := by
            have hb : ((s.sizeReduce idx).swapStep idx).b =
                Hex.GramSchmidt.Int.adjacentSwap (s.sizeReduce idx).b ⟨idx, hlt⟩ hidx0 := by
              unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hlt, dite_eq_left hidx0]
            rw [hb]; exact Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne _ _ hidx0 r hr hrk
          have hspanS := swapStep_prefixSpanEq_of_ne (s.sizeReduce idx) idx hlt hidx0 r hr hrk
          rcases ih ((s.sizeReduce idx).swapStep idx) (max (idx - 1) 1) (Nat.le_max_right _ _) hk'n hsS_valid hsS_ind with ⟨heq, hsp⟩ | hdrop
          · exact Or.inl ⟨heq.trans (hdetS.trans hdetR), (hspanR.trans hspanS).trans hsp⟩
          · rw [hdetS, hdetR] at hdrop; exact Or.inr hdrop

/-- **LLL Prefix-Span Dichotomy**: for EVERY prefix `r ≤ k`, `Hex.lllNative b (99/100)` EITHER
preserves BOTH `gramDet b r` AND the integer prefix lattice `PrefixSpanEq b b' r`, OR strictly drops
`100 * gramDet b' r < 99 * gramDet b r`. -/
theorem lllNative_gramDet_eq_or_drop_99_span {k : Nat} (b : Hex.Matrix Int k k)
    (hk : 1 ≤ k) (hind : b.independent) (r : Nat) (hr : r ≤ k) :
    let b' := Hex.lllNative b (99 / 100) (by norm_num) (by norm_num) hk
    (Hex.GramSchmidt.Int.gramDet b' r hr = Hex.GramSchmidt.Int.gramDet b r hr ∧
      PrefixSpanEq b b' r hr) ∨
    100 * Hex.GramSchmidt.Int.gramDet b' r hr < 99 * Hex.GramSchmidt.Int.gramDet b r hr := by
  intro b'
  unfold b' Hex.lllNative
  exact lllLoop_gramDet_eq_or_drop_99_span _ (Hex.Internal.LLLState.ofBasis b) 1 (le_refl 1) hk
    (HexLLLTheory.LLLState.ofBasis_valid b) hind r hr

theorem euclideanInsert_prefixSpanEq_outside {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (z : Fin (stop - start) → Int)
    (r : Nat) (hr : r ≤ k) (hout : r ≤ start ∨ stop ≤ r) :
    PrefixSpanEq b (euclideanInsert b start stop z) r hr := by
  unfold euclideanInsert
  split_ifs with h
  · obtain ⟨hstart, hstop⟩ := h
    let s := stop - start
    have hstop' : start + s ≤ k := by dsimp [s]; omega
    have hneg : ∀ (m : Nat) (hm : m ≤ s) (M : Hex.Matrix Int k k),
        PrefixSpanEq M (negateNegRowsAux start hstop' z m hm M) r hr := by
      intro m
      induction m with
      | zero => intro _ M; exact PrefixSpanEq.refl M r hr
      | succ m ih =>
        intro hm M
        unfold negateNegRowsAux
        dsimp only
        split_ifs
        · exact (ih (by omega) M).trans (rowScale_neg_one_prefixSpanEq _ _ hr)
        · exact ih (by omega) M
    have hpair : ∀ (fuel : Nat) (M : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat),
        start ≤ i.val → i.val < stop → start ≤ j.val → j.val < stop → i ≠ j →
        PrefixSpanEq M (euclideanPairLoop M i j a c fuel).1 r hr := by
      intro fuel
      induction fuel with
      | zero => intro M _ _ _ _ _ _ _ _ _; exact PrefixSpanEq.refl M r hr
      | succ f ih =>
        intro M i j a c hi1 hi2 hj1 hj2 hij
        unfold euclideanPairLoop
        split_ifs with hc0
        · exact PrefixSpanEq.refl M r hr
        · unfold euclideanPairStep
          rw [ite_eq_right hc0]
          dsimp only
          have h1 : PrefixSpanEq M (Hex.Matrix.rowSwap M i j) r hr :=
            rowSwap_prefixSpanEq M i j hr (by omega)
          split_ifs with ha0
          · exact h1.trans (ih _ i j c 0 hi1 hi2 hj1 hj2 hij)
          · have h2 : PrefixSpanEq (Hex.Matrix.rowSwap M i j)
                (Hex.Matrix.rowAdd (Hex.Matrix.rowSwap M i j) j i ((a / c : Nat) : Int)) r hr :=
              rowAdd_prefixSpanEq _ j i _ (Ne.symm hij) hr (fun hi => by omega)
            exact (h1.trans h2).trans (ih _ i j c (a % c) hi1 hi2 hj1 hj2 hij)
    have hsweep : ∀ (j : Nat) (hj : j < s) (M : Hex.Matrix Int k k) (zCur : Fin s → Nat),
        PrefixSpanEq M (euclideanSweep start hstop' j hj M zCur).1 r hr := by
      intro j
      induction j with
      | zero => intro _ M _; exact PrefixSpanEq.refl M r hr
      | succ j ih =>
        intro hj M zCur
        unfold euclideanSweep
        dsimp only
        have hstep := hpair (pairFuel (zCur ⟨j + 1, hj⟩)) M
          ⟨start + j, by omega⟩ ⟨start + (j + 1), by omega⟩
          (zCur ⟨j, by omega⟩) (zCur ⟨j + 1, hj⟩)
          (by dsimp; omega) (by dsimp [s] at hj ⊢; omega) (by dsimp; omega) (by dsimp [s] at hj ⊢; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
        exact hstep.trans (ih (by omega) _ _)
    exact (hneg s le_rfl b).trans (hsweep (s - 1) (by dsimp [s]; omega) _ _)
  · exact PrefixSpanEq.refl b r hr

theorem blockUnimodular_prefixSpanEq_outside {k a b : Nat}
    (B B' : Hex.Matrix Int k k) (E : _root_.Matrix (Fin k) (Fin k) Int)
    (hE : BlockUnimodular k a b E)
    (hmul : E * HexMatrixTheory.matrixEquiv B = HexMatrixTheory.matrixEquiv B')
    (r : Nat) (hr : r ≤ k) (hout : r ≤ a ∨ b ≤ r) :
    PrefixSpanEq B B' r hr := by
  have hB'_row : ∀ (i : Fin r) (col : Fin k),
      (B'.row ⟨i.val, by omega⟩)[col] =
        ∑ j : Fin r, E ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ * (B.row ⟨j.val, by omega⟩)[col] := by
    intro i col
    have h1 := congrArg (fun M => M ⟨i.val, by omega⟩ col) hmul
    rw [Matrix.mul_apply] at h1
    simp only [HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_row] at h1
    simp only [Hex.Matrix.getElem_row]
    rw [← h1]
    symm
    have hiLt : i.val < r := i.isLt
    have hsub : ∀ j : Fin k, r ≤ j.val → E ⟨i.val, by omega⟩ j = 0 := by
      intro j hj
      rcases hout with hra | hbr
      · rw [hE.outside_row ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega)) j]
        rw [ite_eq_right (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)]
      · by_cases hi : i.val < a
        · rw [hE.outside_row ⟨i.val, by omega⟩ (Or.inl hi) j]
          rw [ite_eq_right (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)]
        · by_cases hib : i.val < b
          · exact hE.inside_zero_out ⟨i.val, by omega⟩ (by dsimp; omega) hib j (Or.inr (by omega))
          · rw [hE.outside_row ⟨i.val, by omega⟩ (Or.inr (by dsimp; omega)) j]
            rw [ite_eq_right (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin k => j.val < r)) (Finset.subset_univ _)]
    · refine Finset.sum_nbij (fun j : Fin r => (⟨j.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · intro j₁ _ j₂ _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
      · intro j hj; exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    · intro j _ hjnot
      have hge : r ≤ j.val := by
        by_contra hlt; exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      rw [hsub j hge, zero_mul]
  let Er : _root_.Matrix (Fin r) (Fin r) Int :=
    _root_.Matrix.of fun i j => E ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hdet : Er.det ^ 2 = 1 := hE.leading_det_sq r hr hout
  let ErInv : _root_.Matrix (Fin r) (Fin r) Int := Er.det • Er.adjugate
  have hmul_inv : ErInv * Er = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← sq, hdet, one_smul]
  have hB_row : ∀ (i : Fin r) (col : Fin k),
      (B.row ⟨i.val, by omega⟩)[col] =
        ∑ j : Fin r, ErInv i j * (B'.row ⟨j.val, by omega⟩)[col] := by
    intro i col
    calc (B.row ⟨i.val, by omega⟩)[col]
        = ∑ t : Fin r, (1 : _root_.Matrix (Fin r) (Fin r) Int) i t * (B.row ⟨t.val, by omega⟩)[col] := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro t _ hti; simp [Matrix.one_apply, Ne.symm hti]
          · intro h; exact False.elim (h (Finset.mem_univ i))
      _ = ∑ t : Fin r, (ErInv * Er) i t * (B.row ⟨t.val, by omega⟩)[col] := by rw [hmul_inv]
      _ = ∑ t : Fin r, (∑ j : Fin r, ErInv i j * Er j t) * (B.row ⟨t.val, by omega⟩)[col] := by
          refine Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_apply]
      _ = ∑ j : Fin r, ErInv i j * (∑ t : Fin r, Er j t * (B.row ⟨t.val, by omega⟩)[col]) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ j : Fin r, ErInv i j * (B'.row ⟨j.val, by omega⟩)[col] := by
          refine Finset.sum_congr rfl fun j _ => by rw [hB'_row j col]; rfl
  intro v
  constructor
  · intro ⟨coef, hcoef⟩
    refine ⟨fun j => ∑ i : Fin r, coef i * ErInv i j, fun col => ?_⟩
    rw [hcoef col]
    simp_rw [hB_row _ col, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro ⟨coef, hcoef⟩
    refine ⟨fun j => ∑ i : Fin r, coef i * Er i j, fun col => ?_⟩
    rw [hcoef col]
    simp_rw [hB'_row _ col, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

theorem dualInsert_prefixSpanEq_outside {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (h2 : 2 ≤ b - a) (hb : b ≤ k)
    (z : Fin (b - a) → Int) (hz : z ≠ 0)
    (r : Nat) (hr : r ≤ k) (hout : r ≤ a ∨ b ≤ r) :
    PrefixSpanEq B (dualInsert B a b z) r hr := by
  let Z := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun u : Fin (b - a) => (z u).natAbs)
  have hZ : ∀ u : Fin (b - a), (z u).natAbs ≤ Z := fun u => Finset.le_sup' (fun u => (z u).natAbs) (Finset.mem_univ u)
  obtain ⟨⟨E, hE, hEB⟩, _, _, _⟩ := dualInsert_master B hind a b h2 hb z hz Z hZ
  exact blockUnimodular_prefixSpanEq_outside B (dualInsert B a b z) E hE hEB r hr hout

/-! ## Section 2: Projected-Lattice Invariance ⇒ Primal & Dual Cleanliness Preservation + Barriers -/

private theorem row_eq_sum_gsoCoeffMat {k : Nat} (B : Hex.Matrix Int k k) (s col : Fin k) :
    ((B.row s)[col] : ℚ) =
      ∑ t : Fin k, gsoCoeffMat B s t * ((Hex.GramSchmidt.Int.basis B).row t)[col] := by
  have hmul := congrArg (fun M : _root_.Matrix (Fin k) (Fin k) ℚ =>
      ∑ t : Fin k, M s t * ((B.row t)[col] : ℚ)) (gsoCoeffMat_mul_gsoInv B)
  -- Easier directly from `basis_row_eq_gsoInv_mul_rows` and `gsoCoeffMat_mul_gsoInv`:
  calc ((B.row s)[col] : ℚ)
      = ∑ u : Fin k, (1 : _root_.Matrix (Fin k) (Fin k) ℚ) s u * ((B.row u)[col] : ℚ) := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro u _ hus; simp [Matrix.one_apply, Ne.symm hus]
        · intro h; exact False.elim (h (Finset.mem_univ s))
    _ = ∑ u : Fin k, (gsoCoeffMat B * gsoInv B) s u * ((B.row u)[col] : ℚ) := by rw [gsoCoeffMat_mul_gsoInv]
    _ = ∑ u : Fin k, (∑ t : Fin k, gsoCoeffMat B s t * gsoInv B t u) * ((B.row u)[col] : ℚ) := by
        refine Finset.sum_congr rfl fun u _ => by rw [Matrix.mul_apply]
    _ = ∑ t : Fin k, gsoCoeffMat B s t * (∑ u : Fin k, gsoInv B t u * ((B.row u)[col] : ℚ)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    _ = ∑ t : Fin k, gsoCoeffMat B s t * ((Hex.GramSchmidt.Int.basis B).row t)[col] := by
        refine Finset.sum_congr rfl fun t _ => by rw [basis_row_eq_gsoInv_mul_rows]

private theorem dot_eq_sum_q {k : Nat} (u v : _root_.Vector ℚ k) :
    u.dotProduct v = ∑ col : Fin k, u[col] * v[col] := by
  rw [_root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl]
  have h : ∀ (f : Fin k → ℚ), Fin.foldl k (fun acc i => acc + f i) 0 = ∑ i : Fin k, f i := by
    intro f
    have h1 := List.sum_ofFn (f := f)
    rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h1
    simpa only [Fin.foldl_eq_finRange_foldl] using h1
  exact h (fun col => u[col] * v[col])

private theorem gso_orth_row {k : Nat} (B : Hex.Matrix Int k k)
    (i j : Fin k) (hij : j.val < i.val) :
    ∑ col : Fin k, ((Hex.GramSchmidt.Int.basis B).row i)[col] * ((B.row j)[col] : ℚ) = 0 := by
  have h1 : ∀ col : Fin k, ((B.row j)[col] : ℚ) =
      ∑ t : Fin k, gsoCoeffMat B j t * ((Hex.GramSchmidt.Int.basis B).row t)[col] :=
    row_eq_sum_gsoCoeffMat B j
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hjt : j.val < t.val
  · simp [gsoCoeffMat_upper B hjt]
  · have hne : i.val ≠ t.val := by omega
    have horth := Hex.GramSchmidt.Int.basis_orthogonal B i.val t.val i.isLt t.isLt hne
    rw [dot_eq_sum_q] at horth
    calc ∑ col : Fin k, ((Hex.GramSchmidt.Int.basis B).row i)[col] *
            (gsoCoeffMat B j t * ((Hex.GramSchmidt.Int.basis B).row t)[col])
        = gsoCoeffMat B j t *
            ∑ col : Fin k, ((Hex.GramSchmidt.Int.basis B).row i)[col] *
              ((Hex.GramSchmidt.Int.basis B).row t)[col] := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
      _ = gsoCoeffMat B j t * 0 := by rw [horth]
      _ = 0 := mul_zero _

/-- **Projected-Vector Preservation**: if `PrefixSpanEq B B' a` and `PrefixSpanEq B B' c`, then every
nonzero `z' : Fin (c - a) → Int` on `B'` has a nonzero counterpart `z : Fin (c - a) → Int` on `B`
with IDENTICAL `projectedNormSq`! -/
theorem projectedNormSq_transfer_of_prefixSpanEq {k : Nat}
    (B B' : Hex.Matrix Int k k) (hind' : B'.independent)
    (a c : Nat) (hac : a < c) (hc : c ≤ k)
    (hpa : PrefixSpanEq B B' a (by omega))
    (hpc : PrefixSpanEq B B' c hc)
    (z' : Fin (c - a) → Int) (hz' : z' ≠ 0) :
    ∃ z : Fin (c - a) → Int, z ≠ 0 ∧ projectedNormSq B' a c z' = projectedNormSq B a c z := by
  let v : _root_.Vector Int k := _root_.Vector.ofFn fun col : Fin k =>
    ∑ u : Fin (c - a), z' u * (B'.row ⟨a + u.val, by omega⟩)[col]
  have hv_mem' : memPrefixSpan B' c hc v := by
    refine ⟨fun i => if h : a ≤ i.val then z' ⟨i.val - a, by omega⟩ else 0, fun col => ?_⟩
    have hv_col : v[col] = ∑ u : Fin (c - a), z' u * (B'.row ⟨a + u.val, by omega⟩)[col] := by
      dsimp only [v]; simp
    rw [hv_col]
    rw [← Finset.sum_subset
      (f := fun i : Fin c => (if h : a ≤ i.val then z' ⟨i.val - a, by omega⟩ else 0) * (B'.row ⟨i.val, by omega⟩)[col])
      (s₁ := Finset.univ.filter (fun i : Fin c => a ≤ i.val)) (Finset.subset_univ _)]
    · refine Finset.sum_nbij (fun u : Fin (c - a) => (⟨a + u.val, by omega⟩ : Fin c)) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro u₁ _ u₂ _ heq
        have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro u _
        rw [dite_eq_left (by omega : a ≤ a + u.val)]
        congr 2; exact Fin.ext (by dsimp; omega)
    · intro i _ hnot
      have hlt : ¬ (a ≤ i.val) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [dite_eq_right hlt, zero_mul]
  obtain ⟨w, hw⟩ := (hpc v).mpr hv_mem'
  let z : Fin (c - a) → Int := fun u => w ⟨a + u.val, by omega⟩
  -- Orthogonal projection equality: `v_⊥' = v_⊥`
  let alpha' : Fin (c - a) → ℚ := fun t =>
    ∑ u : Fin (c - a), (z' u : ℚ) * gsoCoeffMat B' ⟨a + u.val, by omega⟩ ⟨a + t.val, by omega⟩
  let alpha : Fin (c - a) → ℚ := fun t =>
    ∑ u : Fin (c - a), (z u : ℚ) * gsoCoeffMat B ⟨a + u.val, by omega⟩ ⟨a + t.val, by omega⟩
  let vPerp' : Fin k → ℚ := fun col =>
    ∑ t : Fin (c - a), alpha' t * ((Hex.GramSchmidt.Int.basis B').row ⟨a + t.val, by omega⟩)[col]
  let vPerp : Fin k → ℚ := fun col =>
    ∑ t : Fin (c - a), alpha t * ((Hex.GramSchmidt.Int.basis B).row ⟨a + t.val, by omega⟩)[col]
  have hv'_decomp : ∀ col : Fin k, (v[col] : ℚ) - vPerp' col =
      ∑ j : Fin a, (∑ u : Fin (c - a), (z' u : ℚ) * gsoCoeffMat B' ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
        ((Hex.GramSchmidt.Int.basis B').row ⟨j.val, by omega⟩)[col] := by
    intro col
    have h1 : (v[col] : ℚ) = ∑ t : Fin c,
        (∑ u : Fin (c - a), (z' u : ℚ) * gsoCoeffMat B' ⟨a + u.val, by omega⟩ ⟨t.val, by omega⟩) *
        ((Hex.GramSchmidt.Int.basis B').row ⟨t.val, by omega⟩)[col] := by
      have hv_col : (v[col] : ℚ) = ∑ u : Fin (c - a), (z' u : ℚ) * ((B'.row ⟨a + u.val, by omega⟩)[col] : ℚ) := by
        dsimp only [v]; simp
      rw [hv_col]
      have hrw : (∑ u : Fin (c - a), (z' u : ℚ) * ((B'.row ⟨a + u.val, by omega⟩)[col] : ℚ)) =
          ∑ u : Fin (c - a), ∑ t : Fin k, (z' u : ℚ) * (gsoCoeffMat B' ⟨a + u.val, by omega⟩ t *
            ((Hex.GramSchmidt.Int.basis B').row t)[col]) :=
        Finset.sum_congr rfl fun u _ => by rw [row_eq_sum_gsoCoeffMat B' ⟨a + u.val, by omega⟩ col, Finset.mul_sum]
      rw [hrw, Finset.sum_comm]
      have hzero : ∀ t : Fin k, c ≤ t.val →
          ∑ u : Fin (c - a), (z' u : ℚ) * (gsoCoeffMat B' ⟨a + u.val, by omega⟩ t *
            ((Hex.GramSchmidt.Int.basis B').row t)[col]) = 0 := by
        intro t ht
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [gsoCoeffMat_upper B' (by dsimp; omega), zero_mul, mul_zero]
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun t : Fin k => t.val < c)) (Finset.subset_univ _)]
      · symm
        refine Finset.sum_nbij (fun t : Fin c => (⟨t.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
        · intro t₁ _ t₂ _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
        · intro t ht; exact ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro t _; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
      · intro t _ hnot; exact hzero t (by by_contra hlt; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    rw [h1]
    have hsplit : (∑ t : Fin c,
        (∑ u : Fin (c - a), (z' u : ℚ) * gsoCoeffMat B' ⟨a + u.val, by omega⟩ ⟨t.val, by omega⟩) *
        ((Hex.GramSchmidt.Int.basis B').row ⟨t.val, by omega⟩)[col]) =
      (∑ j : Fin a,
        (∑ u : Fin (c - a), (z' u : ℚ) * gsoCoeffMat B' ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
        ((Hex.GramSchmidt.Int.basis B').row ⟨j.val, by omega⟩)[col]) + vPerp' col := by
      have hdisj : Disjoint (Finset.univ.filter (fun t : Fin c => t.val < a))
          (Finset.univ.filter (fun t : Fin c => a ≤ t.val)) := by
        rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
      have hunion : Finset.univ.filter (fun t : Fin c => t.val < a) ∪
          Finset.univ.filter (fun t : Fin c => a ≤ t.val) = Finset.univ := by
        ext t; simp; omega
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · symm
        refine Finset.sum_nbij (fun j : Fin a => (⟨j.val, by omega⟩ : Fin c)) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro j₁ _ j₂ _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
        · intro t ht; exact ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      · symm
        refine Finset.sum_nbij (fun t : Fin (c - a) => (⟨a + t.val, by omega⟩ : Fin c)) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro t₁ _ t₂ _ heq; have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
        · intro t ht
          have hta := (Finset.mem_filter.mp ht).2
          exact ⟨⟨t.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro t _; rfl
    linarith
  have hv_decomp : ∀ col : Fin k, (v[col] : ℚ) - vPerp col =
      (∑ j : Fin a, (w ⟨j.val, by omega⟩ : ℚ) * ((B.row ⟨j.val, by omega⟩)[col] : ℚ)) +
      (∑ j : Fin a, (∑ u : Fin (c - a), (z u : ℚ) * gsoCoeffMat B ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
        ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩)[col]) := by
    intro col
    have hvw : (v[col] : ℚ) =
        (∑ j : Fin a, (w ⟨j.val, by omega⟩ : ℚ) * ((B.row ⟨j.val, by omega⟩)[col] : ℚ)) +
        (∑ u : Fin (c - a), (z u : ℚ) * ((B.row ⟨a + u.val, by omega⟩)[col] : ℚ)) := by
      rw [hw col, Int.cast_sum]
      have hdisj : Disjoint (Finset.univ.filter (fun t : Fin c => t.val < a))
          (Finset.univ.filter (fun t : Fin c => a ≤ t.val)) := by
        rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
      have hunion : Finset.univ.filter (fun t : Fin c => t.val < a) ∪
          Finset.univ.filter (fun t : Fin c => a ≤ t.val) = Finset.univ := by
        ext t; simp; omega
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · symm
        refine Finset.sum_nbij (fun j : Fin a => (⟨j.val, by omega⟩ : Fin c)) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro j₁ _ j₂ _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
        · intro t ht; exact ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _; push_cast; rfl
      · symm
        refine Finset.sum_nbij (fun u : Fin (c - a) => (⟨a + u.val, by omega⟩ : Fin c)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro u₁ _ u₂ _ heq; have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
        · intro t ht
          have hta := (Finset.mem_filter.mp ht).2
          exact ⟨⟨t.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro u _; dsimp only [z]; push_cast; rfl
    have htail : (∑ u : Fin (c - a), (z u : ℚ) * ((B.row ⟨a + u.val, by omega⟩)[col] : ℚ)) =
        (∑ j : Fin a, (∑ u : Fin (c - a), (z u : ℚ) * gsoCoeffMat B ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩)[col]) + vPerp col := by
      have hrw : (∑ u : Fin (c - a), (z u : ℚ) * ((B.row ⟨a + u.val, by omega⟩)[col] : ℚ)) =
          ∑ u : Fin (c - a), ∑ t : Fin k, (z u : ℚ) * (gsoCoeffMat B ⟨a + u.val, by omega⟩ t *
            ((Hex.GramSchmidt.Int.basis B).row t)[col]) :=
        Finset.sum_congr rfl fun u _ => by rw [row_eq_sum_gsoCoeffMat B ⟨a + u.val, by omega⟩ col, Finset.mul_sum]
      rw [hrw, Finset.sum_comm]
      have hzero : ∀ t : Fin k, c ≤ t.val →
          ∑ u : Fin (c - a), (z u : ℚ) * (gsoCoeffMat B ⟨a + u.val, by omega⟩ t *
            ((Hex.GramSchmidt.Int.basis B).row t)[col]) = 0 := by
        intro t ht
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [gsoCoeffMat_upper B (by dsimp; omega), zero_mul, mul_zero]
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun t : Fin k => t.val < c)) (Finset.subset_univ _)]
      · have hdisj : Disjoint (Finset.univ.filter (fun t : Fin k => t.val < a))
            (Finset.univ.filter (fun t : Fin k => a ≤ t.val ∧ t.val < c)) := by
          rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
        have hunion : Finset.univ.filter (fun t : Fin k => t.val < a) ∪
            Finset.univ.filter (fun t : Fin k => a ≤ t.val ∧ t.val < c) =
            Finset.univ.filter (fun t : Fin k => t.val < c) := by
          ext t; simp; omega
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · symm
          refine Finset.sum_nbij (fun j : Fin a => (⟨j.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
          · intro j₁ _ j₂ _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
          · intro t ht; exact ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro j _; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
        · symm
          refine Finset.sum_nbij (fun t : Fin (c - a) => (⟨a + t.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
          · intro t₁ _ t₂ _ heq; have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
          · intro t ht
            have hta := (Finset.mem_filter.mp ht).2
            exact ⟨⟨t.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro t _; dsimp only [alpha]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by ring
      · intro t _ hnot; exact hzero t (by by_contra hlt; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    linarith
  -- Both `vPerp'` and `vPerp` are orthogonal to every `B.row j` and `B'.row j` (`j < a`)!
  have horth_row' : ∀ (j : Fin a), ∑ col : Fin k, vPerp' col * ((B'.row ⟨j.val, by omega⟩)[col] : ℚ) = 0 := by
    intro j
    simp_rw [vPerp', Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    calc ∑ col : Fin k, alpha' t * ((Hex.GramSchmidt.Int.basis B').row ⟨a + t.val, by omega⟩)[col] *
            ((B'.row ⟨j.val, by omega⟩)[col] : ℚ)
        = alpha' t * ∑ col : Fin k, ((Hex.GramSchmidt.Int.basis B').row ⟨a + t.val, by omega⟩)[col] *
            ((B'.row ⟨j.val, by omega⟩)[col] : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
      _ = alpha' t * 0 := by rw [gso_orth_row B' ⟨a + t.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp; omega)]
      _ = 0 := mul_zero _
  have horth_row : ∀ (j : Fin a), ∑ col : Fin k, vPerp col * ((B.row ⟨j.val, by omega⟩)[col] : ℚ) = 0 := by
    intro j
    simp_rw [vPerp, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    calc ∑ col : Fin k, alpha t * ((Hex.GramSchmidt.Int.basis B).row ⟨a + t.val, by omega⟩)[col] *
            ((B.row ⟨j.val, by omega⟩)[col] : ℚ)
        = alpha t * ∑ col : Fin k, ((Hex.GramSchmidt.Int.basis B).row ⟨a + t.val, by omega⟩)[col] *
            ((B.row ⟨j.val, by omega⟩)[col] : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
      _ = alpha t * 0 := by rw [gso_orth_row B ⟨a + t.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp; omega)]
      _ = 0 := mul_zero _
  have horth_diff_B : ∀ j : Fin a, ∑ col : Fin k, (vPerp' col - vPerp col) * ((B.row ⟨j.val, by omega⟩)[col] : ℚ) = 0 := by
    intro j
    obtain ⟨c', hc'⟩ := (hpa (B.row ⟨j.val, by omega⟩)).mp (memPrefixSpan_row B (by omega) j)
    have h1 : ∑ col : Fin k, vPerp' col * ((B.row ⟨j.val, by omega⟩)[col] : ℚ) = 0 := by
      have hcast : ∀ col : Fin k, ((B.row ⟨j.val, by omega⟩)[col] : ℚ) =
          ∑ i : Fin a, (c' i : ℚ) * ((B'.row ⟨i.val, by omega⟩)[col] : ℚ) := fun col => by
        rw [hc' col]; push_cast; rfl
      simp_rw [hcast, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      calc ∑ col : Fin k, vPerp' col * ((c' i : ℚ) * ((B'.row ⟨i.val, by omega⟩)[col] : ℚ))
          = (c' i : ℚ) * ∑ col : Fin k, vPerp' col * ((B'.row ⟨i.val, by omega⟩)[col] : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
        _ = (c' i : ℚ) * 0 := by rw [horth_row' i]
        _ = 0 := mul_zero _
    calc ∑ col : Fin k, (vPerp' col - vPerp col) * ((B.row ⟨j.val, by omega⟩)[col] : ℚ)
        = (∑ col : Fin k, vPerp' col * ((B.row ⟨j.val, by omega⟩)[col] : ℚ)) -
          (∑ col : Fin k, vPerp col * ((B.row ⟨j.val, by omega⟩)[col] : ℚ)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun col _ => by ring
      _ = 0 - 0 := by rw [h1, horth_row j]
      _ = 0 := sub_self 0
  have horth_diff_B' : ∀ j : Fin a, ∑ col : Fin k, (vPerp' col - vPerp col) * ((B'.row ⟨j.val, by omega⟩)[col] : ℚ) = 0 := by
    intro j
    obtain ⟨c', hc'⟩ := (hpa (B'.row ⟨j.val, by omega⟩)).mpr (memPrefixSpan_row B' (by omega) j)
    have hcast : ∀ col : Fin k, ((B'.row ⟨j.val, by omega⟩)[col] : ℚ) =
        ∑ i : Fin a, (c' i : ℚ) * ((B.row ⟨i.val, by omega⟩)[col] : ℚ) := fun col => by
      rw [hc' col]; push_cast; rfl
    simp_rw [hcast, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    calc ∑ col : Fin k, (vPerp' col - vPerp col) * ((c' i : ℚ) * ((B.row ⟨i.val, by omega⟩)[col] : ℚ))
        = (c' i : ℚ) * ∑ col : Fin k, (vPerp' col - vPerp col) * ((B.row ⟨i.val, by omega⟩)[col] : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
      _ = (c' i : ℚ) * 0 := by rw [horth_diff_B i]
      _ = 0 := mul_zero _
  have horth_gso : ∀ (M : Hex.Matrix Int k k),
      (∀ i : Fin a, ∑ col : Fin k, (vPerp' col - vPerp col) * ((M.row ⟨i.val, by omega⟩)[col] : ℚ) = 0) →
      ∀ j : Fin a, ∑ col : Fin k, (vPerp' col - vPerp col) * ((Hex.GramSchmidt.Int.basis M).row ⟨j.val, by omega⟩)[col] = 0 := by
    intro M hM j
    simp_rw [basis_row_eq_gsoInv_mul_rows M ⟨j.val, by omega⟩, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s.val < a
    · calc ∑ col : Fin k, (vPerp' col - vPerp col) * (gsoInv M ⟨j.val, by omega⟩ s * ((M.row s)[col] : ℚ))
          = gsoInv M ⟨j.val, by omega⟩ s * ∑ col : Fin k, (vPerp' col - vPerp col) * ((M.row ⟨s.val, by omega⟩)[col] : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
        _ = gsoInv M ⟨j.val, by omega⟩ s * 0 := by rw [hM ⟨s.val, hs⟩]
        _ = 0 := mul_zero _
    · rw [gsoInv_upper M (by dsimp; omega)]
      refine Finset.sum_eq_zero fun col _ => by ring
  -- Now `∑ col, (vPerp' col - vPerp col)^2 = 0`!
  have hdiff_sq : ∑ col : Fin k, (vPerp' col - vPerp col) ^ 2 = 0 := by
    have hdiff_eq : ∀ col : Fin k, vPerp' col - vPerp col =
        (∑ j : Fin a, (w ⟨j.val, by omega⟩ : ℚ) * ((B.row ⟨j.val, by omega⟩)[col] : ℚ)) +
        (∑ j : Fin a, (∑ u : Fin (c - a), (z u : ℚ) * gsoCoeffMat B ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩)[col]) -
        (∑ j : Fin a, (∑ u : Fin (c - a), (z' u : ℚ) * gsoCoeffMat B' ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
          ((Hex.GramSchmidt.Int.basis B').row ⟨j.val, by omega⟩)[col]) := by
      intro col; linarith [hv'_decomp col, hv_decomp col]
    calc ∑ col : Fin k, (vPerp' col - vPerp col) ^ 2
        = ∑ col : Fin k, (vPerp' col - vPerp col) * (vPerp' col - vPerp col) := by
          refine Finset.sum_congr rfl fun col _ => sq _
      _ = (∑ col : Fin k, (vPerp' col - vPerp col) *
            (∑ j : Fin a, (w ⟨j.val, by omega⟩ : ℚ) * ((B.row ⟨j.val, by omega⟩)[col] : ℚ))) +
          (∑ col : Fin k, (vPerp' col - vPerp col) *
            (∑ j : Fin a, (∑ u : Fin (c - a), (z u : ℚ) * gsoCoeffMat B ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
              ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩)[col])) -
          (∑ col : Fin k, (vPerp' col - vPerp col) *
            (∑ j : Fin a, (∑ u : Fin (c - a), (z' u : ℚ) * gsoCoeffMat B' ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
              ((Hex.GramSchmidt.Int.basis B').row ⟨j.val, by omega⟩)[col])) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun col _ => by rw [hdiff_eq col]; ring
      _ = 0 + 0 - 0 := by
          congr 1; congr 1
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun j _ => ?_
            calc ∑ col : Fin k, (vPerp' col - vPerp col) * ((w ⟨j.val, by omega⟩ : ℚ) * ((B.row ⟨j.val, by omega⟩)[col] : ℚ))
                = (w ⟨j.val, by omega⟩ : ℚ) * ∑ col : Fin k, (vPerp' col - vPerp col) * ((B.row ⟨j.val, by omega⟩)[col] : ℚ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
              _ = 0 := by rw [horth_diff_B j, mul_zero]
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun j _ => ?_
            calc ∑ col : Fin k, (vPerp' col - vPerp col) *
                    ((∑ u : Fin (c - a), (z u : ℚ) * gsoCoeffMat B ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
                      ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩)[col])
                = (∑ u : Fin (c - a), (z u : ℚ) * gsoCoeffMat B ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
                    ∑ col : Fin k, (vPerp' col - vPerp col) * ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩)[col] := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
              _ = 0 := by rw [horth_gso B horth_diff_B j, mul_zero]
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun j _ => ?_
            calc ∑ col : Fin k, (vPerp' col - vPerp col) *
                    ((∑ u : Fin (c - a), (z' u : ℚ) * gsoCoeffMat B' ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
                      ((Hex.GramSchmidt.Int.basis B').row ⟨j.val, by omega⟩)[col])
                = (∑ u : Fin (c - a), (z' u : ℚ) * gsoCoeffMat B' ⟨a + u.val, by omega⟩ ⟨j.val, by omega⟩) *
                    ∑ col : Fin k, (vPerp' col - vPerp col) * ((Hex.GramSchmidt.Int.basis B').row ⟨j.val, by omega⟩)[col] := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
              _ = 0 := by rw [horth_gso B' horth_diff_B' j, mul_zero]
      _ = 0 := by ring
  have hvPerp_eq : ∀ col : Fin k, vPerp' col = vPerp col := by
    intro col
    have h0 : (vPerp' col - vPerp col) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hdiff_sq col (Finset.mem_univ col)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  -- Finally `∑ col, (vPerp col)^2 = projectedNormSq` by GSO orthogonality!
  have hnorm : ∀ (M : Hex.Matrix Int k k) (zc : Fin (c - a) → Int),
      (∑ col : Fin k, (∑ t : Fin (c - a),
        (∑ u : Fin (c - a), (zc u : ℚ) * gsoCoeffMat M ⟨a + u.val, by omega⟩ ⟨a + t.val, by omega⟩) *
        ((Hex.GramSchmidt.Int.basis M).row ⟨a + t.val, by omega⟩)[col]) ^ 2) =
      projectedNormSq M a c zc := by
    intro M zc
    unfold projectedNormSq
    rw [dite_eq_left ⟨hac, hc⟩]
    let coef : Fin (c - a) → ℚ := fun t =>
      ∑ u : Fin (c - a), (zc u : ℚ) * gsoCoeffMat M ⟨a + u.val, by omega⟩ ⟨a + t.val, by omega⟩
    calc ∑ col : Fin k, (∑ t : Fin (c - a), coef t * ((Hex.GramSchmidt.Int.basis M).row ⟨a + t.val, by omega⟩)[col]) ^ 2
        = ∑ col : Fin k, ∑ t₁ : Fin (c - a), ∑ t₂ : Fin (c - a),
            (coef t₁ * coef t₂) *
            (((Hex.GramSchmidt.Int.basis M).row ⟨a + t₁.val, by omega⟩)[col] *
             ((Hex.GramSchmidt.Int.basis M).row ⟨a + t₂.val, by omega⟩)[col]) := by
          refine Finset.sum_congr rfl fun col _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₂ _ => by ring
      _ = ∑ t₁ : Fin (c - a), ∑ t₂ : Fin (c - a), (coef t₁ * coef t₂) *
            ∑ col : Fin k, ((Hex.GramSchmidt.Int.basis M).row ⟨a + t₁.val, by omega⟩)[col] *
              ((Hex.GramSchmidt.Int.basis M).row ⟨a + t₂.val, by omega⟩)[col] := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₂ _ => by rw [← Finset.mul_sum]
      _ = ∑ t₁ : Fin (c - a), coef t₁ ^ 2 * ((Hex.GramSchmidt.Int.basis M).row ⟨a + t₁.val, by omega⟩).normSq := by
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.sum_eq_single t₁]
          · rw [_root_.Vector.normSq, dot_eq_sum_q, sq]
          · intro t₂ _ hne
            have horth := Hex.GramSchmidt.Int.basis_orthogonal M (a + t₁.val) (a + t₂.val) (by omega) (by omega)
              (fun h => hne (Fin.ext (by omega)))
            rw [dot_eq_sum_q] at horth; rw [horth, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ t₁))
      _ = _ := rfl
  have hnorm_eq : projectedNormSq B' a c z' = projectedNormSq B a c z := by
    rw [← hnorm B' z', ← hnorm B z]
    refine Finset.sum_congr rfl fun col _ => ?_
    have h1 := hvPerp_eq col
    dsimp only [vPerp', vPerp, alpha', alpha] at h1
    rw [h1]
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h0 : projectedNormSq B' a c z' = 0 := by
      rw [hnorm_eq, hz0]; unfold projectedNormSq; rw [dite_eq_left ⟨hac, hc⟩]; simp
    obtain ⟨u0, hu0⟩ : ∃ u : Fin (c - a), z' u ≠ 0 := by
      by_contra hall; push_neg at hall; exact hz' (funext hall)
    let S := Finset.univ.filter (fun t : Fin (c - a) => z' t ≠ 0)
    have hS : S.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hu0⟩⟩
    let uMax := S.max' hS
    have huMax_ne : z' uMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have huMax_hi : ∀ t : Fin (c - a), uMax < t → z' t = 0 := fun t ht => by
      by_contra htz
      exact not_lt_of_ge (Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htz⟩)) ht
    have hpos_term : 0 < ((z' uMax : ℚ) ^ 2) * ((Hex.GramSchmidt.Int.basis B').row ⟨a + uMax.val, by omega⟩).normSq :=
      mul_pos (sq_pos_of_ne_zero (by exact_mod_cast huMax_ne)) (gso_normSq_pos B' hind' ⟨a + uMax.val, by omega⟩)
    have hle_sum : ((z' uMax : ℚ) ^ 2) * ((Hex.GramSchmidt.Int.basis B').row ⟨a + uMax.val, by omega⟩).normSq ≤
        projectedNormSq B' a c z' := by
      rw [projectedNormSq_eq_upperTriangular B' a c hac hc]
      have htail : ∑ t ∈ Finset.Ioi uMax,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B') ⟨a + t.val, by omega⟩ ⟨a + uMax.val, by omega⟩ *
            (z' t : ℚ) = 0 :=
        Finset.sum_eq_zero fun t ht => by rw [huMax_hi t (Finset.mem_Ioi.mp ht), Int.cast_zero, mul_zero]
      have hsingle := Finset.single_le_sum
        (f := fun u : Fin (c - a) =>
          ((z' u : ℚ) + ∑ t ∈ Finset.Ioi u,
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B') ⟨a + t.val, by omega⟩ ⟨a + u.val, by omega⟩ *
              (z' t : ℚ)) ^ 2 * ((Hex.GramSchmidt.Int.basis B').row ⟨a + u.val, by omega⟩).normSq)
        (fun u _ => mul_nonneg (sq_nonneg _) (gso_normSq_pos B' hind' ⟨a + u.val, by omega⟩).le)
        (Finset.mem_univ uMax)
      rwa [htail, add_zero] at hsingle
    linarith
  exact ⟨z, hz_ne, hnorm_eq⟩

/-- **Primal Cleanliness Preservation + Exact `99/100` Barrier**:
if `PrimalClean99 B a c`, `PrefixSpanEq B B' a`, `PrefixSpanEq B B' c`, `D'[a] = D[a]`, and
`D'[a + 1] ≤ D[a + 1]`, then `PrimalClean99 B' a c` AND `99 * D[a + 1] ≤ 100 * D'[a + 1]`! -/
theorem primalClean99_of_prefixSpanEq {k : Nat}
    (B B' : Hex.Matrix Int k k) (hind : B.independent) (hind' : B'.independent)
    (a c : Nat) (hac : a < c) (hc : c ≤ k)
    (hclean : PrimalClean99 B a c)
    (hpa : PrefixSpanEq B B' a (by omega))
    (hpc : PrefixSpanEq B B' c hc)
    (hDa : Hex.GramSchmidt.Int.gramDet B' a (by omega) = Hex.GramSchmidt.Int.gramDet B a (by omega))
    (hDa1 : Hex.GramSchmidt.Int.gramDet B' (a + 1) (by omega) ≤ Hex.GramSchmidt.Int.gramDet B (a + 1) (by omega)) :
    PrimalClean99 B' a c ∧
    99 * Hex.GramSchmidt.Int.gramDet B (a + 1) (by omega) ≤
      100 * Hex.GramSchmidt.Int.gramDet B' (a + 1) (by omega) := by
  have hu0_eq : ∀ (M : Hex.Matrix Int k k) (hm : M.independent),
      projectedNormSq M a c (blockUnit0 a c) =
        (Hex.GramSchmidt.Int.gramDet M (a + 1) (by omega) : ℚ) /
        (Hex.GramSchmidt.Int.gramDet M a (by omega) : ℚ) := by
    intro M hm
    rw [projectedNormSq_eq_upperTriangular M a c hac hc]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (c - a))]
    · have htail : ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (c - a)),
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs M) ⟨a + t.val, by omega⟩ ⟨a + 0, by omega⟩ *
            (blockUnit0 a c t : ℚ) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hpos : (⟨0, by omega⟩ : Fin (c - a)) < t := Finset.mem_Ioi.mp ht
        simp [blockUnit0, show t.val ≠ 0 by exact Nat.ne_of_gt hpos]
      rw [htail, add_zero]
      simp only [blockUnit0, ite_true, Int.cast_one, one_pow, one_mul, Nat.add_zero]
      exact gso_normSq_eq_div_gramDet M hm ⟨a, by omega⟩
    · intro u _ hne
      have hne0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
      have htail : ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs M) ⟨a + t.val, by omega⟩ ⟨a + u.val, by omega⟩ *
            (blockUnit0 a c t : ℚ) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hgt : u < t := Finset.mem_Ioi.mp ht
        simp [blockUnit0, show t.val ≠ 0 by have : u.val < t.val := hgt; omega]
      rw [htail, add_zero]; simp [blockUnit0, hne0]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hDa_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind a (by omega)
  have hu0_le : projectedNormSq B' a c (blockUnit0 a c) ≤ projectedNormSq B a c (blockUnit0 a c) := by
    rw [hu0_eq B' hind', hu0_eq B hind, hDa]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hDa1) hDa_pos.le
  constructor
  · intro z' hz'
    obtain ⟨z, hz, heq⟩ := projectedNormSq_transfer_of_prefixSpanEq B B' hind' a c hac hc hpa hpc z' hz'
    rw [heq]
    have hcl := hclean z hz
    linarith
  · have hu0_ne : blockUnit0 a c ≠ 0 := by
      intro h; have := congrFun h ⟨0, by omega⟩; simp [blockUnit0] at this
    obtain ⟨z, hz, heq⟩ := projectedNormSq_transfer_of_prefixSpanEq B B' hind' a c hac hc hpa hpc (blockUnit0 a c) hu0_ne
    have hcl := hclean z hz
    rw [← heq, hu0_eq B' hind', hu0_eq B hind, hDa] at hcl
    have hmul : (99 : ℚ) * (Hex.GramSchmidt.Int.gramDet B (a + 1) (by omega) : ℚ) ≤
        100 * (Hex.GramSchmidt.Int.gramDet B' (a + 1) (by omega) : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_right hcl hDa_pos.le
      have hne0 : (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℚ) ≠ 0 := hDa_pos.ne'
      field_simp [hne0] at h1
      linarith
    exact_mod_cast hmul

/-- **Dual-Vector Preservation**: if `PrefixSpanEq B B' a` and `PrefixSpanEq B B' c`, then every
nonzero dual vector `z' : Fin (c - a) → Int` on `B'` has a nonzero counterpart `z : Fin (c - a) → Int`
on `B` with IDENTICAL `dualNormSq`! -/
theorem dualNormSq_transfer_of_prefixSpanEq {k : Nat}
    (B B' : Hex.Matrix Int k k) (hind : B.independent) (hind' : B'.independent)
    (a c : Nat) (hac : a < c) (hc : c ≤ k)
    (hpa : PrefixSpanEq B B' a (by omega))
    (hpc : PrefixSpanEq B B' c hc)
    (z' : Fin (c - a) → Int) (hz' : z' ≠ 0) :
    ∃ z : Fin (c - a) → Int, z ≠ 0 ∧ dualNormSq B' a c hc z' = dualNormSq B a c hc z := by
  let w : _root_.Vector ℚ k := dualVec B' a c hc z'
  have hw_dot_int : ∀ m : Fin c, ∃ val : Int,
      (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨m.val, by omega⟩)).dotProduct w = (val : ℚ) ∧
      (m.val < a → val = 0) := by
    intro m
    by_cases hma : m.val < a
    · obtain ⟨coef, hcoef⟩ := (hpa (B.row ⟨m.val, by omega⟩)).mp (memPrefixSpan_row B (by omega) ⟨m.val, hma⟩)
      refine ⟨0, ?_, fun _ => rfl⟩
      rw [dot_eq_sum_q]
      have hcast : ∀ col : Fin k, (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨m.val, by omega⟩))[col] =
          ∑ i : Fin a, (coef i : ℚ) * ((B'.row ⟨i.val, by omega⟩)[col] : ℚ) := fun col => by
        rw [show (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨m.val, by omega⟩))[col] =
            ((B.row ⟨m.val, by omega⟩)[col] : ℚ) from _root_.Vector.getElem_map _ col.isLt]
        rw [hcoef col]; push_cast; rfl
      simp_rw [hcast, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hd := row_dot_dualVec B' hind' a c hc z' ⟨i.val, by omega⟩ (by dsimp; omega)
      rw [dite_eq_right (by dsimp; omega), dot_eq_sum_q] at hd
      calc ∑ col : Fin k, (coef i : ℚ) * ((B'.row ⟨i.val, by omega⟩)[col] : ℚ) * w[col]
          = (coef i : ℚ) * ∑ col : Fin k, (_root_.Vector.map (fun x : Int => (x : ℚ)) (B'.row ⟨i.val, by omega⟩))[col] * w[col] := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => ?_
            rw [show (_root_.Vector.map (fun x : Int => (x : ℚ)) (B'.row ⟨i.val, by omega⟩))[col] =
                ((B'.row ⟨i.val, by omega⟩)[col] : ℚ) from _root_.Vector.getElem_map _ col.isLt]; ring
        _ = (coef i : ℚ) * 0 := by rw [hd]
        _ = 0 := mul_zero _
    · obtain ⟨coef, hcoef⟩ := (hpc (B.row ⟨m.val, by omega⟩)).mp (memPrefixSpan_row B hc m)
      let val : Int := ∑ i : Fin c, if h : a ≤ i.val then coef i * z' ⟨c - 1 - i.val, by omega⟩ else 0
      refine ⟨val, ?_, fun h => absurd h hma⟩
      rw [dot_eq_sum_q]
      have hcast : ∀ col : Fin k, (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨m.val, by omega⟩))[col] =
          ∑ i : Fin c, (coef i : ℚ) * ((B'.row ⟨i.val, by omega⟩)[col] : ℚ) := fun col => by
        rw [show (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨m.val, by omega⟩))[col] =
            ((B.row ⟨m.val, by omega⟩)[col] : ℚ) from _root_.Vector.getElem_map _ col.isLt]
        rw [hcoef col]; push_cast; rfl
      simp_rw [hcast, Finset.sum_mul]; rw [Finset.sum_comm]
      have hterm : ∀ i : Fin c,
          (∑ col : Fin k, (coef i : ℚ) * ((B'.row ⟨i.val, by omega⟩)[col] : ℚ) * w[col]) =
          if h : a ≤ i.val then (coef i : ℚ) * (z' ⟨c - 1 - i.val, by omega⟩ : ℚ) else 0 := by
        intro i
        have hd := row_dot_dualVec B' hind' a c hc z' ⟨i.val, by omega⟩ i.isLt
        rw [dot_eq_sum_q] at hd
        calc ∑ col : Fin k, (coef i : ℚ) * ((B'.row ⟨i.val, by omega⟩)[col] : ℚ) * w[col]
            = (coef i : ℚ) * ∑ col : Fin k, (_root_.Vector.map (fun x : Int => (x : ℚ)) (B'.row ⟨i.val, by omega⟩))[col] * w[col] := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => ?_
              rw [show (_root_.Vector.map (fun x : Int => (x : ℚ)) (B'.row ⟨i.val, by omega⟩))[col] =
                  ((B'.row ⟨i.val, by omega⟩)[col] : ℚ) from _root_.Vector.getElem_map _ col.isLt]; ring
          _ = (coef i : ℚ) * (if h : a ≤ i.val then (z' ⟨c - 1 - i.val, by omega⟩ : ℚ) else 0) := by rw [hd]
          _ = _ := by split_ifs <;> ring
      simp_rw [hterm]
      dsimp only [val]; push_cast
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  choose fDot hfDot hfZero using hw_dot_int
  let z : Fin (c - a) → Int := fun u => fDot ⟨c - 1 - u.val, by omega⟩
  let w0 : _root_.Vector ℚ k := dualVec B a c hc z
  -- `w` and `w0` both lie in `span_ℚ(B[0, c))` and have identical dot products with every `B.row m` (`m < c`)!
  have hdiff_orth : ∀ m : Fin c,
      ∑ col : Fin k, (w[col] - w0[col]) * ((B.row ⟨m.val, by omega⟩)[col] : ℚ) = 0 := by
    intro m
    have h1 := hfDot m
    have h2 := row_dot_dualVec B hind a c hc z ⟨m.val, by omega⟩ m.isLt
    rw [dot_eq_sum_q] at h1 h2
    have hcast : ∀ (vec : _root_.Vector ℚ k),
        (∑ col : Fin k, (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨m.val, by omega⟩))[col] * vec[col]) =
        ∑ col : Fin k, vec[col] * ((B.row ⟨m.val, by omega⟩)[col] : ℚ) := fun vec =>
      Finset.sum_congr rfl fun col _ => by
        rw [show (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨m.val, by omega⟩))[col] =
            ((B.row ⟨m.val, by omega⟩)[col] : ℚ) from _root_.Vector.getElem_map _ col.isLt]; ring
    rw [hcast] at h1 h2
    have heq : (fDot m : ℚ) = if h : a ≤ m.val then (z ⟨c - 1 - m.val, by omega⟩ : ℚ) else 0 := by
      by_cases hma : a ≤ m.val
      · rw [dite_eq_left hma]; dsimp only [z]
        congr 2; exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right hma, hfZero m (by omega), Int.cast_zero]
    calc ∑ col : Fin k, (w[col] - w0[col]) * ((B.row ⟨m.val, by omega⟩)[col] : ℚ)
        = (∑ col : Fin k, w[col] * ((B.row ⟨m.val, by omega⟩)[col] : ℚ)) -
          (∑ col : Fin k, w0[col] * ((B.row ⟨m.val, by omega⟩)[col] : ℚ)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun col _ => by ring
      _ = (fDot m : ℚ) - (if h : a ≤ m.val then (z ⟨c - 1 - m.val, by omega⟩ : ℚ) else 0) := by rw [h1, h2]
      _ = 0 := by rw [heq, sub_self]
  have hdiff_orth' : ∀ m : Fin c,
      ∑ col : Fin k, (w[col] - w0[col]) * ((B'.row ⟨m.val, by omega⟩)[col] : ℚ) = 0 := by
    intro m
    obtain ⟨coef, hcoef⟩ := (hpc (B'.row ⟨m.val, by omega⟩)).mpr (memPrefixSpan_row B' hc m)
    have hcast : ∀ col : Fin k, ((B'.row ⟨m.val, by omega⟩)[col] : ℚ) =
        ∑ i : Fin c, (coef i : ℚ) * ((B.row ⟨i.val, by omega⟩)[col] : ℚ) := fun col => by
      rw [hcoef col]; push_cast; rfl
    simp_rw [hcast, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    calc ∑ col : Fin k, (w[col] - w0[col]) * ((coef i : ℚ) * ((B.row ⟨i.val, by omega⟩)[col] : ℚ))
        = (coef i : ℚ) * ∑ col : Fin k, (w[col] - w0[col]) * ((B.row ⟨i.val, by omega⟩)[col] : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
      _ = 0 := by rw [hdiff_orth i, mul_zero]
  have hdiff_gso : ∀ (M : Hex.Matrix Int k k),
      (∀ i : Fin c, ∑ col : Fin k, (w[col] - w0[col]) * ((M.row ⟨i.val, by omega⟩)[col] : ℚ) = 0) →
      ∀ j : Fin c, ∑ col : Fin k, (w[col] - w0[col]) * ((Hex.GramSchmidt.Int.basis M).row ⟨j.val, by omega⟩)[col] = 0 := by
    intro M hM j
    simp_rw [basis_row_eq_gsoInv_mul_rows M ⟨j.val, by omega⟩, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s.val < c
    · calc ∑ col : Fin k, (w[col] - w0[col]) * (gsoInv M ⟨j.val, by omega⟩ s * ((M.row s)[col] : ℚ))
          = gsoInv M ⟨j.val, by omega⟩ s * ∑ col : Fin k, (w[col] - w0[col]) * ((M.row ⟨s.val, by omega⟩)[col] : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
        _ = 0 := by rw [hM ⟨s.val, hs⟩, mul_zero]
    · rw [gsoInv_upper M (by dsimp; omega)]
      refine Finset.sum_eq_zero fun col _ => by ring
  have hdiff_sq : ∑ col : Fin k, (w[col] - w0[col]) ^ 2 = 0 := by
    calc ∑ col : Fin k, (w[col] - w0[col]) ^ 2
        = (∑ col : Fin k, (w[col] - w0[col]) * w[col]) - (∑ col : Fin k, (w[col] - w0[col]) * w0[col]) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun col _ => by ring
      _ = 0 - 0 := by
          congr 1
          · have hw_col : ∀ col : Fin k, (w[col] - w0[col]) * w[col] =
                ∑ r : Fin (c - a), (w[col] - w0[col]) *
                  (((∑ t ∈ Finset.Ici r, gsoInv B' ⟨c - 1 - r.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z' t : ℚ)) /
                    ((Hex.GramSchmidt.Int.basis B').row ⟨c - 1 - r.val, by omega⟩).normSq) *
                    ((Hex.GramSchmidt.Int.basis B').row ⟨c - 1 - r.val, by omega⟩)[col]) := fun col => by
              rw [show w[col] = ∑ r : Fin (c - a),
                  (((∑ t ∈ Finset.Ici r, gsoInv B' ⟨c - 1 - r.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z' t : ℚ)) /
                    ((Hex.GramSchmidt.Int.basis B').row ⟨c - 1 - r.val, by omega⟩).normSq) *
                    ((Hex.GramSchmidt.Int.basis B').row ⟨c - 1 - r.val, by omega⟩)[col])
                  from _root_.Vector.getElem_ofFn col.isLt, Finset.mul_sum]
            simp_rw [hw_col]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun r _ => ?_
            calc ∑ col : Fin k, (w[col] - w0[col]) *
                    (((∑ t ∈ Finset.Ici r, gsoInv B' ⟨c - 1 - r.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z' t : ℚ)) /
                      ((Hex.GramSchmidt.Int.basis B').row ⟨c - 1 - r.val, by omega⟩).normSq) *
                      ((Hex.GramSchmidt.Int.basis B').row ⟨c - 1 - r.val, by omega⟩)[col])
                = ((∑ t ∈ Finset.Ici r, gsoInv B' ⟨c - 1 - r.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z' t : ℚ)) /
                      ((Hex.GramSchmidt.Int.basis B').row ⟨c - 1 - r.val, by omega⟩).normSq) *
                    ∑ col : Fin k, (w[col] - w0[col]) * ((Hex.GramSchmidt.Int.basis B').row ⟨c - 1 - r.val, by omega⟩)[col] := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
              _ = 0 := by rw [hdiff_gso B' hdiff_orth' ⟨c - 1 - r.val, by omega⟩, mul_zero]
          · have hw0_col : ∀ col : Fin k, (w[col] - w0[col]) * w0[col] =
                ∑ r : Fin (c - a), (w[col] - w0[col]) *
                  (((∑ t ∈ Finset.Ici r, gsoInv B ⟨c - 1 - r.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z t : ℚ)) /
                    ((Hex.GramSchmidt.Int.basis B).row ⟨c - 1 - r.val, by omega⟩).normSq) *
                    ((Hex.GramSchmidt.Int.basis B).row ⟨c - 1 - r.val, by omega⟩)[col]) := fun col => by
              rw [show w0[col] = ∑ r : Fin (c - a),
                  (((∑ t ∈ Finset.Ici r, gsoInv B ⟨c - 1 - r.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z t : ℚ)) /
                    ((Hex.GramSchmidt.Int.basis B).row ⟨c - 1 - r.val, by omega⟩).normSq) *
                    ((Hex.GramSchmidt.Int.basis B).row ⟨c - 1 - r.val, by omega⟩)[col])
                  from _root_.Vector.getElem_ofFn col.isLt, Finset.mul_sum]
            simp_rw [hw0_col]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun r _ => ?_
            calc ∑ col : Fin k, (w[col] - w0[col]) *
                    (((∑ t ∈ Finset.Ici r, gsoInv B ⟨c - 1 - r.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z t : ℚ)) /
                      ((Hex.GramSchmidt.Int.basis B).row ⟨c - 1 - r.val, by omega⟩).normSq) *
                      ((Hex.GramSchmidt.Int.basis B).row ⟨c - 1 - r.val, by omega⟩)[col])
                = ((∑ t ∈ Finset.Ici r, gsoInv B ⟨c - 1 - r.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z t : ℚ)) /
                      ((Hex.GramSchmidt.Int.basis B).row ⟨c - 1 - r.val, by omega⟩).normSq) *
                    ∑ col : Fin k, (w[col] - w0[col]) * ((Hex.GramSchmidt.Int.basis B).row ⟨c - 1 - r.val, by omega⟩)[col] := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
              _ = 0 := by rw [hdiff_gso B hdiff_orth ⟨c - 1 - r.val, by omega⟩, mul_zero]
      _ = 0 := sub_self 0
  have hw_eq : w = w0 := by
    apply _root_.Vector.ext; intro col hcol
    have h0 : (w[(⟨col, hcol⟩ : Fin k)] - w0[(⟨col, hcol⟩ : Fin k)]) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hdiff_sq ⟨col, hcol⟩ (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hnorm_eq : dualNormSq B' a c hc z' = dualNormSq B a c hc z := by
    rw [← dualVec_normSq_eq B' hind' a c hc z', ← dualVec_normSq_eq B hind a c hc z]
    exact congrArg _root_.Vector.normSq hw_eq
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h0 : dualNormSq B' a c hc z' = 0 := by
      rw [hnorm_eq, hz0]; unfold dualNormSq; simp
    -- On the other hand `z' ≠ 0` gives `dualNormSq B' a c hc z' > 0` (look at last nonzero coord of `z'`)!
    obtain ⟨u, hu⟩ : ∃ u : Fin (c - a), z' u ≠ 0 := by
      by_contra hall; push_neg at hall; exact hz' (funext hall)
    have hex_max : ∃ uMax : Fin (c - a), z' uMax ≠ 0 ∧ ∀ t : Fin (c - a), uMax < t → z' t = 0 := by
      let S := Finset.univ.filter (fun t : Fin (c - a) => z' t ≠ 0)
      have hne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
      let uMax := S.max' hne
      refine ⟨uMax, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, fun t ht => ?_⟩
      by_contra htz
      have hle := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htz⟩)
      exact not_lt_of_ge hle ht
    obtain ⟨uMax, huMax, hhi⟩ := hex_max
    have hterm_pos : 0 < (∑ t ∈ Finset.Ici uMax,
          gsoInv B' ⟨c - 1 - uMax.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z' t : ℚ)) ^ 2 *
          ((Hex.GramSchmidt.Int.gramDet B' (c - 1 - uMax.val) (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet B' (c - uMax.val) (by omega) : ℚ)) := by
      have hsum1 : (∑ t ∈ Finset.Ici uMax,
          gsoInv B' ⟨c - 1 - uMax.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z' t : ℚ)) = (z' uMax : ℚ) := by
        rw [Finset.sum_eq_single uMax]
        · rw [gsoInv_diag, one_mul]
        · intro t ht hne
          have hgt : uMax < t := lt_of_le_of_ne (Finset.mem_Ici.mp ht) (Ne.symm hne)
          rw [hhi t hgt, Int.cast_zero, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_Ici.mpr le_rfl))
      rw [hsum1]
      have hz_sq : (0 : ℚ) < (z' uMax : ℚ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast huMax)
      have hd1 : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B' (c - 1 - uMax.val) (by omega) : ℚ) := by
        exact_mod_cast gramDet_pos_all B' hind' (c - 1 - uMax.val) (by omega)
      have hd2 : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B' (c - uMax.val) (by omega) : ℚ) := by
        exact_mod_cast gramDet_pos_all B' hind' (c - uMax.val) (by omega)
      positivity
    have hle_sum : (∑ t ∈ Finset.Ici uMax,
          gsoInv B' ⟨c - 1 - uMax.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z' t : ℚ)) ^ 2 *
          ((Hex.GramSchmidt.Int.gramDet B' (c - 1 - uMax.val) (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet B' (c - uMax.val) (by omega) : ℚ)) ≤
        dualNormSq B' a c hc z' := by
      unfold dualNormSq
      refine Finset.single_le_sum
        (f := fun r : Fin (c - a) =>
          (∑ t ∈ Finset.Ici r,
            gsoInv B' ⟨c - 1 - r.val, by omega⟩ ⟨c - 1 - t.val, by omega⟩ * (z' t : ℚ)) ^ 2 *
          ((Hex.GramSchmidt.Int.gramDet B' (c - 1 - r.val) (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet B' (c - r.val) (by omega) : ℚ)))
        (fun r _ => ?_) (Finset.mem_univ uMax)
      have hd1 : (0 : ℚ) ≤ (Hex.GramSchmidt.Int.gramDet B' (c - 1 - r.val) (by omega) : ℚ) := Nat.cast_nonneg _
      have hd2 : (0 : ℚ) ≤ (Hex.GramSchmidt.Int.gramDet B' (c - r.val) (by omega) : ℚ) := Nat.cast_nonneg _
      positivity
    linarith
  exact ⟨z, hz_ne, hnorm_eq⟩

/-- **Dual Cleanliness Preservation + Exact `99/100` Barrier**:
if `DualClean99 B a c`, `PrefixSpanEq B B' a`, `PrefixSpanEq B B' c`, `D'[c] = D[c]`, and
`D'[c - 1] ≤ D[c - 1]`, then `DualClean99 B' a c` AND `99 * D[c - 1] ≤ 100 * D'[c - 1]`! -/
theorem dualClean99_of_prefixSpanEq {k : Nat}
    (B B' : Hex.Matrix Int k k) (hind : B.independent) (hind' : B'.independent)
    (a c : Nat) (hac : a < c) (hc : c ≤ k)
    (hclean : DualClean99 B a c hc)
    (hpa : PrefixSpanEq B B' a (by omega))
    (hpc : PrefixSpanEq B B' c hc)
    (hDc : Hex.GramSchmidt.Int.gramDet B' c hc = Hex.GramSchmidt.Int.gramDet B c hc)
    (hDc1 : Hex.GramSchmidt.Int.gramDet B' (c - 1) (by omega) ≤ Hex.GramSchmidt.Int.gramDet B (c - 1) (by omega)) :
    DualClean99 B' a c hc ∧
    99 * Hex.GramSchmidt.Int.gramDet B (c - 1) (by omega) ≤
      100 * Hex.GramSchmidt.Int.gramDet B' (c - 1) (by omega) := by
  have hprod_pos : ∀ (M : Hex.Matrix Int k k), M.independent →
      (0 : ℚ) < ∏ j ∈ Finset.Icc a c,
        if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet M j hj : ℚ) else 1 := by
    intro M hm
    refine Finset.prod_pos fun j _ => ?_
    split_ifs with hj
    · exact_mod_cast gramDet_pos_all M hm j hj
    · norm_num
  have hclean_rat : ∀ z : Fin (c - a) → Int, z ≠ 0 →
      (99 : ℚ) * dualNormSq B a c hc (dualUnit0 (c - a)) ≤ 100 * dualNormSq B a c hc z := by
    intro z hz
    have h1 : ((99 * dualClearedNorm B a c hc (dualUnit0 (c - a)) : Int) : ℚ) ≤
        ((100 * dualClearedNorm B a c hc z : Int) : ℚ) := by exact_mod_cast hclean z hz
    push_cast at h1
    rw [dualClearedNorm_eq_prod_mul_dualNormSq B hind a c hc,
        dualClearedNorm_eq_prod_mul_dualNormSq B hind a c hc] at h1
    have hp := hprod_pos B hind
    nlinarith
  have hDc_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B c hc : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind c hc
  have hu0_le : dualNormSq B' a c hc (dualUnit0 (c - a)) ≤ dualNormSq B a c hc (dualUnit0 (c - a)) := by
    rw [dualNormSq_unit0 B' a c hac hc, dualNormSq_unit0 B a c hac hc, hDc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hDc1) hDc_pos.le
  constructor
  · intro z' hz'
    obtain ⟨z, hz, heq⟩ := dualNormSq_transfer_of_prefixSpanEq B B' hind hind' a c hac hc hpa hpc z' hz'
    have hrat : (99 : ℚ) * dualNormSq B' a c hc (dualUnit0 (c - a)) ≤ 100 * dualNormSq B' a c hc z' := by
      rw [heq]; have := hclean_rat z hz; linarith
    have hp := hprod_pos B' hind'
    have hmul : (99 : ℚ) * ((∏ j ∈ Finset.Icc a c,
          if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B' j hj : ℚ) else 1) *
          dualNormSq B' a c hc (dualUnit0 (c - a))) ≤
        100 * ((∏ j ∈ Finset.Icc a c,
          if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B' j hj : ℚ) else 1) *
          dualNormSq B' a c hc z') := by nlinarith
    rw [← dualClearedNorm_eq_prod_mul_dualNormSq B' hind' a c hc,
        ← dualClearedNorm_eq_prod_mul_dualNormSq B' hind' a c hc] at hmul
    exact_mod_cast hmul
  · have hu0_ne : dualUnit0 (c - a) ≠ 0 := by
      intro h; have := congrFun h ⟨0, by omega⟩; simp [dualUnit0] at this
    obtain ⟨z, hz, heq⟩ := dualNormSq_transfer_of_prefixSpanEq B B' hind hind' a c hac hc hpa hpc (dualUnit0 (c - a)) hu0_ne
    have hrat := hclean_rat z hz
    rw [← heq, dualNormSq_unit0 B' a c hac hc, dualNormSq_unit0 B a c hac hc, hDc] at hrat
    have hmul : (99 : ℚ) * (Hex.GramSchmidt.Int.gramDet B (c - 1) (by omega) : ℚ) ≤
        100 * (Hex.GramSchmidt.Int.gramDet B' (c - 1) (by omega) : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_right hrat hDc_pos.le
      have hne0 : (Hex.GramSchmidt.Int.gramDet B c hc : ℚ) ≠ 0 := hDc_pos.ne'
      field_simp [hne0] at h1
      linarith
    exact_mod_cast hmul

/-! ## Section 3: Trim-Extension Cleanliness (`PrimalClean99` & `DualClean99`) -/

/-- Extend `PrimalClean99 B base trimEnd` to `PrimalClean99 B base stop` using the right-trim
determinant inequalities `∀ j ∈ [trimEnd, stop), D[j] * D[base + 1] < D[j + 1] * D[base]`
(i.e. `‖b*_base‖² < ‖b*_j‖²`). -/
theorem primalClean99_extend_of_trim {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (base trimEnd stop : Nat) (hbt : base < trimEnd) (hts : trimEnd ≤ stop) (hstop : stop ≤ k)
    (hclean : PrimalClean99 B base trimEnd)
    (htrim : ∀ j, (hj1 : trimEnd ≤ j) → (hj2 : j < stop) →
      Hex.GramSchmidt.Int.gramDet B j (by omega) * Hex.GramSchmidt.Int.gramDet B (base + 1) (by omega) <
      Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) * Hex.GramSchmidt.Int.gramDet B base (by omega)) :
    PrimalClean99 B base stop := by
  intro z hz
  have hu0_eq : projectedNormSq B base stop (blockUnit0 base stop) =
      projectedNormSq B base trimEnd (blockUnit0 base trimEnd) := by
    rw [projectedNormSq_eq_upperTriangular B base stop (by omega) hstop,
        projectedNormSq_eq_upperTriangular B base trimEnd hbt (by omega)]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (stop - base)),
        Finset.sum_eq_single (⟨0, by omega⟩ : Fin (trimEnd - base))]
    · have ht1 : ∀ (hi : Nat) (hhi : base < hi) (hhik : hi ≤ k),
          ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (hi - base)),
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨base + t.val, by omega⟩ ⟨base + 0, by omega⟩ *
              (blockUnit0 base hi t : ℚ) = 0 := fun hi _ _ =>
        Finset.sum_eq_zero fun t ht => by
          have hpos : (⟨0, by omega⟩ : Fin (hi - base)) < t := Finset.mem_Ioi.mp ht
          simp [blockUnit0, show t.val ≠ 0 by exact Nat.ne_of_gt hpos]
      rw [ht1 stop (by omega) hstop, ht1 trimEnd hbt (by omega)]; simp [blockUnit0]
    · intro u _ hne
      have hne0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
      have ht : ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨base + t.val, by omega⟩ ⟨base + u.val, by omega⟩ *
            (blockUnit0 base trimEnd t : ℚ) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have hgt : u < t := Finset.mem_Ioi.mp ht
          simp [blockUnit0, show t.val ≠ 0 by have : u.val < t.val := hgt; omega]
      rw [ht, add_zero]; simp [blockUnit0, hne0]
    · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro u _ hne
      have hne0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
      have ht : ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨base + t.val, by omega⟩ ⟨base + u.val, by omega⟩ *
            (blockUnit0 base stop t : ℚ) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have hgt : u < t := Finset.mem_Ioi.mp ht
          simp [blockUnit0, show t.val ≠ 0 by have : u.val < t.val := hgt; omega]
      rw [ht, add_zero]; simp [blockUnit0, hne0]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  -- Find maximum nonzero index `uMax` of `z`
  obtain ⟨u0, hu0⟩ : ∃ u : Fin (stop - base), z u ≠ 0 := by
    by_contra hall; push_neg at hall; exact hz (funext hall)
  let S := Finset.univ.filter (fun t : Fin (stop - base) => z t ≠ 0)
  have hS : S.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hu0⟩⟩
  let uMax := S.max' hS
  have huMax_ne : z uMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have huMax_hi : ∀ t : Fin (stop - base), uMax < t → z t = 0 := fun t ht => by
    by_contra htz
    exact not_lt_of_ge (Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htz⟩)) ht
  by_cases hlt : uMax.val < trimEnd - base
  · -- Supported inside `[base, trimEnd)`!
    let zSub : Fin (trimEnd - base) → Int := fun u => z ⟨u.val, by omega⟩
    have hzSub_ne : zSub ≠ 0 := by
      intro h0
      exact huMax_ne (congrFun h0 ⟨uMax.val, hlt⟩)
    have hnorm_eq : projectedNormSq B base stop z = projectedNormSq B base trimEnd zSub := by
      rw [projectedNormSq_eq_upperTriangular B base stop (by omega) hstop,
          projectedNormSq_eq_upperTriangular B base trimEnd hbt (by omega)]
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun u : Fin (stop - base) => u.val < trimEnd - base)) (Finset.subset_univ _)]
      · symm
        refine Finset.sum_nbij (fun u : Fin (trimEnd - base) => (⟨u.val, by omega⟩ : Fin (stop - base))) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩
        · intro u₁ _ u₂ _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
        · intro u hu; exact ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro u _
          congr 1; congr 1; congr 1
          rw [← Finset.sum_subset (s₁ := (Finset.Ioi (⟨u.val, by omega⟩ : Fin (stop - base))).filter (fun t : Fin (stop - base) => t.val < trimEnd - base)) (Finset.filter_subset _ _)]
          · refine Finset.sum_nbij (fun t : Fin (trimEnd - base) => (⟨t.val, by omega⟩ : Fin (stop - base))) ?_ ?_ ?_ ?_
            · intro t ht
              have h1 : u < t := Finset.mem_Ioi.mp ht
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr (show u.val < t.val from h1), t.isLt⟩
            · intro t₁ _ t₂ _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
            · intro t ht
              have h1 : (⟨u.val, by omega⟩ : Fin (stop - base)) < t := Finset.mem_Ioi.mp (Finset.mem_filter.mp ht).1
              exact ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_Ioi.mpr (show u.val < t.val from h1), Fin.ext rfl⟩
            · intro _ _; rfl
          · intro t _ hnot
            have hge : trimEnd - base ≤ t.val := by
              by_contra h1; exact hnot (Finset.mem_filter.mpr ⟨by assumption, by omega⟩)
            rw [huMax_hi t (show uMax.val < t.val by omega), Int.cast_zero, mul_zero]
      · intro u _ hnot
        have hge : trimEnd - base ≤ u.val := by
          by_contra h1; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hzu : z u = 0 := huMax_hi u (show uMax.val < u.val by omega)
        have htail : ∑ t ∈ Finset.Ioi u,
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨base + t.val, by omega⟩ ⟨base + u.val, by omega⟩ *
              (z t : ℚ) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have hgt : u < t := Finset.mem_Ioi.mp ht
            have hgt' : u.val < t.val := hgt
            rw [huMax_hi t (show uMax.val < t.val by omega), Int.cast_zero, mul_zero]
        rw [hzu, htail]; simp
    rw [hu0_eq, hnorm_eq]; exact hclean zSub hzSub_ne
  · -- Leading nonzero term `j = base + uMax ≥ trimEnd` alone beats `‖b*_base‖²`!
    have hj_ge : trimEnd ≤ base + uMax.val := by omega
    have hj_lt : base + uMax.val < stop := by omega
    have htr := htrim (base + uMax.val) hj_ge hj_lt
    have hterm_le : ((z uMax : ℚ) ^ 2) * ((Hex.GramSchmidt.Int.basis B).row ⟨base + uMax.val, by omega⟩).normSq ≤
        projectedNormSq B base stop z := by
      rw [projectedNormSq_eq_upperTriangular B base stop (by omega) hstop]
      have htail : ∑ t ∈ Finset.Ioi uMax,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨base + t.val, by omega⟩ ⟨base + uMax.val, by omega⟩ *
            (z t : ℚ) = 0 :=
        Finset.sum_eq_zero fun t ht => by rw [huMax_hi t (Finset.mem_Ioi.mp ht), Int.cast_zero, mul_zero]
      have hsingle := Finset.single_le_sum
        (f := fun u : Fin (stop - base) =>
          ((z u : ℚ) + ∑ t ∈ Finset.Ioi u,
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨base + t.val, by omega⟩ ⟨base + u.val, by omega⟩ *
              (z t : ℚ)) ^ 2 * ((Hex.GramSchmidt.Int.basis B).row ⟨base + u.val, by omega⟩).normSq)
        (fun u _ => mul_nonneg (sq_nonneg _) (gso_normSq_pos B hind ⟨base + u.val, by omega⟩).le)
        (Finset.mem_univ uMax)
      rwa [htail, add_zero] at hsingle
    have hz_ge1 : (1 : ℚ) ≤ (z uMax : ℚ) ^ 2 := by
      have hna : 1 ≤ (z uMax).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr huMax_ne)
      have hsq : (1 : Int) ≤ ((z uMax).natAbs : Int) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hna 2
      rw [Int.natAbs_sq] at hsq
      exact_mod_cast hsq
    have hnorm_lt : ((Hex.GramSchmidt.Int.basis B).row ⟨base, by omega⟩).normSq <
        ((Hex.GramSchmidt.Int.basis B).row ⟨base + uMax.val, by omega⟩).normSq := by
      rw [gso_normSq_eq_div_gramDet B hind ⟨base, by omega⟩,
          gso_normSq_eq_div_gramDet B hind ⟨base + uMax.val, by omega⟩]
      have hdb : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B base (by omega) : ℚ) := by
        exact_mod_cast gramDet_pos_all B hind base (by omega)
      have hdj : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B (base + uMax.val) (by omega) : ℚ) := by
        exact_mod_cast gramDet_pos_all B hind (base + uMax.val) (by omega)
      rw [div_lt_div_iff₀ hdb hdj]
      have htrQ : ((Hex.GramSchmidt.Int.gramDet B (base + uMax.val) (by omega) : ℚ) *
          (Hex.GramSchmidt.Int.gramDet B (base + 1) (by omega) : ℚ)) <
          ((Hex.GramSchmidt.Int.gramDet B (base + uMax.val + 1) (by omega) : ℚ) *
          (Hex.GramSchmidt.Int.gramDet B base (by omega) : ℚ)) := by exact_mod_cast htr
      linarith
    have hu0_val : projectedNormSq B base stop (blockUnit0 base stop) =
        ((Hex.GramSchmidt.Int.basis B).row ⟨base, by omega⟩).normSq := by
      rw [projectedNormSq_eq_upperTriangular B base stop (by omega) hstop,
          Finset.sum_eq_single (⟨0, by omega⟩ : Fin (stop - base))]
      · have htail : ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - base)),
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨base + t.val, by omega⟩ ⟨base + 0, by omega⟩ *
              (blockUnit0 base stop t : ℚ) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have hpos : (⟨0, by omega⟩ : Fin (stop - base)) < t := Finset.mem_Ioi.mp ht
            simp [blockUnit0, show t.val ≠ 0 by exact Nat.ne_of_gt hpos]
        rw [htail, add_zero]; simp [blockUnit0]
      · intro u _ hne
        have hne0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
        have ht : ∑ t ∈ Finset.Ioi u,
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨base + t.val, by omega⟩ ⟨base + u.val, by omega⟩ *
              (blockUnit0 base stop t : ℚ) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have hgt : u < t := Finset.mem_Ioi.mp ht
            simp [blockUnit0, show t.val ≠ 0 by have : u.val < t.val := hgt; omega]
        rw [ht, add_zero]; simp [blockUnit0, hne0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hpos_j := gso_normSq_pos B hind ⟨base + uMax.val, by omega⟩
    rw [hu0_val]
    nlinarith

/-- Extend `DualClean99 B trimEnd stop` to `DualClean99 B base stop` using the left-trim
determinant inequalities `∀ j ∈ [base, trimEnd), D[stop - 1] * D[j + 1] < D[stop] * D[j]`
(i.e. `1 / ‖b*_{stop - 1}‖² < 1 / ‖b*_j‖²`). -/
theorem dualClean99_extend_of_trim {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (base trimEnd stop : Nat) (hbt : base ≤ trimEnd) (hts : trimEnd < stop) (hstop : stop ≤ k)
    (hclean : DualClean99 B trimEnd stop hstop)
    (htrim : ∀ j, (hj1 : base ≤ j) → (hj2 : j < trimEnd) →
      Hex.GramSchmidt.Int.gramDet B (stop - 1) (by omega) * Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) <
      Hex.GramSchmidt.Int.gramDet B stop hstop * Hex.GramSchmidt.Int.gramDet B j (by omega)) :
    DualClean99 B base stop hstop := by
  have hprod_pos : ∀ (lo : Nat), lo ≤ stop →
      (0 : ℚ) < ∏ j ∈ Finset.Icc lo stop,
        if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B j hj : ℚ) else 1 := fun lo _ =>
    Finset.prod_pos fun j _ => by
      split_ifs with hj
      · exact_mod_cast gramDet_pos_all B hind j hj
      · norm_num
  have hclean_rat : ∀ z : Fin (stop - trimEnd) → Int, z ≠ 0 →
      (99 : ℚ) * dualNormSq B trimEnd stop hstop (dualUnit0 (stop - trimEnd)) ≤
        100 * dualNormSq B trimEnd stop hstop z := by
    intro z hz
    have h1 : ((99 * dualClearedNorm B trimEnd stop hstop (dualUnit0 (stop - trimEnd)) : Int) : ℚ) ≤
        ((100 * dualClearedNorm B trimEnd stop hstop z : Int) : ℚ) := by exact_mod_cast hclean z hz
    push_cast at h1
    rw [dualClearedNorm_eq_prod_mul_dualNormSq B hind trimEnd stop hstop,
        dualClearedNorm_eq_prod_mul_dualNormSq B hind trimEnd stop hstop] at h1
    have hp := hprod_pos trimEnd (by omega)
    nlinarith
  intro z hz
  have hgoal_rat : (99 : ℚ) * dualNormSq B base stop hstop (dualUnit0 (stop - base)) ≤
      100 * dualNormSq B base stop hstop z := by
    obtain ⟨u0, hu0⟩ : ∃ u : Fin (stop - base), z u ≠ 0 := by
      by_contra hall; push_neg at hall; exact hz (funext hall)
    let S := Finset.univ.filter (fun t : Fin (stop - base) => z t ≠ 0)
    have hS : S.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hu0⟩⟩
    let uMax := S.max' hS
    have huMax_ne : z uMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have huMax_hi : ∀ t : Fin (stop - base), uMax < t → z t = 0 := fun t ht => by
      by_contra htz
      exact not_lt_of_ge (Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htz⟩)) ht
    by_cases hlt : uMax.val < stop - trimEnd
    · let zSub : Fin (stop - trimEnd) → Int := fun u => z ⟨u.val, by omega⟩
      have hzSub_ne : zSub ≠ 0 := by
        intro h0; exact huMax_ne (congrFun h0 ⟨uMax.val, hlt⟩)
      have hnorm_eq : dualNormSq B base stop hstop z = dualNormSq B trimEnd stop hstop zSub := by
        unfold dualNormSq
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun r : Fin (stop - base) => r.val < stop - trimEnd)) (Finset.subset_univ _)]
        · symm
          refine Finset.sum_nbij (fun r : Fin (stop - trimEnd) => (⟨r.val, by omega⟩ : Fin (stop - base))) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩
          · intro r₁ _ r₂ _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
          · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro r _
            congr 1; congr 1
            rw [← Finset.sum_subset (s₁ := (Finset.Ici (⟨r.val, by omega⟩ : Fin (stop - base))).filter (fun t : Fin (stop - base) => t.val < stop - trimEnd)) (Finset.filter_subset _ _)]
            · refine Finset.sum_nbij (fun t : Fin (stop - trimEnd) => (⟨t.val, by omega⟩ : Fin (stop - base))) ?_ ?_ ?_ ?_
              · intro t ht
                have h1 : r ≤ t := Finset.mem_Ici.mp ht
                exact Finset.mem_filter.mpr ⟨Finset.mem_Ici.mpr (show r.val ≤ t.val from h1), t.isLt⟩
              · intro t₁ _ t₂ _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
              · intro t ht
                have h1 : (⟨r.val, by omega⟩ : Fin (stop - base)) ≤ t := Finset.mem_Ici.mp (Finset.mem_filter.mp ht).1
                exact ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_Ici.mpr (show r.val ≤ t.val from h1), Fin.ext rfl⟩
              · intro _ _; rfl
            · intro t _ hnot
              have hge : stop - trimEnd ≤ t.val := by
                by_contra h1; exact hnot (Finset.mem_filter.mpr ⟨by assumption, by omega⟩)
              rw [huMax_hi t (show uMax.val < t.val by omega), Int.cast_zero, mul_zero]
        · intro r _ hnot
          have hge : stop - trimEnd ≤ r.val := by
            by_contra h1; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          have hzero : ∑ t ∈ Finset.Ici r,
              gsoInv B ⟨stop - 1 - r.val, by omega⟩ ⟨stop - 1 - t.val, by omega⟩ * (z t : ℚ) = 0 :=
            Finset.sum_eq_zero fun t ht => by
              have hle : r ≤ t := Finset.mem_Ici.mp ht
              have hle' : r.val ≤ t.val := hle
              rw [huMax_hi t (show uMax.val < t.val by omega), Int.cast_zero, mul_zero]
          rw [hzero]; simp
      rw [dualNormSq_unit0 B base stop (by omega) hstop, hnorm_eq]
      have h1 := hclean_rat zSub hzSub_ne
      rwa [dualNormSq_unit0 B trimEnd stop hts hstop] at h1
    · -- Leading nonzero term `j = stop - 1 - uMax < trimEnd` alone beats `1 / ‖b*_{stop - 1}‖²`!
      let j := stop - 1 - uMax.val
      have hj_ge : base ≤ j := by dsimp [j]; omega
      have hj_lt : j < trimEnd := by dsimp [j]; omega
      have htr := htrim j hj_ge hj_lt
      have hsum1 : (∑ t ∈ Finset.Ici uMax,
          gsoInv B ⟨stop - 1 - uMax.val, by omega⟩ ⟨stop - 1 - t.val, by omega⟩ * (z t : ℚ)) = (z uMax : ℚ) := by
        rw [Finset.sum_eq_single uMax]
        · rw [gsoInv_diag, one_mul]
        · intro t ht hne
          have hgt : uMax < t := lt_of_le_of_ne (Finset.mem_Ici.mp ht) (Ne.symm hne)
          rw [huMax_hi t hgt, Int.cast_zero, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_Ici.mpr le_rfl))
      have hterm_le : (z uMax : ℚ) ^ 2 *
          ((Hex.GramSchmidt.Int.gramDet B j (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℚ)) ≤ dualNormSq B base stop hstop z := by
        unfold dualNormSq
        have hsingle := Finset.single_le_sum
          (f := fun r : Fin (stop - base) =>
            (∑ t ∈ Finset.Ici r,
              gsoInv B ⟨stop - 1 - r.val, by omega⟩ ⟨stop - 1 - t.val, by omega⟩ * (z t : ℚ)) ^ 2 *
            ((Hex.GramSchmidt.Int.gramDet B (stop - 1 - r.val) (by omega) : ℚ) /
              (Hex.GramSchmidt.Int.gramDet B (stop - r.val) (by omega) : ℚ)))
          (fun r _ => by
            have hd1 : (0 : ℚ) ≤ (Hex.GramSchmidt.Int.gramDet B (stop - 1 - r.val) (by omega) : ℚ) := Nat.cast_nonneg _
            have hd2 : (0 : ℚ) ≤ (Hex.GramSchmidt.Int.gramDet B (stop - r.val) (by omega) : ℚ) := Nat.cast_nonneg _
            positivity)
          (Finset.mem_univ uMax)
        rw [hsum1] at hsingle
        have hidx1 : stop - 1 - uMax.val = j := rfl
        have hidx2 : stop - uMax.val = j + 1 := by dsimp [j]; omega
        have heq_d2 : Hex.GramSchmidt.Int.gramDet B (stop - uMax.val) (by omega) =
            Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) :=
          Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ hidx2
        rwa [heq_d2] at hsingle
      have hz_ge1 : (1 : ℚ) ≤ (z uMax : ℚ) ^ 2 := by
        have hna : 1 ≤ (z uMax).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr huMax_ne)
        have hsq : (1 : Int) ≤ ((z uMax).natAbs : Int) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hna 2
        rw [Int.natAbs_sq] at hsq
        exact_mod_cast hsq
      have hds : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B stop hstop : ℚ) := by
        exact_mod_cast gramDet_pos_all B hind stop hstop
      have hdj1 : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℚ) := by
        exact_mod_cast gramDet_pos_all B hind (j + 1) (by omega)
      have hdj : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B j (by omega) : ℚ) := by
        exact_mod_cast gramDet_pos_all B hind j (by omega)
      have hratio_lt : (Hex.GramSchmidt.Int.gramDet B (stop - 1) (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet B stop hstop : ℚ) <
          (Hex.GramSchmidt.Int.gramDet B j (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℚ) := by
        rw [div_lt_div_iff₀ hds hdj1]
        have htrQ : (Hex.GramSchmidt.Int.gramDet B (stop - 1) (by omega) : ℚ) *
            (Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℚ) <
            (Hex.GramSchmidt.Int.gramDet B stop hstop : ℚ) *
            (Hex.GramSchmidt.Int.gramDet B j (by omega) : ℚ) := by exact_mod_cast htr
        linarith
      rw [dualNormSq_unit0 B base stop (by omega) hstop]
      have hfrac_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B j (by omega) : ℚ) /
          (Hex.GramSchmidt.Int.gramDet B (j + 1) (by omega) : ℚ) := div_pos hdj hdj1
      nlinarith
  have hp := hprod_pos base (by omega)
  have hmul : (99 : ℚ) * ((∏ j ∈ Finset.Icc base stop,
        if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B j hj : ℚ) else 1) *
        dualNormSq B base stop hstop (dualUnit0 (stop - base))) ≤
      100 * ((∏ j ∈ Finset.Icc base stop,
        if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B j hj : ℚ) else 1) *
        dualNormSq B base stop hstop z) := by nlinarith
  rw [← dualClearedNorm_eq_prod_mul_dualNormSq B hind base stop hstop,
      ← dualClearedNorm_eq_prod_mul_dualNormSq B hind base stop hstop] at hmul
  exact_mod_cast hmul

/-! ## Section 4: Half-Exponent Post-Insertion `EntryBound` (`< 2 ^ 544`, ALL `k ≤ 1024`, `s ≤ 96`) -/

private theorem halfExp_dim1024_arith :
    3 * 50 ^ 1023 * 1024 * (2 ^ 272) ^ 2 < 43 ^ 1023 * 2 ^ 780 := by
  decide

private theorem entryBits_le_272 {p : Nat} (hp : p ≤ 1024) :
    riscvDimensionEntryBits p ≤ 272 := by
  unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS
  have hq : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ 256 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr (by change p ≤ 256 * 4; omega)
  omega

/-- **Uniform Half-Exponent LLL Row-Norm Bound (`k ≤ 1024`)**:
every `(99/100)`-LLL-reduced lattice basis for ANY dimension `k ≤ p ≤ 1024` has
`bkzRowNorm B i < 2 ^ 780` and every entry `natAbs < 2 ^ 390`! -/
theorem halfExp_rowNorm_lt_pow780 {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 1024)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (B : Hex.Matrix Int k k)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) :
    (∀ i : Fin k, bkzRowNorm B i < (2 : Int) ^ 780) ∧
    (∀ i c : Fin k, ((B.row i)[c]).natAbs < 2 ^ 390) := by
  have hind0 := bkzFromBasis_independent basis hinput.1
  have hbits : riscvDimensionEntryBits p ≤ 272 := entryBits_le_272 hp
  have hA₀ : ∀ r : Fin k, bkzRowNorm (bkzFromBasis basis) r ≤ (1024 : Int) * ((2 : Int) ^ 272) ^ 2 := by
    intro r
    have h1 := inputBasis_rowNorm_le basis hinput r
    have h2 : (k : Int) ≤ 1024 := by exact_mod_cast (show k ≤ 1024 by omega)
    have h3 : ((2 : Int) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : Int) ^ 272) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hbits) 2
    calc bkzRowNorm (bkzFromBasis basis) r
        ≤ (k : Int) * ((2 : Int) ^ riscvDimensionEntryBits p) ^ 2 := h1
      _ ≤ 1024 * ((2 : Int) ^ 272) ^ 2 :=
          mul_le_mul h2 h3 (sq_nonneg _) (by norm_num)
  have hrow : ∀ i : Fin k, bkzRowNorm B i < (2 : Int) ^ 780 := by
    intro i
    have hmul := lll_reduced_rowNorm_half_exp_mul_le_99_100
      (bkzFromBasis basis) B hind0 hlattice _ hA₀ hred i
    have hk_le : k - 1 ≤ 1023 := by omega
    -- Multiply by `43^(1023 - (k-1)) * 50^(1023 - (k-1))`? Even simpler: `(50/43)^(k-1) ≤ (50/43)^1023`!
    have hpow_le : (50 : Int) ^ (k - 1) * (43 : Int) ^ 1023 ≤ (50 : Int) ^ 1023 * (43 : Int) ^ (k - 1) := by
      have hsplit : 1023 = (k - 1) + (1023 - (k - 1)) := by omega
      conv_lhs => rw [hsplit, pow_add]
      conv_rhs => rw [hsplit, pow_add]
      have h1 : (43 : Int) ^ (1023 - (k - 1)) ≤ (50 : Int) ^ (1023 - (k - 1)) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hnn : (0 : Int) ≤ (50 : Int) ^ (k - 1) * (43 : Int) ^ (k - 1) := by positivity
      calc (50 : Int) ^ (k - 1) * ((43 : Int) ^ (k - 1) * (43 : Int) ^ (1023 - (k - 1)))
          = ((50 : Int) ^ (k - 1) * (43 : Int) ^ (k - 1)) * (43 : Int) ^ (1023 - (k - 1)) := by ring
        _ ≤ ((50 : Int) ^ (k - 1) * (43 : Int) ^ (k - 1)) * (50 : Int) ^ (1023 - (k - 1)) :=
            mul_le_mul_of_nonneg_left h1 hnn
        _ = (50 : Int) ^ (k - 1) * (50 : Int) ^ (1023 - (k - 1)) * (43 : Int) ^ (k - 1) := by ring
    have h43_pos : (0 : Int) < (43 : Int) ^ (k - 1) := by positivity
    have h43_1023 : (0 : Int) < (43 : Int) ^ 1023 := by positivity
    have harith : (3 : Int) * (50 : Int) ^ 1023 * ((1024 : Int) * ((2 : Int) ^ 272) ^ 2) <
        (43 : Int) ^ 1023 * (2 : Int) ^ 780 := by
      have hnat := halfExp_dim1024_arith
      have hcast : ((3 * 50 ^ 1023 * 1024 * (2 ^ 272) ^ 2 : Nat) : Int) <
          ((43 ^ 1023 * 2 ^ 780 : Nat) : Int) := by exact_mod_cast hnat
      push_cast at hcast
      rw [← mul_assoc]; exact hcast
    have hstep : bkzRowNorm B i * (43 : Int) ^ (k - 1) * (43 : Int) ^ 1023 <
        (2 : Int) ^ 780 * (43 : Int) ^ (k - 1) * (43 : Int) ^ 1023 := by
      calc bkzRowNorm B i * (43 : Int) ^ (k - 1) * (43 : Int) ^ 1023
          ≤ (3 * (50 : Int) ^ (k - 1) * ((1024 : Int) * ((2 : Int) ^ 272) ^ 2)) * (43 : Int) ^ 1023 :=
            mul_le_mul_of_nonneg_right hmul h43_1023.le
        _ = (3 * ((1024 : Int) * ((2 : Int) ^ 272) ^ 2)) * ((50 : Int) ^ (k - 1) * (43 : Int) ^ 1023) := by ring
        _ ≤ (3 * ((1024 : Int) * ((2 : Int) ^ 272) ^ 2)) * ((50 : Int) ^ 1023 * (43 : Int) ^ (k - 1)) := by
            have hnn : (0 : Int) ≤ 3 * ((1024 : Int) * ((2 : Int) ^ 272) ^ 2) := by positivity
            exact mul_le_mul_of_nonneg_left hpow_le hnn
        _ = (3 * (50 : Int) ^ 1023 * ((1024 : Int) * ((2 : Int) ^ 272) ^ 2)) * (43 : Int) ^ (k - 1) := by ring
        _ < ((43 : Int) ^ 1023 * (2 : Int) ^ 780) * (43 : Int) ^ (k - 1) :=
            mul_lt_mul_of_pos_right harith h43_pos
        _ = (2 : Int) ^ 780 * (43 : Int) ^ (k - 1) * (43 : Int) ^ 1023 := by ring
    have hprod_pos : (0 : Int) < (43 : Int) ^ (k - 1) * (43 : Int) ^ 1023 := mul_pos h43_pos h43_1023
    rw [mul_assoc, mul_assoc] at hstep
    exact lt_of_mul_lt_mul_right hstep hprod_pos.le
  refine ⟨hrow, fun i c => ?_⟩
  have hsq : (((B.row i)[c]).natAbs : Int) ^ 2 < ((2 : Int) ^ 390) ^ 2 := by
    rw [Int.natAbs_sq, ← pow_mul]
    have hle : (B.row i)[c] ^ 2 ≤ bkzRowNorm B i :=
      Finset.single_le_sum (f := fun j : Fin k => (B.row i)[j] ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    exact lt_of_le_of_lt hle (hrow i)
  have hnat : ((B.row i)[c]).natAbs ^ 2 < (2 ^ 390) ^ 2 := by exact_mod_cast hsq
  exact Nat.lt_of_not_le fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left hge 2) hnat

/-- **Half-Exponent Primal Post-Insertion `EntryBound` (`< 2 ^ 544`, ALL `k ≤ 1024`)**:
any `z ≠ 0` with `sweepSum < 2 ^ 60` immediately discharges BOTH `bkz_insert_only_at`'s `B0` fit
AND `TargetBounds.EntryBound (euclideanInsert B pos stop z)`! -/
theorem postInsert_primal_halfExp_544 {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 1024)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (B : Hex.Matrix Int k k)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2))
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k)
    (z : Fin (stop - pos) → Int) (hz : z ≠ 0)
    (hsum : InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos) < 2 ^ 60) :
    (∀ u : Fin (stop - pos), InsertExecution.RowEntryLe B ⟨pos + u.val, by omega⟩ (2 ^ 390)) ∧
    max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos)) * 2 ^ 390 < 2 ^ (32 * 19) ∧
    TargetBounds.EntryBound (euclideanInsert B pos stop z) := by
  have ⟨hrow, hentry⟩ := halfExp_rowNorm_lt_pow780 hkp hp basis hinput B hlattice hred
  refine ⟨fun u col => Nat.le_of_lt (hentry ⟨pos + u.val, by omega⟩ col), ?_, ?_⟩
  · have h1 : max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos)) ≤ 2 ^ 60 := by omega
    calc max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos)) * 2 ^ 390
        ≤ 2 ^ 60 * 2 ^ 390 := Nat.mul_le_mul_right _ h1
      _ < 2 ^ (32 * 19) := by decide
  · -- `TargetBounds.EntryBound` is `∀ i j, |entry| < 2 ^ 544`
    have hL1 : (∑ u : Fin (stop - pos), (z u).natAbs) ≤ 2 ^ 60 := by
      have hsw : ∀ m ≤ stop - pos, InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) m =
          ∑ u ∈ Finset.univ.filter (fun u : Fin (stop - pos) => u.val < m), (z u).natAbs := by
        intro m; induction m with
        | zero => intro _; simp [InsertExecution.sweepSum]
        | succ m ih =>
          intro hm; unfold InsertExecution.sweepSum; rw [dite_eq_left (by omega : m < stop - pos), ih (by omega)]
          have hset : Finset.univ.filter (fun u : Fin (stop - pos) => u.val < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter (fun u : Fin (stop - pos) => u.val < m)) := by
            ext u; simp [Fin.ext_iff]; omega
          rw [hset, Finset.sum_insert (by simp)]; simp [InsertExecution.zAbs]; omega
      have heq := hsw (stop - pos) le_rfl
      have huniv : Finset.univ.filter (fun u : Fin (stop - pos) => u.val < stop - pos) = Finset.univ := by
        ext u; simp
      rw [huniv] at heq; omega
    intro i j
    have hins := euclideanInsert_rowNorm_bound_l1 B pos stop hpos hstop z hz (2 ^ 60) hL1
      ((2 : Int) ^ 780) (fun r => (hrow r).le) i
    have hsq : (((euclideanInsert B pos stop z).row i)[j]).natAbs ^ 2 < (2 ^ 544) ^ 2 := by
      have h1 : ((((euclideanInsert B pos stop z).row i)[j]).natAbs : Int) ^ 2 ≤
          ((2 ^ 60 : Nat) : Int) ^ 2 * (2 : Int) ^ 780 := by
        rw [Int.natAbs_sq]
        exact (Finset.single_le_sum (f := fun c : Fin k => ((euclideanInsert B pos stop z).row i)[c] ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hins
      have h2 : ((2 ^ 60 : Nat) : Int) ^ 2 * (2 : Int) ^ 780 < ((2 ^ 544 : Nat) : Int) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add, ← pow_mul]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
      exact_mod_cast lt_of_le_of_lt h1 h2
    exact Nat.lt_of_not_le fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left hge 2) hsq

/-- **Half-Exponent Dual Post-Insertion `EntryBound` (`< 2 ^ 544`, ALL `k ≤ 1024`, `s ≤ 96`)**:
any `z ≠ 0` with `∀ u, (z u).natAbs < 2 ^ 28` immediately discharges BOTH `blk38_dualInsert_at`'s
entry-fit hypothesis AND `TargetBounds.EntryBound (dualInsert B pos stop z)`! -/
theorem postInsert_dual_halfExp_544 {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 1024)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (B : Hex.Matrix Int k k) (hind : B.independent)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2))
    (pos stop : Nat) (h2 : 2 ≤ stop - pos) (hstop : stop ≤ k)
    (z : Fin (stop - pos) → Int) (hz : z ≠ 0)
    (hZ : ∀ u : Fin (stop - pos), (z u).natAbs < 2 ^ 28) :
    (∀ r c : Fin k, ((B.row r)[c]).natAbs < 2 ^ 390) ∧
    max 1 (2 * 2 ^ 28) * 2 ^ 390 ≤ 2 ^ (32 * 19) ∧
    TargetBounds.EntryBound (dualInsert B pos stop z) := by
  have ⟨hrow, hentry⟩ := halfExp_rowNorm_lt_pow780 hkp hp basis hinput B hlattice hred
  refine ⟨hentry, by decide, ?_⟩
  obtain ⟨_, hrowBound, _, _⟩ := dualInsert_master B hind pos stop h2 hstop z hz (2 ^ 28) (fun u => Nat.le_of_lt (hZ u))
  intro i j
  have h1 : (((dualInsert B pos stop z).row i)[j]).natAbs ^ 2 < (2 ^ 544) ^ 2 := by
    have hnorm := hrowBound ((2 : Int) ^ 780) (fun r => (hrow r).le) i
    have hsq : ((((dualInsert B pos stop z).row i)[j]).natAbs : Int) ^ 2 ≤
        ((2 * 2 ^ 28 : Nat) : Int) ^ 2 * (2 : Int) ^ 780 := by
      rw [Int.natAbs_sq]
      exact (Finset.single_le_sum (f := fun c : Fin k => ((dualInsert B pos stop z).row i)[c] ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hnorm
    have h2 : ((2 * 2 ^ 28 : Nat) : Int) ^ 2 * (2 : Int) ^ 780 < ((2 ^ 544 : Nat) : Int) ^ 2 := by
      have h29 : (2 * 2 ^ 28 : Nat) = 2 ^ 29 := by norm_num
      rw [h29, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add, ← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast lt_of_le_of_lt hsq h2
  exact Nat.lt_of_not_le fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left hge 2) h1

/-- Helper: `sweepSum < 2 ^ 60` from any uniform coordinate bound `|z u| ≤ Y * (3/2)^(s - 1 - u)`. -/
theorem sweepSum_lt_pow60_of_coord_Y {s : Nat} (hs : 0 < s) (z : Fin s → Int)
    (Y : ℚ) (hY : 0 < Y)
    (hcoord : ∀ u : Fin s, ((|z u| : Int) : ℚ) ≤ Y * ((3 : ℚ) / 2) ^ (s - 1 - u.val))
    (hYbound : 3 * Y * ((3 : ℚ) / 2) ^ (s - 1) < (2 : ℚ) ^ 60) :
    InsertExecution.sweepSum s (InsertExecution.zAbs z) s < 2 ^ 60 := by
  have hsw : InsertExecution.sweepSum s (InsertExecution.zAbs z) s = ∑ u : Fin s, (z u).natAbs := by
    have haux : ∀ m ≤ s, InsertExecution.sweepSum s (InsertExecution.zAbs z) m =
        ∑ u ∈ Finset.univ.filter (fun u : Fin s => u.val < m), (z u).natAbs := by
      intro m; induction m with
      | zero => intro _; simp [InsertExecution.sweepSum]
      | succ m ih =>
        intro hm; unfold InsertExecution.sweepSum; rw [dite_eq_left (by omega : m < s), ih (by omega)]
        have hset : Finset.univ.filter (fun u : Fin s => u.val < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun u : Fin s => u.val < m)) := by
          ext u; simp [Fin.ext_iff]; omega
        rw [hset, Finset.sum_insert (by simp)]; simp [InsertExecution.zAbs]; omega
    have h1 := haux s le_rfl
    have huniv : Finset.univ.filter (fun u : Fin s => u.val < s) = Finset.univ := by ext u; simp
    rwa [huniv] at h1
  rw [hsw]
  have hsum_q : ((∑ u : Fin s, (z u).natAbs : Nat) : ℚ) ≤ 3 * Y * ((3 : ℚ) / 2) ^ (s - 1) := by
    have hgeom : ∀ n : Nat, (∑ u : Fin n, ((3 : ℚ) / 2) ^ (n - 1 - u.val)) = 2 * (((3 : ℚ) / 2) ^ n - 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_succ]
        have htail : (∑ x : Fin n, ((3 : ℚ) / 2) ^ (n + 1 - 1 - x.succ.val)) =
            ∑ x : Fin n, ((3 : ℚ) / 2) ^ (n - 1 - x.val) :=
          Finset.sum_congr rfl fun x _ => by congr 1; simp [Fin.val_succ]; omega
        rw [htail, ih, show n + 1 - 1 - (0 : Fin (n + 1)).val = n by simp, pow_succ]; ring
    calc ((∑ u : Fin s, (z u).natAbs : Nat) : ℚ)
        = ∑ u : Fin s, ((|z u| : Int) : ℚ) := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun u _ => by rw [Int.abs_eq_natAbs]; simp
      _ ≤ ∑ u : Fin s, Y * ((3 : ℚ) / 2) ^ (s - 1 - u.val) := Finset.sum_le_sum fun u _ => hcoord u
      _ = Y * (2 * (((3 : ℚ) / 2) ^ s - 1)) := by rw [← Finset.mul_sum, hgeom s]
      _ ≤ 3 * Y * ((3 : ℚ) / 2) ^ (s - 1) := by
          have hp : ((3 : ℚ) / 2) ^ s = ((3 : ℚ) / 2) ^ (s - 1) * ((3 : ℚ) / 2) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
          rw [hp]; nlinarith
  exact_mod_cast lt_of_le_of_lt hsum_q hYbound

theorem three_mul_64_three_halves_lt_pow60 {s : Nat} (hs : s ≤ 90) :
    (3 : ℚ) * 64 * ((3 : ℚ) / 2) ^ (s - 1) < (2 : ℚ) ^ 60 := by
  have hmono : ((3 : ℚ) / 2) ^ (s - 1) ≤ ((3 : ℚ) / 2) ^ 89 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h89 : (3 : ℚ) * 64 * ((3 : ℚ) / 2) ^ 89 < (2 : ℚ) ^ 60 := by norm_num
  nlinarith

theorem three_mul_13500_three_halves_lt_pow60 {s : Nat} (hs : s ≤ 64) :
    (3 : ℚ) * 13500 * ((3 : ℚ) / 2) ^ (s - 1) < (2 : ℚ) ^ 60 := by
  have hmono : ((3 : ℚ) / 2) ^ (s - 1) ≤ ((3 : ℚ) / 2) ^ 63 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h63 : (3 : ℚ) * 13500 * ((3 : ℚ) / 2) ^ 63 < (2 : ℚ) ^ 60 := by norm_num
  nlinarith

/-! ## Section 5: Wave-3 `gammaBarRatCE96_99` Quality Bridges (Global BKZ `β ≤ 96` & Exact SVP `k ≤ 96`) -/

def gammaBarRatCE96_99 (d : Nat) : Rat :=
  (100 / 99 : Rat) * gammaBarRatCE96 d

theorem gammaBarRatCE96_99_ge_one {d : Nat} (h1 : 1 ≤ d) (h96 : d ≤ 96) :
    (1 : Rat) ≤ gammaBarRatCE96_99 d := by
  unfold gammaBarRatCE96_99
  have h := gammaBarRatCE96_ge_one h1 h96
  linarith

theorem gammaBarRatCE96_99_pos_real {d : Nat} (h1 : 1 ≤ d) (h96 : d ≤ 96) :
    (0 : ℝ) < (gammaBarRatCE96_99 d : ℝ) := by
  have h := gammaBarRatCE96_99_ge_one h1 h96
  have hR : (1 : ℝ) ≤ (gammaBarRatCE96_99 d : ℝ) := by exact_mod_cast h
  linarith

theorem gammaBarRatCE96_99_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 96) :
    gammaBarRatCE96_99 a ≤ gammaBarRatCE96_99 b := by
  unfold gammaBarRatCE96_99
  have h := gammaBarRatCE96_mono ha hab hb
  linarith

/-- Generalized Wave-3 BKZ step relation using `gammaBarRatCE96_99` (supports all `β ≤ 96` and
`99/100`-slack enumeration gates!). -/
structure GenBkzStepRelW3 {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (pos : Nat) (hpos : pos + 1 < k) (b b' : Hex.Matrix Int k k) : Prop where
  ind : b'.independent
  lattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v
  fullDet : Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl
  det_outside_le : ∀ r (hr : r ≤ k), (r ≤ pos ∨ min (pos + β) k ≤ r) →
    Hex.GramSchmidt.Int.gramDet b' r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr
  det_pos1_pow_le :
    let stop := min (pos + β) k
    (Hex.GramSchmidt.Int.gramDet b' (pos + 1) (by omega) : ℝ) ^ (stop - pos) ≤
      (gammaBarRatCE96_99 (stop - pos) : ℝ) ^ (stop - pos) *
        (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (stop - pos - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ)

theorem genBkzStepRelW3_of_trim_and_svp {k β pos trimEnd : Nat}
    {hk : 1 ≤ k} {hβ : 2 ≤ β} (hβ96 : β ≤ 96) {hpos : pos + 1 < k}
    {b0 b bNext : Hex.Matrix Int k k}
    (hind0 : b0.independent) (hind : b.independent) (hindNext : bNext.independent)
    (hlat0 : ∀ v, Hex.Matrix.memLattice b v ↔ Hex.Matrix.memLattice b0 v)
    (hlat1 : ∀ v, Hex.Matrix.memLattice bNext v ↔ Hex.Matrix.memLattice b v)
    (hfull0 : Hex.GramSchmidt.Int.gramDet b k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl)
    (hfull1 : Hex.GramSchmidt.Int.gramDet bNext k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl)
    (hpt : pos < trimEnd) (hts : trimEnd ≤ min (pos + β) k)
    (hout0 : ∀ r (hr : r ≤ k), (r ≤ pos ∨ min (pos + β) k ≤ r) →
      Hex.GramSchmidt.Int.gramDet b r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr)
    (hout1 : ∀ r (hr : r ≤ k), (r ≤ pos ∨ trimEnd ≤ r) →
      Hex.GramSchmidt.Int.gramDet bNext r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr)
    (hp1_le : Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) ≤
      Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega))
    (htrim : ∀ j, (hj1 : trimEnd ≤ j) → (hj2 : j < min (pos + β) k) →
      Hex.GramSchmidt.Int.gramDet b j (by omega) * Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) <
      Hex.GramSchmidt.Int.gramDet b (j + 1) (by omega) * Hex.GramSchmidt.Int.gramDet b pos (by omega))
    (hsvp : (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) ^ (trimEnd - pos) ≤
      (gammaBarRatCE96_99 (trimEnd - pos) : ℝ) ^ (trimEnd - pos) *
        (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (trimEnd - pos - 1) *
        (Hex.GramSchmidt.Int.gramDet b trimEnd (by omega) : ℝ)) :
    GenBkzStepRelW3 hk hβ pos hpos b0 bNext := by
  let stop := min (pos + β) k
  -- Telescope trim inequalities: `D_b[trimEnd] * D_b[pos+1]^(stop - trimEnd) ≤ D_b[stop] * D_b[pos]^(stop - trimEnd)`
  have htele : ∀ d (hd : trimEnd + d ≤ stop),
      Hex.GramSchmidt.Int.gramDet b trimEnd (by omega) *
        Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) ^ d ≤
      Hex.GramSchmidt.Int.gramDet b (trimEnd + d) (by omega) *
        Hex.GramSchmidt.Int.gramDet b pos (by omega) ^ d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := Nat.le_of_lt (htrim (trimEnd + d) (by omega) (by omega))
      have hpos_d : 0 < Hex.GramSchmidt.Int.gramDet b (trimEnd + d) (by omega) :=
        gramDet_pos_all b hind (trimEnd + d) (by omega)
      have hmul :
          (Hex.GramSchmidt.Int.gramDet b trimEnd (by omega) *
            Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) ^ (d + 1)) *
            Hex.GramSchmidt.Int.gramDet b (trimEnd + d) (by omega) ≤
          (Hex.GramSchmidt.Int.gramDet b (trimEnd + (d + 1)) (by omega) *
            Hex.GramSchmidt.Int.gramDet b pos (by omega) ^ (d + 1)) *
            Hex.GramSchmidt.Int.gramDet b (trimEnd + d) (by omega) := by
        calc (Hex.GramSchmidt.Int.gramDet b trimEnd (by omega) *
                Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) ^ (d + 1)) *
                Hex.GramSchmidt.Int.gramDet b (trimEnd + d) (by omega)
            = (Hex.GramSchmidt.Int.gramDet b trimEnd (by omega) *
                Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) ^ d) *
              (Hex.GramSchmidt.Int.gramDet b (trimEnd + d) (by omega) *
                Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega)) := by ring
          _ ≤ (Hex.GramSchmidt.Int.gramDet b (trimEnd + d) (by omega) *
                Hex.GramSchmidt.Int.gramDet b pos (by omega) ^ d) *
              (Hex.GramSchmidt.Int.gramDet b (trimEnd + d + 1) (by omega) *
                Hex.GramSchmidt.Int.gramDet b pos (by omega)) := Nat.mul_le_mul h1 h2
          _ = (Hex.GramSchmidt.Int.gramDet b (trimEnd + (d + 1)) (by omega) *
                Hex.GramSchmidt.Int.gramDet b pos (by omega) ^ (d + 1)) *
                Hex.GramSchmidt.Int.gramDet b (trimEnd + d) (by omega) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos_d
  have htele_stop : (Hex.GramSchmidt.Int.gramDet b trimEnd (by omega) : ℝ) *
      (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : ℝ) ^ (stop - trimEnd) ≤
      (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) *
      (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (stop - trimEnd) := by
    have h := htele (stop - trimEnd) (by omega)
    have hsub : trimEnd + (stop - trimEnd) = stop := by omega
    have hEq := Hex.GramSchmidt.Int.gramDet_subst_val b (trimEnd + (stop - trimEnd)) stop (by omega) (Nat.min_le_right _ _) hsub
    rw [hEq] at h
    exact_mod_cast h
  refine ⟨hindNext, fun v => (hlat1 v).trans (hlat0 v), hfull1.trans hfull0,
    fun r hr hout => (hout1 r hr (by rcases hout with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (by omega)])).trans (hout0 r hr hout), ?_⟩
  have hgb_mono : (gammaBarRatCE96_99 (trimEnd - pos) : ℝ) ≤ (gammaBarRatCE96_99 (stop - pos) : ℝ) := by
    exact_mod_cast gammaBarRatCE96_99_mono (by omega) (by omega) (by dsimp [stop]; omega)
  have hgb_ge1 : (1 : ℝ) ≤ (gammaBarRatCE96_99 (stop - pos) : ℝ) := by
    exact_mod_cast gammaBarRatCE96_99_ge_one (by omega) (by dsimp [stop]; omega)
  have hgb_t_nn : (0 : ℝ) ≤ (gammaBarRatCE96_99 (trimEnd - pos) : ℝ) :=
    (gammaBarRatCE96_99_pos_real (by omega) (by have := Nat.min_le_left (pos + β) k; dsimp [stop] at *; omega)).le
  have hgb_s_nn : (0 : ℝ) ≤ (gammaBarRatCE96_99 (stop - pos) : ℝ) := by linarith
  have hgb_pow : (gammaBarRatCE96_99 (trimEnd - pos) : ℝ) ^ (trimEnd - pos) ≤
      (gammaBarRatCE96_99 (stop - pos) : ℝ) ^ (stop - pos) :=
    (pow_le_pow_left₀ hgb_t_nn hgb_mono _).trans
      (pow_le_pow_right₀ hgb_ge1 (by omega))
  have hp1_leR : (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) ^ (stop - trimEnd) ≤
      (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : ℝ) ^ (stop - trimEnd) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp1_le) _
  have hDp_le : (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ≤
      (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) := by
    exact_mod_cast hout0 pos (by omega) (Or.inl le_rfl)
  have hDs_le : (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) ≤
      (Hex.GramSchmidt.Int.gramDet b0 stop (Nat.min_le_right _ _) : ℝ) := by
    exact_mod_cast hout0 stop (Nat.min_le_right _ _) (Or.inr le_rfl)
  have hsplit_exp : stop - pos = (trimEnd - pos) + (stop - trimEnd) := by omega
  have hsplit_exp1 : stop - pos - 1 = (trimEnd - pos - 1) + (stop - trimEnd) := by omega
  calc (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) ^ (stop - pos)
      = (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) ^ (trimEnd - pos) *
        (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) ^ (stop - trimEnd) := by
        rw [hsplit_exp, pow_add]
    _ ≤ ((gammaBarRatCE96_99 (trimEnd - pos) : ℝ) ^ (trimEnd - pos) *
          (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (trimEnd - pos - 1) *
          (Hex.GramSchmidt.Int.gramDet b trimEnd (by omega) : ℝ)) *
        (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : ℝ) ^ (stop - trimEnd) :=
        mul_le_mul hsvp hp1_leR (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ = (gammaBarRatCE96_99 (trimEnd - pos) : ℝ) ^ (trimEnd - pos) *
        (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (trimEnd - pos - 1) *
        ((Hex.GramSchmidt.Int.gramDet b trimEnd (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : ℝ) ^ (stop - trimEnd)) := by ring
    _ ≤ (gammaBarRatCE96_99 (trimEnd - pos) : ℝ) ^ (trimEnd - pos) *
        (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (trimEnd - pos - 1) *
        ((Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (stop - trimEnd)) :=
        mul_le_mul_of_nonneg_left htele_stop (by positivity)
    _ = (gammaBarRatCE96_99 (trimEnd - pos) : ℝ) ^ (trimEnd - pos) *
        (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (stop - pos - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
        rw [hsplit_exp1, pow_add]; ring
    _ ≤ (gammaBarRatCE96_99 (stop - pos) : ℝ) ^ (stop - pos) *
        (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (stop - pos - 1) *
        (Hex.GramSchmidt.Int.gramDet b0 stop (Nat.min_le_right _ _) : ℝ) := by
        have h1 : (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (stop - pos - 1) ≤
            (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (stop - pos - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hDp_le _
        have h2 := mul_le_mul hgb_pow h1 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        exact mul_le_mul h2 hDs_le (Nat.cast_nonneg _) (by positivity)

inductive GenBkzTourPrefixRelW3 {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β) :
    (m : Nat) → m ≤ k - 1 → Hex.Matrix Int k k → Hex.Matrix Int k k → Prop where
  | zero (b : Hex.Matrix Int k k) : GenBkzTourPrefixRelW3 hk hβ 0 (Nat.zero_le _) b b
  | succ {m : Nat} (hm : m + 1 ≤ k - 1) {b0 b_m b_next : Hex.Matrix Int k k}
      (hprev : GenBkzTourPrefixRelW3 hk hβ m (by omega) b0 b_m)
      (hstep : GenBkzStepRelW3 hk hβ m (by omega) b_m b_next) :
      GenBkzTourPrefixRelW3 hk hβ (m + 1) hm b0 b_next

def GenBkzTourRelW3 {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β) (b b' : Hex.Matrix Int k k) : Prop :=
  GenBkzTourPrefixRelW3 hk hβ (k - 1) (le_refl _) b b'

inductive GenBkzToursFromRelW3 {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β) :
    Hex.Matrix Int k k → Hex.Matrix Int k k → Nat → Prop where
  | zero (b : Hex.Matrix Int k k) : GenBkzToursFromRelW3 hk hβ b b 0
  | step {T : Nat} {b0 bT bNext : Hex.Matrix Int k k}
      (hprev : GenBkzToursFromRelW3 hk hβ b0 bT T)
      (htour : GenBkzTourRelW3 hk hβ bT bNext) :
      GenBkzToursFromRelW3 hk hβ b0 bNext (T + 1)

def ProgGenBkzRunRelW3 {k β₁ β₂ : Nat} (hk : 1 ≤ k) (hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂)
    (bIn bOut : Hex.Matrix Int k k) (T₁ T₂ : Nat) : Prop :=
  ∃ bInit bMid : Hex.Matrix Int k k,
    bInit = Hex.lllNative bIn (99 / 100) (by norm_num) (by norm_num) hk ∧
    GenBkzToursFromRelW3 hk hβ₁ bInit bMid T₁ ∧
    GenBkzToursFromRelW3 hk hβ₂ bMid bOut T₂

theorem genBkzTourPrefixRelW3_ind {k β m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β} {hm : m ≤ k - 1}
    {b b' : Hex.Matrix Int k k} (h : GenBkzTourPrefixRelW3 hk hβ m hm b b') (hind : b.independent) :
    b'.independent := by
  induction h with
  | zero _ => exact hind
  | succ _ _ hstep _ => exact hstep.ind

theorem genBkzTourPrefixRelW3_memLattice_iff {k β m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β} {hm : m ≤ k - 1}
    {b b' : Hex.Matrix Int k k} (h : GenBkzTourPrefixRelW3 hk hβ m hm b b') :
    ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v := by
  induction h with
  | zero _ => intro _; exact Iff.rfl
  | succ _ _ hstep ih => intro v; exact (hstep.lattice v).trans (ih v)

theorem genBkzTourPrefixRelW3_fullDet {k β m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β} {hm : m ≤ k - 1}
    {b b' : Hex.Matrix Int k k} (h : GenBkzTourPrefixRelW3 hk hβ m hm b b') :
    Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl := by
  induction h with
  | zero _ => rfl
  | succ _ _ hstep ih => exact hstep.fullDet.trans ih

theorem genBkzToursFromRelW3_ind {k β T : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b b' : Hex.Matrix Int k k} (h : GenBkzToursFromRelW3 hk hβ b b' T) (hind : b.independent) :
    b'.independent := by
  induction h with
  | zero _ => exact hind
  | step _ htour ih => exact genBkzTourPrefixRelW3_ind htour (ih hind)

theorem genBkzToursFromRelW3_memLattice_iff {k β T : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b b' : Hex.Matrix Int k k} (h : GenBkzToursFromRelW3 hk hβ b b' T) :
    ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v := by
  induction h with
  | zero _ => intro _; exact Iff.rfl
  | step _ htour ih => intro v; exact (genBkzTourPrefixRelW3_memLattice_iff htour v).trans (ih v)

theorem genBkzToursFromRelW3_fullDet {k β T : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b b' : Hex.Matrix Int k k} (h : GenBkzToursFromRelW3 hk hβ b b' T) :
    Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl := by
  induction h with
  | zero _ => rfl
  | step _ htour ih => exact (genBkzTourPrefixRelW3_fullDet htour).trans ih

theorem genBkzToursFromRelW3_repeat_fix {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b : Hex.Matrix Int k k} (hfix : GenBkzTourRelW3 hk hβ b b) :
    ∀ d : Nat, GenBkzToursFromRelW3 hk hβ b b d
  | 0 => .zero b
  | d + 1 => .step (genBkzToursFromRelW3_repeat_fix hfix d) hfix

theorem genBkzStepRelW3_gTilde_le {k β pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    (hβ96 : β ≤ 96) {hpos : pos + 1 < k} {b b' : Hex.Matrix Int k k}
    (hstep : GenBkzStepRelW3 hk hβ pos hpos b b') (hind : b.independent) :
    let stop := min (pos + β) k
    gTilde b' (pos + 1) (by omega) ≤
      Real.log (gammaBarRatCE96_99 (stop - pos) : ℝ) +
        (((stop - pos - 1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ)) * gTilde b pos (by omega) +
        ((1 : ℝ) / ((stop - pos : Nat) : ℝ)) * gTilde b stop (Nat.min_le_right _ _) := by
  intro stop
  have hs_pos : 0 < stop - pos := by dsimp [stop]; omega
  have hs_posR : (0 : ℝ) < ((stop - pos : Nat) : ℝ) := by exact_mod_cast hs_pos
  have hd_p1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b' (pos + 1) (by omega) : ℝ) := by
    exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos b' hstep.ind (pos + 1) (by omega) (by omega)
  have hd_p_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind pos (by omega)
  have hd_s_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind stop (Nat.min_le_right _ _)
  have hgb_pos : (0 : ℝ) < (gammaBarRatCE96_99 (stop - pos) : ℝ) :=
    gammaBarRatCE96_99_pos_real (by omega) (by dsimp [stop]; omega)
  have hlog := Real.log_le_log (pow_pos hd_p1_pos _) hstep.det_pos1_pow_le
  rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hgb_pos _) (pow_pos hd_p_pos _)).ne' hd_s_pos.ne',
      Real.log_mul (pow_pos hgb_pos _).ne' (pow_pos hd_p_pos _).ne',
      Real.log_pow, Real.log_pow] at hlog
  have hdiv : Real.log (Hex.GramSchmidt.Int.gramDet b' (pos + 1) (by omega) : ℝ) ≤
      Real.log (gammaBarRatCE96_99 (stop - pos) : ℝ) +
        (((stop - pos - 1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ)) *
          Real.log (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) +
        ((1 : ℝ) / ((stop - pos : Nat) : ℝ)) *
          Real.log (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
    have hmul : ((stop - pos : Nat) : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b' (pos + 1) (by omega) : ℝ) ≤
        ((stop - pos : Nat) : ℝ) * (Real.log (gammaBarRatCE96_99 (stop - pos) : ℝ) +
          (((stop - pos - 1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ)) *
            Real.log (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) +
          ((1 : ℝ) / ((stop - pos : Nat) : ℝ)) *
            Real.log (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ)) := by
      have hne := hs_posR.ne'
      field_simp [hne]; linarith
    exact le_of_mul_le_mul_left hmul hs_posR
  unfold gTilde
  rw [hstep.fullDet]
  have hwt : ((pos + 1 : Nat) : ℝ) =
      (((stop - pos - 1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ)) * (pos : ℝ) +
      ((1 : ℝ) / ((stop - pos : Nat) : ℝ)) * (stop : ℝ) := by
    have hne := hs_posR.ne'
    have hcast1 : ((stop - pos : Nat) : ℝ) = (stop : ℝ) - (pos : ℝ) := by
      rw [Nat.cast_sub (by dsimp [stop]; omega)]
    have hcast2 : ((stop - pos - 1 : Nat) : ℝ) = (stop : ℝ) - (pos : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by dsimp [stop]; omega)]; push_cast; ring
    field_simp [hne]; rw [hcast1, hcast2]; push_cast; ring
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hwt_div : ((pos + 1 : Nat) : ℝ) / (k : ℝ) =
      (((stop - pos - 1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ)) * ((pos : ℝ) / (k : ℝ)) +
      ((1 : ℝ) / ((stop - pos : Nat) : ℝ)) * ((stop : ℝ) / (k : ℝ)) := by
    rw [hwt]; ring
  have hlogk : (((pos + 1 : Nat) : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ) =
      (((stop - pos - 1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ)) *
        (((pos : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
      ((1 : ℝ) / ((stop - pos : Nat) : ℝ)) *
        (((stop : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) := by
    rw [hwt_div]; ring
  linarith

private theorem genBkzTourRelW3_small {k β : Nat} {hk : 2 ≤ k} {hβ : 2 ≤ β}
    (hβ96 : β ≤ 96) (hkβ : k ≤ β) {b b' : Hex.Matrix Int k k}
    (htour : GenBkzTourRelW3 (by omega : 1 ≤ k) hβ b b') (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ^ k ≤
      (gammaBarRatCE96_99 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b' k le_rfl : ℝ) := by
  have haux : ∀ (m : Nat) (hm : m ≤ k - 1) (b0 bm : Hex.Matrix Int k k),
      GenBkzTourPrefixRelW3 (by omega : 1 ≤ k) hβ m hm b0 bm → 1 ≤ m →
      (Hex.GramSchmidt.Int.gramDet bm 1 (by omega) : ℝ) ^ k ≤
        (gammaBarRatCE96_99 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bm k le_rfl : ℝ) := by
    intro m hm b0 bm hpref hm1
    induction hpref with
    | zero _ => omega
    | succ hm' hprev hstep ih =>
      rename_i m' b0' bm' bnext
      by_cases hm0 : m' = 0
      · subst hm0
        cases hprev
        have hmin : min (0 + β) k = k := Nat.min_eq_right (by omega)
        have h1 := hstep.det_pos1_pow_le
        dsimp only at h1
        have hdet0 : Hex.GramSchmidt.Int.gramDet b0' 0 (by omega) = 1 := Hex.GramSchmidt.Int.gramDet_zero b0'
        have hsub : min (0 + β) k - 0 = k := by rw [hmin]; omega
        have hdk := Hex.GramSchmidt.Int.gramDet_subst_val b0' (min (0 + β) k) k (Nat.min_le_right _ _) le_rfl hmin
        rw [hsub, hdet0, hdk, Nat.cast_one, one_pow, mul_one, ← hstep.fullDet] at h1
        exact h1
      · have hprev_bd := ih (by omega)
        have hd1_le : Hex.GramSchmidt.Int.gramDet bnext 1 (by omega) ≤
            Hex.GramSchmidt.Int.gramDet bm' 1 (by omega) :=
          hstep.det_outside_le 1 (by omega) (Or.inl (by omega))
        calc (Hex.GramSchmidt.Int.gramDet bnext 1 (by omega) : ℝ) ^ k
            ≤ (Hex.GramSchmidt.Int.gramDet bm' 1 (by omega) : ℝ) ^ k :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd1_le) k
          _ ≤ (gammaBarRatCE96_99 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bm' k le_rfl : ℝ) := hprev_bd
          _ = (gammaBarRatCE96_99 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bnext k le_rfl : ℝ) := by
              rw [hstep.fullDet]
  exact haux (k - 1) (le_refl _) b b' htour (by omega)

private theorem genBkzTourRelW3_gs_step {k β : Nat} {hk : 2 ≤ k} {hβ : 2 ≤ β}
    (hβ96 : β ≤ 96) {b b' : Hex.Matrix Int k k}
    (htour : GenBkzTourRelW3 (by omega : 1 ≤ k) hβ b b') (hind : b.independent)
    (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k), gTilde b r hr ≤ gBar gammaBarRatCE96_99 k β r + c * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde b' r hr ≤ gBar gammaBarRatCE96_99 k β r +
        (1 - 1 / (bkzNGS k β : ℝ)) * c * martingaleWeight k r := by
  let c' : ℝ := (1 - 1 / (bkzNGS k β : ℝ)) * c
  have hgt_mono_fn : ∀ {b1 b2 : Hex.Matrix Int k k} (hb2 : b2.independent),
      Hex.GramSchmidt.Int.gramDet b2 k le_rfl = Hex.GramSchmidt.Int.gramDet b1 k le_rfl →
      ∀ r (hr : r ≤ k), Hex.GramSchmidt.Int.gramDet b2 r hr ≤ Hex.GramSchmidt.Int.gramDet b1 r hr →
      gTilde b2 r hr ≤ gTilde b1 r hr := by
    intro b1 b2 hb2 hfull r hr hle
    unfold gTilde; rw [hfull]
    have hpos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b2 r hr : ℝ) := by
      exact_mod_cast gramDet_pos_all b2 hb2 r hr
    have hleR : (Hex.GramSchmidt.Int.gramDet b2 r hr : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet b1 r hr : ℝ) := by
      exact_mod_cast hle
    linarith [Real.log_le_log hpos hleR]
  have hpref_inv : ∀ (m : Nat) (hm : m ≤ k - 1) (b0 bm : Hex.Matrix Int k k),
      GenBkzTourPrefixRelW3 (by omega : 1 ≤ k) hβ m hm b0 bm →
      b0.independent →
      (∀ r (hr : r ≤ k), gTilde b0 r hr ≤ gBar gammaBarRatCE96_99 k β r + c * martingaleWeight k r) →
      (∀ r (hr : r ≤ k), r ≤ m →
        gTilde bm r hr ≤ gBar gammaBarRatCE96_99 k β r + c' * martingaleWeight k r) ∧
      (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
        Hex.GramSchmidt.Int.gramDet bm r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr) := by
    intro m hm b0 bm hpref hind0 hinit0
    induction hpref with
    | zero _ =>
      refine ⟨fun r hr hr0 => ?_, fun _ _ _ => le_rfl⟩
      have hr_eq : r = 0 := by omega
      subst hr_eq; simp [gTilde, gBar, martingaleWeight]
    | succ hm' hprev hstep ih =>
      rename_i m' b0' bm' bnext
      have ⟨ih_lo, ih_hi⟩ := ih hind0 hinit0
      have hind_m' := genBkzTourPrefixRelW3_ind hprev hind0
      have hfull_m' := genBkzTourPrefixRelW3_fullDet hprev
      refine ⟨fun r hr hrm => ?_, fun r hr hmin => ?_⟩
      · by_cases hlt : r ≤ m'
        · exact (hgt_mono_fn hstep.ind hstep.fullDet r hr (hstep.det_outside_le r hr (Or.inl hlt))).trans (ih_lo r hr hlt)
        · have hr_eq : r = m' + 1 := by omega
          subst hr_eq
          let stop := min (m' + β) k
          let s : Nat := blockLen k β (m' + 1)
          have hstop_eq' : m' + blockLen k β (m' + 1) = stop := by dsimp [stop, blockLen]; omega
          have hs_eq : stop - m' = s := by dsimp [stop, s, blockLen]
          have hs_pos : 0 < s := by dsimp [s, blockLen]; omega
          have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
          have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
            have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
            have : 1 / (s : ℝ) ≤ 1 := (div_le_one hs_posR).mpr h1
            linarith
          have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
          have hleft := ih_lo m' (by omega) le_rfl
          have hright : gTilde bm' stop (Nat.min_le_right _ _) ≤
              gBar gammaBarRatCE96_99 k β stop + c * martingaleWeight k stop :=
            (hgt_mono_fn hind_m' hfull_m' stop (Nat.min_le_right _ _)
              (ih_hi stop (Nat.min_le_right _ _) le_rfl)).trans (hinit0 stop (Nat.min_le_right _ _))
          have hstep_gt := genBkzStepRelW3_gTilde_le hβ96 hstep hind_m'
          have hfrac_eq : (((stop - m' - 1 : Nat) : ℝ) / ((stop - m' : Nat) : ℝ)) = 1 - 1 / (s : ℝ) := by
            rw [hs_eq]
            have hsub : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs_pos]; simp
            rw [hsub]; field_simp [hs_posR.ne']
          have hstep_gt' : gTilde bnext (m' + 1) hr ≤
              Real.log (gammaBarRatCE96_99 s : ℝ) +
                (1 - 1 / (s : ℝ)) * gTilde bm' m' (by omega) +
                (1 / (s : ℝ)) * gTilde bm' stop (Nat.min_le_right _ _) := by
            dsimp only at hstep_gt
            rw [hfrac_eq, hs_eq] at hstep_gt
            exact hstep_gt
          have hsup' : Real.log (gammaBarRatCE96_99 s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gammaBarRatCE96_99 k β m' +
              (1 / (s : ℝ)) * gBar gammaBarRatCE96_99 k β stop ≤
              gBar gammaBarRatCE96_99 k β (m' + 1) := by
            have h := gBar_supersolution gammaBarRatCE96_99 (k := k) (β := β) (i := m' + 1) hβ (Nat.succ_pos m') (by omega)
            simp only [Nat.add_sub_cancel, hstop_eq'] at h
            exact h
          have hmart' : (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k m' +
              (1 / (s : ℝ)) * martingaleWeight k stop ≤
              (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (m' + 1) := by
            have h := martingaleWeight_gs_step_le (k := k) (β := β) (i := m' + 1) hβ (Nat.succ_pos m') (by omega)
            simp only [Nat.add_sub_cancel, hstop_eq'] at h
            exact h
          have h1 := mul_le_mul_of_nonneg_left hleft hw1_nn
          have h2 := mul_le_mul_of_nonneg_left hright hw2_nn
          have hcm := mul_le_mul_of_nonneg_left hmart' hc
          dsimp only [c'] at h1 ⊢
          nlinarith
      · have hmin_prev : min (m' + β) k ≤ r := le_trans (by omega) hmin
        exact (hstep.det_outside_le r hr (Or.inr hmin_prev)).trans (ih_hi r hr hmin_prev)
  have ⟨hlo, _⟩ := hpref_inv (k - 1) (le_refl _) b b' htour hind hinit
  intro r hr
  by_cases hlt : r ≤ k - 1
  · exact hlo r hr hlt
  · have hr_eq : r = k := by omega
    subst hr_eq
    have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    simp [gTilde, gBar, martingaleWeight, div_self hrne]

private theorem genBkzToursFromRelW3_inv_gs {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ96 : β ≤ 96)
    {b0 bT : Hex.Matrix Int k k} {T : Nat}
    (hrun : GenBkzToursFromRelW3 (by omega : 1 ≤ k) hβ b0 bT T)
    (hind : b0.independent) (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b0 r hr ≤ gBar gammaBarRatCE96_99 k β r + c0 * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde bT r hr ≤ gBar gammaBarRatCE96_99 k β r +
        ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * c0) * martingaleWeight k r := by
  induction hrun with
  | zero _ => simpa using hinit
  | @step T b0 bPrev bNext hprev htour ih =>
    have hindT : bPrev.independent := genBkzToursFromRelW3_ind hprev hind
    have hcf_nn : 0 ≤ 1 - 1 / (bkzNGS k β : ℝ) := gsContractionFactor_nonneg k β
    have hcT_nn : 0 ≤ (1 - 1 / (bkzNGS k β : ℝ)) ^ T * c0 := mul_nonneg (pow_nonneg hcf_nn T) hc0
    have hstep := genBkzTourRelW3_gs_step (hk := hk) hβ96 htour hindT _ hcT_nn (ih hind hinit)
    intro r hr
    have hr' := hstep r hr
    have hpow : (1 - 1 / (bkzNGS k β : ℝ)) * ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * c0) =
        (1 - 1 / (bkzNGS k β : ℝ)) ^ (T + 1) * c0 := by rw [pow_succ]; ring
    simpa only [hpow] using hr'

/-- **Master Wave-3 Two-Stage Progressive Gauss–Seidel `gammaBarRatCE96_99` `HermiteShortVector` Theorem**
(covers BOTH Global BKZ `β ≤ 96` AND Exact SVP `k ≤ β ≤ 96` in ONE theorem!). -/
theorem progGenBkzRunRelW3_hermiteShortVector_gs
    {n k β₁ β₂ : Nat} {hk : 1 ≤ k} (hkn : k ≤ n) {hβ₁ : 2 ≤ β₁} {hβ₂ : 2 ≤ β₂}
    (hβ12 : β₁ ≤ β₂) (hβ96 : β₂ ≤ 96)
    (hmu_anti : muBeta gammaBarRatCE96_99 β₂ ≤ muBeta gammaBarRatCE96_99 β₁)
    {T₁ T₂ : Nat} (hT₂ : 1 ≤ T₂)
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) j β₁ T₁ β₂ T₂ ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hprog : ProgGenBkzRunRelW3 hk hβ₁ hβ₂ (bkzFromBasis basis) bOut T₁ T₂) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  obtain ⟨bInit, bMid, hbInit_eq, hrun1, hrun2⟩ := hprog
  have hind0 := bkzFromBasis_independent basis hdet
  have hindInit : bInit.independent := by
    rw [hbInit_eq]; exact Hex.lllNative_independent _ (99 / 100) (by norm_num) (by norm_num) hk hind0
  have hredInit : Hex.isLLLReduced bInit (99 / 100) (1 / 2) := by
    rw [hbInit_eq]; exact Hex.lllNative_isLLLReduced _ (99 / 100) (by norm_num) (by norm_num) hk hind0
  have hindMid : bMid.independent := genBkzToursFromRelW3_ind hrun1 hindInit
  have hindOut : bOut.independent := genBkzToursFromRelW3_ind hrun2 hindMid
  have hfullInit : Hex.GramSchmidt.Int.gramDet bInit k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl := by
    rw [hbInit_eq]; exact lllNative_fullDet _ (99 / 100) (by norm_num) (by norm_num) hk hind0
  have hfullMid : Hex.GramSchmidt.Int.gramDet bMid k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    (genBkzToursFromRelW3_fullDet hrun1).trans hfullInit
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    (genBkzToursFromRelW3_fullDet hrun2).trans hfullMid
  have hlatOut : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := by
    intro v
    have h1 := genBkzToursFromRelW3_memLattice_iff hrun2 v
    have h2 := genBkzToursFromRelW3_memLattice_iff hrun1 v
    have h3 : Hex.Matrix.memLattice bInit v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := by
      rw [hbInit_eq]; exact Hex.lllNative_memLattice_iff _ (99 / 100) (by norm_num) (by norm_num) hk v
    exact h1.trans (h2.trans h3)
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    rw [← hlatOut]
    exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
  · have hgk := hgamma k hk hkn
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        simpa [progBkzHermiteBound] using hgk
      apply hermiteLengthBound_of_gramDet_one_le (le_refl 1) basis bOut hindOut hfullOut
        (C := 1) zero_le_one _ h1
      simp only [one_pow, one_mul, Nat.cast_one, div_one, Real.rpow_one, le_refl]
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β₂
      · have hsmall : Real.sqrt (gammaBarRatCE96_99 k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [progBkzHermiteBound, hk1, hkβ] using hgk
        have hpow_out :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatCE96_99 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun2 with
          | zero _ => omega
          | step hprev htour =>
            exact genBkzTourRelW3_small (hk := hk2) hβ96 hkβ htour (genBkzToursFromRelW3_ind hprev hindMid)
        have hgb_nn : (0 : ℝ) ≤ (gammaBarRatCE96_99 k : ℝ) := (gammaBarRatCE96_99_pos_real (by omega) (by omega)).le
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hrhs_pow :
            ((gammaBarRatCE96_99 k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatCE96_99 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hdk_nn (by omega)]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatCE96_99 k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_nn]
          apply le_of_pow_le_pow_left₀ (n := k) (by omega)
            (mul_nonneg hgb_nn (Real.rpow_nonneg hdk_nn _))
          rw [hrhs_pow]
          exact hpow_out
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall
      · have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos bOut hindOut 1 hk (by omega)
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos bOut hindOut k le_rfl (by omega)
        have hgt1_eq : gTilde bOut 1 hk =
            Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) -
              (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde; simp
        have hgBar1 : gBar gammaBarRatCE96_99 k β₂ 1 =
            ((k : ℝ) - 1) * muBeta gammaBarRatCE96_99 β₂ + dBeta gammaBarRatCE96_99 β₂ / (k : ℝ) := by
          unfold gBar martingaleWeight
          rw [ite_eq_left (by omega : 1 < k), Nat.cast_sub hk]
          push_cast; ring
        have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := by
          unfold martingaleWeight; rw [Nat.cast_sub hk]; push_cast; ring
        have hfinish : ∀ C : ℝ,
            gTilde bOut 1 hk ≤ C →
            Real.exp (C / 2) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) →
            HermiteLengthBound gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
          intro C hgtC hexpC
          have hlog_d1 : Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              C + (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
            linarith
          have hd1_le : (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.exp (C / 2)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
            calc (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ)
                = Real.exp (Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ)) := (Real.exp_log hd1_pos).symm
              _ ≤ Real.exp (C + (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) :=
                  Real.exp_le_exp.mpr hlog_d1
              _ = Real.exp C * Real.exp ((1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) :=
                  Real.exp_add _ _
              _ = (Real.exp (C / 2)) ^ 2 *
                    (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
                  rw [Real.rpow_def_of_pos hdk_pos, mul_comm (Real.log _), ← Real.exp_nat_mul]
                  congr 1; ring_nf
          exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
            (Real.exp_pos _).le hd1_le hexpC
        have hgb_beta1 : (1 : ℝ) ≤ (gammaBarRatCE96_99 β₁ : ℝ) := by
          exact_mod_cast gammaBarRatCE96_99_ge_one (by omega) (by omega)
        have hgb_beta2 : (1 : ℝ) ≤ (gammaBarRatCE96_99 β₂ : ℝ) := by
          exact_mod_cast gammaBarRatCE96_99_ge_one (by omega) hβ96
        have hslope_nn : (0 : ℝ) ≤ lllLogSlope (99 / 100) := lllLogSlope_nonneg (by norm_num) (by norm_num)
        by_cases hT1_0 : T₁ = 0
        · subst hT1_0
          cases hrun1
          have hinit2 : ∀ r (hr : r ≤ k),
              gTilde bInit r hr ≤ gBar gammaBarRatCE96_99 k β₂ r + lllLogSlope (99 / 100) * martingaleWeight k r := by
            intro r hr
            have hlll := initial_lll_defect_bound _ hk hindInit (by norm_num) (by norm_num) hredInit r hr
            have hgb_nn : 0 ≤ gBar gammaBarRatCE96_99 k β₂ r :=
              gBar_nonneg (gammaBarRat := gammaBarRatCE96_99) (k := k) hβ₂ hgb_beta2 r
            linarith
          have hinv2 := genBkzToursFromRelW3_inv_gs (hk := hk2) hβ96 hrun2 hindInit _ hslope_nn hinit2 1 hk
          rw [hgBar1, hw1] at hinv2
          have hgk' : Real.exp ((((k : ℝ) - 1) * muBeta gammaBarRatCE96_99 β₂ +
              dBeta gammaBarRatCE96_99 β₂ / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)) / 2) ≤
              (gammaNum : ℝ) / (gammaDen : ℝ) := by
            simpa [progBkzHermiteBound, hk1, hkβ] using hgk
          exact hfinish _ (by linarith) hgk'
        · have hinit1 : ∀ r (hr : r ≤ k),
              gTilde bInit r hr ≤ gBar gammaBarRatCE96_99 k β₁ r + lllLogSlope (99 / 100) * martingaleWeight k r := by
            intro r hr
            have hlll := initial_lll_defect_bound _ hk hindInit (by norm_num) (by norm_num) hredInit r hr
            have hgb_nn : 0 ≤ gBar gammaBarRatCE96_99 k β₁ r :=
              gBar_nonneg (gammaBarRat := gammaBarRatCE96_99) (k := k) hβ₁ hgb_beta1 r
            linarith
          have hinv1 := genBkzToursFromRelW3_inv_gs (hk := hk2) (hβ12.trans hβ96) hrun1 hindInit _ hslope_nn hinit1
          have hd_mono : dBeta gammaBarRatCE96_99 β₁ ≤ dBeta gammaBarRatCE96_99 β₂ :=
            dBeta_mono_of_mu_anti gammaBarRatCE96_99 hβ12 hmu_anti
          let c2_init : ℝ := (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
            (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂)
          have hc2_nn : 0 ≤ c2_init := by
            dsimp only [c2_init]
            have h1 : 0 ≤ (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) :=
              mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k β₁) T₁) hslope_nn
            linarith
          have hinit2 : ∀ r (hr : r ≤ k),
              gTilde bMid r hr ≤ gBar gammaBarRatCE96_99 k β₂ r + c2_init * martingaleWeight k r := by
            intro r hr
            have h1 := hinv1 r hr
            have hg_diff : gBar gammaBarRatCE96_99 k β₁ r ≤ gBar gammaBarRatCE96_99 k β₂ r +
                (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂) * martingaleWeight k r := by
              unfold gBar
              split_ifs
              · have hfrac : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := by positivity
                nlinarith
              · rw [show r = k by omega, martingaleWeight_full]; linarith
            dsimp only [c2_init]; linarith
          have hinv2 := genBkzToursFromRelW3_inv_gs (hk := hk2) hβ96 hrun2 hindMid c2_init hc2_nn hinit2 1 hk
          rw [hgBar1, hw1] at hinv2
          have hgk' : Real.exp ((((k : ℝ) - 1) * muBeta gammaBarRatCE96_99 β₂ +
              dBeta gammaBarRatCE96_99 β₂ / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * c2_init) / 2) ≤
              (gammaNum : ℝ) / (gammaDen : ℝ) := by
            simpa [progBkzHermiteBound, hk1, hkβ, hT1_0, c2_init] using hgk
          exact hfinish _ (by linarith) hgk'

end HermiteSVP.Bkz.W3MathBridge

#print axioms HermiteSVP.Bkz.W3MathBridge.lllNative_gramDet_eq_or_drop_99_span
#print axioms HermiteSVP.Bkz.W3MathBridge.euclideanInsert_prefixSpanEq_outside
#print axioms HermiteSVP.Bkz.W3MathBridge.dualInsert_prefixSpanEq_outside
#print axioms HermiteSVP.Bkz.W3MathBridge.primalClean99_of_prefixSpanEq
#print axioms HermiteSVP.Bkz.W3MathBridge.dualClean99_of_prefixSpanEq
#print axioms HermiteSVP.Bkz.W3MathBridge.primalClean99_extend_of_trim
#print axioms HermiteSVP.Bkz.W3MathBridge.dualClean99_extend_of_trim
#print axioms HermiteSVP.Bkz.W3MathBridge.postInsert_primal_halfExp_544
#print axioms HermiteSVP.Bkz.W3MathBridge.postInsert_dual_halfExp_544
#print axioms HermiteSVP.Bkz.W3MathBridge.progGenBkzRunRelW3_hermiteShortVector_gs
