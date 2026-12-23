import Submission.Bkz.BkzW3MathBridge

/-!
# Wave-4 LLL Prefix Preservation Lemma (`lllNative_prefix_eq_of_det_eq`)

Proves that if `b0 : Hex.Matrix Int k k` is already `(99/100)`-LLL-reduced, `bIns` is independent
and agrees with `b0` on all rows `i < a`, and `b' = Hex.lllNative bIns (99/100)` satisfies
`gramDet b' a = gramDet b0 a` (no `99/100` drop at cut `a`), then EVERY prefix `r ≤ a` satisfies
`gramDet b' r = gramDet b0 r ∧ PrefixSpanEq b0 b' r`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HermiteSVP.W4.LllPrefix

open HermiteSVP.Bkz.W3MathBridge

/-! ## Step 1: Gram–Schmidt Prefix Agreement for Matrices Agreeing on Rows `< a` -/

private theorem basisRowsAux_rev_prefix {m : Nat} (acc pending : List (_root_.Vector Rat m)) :
    ∃ suffix, Hex.GramSchmidt.basisRowsAux acc pending = acc.reverse ++ suffix := by
  induction pending generalizing acc with
  | nil => exact ⟨[], by simp [Hex.GramSchmidt.basisRowsAux]⟩
  | cons row rows ih =>
    obtain ⟨suf, hsuf⟩ := ih (Hex.GramSchmidt.reduceAgainstBasis acc row :: acc)
    refine ⟨Hex.GramSchmidt.reduceAgainstBasis acc row :: suf, ?_⟩
    simpa [Hex.GramSchmidt.basisRowsAux, List.reverse_cons, List.append_assoc] using hsuf

private theorem basisRowsAux_take_eq {m : Nat} :
    ∀ (t : Nat) (acc : List (_root_.Vector Rat m)) (l1 l2 : List (_root_.Vector Rat m)),
      l1.take t = l2.take t →
      (Hex.GramSchmidt.basisRowsAux acc l1).take (acc.length + t) =
      (Hex.GramSchmidt.basisRowsAux acc l2).take (acc.length + t)
  | 0, acc, l1, l2, _ => by
      obtain ⟨s1, hs1⟩ := basisRowsAux_rev_prefix acc l1
      obtain ⟨s2, hs2⟩ := basisRowsAux_rev_prefix acc l2
      rw [Nat.add_zero, hs1, hs2, List.take_left' (by simp), List.take_left' (by simp)]
  | t + 1, acc, [], [], _ => rfl
  | t + 1, acc, [], _ :: _, h => by simp at h
  | t + 1, acc, _ :: _, [], h => by simp at h
  | t + 1, acc, r1 :: rest1, r2 :: rest2, h => by
      simp only [List.take_succ_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, hrest⟩
      simp only [Hex.GramSchmidt.basisRowsAux]
      have hrec := basisRowsAux_take_eq t (Hex.GramSchmidt.reduceAgainstBasis acc r1 :: acc) rest1 rest2 hrest
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private theorem basisRowsAux_len {m : Nat} (acc pending : List (_root_.Vector Rat m)) :
    (Hex.GramSchmidt.basisRowsAux acc pending).length = acc.length + pending.length := by
  induction pending generalizing acc with
  | nil => simp [Hex.GramSchmidt.basisRowsAux]
  | cons row rows ih =>
    simp only [Hex.GramSchmidt.basisRowsAux, ih, List.length_cons]
    omega

private theorem castIntMatrix_row_eq {k m : Nat} (b1 b2 : Hex.Matrix Int k m)
    (j : Fin k) (hrow : b1.row j = b2.row j) :
    (Hex.GramSchmidt.castIntMatrix b1).row j = (Hex.GramSchmidt.castIntMatrix b2).row j := by
  unfold Hex.GramSchmidt.castIntMatrix
  rw [Hex.Matrix.row, Hex.Matrix.row, Hex.Matrix.getRow_ofRows, Hex.Matrix.getRow_ofRows]
  have hrows : b1.rows[j.val] = b2.rows[j.val] := by
    simpa [Hex.Matrix.rows, Hex.Matrix.row] using hrow
  simp [Vector.get_eq_getElem, hrows]

private theorem basisRows_prefix_eq {k m : Nat} (b1 b2 : Hex.Matrix Int k m) (a : Nat)
    (hrows : ∀ i : Fin k, i.val < a → b1.row i = b2.row i) :
    ∀ i : Fin k, i.val < a → (Hex.GramSchmidt.Int.basis b1).row i = (Hex.GramSchmidt.Int.basis b2).row i := by
  intro i hi
  let br1 := Hex.GramSchmidt.castIntMatrix b1
  let br2 := Hex.GramSchmidt.castIntMatrix b2
  have htake : br1.rows.toList.take a = br2.rows.toList.take a := by
    apply List.ext_getElem
    · simp [br1, br2]
    · intro j h1 h2
      have hja : j < a := by simp at h1; exact h1.1
      have hjk : j < k := by simp [br1] at h1; exact h1.2
      simp only [List.getElem_take, Vector.getElem_toList]
      simpa [br1, br2, Hex.Matrix.rows, Hex.Matrix.row] using castIntMatrix_row_eq b1 b2 ⟨j, hjk⟩ (hrows ⟨j, hjk⟩ hja)
  have haux := basisRowsAux_take_eq a [] br1.rows.toList br2.rows.toList htake
  simp only [List.length_nil, Nat.zero_add] at haux
  have hlen1 : (Hex.GramSchmidt.basisRowsAux [] br1.rows.toList).length = k := by
    rw [basisRowsAux_len]; simp [br1]
  have hlen2 : (Hex.GramSchmidt.basisRowsAux [] br2.rows.toList).length = k := by
    rw [basisRowsAux_len]; simp [br2]
  have hget := congrArg (fun l => l[i.val]?) haux
  rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi,
      List.getElem?_eq_getElem (by rw [hlen1]; exact i.isLt),
      List.getElem?_eq_getElem (by rw [hlen2]; exact i.isLt)] at hget
  have heq : (Hex.GramSchmidt.basisRowsAux [] br1.rows.toList)[i.val]'(by rw [hlen1]; exact i.isLt) =
             (Hex.GramSchmidt.basisRowsAux [] br2.rows.toList)[i.val]'(by rw [hlen2]; exact i.isLt) :=
    Option.some.inj hget
  have h1 : (Hex.GramSchmidt.Int.basis b1).row i = (Hex.GramSchmidt.basisRowsAux [] br1.rows.toList)[i.val]! := by
    unfold Hex.GramSchmidt.Int.basis Hex.GramSchmidt.basisMatrix Hex.GramSchmidt.basisRows
    simp [br1, Hex.Matrix.row]
  have h2 : (Hex.GramSchmidt.Int.basis b2).row i = (Hex.GramSchmidt.basisRowsAux [] br2.rows.toList)[i.val]! := by
    unfold Hex.GramSchmidt.Int.basis Hex.GramSchmidt.basisMatrix Hex.GramSchmidt.basisRows
    simp [br2, Hex.Matrix.row]
  rw [h1, h2, getElem!_pos _ _ (by rw [hlen1]; exact i.isLt), getElem!_pos _ _ (by rw [hlen2]; exact i.isLt), heq]

private theorem coeffs_prefix_eq {k m : Nat} (b1 b2 : Hex.Matrix Int k m) (a : Nat)
    (hrows : ∀ i : Fin k, i.val < a → b1.row i = b2.row i) :
    ∀ i j : Fin k, i.val < a → j.val < a →
      ((Hex.GramSchmidt.Int.coeffs b1).getRow i).get j =
      ((Hex.GramSchmidt.Int.coeffs b2).getRow i).get j := by
  intro i j hi hj
  have hri := castIntMatrix_row_eq b1 b2 i (hrows i hi)
  have hbj : (Hex.GramSchmidt.Int.basis b1).row j = (Hex.GramSchmidt.Int.basis b2).row j :=
    basisRows_prefix_eq b1 b2 a hrows j hj
  rw [← Hex.Matrix.getElem_pair_eq_get, ← Hex.Matrix.getElem_pair_eq_get,
      Hex.Matrix.getElem_pair_eq_nested, Hex.Matrix.getElem_pair_eq_nested]
  unfold Hex.GramSchmidt.Int.coeffs Hex.GramSchmidt.coeffMatrix
  rw [Hex.Matrix.getElem_ofFn, Hex.Matrix.getElem_ofFn]
  simp only [Hex.Matrix.row] at hri hbj
  rw [hri, hbj]

private theorem gramDet_prefix_eq {k m : Nat} (b1 b2 : Hex.Matrix Int k m) (a : Nat)
    (hrows : ∀ i : Fin k, i.val < a → b1.row i = b2.row i) :
    ∀ r (hr : r ≤ k), r ≤ a → Hex.GramSchmidt.Int.gramDet b1 r hr = Hex.GramSchmidt.Int.gramDet b2 r hr := by
  intro r hr hra
  unfold Hex.GramSchmidt.Int.gramDet
  congr 2
  unfold Hex.GramSchmidt.leadingGramMatrixInt
  congr 1; funext i j
  have h1 : b1.row (Hex.GramSchmidt.liftFinLE i hr) = b2.row (Hex.GramSchmidt.liftFinLE i hr) :=
    hrows _ (by simp [Hex.GramSchmidt.liftFinLE]; omega)
  have h2 : b1.row (Hex.GramSchmidt.liftFinLE j hr) = b2.row (Hex.GramSchmidt.liftFinLE j hr) :=
    hrows _ (by simp [Hex.GramSchmidt.liftFinLE]; omega)
  rw [h1, h2]

/-! ## Step 2: `lllLoop` Walks Past an Already-LLL-Reduced Prefix `[0..a)` Unchanged -/

private theorem sizeReduce_eq_self_of_reduced {k : Nat} (s : Hex.Internal.LLLState k k)
    (hvalid : s.Valid) (idx : Nat) (hlt : idx < k)
    (hred : ∀ j : Nat, (hj : j < idx) →
      let μ := ((Hex.GramSchmidt.Int.coeffs s.b).getRow ⟨idx, hlt⟩).get ⟨j, Nat.lt_trans hj hlt⟩
      μ * μ ≤ (1 / 2 : Rat) * (1 / 2 : Rat)) :
    s.sizeReduce idx = s := by
  unfold Hex.Internal.LLLState.sizeReduce
  rw [dite_eq_left hlt]
  have hfold : ∀ (m : Nat) (hm : m ≤ idx),
      Fin.foldr m
        (fun j state =>
          let jFin : Fin k := ⟨j.val, by omega⟩
          Hex.Internal.LLLState.sizeReduceColumn state jFin ⟨idx, hlt⟩ (by dsimp [jFin]; omega)) s = s := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [Fin.foldr_succ_last]
      have hstep : Hex.Internal.LLLState.sizeReduceColumn s ⟨m, by omega⟩ ⟨idx, hlt⟩ (by dsimp; omega) = s := by
        unfold Hex.Internal.LLLState.sizeReduceColumn
        have hnot : ¬ (2 * Int.natAbs ((s.ν.getRow ⟨idx, hlt⟩).get ⟨m, by omega⟩) >
            s.d.get ⟨m + 1, by omega⟩) := by
          have hν_eq := HexLLLTheory.lllState_ν_eq_coeffs s hvalid idx m hlt (by omega) (by omega)
          have hμ := hred m (by omega)
          set ν : Int := (s.ν.getRow ⟨idx, hlt⟩).get ⟨m, by omega⟩
          set d : Nat := s.d.get ⟨m + 1, by omega⟩
          set μ : Rat := ((Hex.GramSchmidt.Int.coeffs s.b).getRow ⟨idx, hlt⟩).get ⟨m, by omega⟩
          have hsq : ((ν : Rat)) * (ν : Rat) ≤ ((d : Rat) * (1 / 2 : Rat)) * ((d : Rat) * (1 / 2 : Rat)) := by
            rw [hν_eq]
            have h1 : (d : Rat) * μ * ((d : Rat) * μ) = ((d : Rat) * (d : Rat)) * (μ * μ) := by ring
            have h2 : (d : Rat) * (1 / 2 : Rat) * ((d : Rat) * (1 / 2 : Rat)) = ((d : Rat) * (d : Rat)) * ((1 / 2 : Rat) * (1 / 2 : Rat)) := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_left hμ (by positivity)
          have h4q : (4 : Rat) * ((ν : Rat) * (ν : Rat)) ≤ (d : Rat) * (d : Rat) := by linarith
          have h4i : (4 : Int) * (ν * ν) ≤ (d : Int) * (d : Int) := by exact_mod_cast h4q
          have hnsq : ((Int.natAbs ν : Int) * (Int.natAbs ν : Int)) = ν * ν := by
            simp [sq]
          have h4n : (2 * (Int.natAbs ν : Int)) * (2 * (Int.natAbs ν : Int)) ≤ (d : Int) * (d : Int) := by
            nlinarith
          intro hgt
          have hgt_i : (d : Int) < 2 * (Int.natAbs ν : Int) := by omega
          nlinarith
        rw [dite_eq_right hnot]
      dsimp only [Fin.val_last]
      rw [hstep]
      exact ih (by omega)
  exact hfold idx le_rfl

private theorem lllLoop_walk_prefix {k : Nat} (b0 : Hex.Matrix Int k k) (a : Nat) (ha : a ≤ k)
    (hlll0 : Hex.isLLLReduced b0 (99 / 100) (1 / 2))
    (s : Hex.Internal.LLLState k k) (hvalid : s.Valid) (hind : s.b.independent)
    (hrows : ∀ i : Fin k, i.val < a → s.b.row i = b0.row i) :
    ∀ (fuel idx : Nat) (hidx : 1 ≤ idx) (hidxa : idx ≤ a),
      Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx (hidxa.trans ha) fuel =
      if h : a - idx ≤ fuel then
        Hex.Internal.lllLoop s a (99 / 100) (by norm_num) (by norm_num) (by omega) ha (fuel - (a - idx))
      else
        s.b := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx hidx hidxa
    by_cases heq : a = idx
    · subst heq; simp [Hex.Internal.lllLoop]
    · have : ¬ (a - idx ≤ 0) := by omega
      simp [this, Hex.Internal.lllLoop]
  | succ f ih =>
    intro idx hidx hidxa
    by_cases hdone : idx = a
    · subst hdone; simp
    · have hlt_a : idx < a := by omega
      have hlt_k : idx < k := by omega
      have hne_k : idx ≠ k := by omega
      simp only [Hex.Internal.lllLoop, dite_eq_right hne_k]
      have hsr : s.sizeReduce idx = s := by
        refine sizeReduce_eq_self_of_reduced s hvalid idx hlt_k (fun j hj => ?_)
        have hce := coeffs_prefix_eq s.b b0 a hrows ⟨idx, hlt_k⟩ ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have h0 := hlll0.1 idx j hlt_k hj
        rw [hce]
        simpa only [← Hex.Matrix.getElem_pair_eq_nested, Hex.Matrix.getElem_pair_eq_get] using h0
      rw [hsr]
      have hlov : Int.ofNat ((99 : Rat) / 100).den *
          (Int.ofNat (s.d.get ⟨idx + 1, by omega⟩) * Int.ofNat (s.d.get ⟨idx - 1, by omega⟩) +
            ((s.ν.getRow ⟨idx, hlt_k⟩).get ⟨idx - 1, by omega⟩) ^ 2) ≥
          ((99 : Rat) / 100).num * (Int.ofNat (s.d.get ⟨idx, by omega⟩) ^ 2) := by
        refine (HexLLLTheory.lovasz_check_iff_isLLLReduced_pair (δ := (99 : Rat) / 100) s idx hlt_k (by omega) hvalid hind (by norm_num) (by norm_num)).mpr ?_
        have h0 := hlll0.2 (idx - 1) (by omega)
        have hb1 : (Hex.GramSchmidt.Int.basis s.b).row ⟨idx - 1, by omega⟩ =
            (Hex.GramSchmidt.Int.basis b0).row ⟨idx - 1, by omega⟩ :=
          basisRows_prefix_eq s.b b0 a hrows ⟨idx - 1, by omega⟩ (by dsimp; omega)
        have hb2 : (Hex.GramSchmidt.Int.basis s.b).row ⟨idx, hlt_k⟩ =
            (Hex.GramSchmidt.Int.basis b0).row ⟨idx, hlt_k⟩ :=
          basisRows_prefix_eq s.b b0 a hrows ⟨idx, hlt_k⟩ (by dsimp; omega)
        have hce : ((Hex.GramSchmidt.Int.coeffs s.b).getRow ⟨idx, hlt_k⟩).get ⟨idx - 1, by omega⟩ =
            ((Hex.GramSchmidt.Int.coeffs b0).getRow ⟨idx, hlt_k⟩).get ⟨idx - 1, by omega⟩ :=
          coeffs_prefix_eq s.b b0 a hrows ⟨idx, hlt_k⟩ ⟨idx - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hnorm : ∀ (M : Hex.Matrix Rat k k) (i : Fin k),
            Hex.Internal.LLLCore.basisNormSq M i = (M.row i).normSq := fun _ _ => rfl
        have hidx_eq : (⟨idx - 1 + 1, by omega⟩ : Fin k) = ⟨idx, hlt_k⟩ := Fin.ext (by dsimp; omega)
        rw [hnorm, hnorm, hb1, hb2, hce]
        simpa only [hnorm, hidx_eq, ← Hex.Matrix.getElem_pair_eq_nested, Hex.Matrix.getElem_pair_eq_get] using h0
      rw [ite_eq_left hlov, ih (idx + 1) (by omega) (by omega)]
      by_cases hf : a - (idx + 1) ≤ f
      · have hf' : a - idx ≤ f + 1 := by omega
        rw [dite_eq_left hf, dite_eq_left hf']
        congr 1; omega
      · have hf' : ¬ (a - idx ≤ f + 1) := by omega
        rw [dite_eq_right hf, dite_eq_right hf']

/-! ## Step 3: Starting at `idx ≥ a`, If `gramDet a` Never Drops, No Swap Ever Occurs at `a`! -/

private theorem lllLoop_gramDet_le_99 {k : Nat} (r : Nat) (hr : r ≤ k) :
    ∀ (fuel : Nat) (s : Hex.Internal.LLLState k k) (idx : Nat)
      (hidx : 1 ≤ idx) (hidxk : idx ≤ k) (hvalid : s.Valid) (hind : s.b.independent),
      Hex.GramSchmidt.Int.gramDet
          (Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx hidxk fuel) r hr ≤
        Hex.GramSchmidt.Int.gramDet s.b r hr := by
  intro fuel
  induction fuel with
  | zero => intros; exact le_rfl
  | succ f ih =>
    intro s idx hidx hidxk hvalid hind
    simp only [Hex.Internal.lllLoop]
    by_cases hdone : idx = k
    · rw [dite_eq_left hdone]
    · rw [dite_eq_right hdone]
      have hlt : idx < k := Nat.lt_of_le_of_ne hidxk hdone
      have hidx0 : 0 < idx := Nat.lt_of_lt_of_le Nat.zero_lt_one hidx
      have hsR_valid : (s.sizeReduce idx).Valid := Hex.Internal.LLLState.sizeReduce_valid s idx hvalid
      have hsR_ind : (s.sizeReduce idx).b.independent :=
        Hex.Internal.LLLState.sizeReduce_independent s idx hind hvalid hsR_valid
      have hdetR : Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b r hr = Hex.GramSchmidt.Int.gramDet s.b r hr := by
        have hr' : r < k + 1 := Nat.lt_succ_of_le hr
        have hd := congrArg (fun d : _root_.Vector Nat (k + 1) => d.get ⟨r, hr'⟩)
          (Hex.Internal.LLLState.sizeReduce_d s idx)
        rw [← hsR_valid.d_eq r hr', hd, hvalid.d_eq r hr']
      split_ifs with hcond
      · exact (ih (s.sizeReduce idx) (idx + 1) (Nat.succ_pos idx) (Nat.succ_le_of_lt hlt) hsR_valid hsR_ind).trans_eq hdetR
      · have hsS_valid : ((s.sizeReduce idx).swapStep idx).Valid :=
          Hex.Internal.LLLState.swapStep_valid (s.sizeReduce idx) idx hsR_ind hsR_valid
        have hsS_ind : ((s.sizeReduce idx).swapStep idx).b.independent :=
          Hex.Internal.LLLState.swapStep_independent (s.sizeReduce idx) idx hsR_ind hsR_valid hidx0 hlt
        have hk'n : max (idx - 1) 1 ≤ k :=
          Nat.max_le.2 ⟨Nat.le_trans (Nat.sub_le idx 1) hidxk, Nat.le_trans hidx hidxk⟩
        have hstep_le : Hex.GramSchmidt.Int.gramDet ((s.sizeReduce idx).swapStep idx).b r hr ≤
            Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b r hr := by
          by_cases hrk : r = idx
          · subst hrk
            have hkm1lt : r - 1 < k := Nat.lt_of_le_of_lt (Nat.sub_le r 1) hlt
            let rFin : Fin k := ⟨r, hlt⟩
            let rm1 : Fin k := ⟨r - 1, hkm1lt⟩
            have hfail_lt := Int.lt_of_not_ge hcond
            have hden99 : ((99 : Rat) / 100).den = 100 := by norm_num
            have hnum99 : ((99 : Rat) / 100).num = 99 := by norm_num
            rw [hden99, hnum99,
                hsR_valid.d_eq (r + 1) (Nat.succ_lt_succ hlt),
                hsR_valid.d_eq (r - 1) (Nat.lt_trans hkm1lt (Nat.lt_succ_self k)),
                hsR_valid.d_eq r (Nat.lt_succ_of_lt hlt),
                hsR_valid.ν_eq r (r - 1) hlt hkm1lt (by omega)] at hfail_lt
            have hprod := Hex.GramSchmidt.Int.gramDet_rowSwap_adjacent_pivot_product (s.sizeReduce r).b rm1 rFin (Nat.sub_add_cancel hidx0)
            have hswap_eq : Hex.GramSchmidt.Int.gramDet ((s.sizeReduce r).swapStep r).b r hr =
                Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap (s.sizeReduce r).b rm1 rFin) r hr := by
              unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hlt, dite_eq_left hidx0]; rfl
            have hdr_pos : (0 : Int) < ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr : Nat) : Int) := by
              exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos (s.sizeReduce r).b hsR_ind r hr hidx0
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
              have hent : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce r).b) rFin rm1 =
                  ((Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce r).b).getRow rFin).get rm1 := by
                unfold Hex.GramSchmidt.entry
                rw [Hex.Matrix.getElem_row, ← Hex.Matrix.getElem_pair_eq_nested, Hex.Matrix.getElem_pair_eq_get]
              rw [hent]
              have hfail' : (100 : Int) * (((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b (r + 1) (Nat.succ_le_of_lt hlt) : Nat) : Int) *
                  ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b rm1.val (Nat.le_of_lt hkm1lt) : Nat) : Int) +
                  (((Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce r).b).getRow rFin).get rm1) ^ 2) <
                  (99 : Int) * ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr : Nat) : Int) ^ 2 := by
                simpa [Int.ofNat_eq_natCast, rm1, rFin] using hfail_lt
              linarith [sq ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr : Nat) : Int)]
            have hdrop : 100 * Hex.GramSchmidt.Int.gramDet ((s.sizeReduce r).swapStep r).b r hr <
                99 * Hex.GramSchmidt.Int.gramDet (s.sizeReduce r).b r hr := by
              exact_mod_cast Int.lt_of_mul_lt_mul_right hmul_lt (le_of_lt hdr_pos)
            omega
          · have hb : ((s.sizeReduce idx).swapStep idx).b =
                Hex.GramSchmidt.Int.adjacentSwap (s.sizeReduce idx).b ⟨idx, hlt⟩ hidx0 := by
              unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hlt, dite_eq_left hidx0]
            rw [hb, Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne _ _ hidx0 r hr hrk]
        exact (ih ((s.sizeReduce idx).swapStep idx) (max (idx - 1) 1) (Nat.le_max_right _ _) hk'n hsS_valid hsS_ind).trans
          (hstep_le.trans_eq hdetR)

private theorem lllLoop_ge_preserves_prefix {k : Nat} (a : Nat) (ha : a ≤ k) :
    ∀ (fuel : Nat) (s : Hex.Internal.LLLState k k) (idx : Nat)
      (hidx : 1 ≤ idx) (hidxk : idx ≤ k) (hge : a ≤ idx)
      (hvalid : s.Valid) (hind : s.b.independent),
      Hex.GramSchmidt.Int.gramDet
          (Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx hidxk fuel) a ha =
        Hex.GramSchmidt.Int.gramDet s.b a ha →
      ∀ r (hr : r ≤ a),
        Hex.GramSchmidt.Int.gramDet
            (Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx hidxk fuel) r (hr.trans ha) =
          Hex.GramSchmidt.Int.gramDet s.b r (hr.trans ha) ∧
        PrefixSpanEq s.b
          (Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx hidxk fuel) r (hr.trans ha) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s idx _ _ _ _ _ _ r hr
    exact ⟨rfl, PrefixSpanEq.refl s.b r (hr.trans ha)⟩
  | succ f ih =>
    intro s idx hidx hidxk hge hvalid hind hdetA r hr
    simp only [Hex.Internal.lllLoop] at hdetA ⊢
    by_cases hdone : idx = k
    · rw [dite_eq_left hdone]; exact ⟨rfl, PrefixSpanEq.refl s.b r (hr.trans ha)⟩
    · rw [dite_eq_right hdone] at hdetA ⊢
      have hlt : idx < k := Nat.lt_of_le_of_ne hidxk hdone
      have hidx0 : 0 < idx := Nat.lt_of_lt_of_le Nat.zero_lt_one hidx
      have hsR_valid : (s.sizeReduce idx).Valid := Hex.Internal.LLLState.sizeReduce_valid s idx hvalid
      have hsR_ind : (s.sizeReduce idx).b.independent :=
        Hex.Internal.LLLState.sizeReduce_independent s idx hind hvalid hsR_valid
      have hdetR_any : ∀ u (hu : u ≤ k),
          Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b u hu = Hex.GramSchmidt.Int.gramDet s.b u hu := by
        intro u hu
        have hu' : u < k + 1 := Nat.lt_succ_of_le hu
        have hd := congrArg (fun d : _root_.Vector Nat (k + 1) => d.get ⟨u, hu'⟩)
          (Hex.Internal.LLLState.sizeReduce_d s idx)
        rw [← hsR_valid.d_eq u hu', hd, hvalid.d_eq u hu']
      have hspanR : PrefixSpanEq s.b (s.sizeReduce idx).b r (hr.trans ha) := by
        have h1 : ∀ (m : Nat) (hm : m ≤ idx) (st : Hex.Internal.LLLState k k),
            PrefixSpanEq st.b
              (Fin.foldr m (fun j acc =>
                let jFin : Fin k := ⟨j.val, by omega⟩
                acc.sizeReduceColumn jFin ⟨idx, hlt⟩ (by dsimp [jFin]; omega)) st).b r (hr.trans ha) := by
          intro m
          induction m with
          | zero => intro _ st; exact PrefixSpanEq.refl st.b r (hr.trans ha)
          | succ m ihm =>
            intro hm st
            rw [Fin.foldr_succ_last]
            have hcol : PrefixSpanEq st.b
                (st.sizeReduceColumn ⟨m, by omega⟩ ⟨idx, hlt⟩ (by dsimp; omega)).b r (hr.trans ha) := by
              unfold Hex.Internal.LLLState.sizeReduceColumn
              dsimp only
              split_ifs
              · dsimp only [Hex.GramSchmidt.Int.sizeReduce]
                exact rowAdd_prefixSpanEq st.b ⟨m, by omega⟩ ⟨idx, hlt⟩ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega) (hr.trans ha) (fun h => by dsimp at h ⊢; omega)
              · exact PrefixSpanEq.refl st.b r (hr.trans ha)
            dsimp only [Fin.val_last]
            exact hcol.trans (ihm (by omega) _)
        unfold Hex.Internal.LLLState.sizeReduce
        rw [dite_eq_left hlt]
        exact h1 idx le_rfl s
      split_ifs at hdetA ⊢ with hcond
      · have hdetA' : Hex.GramSchmidt.Int.gramDet
            (Hex.Internal.lllLoop (s.sizeReduce idx) (idx + 1) (99 / 100) (by norm_num) (by norm_num)
              (Nat.succ_pos idx) (Nat.succ_le_of_lt hlt) f) a ha =
            Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b a ha := by
          rw [hdetA, hdetR_any a ha]
        have ⟨h1, h2⟩ := ih (s.sizeReduce idx) (idx + 1) (Nat.succ_pos idx) (Nat.succ_le_of_lt hlt)
          (by omega) hsR_valid hsR_ind hdetA' r hr
        exact ⟨h1.trans (hdetR_any r (hr.trans ha)), hspanR.trans h2⟩
      · have hsS_valid : ((s.sizeReduce idx).swapStep idx).Valid :=
          Hex.Internal.LLLState.swapStep_valid (s.sizeReduce idx) idx hsR_ind hsR_valid
        have hsS_ind : ((s.sizeReduce idx).swapStep idx).b.independent :=
          Hex.Internal.LLLState.swapStep_independent (s.sizeReduce idx) idx hsR_ind hsR_valid hidx0 hlt
        have hk'n : max (idx - 1) 1 ≤ k :=
          Nat.max_le.2 ⟨Nat.le_trans (Nat.sub_le idx 1) hidxk, Nat.le_trans hidx hidxk⟩
        by_cases ha_eq : a = idx
        · subst ha_eq
          have hkm1lt : a - 1 < k := Nat.lt_of_le_of_lt (Nat.sub_le a 1) hlt
          let aFin : Fin k := ⟨a, hlt⟩
          let am1 : Fin k := ⟨a - 1, hkm1lt⟩
          have hfail_lt := Int.lt_of_not_ge hcond
          have hden99 : ((99 : Rat) / 100).den = 100 := by norm_num
          have hnum99 : ((99 : Rat) / 100).num = 99 := by norm_num
          rw [hden99, hnum99,
              hsR_valid.d_eq (a + 1) (Nat.succ_lt_succ hlt),
              hsR_valid.d_eq (a - 1) (Nat.lt_trans hkm1lt (Nat.lt_succ_self k)),
              hsR_valid.d_eq a (Nat.lt_succ_of_lt hlt),
              hsR_valid.ν_eq a (a - 1) hlt hkm1lt (by omega)] at hfail_lt
          have hprod := Hex.GramSchmidt.Int.gramDet_rowSwap_adjacent_pivot_product (s.sizeReduce a).b am1 aFin (Nat.sub_add_cancel hidx0)
          have hswap_eq : Hex.GramSchmidt.Int.gramDet ((s.sizeReduce a).swapStep a).b a ha =
              Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap (s.sizeReduce a).b am1 aFin) a ha := by
            unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hlt, dite_eq_left hidx0]; rfl
          have hda_pos : (0 : Int) < ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b a ha : Nat) : Int) := by
            exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos (s.sizeReduce a).b hsR_ind a ha hidx0
          have hdrop1 : 100 * Hex.GramSchmidt.Int.gramDet ((s.sizeReduce a).swapStep a).b a ha <
              99 * Hex.GramSchmidt.Int.gramDet s.b a ha := by
            rw [← hdetR_any a ha]
            have hmul_lt : (100 : Int) * ((Hex.GramSchmidt.Int.gramDet ((s.sizeReduce a).swapStep a).b a ha : Nat) : Int) *
                ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b a ha : Nat) : Int) <
                (99 : Int) * ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b a ha : Nat) : Int) *
                ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b a ha : Nat) : Int) := by
              rw [hswap_eq, mul_assoc]
              have hprod' :
                  ((Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap (s.sizeReduce a).b am1 aFin) a ha : Nat) : Int) *
                    ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b a ha : Nat) : Int) =
                  ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b (a + 1) (Nat.succ_le_of_lt hlt) : Nat) : Int) *
                      ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b am1.val (Nat.le_of_lt hkm1lt) : Nat) : Int) +
                    (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce a).b) aFin am1) ^ 2 := hprod
              rw [hprod']
              have hent : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce a).b) aFin am1 =
                  ((Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce a).b).getRow aFin).get am1 := by
                unfold Hex.GramSchmidt.entry
                rw [Hex.Matrix.getElem_row, ← Hex.Matrix.getElem_pair_eq_nested, Hex.Matrix.getElem_pair_eq_get]
              rw [hent]
              have hfail' : (100 : Int) * (((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b (a + 1) (Nat.succ_le_of_lt hlt) : Nat) : Int) *
                  ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b am1.val (Nat.le_of_lt hkm1lt) : Nat) : Int) +
                  (((Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce a).b).getRow aFin).get am1) ^ 2) <
                  (99 : Int) * ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b a ha : Nat) : Int) ^ 2 := by
                simpa [Int.ofNat_eq_natCast, am1, aFin] using hfail_lt
              linarith [sq ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce a).b a ha : Nat) : Int)]
            exact_mod_cast Int.lt_of_mul_lt_mul_right hmul_lt (le_of_lt hda_pos)
          have hle_rest : Hex.GramSchmidt.Int.gramDet
              (Hex.Internal.lllLoop ((s.sizeReduce a).swapStep a) (max (a - 1) 1) (99 / 100)
                (by norm_num) (by norm_num) (Nat.le_max_right _ _) hk'n f) a ha ≤
              Hex.GramSchmidt.Int.gramDet ((s.sizeReduce a).swapStep a).b a ha :=
            lllLoop_gramDet_le_99 a ha f ((s.sizeReduce a).swapStep a) (max (a - 1) 1)
              (Nat.le_max_right _ _) hk'n hsS_valid hsS_ind
          have hda_pos_nat : 0 < Hex.GramSchmidt.Int.gramDet s.b a ha := by
            rw [← hdetR_any a ha]; exact_mod_cast hda_pos
          omega
        · have hgt : a < idx := by omega
          have hdetS : ∀ u (hu : u ≤ k), u ≠ idx →
              Hex.GramSchmidt.Int.gramDet ((s.sizeReduce idx).swapStep idx).b u hu =
                Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b u hu := by
            intro u hu hne
            have hb : ((s.sizeReduce idx).swapStep idx).b =
                Hex.GramSchmidt.Int.adjacentSwap (s.sizeReduce idx).b ⟨idx, hlt⟩ hidx0 := by
              unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hlt, dite_eq_left hidx0]
            rw [hb]; exact Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne _ _ hidx0 u hu hne
          have hspanS : PrefixSpanEq (s.sizeReduce idx).b ((s.sizeReduce idx).swapStep idx).b r (hr.trans ha) := by
            have hb : ((s.sizeReduce idx).swapStep idx).b =
                Hex.Matrix.rowSwap (s.sizeReduce idx).b ⟨idx - 1, by omega⟩ ⟨idx, hlt⟩ := by
              unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hlt, dite_eq_left hidx0]; rfl
            rw [hb]
            exact rowSwap_prefixSpanEq (s.sizeReduce idx).b ⟨idx - 1, by omega⟩ ⟨idx, hlt⟩ (hr.trans ha) (by dsimp; omega)
          have hdetA' : Hex.GramSchmidt.Int.gramDet
              (Hex.Internal.lllLoop ((s.sizeReduce idx).swapStep idx) (max (idx - 1) 1) (99 / 100)
                (by norm_num) (by norm_num) (Nat.le_max_right _ _) hk'n f) a ha =
              Hex.GramSchmidt.Int.gramDet ((s.sizeReduce idx).swapStep idx).b a ha := by
            rw [hdetA, hdetS a ha (by omega), hdetR_any a ha]
          have ⟨h1, h2⟩ := ih ((s.sizeReduce idx).swapStep idx) (max (idx - 1) 1) (Nat.le_max_right _ _) hk'n
            (by omega) hsS_valid hsS_ind hdetA' r hr
          exact ⟨h1.trans ((hdetS r (hr.trans ha) (by omega)).trans (hdetR_any r (hr.trans ha))),
                 (hspanR.trans hspanS).trans h2⟩

/-! ## Step 4: Public Master Theorem `lllNative_prefix_eq_of_det_eq` -/

/-- **One-Sided LLL Prefix Preservation**:
If `b0` is `(99/100)`-LLL-reduced, `bIns` is independent and agrees with `b0` on rows `< a`,
and `b' := Hex.lllNative bIns (99/100)` satisfies `gramDet b' a = gramDet b0 a`, then
EVERY prefix `r ≤ a` satisfies `gramDet b' r = gramDet b0 r ∧ PrefixSpanEq b0 b' r`! -/
theorem lllNative_prefix_eq_of_det_eq {k : Nat} (b0 bIns : Hex.Matrix Int k k)
    (hk : 1 ≤ k) (hlll0 : Hex.isLLLReduced b0 (99 / 100) (1 / 2)) (hindIns : bIns.independent)
    (a : Nat) (ha : a ≤ k) (hrows : ∀ i : Fin k, i.val < a → bIns.row i = b0.row i) :
    let b' := Hex.lllNative bIns (99 / 100) (by norm_num) (by norm_num) hk
    Hex.GramSchmidt.Int.gramDet b' a ha = Hex.GramSchmidt.Int.gramDet b0 a ha →
    ∀ r (hr : r ≤ a),
      Hex.GramSchmidt.Int.gramDet b' r (hr.trans ha) = Hex.GramSchmidt.Int.gramDet b0 r (hr.trans ha) ∧
      PrefixSpanEq b0 b' r (hr.trans ha) := by
  intro b' hdetA r hr
  have hprefixSpan0 : ∀ u (hu : u ≤ a), PrefixSpanEq b0 bIns u (hu.trans ha) := by
    intro u hu v
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, fun col => (hc col).trans (Finset.sum_congr rfl fun j _ => by
        have hjlt := j.isLt
        rw [hrows ⟨j.val, by omega⟩ (by dsimp; omega)])⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, fun col => (hc col).trans (Finset.sum_congr rfl fun j _ => by
        have hjlt := j.isLt
        rw [hrows ⟨j.val, by omega⟩ (by dsimp; omega)])⟩
  have hdet0_eq : ∀ u (hu : u ≤ a),
      Hex.GramSchmidt.Int.gramDet bIns u (hu.trans ha) = Hex.GramSchmidt.Int.gramDet b0 u (hu.trans ha) :=
    fun u hu => gramDet_prefix_eq bIns b0 a hrows u (hu.trans ha) hu
  by_cases ha0 : a = 0
  · subst ha0
    have hr0 : r = 0 := by omega
    subst hr0
    exact ⟨by simp [Hex.GramSchmidt.Int.gramDet_zero], fun v => by simp [memPrefixSpan]⟩
  · have ha1 : 1 ≤ a := by omega
    let s0 := Hex.Internal.LLLState.ofBasis bIns
    have hwalk := lllLoop_walk_prefix b0 a ha hlll0 s0
      (HexLLLTheory.LLLState.ofBasis_valid bIns) hindIns hrows
      (Hex.Internal.lllFuel s0) 1 le_rfl ha1
    have hb'_eq : b' = Hex.Internal.lllLoop s0 1 (99 / 100)
        (by norm_num) (by norm_num) le_rfl hk (Hex.Internal.lllFuel s0) := rfl
    rw [hb'_eq, hwalk] at hdetA ⊢
    split_ifs at hdetA ⊢ with hfuel
    · have hdetA' : Hex.GramSchmidt.Int.gramDet
          (Hex.Internal.lllLoop s0 a (99 / 100)
            (by norm_num) (by norm_num) ha1 ha (Hex.Internal.lllFuel s0 - (a - 1))) a ha =
          Hex.GramSchmidt.Int.gramDet s0.b a ha := by
        exact hdetA.trans (hdet0_eq a le_rfl).symm
      have ⟨h1, h2⟩ := lllLoop_ge_preserves_prefix a ha
        (Hex.Internal.lllFuel s0 - (a - 1))
        s0 a ha1 ha le_rfl
        (HexLLLTheory.LLLState.ofBasis_valid bIns) hindIns hdetA' r hr
      exact ⟨h1.trans (hdet0_eq r hr), (hprefixSpan0 r hr).trans h2⟩
    · exact ⟨hdet0_eq r hr, hprefixSpan0 r hr⟩

end HermiteSVP.W4.LllPrefix

#print axioms HermiteSVP.W4.LllPrefix.lllNative_prefix_eq_of_det_eq
