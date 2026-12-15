/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Submission.Vendor.HexLLL.Native
public import Submission.Vendor.HexLLL.Reduced
public import Submission.Vendor.HexLLLTheory.State
public import Submission.Vendor.HexGramSchmidtTheory.Int
public import Submission.Vendor.HexGramSchmidtTheory.Update

set_option autoImplicit true

public section

/-!
Invariants of the executable LLL reducers. The per-step
`Valid`/independence preservation, the potential strict-decrease and fuel
sufficiency, and the loop-invariant induction culminate in the reducedness,
lattice, and rational short-vector theorems for `Hex.lllNative` and
`Hex.lll`.
-/

/-- `Vector.get` is definitionally `getElem` at the index value, so this is `rfl`.
A local restatement avoids depending on a Mathlib lemma name that is not present
in the pinned Mathlib (`vector_get_eq_getElem` post-dates `v4.32.0-rc1-patch1`). -/
private theorem vector_get_eq_getElem {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    v.get i = v[i.1] := rfl

namespace Hex

open Hex.Internal

namespace Matrix

/-- The identity matrix is independent: every executable leading Gram
determinant is positive. Used by benchmarks of
`lll.firstShortVector`, where the identity basis is the degenerate BZ-style
recombination input with all-zero lift coefficients. -/
theorem identity_independent {n : Nat} : (Matrix.identity (R := Int) n).independent := by
  exact GramSchmidt.Int.independent_identity

end Matrix

namespace Internal.LLLState

/-- Size reduction preserves the executable Gram-determinant independence
predicate.  This public theorem lives in the Mathlib-side library so the
Mathlib-free LLL implementation does not expose determinant-bound preservation theorems. -/
theorem sizeReduce_independent (s : LLLState n m) (k : Nat)
    (hind : s.b.independent) (hvalid : s.Valid) (hvalid' : (s.sizeReduce k).Valid) :
    (s.sizeReduce k).b.independent := by
  intro i
  have hd_vec :
      (s.sizeReduce k).d.get ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
        s.d.get ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
    simpa using congrArg
      (fun d : Vector Nat (n + 1) => d.get ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (sizeReduce_d s k)
  have hgram :
      GramSchmidt.Int.gramDet (s.sizeReduce k).b (i.val + 1)
          (Nat.succ_le_of_lt i.isLt) =
        GramSchmidt.Int.gramDet s.b (i.val + 1) (Nat.succ_le_of_lt i.isLt) := by
    rw [← hvalid'.d_eq (i.val + 1) (Nat.succ_lt_succ i.isLt), hd_vec,
      hvalid.d_eq (i.val + 1) (Nat.succ_lt_succ i.isLt)]
  rw [hgram]
  exact hind i

private theorem vector_modify_get_self {α : Type*} {n : Nat}
    (v : Vector α n) (i : Fin n) (f : α → α) :
    (v.modify i.val f).get i = f (v.get i) := by
  unfold Vector.modify
  simp [Vector.get, Array.getElem_modify]

private theorem vector_modify_get_ne {α : Type*} {n : Nat}
    (v : Vector α n) (i : Nat) (f : α → α) (j : Fin n) (h : i ≠ j.val) :
    (v.modify i f).get j = v.get j := by
  unfold Vector.modify
  simp [Vector.get, Array.getElem_modify, h]

/-- Inner foldl in `swapStep`'s `setPrefixFrom`: setting positions `0..km1-1` of a
row to `source[·]`. -/
private def setPrefix (source row : Vector Int n) (km1 : Fin n) : Vector Int n :=
  Fin.foldl km1.val
    (fun row j =>
      let jFin : Fin n := ⟨j.val, Nat.lt_trans j.isLt km1.isLt⟩
      row.set jFin (source.get jFin))
    row

private theorem foldl_set_source_get_eq
    (xs : List (Fin n)) (base source : Vector Int n) (l : Fin n) :
    (xs.foldl (fun row i => row.set i (source.get i)) base).get l =
      if (∃ i ∈ xs, i.val = l.val) then source.get l else base.get l := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases h_xs : ∃ i ∈ xs, i.val = l.val
    · simp [h_xs]
    · by_cases h_xl : x.val = l.val
      · have h_cons : ∃ i ∈ x :: xs, i.val = l.val :=
          ⟨x, List.mem_cons.mpr (Or.inl rfl), h_xl⟩
        have h_xeq : x = l := Fin.eq_of_val_eq h_xl
        subst h_xeq
        simp only [h_xs, ↓reduceIte, h_cons]
        change (base.set x.val (source.get x) x.isLt)[x.val] = _
        exact Vector.getElem_set_self x.isLt
      · have h_cons : ¬ ∃ i ∈ x :: xs, i.val = l.val := by
          rintro ⟨i, hi, hi_l⟩
          rcases List.mem_cons.mp hi with rfl | hxs
          · exact h_xl hi_l
          · exact h_xs ⟨i, hxs, hi_l⟩
        simp only [h_xs, ↓reduceIte, h_cons]
        change (base.set x.val (source.get x) x.isLt)[l.val] = base[l.val]
        exact Vector.getElem_set_ne x.isLt l.isLt h_xl

private theorem foldl_setSource_get_eq
    {kmVal : Nat} (hkm : kmVal ≤ n)
    (source base : Vector Int n) (l : Fin n) :
    ((List.finRange kmVal).foldl
        (fun (row : Vector Int n) (j : Fin kmVal) =>
          let jFin : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkm⟩
          row.set jFin (source.get jFin))
        base).get l =
      if l.val < kmVal then source.get l else base.get l := by
  let cast : Fin kmVal → Fin n :=
    fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkm⟩
  show ((List.finRange kmVal).foldl
        (fun (row : Vector Int n) (j : Fin kmVal) =>
          row.set (cast j) (source.get (cast j)))
        base).get l = _
  rw [show ((List.finRange kmVal).foldl
        (fun (row : Vector Int n) (j : Fin kmVal) =>
          row.set (cast j) (source.get (cast j)))
        base) =
      ((List.finRange kmVal).map cast).foldl
        (fun (row : Vector Int n) (i : Fin n) =>
          row.set i (source.get i))
        base from
      (@List.foldl_map (Fin kmVal) (Fin n) (Vector Int n) cast
        (fun row i => row.set i (source.get i))
        (List.finRange kmVal) base).symm]
  rw [foldl_set_source_get_eq]
  by_cases hlj : l.val < kmVal
  · have hex : ∃ i ∈ (List.finRange kmVal).map cast, i.val = l.val := by
      refine ⟨⟨l.val, Nat.lt_of_lt_of_le hlj hkm⟩, ?_, rfl⟩
      rw [List.mem_map]
      exact ⟨⟨l.val, hlj⟩, List.mem_finRange _, rfl⟩
    rw [ite_eq_left hex, ite_eq_left hlj]
  · have hno : ¬ ∃ i ∈ (List.finRange kmVal).map cast, i.val = l.val := by
      rintro ⟨i, hi_mem, hi_eq⟩
      rw [List.mem_map] at hi_mem
      obtain ⟨l', _, hl'⟩ := hi_mem
      have hcast : (cast l').val = l'.val := rfl
      have : l.val < kmVal := by
        rw [← hi_eq, ← hl', hcast]
        exact l'.isLt
      exact hlj this
    rw [ite_eq_right hno, ite_eq_right hlj]

private theorem setPrefix_get_lt {source row : Vector Int n} {km1 : Fin n}
    (l : Fin n) (hl : l.val < km1.val) :
    (setPrefix source row km1).get l = source.get l := by
  unfold setPrefix
  rw [Fin.foldl_eq_finRange_foldl,
    foldl_setSource_get_eq (Nat.le_of_lt km1.isLt) source row l]
  simp [hl]

/-- Outer foldl in `swapStep` over rows above `k`. The update applied to row `i`
depends only on the original `source` (`s.ν`), not on the accumulator. -/
private theorem foldl_modify_rows_get
    {α : Type*} (k : Nat) (xs : List (Fin n)) (hnd : xs.Nodup)
    (base : Vector α n) (upd : Fin n → α → α) (l : Fin n) :
    (xs.foldl
        (fun (acc : Vector α n) (i : Fin n) =>
          if k < i.val then acc.modify i.val (upd i) else acc) base).get l =
      if (l ∈ xs ∧ k < l.val) then upd l (base.get l) else base.get l := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hxnd : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hkx : k < x.val
    · rw [ite_eq_left hkx]
      rw [ih hxs_nd (base.modify x.val (upd x))]
      by_cases hlx : x.val = l.val
      · have hxeq : x = l := Fin.eq_of_val_eq hlx
        subst hxeq
        have h1 : (x ∈ x :: xs) := List.mem_cons_self
        have h2 : ¬(x ∈ xs) := hxnd
        simp [h1, h2, hkx, vector_modify_get_self]
      · have hl_ne : l ≠ x := fun h => hlx (h ▸ rfl)
        have hxv_ne : x.val ≠ l.val := hlx
        rw [vector_modify_get_ne base x.val (upd x) l hxv_ne]
        have hl_cons_iff : (l ∈ x :: xs) ↔ (l ∈ xs) := by
          constructor
          · intro h
            rcases List.mem_cons.mp h with rfl | h'
            · exact (hl_ne rfl).elim
            · exact h'
          · exact fun h => List.mem_cons.mpr (Or.inr h)
        simp only [hl_cons_iff]
    · rw [ite_eq_right hkx]
      rw [ih hxs_nd base]
      by_cases hxl : x = l
      · subst hxl
        simp [hkx]
      · have hl_cons_iff : (l ∈ x :: xs) ↔ (l ∈ xs) := by
          constructor
          · intro h
            rcases List.mem_cons.mp h with rfl | h'
            · exact (hxl rfl).elim
            · exact h'
          · exact fun h => List.mem_cons.mpr (Or.inr h)
        simp only [hl_cons_iff]

/-- Matrix-row version of `foldl_modify_rows_get`: folding row-`modify`s over a
matrix and reading row `l` is the same as the single conditional update. -/
private theorem foldl_modify_matrix_getRow
    (k : Nat) (xs : List (Fin n)) (hnd : xs.Nodup)
    (base : Hex.Matrix Int n n) (upd : Fin n → Vector Int n → Vector Int n) (l : Fin n) :
    (xs.foldl
        (fun (ν : Hex.Matrix Int n n) (i : Fin n) =>
          if k < i.val then ν.modifyRow i.val (upd i) else ν) base).getRow l =
      if (l ∈ xs ∧ k < l.val) then upd l (base.getRow l) else base.getRow l := by
  have key : ∀ (acc : Hex.Matrix Int n n),
      (xs.foldl
          (fun (ν : Hex.Matrix Int n n) (i : Fin n) =>
            if k < i.val then ν.modifyRow i.val (upd i) else ν) acc).rows =
        xs.foldl
          (fun (a : Vector (Vector Int n) n) (i : Fin n) =>
            if k < i.val then a.modify i.val (upd i) else a) acc.rows := by
    intro acc
    clear hnd
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases hkx : k < x.val
      · rw [ite_eq_left hkx, ite_eq_left hkx,
          ih (acc.modifyRow x.val (upd x)), Hex.Matrix.rows_modifyRow]
      · rw [ite_eq_right hkx, ite_eq_right hkx, ih acc]
  have h := foldl_modify_rows_get k xs hnd base.rows upd l
  rw [← key base] at h
  simpa [vector_get_eq_getElem, Hex.Matrix.getElem_rows] using h

/-- Field projections through `swapStep`'s `0 < k < n` branch. -/
private theorem swapStep_b_eq (s : LLLState n m) (k : Nat) (hk : k < n) (hk0 : 0 < k) :
    (s.swapStep k).b = GramSchmidt.Int.adjacentSwap s.b ⟨k, hk⟩ hk0 := by
  unfold swapStep
  rw [dite_eq_left hk, dite_eq_left hk0]

theorem swapStep_valid (s : LLLState n m) (k : Nat)
    (hind : s.b.independent) (hvalid : s.Valid) :
    (s.swapStep k).Valid := by
  unfold swapStep
  by_cases hk : k < n
  · rw [dite_eq_left hk]
    by_cases hk0 : 0 < k
    · rw [dite_eq_left hk0]
      set kFin : Fin n := ⟨k, hk⟩ with hkFin_def
      set km1 : Fin n := GramSchmidt.prevRow kFin hk0 with hkm1_def
      have hkFinVal : kFin.val = k := rfl
      have hkm1Val : km1.val = k - 1 := by
        simp [hkm1_def, GramSchmidt.prevRow, hkFinVal]
      have hkm1 : km1.val + 1 = k := by omega
      have hkm1_lt_k : km1.val < k := by omega
      have hdk_pos : 0 < GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) := by
        have := hind ⟨km1.val, Nat.lt_trans hkm1_lt_k hk⟩
        simpa [hkm1] using this
      have hdk_ne_zero :
          GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) ≠ 0 := Nat.pos_iff_ne_zero.mp hdk_pos
      -- Common shorthand for the per-state quantities.
      set B : Int := (s.ν.getRow kFin).get km1 with hB_def
      set dkPrev : Nat := s.d.get ⟨km1.val, Nat.lt_succ_of_lt km1.isLt⟩ with hdkPrev_def
      set dk : Nat := s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩ with hdk_def
      set dkNext : Nat := s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩ with hdkNext_def
      -- Bridge the let-bound `dk_*` quantities to gramDet via `hvalid`.
      have hdkPrev_eq :
          dkPrev = GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt km1.isLt) := by
        simpa using hvalid.d_eq km1.val (Nat.lt_succ_of_lt km1.isLt)
      have hdk_eq :
          dk = GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) := by
        simpa using hvalid.d_eq k (Nat.lt_succ_of_lt hk)
      have hdkNext_eq :
          dkNext = GramSchmidt.Int.gramDet s.b (k + 1) (Nat.succ_le_of_lt hk) := by
        simpa using hvalid.d_eq (k + 1) (Nat.succ_lt_succ hk)
      have hB_eq :
          B = GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) kFin km1 := by
        rw [hB_def]
        simpa [GramSchmidt.entry, Matrix.row, vector_get_eq_getElem] using
          hvalid.ν_eq kFin.val km1.val kFin.isLt km1.isLt (by omega)
      have hdk_kFin_ne_zero :
          GramSchmidt.Int.gramDet s.b kFin.val (Nat.le_of_lt kFin.isLt) ≠ 0 := by
        change GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) ≠ 0
        exact hdk_ne_zero
      -- Cache the adjacent-swap pivot identity to use in d_eq + ν_eq.
      have hgramPivot :=
        GramSchmidt.Int.gramDet_adjacentSwap_pivot s.b kFin hk0 hdk_kFin_ne_zero
      have hkm1_lt_n : km1.val < n := km1.isLt
      have hkm1_le_n : km1.val ≤ n := Nat.le_of_lt km1.isLt
      -- Pre-compute the "upd" function used in the outer foldl, so we can apply
      -- `foldl_modify_rows_get`. The body matches the foldl in `swapStep`,
      -- which destructures `pairs.get i = ((s.ν.getRow i).get kFin, (s.ν.getRow i).get km1)`
      -- in the `k < i.val` branch (see `hpairs_at` below).
      let pairs : Vector (Int × Int) n :=
        Vector.ofFn fun i =>
          if _ : k < i.val then ((s.ν.getRow i).get kFin, (s.ν.getRow i).get km1)
          else (0, 0)
      let upd : Fin n → Vector Int n → Vector Int n :=
        fun i row =>
          let prev :=
            (Int.ofNat dkPrev * (pairs.get i).1 + B * (pairs.get i).2) / Int.ofNat dk
          let curr :=
            (Int.ofNat dkNext * (pairs.get i).2 - B * (pairs.get i).1) / Int.ofNat dk
          (row.set km1 prev).set kFin curr
      have hpairs_at : ∀ (i : Fin n), k < i.val →
          pairs.get i = ((s.ν.getRow i).get kFin, (s.ν.getRow i).get km1) := by
        intro i hi
        show (Vector.ofFn _)[i.1] = _
        rw [Vector.getElem_ofFn]
        exact dite_eq_left hi
      have hkm1_ne_kFin : km1 ≠ kFin := by
        intro h; rw [h] at hkm1_lt_k; omega
      have hkm1_val_ne_kFin : km1.val ≠ kFin.val := fun h =>
        hkm1_ne_kFin (Fin.eq_of_val_eq h)
      refine ⟨?_, ?_⟩
      · -- ν_eq: case-split on (i, j) relative to km1 and k.
        intro i j hi hj hji
        set b' : Hex.Matrix Int n m := GramSchmidt.Int.adjacentSwap s.b kFin hk0 with hb'_def
        set iFin : Fin n := ⟨i, hi⟩ with hiFin_def
        set jFin : Fin n := ⟨j, hj⟩ with hjFin_def
        have hjiFin : jFin.val < iFin.val := hji
        -- Define the abbreviations for the inner foldl base, so we can use
        -- per-row characterization lemmas without copying expressions.
        set νRowsSwapped : Hex.Matrix Int n n :=
          (s.ν.modifyRow km1.val (setPrefix (s.ν.getRow kFin) · km1)).modifyRow kFin.val
            (setPrefix (s.ν.getRow km1) · km1) with hνRows_def
        set νPivot : Hex.Matrix Int n n := νRowsSwapped.modifyRow kFin.val (·.set km1 B)
          with hνPivot_def
        -- Fold the goal's outer `ν'` loop over the opaque `νPivot` base, then
        -- convert only that outer `Fin.foldl n` to `List.finRange` for
        -- `foldl_modify_matrix_getRow`. The inner `setPrefix` folds live inside
        -- `νPivot` and stay as `Fin.foldl`, matching its definition.
        show
          ((Fin.foldl n
              (fun (ν : Hex.Matrix Int n n) (i : Fin n) =>
                if _ : k < i.val then
                  ν.modifyRow i.val (upd i)
                else ν)
              νPivot).getRow iFin).get jFin =
            ((GramSchmidt.Int.scaledCoeffs b').getRow iFin).get jFin
        rw [Fin.foldl_eq_finRange_foldl]
        have hν'_get :
            ((List.finRange n).foldl
                (fun (ν : Hex.Matrix Int n n) (i : Fin n) =>
                  if k < i.val then ν.modifyRow i.val (upd i) else ν)
                νPivot).getRow iFin =
              if k < iFin.val then upd iFin (νPivot.getRow iFin) else νPivot.getRow iFin := by
          have := foldl_modify_matrix_getRow (n := n) k
            (List.finRange n) (List.nodup_finRange n) νPivot upd iFin
          simp [List.mem_finRange] at this
          exact this
        -- Bridge `if _ : ...` (`dite`) to `if ...` (`ite`).
        have hbody_eq :
            (fun (ν : Hex.Matrix Int n n) (i : Fin n) =>
                if _ : k < i.val then ν.modifyRow i.val (upd i) else ν) =
              (fun (ν : Hex.Matrix Int n n) (i : Fin n) =>
                if k < i.val then ν.modifyRow i.val (upd i) else ν) := by
          funext ν i
          split <;> rfl
        rw [hbody_eq, hν'_get]
        -- Helper: evaluate νRowsSwapped.getRow at a given row.
        have hνRows_get_ne :
            ∀ (l : Fin n), l.val ≠ km1.val → l.val ≠ kFin.val →
              νRowsSwapped.getRow l = s.ν.getRow l := by
          intro l hl_km1 hl_kFin
          rw [hνRows_def, Hex.Matrix.getRow_modifyRow_ne _ kFin.val _ l (fun h => hl_kFin h.symm),
            Hex.Matrix.getRow_modifyRow_ne _ km1.val _ l (fun h => hl_km1 h.symm)]
        have hνRows_get_km1 : νRowsSwapped.getRow km1 = setPrefix (s.ν.getRow kFin) (s.ν.getRow km1) km1 := by
          rw [hνRows_def, Hex.Matrix.getRow_modifyRow_ne _ kFin.val _ km1 (fun h => hkm1_val_ne_kFin h.symm)]
          exact Hex.Matrix.getRow_modifyRow_self _ km1 _
        have hνRows_get_kFin :
            νRowsSwapped.getRow kFin = setPrefix (s.ν.getRow km1) (s.ν.getRow kFin) km1 := by
          rw [hνRows_def, Hex.Matrix.getRow_modifyRow_self _ kFin _,
            Hex.Matrix.getRow_modifyRow_ne _ km1.val _ kFin hkm1_val_ne_kFin]
        -- Evaluate νPivot.get.
        have hνPivot_get_ne :
            ∀ (l : Fin n), l.val ≠ kFin.val → νPivot.getRow l = νRowsSwapped.getRow l := by
          intro l hl_kFin
          rw [hνPivot_def]
          exact Hex.Matrix.getRow_modifyRow_ne _ kFin.val _ l (fun h => hl_kFin h.symm)
        have hνPivot_get_kFin :
            νPivot.getRow kFin = (νRowsSwapped.getRow kFin).set km1.val B hkm1_lt_n := by
          rw [hνPivot_def]
          exact Hex.Matrix.getRow_modifyRow_self _ kFin _
        -- Cache the `Valid` bridge from ν entries to scaledCoeffs.
        have hν_eq := hvalid.ν_eq
        -- Now case analysis on iFin's position.
        by_cases hki : k < iFin.val
        · -- Case D: k < iFin.val. ν' = upd iFin (νPivot.getRow iFin) and iFin ≠ km1, ≠ kFin.
          rw [ite_eq_left hki]
          have hi_ne_km1 : iFin.val ≠ km1.val := by
            have : iFin.val > km1.val := by omega
            omega
          have hi_ne_kFin : iFin.val ≠ kFin.val := by
            have : iFin.val > kFin.val := hki
            omega
          rw [hνPivot_get_ne iFin hi_ne_kFin, hνRows_get_ne iFin hi_ne_km1 hi_ne_kFin]
          -- Now LHS = (upd iFin (s.ν.getRow iFin)).get jFin. Unfold `upd` to expose
          -- the `pairs.get iFin` reference, then substitute it with its explicit
          -- value (valid since `k < iFin.val` in this branch).
          show ((let prev := (Int.ofNat dkPrev * (pairs.get iFin).1 +
                              B * (pairs.get iFin).2) / Int.ofNat dk
                 let curr := (Int.ofNat dkNext * (pairs.get iFin).2 -
                              B * (pairs.get iFin).1) / Int.ofNat dk
                 ((s.ν.getRow iFin).set km1 prev).set kFin curr).get jFin) =
            ((GramSchmidt.Int.scaledCoeffs b').getRow iFin).get jFin
          rw [show pairs.get iFin = ((s.ν.getRow iFin).get kFin, (s.ν.getRow iFin).get km1)
              from hpairs_at iFin hki]
          show ((((s.ν.getRow iFin).set km1.val
                ((Int.ofNat dkPrev * (s.ν.getRow iFin).get kFin +
                    B * (s.ν.getRow iFin).get km1) /
                  Int.ofNat dk) hkm1_lt_n).set kFin.val
              ((Int.ofNat dkNext * (s.ν.getRow iFin).get km1 -
                  B * (s.ν.getRow iFin).get kFin) /
                Int.ofNat dk) hk).get jFin) =
            ((GramSchmidt.Int.scaledCoeffs b').getRow iFin).get jFin
          -- Bridge `s.ν.getRow iFin .get k(Fin/m1)` to `scaledCoeffs s.b ...` for the
          -- two pivot columns used by the formulas.
          have hν_at_kFin :
              (s.ν.getRow iFin).get kFin =
                GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) iFin kFin := by
            have := hν_eq iFin.val kFin.val iFin.isLt kFin.isLt
              (by rw [hkFinVal]; exact hki)
            simpa [GramSchmidt.entry, Matrix.row, vector_get_eq_getElem] using this
          have hν_at_km1 :
              (s.ν.getRow iFin).get km1 =
                GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) iFin km1 := by
            have hkm1_lt_i : km1.val < iFin.val := by omega
            have := hν_eq iFin.val km1.val iFin.isLt km1.isLt hkm1_lt_i
            simpa [GramSchmidt.entry, Matrix.row, vector_get_eq_getElem] using this
          by_cases hjk : jFin.val = kFin.val
          · -- D2: jFin = kFin. Outer .set kFin curr_i applies.
            rw [show jFin = kFin from Fin.eq_of_val_eq hjk]
            show ((((s.ν.getRow iFin).set km1.val _ hkm1_lt_n).set kFin.val _ hk).get kFin) = _
            rw [show ∀ (xs : Vector Int n) (x : Int),
                      (xs.set kFin.val x hk).get kFin = x from
                  fun xs x => Vector.getElem_set_self hk]
            rw [hdkNext_eq, hdk_eq, hB_eq, hν_at_kFin, hν_at_km1]
            have hsc := GramSchmidt.Int.scaledCoeffs_adjacentSwap_above_curr s.b kFin hk0
              iFin hki hdk_kFin_ne_zero
            change _ = GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs b') iFin kFin
            rw [hsc]
            unfold GramSchmidt.Int.adjacentSwapScaledCoeffAboveCurrNumerator
                  GramSchmidt.Int.adjacentSwapDenom
                  GramSchmidt.Int.adjacentSwapPivotCoeff
            rfl
          · by_cases hjkm1 : jFin.val = km1.val
            · -- D1: jFin = km1. Outer .set kFin doesn't affect km1; inner .set km1 prev_i applies.
              rw [show jFin = km1 from Fin.eq_of_val_eq hjkm1]
              have hkFin_ne_km1 : kFin.val ≠ km1.val := fun h => hkm1_val_ne_kFin h.symm
              show ((((s.ν.getRow iFin).set km1.val _ hkm1_lt_n).set kFin.val _ hk).get km1) = _
              rw [show ((((s.ν.getRow iFin).set km1.val _ hkm1_lt_n).set kFin.val _ hk).get km1) =
                    (((s.ν.getRow iFin).set km1.val _ hkm1_lt_n).get km1) from
                  Vector.getElem_set_ne (h := hkFin_ne_km1) _ km1.isLt]
              rw [show (((s.ν.getRow iFin).set km1.val _ hkm1_lt_n).get km1) = _ from
                  Vector.getElem_set_self hkm1_lt_n]
              rw [hdkPrev_eq, hdk_eq, hB_eq, hν_at_kFin, hν_at_km1]
              have hsc := GramSchmidt.Int.scaledCoeffs_adjacentSwap_above_prev s.b kFin hk0
                iFin hki hdk_kFin_ne_zero
              change _ = GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs b') iFin
                (GramSchmidt.prevRow kFin hk0)
              rw [hsc]
              unfold GramSchmidt.Int.adjacentSwapScaledCoeffAbovePrevNumerator
                    GramSchmidt.Int.adjacentSwapDenom
                    GramSchmidt.Int.adjacentSwapPivotCoeff
              rfl
            · -- D3: jFin ≠ km1, ≠ kFin. Both .sets miss jFin.
              have hkFin_ne_jFin : kFin.val ≠ jFin.val := fun h => hjk h.symm
              have hkm1_ne_jFin : km1.val ≠ jFin.val := fun h => hjkm1 h.symm
              show ((((s.ν.getRow iFin).set km1.val _ hkm1_lt_n).set kFin.val _ hk).get jFin) = _
              rw [show ((((s.ν.getRow iFin).set km1.val _ hkm1_lt_n).set kFin.val _ hk).get jFin) =
                    (((s.ν.getRow iFin).set km1.val _ hkm1_lt_n).get jFin) from
                  Vector.getElem_set_ne (h := hkFin_ne_jFin) _ jFin.isLt]
              rw [show (((s.ν.getRow iFin).set km1.val _ hkm1_lt_n).get jFin) = _ from
                  Vector.getElem_set_ne (h := hkm1_ne_jFin) _ jFin.isLt]
              have hν := hν_eq iFin.val jFin.val iFin.isLt jFin.isLt hjiFin
              by_cases hj_lt_km1 : jFin.val < km1.val
              · -- jFin below km1.
                have hsc :=
                  GramSchmidt.Int.scaledCoeffs_adjacentSwap_above_low s.b kFin hk0 iFin jFin
                    hki (by rw [hkFinVal]; omega)
                show (s.ν.getRow iFin)[jFin.val] = _
                calc (s.ν.getRow iFin)[jFin.val]
                    = ((GramSchmidt.Int.scaledCoeffs s.b).getRow iFin).get jFin := hν
                  _ = ((GramSchmidt.Int.scaledCoeffs b').getRow iFin).get jFin := by
                        simpa [GramSchmidt.entry, Matrix.row, vector_get_eq_getElem] using hsc.symm
              · -- jFin above kFin.
                have hj_gt_k : kFin.val < jFin.val := by
                  rw [hkFinVal]; rw [hkm1Val] at hj_lt_km1; omega
                have hsc :=
                  GramSchmidt.Int.scaledCoeffs_adjacentSwap_above_high s.b kFin hk0 iFin jFin
                    hki hj_gt_k hjiFin
                show (s.ν.getRow iFin)[jFin.val] = _
                calc (s.ν.getRow iFin)[jFin.val]
                    = ((GramSchmidt.Int.scaledCoeffs s.b).getRow iFin).get jFin := hν
                  _ = ((GramSchmidt.Int.scaledCoeffs b').getRow iFin).get jFin := by
                        simpa [GramSchmidt.entry, Matrix.row, vector_get_eq_getElem] using hsc.symm
        · -- Cases A/B/C: iFin.val ≤ k.
          rw [ite_eq_right hki]
          have hki : iFin.val ≤ k := Nat.le_of_not_lt hki
          by_cases hi_eq_k : iFin.val = kFin.val
          · -- Case C: iFin = kFin.
            have hi_eq : iFin = kFin := Fin.eq_of_val_eq hi_eq_k
            rw [hi_eq, hνPivot_get_kFin]
            -- Subcase: jFin = km1 or not.
            by_cases hj_eq_km1 : jFin.val = km1.val
            · -- C1: jFin = km1. The .set km1 B applies.
              have hj_eq : jFin = km1 := Fin.eq_of_val_eq hj_eq_km1
              rw [hj_eq,
                show ((νRowsSwapped.getRow kFin).set km1.val B hkm1_lt_n).get km1 = B from
                    Vector.getElem_set_self km1.isLt]
              -- B = scaledCoeffs b' kFin km1 via hB_eq + scaledCoeffs_adjacentSwap_pivot.
              have hsc := GramSchmidt.Int.scaledCoeffs_adjacentSwap_pivot s.b kFin hk0
              show B = ((GramSchmidt.Int.scaledCoeffs b').getRow kFin).get km1
              calc B = GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) kFin km1 := hB_eq
                _ = ((GramSchmidt.Int.scaledCoeffs s.b).getRow kFin).get km1 := rfl
                _ = ((GramSchmidt.Int.scaledCoeffs b').getRow kFin).get km1 := by
                      have := hsc
                      simp [GramSchmidt.entry, Matrix.row] at this
                      exact this.symm
            · -- C2: jFin.val ≠ km1.val ⇒ jFin.val < km1.val (since jFin.val < k = kFin.val).
              have hj_lt_kFin : jFin.val < kFin.val := by
                rw [← hi_eq_k]; exact hjiFin
              have hj_lt_km1 : jFin.val < km1.val := by
                have : jFin.val < k := by rw [hkFinVal] at hj_lt_kFin; exact hj_lt_kFin
                omega
              have hj_succ_lt_k : jFin.val + 1 < k := by omega
              have hj_ne_km1 : km1.val ≠ jFin.val := fun h => hj_eq_km1 h.symm
              rw [show ((νRowsSwapped.getRow kFin).set km1.val B hkm1_lt_n).get jFin = _ from
                    Vector.getElem_set_ne (h := hj_ne_km1) _ jFin.isLt]
              rw [hνRows_get_kFin]
              change (setPrefix (s.ν.getRow km1) (s.ν.getRow kFin) km1).get jFin = _
              rw [setPrefix_get_lt jFin hj_lt_km1]
              have hν := hν_eq km1.val jFin.val km1.isLt jFin.isLt hj_lt_km1
              have hsc :=
                GramSchmidt.Int.scaledCoeffs_adjacentSwap_lower_curr s.b kFin hk0 jFin
                  (by rw [hkFinVal]; exact hj_succ_lt_k)
              show (s.ν.getRow km1).get jFin =
                ((GramSchmidt.Int.scaledCoeffs b').getRow kFin).get jFin
              calc (s.ν.getRow km1).get jFin
                  = ((GramSchmidt.Int.scaledCoeffs s.b).getRow km1).get jFin := hν
                _ = ((GramSchmidt.Int.scaledCoeffs b').getRow kFin).get jFin := by
                      simpa [GramSchmidt.entry, Matrix.row, vector_get_eq_getElem] using hsc.symm
          · -- iFin.val < k.
            have hi_lt_k : iFin.val < kFin.val := lt_of_le_of_ne hki hi_eq_k
            by_cases hi_eq_km1 : iFin.val = km1.val
            · -- Case B: iFin = km1.
              have hi_eq : iFin = km1 := Fin.eq_of_val_eq hi_eq_km1
              have hi_ne_kFin : iFin.val ≠ kFin.val := by
                rw [hi_eq_km1, hkFinVal]; omega
              have hj_lt_km1 : jFin.val < km1.val := by
                have : jFin.val < iFin.val := hjiFin
                omega
              have hj_succ_lt_k : jFin.val + 1 < k := by omega
              have hj_lt_kFin : jFin.val < kFin.val := by rw [hkFinVal]; omega
              rw [hνPivot_get_ne iFin hi_ne_kFin, hi_eq, hνRows_get_km1,
                  setPrefix_get_lt (km1 := km1) jFin hj_lt_km1]
              have hν := hν_eq kFin.val jFin.val kFin.isLt jFin.isLt hj_lt_kFin
              have hsc :=
                GramSchmidt.Int.scaledCoeffs_adjacentSwap_lower_prev s.b kFin hk0 jFin
                  (by rw [hkFinVal]; exact hj_succ_lt_k)
              -- The lemma uses `GramSchmidt.entry`, which is `(M.row _)[_]`;
              -- our goal uses `(M.getRow _).get _`. Bridge via simp.
              show (s.ν.getRow kFin).get jFin =
                ((GramSchmidt.Int.scaledCoeffs b').getRow km1).get jFin
              calc (s.ν.getRow kFin).get jFin
                  = ((GramSchmidt.Int.scaledCoeffs s.b).getRow kFin).get jFin := hν
                _ = ((GramSchmidt.Int.scaledCoeffs b').getRow km1).get jFin := by
                      simpa [GramSchmidt.entry, Matrix.row, vector_get_eq_getElem] using hsc.symm
            · -- Case A: iFin.val < km1.val.
              have hi_lt_km1 : iFin.val < km1.val := by omega
              have hi_ne_km1 : iFin.val ≠ km1.val := Nat.ne_of_lt hi_lt_km1
              have hi_ne_kFin : iFin.val ≠ kFin.val := by
                rw [hkFinVal]; omega
              rw [hνPivot_get_ne iFin hi_ne_kFin, hνRows_get_ne iFin hi_ne_km1 hi_ne_kFin]
              -- LHS = (s.ν.getRow iFin).get jFin. Bridge through Valid then
              -- scaledCoeffs_adjacentSwap_before.
              have hν := hν_eq iFin.val jFin.val iFin.isLt jFin.isLt hjiFin
              have hsc :=
                GramSchmidt.Int.scaledCoeffs_adjacentSwap_before s.b kFin hk0 iFin jFin
                  (by rw [hkFinVal]; omega) hjiFin
              -- The goal is `(s.ν[iFin])[jFin] = scaledCoeffs b' [iFin][jFin]`.
              show (s.ν.getRow iFin).get jFin =
                ((GramSchmidt.Int.scaledCoeffs b').getRow iFin).get jFin
              calc (s.ν.getRow iFin).get jFin
                  = ((GramSchmidt.Int.scaledCoeffs s.b).getRow iFin).get jFin := hν
                _ = ((GramSchmidt.Int.scaledCoeffs b').getRow iFin).get jFin := hsc.symm
      · -- d_eq: case-split on whether i = k.
        intro i hi
        change
          (s.d.set k (Int.toNat
              ((Int.ofNat dkNext * Int.ofNat dkPrev + B ^ 2) / Int.ofNat dk))
            (Nat.lt_succ_of_lt hk)).get ⟨i, hi⟩ =
            GramSchmidt.Int.gramDet (GramSchmidt.Int.adjacentSwap s.b kFin hk0) i
              (Nat.le_of_lt_succ hi)
        by_cases hik : i = k
        · subst hik
          rw [show (s.d.set i _ (Nat.lt_succ_of_lt hk)).get ⟨i, hi⟩ = _ from
                Vector.getElem_set_self (xs := s.d) hi]
          rw [hdkNext_eq, hdkPrev_eq, hdk_eq, hB_eq]
          have hgramPivot' := hgramPivot
          dsimp only at hgramPivot'
          -- Normalise `Int.ofNat` ↔ `↑` to align with `hgramPivot'`.
          show
            ((((GramSchmidt.Int.gramDet s.b (i + 1) (Nat.succ_le_of_lt hk) : Nat) : Int) *
                  ((GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt km1.isLt) : Nat) : Int) +
                GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) kFin km1 ^ 2) /
                ((GramSchmidt.Int.gramDet s.b i (Nat.le_of_lt hk) : Nat) : Int)).toNat =
              GramSchmidt.Int.gramDet (GramSchmidt.Int.adjacentSwap s.b kFin hk0) i
                (Nat.le_of_lt_succ hi)
          rw [← hgramPivot']
          exact Int.toNat_natCast _
        · rw [show (s.d.set k _ (Nat.lt_succ_of_lt hk)).get ⟨i, hi⟩ = _ from
                Vector.getElem_set_ne (h := fun h => hik h.symm) (xs := s.d) _ hi]
          have hvalid_d := hvalid.d_eq i hi
          change s.d.get ⟨i, hi⟩ =
            GramSchmidt.Int.gramDet (GramSchmidt.Int.adjacentSwap s.b kFin hk0) i
              (Nat.le_of_lt_succ hi)
          rw [hvalid_d]
          exact (GramSchmidt.Int.gramDet_adjacentSwap_of_ne s.b kFin hk0 i
                  (Nat.le_of_lt_succ hi) hik).symm
    · rw [dite_eq_right hk0]
      exact hvalid
  · rw [dite_eq_right hk]
    exact hvalid

/-- Adjacent swap preserves the executable Gram-determinant independence
predicate.  Mirrors `sizeReduce_independent` for the swap step of the LLL
inner loop. -/
theorem swapStep_independent (s : LLLState n m) (k : Nat)
    (hind : s.b.independent) (_hvalid : s.Valid) (hk0 : 0 < k) (hk : k < n) :
    (s.swapStep k).b.independent := by
  rw [swapStep_b_eq s k hk hk0]
  intro t
  let kFin : Fin n := ⟨k, hk⟩
  let km1 : Fin n := GramSchmidt.prevRow kFin hk0
  have hkFinVal : kFin.val = k := rfl
  have hkm1Val : km1.val = k - 1 := by
    show (GramSchmidt.prevRow kFin hk0).val = k - 1
    dsimp [GramSchmidt.prevRow]
  have hkm1 : km1.val + 1 = k := by omega
  have hkm1_lt_k : km1.val < k := by omega
  have hdk_pos : 0 < GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) := by
    have h := hind ⟨km1.val, Nat.lt_trans hkm1_lt_k hk⟩
    rw [GramSchmidt.Int.gramDet_subst_val s.b k (km1.val + 1) (Nat.le_of_lt hk)
        (Nat.succ_le_of_lt (Nat.lt_trans hkm1_lt_k hk)) hkm1.symm]
    exact h
  have hdkNext_pos :
      0 < GramSchmidt.Int.gramDet s.b (k + 1) (Nat.succ_le_of_lt hk) := hind kFin
  have hdkm1_pos :
      0 < GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt km1.isLt) := by
    by_cases hkm1_zero : km1.val = 0
    · -- For an empty prefix, gramDet = 1 by definition.
      rw [GramSchmidt.Int.gramDet_subst_val s.b km1.val 0 (Nat.le_of_lt km1.isLt)
          (Nat.zero_le n) hkm1_zero, GramSchmidt.Int.gramDet_zero]
      exact Nat.zero_lt_one
    · have hpos : 0 < km1.val := Nat.pos_of_ne_zero hkm1_zero
      have h := hind ⟨km1.val - 1, Nat.lt_trans
        (Nat.sub_lt hpos Nat.zero_lt_one) km1.isLt⟩
      rw [GramSchmidt.Int.gramDet_subst_val s.b km1.val (km1.val - 1 + 1)
          (Nat.le_of_lt km1.isLt)
          (Nat.succ_le_of_lt (Nat.lt_trans (Nat.sub_lt hpos Nat.zero_lt_one) km1.isLt))
          (Nat.succ_pred_eq_of_pos hpos).symm]
      exact h
  by_cases hne : t.val + 1 = k
  · -- Pivot case: t.val = k - 1, gramDet b' k > 0 via gramDet_adjacentSwap_pivot.
    have hdk_ne_zero :
        GramSchmidt.Int.gramDet s.b kFin.val (Nat.le_of_lt kFin.isLt) ≠ 0 :=
      Nat.pos_iff_ne_zero.mp hdk_pos
    have hgramPivot :=
      GramSchmidt.Int.gramDet_adjacentSwap_pivot s.b kFin hk0 hdk_ne_zero
    have hdvd :=
      GramSchmidt.Int.adjacentSwap_gramDetNumerator_dvd s.b kFin hk0 hdk_ne_zero
    -- Reduce the goal to `0 < gramDet b' k` (Nat) via index substitution.
    rw [GramSchmidt.Int.gramDet_subst_val (GramSchmidt.Int.adjacentSwap s.b ⟨k, hk⟩ hk0)
        (t.val + 1) k (Nat.succ_le_of_lt t.isLt) (Nat.le_of_lt hk) hne]
    -- Cast to Int and use hgramPivot.
    suffices h : (0 : Int) < ((GramSchmidt.Int.gramDet
        (GramSchmidt.Int.adjacentSwap s.b kFin hk0) k
        (Nat.le_of_lt hk) : Nat) : Int) by
      exact_mod_cast h
    rw [hgramPivot]
    -- Now goal: 0 < (num : Int) / (denom : Int).
    have hdenom_pos :
        (0 : Int) < ((GramSchmidt.Int.gramDet s.b kFin.val
            (Nat.le_of_lt kFin.isLt) : Nat) : Int) := by exact_mod_cast hdk_pos
    have hnum_pos :
        (0 : Int) < (((GramSchmidt.Int.gramDet s.b (kFin.val + 1)
              (Nat.succ_le_of_lt kFin.isLt) : Nat) : Int) *
            ((GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt km1.isLt) : Nat) : Int) +
          GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) kFin km1 ^ 2) := by
      have hprod_pos :
          (0 : Int) < ((GramSchmidt.Int.gramDet s.b (kFin.val + 1)
              (Nat.succ_le_of_lt kFin.isLt) : Nat) : Int) *
            ((GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt km1.isLt) : Nat) : Int) :=
        Int.mul_pos (by exact_mod_cast hdkNext_pos) (by exact_mod_cast hdkm1_pos)
      have hsq_nn :
          (0 : Int) ≤ GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) kFin km1 ^ 2 :=
        sq_nonneg _
      linarith
    rcases hdvd with ⟨q, hq⟩
    -- hq : adjacentSwapGramDetNumerator = denom * q
    -- After substitution: 0 < (denom * q) / denom = q. Combined with denom > 0 and num > 0, q > 0.
    have hnum_eq :
        ((GramSchmidt.Int.gramDet s.b (kFin.val + 1)
              (Nat.succ_le_of_lt kFin.isLt) : Nat) : Int) *
            ((GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt km1.isLt) : Nat) : Int) +
          GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) kFin km1 ^ 2 =
        ((GramSchmidt.Int.gramDet s.b kFin.val (Nat.le_of_lt kFin.isLt) : Nat) : Int) * q := by
      have := hq
      unfold GramSchmidt.Int.adjacentSwapGramDetNumerator
            GramSchmidt.Int.adjacentSwapDenom
            GramSchmidt.Int.adjacentSwapPivotCoeff at this
      exact this
    rw [hnum_eq, Int.mul_ediv_cancel_left _ (by linarith :
        ((GramSchmidt.Int.gramDet s.b kFin.val (Nat.le_of_lt kFin.isLt) : Nat) : Int) ≠ 0)]
    -- Now need: 0 < q. Use that denom * q > 0 and denom > 0.
    have hdq_pos :
        (0 : Int) < ((GramSchmidt.Int.gramDet s.b kFin.val
            (Nat.le_of_lt kFin.isLt) : Nat) : Int) * q := by
      rw [← hnum_eq]; exact hnum_pos
    exact (mul_pos_iff_of_pos_left hdenom_pos).mp hdq_pos
  · -- Non-pivot case.
    have hbridge := GramSchmidt.Int.gramDet_adjacentSwap_of_ne s.b kFin hk0 (t.val + 1)
      (Nat.succ_le_of_lt t.isLt) hne
    rw [hbridge]
    exact hind t

/-! # Prefix LLL invariants under `swapStep`

For row indices strictly below `k - 1`, both the Gram-Schmidt basis row and
the rational coefficient entries are preserved by `swapStep s k`, because
the swap only touches rows `k - 1` and `k`. These prefix lemmas package
that observation as the building blocks for the `prefixLLLReduced`
preservation corollary below. -/

/-- For `i + 1 < k`, the squared norm of the `i`-th Gram-Schmidt basis row
is unchanged by `swapStep s k`. -/
theorem swapStep_basisNormSq_below (s : LLLState n m) (k : Nat) (hk : k < n)
    (hk0 : 0 < k) (i : Nat) (hi : i + 1 < k) :
    LLLCore.basisNormSq (GramSchmidt.Int.basis (s.swapStep k).b)
        ⟨i, Nat.lt_of_succ_lt (Nat.lt_trans hi hk)⟩ =
      LLLCore.basisNormSq (GramSchmidt.Int.basis s.b)
        ⟨i, Nat.lt_of_succ_lt (Nat.lt_trans hi hk)⟩ := by
  rw [swapStep_b_eq s k hk hk0]
  unfold LLLCore.basisNormSq
  rw [GramSchmidt.Int.basis_adjacentSwap_of_lt s.b ⟨k, hk⟩ hk0
        ⟨i, Nat.lt_of_succ_lt (Nat.lt_trans hi hk)⟩ hi]

/-- For `j < i` and `i + 1 < k`, the rational Gram-Schmidt coefficient at
position `(i, j)` is unchanged by `swapStep s k`. -/
theorem swapStep_coeffs_below (s : LLLState n m) (k : Nat) (hk : k < n)
    (hk0 : 0 < k) (i j : Nat) (hi : i + 1 < k) (hji : j < i) :
    (GramSchmidt.Int.coeffs (s.swapStep k).b)[(⟨i, Nat.lt_of_succ_lt
          (Nat.lt_trans hi hk)⟩ : Fin n)][(⟨j, Nat.lt_trans hji
            (Nat.lt_of_succ_lt (Nat.lt_trans hi hk))⟩ : Fin n)] =
      (GramSchmidt.Int.coeffs s.b)[(⟨i, Nat.lt_of_succ_lt
          (Nat.lt_trans hi hk)⟩ : Fin n)][(⟨j, Nat.lt_trans hji
            (Nat.lt_of_succ_lt (Nat.lt_trans hi hk))⟩ : Fin n)] := by
  rw [swapStep_b_eq s k hk hk0]
  set kFin : Fin n := ⟨k, hk⟩ with hkFin_def
  set km1 : Fin n := GramSchmidt.prevRow kFin hk0 with hkm1_def
  have hkm1_succ : km1.val + 1 = kFin.val := by
    simp [km1, GramSchmidt.prevRow, kFin]; omega
  have hikm1 : i < k