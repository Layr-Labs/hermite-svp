import Submission.W4.W4LllPrefix

/-!
# Wave-4 LLL Suffix Preservation Lemma (`lllNative_suffix_eq_of_det_eq`)

Symmetric counterpart to `W4LllPrefix.lllNative_prefix_eq_of_det_eq`:
If `b0 : Hex.Matrix Int k k` is `(99/100, 1/2)`-LLL-reduced, `bIns` is independent and agrees
with `b0` in `gramDet` and `PrefixSpanEq` at every `r ≥ cut`, and `b' := Hex.lllNative bIns (99/100)`
satisfies `gramDet b' cut = gramDet b0 cut` (no `99/100` drop at `cut`), then EVERY suffix `r ≥ cut`
satisfies:
  `gramDet b' r = gramDet b0 r ∧ PrefixSpanEq b0 b' r`!

Proof idea (100% algebraic, zero GSO basis uniqueness needed):
1. Every 2×2 adjacent block `[r - 1, r + 1)` of a `(99/100, 1/2)`-LLL-reduced basis `b0` satisfies
   `projectedNormSq b0 (r - 1) (r + 1) z ≥ (99/100) * ‖b*_{b0}(r - 1)‖²` for EVERY nonzero `z : Fin 2 → Int`.
2. By `projectedNormSq_transfer_of_prefixSpanEq`, ANY state `s` preserving `gramDet` and `PrefixSpanEq`
   at `r - 1, r, r + 1` satisfies `‖b*_s(r)‖² + μ_s(r, r - 1)^2 * ‖b*_s(r - 1)‖² ≥ (99/100) * ‖b*_s(r - 1)‖²`,
   which by `HexLLLTheory.lovasz_check_iff_isLLLReduced_pair` forces `lllLoop` to ADVANCE (never swap) at `r > cut`!
3. At `idx < cut`, `sizeReduce` and `swapStep` preserve `gramDet` and `PrefixSpanEq` for all `r ≥ cut`.
4. At `idx = cut`, a swap would strictly drop `gramDet` at `cut` by `< 99/100`, contradicting `gramDet b' cut = gramDet b0 cut`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.W4.LllSuffix

open HermiteSVP.Bkz HermiteSVP.Bkz.W3MathBridge HermiteSVP.Bkz.SlideDualBridge

/-! ## Step 1: Every 2×2 Block of a `(99/100, 1/2)`-LLL-Reduced Basis Satisfies `99/100`-SVP -/

private theorem basisNormSq_eq_row_normSq {k : Nat} (b : Hex.Matrix Int k k) (i : Fin k) :
    Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis b) i =
      ((Hex.GramSchmidt.Int.basis b).row i).normSq := by
  rfl

private theorem gso_normSq_eq_div_gramDet_rat {k : Nat} (b : Hex.Matrix Int k k) (hind : b.independent)
    (i : Fin k) :
    ((Hex.GramSchmidt.Int.basis b).row i).normSq =
      (Hex.GramSchmidt.Int.gramDet b (i.val + 1) i.isLt : Rat) /
        (Hex.GramSchmidt.Int.gramDet b i.val (Nat.le_of_lt i.isLt) : Rat) :=
  Hex.GramSchmidt.Int.basis_normSq b hind i.val i.isLt

private theorem projectedNormSq_two_eq {k : Nat} (b : Hex.Matrix Int k k)
    (r : Nat) (hr0 : 0 < r) (hrk : r < k) (z : Fin (r + 1 - (r - 1)) → Int) :
    let rm1 : Fin k := ⟨r - 1, by omega⟩
    let rFin : Fin k := ⟨r, hrk⟩
    let μ := Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) rFin rm1
    let z0 : Rat := (z ⟨0, by omega⟩ : Rat)
    let z1 : Rat := (z ⟨1, by omega⟩ : Rat)
    projectedNormSq b (r - 1) (r + 1) z =
      (z0 + μ * z1) ^ 2 * ((Hex.GramSchmidt.Int.basis b).row rm1).normSq +
      z1 ^ 2 * ((Hex.GramSchmidt.Int.basis b).row rFin).normSq := by
  intro rm1 rFin μ z0 z1
  rw [projectedNormSq_eq_upperTriangular b (r - 1) (r + 1) (by omega) (by omega) z]
  have hsub : r + 1 - (r - 1) = 2 := by omega
  have hsum : ∀ (f : Fin (r + 1 - (r - 1)) → Rat),
      ∑ u : Fin (r + 1 - (r - 1)), f u = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    intro f
    have heq : (Finset.univ : Finset (Fin (r + 1 - (r - 1)))) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hx := x.isLt
      rcases (show x.val = 0 ∨ x.val = 1 by omega) with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    rw [heq, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  rw [hsum]
  have hioi0 : Finset.Ioi (⟨0, by omega⟩ : Fin (r + 1 - (r - 1))) = {⟨1, by omega⟩} := by
    ext x; simp only [Finset.mem_Ioi, Finset.mem_singleton, Fin.lt_def]
    constructor
    · intro h; exact Fin.ext (show x.val = 1 by have := x.isLt; change 0 < x.val at h; omega)
    · rintro rfl; change 0 < 1; decide
  have hioi1 : Finset.Ioi (⟨1, by omega⟩ : Fin (r + 1 - (r - 1))) = ∅ := by
    ext x; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, Fin.lt_def]
    have := x.isLt; omega
  have hs0 : (∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (r + 1 - (r - 1))),
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨r - 1 + t.val, by omega⟩ ⟨r - 1 + 0, by omega⟩ * (z t : Rat)) =
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨r - 1 + 1, by omega⟩ ⟨r - 1 + 0, by omega⟩ * (z ⟨1, by omega⟩ : Rat) := by
    rw [hioi0, Finset.sum_singleton]
  have hs1 : (∑ t ∈ Finset.Ioi (⟨1, by omega⟩ : Fin (r + 1 - (r - 1))),
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨r - 1 + t.val, by omega⟩ ⟨r - 1 + 1, by omega⟩ * (z t : Rat)) = 0 := by
    rw [hioi1, Finset.sum_empty]
  dsimp only
  rw [hs0, hs1]
  have hfin0 : (⟨r - 1 + 0, by omega⟩ : Fin k) = rm1 := Fin.ext (Nat.add_zero _)
  have hfin1 : (⟨r - 1 + 1, by omega⟩ : Fin k) = rFin := Fin.ext (Nat.sub_add_cancel hr0)
  rw [hfin0, hfin1]
  simp only [add_zero, μ, z0, z1]

private theorem row_normSq_pos {k : Nat} (b : Hex.Matrix Int k k) (hind : b.independent) (i : Fin k) :
    (0 : Rat) < ((Hex.GramSchmidt.Int.basis b).row i).normSq := by
  rw [gso_normSq_eq_div_gramDet_rat b hind i]
  refine div_pos (by exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos b hind (i.val + 1) i.isLt (by omega)) ?_
  by_cases h0 : i.val = 0
  · have hdet0 : Hex.GramSchmidt.Int.gramDet b i.val (Nat.le_of_lt i.isLt) = 1 := by
      have h1 : ∀ (n : Nat) (hn : n ≤ k), n = 0 → Hex.GramSchmidt.Int.gramDet b n hn = 1 := by
        intro n hn h; subst h; exact Hex.GramSchmidt.Int.gramDet_zero b
      exact h1 i.val (Nat.le_of_lt i.isLt) h0
    rw [hdet0]; norm_num
  · exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos b hind i.val (Nat.le_of_lt i.isLt) (Nat.pos_of_ne_zero h0)

private theorem lllReduced_two_block_min {k : Nat} (b0 : Hex.Matrix Int k k) (hind0 : b0.independent)
    (hlll0 : Hex.isLLLReduced b0 (99 / 100) (1 / 2))
    (r : Nat) (hr0 : 0 < r) (hrk : r < k)
    (z : Fin (r + 1 - (r - 1)) → Int) (hz : z ≠ 0) :
    ((99 : Rat) / 100) * ((Hex.GramSchmidt.Int.basis b0).row ⟨r - 1, by omega⟩).normSq ≤
      projectedNormSq b0 (r - 1) (r + 1) z := by
  rw [projectedNormSq_two_eq b0 r hr0 hrk z]
  let rm1 : Fin k := ⟨r - 1, by omega⟩
  let rFin : Fin k := ⟨r, hrk⟩
  let x := ((Hex.GramSchmidt.Int.basis b0).row rm1).normSq
  let y := ((Hex.GramSchmidt.Int.basis b0).row rFin).normSq
  let μ := Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) rFin rm1
  have hx_pos : (0 : Rat) < x := row_normSq_pos b0 hind0 rm1
  have hy_pos : (0 : Rat) < y := row_normSq_pos b0 hind0 rFin
  have hμ_sq : μ * μ ≤ (1 / 2 : Rat) * (1 / 2) := by
    have h1 := hlll0.1 r (r - 1) hrk (by omega)
    simpa only [μ, Hex.GramSchmidt.entry, Hex.Matrix.getElem_row, ← Hex.Matrix.getElem_pair_eq_nested, rFin, rm1] using h1
  have hlov : (99 / 100 : Rat) * x ≤ y + μ * μ * x := by
    have h2 := hlll0.2 (r - 1) (by omega)
    have hr_eq : (⟨r - 1 + 1, by omega⟩ : Fin k) = rFin := Fin.ext (by dsimp [rFin]; omega)
    simpa only [hr_eq, x, y, μ, basisNormSq_eq_row_normSq, Hex.GramSchmidt.entry,
      Hex.Matrix.getElem_row, ← Hex.Matrix.getElem_pair_eq_nested, rFin, rm1] using h2
  set a : Int := z ⟨0, by omega⟩
  set c : Int := z ⟨1, by omega⟩
  have hne : a ≠ 0 ∨ c ≠ 0 := by
    by_contra h
    push Not at h
    apply hz; funext u
    have hu := u.isLt
    rcases (show u.val = 0 ∨ u.val = 1 by omega) with h0 | h1
    · have : u = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact h.1
    · have : u = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; exact h.2
  by_cases hc0 : c = 0
  · have ha0 : a ≠ 0 := hne.resolve_right (not_not.mpr hc0)
    have ha_sq : (1 : Rat) ≤ (a : Rat) ^ 2 := by
      have h1 : (1 : Int) ≤ a * a := by
        rcases (show 1 ≤ a ∨ a ≤ -1 by omega) with h | h <;> nlinarith
      have h2 : (1 : Rat) ≤ ((a * a : Int) : Rat) := by exact_mod_cast h1
      have h3 : ((a * a : Int) : Rat) = (a : Rat) ^ 2 := by push_cast; ring
      linarith
    have hcR : (c : Rat) = 0 := by exact_mod_cast hc0
    rw [hcR]; ring_nf; nlinarith
  · by_cases hc1 : c = 1 ∨ c = -1
    · have hsq_ge : μ * μ ≤ ((a : Rat) + μ * (c : Rat)) ^ 2 := by
        rcases hc1 with hc | hc
        · rw [hc]; simp only [Int.cast_one, mul_one]
          by_cases ha0 : a = 0
          · rw [ha0]; simp; linarith [sq μ]
          · have ha_abs : (1 : Rat) ≤ (a : Rat) ∨ (a : Rat) ≤ -1 := by
              rcases (show 1 ≤ a ∨ a ≤ -1 by omega) with h | h
              · left; exact_mod_cast h
              · right; exact_mod_cast h
            have hμ_bd : -(1 / 2 : Rat) ≤ μ ∧ μ ≤ 1 / 2 := by constructor <;> nlinarith
            rcases ha_abs with h | h <;> nlinarith
        · rw [hc]; simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
          by_cases ha0 : a = 0
          · rw [ha0]; simp; linarith [sq μ]
          · have ha_abs : (1 : Rat) ≤ (a : Rat) ∨ (a : Rat) ≤ -1 := by
              rcases (show 1 ≤ a ∨ a ≤ -1 by omega) with h | h
              · left; exact_mod_cast h
              · right; exact_mod_cast h
            have hμ_bd : -(1 / 2 : Rat) ≤ μ ∧ μ ≤ 1 / 2 := by constructor <;> nlinarith
            rcases ha_abs with h | h <;> nlinarith
      have hc_sq : (c : Rat) ^ 2 = 1 := by rcases hc1 with hc | hc <;> rw [hc] <;> norm_num
      rw [hc_sq, one_mul]
      nlinarith
    · have hc_sq : (4 : Rat) ≤ (c : Rat) ^ 2 := by
        have : (4 : Int) ≤ c * c := by
          have : 2 ≤ c ∨ c ≤ -2 := by omega
          rcases this with h | h <;> nlinarith
        have : (4 : Rat) ≤ ((c * c : Int) : Rat) := by exact_mod_cast this
        push_cast at this; linarith [sq (c : Rat)]
      have hy_ge : (74 / 100 : Rat) * x ≤ y := by nlinarith
      nlinarith [sq ((a : Rat) + μ * (c : Rat))]

/-! ## Step 2: Suffix-Preserving `lllLoop` Invariant -/

private theorem lovasz_holds_of_suffix_eq {k : Nat} (b0 : Hex.Matrix Int k k) (hind0 : b0.independent)
    (hlll0 : Hex.isLLLReduced b0 (99 / 100) (1 / 2))
    (s : Hex.Internal.LLLState k k) (hvalid : s.Valid) (hind : s.b.independent)
    (r : Nat) (hr0 : 0 < r) (hrk : r < k)
    (hdetM1 : Hex.GramSchmidt.Int.gramDet s.b (r - 1) (by omega) = Hex.GramSchmidt.Int.gramDet b0 (r - 1) (by omega))
    (hdet0 : Hex.GramSchmidt.Int.gramDet s.b r (by omega) = Hex.GramSchmidt.Int.gramDet b0 r (by omega))
    (hspanM1 : PrefixSpanEq b0 s.b (r - 1) (by omega))
    (hspanP1 : PrefixSpanEq b0 s.b (r + 1) (by omega)) :
    have hkm1lt : r - 1 < k := by omega
    have hkm1ltN1 : r - 1 < k + 1 := by omega
    have hkltN1 : r < k + 1 := by omega
    have hkSuccLt : r + 1 < k + 1 := by omega
    Int.ofNat ((99 : Rat) / 100).den *
        (Int.ofNat (s.d.get ⟨r + 1, hkSuccLt⟩) *
            Int.ofNat (s.d.get ⟨r - 1, hkm1ltN1⟩) +
          ((s.ν.getRow ⟨r, hrk⟩).get ⟨r - 1, hkm1lt⟩) ^ 2) ≥
        ((99 : Rat) / 100).num * (Int.ofNat (s.d.get ⟨r, hkltN1⟩) ^ 2) := by
  intro hkm1lt hkm1ltN1 hkltN1 hkSuccLt
  refine (HexLLLTheory.lovasz_check_iff_isLLLReduced_pair s r hrk hr0 hvalid hind (by norm_num) (by norm_num)).mpr ?_
  let rm1 : Fin k := ⟨r - 1, by omega⟩
  let rFin : Fin k := ⟨r, hrk⟩
  let z1 : Fin (r + 1 - (r - 1)) → Int := fun u => if u.val = 1 then 1 else 0
  have hz1 : z1 ≠ 0 := fun h => by
    have := congrFun h ⟨1, by omega⟩
    simp [z1] at this
  have hproj_s : projectedNormSq s.b (r - 1) (r + 1) z1 =
      ((Hex.GramSchmidt.Int.basis s.b).row rFin).normSq +
        (((Hex.GramSchmidt.Int.coeffs s.b).getRow rFin).get rm1) *
        (((Hex.GramSchmidt.Int.coeffs s.b).getRow rFin).get rm1) *
        ((Hex.GramSchmidt.Int.basis s.b).row rm1).normSq := by
    rw [projectedNormSq_two_eq s.b r hr0 hrk z1]
    have hz1_0 : (z1 ⟨0, by omega⟩ : Rat) = 0 := by simp [z1]
    have hz1_1 : (z1 ⟨1, by omega⟩ : Rat) = 1 := by simp [z1]
    rw [hz1_0, hz1_1]
    have hent : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) rFin rm1 =
        ((Hex.GramSchmidt.Int.coeffs s.b).getRow rFin).get rm1 := by
      unfold Hex.GramSchmidt.entry
      rw [Hex.Matrix.getElem_row, ← Hex.Matrix.getElem_pair_eq_nested, Hex.Matrix.getElem_pair_eq_get]
    rw [hent]; ring
  obtain ⟨z0, hz0, htr⟩ := projectedNormSq_transfer_of_prefixSpanEq b0 s.b hind (r - 1) (r + 1)
    (by omega) (by omega) hspanM1 hspanP1 z1 hz1
  have hmin := lllReduced_two_block_min b0 hind0 hlll0 r hr0 hrk z0 hz0
  have hnorm_eq : ((Hex.GramSchmidt.Int.basis s.b).row rm1).normSq =
      ((Hex.GramSchmidt.Int.basis b0).row rm1).normSq := by
    rw [gso_normSq_eq_div_gramDet_rat s.b hind rm1, gso_normSq_eq_div_gramDet_rat b0 hind0 rm1]
    have h1 : Hex.GramSchmidt.Int.gramDet s.b (rm1.val + 1) rm1.isLt =
        Hex.GramSchmidt.Int.gramDet b0 (rm1.val + 1) rm1.isLt := by
      have heq : rm1.val + 1 = r := by dsimp [rm1]; omega
      rw [Hex.GramSchmidt.Int.gramDet_subst_val s.b _ _ _ _ heq,
          Hex.GramSchmidt.Int.gramDet_subst_val b0 _ _ _ _ heq]
      exact hdet0
    rw [h1, hdetM1]
  rw [basisNormSq_eq_row_normSq, basisNormSq_eq_row_normSq, ← hproj_s, htr, hnorm_eq]
  exact hmin

private theorem sizeReduce_gramDet_eq {k : Nat} (s : Hex.Internal.LLLState k k) (idx : Nat)
    (hvalid : s.Valid) (r : Nat) (hr : r ≤ k) :
    Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b r hr = Hex.GramSchmidt.Int.gramDet s.b r hr := by
  have hsR_valid : (s.sizeReduce idx).Valid := Hex.Internal.LLLState.sizeReduce_valid s idx hvalid
  have hr' : r < k + 1 := Nat.lt_succ_of_le hr
  have hd := congrArg (fun d : _root_.Vector Nat (k + 1) => d.get ⟨r, hr'⟩)
    (Hex.Internal.LLLState.sizeReduce_d s idx)
  rw [← hsR_valid.d_eq r hr', hd, hvalid.d_eq r hr']

private theorem sizeReduce_prefixSpanEq_all {k : Nat} (s : Hex.Internal.LLLState k k) (idx : Nat)
    (r : Nat) (hr : r ≤ k) :
    PrefixSpanEq s.b (s.sizeReduce idx).b r hr := by
  unfold Hex.Internal.LLLState.sizeReduce
  by_cases hlt : idx < k
  · rw [dite_eq_left hlt]
    suffices h : ∀ (xs : List (Fin idx)) (s' : Hex.Internal.LLLState k k),
        PrefixSpanEq s'.b (xs.foldl (fun state j =>
          let jFin : Fin k := ⟨j.val, Nat.lt_trans j.isLt hlt⟩
          state.sizeReduceColumn jFin ⟨idx, hlt⟩ j.isLt) s').b r hr by
      simpa [Fin.foldr_eq_finRange_foldr] using h (List.finRange idx).reverse s
    intro xs
    induction xs with
    | nil => intro s'; exact PrefixSpanEq.refl s'.b r hr
    | cons j js ih =>
      intro s'
      simp only [List.foldl_cons]
      have hstep : PrefixSpanEq s'.b (s'.sizeReduceColumn ⟨j.val, Nat.lt_trans j.isLt hlt⟩ ⟨idx, hlt⟩ j.isLt).b r hr := by
        dsimp only [Hex.Internal.LLLState.sizeReduceColumn]
        split_ifs
        · exact rowAdd_prefixSpanEq s'.b ⟨j.val, Nat.lt_trans j.isLt hlt⟩ ⟨idx, hlt⟩ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hr (fun h => by dsimp at h ⊢; omega)
        · exact PrefixSpanEq.refl _ r hr
      exact hstep.trans (ih _)
  · rw [dite_eq_right hlt]; exact PrefixSpanEq.refl s.b r hr

private theorem lllLoop_preserves_suffix {k : Nat} (b0 : Hex.Matrix Int k k) (hind0 : b0.independent)
    (hlll0 : Hex.isLLLReduced b0 (99 / 100) (1 / 2)) (cut : Nat) (hcut : cut ≤ k) :
    ∀ (fuel : Nat) (s : Hex.Internal.LLLState k k) (idx : Nat)
      (hidx : 1 ≤ idx) (hidxk : idx ≤ k)
      (hvalid : s.Valid) (hind : s.b.independent)
      (hsuf : ∀ r (hr : r ≤ k), cut ≤ r →
        Hex.GramSchmidt.Int.gramDet s.b r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧
        PrefixSpanEq b0 s.b r hr)
      (hdetCut : Hex.GramSchmidt.Int.gramDet
          (Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx hidxk fuel) cut hcut =
        Hex.GramSchmidt.Int.gramDet b0 cut hcut),
      ∀ r (hr : r ≤ k), cut ≤ r →
        Hex.GramSchmidt.Int.gramDet
            (Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx hidxk fuel) r hr =
          Hex.GramSchmidt.Int.gramDet b0 r hr ∧
        PrefixSpanEq b0
          (Hex.Internal.lllLoop s idx (99 / 100) (by norm_num) (by norm_num) hidx hidxk fuel) r hr := by
  intro fuel
  induction fuel with
  | zero =>
    intro s idx _ _ _ _ hsuf _ r hr hcr
    exact hsuf r hr hcr
  | succ f ih =>
    intro s idx hidx hidxk hvalid hind hsuf hdetCut r hr hcr
    simp only [Hex.Internal.lllLoop] at hdetCut ⊢
    by_cases hdone : idx = k
    · rw [dite_eq_left hdone]; exact hsuf r hr hcr
    · rw [dite_eq_right hdone] at hdetCut ⊢
      have hlt : idx < k := Nat.lt_of_le_of_ne hidxk hdone
      have hidx0 : 0 < idx := Nat.lt_of_lt_of_le Nat.zero_lt_one hidx
      have hsR_valid : (s.sizeReduce idx).Valid := Hex.Internal.LLLState.sizeReduce_valid s idx hvalid
      have hsR_ind : (s.sizeReduce idx).b.independent :=
        Hex.Internal.LLLState.sizeReduce_independent s idx hind hvalid hsR_valid
      have hsufR : ∀ u (hu : u ≤ k), cut ≤ u →
          Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b u hu = Hex.GramSchmidt.Int.gramDet b0 u hu ∧
          PrefixSpanEq b0 (s.sizeReduce idx).b u hu := fun u hu hcu =>
        ⟨(sizeReduce_gramDet_eq s idx hvalid u hu).trans (hsuf u hu hcu).1,
         (hsuf u hu hcu).2.trans (sizeReduce_prefixSpanEq_all s idx u hu)⟩
      split_ifs at hdetCut ⊢ with hcond
      · exact ih (s.sizeReduce idx) (idx + 1) (Nat.succ_pos idx) (Nat.succ_le_of_lt hlt)
          hsR_valid hsR_ind hsufR hdetCut r hr hcr
      · -- Swap branch: CANNOT happen if `cut < idx` (Lovász holds!), CANNOT happen if `cut = idx` (drops `cut`!),
        -- and if `idx < cut`, swapping `(idx - 1, idx)` preserves ALL `u ≥ cut`!
        by_cases hgt : cut < idx
        · exfalso
          exact hcond (lovasz_holds_of_suffix_eq b0 hind0 hlll0 (s.sizeReduce idx) hsR_valid hsR_ind idx hidx0 hlt
            (hsufR (idx - 1) (by omega) (by omega)).1
            (hsufR idx (by omega) (by omega)).1
            (hsufR (idx - 1) (by omega) (by omega)).2
            (hsufR (idx + 1) (by omega) (by omega)).2)
        · have hsS_valid : ((s.sizeReduce idx).swapStep idx).Valid :=
            Hex.Internal.LLLState.swapStep_valid (s.sizeReduce idx) idx hsR_ind hsR_valid
          have hsS_ind : ((s.sizeReduce idx).swapStep idx).b.independent :=
            Hex.Internal.LLLState.swapStep_independent (s.sizeReduce idx) idx hsR_ind hsR_valid hidx0 hlt
          have hk'n : max (idx - 1) 1 ≤ k :=
            Nat.max_le.2 ⟨Nat.le_trans (Nat.sub_le idx 1) hidxk, Nat.le_trans hidx hidxk⟩
          by_cases heq : idx = cut
          · exfalso
            -- Swap at `cut` drops `gramDet` at `cut` strictly below `99/100 * gramDet b0 cut`, contradicting `hdetCut`!
            have hle_tail : Hex.GramSchmidt.Int.gramDet
                (Hex.Internal.lllLoop ((s.sizeReduce idx).swapStep idx) (max (idx - 1) 1) (99 / 100)
                  (by norm_num) (by norm_num) (Nat.le_max_right _ _) hk'n f) cut hcut ≤
                Hex.GramSchmidt.Int.gramDet ((s.sizeReduce idx).swapStep idx).b cut hcut := by
              -- Use `lllLoop_gramDet_le` from `W4LllPrefix`? Prove via `SpanOrDrop99` or inline 1-line check:
              -- Wait: `lllLoop` NEVER increases any `gramDet`! Prove direct `gramDet` monotonicity!
              have hmono : ∀ (fl : Nat) (st : Hex.Internal.LLLState k k) (j : Nat)
                  (hj1 : 1 ≤ j) (hjk : j ≤ k) (hv : st.Valid) (hi : st.b.independent),
                  Hex.GramSchmidt.Int.gramDet
                    (Hex.Internal.lllLoop st j (99 / 100) (by norm_num) (by norm_num) hj1 hjk fl) cut hcut ≤
                  Hex.GramSchmidt.Int.gramDet st.b cut hcut := by
                intro fl; induction fl with
                | zero => intro _ _ _ _ _ _; exact le_rfl
                | succ fl' ih' =>
                  intro st j hj1 hjk hv hi
                  simp only [Hex.Internal.lllLoop]
                  by_cases hjd : j = k
                  · rw [dite_eq_left hjd]
                  · rw [dite_eq_right hjd]
                    have hjlt : j < k := Nat.lt_of_le_of_ne hjk hjd
                    have hj0 : 0 < j := by omega
                    have hRv := Hex.Internal.LLLState.sizeReduce_valid st j hv
                    have hRi := Hex.Internal.LLLState.sizeReduce_independent st j hi hv hRv
                    have hRd := sizeReduce_gramDet_eq st j hv cut hcut
                    split_ifs with hc
                    · exact (ih' (st.sizeReduce j) (j + 1) (by omega) (by omega) hRv hRi).trans_eq hRd
                    · have hSv := Hex.Internal.LLLState.swapStep_valid (st.sizeReduce j) j hRi hRv
                      have hSi := Hex.Internal.LLLState.swapStep_independent (st.sizeReduce j) j hRi hRv hj0 hjlt
                      have hleS : Hex.GramSchmidt.Int.gramDet ((st.sizeReduce j).swapStep j).b cut hcut ≤
                          Hex.GramSchmidt.Int.gramDet (st.sizeReduce j).b cut hcut := by
                        by_cases hjc : j = cut
                        · subst hjc
                          have hfail := Int.lt_of_not_ge hc
                          have hden99 : ((99 : Rat) / 100).den = 100 := by norm_num
                          have hnum99 : ((99 : Rat) / 100).num = 99 := by norm_num
                          have hkm1lt : j - 1 < k := by omega
                          rw [hden99, hnum99,
                            hRv.d_eq (j + 1) (by omega), hRv.d_eq (j - 1) (by omega),
                            hRv.d_eq j (by omega), hRv.ν_eq j (j - 1) hjlt hkm1lt (by omega)] at hfail
                          have hprod := Hex.GramSchmidt.Int.gramDet_rowSwap_adjacent_pivot_product
                            (st.sizeReduce j).b ⟨j - 1, hkm1lt⟩ ⟨j, hjlt⟩ (Nat.sub_add_cancel hj0)
                          have hsw : Hex.GramSchmidt.Int.gramDet ((st.sizeReduce j).swapStep j).b j hcut =
                              Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap (st.sizeReduce j).b ⟨j - 1, hkm1lt⟩ ⟨j, hjlt⟩) j hcut := by
                            unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hjlt, dite_eq_left hj0]; rfl
                          have hdpos : (0 : Int) < ((Hex.GramSchmidt.Int.gramDet (st.sizeReduce j).b j hcut : Nat) : Int) := by
                            exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos (st.sizeReduce j).b hRi j hcut hj0
                          have hent : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs (st.sizeReduce j).b) ⟨j, hjlt⟩ ⟨j - 1, hkm1lt⟩ =
                              ((Hex.GramSchmidt.Int.scaledCoeffs (st.sizeReduce j).b).getRow ⟨j, hjlt⟩).get ⟨j - 1, hkm1lt⟩ := by
                            unfold Hex.GramSchmidt.entry
                            rw [Hex.Matrix.getElem_row, ← Hex.Matrix.getElem_pair_eq_nested, Hex.Matrix.getElem_pair_eq_get]
                          have hmul : (100 : Int) * ((Hex.GramSchmidt.Int.gramDet ((st.sizeReduce j).swapStep j).b j hcut : Nat) : Int) *
                              ((Hex.GramSchmidt.Int.gramDet (st.sizeReduce j).b j hcut : Nat) : Int) <
                              (99 : Int) * ((Hex.GramSchmidt.Int.gramDet (st.sizeReduce j).b j hcut : Nat) : Int) *
                              ((Hex.GramSchmidt.Int.gramDet (st.sizeReduce j).b j hcut : Nat) : Int) := by
                            rw [hsw, mul_assoc, hprod, hent]
                            have hfail' : (100 : Int) * (((Hex.GramSchmidt.Int.gramDet (st.sizeReduce j).b (j + 1) (by omega) : Nat) : Int) *
                                ((Hex.GramSchmidt.Int.gramDet (st.sizeReduce j).b (j - 1) (by omega) : Nat) : Int) +
                                (((Hex.GramSchmidt.Int.scaledCoeffs (st.sizeReduce j).b).getRow ⟨j, hjlt⟩).get ⟨j - 1, hkm1lt⟩) ^ 2) <
                                (99 : Int) * ((Hex.GramSchmidt.Int.gramDet (st.sizeReduce j).b j hcut : Nat) : Int) ^ 2 := by
                              simpa [Int.ofNat_eq_natCast] using hfail
                            linarith [sq ((Hex.GramSchmidt.Int.gramDet (st.sizeReduce j).b j hcut : Nat) : Int)]
                          have hlt_nat : 100 * Hex.GramSchmidt.Int.gramDet ((st.sizeReduce j).swapStep j).b j hcut <
                              99 * Hex.GramSchmidt.Int.gramDet (st.sizeReduce j).b j hcut := by
                            exact_mod_cast Int.lt_of_mul_lt_mul_right hmul (le_of_lt hdpos)
                          omega
                        · have hb : ((st.sizeReduce j).swapStep j).b =
                              Hex.GramSchmidt.Int.adjacentSwap (st.sizeReduce j).b ⟨j, hjlt⟩ hj0 := by
                            unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hjlt, dite_eq_left hj0]
                          rw [hb, Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne _ _ hj0 cut hcut (Ne.symm hjc)]
                      exact (ih' ((st.sizeReduce j).swapStep j) (max (j - 1) 1) (Nat.le_max_right _ _)
                        (Nat.max_le.2 ⟨by omega, by omega⟩) hSv hSi).trans (hleS.trans_eq hRd)
              exact hmono f ((s.sizeReduce idx).swapStep idx) (max (idx - 1) 1) (Nat.le_max_right _ _) hk'n hsS_valid hsS_ind
            -- Also show strict drop at `idx = cut`:
            subst heq
            have hfail := Int.lt_of_not_ge hcond
            have hden99 : ((99 : Rat) / 100).den = 100 := by norm_num
            have hnum99 : ((99 : Rat) / 100).num = 99 := by norm_num
            have hkm1lt : idx - 1 < k := by omega
            rw [hden99, hnum99,
              hsR_valid.d_eq (idx + 1) (by omega), hsR_valid.d_eq (idx - 1) (by omega),
              hsR_valid.d_eq idx (by omega), hsR_valid.ν_eq idx (idx - 1) hlt hkm1lt (by omega)] at hfail
            have hprod := Hex.GramSchmidt.Int.gramDet_rowSwap_adjacent_pivot_product
              (s.sizeReduce idx).b ⟨idx - 1, hkm1lt⟩ ⟨idx, hlt⟩ (Nat.sub_add_cancel hidx0)
            have hsw : Hex.GramSchmidt.Int.gramDet ((s.sizeReduce idx).swapStep idx).b idx hcut =
                Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap (s.sizeReduce idx).b ⟨idx - 1, hkm1lt⟩ ⟨idx, hlt⟩) idx hcut := by
              unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hlt, dite_eq_left hidx0]; rfl
            have hdpos : (0 : Int) < ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b idx hcut : Nat) : Int) := by
              exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos (s.sizeReduce idx).b hsR_ind idx hcut hidx0
            have hent : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce idx).b) ⟨idx, hlt⟩ ⟨idx - 1, hkm1lt⟩ =
                ((Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce idx).b).getRow ⟨idx, hlt⟩).get ⟨idx - 1, hkm1lt⟩ := by
              unfold Hex.GramSchmidt.entry
              rw [Hex.Matrix.getElem_row, ← Hex.Matrix.getElem_pair_eq_nested, Hex.Matrix.getElem_pair_eq_get]
            have hmul : (100 : Int) * ((Hex.GramSchmidt.Int.gramDet ((s.sizeReduce idx).swapStep idx).b idx hcut : Nat) : Int) *
                ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b idx hcut : Nat) : Int) <
                (99 : Int) * ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b idx hcut : Nat) : Int) *
                ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b idx hcut : Nat) : Int) := by
              rw [hsw, mul_assoc, hprod, hent]
              have hfail' : (100 : Int) * (((Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b (idx + 1) (by omega) : Nat) : Int) *
                  ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b (idx - 1) (by omega) : Nat) : Int) +
                  (((Hex.GramSchmidt.Int.scaledCoeffs (s.sizeReduce idx).b).getRow ⟨idx, hlt⟩).get ⟨idx - 1, hkm1lt⟩) ^ 2) <
                  (99 : Int) * ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b idx hcut : Nat) : Int) ^ 2 := by
                simpa [Int.ofNat_eq_natCast] using hfail
              linarith [sq ((Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b idx hcut : Nat) : Int)]
            have hlt_nat : 100 * Hex.GramSchmidt.Int.gramDet ((s.sizeReduce idx).swapStep idx).b idx hcut <
                99 * Hex.GramSchmidt.Int.gramDet (s.sizeReduce idx).b idx hcut := by
              exact_mod_cast Int.lt_of_mul_lt_mul_right hmul (le_of_lt hdpos)
            have hcut_eq := (hsufR idx hcut le_rfl).1
            omega
          · -- `idx < cut`: swap `(idx - 1, idx)` is strictly below `cut`, so preserves ALL `u ≥ cut`!
            have hsufS : ∀ u (hu : u ≤ k), cut ≤ u →
                Hex.GramSchmidt.Int.gramDet ((s.sizeReduce idx).swapStep idx).b u hu =
                  Hex.GramSchmidt.Int.gramDet b0 u hu ∧
                PrefixSpanEq b0 ((s.sizeReduce idx).swapStep idx).b u hu := by
              intro u hu hcu
              have hb_adj : ((s.sizeReduce idx).swapStep idx).b =
                  Hex.GramSchmidt.Int.adjacentSwap (s.sizeReduce idx).b ⟨idx, hlt⟩ hidx0 := by
                unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hlt, dite_eq_left hidx0]
              have hb_sw : ((s.sizeReduce idx).swapStep idx).b =
                  Hex.Matrix.rowSwap (s.sizeReduce idx).b ⟨idx - 1, by omega⟩ ⟨idx, hlt⟩ := by
                unfold Hex.Internal.LLLState.swapStep; rw [dite_eq_left hlt, dite_eq_left hidx0]; rfl
              refine ⟨?_, ?_⟩
              · rw [hb_adj, Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne _ _ hidx0 u hu (show u ≠ idx by omega)]
                exact (hsufR u hu hcu).1
              · rw [hb_sw]
                exact (hsufR u hu hcu).2.trans
                  (rowSwap_prefixSpanEq (s.sizeReduce idx).b ⟨idx - 1, by omega⟩ ⟨idx, hlt⟩ hu
                    (by change idx - 1 < u ↔ idx < u; omega))
            exact ih ((s.sizeReduce idx).swapStep idx) (max (idx - 1) 1) (Nat.le_max_right _ _) hk'n
              hsS_valid hsS_ind hsufS hdetCut r hr hcr

/-! ## Step 3: Public Master Theorem `lllNative_suffix_eq_of_det_eq` -/

/-- **One-Sided LLL Suffix Preservation**:
If `b0` is `(99/100, 1/2)`-LLL-reduced and independent, `bIns` is independent and preserves
`gramDet` and `PrefixSpanEq` for all `r ≥ cut`, and `b' := Hex.lllNative bIns (99/100)`
satisfies `gramDet b' cut = gramDet b0 cut`, then EVERY suffix `r ≥ cut` satisfies
`gramDet b' r = gramDet b0 r ∧ PrefixSpanEq b0 b' r`! -/
theorem lllNative_suffix_eq_of_det_eq {k : Nat} (b0 bIns : Hex.Matrix Int k k)
    (hk : 1 ≤ k) (hind0 : b0.independent) (hlll0 : Hex.isLLLReduced b0 (99 / 100) (1 / 2))
    (hindIns : bIns.independent)
    (cut : Nat) (hcut : cut ≤ k)
    (hsuf0 : ∀ r (hr : r ≤ k), cut ≤ r →
      Hex.GramSchmidt.Int.gramDet bIns r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧
      PrefixSpanEq b0 bIns r hr) :
    let b' := Hex.lllNative bIns (99 / 100) (by norm_num) (by norm_num) hk
    Hex.GramSchmidt.Int.gramDet b' cut hcut = Hex.GramSchmidt.Int.gramDet b0 cut hcut →
    ∀ r (hr : r ≤ k), cut ≤ r →
      Hex.GramSchmidt.Int.gramDet b' r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧
      PrefixSpanEq b0 b' r hr := by
  intro b' hdetCut r hr hcr
  let s0 := Hex.Internal.LLLState.ofBasis bIns
  have hb'_eq : b' = Hex.Internal.lllLoop s0 1 (99 / 100)
      (by norm_num) (by norm_num) le_rfl hk (Hex.Internal.lllFuel s0) := rfl
  rw [hb'_eq] at hdetCut ⊢
  exact lllLoop_preserves_suffix b0 hind0 hlll0 cut hcut
    (Hex.Internal.lllFuel s0) s0 1 le_rfl hk
    (HexLLLTheory.LLLState.ofBasis_valid bIns) hindIns hsuf0 hdetCut r hr hcr

end HermiteSVP.W4.LllSuffix

#print axioms HermiteSVP.W4.LllSuffix.lllNative_suffix_eq_of_det_eq
