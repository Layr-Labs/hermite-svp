import Submission.BkzMath.VoronoiExact6E6Base
import Submission.BkzMath.VoronoiExact6E6A0
import Submission.BkzMath.VoronoiExact6E6A1
import Submission.BkzMath.VoronoiExact6E6A2
import Submission.BkzMath.VoronoiExact6E6B0
import Submission.BkzMath.VoronoiExact6E6B1
import Submission.BkzMath.VoronoiExact6E6B2
import Submission.BkzMath.VoronoiExact6E6B3
import Submission.BkzMath.VoronoiExact6E6B4
import Submission.BkzMath.VoronoiExact6E6B5
import Submission.BkzMath.VoronoiExact6E6B6

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace HermiteSVP.Bkz.VoronoiExact6E6

open scoped BigOperators Matrix
open HermiteSVP.Bkz.VoronoiExact6Engine
open HermiteSVP.Bkz.VoronoiExact6Forms
open HermiteSVP.Bkz.VoronoiExact6E6Star


theorem form0_decomp {X : Matrix (Fin 6) (Fin 6) ℝ} {U0 U0inv : Matrix (Fin 6) (Fin 6) ℤ}
    (hU0a : U0 * U0inv = 1) (hU0b : U0inv * U0 = 1) (hXsym : Xᵀ = X)
    (hPY_pos : 0 < Matrix.trace (P6R 0 * (matZ2R U0 * X * (matZ2R U0)ᵀ)))
    (hmin : ∀ (k : Fin 7) (V Vinv : Matrix (Fin 6) (Fin 6) ℤ), V * Vinv = 1 → Vinv * V = 1 →
      Matrix.trace ((matZ2R U0)ᵀ * P6R 0 * matZ2R U0 * X) ≤
      Matrix.trace ((matZ2R V)ᵀ * P6R k * matZ2R V * X)) :
    ∃ lam : Fin 36 → ℝ, (∀ r, 0 ≤ lam r) ∧
      matZ2R U0 * X * (matZ2R U0)ᵀ =
        Matrix.of (fun a b => ∑ r : Fin 36, lam r * ((E6_vs.getD r.val 0) a : ℝ) * ((E6_vs.getD r.val 0) b : ℝ)) := by
  classical
  let Y := matZ2R U0 * X * (matZ2R U0)ᵀ
  have hYsym : Yᵀ = Y := by
    dsimp only [Y]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hXsym, Matrix.mul_assoc]
  have hB := E6_basic_ok
  have hD := E6_d2_basic_ok
  have hOrbLen : E6_orbW.length = 11 ∧ E6_orbU.length = 11 := ⟨hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1⟩
  have hW21 : ∀ w ∈ E6_orbW, w.length = 21 := hB.2.2.2.2.2.2.2.2.2.2.2.1
  have hUpos : ∀ u ∈ E6_orbU, 0 < u := hB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRowsLen : E6_rows.length = E6_vs.length ∧ ∀ r ∈ E6_rows, r.length = 21 :=
    ⟨by omega, hB.2.2.2.2.2.2.1⟩
  have hvs_P : ∀ v ∈ E6_vs, quadVal (P6R 0) (fun i => (v i : ℝ)) = 1 := fun v hv => by
    have h := congrArg (Rat.cast : ℚ → ℝ) (hB.2.2.2.2.2.1 v hv)
    simpa [quadVal, P6R, matQ2R] using h
  have hAut_perm : ∀ U, IsAut6 (P6 0) U → ∀ v ∈ E6_vs, ∃ w ∈ E6_vs, U.mulVec v = w ∨ U.mulVec v = -w :=
    fun U hU v hv => E6_aut_perm U hU v hv (hvs_P v hv)
  have hnull : ∀ f : Fin 21 → ℝ, (∀ v ∈ E6_vs, vdot f (vecZ2R (ray21Z v)) = 0) → f = 0 := by
    intro f hf
    apply zero_of_checkA0Inv (E6_null_ch.map fun idx => E6_rows.getD idx zero21L) E6_null_inv _ hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    intro r hr; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hr
    have hlt : idx < 36 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (List.all_eq_true.mp hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx hidx))
    have hltV : idx < E6_vs.length := by omega
    rw [E6_rows_eq idx hltV, vdot_comm]
    have hvmem : E6_vs.getD idx 0 ∈ E6_vs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltV]; exact List.getElem_mem hltV
    exact hf _ hvmem
  have horbU_pos : ∀ j : Fin 11, (0 : ℝ) < (E6_orbU.getD j.val 0 : ℝ) := fun j => by
    have hlt : j.val < E6_orbU.length := by omega
    have hm : E6_orbU.getD j.val 0 ∈ E6_orbU := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
    exact_mod_cast hUpos _ hm
  have horbW_21 : ∀ j : Fin 11, (E6_orbW.getD j.val zero21L).length = 21 := fun j => by
    have hlt : j.val < E6_orbW.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hW21 _ (List.getElem_mem hlt)
  have huL_21 : E6_uL.length = 21 := by decide
  have horb_u : ∀ j : Fin 11, vdot (sumRays E6_vs) (vecOfL (E6_orbW.getD j.val zero21L)) = (E6_orbU.getD j.val 0 : ℝ) := fun j => by
    rw [← E6_u_eq, ← dot21L_eq_vdot huL_21 (horbW_21 j), hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j]; simp
  have horb_nn : ∀ j : Fin 11, ∀ v ∈ E6_vs, 0 ≤ vdot (vecOfL (E6_orbW.getD j.val zero21L)) (vecZ2R (ray21Z v)) := fun j v hv => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    have hget : E6_vs.getD idx 0 = E6_vs[idx] := by simp [List.getD, List.getElem?_eq_getElem hidx]
    rw [← hget, ← E6_rows_eq idx hidx]
    have hltR : idx < E6_rows.length := by omega
    have hrmem : E6_rows.getD idx zero21L ∈ E6_rows := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltR]; exact List.getElem_mem hltR
    rw [← dot21L_eq_vdot (horbW_21 j) (hRowsLen.2 _ hrmem)]
    exact_mod_cast hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j _ hrmem
  have horb_Y : ∀ j : Fin 11, ∀ U, IsAut6 (P6 0) U →
      0 ≤ vdot (matAction21 U (vecOfL (E6_orbW.getD j.val zero21L))) (yToVec21 Y) := by
    intro j U hU
    have htr_all := List.all_eq_true.mp hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have htr_len : E6_trans.length = 11 := by
      have h1 := congrArg List.length hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [List.length_map] at h1; omega
    have hj : j.val < E6_trans.length := by omega
    have hgetW : E6_orbW.getD j.val zero21L = (E6_trans.getD j.val ⟨[], 0, 0, [], []⟩).w := by
      rw [← hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    rw [hgetW]
    have htmem : E6_trans.getD j.val ⟨[], 0, 0, [], []⟩ ∈ E6_trans := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    exact vdot_trans6_nonneg hU0a hU0b hXsym hmin _ (htr_all _ htmem) U hU
  -- Prove depth-2 tangent-cone completeness for orbit `9` via `depth2_tangent_complete`!
  have horb_loc_d2 : ∀ d : Fin 21 → ℝ, vdot (sumRays E6_vs) d = 0 →
      (∀ v ∈ E6_vs, vdot (vecOfL (E6_orbW.getD 9 zero21L)) (vecZ2R (ray21Z v)) = 0 → 0 ≤ vdot d (vecZ2R (ray21Z v))) →
      ∃ c : (Fin 21 → ℝ) → ℝ,
        (∀ x, c x ≠ 0 → ∃ j' : Fin 11, ∃ U, IsAut6 (P6 0) U ∧
          x = ((E6_orbU.getD j'.val 0 : ℝ))⁻¹ • matAction21 U (vecOfL (E6_orbW.getD j'.val zero21L))) ∧
        (∀ x, 0 ≤ c x) ∧
        ∃ S : Finset (Fin 21 → ℝ), ∀ k, d k = ∑ x ∈ S, c x * (x k - (((E6_orbU.getD 9 0 : ℝ))⁻¹ • vecOfL (E6_orbW.getD 9 zero21L)) k) := by
    intro d hdu hd_act
    let autSet : Finset (Matrix (Fin 6) (Fin 6) ℤ) := (isAut6_finite (check_P6_all.2.1 0) (check_P6_all.2.2.1 0) (check_P6_all.2.2.2.1 0)).toFinset
    have hmem_aut : ∀ U, U ∈ autSet ↔ IsAut6 (P6 0) U := fun U => Set.Finite.mem_toFinset _
    let mkE : Fin 11 × Matrix (Fin 6) (Fin 6) ℤ → (Fin 21 → ℝ) :=
      fun q => ((E6_orbU.getD q.1.val 0 : ℝ))⁻¹ • matAction21 q.2 (vecOfL (E6_orbW.getD q.1.val zero21L))
    let E : Finset (Fin 21 → ℝ) := (Finset.univ ×ˢ autSet).image mkE
    have hw_d2_21 : (E6_orbW.getD 9 zero21L).length = 21 := horbW_21 ⟨9, by omega⟩
    have hu_d2_pos : 0 < E6_orbU.getD 9 0 := by
      have hlt : 9 < E6_orbU.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hUpos _ (List.getElem_mem hlt)
    have hE_stab : ∀ e' ∈ E, ∀ H, IsStab6 (P6 0) (listToSym6Z (E6_orbW.getD 9 zero21L)) H → matAction21 H e' ∈ E := by
      intro e' he' H hH
      obtain ⟨⟨j', U'⟩, hp, rfl⟩ := Finset.mem_image.mp he'
      have hU' := (hmem_aut U').mp (Finset.mem_product.mp hp).2
      have hmem : mkE (j', U' * H) ∈ E := Finset.mem_image_of_mem mkE (Finset.mem_product.mpr ⟨Finset.mem_univ j',
        (hmem_aut (U' * H)).mpr (isAut6_mul hU' hH.1)⟩)
      dsimp only [mkE]; rw [matAction21_smul, ← matAction21_mul]; exact hmem
    have hSubLen : E6_d2_subD0.length = 28 ∧ E6_d2_subU1.length = 28 := ⟨hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.1⟩
    have hD21 : ∀ w ∈ E6_d2_subD0, w.length = 21 := hD.2.2.2.2.2.2.2.2.2.2.2.1
    have hU1pos : ∀ u ∈ E6_d2_subU1, 0 < u := hD.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hActRLen : E6_d2_actRows.length = E6_d2_actVs.length ∧ ∀ r ∈ E6_d2_actRows, r.length = 21 :=
      ⟨by omega, hD.2.2.2.2.1⟩
    have hsubD0_21 : ∀ m : Fin 28, (E6_d2_subD0.getD m.val zero21L).length = 21 := fun m => by
      have hlt : m.val < E6_d2_subD0.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hD21 _ (List.getElem_mem hlt)
    have hsubU1_pos : ∀ m : Fin 28, (0 : ℝ) < (E6_d2_subU1.getD m.val 0 : ℝ) := fun m => by
      have hlt : m.val < E6_d2_subU1.length := by omega
      have hm : E6_d2_subU1.getD m.val 0 ∈ E6_d2_subU1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      exact_mod_cast hU1pos _ hm
    have hu1L_21 : E6_d2_u1L.length = 21 := by decide
    have hact_zero : ∀ v ∈ E6_d2_actVs, vdot (vecOfL (E6_orbW.getD 9 zero21L)) (vecZ2R (ray21Z v)) = 0 := by
      intro v hv; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      have hget : E6_d2_actVs.getD idx 0 = E6_d2_actVs[idx] := by simp [List.getD, List.getElem?_eq_getElem hidx]
      rw [← hget, ← E6_actRows_eq idx hidx]
      have hlt : idx < 28 := by omega
      have hr21 : (E6_d2_actRows.getD idx zero21L).length = 21 := by
        have hltR : idx < E6_d2_actRows.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltR]; exact hActRLen.2 _ (List.getElem_mem hltR)
      rw [← dot21L_eq_vdot hw_d2_21 hr21, hD.2.2.2.2.2.2.1 ⟨idx, hlt⟩, Int.cast_zero]
    have hact_iff : ∀ v ∈ E6_vs, vdot (vecOfL (E6_orbW.getD 9 zero21L)) (vecZ2R (ray21Z v)) = 0 → v ∈ E6_d2_actVs := by
      intro v hv hv0; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      have hget : E6_vs.getD idx 0 = E6_vs[idx] := by simp [List.getD, List.getElem?_eq_getElem hidx]
      rw [← hget] at hv0 ⊢
      rw [← E6_rows_eq idx hidx] at hv0
      have hlt : idx < 36 := by omega
      have hltR : idx < E6_rows.length := by omega
      have hr21 : (E6_rows.getD idx zero21L).length = 21 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltR]; exact hRowsLen.2 _ (List.getElem_mem hltR)
      rw [← dot21L_eq_vdot hw_d2_21 hr21] at hv0
      exact hD.2.2.2.2.2.2.2.1 ⟨idx, hlt⟩ (by exact_mod_cast hv0)
    have hnull2 : ∀ d' : Fin 21 → ℝ, vdot (sumRays E6_vs) d' = 0 →
        (∀ v ∈ E6_d2_actVs, vdot d' (vecZ2R (ray21Z v)) = 0) → d' = 0 := by
      intro d' hd'u hd'0
      apply zero_of_checkA0Inv (E6_uL :: E6_d2_null_ch.map fun idx => E6_d2_actRows.getD idx zero21L)
        E6_d2_null_inv _ hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · rw [E6_u_eq]; exact hd'u
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hr'
        have hlt : idx < 28 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true
          (List.all_eq_true.mp hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx hidx))
        have hltV : idx < E6_d2_actVs.length := by omega
        rw [E6_actRows_eq idx hltV, vdot_comm]
        have hvmem : E6_d2_actVs.getD idx 0 ∈ E6_d2_actVs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltV]; exact List.getElem_mem hltV
        exact hd'0 _ hvmem
    have hd0_wits_ok := checkDirWitnessList_sound (check_P6_all.2.2.2.2.2.2 0) E6_orbW E6_orbU hW21 hUpos
      (E6_orbW.getD 9 zero21L) hw_d2_21 (E6_orbU.getD 9 0) hu_d2_pos
      E6_d2_subD0 hD21 E6_d2_d0Wits hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsub_diff : ∀ m : Fin 28, ∃ e' ∈ E, ∃ s : ℝ, 0 ≤ s ∧
        vecOfL (E6_d2_subD0.getD m.val zero21L) =
          s • (e' - (((E6_orbU.getD 9 0 : ℝ))⁻¹ • vecOfL (E6_orbW.getD 9 zero21L))) := by
      intro m
      obtain ⟨j', U', c', hAut', hc'pos, hEq'⟩ := hd0_wits_ok ⟨m.val, by omega⟩
      let jF : Fin 11 := ⟨j'.val, by omega⟩
      have hmem : mkE (jF, U') ∈ E := Finset.mem_image_of_mem mkE (Finset.mem_product.mpr ⟨Finset.mem_univ jF,
        (hmem_aut U').mpr hAut'⟩)
      exact ⟨mkE (jF, U'), hmem, c', hc'pos.le, hEq'⟩
    have hsub_loc : ∀ m : Fin 28, ∀ d' : Fin 21 → ℝ,
        vdot (sumRays E6_vs) d' = 0 → vdot (sumRays E6_d2_actVs) d' = 0 →
        (∀ v ∈ E6_d2_actVs, vdot (vecOfL (E6_d2_subD0.getD m.val zero21L)) (vecZ2R (ray21Z v)) = 0 →
          0 ≤ vdot d' (vecZ2R (ray21Z v))) →
        ∃ c : (Fin 21 → ℝ) → ℝ,
          (∀ x, c x ≠ 0 → ∃ m' : Fin 28, ∃ H, IsStab6 (P6 0) (listToSym6Z (E6_orbW.getD 9 zero21L)) H ∧
            x = ((E6_d2_subU1.getD m'.val 0 : ℝ))⁻¹ • matAction21 H (vecOfL (E6_d2_subD0.getD m'.val zero21L))) ∧
          (∀ x, 0 ≤ c x) ∧
          ∃ S : Finset (Fin 21 → ℝ), ∀ k, d' k = ∑ x ∈ S, c x * (x k - (((E6_d2_subU1.getD m.val 0 : ℝ))⁻¹ • vecOfL (E6_d2_subD0.getD m.val zero21L)) k) := by
      intro m d' hd'u hd'u1 hd'_act
      fin_cases m
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨0, by omega⟩ E6_orb9_sub0_act E6_orb9_sub0_cert E6_orb9_sub0_wits E6_orb9_sub0_ddm_ok E6_orb9_sub0_wits_ok E6_orb9_sub0_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨1, by omega⟩ E6_orb9_sub1_act E6_orb9_sub1_cert E6_orb9_sub1_wits E6_orb9_sub1_ddm_ok E6_orb9_sub1_wits_ok E6_orb9_sub1_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨2, by omega⟩ E6_orb9_sub2_act E6_orb9_sub2_cert E6_orb9_sub2_wits E6_orb9_sub2_ddm_ok E6_orb9_sub2_wits_ok E6_orb9_sub2_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨3, by omega⟩ E6_orb9_sub3_act E6_orb9_sub3_cert E6_orb9_sub3_wits E6_orb9_sub3_ddm_ok E6_orb9_sub3_wits_ok E6_orb9_sub3_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨4, by omega⟩ E6_orb9_sub4_act E6_orb9_sub4_cert E6_orb9_sub4_wits E6_orb9_sub4_ddm_ok E6_orb9_sub4_wits_ok E6_orb9_sub4_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨5, by omega⟩ E6_orb9_sub5_act E6_orb9_sub5_cert E6_orb9_sub5_wits E6_orb9_sub5_ddm_ok E6_orb9_sub5_wits_ok E6_orb9_sub5_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨6, by omega⟩ E6_orb9_sub6_act E6_orb9_sub6_cert E6_orb9_sub6_wits E6_orb9_sub6_ddm_ok E6_orb9_sub6_wits_ok E6_orb9_sub6_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨7, by omega⟩ E6_orb9_sub7_act E6_orb9_sub7_cert E6_orb9_sub7_wits E6_orb9_sub7_ddm_ok E6_orb9_sub7_wits_ok E6_orb9_sub7_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨8, by omega⟩ E6_orb9_sub8_act E6_orb9_sub8_cert E6_orb9_sub8_wits E6_orb9_sub8_ddm_ok E6_orb9_sub8_wits_ok E6_orb9_sub8_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨9, by omega⟩ E6_orb9_sub9_act E6_orb9_sub9_cert E6_orb9_sub9_wits E6_orb9_sub9_ddm_ok E6_orb9_sub9_wits_ok E6_orb9_sub9_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨10, by omega⟩ E6_orb9_sub10_act E6_orb9_sub10_cert E6_orb9_sub10_wits E6_orb9_sub10_ddm_ok E6_orb9_sub10_wits_ok E6_orb9_sub10_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨11, by omega⟩ E6_orb9_sub11_act E6_orb9_sub11_cert E6_orb9_sub11_wits E6_orb9_sub11_ddm_ok E6_orb9_sub11_wits_ok E6_orb9_sub11_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨12, by omega⟩ E6_orb9_sub12_act E6_orb9_sub12_cert E6_orb9_sub12_wits E6_orb9_sub12_ddm_ok E6_orb9_sub12_wits_ok E6_orb9_sub12_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨13, by omega⟩ E6_orb9_sub13_act E6_orb9_sub13_cert E6_orb9_sub13_wits E6_orb9_sub13_ddm_ok E6_orb9_sub13_wits_ok E6_orb9_sub13_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨14, by omega⟩ E6_orb9_sub14_act E6_orb9_sub14_cert E6_orb9_sub14_wits E6_orb9_sub14_ddm_ok E6_orb9_sub14_wits_ok E6_orb9_sub14_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨15, by omega⟩ E6_orb9_sub15_act E6_orb9_sub15_cert E6_orb9_sub15_wits E6_orb9_sub15_ddm_ok E6_orb9_sub15_wits_ok E6_orb9_sub15_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨16, by omega⟩ E6_orb9_sub16_act E6_orb9_sub16_cert E6_orb9_sub16_wits E6_orb9_sub16_ddm_ok E6_orb9_sub16_wits_ok E6_orb9_sub16_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨17, by omega⟩ E6_orb9_sub17_act E6_orb9_sub17_cert E6_orb9_sub17_wits E6_orb9_sub17_ddm_ok E6_orb9_sub17_wits_ok E6_orb9_sub17_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨18, by omega⟩ E6_orb9_sub18_act E6_orb9_sub18_cert E6_orb9_sub18_wits E6_orb9_sub18_ddm_ok E6_orb9_sub18_wits_ok E6_orb9_sub18_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨19, by omega⟩ E6_orb9_sub19_act E6_orb9_sub19_cert E6_orb9_sub19_wits E6_orb9_sub19_ddm_ok E6_orb9_sub19_wits_ok E6_orb9_sub19_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨20, by omega⟩ E6_orb9_sub20_act E6_orb9_sub20_cert E6_orb9_sub20_wits E6_orb9_sub20_ddm_ok E6_orb9_sub20_wits_ok E6_orb9_sub20_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨21, by omega⟩ E6_orb9_sub21_act E6_orb9_sub21_cert E6_orb9_sub21_wits E6_orb9_sub21_ddm_ok E6_orb9_sub21_wits_ok E6_orb9_sub21_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨22, by omega⟩ E6_orb9_sub22_act E6_orb9_sub22_cert E6_orb9_sub22_wits E6_orb9_sub22_ddm_ok E6_orb9_sub22_wits_ok E6_orb9_sub22_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨23, by omega⟩ E6_orb9_sub23_act E6_orb9_sub23_cert E6_orb9_sub23_wits E6_orb9_sub23_ddm_ok E6_orb9_sub23_wits_ok E6_orb9_sub23_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨24, by omega⟩ E6_orb9_sub24_act E6_orb9_sub24_cert E6_orb9_sub24_wits E6_orb9_sub24_ddm_ok E6_orb9_sub24_wits_ok E6_orb9_sub24_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨25, by omega⟩ E6_orb9_sub25_act E6_orb9_sub25_cert E6_orb9_sub25_wits E6_orb9_sub25_ddm_ok E6_orb9_sub25_wits_ok E6_orb9_sub25_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨26, by omega⟩ E6_orb9_sub26_act E6_orb9_sub26_cert E6_orb9_sub26_wits E6_orb9_sub26_ddm_ok E6_orb9_sub26_wits_ok E6_orb9_sub26_act_ok d' hd'u hd'u1 hd'_act
      · exact d2_sub_loc_of_checks E6_vs E6_d2_actVs E6_d2_actRows E6_uL E6_d2_u1L (E6_orbW.getD 9 zero21L) hw_d2_21 E6_d2_subD0 E6_d2_subU1 hSubLen hD21 hU1pos hActRLen E6_actRows_eq E6_u_eq E6_u1_eq ⟨27, by omega⟩ E6_orb9_sub27_act E6_orb9_sub27_cert E6_orb9_sub27_wits E6_orb9_sub27_ddm_ok E6_orb9_sub27_wits_ok E6_orb9_sub27_act_ok d' hd'u hd'u1 hd'_act
    obtain ⟨w, hw_nn, hw_eq⟩ := depth2_tangent_complete (check_P6_all.2.1 0) (check_P6_all.2.2.1 0) (check_P6_all.2.2.2.1 0)
      E6_vs hB.2.2.1 hB.2.2.2.1 hAut_perm E hw_d2_21 (E6_orbU.getD 9 0) hu_d2_pos hE_stab
      E6_d2_actVs hD.2.2.2.1 hD.2.2.1 hact_zero hact_iff hnull2 (by decide : 0 < 28)
      (fun m => vecOfL (E6_d2_subD0.getD m.val zero21L))
      (fun m => (E6_d2_subU1.getD m.val 0 : ℝ)) hsubU1_pos
      (fun m => by rw [← E6_u_eq, ← dot21L_eq_vdot huL_21 (hsubD0_21 m), hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m, Int.cast_zero])
      (fun m => by rw [← E6_u1_eq, ← dot21L_eq_vdot hu1L_21 (hsubD0_21 m), hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m]; simp)
      (fun m v hv => by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
        have hget : E6_d2_actVs.getD idx 0 = E6_d2_actVs[idx] := by simp [List.getD, List.getElem?_eq_getElem hidx]
        rw [← hget, ← E6_actRows_eq idx hidx]
        have hltR : idx < E6_d2_actRows.length := by omega
        have hrmem : E6_d2_actRows.getD idx zero21L ∈ E6_d2_actRows := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltR]; exact List.getElem_mem hltR
        rw [← dot21L_eq_vdot (hsubD0_21 m) (hActRLen.2 _ hrmem)]
        exact_mod_cast hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m _ hrmem)
      hsub_diff hsub_loc hdu (fun v hv => hd_act v (hD.2.2.2.1 v hv) (hact_zero v hv))
    refine ⟨fun x => if x ∈ E then w x else 0, ?_, fun x => by dsimp only; split_ifs with hx; exact hw_nn x hx; exact le_rfl,
      E, fun k => ?_⟩
    · intro x hx
      have hxE : x ∈ E := by by_contra hn; simp [hn] at hx
      obtain ⟨⟨j', U'⟩, hp, rfl⟩ := Finset.mem_image.mp hxE
      exact ⟨j', U', (hmem_aut U').mp (Finset.mem_product.mp hp).2, rfl⟩
    · rw [hw_eq k]; refine Finset.sum_congr rfl fun x hx => by simp [hx]
  have horb_loc : ∀ j : Fin 11, ∀ d : Fin 21 → ℝ,
      vdot (sumRays E6_vs) d = 0 →
      (∀ v ∈ E6_vs, vdot (vecOfL (E6_orbW.getD j.val zero21L)) (vecZ2R (ray21Z v)) = 0 → 0 ≤ vdot d (vecZ2R (ray21Z v))) →
      ∃ c : (Fin 21 → ℝ) → ℝ,
        (∀ x, c x ≠ 0 → ∃ j' : Fin 11, ∃ U, IsAut6 (P6 0) U ∧
          x = ((E6_orbU.getD j'.val 0 : ℝ))⁻¹ • matAction21 U (vecOfL (E6_orbW.getD j'.val zero21L))) ∧
        (∀ x, 0 ≤ c x) ∧
        ∃ S : Finset (Fin 21 → ℝ), ∀ k, d k = ∑ x ∈ S, c x * (x k - (((E6_orbU.getD j.val 0 : ℝ))⁻¹ • vecOfL (E6_orbW.getD j.val zero21L)) k) := by
    intro j d hdu hd_act
    fin_cases j
    · exact d1_loc_of_checks E6_vs E6_rows E6_uL E6_orbW E6_orbU hOrbLen hW21 hUpos hRowsLen E6_rows_eq E6_u_eq ⟨0, by omega⟩ E6_orb0_act E6_orb0_cert E6_orb0_wits E6_orb0_ddm_ok E6_orb0_wits_ok E6_orb0_act_ok d hdu hd_act
    · exact d1_loc_of_checks E6_vs E6_rows E6_uL E6_orbW E6_orbU hOrbLen hW21 hUpos hRowsLen E6_rows_eq E6_u_eq ⟨1, by omega⟩ E6_orb1_act E6_orb1_cert E6_orb1_wits E6_orb1_ddm_ok E6_orb1_wits_ok E6_orb1_act_ok d hdu hd_act
    · exact d1_loc_of_checks E6_vs E6_rows E6_uL E6_orbW E6_orbU hOrbLen hW21 hUpos hRowsLen E6_rows_eq E6_u_eq ⟨2, by omega⟩ E6_orb2_act E6_orb2_cert E6_orb2_wits E6_orb2_ddm_ok E6_orb2_wits_ok E6_orb2_act_ok d hdu hd_act
    · exact d1_loc_of_checks E6_vs E6_rows E6_uL E6_orbW E6_orbU hOrbLen hW21 hUpos hRowsLen E6_rows_eq E6_u_eq ⟨3, by omega⟩ E6_orb3_act E6_orb3_cert E6_orb3_wits E6_orb3_ddm_ok E6_orb3_wits_ok E6_orb3_act_ok d hdu hd_act
    · exact d1_loc_of_checks E6_vs E6_rows E6_uL E6_orbW E6_orbU hOrbLen hW21 hUpos hRowsLen E6_rows_eq E6_u_eq ⟨4, by omega⟩ E6_orb4_act E6_orb4_cert E6_orb4_wits E6_orb4_ddm_ok E6_orb4_wits_ok E6_orb4_act_ok d hdu hd_act
    · exact d1_loc_of_checks E6_vs E6_rows E6_uL E6_orbW E6_orbU hOrbLen hW21 hUpos hRowsLen E6_rows_eq E6_u_eq ⟨5, by omega⟩ E6_orb5_act E6_orb5_cert E6_orb5_wits E6_orb5_ddm_ok E6_orb5_wits_ok E6_orb5_act_ok d hdu hd_act
    · exact d1_loc_of_checks E6_vs E6_rows E6_uL E6_orbW E6_orbU hOrbLen hW21 hUpos hRowsLen E6_rows_eq E6_u_eq ⟨6, by omega⟩ E6_orb6_act E6_orb6_cert E6_orb6_wits E6_orb6_ddm_ok E6_orb6_wits_ok E6_orb6_act_ok d hdu hd_act
    · exact d1_loc_of_checks E6_vs E6_rows E6_uL E6_orbW E6_orbU hOrbLen hW21 hUpos hRowsLen E6_rows_eq E6_u_eq ⟨7, by omega⟩ E6_orb7_act E6_orb7_cert E6_orb7_wits E6_orb7_ddm_ok E6_orb7_wits_ok E6_orb7_act_ok d hdu hd_act
    · exact d1_loc_of_checks E6_vs E6_rows E6_uL E6_orbW E6_orbU hOrbLen hW21 hUpos hRowsLen E6_rows_eq E6_u_eq ⟨8, by omega⟩ E6_orb8_act E6_orb8_cert E6_orb8_wits E6_orb8_ddm_ok E6_orb8_wits_ok E6_orb8_act_ok d hdu hd_act
    · exact horb_loc_d2 d hdu hd_act
    · exact d1_loc_of_checks E6_vs E6_rows E6_uL E6_orbW E6_orbU hOrbLen hW21 hUpos hRowsLen E6_rows_eq E6_u_eq ⟨10, by omega⟩ E6_orb10_act E6_orb10_cert E6_orb10_wits E6_orb10_ddm_ok E6_orb10_wits_ok E6_orb10_act_ok d hdu hd_act
  have hcone := l2g_form_inCone (check_P6_all.2.1 0) (check_P6_all.2.2.1 0) (check_P6_all.2.2.2.1 0)
    (hP6R_sym 0) E6_vs hB.2.2.1 hB.2.2.2.1 hvs_P hAut_perm hnull (by decide : 0 < 11)
    (fun j => vecOfL (E6_orbW.getD j.val zero21L))
    (fun j => (E6_orbU.getD j.val 0 : ℝ)) horbU_pos horb_u horb_nn hYsym hPY_pos horb_Y horb_loc
  have hcone' : InCone (fun r : Fin 36 => vecZ2R (ray21Z (E6_vs.getD r.val 0))) (yToVec21 Y) := by
    obtain ⟨c, hc_nn, hc_eq⟩ := hcone
    refine ⟨fun r => c ⟨r.val, by omega⟩, fun r => hc_nn _, fun k => ?_⟩
    rw [hc_eq k]
    refine Finset.sum_bij (fun (i : Fin E6_vs.length) _ => (⟨i.val, by omega⟩ : Fin 36)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 _ i2 _ h; exact Fin.ext (congrArg Fin.val h)
    · intro r _; exact ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  exact mat_eq_of_yToVec21_inCone (fun r : Fin 36 => E6_vs.getD r.val 0) hYsym hcone'


end HermiteSVP.Bkz.VoronoiExact6E6
