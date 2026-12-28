import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

section _mod_Submission_Labels
namespace HermiteSVP.Gen

def lbl_entry : Nat := 0
def lbl_bi_zero : Nat := 91
def lbl_biz_l : Nat := 92
def lbl_biz_d : Nat := 98
def lbl_bi_copy : Nat := 99
def lbl_bic_l : Nat := 100
def lbl_bic_d : Nat := 108
def lbl_bi_set_i64 : Nat := 109
def lbl_bisi_l : Nat := 112
def lbl_bisi_d : Nat := 118
def lbl_bi_neg : Nat := 119
def lbl_bin_l : Nat := 121
def lbl_bin_d : Nat := 132
def lbl_bi_add : Nat := 133
def lbl_bia_l : Nat := 135
def lbl_bia_d : Nat := 150
def lbl_bi_sub : Nat := 151
def lbl_bis_l : Nat := 153
def lbl_bis_d : Nat := 168
def lbl_bi_is_zero : Nat := 169
def lbl_biiz_l : Nat := 170
def lbl_biiz_y : Nat := 177
def lbl_biiz_n : Nat := 179
def lbl_bi_cmp_s : Nat := 181
def lbl_bics_lp : Nat := 191
def lbl_bics_l : Nat := 201
def lbl_bics_g : Nat := 203
def lbl_bics_e : Nat := 205
def lbl_bi_cmp_u : Nat := 207
def lbl_bicu_lp : Nat := 208
def lbl_bicu_l : Nat := 218
def lbl_bicu_g : Nat := 220
def lbl_bicu_e : Nat := 222
def lbl_bi_mul_u : Nat := 224
def lbl_mu_i : Nat := 236
def lbl_mu_j : Nat := 242
def lbl_mu_jd : Nat := 261
def lbl_mu_d : Nat := 267
def lbl_bi_mul_s : Nat := 269
def lbl_ms_na : Nat := 292
def lbl_ms_b : Nat := 298
def lbl_ms_nb : Nat := 313
def lbl_ms_m : Nat := 319
def lbl_ms_d : Nat := 335
def lbl_bi_div_u : Nat := 337
def lbl_du_l : Nat := 353
def lbl_du_sh : Nat := 366
def lbl_du_shd : Nat := 377
def lbl_du_ge : Nat := 388
def lbl_du_sb : Nat := 394
def lbl_du_sbd : Nat := 409
def lbl_du_next : Nat := 424
def lbl_du_d : Nat := 426
def lbl_bi_sdiv_pos : Nat := 428
def lbl_sdp_na : Nat := 448
def lbl_sdp_d : Nat := 454
def lbl_sdp_out : Nat := 473
def lbl_bi_cdiv_pos : Nat := 475
def lbl_cd_inc : Nat := 500
def lbl_cd_d : Nat := 509
def lbl_bi_fdiv_pos : Nat := 511
def lbl_fd_dec : Nat := 530
def lbl_fd_d : Nat := 540
def lbl_bi_round_div : Nat := 542
def lbl_rd_sx : Nat := 562
def lbl_rd_sxd : Nat := 568
def lbl_rd_p2 : Nat := 608
def lbl_rd_p2d : Nat := 620
def lbl_rd_inc : Nat := 630
def lbl_rd_il : Nat := 634
def lbl_rd_neg : Nat := 643
def lbl_rd_n2 : Nat := 660
def lbl_rd_n2d : Nat := 672
def lbl_rd_dec : Nat := 682
def lbl_rd_dl : Nat := 686
def lbl_rd_d : Nat := 696
def lbl_bi_isqrt : Nat := 698
def lbl_isq_l : Nat := 706
def lbl_isq_next : Nat := 751
def lbl_isq_d : Nat := 755
def lbl_bi_mul_small : Nat := 757
def lbl_bims_l : Nat := 759
def lbl_bims_d : Nat := 772
def lbl_bi_sext : Nat := 773
def lbl_bisx_cp : Nat := 775
def lbl_bisx_sign : Nat := 784
def lbl_bisx_pad : Nat := 785
def lbl_bisx_d : Nat := 791
def lbl_fp_gram_dot : Nat := 792
def lbl_fg_lp : Nat := 806
def lbl_fg_done : Nat := 841
def lbl_fp_chol_row : Nat := 850
def lbl_fc_j : Nat := 853
def lbl_fc_l : Nat := 878
def lbl_fc_mu_row : Nat := 897
def lbl_fc_mul : Nat := 904
def lbl_fc_ldone : Nat := 930
def lbl_fc_jnext : Nat := 961
def lbl_fc_done : Nat := 965
def lbl_fplll_run : Nat := 967
def lbl_fl_lp : Nat := 983
def lbl_fl_ldtmp : Nat := 990
def lbl_fl_ldtmp_d : Nat := 1008
def lbl_fl_sr : Nat := 1011
def lbl_fl_qok : Nat := 1039
def lbl_fl_updb : Nat := 1055
def lbl_fl_updb_d : Nat := 1096
def lbl_fl_updm : Nat := 1098
def lbl_fl_srn : Nat := 1138
def lbl_fl_srdone : Nat := 1142
def lbl_fl_sttmp : Nat := 1144
def lbl_fl_sttmp_d : Nat := 1162
def lbl_fl_sw : Nat := 1259
def lbl_fl_swd : Nat := 1268
def lbl_fl_sw1 : Nat := 1274
def lbl_fl_pass : Nat := 1288
def lbl_fl_cmu : Nat := 1290
def lbl_fl_cmud : Nat := 1309
def lbl_fl_done : Nat := 1319
def lbl_fp_enum_block : Nat := 1321
def lbl_en_init_bx : Nat := 1357
def lbl_en_init_rem0 : Nat := 1366
def lbl_en_fresh : Nat := 1425
def lbl_en_sj_lp : Nat := 1436
def lbl_en_sj_neg : Nat := 1490
def lbl_en_sj_next : Nat := 1510
def lbl_en_sj_done : Nat := 1515
def lbl_en_try : Nat := 1647
def lbl_en_leaf : Nat := 1773
def lbl_en_next : Nat := 1803
def lbl_en_up : Nat := 1812
def lbl_en_done : Nat := 1819
def lbl_db_row_swap : Nat := 1822
def lbl_dbrs_lp : Nat := 1827
def lbl_dbrs_done : Nat := 1835
def lbl_db_row_addmul : Nat := 1836
def lbl_dbra_lp : Nat := 1841
def lbl_dbra_neg : Nat := 1879
def lbl_dbra_next : Nat := 1901
def lbl_dbra_done : Nat := 1905
def lbl_fp_euclid_primal : Nat := 1907
def lbl_ep_cp : Nat := 1924
def lbl_ep_r_init : Nat := 1932
def lbl_ep_r_lp : Nat := 1934
def lbl_ep_w_lp : Nat := 1946
def lbl_ep_abs1 : Nat := 1967
def lbl_ep_abs2 : Nat := 1970
def lbl_ep_q_pos : Nat := 1975
def lbl_ep_swap : Nat := 1983
def lbl_ep_r_next : Nat := 1990
def lbl_ep_done : Nat := 2004
def lbl_fp_dual_setup : Nat := 2016
def lbl_ds_i_lp : Nat := 2030
def lbl_ds_j_lp : Nat := 2045
def lbl_ds_t_lp : Nat := 2087
def lbl_ds_store : Nat := 2182
def lbl_ds_i_next : Nat := 2232
def lbl_ds_d_init : Nat := 2246
def lbl_ds_d_lp : Nat := 2257
def lbl_ds_done : Nat := 2345
def lbl_fp_euclid_dual : Nat := 2357
def lbl_ed_cp : Nat := 2374
def lbl_ed_rnd_lp : Nat := 2385
def lbl_ed_scan : Nat := 2401
def lbl_ed_sabs : Nat := 2409
def lbl_ed_set_min : Nat := 2411
def lbl_ed_cnt_only : Nat := 2413
def lbl_ed_scan_next : Nat := 2414
def lbl_ed_scan_done : Nat := 2416
def lbl_ed_red_init : Nat := 2425
def lbl_ed_red_lp : Nat := 2427
def lbl_ed_abs1 : Nat := 2453
def lbl_ed_abs2 : Nat := 2456
def lbl_ed_q_pos : Nat := 2462
def lbl_ed_red_next : Nat := 2470
def lbl_ed_done : Nat := 2484
def lbl_fpdbkz_main : Nat := 2496
def lbl_db_in_i : Nat := 2588
def lbl_db_in_c : Nat := 2591
def lbl_db_in_inext : Nat := 2614
def lbl_db_in_done : Nat := 2618
def lbl_db_tours_init : Nat := 2630
def lbl_db_tour_lp : Nat := 2648
def lbl_db_fwd_lp : Nat := 2661
def lbl_db_bwd_init : Nat := 2706
def lbl_db_bwd_lp : Nat := 2717
def lbl_db_tour_next : Nat := 2796
def lbl_db_final_primal : Nat := 2810
def lbl_db_out_row0 : Nat := 2816
def lbl_db_out_lp : Nat := 2817
def lbl_db_halt : Nat := 2834

def FP_N : Nat := 1024
def FP_MAX_Q : Nat := 19
def DBKZ_K : Nat := 19
def DBKZ_L_EXP : Nat := 20
def FP_P_WORDS : Nat := 39
def FP_P : Nat := 2496
def FP_L_B : Nat := 9
def FP_L_BTMP : Nat := 30
def FP_L_MU : Nat := 40
def FP_L_W : Nat := 83
def FP_DELTA_NUM : Nat := 2046
def FP_DELTA_DEN : Nat := 2047

end HermiteSVP.Gen

end _mod_Submission_Labels

section _mod_Submission_LLLMathGen

/-!
# General `k`-Dimensional Exact Bareiss Gram-Schmidt, `delta`-LLL, and Enumeration Math

Parameterized over arbitrary `k : Nat`, zero dimension-specific casework.
Uses the bordered-minor identity (`Matrix.det_fromBlocks₁₁` / Schur complement) to prove:
- `bareiss_step`: `bD G m * minorB G (m + 1) i j = bD G (m + 1) * minorB G m i j - minorB G m i m * minorB G m j m`
- `qform_eq_sum_bareiss`: exact decomposition of `qform G x` in terms of `bD G` and `minorB G j t j`
- `lll_swap_bD`: exact `bD G i` formula under adjacent row swap `(i - 1, i)`
- `lll_lovasz_chain`: `gsNormSq 0 ≤ (δ - 1/4)⁻¹ ^ j * gsNormSq j`
- `cdiv_enum_invariant`: exact soundness of the ceiling-recurrence enumeration
-/

namespace HermiteSVP.Gen

open scoped BigOperators

/-- Row-basis Gram matrix `G i j = ∑ r, B i r * B j r`. -/
def gramMat {k : Nat} (B : Fin k → Fin k → Int) : Matrix (Fin k) (Fin k) Int :=
  Matrix.of fun i j => ∑ r : Fin k, B i r * B j r

def qform {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (x : Fin k → Int) : Int :=
  ∑ i : Fin k, ∑ j : Fin k, x i * G i j * x j

def InRowLat {k : Nat} (B : Fin k → Fin k → Int) (v : Fin k → Int) : Prop :=
  ∃ c : Fin k → Int, ∀ r : Fin k, v r = ∑ j : Fin k, c j * B j r

def SameRowLat {k : Nat} (B0 B : Fin k → Fin k → Int) : Prop :=
  (∀ i : Fin k, InRowLat B0 (B i)) ∧ (∀ i : Fin k, InRowLat B (B0 i))

/-- Bordered `(m + 1) × (m + 1)` submatrix of `G` with rows `[0..m-1, i]` and cols `[0..m-1, j]`. -/
def borderSub {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (m i j : Nat)
    (hm : m ≤ k) (hi : i < k) (hj : j < k) : Matrix (Fin (m + 1)) (Fin (m + 1)) Int :=
  Matrix.of fun a b =>
    G (if h : a.val < m then ⟨a.val, by omega⟩ else ⟨i, hi⟩)
      (if h : b.val < m then ⟨b.val, by omega⟩ else ⟨j, hj⟩)

/-- Leading `m × m` principal minor `bD G m` (with `bD G 0 = 1`). -/
def bD {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (m : Nat) : Int :=
  if h : m ≤ k then
    (Matrix.of fun a b : Fin m => G ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det
  else 0

/-- Bordered minor `minorB G m i j` (equals `M^{(m)}[i][j]` after `m` Bareiss steps). -/
def minorB {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (m i j : Nat) : Int :=
  if h : m ≤ k ∧ i < k ∧ j < k then
    (borderSub G m i j h.1 h.2.1 h.2.2).det
  else 0

theorem bD_zero {k : Nat} (G : Matrix (Fin k) (Fin k) Int) : bD G 0 = 1 := by
  simp [bD]

theorem bD_self {k : Nat} (G : Matrix (Fin k) (Fin k) Int) : bD G k = G.det := by
  simp only [bD, le_rfl, dite_true]
  congr 1

theorem minorB_zero {k : Nat} (G : Matrix (Fin k) (Fin k) Int) {i j : Nat}
    (hi : i < k) (hj : j < k) : minorB G 0 i j = G ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [minorB, Nat.zero_le, hi, hj, and_self, dite_true]
  rw [Matrix.det_fin_one]
  simp [borderSub]

theorem minorB_diag {k : Nat} (G : Matrix (Fin k) (Fin k) Int) {m : Nat} (hm : m < k) :
    minorB G m m m = bD G (m + 1) := by
  simp only [minorB, bD, (show m ≤ k by omega), hm, (show m + 1 ≤ k by omega), and_self, dite_true]
  congr 1; ext a b
  simp only [borderSub, Matrix.of_apply]
  have ha : (if h : a.val < m then (⟨a.val, by omega⟩ : Fin k) else ⟨m, hm⟩) = ⟨a.val, by omega⟩ := by
    split_ifs with h
    · rfl
    · exact Fin.ext (show m = a.val by omega)
  have hb : (if h : b.val < m then (⟨b.val, by omega⟩ : Fin k) else ⟨m, hm⟩) = ⟨b.val, by omega⟩ := by
    split_ifs with h
    · rfl
    · exact Fin.ext (show m = b.val by omega)
  simp only [ha, hb]

theorem minorB_symm {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hsym : G.IsSymm) (m i j : Nat) : minorB G m i j = minorB G m j i := by
  by_cases h : m ≤ k ∧ i < k ∧ j < k
  · simp only [minorB, h.1, h.2.1, h.2.2, and_self, dite_true]
    rw [← Matrix.det_transpose]
    congr 1; ext a b
    simp only [Matrix.transpose_apply, borderSub, Matrix.of_apply]
    exact congrFun (congrFun hsym.eq _) _
  · have h' : ¬(m ≤ k ∧ j < k ∧ i < k) := fun ⟨a, b, c⟩ => h ⟨a, c, b⟩
    simp [minorB, h, h']

/-- **Schur-Complement Bareiss / Sylvester Identity** (exact integer version over ANY `G`):
For `m < k`, `i < k`, `j < k`, if `bD G m ≠ 0`, then:
```
  bD G m * minorB G (m + 1) i j =
    bD G (m + 1) * minorB G m i j - minorB G m i m * minorB G m m j.
```
Proof: cast to `ℚ`, invert the leading `m × m` block `A` via `Matrix.det_fromBlocks₁₁`, and
observe the 2×2 Schur complement identity `(a*d - b*c) = (a) * (d - b*a⁻¹*c)`! -/
theorem bareiss_step {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    {m i j : Nat} (hm : m < k) (hi : i < k) (hj : j < k) (hd : bD G m ≠ 0) :
    bD G m * minorB G (m + 1) i j =
      bD G (m + 1) * minorB G m i j - minorB G m i m * minorB G m m j := by
  -- Work over ℚ using the Schur complement of the leading m×m block A
  let A : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun a b => (G ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℚ)
  have hAdet : A.det = (bD G m : ℚ) := by
    simp only [bD, (show m ≤ k by omega), dite_true, A]
    rw [Int.cast_det]; congr 1
  have hA_ne : A.det ≠ 0 := by rw [hAdet]; exact_mod_cast hd
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA_ne)
  -- Helper: bordered (m+1)×(m+1) det over ℚ equals A.det * (G_{p,q} - row_p * A⁻¹ * col_q)
  let s : (p q : Nat) → p < k → q < k → ℚ := fun p q hp hq =>
    (G ⟨p, hp⟩ ⟨q, hq⟩ : ℚ) -
      (((Matrix.of fun (_ : Fin 1) (c : Fin m) => (G ⟨p, hp⟩ ⟨c.val, by omega⟩ : ℚ)) * A⁻¹) *
        (Matrix.of fun (r : Fin m) (_ : Fin 1) => (G ⟨r.val, by omega⟩ ⟨q, hq⟩ : ℚ))) 0 0
  have hbord : ∀ (p q : Nat) (hp : p < k) (hq : q < k),
      (minorB G m p q : ℚ) = A.det * s p q hp hq := by
    intro p q hp hq
    simp only [minorB, (show m ≤ k by omega), hp, hq, and_self, dite_true]
    let B : Matrix (Fin m) (Fin 1) ℚ := Matrix.of fun r _ => (G ⟨r.val, by omega⟩ ⟨q, hq⟩ : ℚ)
    let C : Matrix (Fin 1) (Fin m) ℚ := Matrix.of fun _ c => (G ⟨p, hp⟩ ⟨c.val, by omega⟩ : ℚ)
    let D : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => (G ⟨p, hp⟩ ⟨q, hq⟩ : ℚ)
    have hdet_eq : ((borderSub G m p q (by omega) hp hq).det : ℚ) =
        (Matrix.fromBlocks A B C D).det := by
      rw [Int.cast_det]
      let e : Fin (m + 1) ≃ Fin m ⊕ Fin 1 := finSumFinEquiv.symm
      rw [← Matrix.det_reindex_self e]
      congr 1; ext a b
      cases a with
      | inl a => cases b with
        | inl b => simp [e, borderSub, A, finSumFinEquiv_symm_apply_castAdd]
        | inr b => fin_cases b; simp [e, borderSub, B, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
      | inr a => fin_cases a; cases b with
        | inl b => simp [e, borderSub, C, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
        | inr b => fin_cases b; simp [e, borderSub, D, finSumFinEquiv_symm_apply_natAdd]
    rw [hdet_eq, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one]
    simp [D, C, B, s]
  -- Similarly, the (m+2)×(m+2) bordered matrix has Schur complement 2×2 matrix S = [[s_mm, s_mj], [s_im, s_ij]]!
  have h2 : (minorB G (m + 1) i j : ℚ) =
      A.det * (s m m hm hm * s i j hi hj - s i m hi hm * s m j hm hj) := by
    simp only [minorB, (show m + 1 ≤ k by omega), hi, hj, and_self, dite_true]
    let B : Matrix (Fin m) (Fin 2) ℚ := Matrix.of fun r c =>
      (G ⟨r.val, by omega⟩ ⟨if c.val = 0 then m else j, by split_ifs <;> omega⟩ : ℚ)
    let C : Matrix (Fin 2) (Fin m) ℚ := Matrix.of fun r c =>
      (G ⟨if r.val = 0 then m else i, by split_ifs <;> omega⟩ ⟨c.val, by omega⟩ : ℚ)
    let D : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun r c =>
      (G ⟨if r.val = 0 then m else i, by split_ifs <;> omega⟩
         ⟨if c.val = 0 then m else j, by split_ifs <;> omega⟩ : ℚ)
    have hdet_eq : ((borderSub G (m + 1) i j (by omega) hi hj).det : ℚ) =
        (Matrix.fromBlocks A B C D).det := by
      rw [Int.cast_det]
      let e : Fin (m + 2) ≃ Fin m ⊕ Fin 2 := finSumFinEquiv.symm
      rw [← Matrix.det_reindex_self e]
      congr 1; ext a b
      cases a with
      | inl a => cases b with
        | inl b =>
          simp [e, borderSub, A, finSumFinEquiv_symm_apply_castAdd, a.isLt, b.isLt,
            Nat.lt_succ_of_lt a.isLt, Nat.lt_succ_of_lt b.isLt]
        | inr b =>
          fin_cases b <;> simp [e, borderSub, B, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, a.isLt, Nat.lt_succ_of_lt a.isLt]
      | inr a => fin_cases a <;> cases b with
        | inl b =>
          simp [e, borderSub, C, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, b.isLt, Nat.lt_succ_of_lt b.isLt]
        | inr b =>
          fin_cases b <;> simp [e, borderSub, D]
    rw [hdet_eq, Matrix.det_fromBlocks₁₁, Matrix.det_fin_two]
    congr 1
    have hschur : ∀ a b : Fin 2, (D - C * ⅟A * B) a b =
        s (if a.val = 0 then m else i) (if b.val = 0 then m else j)
          (by split_ifs <;> omega) (by split_ifs <;> omega) := by
      intro a b
      rw [Matrix.invOf_eq_nonsing_inv]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, D, C, B, s]
    have h00 := hschur 0 0
    have h11 := hschur 1 1
    have h10 := hschur 1 0
    have h01 := hschur 0 1
    simp only [Fin.val_zero, Fin.val_one, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false] at h00 h11 h10 h01
    rw [h00, h11, h10, h01]; ring
  have hQ : (bD G m : ℚ) * (minorB G (m + 1) i j : ℚ) =
      (bD G (m + 1) : ℚ) * (minorB G m i j : ℚ) - (minorB G m i m : ℚ) * (minorB G m m j : ℚ) := by
    rw [← minorB_diag G hm, hbord m m hm hm, hbord i j hi hj, hbord i m hi hm, hbord m j hm hj, h2, hAdet]
    ring
  exact_mod_cast hQ

/-- Positive-definiteness of `gramMat B` when `(Matrix.of B).det ≠ 0`. -/
theorem qform_gram_pos {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (x : Fin k → Int) (hx : x ≠ 0) :
    0 < qform (gramMat B) x := by
  have hsq : qform (gramMat B) x = ∑ r : Fin k, (∑ i : Fin k, x i * B i r) ^ 2 := by
    unfold qform gramMat; simp only [Matrix.of_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, x i * (B i r * B j r) * x j
        = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, x i * (B i r * B j r) * x j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, x i * (B i r * B j r) * x j := Finset.sum_comm
      _ = ∑ r : Fin k, (∑ i : Fin k, x i * B i r) ^ 2 :=
          Finset.sum_congr rfl fun r _ => by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsq]
  have hnn : ∀ r : Fin k, 0 ≤ (∑ i : Fin k, x i * B i r) ^ 2 := fun _ => sq_nonneg _
  by_contra hle; push Not at hle
  have hall0 : ∀ r : Fin k, (∑ i : Fin k, x i * B i r) = 0 := fun r => by
    have := Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hnn r) |>.mp
      (le_antisymm hle (Finset.sum_nonneg fun r _ => hnn r)) r (Finset.mem_univ r)
    exact sq_eq_zero_iff.mp this
  have hmul : (Matrix.of B).transpose.mulVec x = 0 := funext fun r => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply]
    simpa [mul_comm] using hall0 r
  have hadj := congrArg ((Matrix.of B).transpose.adjugate.mulVec) hmul
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, Matrix.det_transpose] at hadj
  exact hx (funext fun i => (mul_eq_zero.mp (congrFun hadj i)).resolve_left hdet)

/-- Every leading minor `bD (gramMat B) m` is strictly positive when `det B ≠ 0`. -/
theorem bD_gram_pos {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {m : Nat} (hm : m ≤ k) :
    0 < bD (gramMat B) m := by
  simp only [bD, hm, dite_true]
  let M : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun a r => (B ⟨a.val, by omega⟩ r : ℝ)
  have hGM : (Matrix.of fun a b : Fin m => (gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ)) =
      M * M.transpose := by
    ext a b; simp [gramMat, M, Matrix.mul_apply]
  have hpd : Matrix.PosDef (Matrix.of fun a b : Fin m => (gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ)) := by
    rw [hGM]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simp [Matrix.IsHermitian], ?_⟩
    intro x hx
    have hval : star x ⬝ᵥ (M * M.transpose).mulVec x = ∑ r : Fin k, (∑ a : Fin m, x a * M a r) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, M, sq]
      calc ∑ a : Fin m, x a * ∑ b : Fin m, (∑ r : Fin k, (B ⟨a.val, by omega⟩ r : ℝ) * (B ⟨b.val, by omega⟩ r : ℝ)) * x b
          = ∑ a : Fin m, ∑ b : Fin m, ∑ r : Fin k, x a * ((B ⟨a.val, by omega⟩ r : ℝ) * (B ⟨b.val, by omega⟩ r : ℝ)) * x b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin k, ∑ a : Fin m, ∑ b : Fin m, x a * (B ⟨a.val, by omega⟩ r : ℝ) * (x b * (B ⟨b.val, by omega⟩ r : ℝ)) := by
            calc _ = ∑ a : Fin m, ∑ r : Fin k, ∑ b : Fin m, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ r : Fin k, ∑ a : Fin m, ∑ b : Fin m, _ := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ r : Fin k, (∑ a : Fin m, x a * (B ⟨a.val, by omega⟩ r : ℝ)) *
              (∑ b : Fin m, x b * (B ⟨b.val, by omega⟩ r : ℝ)) :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    rw [hval]
    have hnn : ∀ r : Fin k, 0 ≤ (∑ a : Fin m, x a * M a r) ^ 2 := fun _ => sq_nonneg _
    have hne : ∃ r : Fin k, ∑ a : Fin m, x a * M a r ≠ 0 := by
      by_contra hall; push Not at hall
      let y : Fin k → ℝ := fun i => if hi : i.val < m then x ⟨i.val, hi⟩ else 0
      have hmul : (Matrix.of fun i j => (B i j : ℝ)).transpose.mulVec y = 0 := funext fun r => by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply, y]
        have hsum : ∑ i : Fin k, (B i r : ℝ) * (if hi : i.val < m then x ⟨i.val, hi⟩ else 0) =
            ∑ a : Fin m, x a * M a r := by
          have hf : ∑ i : Fin k, (B i r : ℝ) * (if hi : i.val < m then x ⟨i.val, hi⟩ else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), (B i r : ℝ) * (if hi : i.val < m then x ⟨i.val, hi⟩ else 0) := by
            symm
            exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [hi]
          rw [hf]; symm
          refine Finset.sum_nbij (fun a : Fin m => (⟨a.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro a _; simp [a.isLt]
          · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.val, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
          · intro a _; simp [M, a.isLt, mul_comm]
        rw [hsum]; exact hall r
      have hdetR : (Matrix.of fun i j => (B i j : ℝ)).det ≠ 0 := by
        have : (Matrix.of fun i j => (B i j : ℝ)).det = ((Matrix.of B).det : ℝ) := by
          rw [Int.cast_det]; congr 1
        rw [this]; exact_mod_cast hdet
      have hadj := congrArg ((Matrix.of fun i j => (B i j : ℝ)).transpose.adjugate.mulVec) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_zero, Matrix.det_transpose] at hadj
      apply hx; funext a
      have := congrFun hadj ⟨a.val, by omega⟩
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hdetR, false_or, y, a.isLt, dite_true] at this
      exact this
    obtain ⟨r0, hr0⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hr0) (Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ r0))
  have hposR : 0 < (Matrix.of fun a b : Fin m => (gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ)).det :=
    hpd.det_pos
  have hcast : (Matrix.of fun a b : Fin m => (gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ)).det =
      ((Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det : ℝ) := by
    rw [Int.cast_det]; congr 1
  rw [hcast] at hposR
  exact_mod_cast hposR

/-- Ceiling integer division `⌈a / b⌉` for `b > 0`. -/
def cdiv (a b : Int) : Int := (a + b - 1) / b

theorem le_cdiv_mul {a b : Int} (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have hdiv := Int.mul_ediv_add_emod (a + b - 1) b
  have hmod_lt : (a + b - 1) % b < b := Int.emod_lt_of_pos _ hb
  nlinarith

theorem cdiv_le_of_le_mul {a b c : Int} (hb : 0 < b) (h : a ≤ c * b) : cdiv a b ≤ c := by
  unfold cdiv
  have hdiv := Int.mul_ediv_add_emod (a + b - 1) b
  have hmod_nn : 0 ≤ (a + b - 1) % b := Int.emod_nonneg _ hb.ne'
  nlinarith

end HermiteSVP.Gen

end _mod_Submission_LLLMathGen

section _mod_Submission_LLLMathGen2

/-!
# Row Operations, `lllPhi`, Gram-Schmidt Bridge, and Exact LLL/Enum Bounds

Extends `LLLMathGen` without editing it so builds stay incremental.
Covers:
- `rowSwap`, `rowUpdate` invariance (`SameRowLat`, `det^2`, `bD`, `lllPhi`, `minorB`)
- `lll_swap_decreases_bD` and `lll_swap_decreases_phi` (exact `delta_num / delta_den` potential drop)
- Gram-Schmidt orthogonalization `bStar` over `ℚ` tied directly to `bD` and `minorB`
- `qform_eq_sum_bareiss` (exact quadratic-form decomposition for enumeration soundness)
- `lll_lovasz_chain`, `lll_bstar_sq_lower`, `lll_bstar_sq_upper`
-/

namespace HermiteSVP.Gen

open scoped BigOperators

/-- Swap rows `i` and `j` of a `k × k` integer row-basis `B`. -/
def rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) : Fin k → Fin k → Int :=
  fun a r => B (Equiv.swap i j a) r

/-- Elementary row update: `B[i] := B[i] - q * B[j]`. -/
def rowUpdate {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (q : Int) : Fin k → Fin k → Int :=
  fun a r => if a = i then B i r - q * B j r else B a r

/-- LLL potential `Φ(G) = ∏_{m=1}^{k-1} bD G m` (positive integer whenever `det B ≠ 0`). -/
def lllPhi {k : Nat} (G : Matrix (Fin k) (Fin k) Int) : Int :=
  ∏ m ∈ Finset.Ico 1 k, bD G m

theorem rowSwap_invol {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) :
    rowSwap (rowSwap B i j) i j = B := by
  funext a r; simp [rowSwap]

theorem inRowLat_rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (v : Fin k → Int) :
    InRowLat (rowSwap B i j) v ↔ InRowLat B v := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun a => c (Equiv.swap i j a), fun r => ?_⟩
    rw [hc r]
    exact Fintype.sum_equiv (Equiv.swap i j) _ _ fun a => by simp [rowSwap]
  · rintro ⟨c, hc⟩
    refine ⟨fun a => c (Equiv.swap i j a), fun r => ?_⟩
    rw [hc r]
    exact Fintype.sum_equiv (Equiv.swap i j) _ _ fun a => by simp [rowSwap]

theorem sameRowLat_rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) :
    SameRowLat B (rowSwap B i j) := by
  constructor
  · intro a; exact ⟨fun t => if t = Equiv.swap i j a then 1 else 0, fun r => by simp [rowSwap]⟩
  · intro a; exact ⟨fun t => if t = Equiv.swap i j a then 1 else 0, fun r => by simp [rowSwap]⟩

theorem sameRowLat_refl {k : Nat} (B : Fin k → Fin k → Int) : SameRowLat B B :=
  ⟨fun a => ⟨fun t => if t = a then 1 else 0, fun r => by simp⟩,
   fun a => ⟨fun t => if t = a then 1 else 0, fun r => by simp⟩⟩

theorem sameRowLat_trans {k : Nat} {B0 B1 B2 : Fin k → Fin k → Int}
    (h1 : SameRowLat B0 B1) (h2 : SameRowLat B1 B2) : SameRowLat B0 B2 := by
  have step : ∀ {A B : Fin k → Fin k → Int} {v : Fin k → Int},
      (∀ i, InRowLat A (B i)) → InRowLat B v → InRowLat A v := by
    intro A B v hAB ⟨c, hc⟩
    choose C hC using hAB
    refine ⟨fun l => ∑ j : Fin k, c j * C j l, fun r => ?_⟩
    rw [hc r]
    calc ∑ j : Fin k, c j * B j r
        = ∑ j : Fin k, c j * ∑ l : Fin k, C j l * A l r :=
          Finset.sum_congr rfl fun j _ => by rw [hC j r]
      _ = ∑ j : Fin k, ∑ l : Fin k, c j * C j l * A l r :=
          Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : Fin k, ∑ j : Fin k, c j * C j l * A l r := Finset.sum_comm
      _ = ∑ l : Fin k, (∑ j : Fin k, c j * C j l) * A l r :=
          Finset.sum_congr rfl fun l _ => (Finset.sum_mul ..).symm
  exact ⟨fun i => step h1.1 (h2.1 i), fun i => step h2.2 (h1.2 i)⟩

theorem sameRowLat_rowUpdate {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Fin k} (hij : i ≠ j) (q : Int) : SameRowLat B (rowUpdate B i j q) := by
  constructor
  · intro a
    by_cases ha : a = i
    · subst ha
      refine ⟨fun t => if t = a then 1 else if t = j then -q else 0, fun r => ?_⟩
      simp only [rowUpdate, ite_true]
      have hsum : ∑ t : Fin k, (if t = a then (1 : Int) else if t = j then -q else 0) * B t r =
          B a r + (-q) * B j r := by
        calc _ = ∑ t : Fin k, ((if t = a then B a r else 0) + (if t = j then (-q) * B j r else 0)) :=
              Finset.sum_congr rfl fun t _ => by
                by_cases h1 : t = a
                · subst h1; simp [hij]
                · by_cases h2 : t = j
                  · subst h2; simp [h1]
                  · simp [h1, h2]
          _ = B a r + (-q) * B j r := by rw [Finset.sum_add_distrib]; simp
      rw [hsum]; ring
    · refine ⟨fun t => if t = a then 1 else 0, fun r => ?_⟩
      rw [Finset.sum_eq_single a]
      · simp [rowUpdate, ha]
      · intro t _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a
    by_cases ha : a = i
    · subst ha
      refine ⟨fun t => if t = a then 1 else if t = j then q else 0, fun r => ?_⟩
      have hsum : ∑ t : Fin k, (if t = a then (1 : Int) else if t = j then q else 0) * rowUpdate B a j q t r =
          (B a r - q * B j r) + q * B j r := by
        calc _ = ∑ t : Fin k, ((if t = a then B a r - q * B j r else 0) +
                (if t = j then q * B j r else 0)) :=
              Finset.sum_congr rfl fun t _ => by
                by_cases h1 : t = a
                · subst h1; simp [rowUpdate, hij]
                · by_cases h2 : t = j
                  · subst h2; simp [rowUpdate, h1]
                  · simp [h1, h2]
          _ = _ := by rw [Finset.sum_add_distrib]; simp
      rw [hsum]; ring
    · refine ⟨fun t => if t = a then 1 else 0, fun r => ?_⟩
      rw [Finset.sum_eq_single a]
      · simp [rowUpdate, ha]
      · intro t _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim

theorem det_rowSwap {k : Nat} (B : Fin k → Fin k → Int) {i j : Fin k} (hij : i ≠ j) :
    (Matrix.of (rowSwap B i j)).det = -(Matrix.of B).det := by
  have heq : Matrix.of (rowSwap B i j) = (Matrix.of B).submatrix (Equiv.swap i j) id := rfl
  rw [heq, Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

theorem det_sq_rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) :
    (Matrix.of (rowSwap B i j)).det ^ 2 = (Matrix.of B).det ^ 2 := by
  by_cases hij : i = j
  · subst hij
    have : rowSwap B i i = B := by funext a r; simp [rowSwap]
    rw [this]
  · rw [det_rowSwap B hij]; ring

theorem det_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) {i j : Fin k} (hij : i ≠ j) (q : Int) :
    (Matrix.of (rowUpdate B i j q)).det = (Matrix.of B).det := by
  have heq : Matrix.of (rowUpdate B i j q) =
      (Matrix.of B).updateRow i (Matrix.of B i + (-q) • Matrix.of B j) := by
    ext a r
    by_cases ha : a = i
    · subst ha; simp [rowUpdate, sub_eq_add_neg]
    · simp [rowUpdate, ha]
  rw [heq, Matrix.det_updateRow_add_smul_self _ hij]

theorem gramMat_rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (a b : Fin k) :
    gramMat (rowSwap B i j) a b = gramMat B (Equiv.swap i j a) (Equiv.swap i j b) := by
  simp [gramMat, rowSwap]

theorem bD_rowSwap_adj_ne {k : Nat} (B : Fin k → Fin k → Int) {i : Nat} (hi : 1 ≤ i) (hik : i < k)
    {m : Nat} (hm : m ≤ k) (hne : m ≠ i) :
    bD (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) m = bD (gramMat B) m := by
  simp only [bD, hm, dite_true]
  by_cases hlt : m < i
  · congr 1; ext a b
    have h1 : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h3 : (⟨b.val, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h4 : (⟨b.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [gramMat_rowSwap, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  · have hgt : i < m := by omega
    let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨i - 1, by omega⟩ ⟨i, hgt⟩
    have hsub : (Matrix.of fun a b : Fin m =>
        gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
        (Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).submatrix σ σ := by
      ext a b
      simp only [Matrix.of_apply, Matrix.submatrix_apply, gramMat_rowSwap]
      have hmap : ∀ x : Fin m, Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ ⟨x.val, by omega⟩ =
          ⟨(σ x).val, by omega⟩ := by
        intro x
        by_cases h1 : x = ⟨i - 1, by omega⟩
        · subst h1; simp [σ, Equiv.swap_apply_left]
        · by_cases h2 : x = ⟨i, hgt⟩
          · subst h2; simp [σ, Equiv.swap_apply_right]
          · have hx1 : (⟨x.val, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h =>
              h1 (Fin.ext (congrArg (fun z : Fin k => z.val) h))
            have hx2 : (⟨x.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h =>
              h2 (Fin.ext (congrArg (fun z : Fin k => z.val) h))
            simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      rw [hmap a, hmap b]
    have hdet_eq : ((Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).submatrix σ σ).det =
        (Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det := by
      have hsplit : (Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).submatrix σ σ =
          ((Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).submatrix id σ).submatrix σ id := rfl
      rw [hsplit, Matrix.det_permute, Matrix.det_permute']
      have hne' : (⟨i - 1, by omega⟩ : Fin m) ≠ ⟨i, hgt⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hs : (Equiv.Perm.sign σ : Int) * (Equiv.Perm.sign σ : Int) = 1 := by
        rw [Equiv.Perm.sign_swap hne']; norm_num
      change (Equiv.Perm.sign σ : Int) * ((Equiv.Perm.sign σ : Int) * _) = _
      rw [← mul_assoc, hs, one_mul]
    rw [hsub, hdet_eq]

theorem bD_rowSwap_adj_eq {k : Nat} (B : Fin k → Fin k → Int) {i : Nat} (hi : 1 ≤ i) (hik : i < k) :
    bD (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) i = minorB (gramMat B) (i - 1) i i := by
  simp only [bD, minorB, (show i ≤ k by omega), (show i - 1 ≤ k by omega), hik, and_self, dite_true]
  let e : Fin i ≃ Fin (i - 1 + 1) := finCongr (by omega)
  rw [← Matrix.det_reindex_self e]
  congr 1; ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, borderSub, gramMat_rowSwap]
  have hmap : ∀ x : Fin (i - 1 + 1),
      Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ ⟨(e.symm x).val, by omega⟩ =
        if h : x.val < i - 1 then ⟨x.val, by omega⟩ else ⟨i, hik⟩ := by
    intro x
    have hv : (e.symm x).val = x.val := rfl
    by_cases hlt : x.val < i - 1
    · have h1 : (⟨(e.symm x).val, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp [hv] at this; omega
      have h2 : (⟨(e.symm x).val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
        have := congrArg Fin.val h; simp [hv] at this; omega
      rw [dif_pos hlt, Equiv.swap_apply_of_ne_of_ne h1 h2]; exact Fin.ext hv
    · have heq : (⟨(e.symm x).val, by omega⟩ : Fin k) = ⟨i - 1, by omega⟩ :=
        Fin.ext (by simp [hv]; omega)
      rw [dif_neg hlt, heq, Equiv.swap_apply_left]
  rw [hmap a, hmap b]

theorem bD_rowUpdate_eq {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hji : j < i) (hik : i < k) (q : Int) {m : Nat} (hm : m ≤ k) :
    bD (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) m = bD (gramMat B) m := by
  simp only [bD, hm, dite_true]
  by_cases hle : m ≤ i
  · congr 1; ext a b
    have ha : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hb : (⟨b.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [gramMat, Matrix.of_apply, rowUpdate, ha, hb, ite_false]
  · have hlt : i < m := by omega
    let M : Matrix (Fin m) (Fin k) Int := Matrix.of fun a r => B ⟨a.val, by omega⟩ r
    let M' : Matrix (Fin m) (Fin k) Int := Matrix.of fun a r =>
      rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q ⟨a.val, by omega⟩ r
    let U : Matrix (Fin m) (Fin m) Int := Matrix.of fun a b =>
      if a = b then 1 else if a.val = i ∧ b.val = j then -q else 0
    have hMM : M' = U * M := by
      ext a r
      simp only [M', M, U, Matrix.mul_apply, Matrix.of_apply, rowUpdate]
      by_cases ha : a.val = i
      · have hfa : (⟨a.val, by omega⟩ : Fin k) = ⟨i, hik⟩ := Fin.ext ha
        rw [if_pos hfa]
        calc B ⟨i, hik⟩ r - q * B ⟨j, by omega⟩ r
            = ∑ b : Fin m, ((if b = a then B ⟨i, hik⟩ r else 0) +
                (if b = ⟨j, by omega⟩ then (-q) * B ⟨j, by omega⟩ r else 0)) := by
              rw [Finset.sum_add_distrib]; simp; ring
          _ = ∑ b : Fin m, (if a = b then 1 else if a.val = i ∧ b.val = j then -q else 0) *
                B ⟨b.val, by omega⟩ r :=
              Finset.sum_congr rfl fun b _ => by
                by_cases h1 : b = a
                · subst h1
                  have hne_bj : b ≠ ⟨j, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [hfa, hne_bj]
                · by_cases h2 : b = ⟨j, by omega⟩
                  · subst h2; simp [h1, Ne.symm h1, ha]
                  · have hne2 : b.val ≠ j := fun h => h2 (Fin.ext h)
                    simp [h1, Ne.symm h1, h2, hne2]
      · have hfa : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => ha (congrArg Fin.val h)
        rw [if_neg hfa]
        symm
        calc _ = ∑ b : Fin m, (if a = b then B ⟨a.val, by omega⟩ r else 0) :=
              Finset.sum_congr rfl fun b _ => by
                by_cases h1 : a = b
                · subst h1; simp
                · simp [h1, ha]
          _ = B ⟨a.val, by omega⟩ r := by simp
    have hG' : (Matrix.of fun a b : Fin m =>
        gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
        U * (Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) * U.transpose := by
      have h1 : (Matrix.of fun a b : Fin m =>
          gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
          M' * M'.transpose := by ext a b; simp [gramMat, M', Matrix.mul_apply]
      have h2 : (Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
          M * M.transpose := by ext a b; simp [gramMat, M, Matrix.mul_apply]
      rw [h1, h2, hMM, Matrix.transpose_mul]
      simp [Matrix.mul_assoc]
    have hUdet : U.det = 1 := by
      have heq : U = (1 : Matrix (Fin m) (Fin m) Int).updateRow ⟨i, hlt⟩
          ((1 : Matrix (Fin m) (Fin m) Int) ⟨i, hlt⟩ + (-q) • (1 : Matrix (Fin m) (Fin m) Int) ⟨j, by omega⟩) := by
        ext a b
        by_cases ha : a = ⟨i, hlt⟩
        · subst ha
          have hne_ij : (⟨i, hlt⟩ : Fin m) ≠ ⟨j, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [U, Matrix.updateRow_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.one_apply, Matrix.of_apply, true_and]
          by_cases hb : b = ⟨j, by omega⟩
          · subst hb; simp [hne_ij]
          · have hbv : b.val ≠ j := fun h => hb (Fin.ext h)
            by_cases hbi : b = ⟨i, hlt⟩
            · subst hbi; simp [hb, hbv, hne_ij, Matrix.one_apply]
              intro h; omega
            · simp [hb, hbv, hbi, Ne.symm hbi, Matrix.one_apply]
              intro h; exact (hbv (congrArg Fin.val h).symm).elim
        · have hav : a.val ≠ i := fun h => ha (Fin.ext h)
          simp [U, Matrix.updateRow_ne ha, Matrix.one_apply, hav]
      have hne_ij : (⟨i, hlt⟩ : Fin m) ≠ ⟨j, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [heq, Matrix.det_updateRow_add_smul_self _ hne_ij, Matrix.det_one]
    rw [hG', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hUdet]
    ring

theorem lllPhi_pos {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0) :
    0 < lllPhi (gramMat B) :=
  Finset.prod_pos fun m hm => bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp hm).2; omega)

theorem lllPhi_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hji : j < i) (hik : i < k) (q : Int) :
    lllPhi (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) = lllPhi (gramMat B) :=
  Finset.prod_congr rfl fun m hm => bD_rowUpdate_eq B hji hik q (by have := (Finset.mem_Ico.mp hm).2; omega)

/-- Exact Lovász swap inequality: when `delta_den * d_{i+1} * d_{i-1} < delta_num * d_i^2 - delta_den * M[i][i-1]^2`,
swapping `(i-1, i)` strictly shrinks `bD G i` by factor `< delta_num / delta_den`! -/
theorem lll_swap_decreases_bD {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i delta_num delta_den : Nat} (hi : 1 ≤ i) (hik : i < k) (hden : 0 < delta_den)
    (hfail : (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (delta_num : Int) * bD (gramMat B) i ^ 2 -
        (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2) :
    (delta_den : Int) * bD (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) i <
      (delta_num : Int) * bD (gramMat B) i := by
  let G := gramMat B
  have hsym : G.IsSymm := Matrix.IsSymm.ext fun a b => by
    simp [G, gramMat, mul_comm]
  have hd_i_pos : 0 < bD G i := bD_gram_pos B hdet (by omega)
  have hd_im1_pos : 0 < bD G (i - 1) := bD_gram_pos B hdet (by omega)
  have hstep := bareiss_step G (m := i - 1) (i := i) (j := i) (by omega) hik hik hd_im1_pos.ne'
  rw [show i - 1 + 1 = i by omega, minorB_diag G hik, minorB_symm G hsym (i - 1) (i - 1) i] at hstep
  rw [bD_rowSwap_adj_eq B hi hik]
  -- hstep : bD G (i-1) * bD G (i+1) = bD G i * minorB G (i-1) i i - minorB G (i-1) i (i-1)^2
  nlinarith

theorem lll_swap_decreases_phi {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i delta_num delta_den : Nat} (hi : 1 ≤ i) (hik : i < k) (hden : 0 < delta_den)
    (hfail : (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (delta_num : Int) * bD (gramMat B) i ^ 2 -
        (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2) :
    (delta_den : Int) * lllPhi (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) <
      (delta_num : Int) * lllPhi (gramMat B) := by
  let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
  have hmem : i ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hi, hik⟩
  have hrest_eq : ∏ m ∈ (Finset.Ico 1 k).erase i, bD (gramMat B') m =
      ∏ m ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) m :=
    Finset.prod_congr rfl fun m hm => by
      have ⟨hne, hI⟩ := Finset.mem_erase.mp hm
      exact bD_rowSwap_adj_ne B hi hik (by have := (Finset.mem_Ico.mp hI).2; omega) hne
  have hrest_pos : 0 < ∏ m ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) m :=
    Finset.prod_pos fun m hm =>
      bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp (Finset.mem_erase.mp hm).2).2; omega)
  have h1 : lllPhi (gramMat B') =
      bD (gramMat B') i * ∏ m ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) m := by
    rw [lllPhi, ← Finset.mul_prod_erase _ _ hmem, hrest_eq]
  have h2 : lllPhi (gramMat B) =
      bD (gramMat B) i * ∏ m ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) m := by
    rw [lllPhi, ← Finset.mul_prod_erase _ _ hmem]
  rw [h1, h2]
  have hlt := lll_swap_decreases_bD B hdet hi hik hden hfail
  nlinarith

/-- Gram-Schmidt vectors over `ℚ` defined by strong recursion on `j : Nat`. -/
noncomputable def gsDot {k : Nat} (u v : Fin k → ℚ) : ℚ := ∑ r : Fin k, u r * v r

noncomputable def bStar {k : Nat} (B : Fin k → Fin k → Int) : (j : Nat) → j < k → Fin k → ℚ
  | j, hj => fun r =>
    (B ⟨j, hj⟩ r : ℚ) -
      ∑ l : Fin j,
        let bl := bStar B l.val (by omega)
        (gsDot (fun c => (B ⟨j, hj⟩ c : ℚ)) bl / gsDot bl bl) * bl r
termination_by j _ => j

noncomputable def gsMuQ {k : Nat} (B : Fin k → Fin k → Int) (i j : Nat) (hi : i < k) (hj : j < k) : ℚ :=
  gsDot (fun r => (B ⟨i, hi⟩ r : ℚ)) (bStar B j hj) / gsDot (bStar B j hj) (bStar B j hj)

noncomputable def gsSqQ {k : Nat} (B : Fin k → Fin k → Int) (j : Nat) (hj : j < k) : ℚ :=
  gsDot (bStar B j hj) (bStar B j hj)

theorem gsDot_comm {k : Nat} (u v : Fin k → ℚ) : gsDot u v = gsDot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem gsDot_sub_left {k : Nat} (u v w : Fin k → ℚ) :
    gsDot (fun r => u r - v r) w = gsDot u w - gsDot v w := by
  simp only [gsDot, sub_mul, Finset.sum_sub_distrib]

theorem gsDot_sum_left {k : Nat} {ι : Type*} (s : Finset ι) (f : ι → Fin k → ℚ) (w : Fin k → ℚ) :
    gsDot (fun r => ∑ i ∈ s, f i r) w = ∑ i ∈ s, gsDot (f i) w := by
  simp only [gsDot, Finset.sum_mul]
  exact Finset.sum_comm

theorem gsDot_smul_left {k : Nat} (c : ℚ) (u v : Fin k → ℚ) :
    gsDot (fun r => c * u r) v = c * gsDot u v := by
  simp only [gsDot, mul_assoc, Finset.mul_sum]

theorem gsDot_self_nonneg {k : Nat} (u : Fin k → ℚ) : 0 ≤ gsDot u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem gsDot_self_pos_of_ne {k : Nat} {u : Fin k → ℚ} (hu : u ≠ 0) : 0 < gsDot u u := by
  by_contra hle; push Not at hle
  have h0 : ∀ r : Fin k, u r * u r = 0 := fun r =>
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg (u c)).mp
      (le_antisymm hle (gsDot_self_nonneg u)) r (Finset.mem_univ r)
  exact hu (funext fun r => mul_self_eq_zero.mp (h0 r))

/-- Linear independence of `B`'s rows over `ℚ` when `det B ≠ 0`. -/
theorem rows_lin_indep {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (c : Fin k → ℚ) (hc : ∀ r : Fin k, ∑ i : Fin k, c i * (B i r : ℚ) = 0) : c = 0 := by
  have hdetQ : (Matrix.of fun i j => (B i j : ℚ)).det ≠ 0 := by
    have : (Matrix.of fun i j => (B i j : ℚ)).det = ((Matrix.of B).det : ℚ) := by
      rw [Int.cast_det]; congr 1
    rw [this]; exact_mod_cast hdet
  have hmul : (Matrix.of fun i j => (B i j : ℚ)).transpose.mulVec c = 0 := funext fun r => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply]
    simpa [mul_comm] using hc r
  have hadj := congrArg ((Matrix.of fun i j => (B i j : ℚ)).transpose.adjugate.mulVec) hmul
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, Matrix.det_transpose] at hadj
  exact funext fun i => (mul_eq_zero.mp (congrFun hadj i)).resolve_left hdetQ

/-- `bStar` is in the span of rows `0..j` with leading coefficient `1`, orthogonal to `0..j-1`,
and strictly nonzero when `det B ≠ 0`. -/
theorem bStar_props {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0) :
    ∀ (j : Nat) (hj : j < k),
      (∀ (l : Nat) (hl : l < j), gsDot (bStar B j hj) (bStar B l (by omega)) = 0) ∧
      0 < gsSqQ B j hj ∧
      (∃ c : Fin k → ℚ, c ⟨j, hj⟩ = 1 ∧ (∀ i : Fin k, j < i.val → c i = 0) ∧
        ∀ r : Fin k, bStar B j hj r = ∑ i : Fin k, c i * (B i r : ℚ)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hcoeff : ∃ c : Fin k → ℚ, c ⟨j, hj⟩ = 1 ∧ (∀ i : Fin k, j < i.val → c i = 0) ∧
        ∀ r : Fin k, bStar B j hj r = ∑ i : Fin k, c i * (B i r : ℚ) := by
      choose cl hcl1 hcl0 hcl using fun l : Fin j => (ih l.val l.isLt (by omega)).2.2
      refine ⟨fun i => (if i = ⟨j, hj⟩ then 1 else 0) -
          ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * cl l i, ?_, ?_, ?_⟩
      · have hs : ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * cl l ⟨j, hj⟩ = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [hcl0 l ⟨j, hj⟩ l.isLt]; ring
        simp [hs]
      · intro i hi
        have hne : i ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hs : ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * cl l i = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [hcl0 l i (by omega)]; ring
        simp [hne, hs]
      · intro r
        rw [bStar]
        have hsub : ∑ i : Fin k,
            ((if i = ⟨j, hj⟩ then (1 : ℚ) else 0) -
              ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * cl l i) * (B i r : ℚ) =
            (B ⟨j, hj⟩ r : ℚ) - ∑ l : Fin j, gsMuQ B j l.val hj (by omega) *
              ∑ i : Fin k, cl l i * (B i r : ℚ) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp
            · intro i _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hsub]
        exact congrArg ((B ⟨j, hj⟩ r : ℚ) - ·) (Finset.sum_congr rfl fun l _ => by
          rw [← hcl l r]; rfl)
    have hpos : 0 < gsSqQ B j hj := by
      obtain ⟨c, hcj, _, hc⟩ := hcoeff
      apply gsDot_self_pos_of_ne
      intro hz
      have h0 := rows_lin_indep B hdet c (fun r => by rw [← hc r]; exact congrFun hz r)
      have := congrFun h0 ⟨j, hj⟩
      rw [hcj] at this; norm_num at this
    have horth : ∀ (l : Nat) (hl : l < j), gsDot (bStar B j hj) (bStar B l (by omega)) = 0 := by
      intro l hl
      rw [show bStar B j hj = fun r => (B ⟨j, hj⟩ r : ℚ) -
          ∑ t : Fin j, gsMuQ B j t.val hj (by omega) * bStar B t.val (by omega) r from by
            funext r; rw [bStar]; rfl]
      rw [gsDot_sub_left, gsDot_sum_left]
      have hsum : ∑ t : Fin j,
          gsDot (fun r => gsMuQ B j t.val hj (by omega) * bStar B t.val (by omega) r)
            (bStar B l (by omega)) =
          gsDot (fun r => (B ⟨j, hj⟩ r : ℚ)) (bStar B l (by omega)) := by
        rw [Finset.sum_eq_single ⟨l, hl⟩]
        · rw [gsDot_smul_left, gsMuQ]
          have hpos_l : gsDot (bStar B l (by omega)) (bStar B l (by omega)) ≠ 0 :=
            (ih l hl (by omega)).2.1.ne'
          field_simp
        · intro t _ hne
          rw [gsDot_smul_left]
          have htv : t.val ≠ l := fun h => hne (Fin.ext h)
          by_cases hlt : t.val < l
          · rw [gsDot_comm, (ih l hl (by omega)).1 t.val hlt, mul_zero]
          · rw [(ih t.val t.isLt (by omega)).1 l (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, sub_self]
    exact ⟨horth, hpos, hcoeff⟩

/-- Exact row expansion in the Gram-Schmidt basis:
`B i r = bStar i r + ∑_{l < i} gsMuQ i l * bStar l r`. -/
theorem row_eq_bStar_sum {k : Nat} (B : Fin k → Fin k → Int) {i : Nat} (hi : i < k) (r : Fin k) :
    (B ⟨i, hi⟩ r : ℚ) =
      bStar B i hi r + ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r := by
  rw [bStar]; simp [gsMuQ]

/-- Exact quadratic form decomposition:
`qform (gramMat B) x = ∑ j, gsSqQ B j * (x j + ∑_{t > j} x t * gsMuQ B t j)^2`. -/
theorem qform_eq_sum_gs {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x : Fin k → Int) :
    (qform (gramMat B) x : ℚ) =
      ∑ j : Fin k, gsSqQ B j.val j.isLt *
        ((x j : ℚ) + ∑ t ∈ Finset.Ioi j, (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt) ^ 2 := by
  have hq : (qform (gramMat B) x : ℚ) =
      gsDot (fun r => ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ))
            (fun r => ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ)) := by
    simp only [qform, gramMat, Matrix.of_apply, gsDot, Int.cast_sum, Int.cast_mul]
    calc ∑ i : Fin k, ∑ j : Fin k, (x i : ℚ) * (∑ r : Fin k, (B i r : ℚ) * (B j r : ℚ)) * (x j : ℚ)
        = ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, (x i : ℚ) * ((B i r : ℚ) * (B j r : ℚ)) * (x j : ℚ) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, (x i : ℚ) * ((B i r : ℚ) * (B j r : ℚ)) * (x j : ℚ) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (x i : ℚ) * ((B i r : ℚ) * (B j r : ℚ)) * (x j : ℚ) :=
          Finset.sum_comm
      _ = ∑ r : Fin k, (∑ i : Fin k, (x i : ℚ) * (B i r : ℚ)) * (∑ j : Fin k, (x j : ℚ) * (B j r : ℚ)) :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  let y : Fin k → ℚ := fun j =>
    (x j : ℚ) + ∑ t ∈ Finset.Ioi j, (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt
  have hvec : ∀ r : Fin k, ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ) =
      ∑ j : Fin k, y j * bStar B j.val j.isLt r := by
    intro r
    calc ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ)
        = ∑ i : Fin k, (x i : ℚ) * (bStar B i.val i.isLt r +
            ∑ l : Fin i.val, gsMuQ B i.val l.val i.isLt (by omega) * bStar B l.val (by omega) r) :=
          Finset.sum_congr rfl fun i _ => by rw [← row_eq_bStar_sum B i.isLt r]
      _ = (∑ i : Fin k, (x i : ℚ) * bStar B i.val i.isLt r) +
          ∑ i : Fin k, ∑ j : Fin k,
            if j < i then (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt * bStar B j.val j.isLt r else 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          have hf : ∑ j : Fin k, (if j < i then (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt *
              bStar B j.val j.isLt r else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i),
                (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt * bStar B j.val j.isLt r := by
            calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i),
                    (if j < i then (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt *
                      bStar B j.val j.isLt r else 0) :=
                  (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                    have hnot : ¬(j < i) := fun hlt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
                    rw [if_neg hnot]).symm
              _ = _ := Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_filter.mp hj).2]
          rw [hf]
          refine Finset.sum_nbij (fun l : Fin i.val => (⟨l.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
          · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin k => z.val) h)
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
          · intro l _; ring
      _ = (∑ j : Fin k, (x j : ℚ) * bStar B j.val j.isLt r) +
          ∑ j : Fin k, (∑ t ∈ Finset.Ioi j, (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt) *
            bStar B j.val j.isLt r := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          symm
          calc _ = ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
                  (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt * bStar B j.val j.isLt r := by
                congr 1; ext t; simp [Finset.mem_Ioi]
            _ = ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
                  (if j < t then (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt *
                    bStar B j.val j.isLt r else 0) :=
                Finset.sum_congr rfl fun t ht => by
                  rw [if_pos (Finset.mem_filter.mp ht).2]
            _ = _ := Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => by
                have hnot : ¬(j < t) := fun hlt => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩)
                rw [if_neg hnot]
      _ = ∑ j : Fin k, y j * bStar B j.val j.isLt r := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp only [y]; ring
  rw [hq]
  simp_rw [hvec]
  rw [gsDot_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gsDot_comm, gsDot_sum_left, Finset.sum_eq_single j]
  · rw [gsDot_smul_left, gsDot_comm, gsDot_smul_left, gsSqQ]; ring
  · intro t _ hne
    rw [gsDot_smul_left, gsDot_comm, gsDot_smul_left]
    have htv : t.val ≠ j.val := fun h => hne (Fin.ext h)
    by_cases hlt : t.val < j.val
    · rw [(bStar_props B hdet j.val j.isLt).1 t.val hlt, mul_zero, mul_zero]
    · rw [gsDot_comm, (bStar_props B hdet t.val t.isLt).1 j.val (by omega), mul_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact bordered-minor bridge: `minorB G m i j` equals `bD G m * gsDot (proj_{>=m} B_i) (proj_{>=m} B_j)`!
In particular:
- `bD G m = ∏_{l < m} gsSqQ B l`
- `minorB G j t j = bD G (j+1) * gsMuQ B t j` for `j ≤ t < k`. -/
theorem borderSub_det_gs {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {m i j : Nat} (hm : m ≤ k) (hi : i < k) (hj : j < k) (hmi : m ≤ i) (hmj : m ≤ j) :
    (minorB (gramMat B) m i j : ℚ) =
      (∏ l : Fin m, gsSqQ B l.val (by omega)) *
        gsDot (fun r => (B ⟨i, hi⟩ r : ℚ) -
                ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r)
              (fun r => (B ⟨j, hj⟩ r : ℚ) -
                ∑ l : Fin m, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r) := by
  simp only [minorB, hm, hi, hj, and_self, dite_true]
  -- Factor borderSub = L * M^T where L (rows) and R (cols) express rows in orthogonal bStar[0..m-1] + remainder
  let idxR : Fin (m + 1) → Fin k := fun a => if h : a.val < m then ⟨a.val, by omega⟩ else ⟨i, hi⟩
  let idxC : Fin (m + 1) → Fin k := fun b => if h : b.val < m then ⟨b.val, by omega⟩ else ⟨j, hj⟩
  let pi : Fin k → ℚ := fun r => (B ⟨i, hi⟩ r : ℚ) -
    ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r
  let pj : Fin k → ℚ := fun r => (B ⟨j, hj⟩ r : ℚ) -
    ∑ l : Fin m, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun a c =>
    if a.val = c.val then 1
    else if c.val < m then
      if ha : a.val < m then
        if c.val < a.val then gsMuQ B a.val c.val (by omega) (by omega) else 0
      else gsMuQ B i c.val hi (by omega)
    else 0
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun b c =>
    if b.val = c.val then 1
    else if c.val < m then
      if hb : b.val < m then
        if c.val < b.val then gsMuQ B b.val c.val (by omega) (by omega) else 0
      else gsMuQ B j c.val hj (by omega)
    else 0
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun a b =>
    if a.val = b.val then
      if ha : a.val < m then gsSqQ B a.val (by omega) else gsDot pi pj
    else 0
  have hpi_orth : ∀ l : Fin m, gsDot pi (bStar B l.val (by omega)) = 0 := by
    intro l
    rw [gsDot_sub_left, gsDot_sum_left, Finset.sum_eq_single l]
    · rw [gsDot_smul_left, gsMuQ]
      have hne := (bStar_props B hdet l.val (by omega)).2.1.ne'
      simp only [gsSqQ] at hne
      rw [div_mul_cancel₀ _ hne, sub_self]
    · intro t _ hne; rw [gsDot_smul_left]
      have htv : t.val ≠ l.val := fun h => hne (Fin.ext h)
      by_cases hlt : t.val < l.val
      · rw [gsDot_comm, (bStar_props B hdet l.val (by omega)).1 t.val hlt, mul_zero]
      · rw [(bStar_props B hdet t.val (by omega)).1 l.val (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpj_orth : ∀ l : Fin m, gsDot (bStar B l.val (by omega)) pj = 0 := by
    intro l; rw [gsDot_comm, gsDot_sub_left, gsDot_sum_left, Finset.sum_eq_single l]
    · rw [gsDot_smul_left, gsMuQ]
      have hne := (bStar_props B hdet l.val (by omega)).2.1.ne'
      simp only [gsSqQ] at hne
      rw [div_mul_cancel₀ _ hne, sub_self]
    · intro t _ hne; rw [gsDot_smul_left]
      have htv : t.val ≠ l.val := fun h => hne (Fin.ext h)
      by_cases hlt : t.val < l.val
      · rw [gsDot_comm, (bStar_props B hdet l.val (by omega)).1 t.val hlt, mul_zero]
      · rw [(bStar_props B hdet t.val (by omega)).1 l.val (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let uvec : Fin (m + 1) → Fin k → ℚ := fun c =>
    if hc : c.val < m then bStar B c.val (by omega) else pi
  let vvec : Fin (m + 1) → Fin k → ℚ := fun c =>
    if hc : c.val < m then bStar B c.val (by omega) else pj
  have hLrow : ∀ a r, (B (idxR a) r : ℚ) = ∑ c : Fin (m + 1), L a c * uvec c r := by
    intro a r
    by_cases ha : a.val < m
    · simp only [idxR, ha, dite_true]
      rw [row_eq_bStar_sum B (by omega) r]
      have hsplit : ∑ c : Fin (m + 1), L a c * uvec c r =
          L a a * uvec a r + ∑ c ∈ Finset.univ.erase a, L a c * uvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      rw [hsplit]
      have hdiag : L a a * uvec a r = bStar B a.val (by omega) r := by
        simp [L, uvec, ha]
      rw [hdiag]; congr 1
      have hf : ∑ c ∈ Finset.univ.erase a, L a c * uvec c r =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < a.val),
            gsMuQ B a.val c.val (by omega) (by omega) * bStar B c.val (by omega) r := by
        symm
        calc _ = ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < a.val), L a c * uvec c r :=
              Finset.sum_congr rfl fun c hc => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                have hne : a.val ≠ c.val := by omega
                have hcm : c.val < m := by omega
                simp only [L, uvec, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos ha, hc, dif_pos hcm]
          _ = _ := Finset.sum_subset (fun c hc => Finset.mem_erase.mpr
                ⟨fun he => by subst he; simp at hc, Finset.mem_univ c⟩) fun c hc1 hc2 => by
              have hne : a.val ≠ c.val := fun h => (Finset.mem_erase.mp hc1).1 (Fin.ext h.symm)
              have hnotlt : ¬(c.val < a.val) := fun h => hc2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
              by_cases hcm : c.val < m
              · simp only [L, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos ha, hnotlt, zero_mul]
              · simp only [L, Matrix.of_apply, hne, ite_false, hcm, zero_mul]
      rw [hf]
      refine Finset.sum_nbij (fun l : Fin a.val => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
      · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
      · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
      · intro c hc
        have hlt : c.val < a.val := (Finset.mem_filter.mp hc).2
        exact ⟨⟨c.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro l _; rfl
    · have ha_eq : a.val = m := by omega
      simp only [idxR, ha, dite_false]
      have hsplit : ∑ c : Fin (m + 1), L a c * uvec c r =
          L a a * uvec a r + ∑ c ∈ Finset.univ.erase a, L a c * uvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      rw [hsplit]
      have hdiag : L a a * uvec a r = pi r := by simp [L, uvec, ha]
      rw [hdiag]
      have hsum : ∑ c ∈ Finset.univ.erase a, L a c * uvec c r =
          ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r := by
        symm
        refine Finset.sum_nbij (fun l : Fin m => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
        · intro l _; exact Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
        · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
        · intro c hc
          have hne : c.val ≠ m := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext (by omega))
          exact ⟨⟨c.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        · intro l _
          have hne : a.val ≠ l.val := by omega
          simp [L, uvec, ha, hne, l.isLt]
      rw [hsum]; simp only [pi]; ring
  have hRrow : ∀ b r, (B (idxC b) r : ℚ) = ∑ c : Fin (m + 1), R b c * vvec c r := by
    intro b r
    by_cases hb : b.val < m
    · simp only [idxC, hb, dite_true]
      rw [row_eq_bStar_sum B (by omega) r]
      have hsplit : ∑ c : Fin (m + 1), R b c * vvec c r =
          R b b * vvec b r + ∑ c ∈ Finset.univ.erase b, R b c * vvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm
      rw [hsplit]
      have hdiag : R b b * vvec b r = bStar B b.val (by omega) r := by simp [R, vvec, hb]
      rw [hdiag]; congr 1
      have hf : ∑ c ∈ Finset.univ.erase b, R b c * vvec c r =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < b.val),
            gsMuQ B b.val c.val (by omega) (by omega) * bStar B c.val (by omega) r := by
        symm
        calc _ = ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < b.val), R b c * vvec c r :=
              Finset.sum_congr rfl fun c hc => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                have hne : b.val ≠ c.val := by omega
                have hcm : c.val < m := by omega
                simp only [R, vvec, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos hb, hc, dif_pos hcm]
          _ = _ := Finset.sum_subset (fun c hc => Finset.mem_erase.mpr
                ⟨fun he => by subst he; simp at hc, Finset.mem_univ c⟩) fun c hc1 hc2 => by
              have hne : b.val ≠ c.val := fun h => (Finset.mem_erase.mp hc1).1 (Fin.ext h.symm)
              have hnotlt : ¬(c.val < b.val) := fun h => hc2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
              by_cases hcm : c.val < m
              · simp only [R, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos hb, hnotlt, zero_mul]
              · simp only [R, Matrix.of_apply, hne, ite_false, hcm, zero_mul]
      rw [hf]
      refine Finset.sum_nbij (fun l : Fin b.val => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
      · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
      · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
      · intro c hc
        have hlt : c.val < b.val := (Finset.mem_filter.mp hc).2
        exact ⟨⟨c.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro l _; rfl
    · simp only [idxC, hb, dite_false]
      have hsplit : ∑ c : Fin (m + 1), R b c * vvec c r =
          R b b * vvec b r + ∑ c ∈ Finset.univ.erase b, R b c * vvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm
      rw [hsplit]
      have hdiag : R b b * vvec b r = pj r := by simp [R, vvec, hb]
      rw [hdiag]
      have hsum : ∑ c ∈ Finset.univ.erase b, R b c * vvec c r =
          ∑ l : Fin m, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r := by
        symm
        refine Finset.sum_nbij (fun l : Fin m => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
        · intro l _; exact Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
        · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
        · intro c hc
          have hne : c.val ≠ m := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext (by omega))
          exact ⟨⟨c.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        · intro l _
          have hne : b.val ≠ l.val := by omega
          simp [R, vvec, hb, hne, l.isLt]
      rw [hsum]; simp only [pj]; ring
  have hfac : (Matrix.of fun a b : Fin (m + 1) =>
      ((borderSub (gramMat B) m i j hm hi hj a b) : ℚ)) = L * D * R.transpose := by
    ext a b
    have hD_dot : ∀ c d : Fin (m + 1), gsDot (uvec c) (vvec d) = D c d := by
      intro c d
      by_cases hcd : c.val = d.val
      · have he : c = d := Fin.ext hcd; subst he
        by_cases hcm : c.val < m
        · simp [uvec, vvec, D, hcm, gsSqQ]
        · simp [uvec, vvec, D, hcm]
      · simp only [D, Matrix.of_apply, hcd, ite_false]
        by_cases hcm : c.val < m <;> by_cases hdm : d.val < m
        · simp only [uvec, vvec, hcm, hdm, dite_true]
          by_cases hlt : c.val < d.val
          · rw [gsDot_comm]; exact (bStar_props B hdet d.val (by omega)).1 c.val hlt
          · exact (bStar_props B hdet c.val (by omega)).1 d.val (by omega)
        · simp only [uvec, vvec, hcm, hdm, dite_true, dite_false]
          exact hpj_orth ⟨c.val, hcm⟩
        · simp only [uvec, vvec, hcm, hdm, dite_true, dite_false]
          exact hpi_orth ⟨d.val, hdm⟩
        · omega
    simp only [borderSub, Matrix.of_apply, gramMat, Int.cast_sum, Int.cast_mul,
      Matrix.mul_apply, Matrix.transpose_apply]
    change gsDot (fun r => (B (idxR a) r : ℚ)) (fun r => (B (idxC b) r : ℚ)) = _
    simp_rw [hLrow a, hRrow b]
    rw [gsDot_sum_left]
    calc ∑ c : Fin (m + 1), gsDot (fun r => L a c * uvec c r) (fun r => ∑ d : Fin (m + 1), R b d * vvec d r)
        = ∑ c : Fin (m + 1), ∑ d : Fin (m + 1), L a c * D c d * R b d := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [gsDot_smul_left, gsDot_comm, gsDot_sum_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [gsDot_smul_left, gsDot_comm, hD_dot c d]; ring
      _ = ∑ d : Fin (m + 1), (∑ c : Fin (m + 1), L a c * D c d) * R b d := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => (Finset.sum_mul ..).symm
  have hL_tri : L.transpose.BlockTriangular id := fun a b hab => by
    have hlt : b.val < a.val := hab
    simp only [Matrix.transpose_apply, L, Matrix.of_apply, show b.val ≠ a.val by omega, ite_false]
    split_ifs <;> first | rfl | omega
  have hR_tri : R.transpose.BlockTriangular id := fun a b hab => by
    have hlt : b.val < a.val := hab
    simp only [Matrix.transpose_apply, R, Matrix.of_apply, show b.val ≠ a.val by omega, ite_false]
    split_ifs <;> first | rfl | omega
  have hLdet : L.det = 1 := by
    rw [← Matrix.det_transpose L, Matrix.det_of_upperTriangular hL_tri]
    exact Finset.prod_eq_one fun a _ => by simp [Matrix.transpose_apply, L]
  have hRdet : R.det = 1 := by
    rw [← Matrix.det_transpose R, Matrix.det_of_upperTriangular hR_tri]
    exact Finset.prod_eq_one fun a _ => by simp [Matrix.transpose_apply, R]
  have hDdet : D.det = (∏ l : Fin m, gsSqQ B l.val (by omega)) * gsDot pi pj := by
    have hD_eq : D = Matrix.diagonal (fun a : Fin (m + 1) =>
        if ha : a.val < m then gsSqQ B a.val (by omega) else gsDot pi pj) := by
      ext a b; by_cases h : a = b <;> simp [D, Matrix.diagonal, h, Fin.ext_iff]
    rw [hD_eq, Matrix.det_diagonal, Fin.prod_univ_castSucc]
    simp
  have hcast : ((borderSub (gramMat B) m i j hm hi hj).det : ℚ) =
      (Matrix.of fun a b : Fin (m + 1) => ((borderSub (gramMat B) m i j hm hi hj a b) : ℚ)).det := by
    rw [Int.cast_det]; congr 1
  rw [hcast, hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet, hRdet, hDdet]
  ring

theorem bD_eq_prod_gsSqQ {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {m : Nat} (hm : m ≤ k) :
    (bD (gramMat B) m : ℚ) = ∏ l : Fin m, gsSqQ B l.val (by omega) := by
  cases m with
  | zero => simp [bD]
  | succ m' =>
    have h1 := borderSub_det_gs B hdet (m := m') (i := m') (j := m') (by omega) (by omega) (by omega) le_rfl le_rfl
    rw [minorB_diag (gramMat B) (by omega)] at h1
    have hpi : (fun r => (B ⟨m', by omega⟩ r : ℚ) -
        ∑ l : Fin m', gsMuQ B m' l.val (by omega) (by omega) * bStar B l.val (by omega) r) =
        bStar B m' (by omega) := by
      funext r; rw [bStar]; rfl
    rw [hpi] at h1
    rw [h1, Fin.prod_univ_castSucc]
    rfl

theorem minorB_eq_bD_mul_gsMuQ {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {t j : Nat} (hj : j < k) (ht : t < k) (hjt : j ≤ t) :
    (minorB (gramMat B) j t j : ℚ) = (bD (gramMat B) (j + 1) : ℚ) * gsMuQ B t j ht hj := by
  have h1 := borderSub_det_gs B hdet (m := j) (i := t) (j := j) (by omega) ht hj hjt le_rfl
  have hpj : (fun r => (B ⟨j, hj⟩ r : ℚ) -
      ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r) =
      bStar B j hj := by funext r; rw [bStar]; rfl
  rw [hpj] at h1
  have hdot : gsDot (fun r => (B ⟨t, ht⟩ r : ℚ) -
      ∑ l : Fin j, gsMuQ B t l.val ht (by omega) * bStar B l.val (by omega) r)
      (bStar B j hj) = gsDot (fun r => (B ⟨t, ht⟩ r : ℚ)) (bStar B j hj) := by
    rw [gsDot_sub_left, gsDot_sum_left]
    have hz : ∑ l : Fin j, gsDot (fun r => gsMuQ B t l.val ht (by omega) * bStar B l.val (by omega) r)
        (bStar B j hj) = 0 := Finset.sum_eq_zero fun l _ => by
      rw [gsDot_smul_left, gsDot_comm, (bStar_props B hdet j hj).1 l.val l.isLt, mul_zero]
    rw [hz, sub_zero]
  rw [hdot] at h1
  rw [h1, bD_eq_prod_gsSqQ B hdet (by omega), Fin.prod_univ_castSucc]
  have hne : gsSqQ B j hj ≠ 0 := (bStar_props B hdet j hj).2.1.ne'
  simp only [Fin.val_castSucc, Fin.val_last]
  have hprod_ne : (∏ l : Fin j, gsSqQ B l.val (by omega)) ≠ 0 :=
    (Finset.prod_pos fun l _ => (bStar_props B hdet l.val (by omega)).2.1).ne'
  simp only [gsMuQ, gsSqQ] at hne ⊢
  rw [mul_assoc, mul_div_cancel₀ _ hne]

theorem gsSqQ_eq_bD_div {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {j : Nat} (hj : j < k) :
    gsSqQ B j hj = (bD (gramMat B) (j + 1) : ℚ) / (bD (gramMat B) j : ℚ) := by
  have hpos : (bD (gramMat B) j : ℚ) ≠ 0 := by
    exact_mod_cast (bD_gram_pos B hdet (by omega)).ne'
  have hprod_ne : (∏ l : Fin j, gsSqQ B l.val (by omega)) ≠ 0 :=
    (Finset.prod_pos fun l _ => (bStar_props B hdet l.val (by omega)).2.1).ne'
  rw [bD_eq_prod_gsSqQ B hdet (m := j + 1) (by omega),
      bD_eq_prod_gsSqQ B hdet (m := j) (by omega), Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [mul_div_cancel_left₀ _ hprod_ne]

/-- Lovász chain: under `(delta_num / delta_den)`-LLL with `delta_num / delta_den > 1/4`,
`gsSqQ B i ≤ alpha^(j - i) * gsSqQ B j` for all `i ≤ j < k`, where `alpha = 4*delta_den / (4*delta_num - delta_den)`. -/
theorem lll_lovasz_step {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i delta_num delta_den : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hden : 0 < delta_den) (hdel : delta_den < 4 * delta_num)
    (hred : 2 * |minorB (gramMat B) (i - 1) i (i - 1)| ≤ bD (gramMat B) i)
    (hlov : (delta_num : Int) * bD (gramMat B) i ^ 2 -
        (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 ≤
      (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1))) :
    gsSqQ B (i - 1) (by omega) ≤
      ((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) * gsSqQ B i hik := by
  let G := gramMat B
  have hd_i : 0 < (bD G i : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_im1 : 0 < (bD G (i - 1) : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hdenQ : (0 : ℚ) < delta_den := by exact_mod_cast hden
  have hdiff : (0 : ℚ) < 4 * delta_num - delta_den := by
    have : (delta_den : ℚ) < 4 * delta_num := by exact_mod_cast hdel
    linarith
  have _ := hdenQ
  have hmu_bd : (minorB G (i - 1) i (i - 1) : ℚ) ^ 2 ≤ (bD G i : ℚ) ^ 2 / 4 := by
    have habs : (2 : ℚ) * |(minorB G (i - 1) i (i - 1) : ℚ)| ≤ (bD G i : ℚ) := by exact_mod_cast hred
    have : ((2 : ℚ) * |(minorB G (i - 1) i (i - 1) : ℚ)|) ^ 2 ≤ (bD G i : ℚ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) habs 2
    rw [mul_pow, sq_abs] at this; linarith
  have hlovQ : (delta_num : ℚ) * (bD G i : ℚ) ^ 2 -
      (delta_den : ℚ) * (minorB G (i - 1) i (i - 1) : ℚ) ^ 2 ≤
      (delta_den : ℚ) * ((bD G (i + 1) : ℚ) * (bD G (i - 1) : ℚ)) := by exact_mod_cast hlov
  have hmain : (4 * delta_num - delta_den : ℚ) * (bD G i : ℚ) ^ 2 ≤
      (4 * delta_den : ℚ) * ((bD G (i + 1) : ℚ) * (bD G (i - 1) : ℚ)) := by nlinarith
  rw [gsSqQ_eq_bD_div B hdet (by omega), gsSqQ_eq_bD_div B hdet hik, show i - 1 + 1 = i by omega]
  rw [div_le_iff₀ hd_im1]
  have hmul : (4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ) * ((bD G (i + 1) : ℚ) / (bD G i : ℚ)) *
      (bD G (i - 1) : ℚ) =
      (4 * delta_den : ℚ) * ((bD G (i + 1) : ℚ) * (bD G (i - 1) : ℚ)) /
        ((4 * delta_num - delta_den : ℚ) * (bD G i : ℚ)) := by field_simp
  rw [hmul, le_div_iff₀ (mul_pos hdiff hd_i)]
  linarith

theorem lll_lovasz_chain {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {delta_num delta_den : Nat} (hden : 0 < delta_den) (hdel : delta_den < 4 * delta_num)
    (hred : ∀ (i : Nat) (_hi : 1 ≤ i) (hik : i < k),
      2 * |minorB (gramMat B) (i - 1) i (i - 1)| ≤ bD (gramMat B) i)
    (hlov : ∀ (i : Nat) (hi : 1 ≤ i) (hik : i < k),
      (delta_num : Int) * bD (gramMat B) i ^ 2 -
          (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 ≤
        (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)))
    {i j : Nat} (hij : i ≤ j) (hjk : j < k) :
    gsSqQ B i (by omega) ≤
      ((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) ^ (j - i) * gsSqQ B j hjk := by
  have hα_nn : (0 : ℚ) ≤ (4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ) := by
    apply div_nonneg (by positivity)
    have : (delta_den : ℚ) < 4 * delta_num := by exact_mod_cast hdel
    linarith
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp
  | succ j' ih =>
    by_cases he : i = j' + 1
    · subst he; simp
    · have h1 := ih (by omega) (by omega)
      have h2 := lll_lovasz_step B hdet (i := j' + 1) (by omega) hjk hden hdel
        (hred (j' + 1) (by omega) hjk) (hlov (j' + 1) (by omega) hjk)
      have hpow : j' + 1 - i = (j' - i) + 1 := by omega
      rw [hpow, pow_succ]
      calc gsSqQ B i (by omega)
          ≤ ((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) ^ (j' - i) * gsSqQ B j' (by omega) := h1
        _ ≤ ((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) ^ (j' - i) *
              (((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) * gsSqQ B (j' + 1) hjk) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hα_nn _)
        _ = _ := by ring

/-- Exact lower bound on `gsSqQ B j` for an LLL-reduced prefix `0..j`:
`1 ≤ alpha^(j*(j+1)/2) * (gsSqQ B j)^(j+1)`. -/
theorem lll_bstar_sq_lower {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {delta_num delta_den j : Nat} (hj : j < k)
    (hden : 0 < delta_den) (hdel : delta_den < 4 * delta_num) (hle : delta_num ≤ delta_den)
    (hred : ∀ (i : Nat) (hi : 1 ≤ i) (hij : i ≤ j),
      2 * |minorB (gramMat B) (i - 1) i (i - 1)| ≤ bD (gramMat B) i)
    (hlov : ∀ (i : Nat) (hi : 1 ≤ i) (hij : i ≤ j),
      (delta_num : Int) * bD (gramMat B) i ^ 2 -
          (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 ≤
        (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1))) :
    (1 : ℚ) ≤
      (((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) ^ j * gsSqQ B j hj) ^ (j + 1) := by
  let α : ℚ := (4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)
  have hα_ge1 : (1 : ℚ) ≤ α := by
    have hd : (0 : ℚ) < 4 * delta_num - delta_den := by
      have : (delta_den : ℚ) < 4 * delta_num := by exact_mod_cast hdel
      linarith
    rw [le_div_iff₀ hd]
    have : (delta_num : ℚ) ≤ delta_den := by exact_mod_cast hle
    linarith
  have hd_ge1 : (1 : ℚ) ≤ (bD (gramMat B) (j + 1) : ℚ) := by
    have := bD_gram_pos B hdet (by omega : j + 1 ≤ k)
    exact_mod_cast this
  rw [bD_eq_prod_gsSqQ B hdet (by omega)] at hd_ge1
  have hchain : ∀ l : Fin (j + 1), gsSqQ B l.val (by omega) ≤ α ^ j * gsSqQ B j hj := by
    intro l
    have hwalk : ∀ (d : Nat) (hd : l.val + d ≤ j),
        gsSqQ B l.val (by omega) ≤ α ^ d * gsSqQ B (l.val + d) (by omega) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d' ih =>
        intro hd'
        have h1 := ih (by omega)
        have h2 := lll_lovasz_step B hdet (i := l.val + d' + 1) (by omega) (by omega) hden hdel
          (hred _ (by omega) (by omega)) (hlov _ (by omega) (by omega))
        have heq_idx : gsSqQ B (l.val + d' + 1 - 1) (by omega) = gsSqQ B (l.val + d') (by omega) := rfl
        rw [heq_idx] at h2
        rw [pow_succ]
        calc gsSqQ B l.val (by omega)
            ≤ α ^ d' * gsSqQ B (l.val + d') (by omega) := h1
          _ ≤ α ^ d' * (α * gsSqQ B (l.val + d' + 1) (by omega)) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
          _ = α ^ d' * α * gsSqQ B (l.val + (d' + 1)) (by omega) := by ring_nf
    have hw := hwalk (j - l.val) (by omega)
    have heq_j : gsSqQ B (l.val + (j - l.val)) (by omega) = gsSqQ B j hj := by congr 1; omega
    rw [heq_j] at hw
    have hle_pow : α ^ (j - l.val) ≤ α ^ j := pow_le_pow_right₀ hα_ge1 (by omega)
    exact hw.trans (mul_le_mul_of_nonneg_right hle_pow (bStar_props B hdet j hj).2.1.le)
  have hprod_le : ∀ s : Finset (Fin (j + 1)),
      ∏ l ∈ s, gsSqQ B l.val (by omega) ≤ (α ^ j * gsSqQ B j hj) ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hchain a) ih (Finset.prod_nonneg fun l _ => (bStar_props B hdet l.val (by omega)).2.1.le)
        (mul_nonneg (pow_nonneg (by linarith) _) (bStar_props B hdet j hj).2.1.le)
  calc (1 : ℚ) ≤ ∏ l : Fin (j + 1), gsSqQ B l.val (by omega) := hd_ge1
    _ ≤ (α ^ j * gsSqQ B j hj) ^ (Finset.univ : Finset (Fin (j + 1))).card := hprod_le Finset.univ
    _ = (α ^ j * gsSqQ B j hj) ^ (j + 1) := by simp

end HermiteSVP.Gen

end _mod_Submission_LLLMathGen2

section _mod_Submission_Blichfeldt1914

/-!
# Blichfeldt's 1914 Upper Bound on Hermite's Constant (Real Full-Rank Lattices)

For every `k ≥ 1` and every real matrix `B : Matrix (Fin k) (Fin k) ℝ` with `B.det ≠ 0`,
there exists a nonzero integer vector `c : Fin k → ℤ` such that the lattice vector
`v = B.mulVec (fun i => (c i : ℝ))` satisfies
```
  ‖v‖² ≤ (2 / π) * Γ(k / 2 + 2) ^ (2 / k) * |B.det| ^ (2 / k).
```
Applying this to projected sublattices yields certified Hermite bounds for every
dimension `k ≥ 1` (e.g., `√γ_8 ≤ 1.4516`, `√γ_16 ≤ 1.7759`, `√γ_32 ≤ 2.2733`,
`√γ_40 ≤ 2.4811`, `√γ_64 ≤ 3.0137`).
-/

namespace HermiteSVP.Blichfeldt

open MeasureTheory MeasureTheory.Measure ENNReal Real Set Filter Module
open scoped Pointwise BigOperators

/-- Elementary layer-cake integral of the Blichfeldt bump `max(0, 1 - ‖y‖² / R²)`
over `EuclideanSpace ℝ (Fin k)`. -/
private theorem lintegral_blichfeldt_bump {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y : EuclideanSpace ℝ (Fin k), ENNReal.ofReal (max 0 (1 - ‖y‖ ^ 2 / R ^ 2)) =
      ENNReal.ofReal (R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 2))) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let f : EuclideanSpace ℝ (Fin k) → ℝ := fun y => max 0 (1 - ‖y‖ ^ 2 / R ^ 2)
  have hf_nn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun y => le_max_left 0 _
  have hf_cont : Continuous f := by fun_prop
  have hf_mble : AEMeasurable f volume := hf_cont.aemeasurable
  rw [lintegral_eq_lintegral_meas_le volume hf_nn hf_mble]
  have hmeas : ∀ t : ℝ, 0 < t →
      volume {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} =
        if t ≤ 1 then
          ENNReal.ofReal ((R * √(1 - t)) ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1)))
        else 0 := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · rw [ite_eq_left ht1]
      have hset : {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (R * √(1 - t)) := by
        ext a
        simp only [mem_ofPred_eq, f, Metric.mem_closedBall, dist_zero_right, le_max_iff,
          not_le.mpr ht, false_or]
        have hr_nn : 0 ≤ R * √(1 - t) := by positivity
        constructor
        · intro h
          have h1 : ‖a‖ ^ 2 ≤ R ^ 2 * (1 - t) := by
            have := (div_le_iff₀ (sq_pos_of_pos hR)).mp (by linarith : ‖a‖ ^ 2 / R ^ 2 ≤ 1 - t)
            linarith
          have hsq : (R * √(1 - t)) ^ 2 = R ^ 2 * (1 - t) := by
            rw [mul_pow, sq_sqrt (by linarith)]
          nlinarith [norm_nonneg a]
        · intro h
          have h1 : ‖a‖ ^ 2 ≤ (R * √(1 - t)) ^ 2 := by nlinarith [norm_nonneg a]
          rw [mul_pow, sq_sqrt (by linarith)] at h1
          have : ‖a‖ ^ 2 / R ^ 2 ≤ 1 - t := (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by linarith)
          linarith
      rw [hset, EuclideanSpace.volume_closedBall]
      simp only [Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    · rw [ite_eq_right ht1]
      have hset : {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, f, mem_empty_iff_false, iff_false, not_le]
        apply max_lt (by linarith)
        have : 0 ≤ ‖a‖ ^ 2 / R ^ 2 := by positivity
        linarith
      rw [hset, measure_empty]
  have hcongr : ∫⁻ t in Ioi 0, volume {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} =
      ∫⁻ t in Ioc 0 1,
        ENNReal.ofReal ((R * √(1 - t)) ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1))) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases h0 : 0 < t
    · simp only [indicator_of_mem (mem_Ioi.mpr h0), hmeas t h0]
      by_cases h1 : t ≤ 1
      · simp only [ite_eq_left h1, indicator_of_mem (mem_Ioc.mpr ⟨h0, h1⟩)]
      · simp only [ite_eq_right h1, indicator_of_notMem (fun hm => h1 (mem_Ioc.mp hm).2)]
    · simp only [indicator_of_notMem (fun hm => h0 (mem_Ioi.mp hm)),
        indicator_of_notMem (fun hm => h0 (mem_Ioc.mp hm).1)]
  rw [hcongr]
  have hconst_nn : 0 ≤ R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1)) := by
    have : 0 < Gamma ((k : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
    positivity
  have hpull : ∀ t ∈ Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((R * √(1 - t)) ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1))) =
        ENNReal.ofReal (R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1))) *
          ENNReal.ofReal ((1 - t) ^ ((k : ℝ) / 2)) := by
    intro t ht
    rw [← ENNReal.ofReal_mul hconst_nn]
    congr 1
    rw [mul_pow, sqrt_eq_rpow, ← Real.rpow_natCast ((1 - t) ^ (1 / 2)),
      ← Real.rpow_mul (by linarith [ht.2])]
    have hexp : (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 := by ring
    rw [hexp]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioc hpull, lintegral_const_mul _ (by fun_prop)]
  have hint_eq : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ ((k : ℝ) / 2)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, (1 - t) ^ ((k : ℝ) / 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ ((k : ℝ) / 2)) (Icc 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun x _ => Or.inr (by positivity)
    rw [ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        Real.rpow_nonneg (by linarith [ht.2]) _)]
  rw [hint_eq]
  have hcalc : ∫ t in (0 : ℝ)..1, (1 - t) ^ ((k : ℝ) / 2) = ((k : ℝ) / 2 + 1)⁻¹ := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ ((k : ℝ) / 2)) 1
      (a := (0 : ℝ)) (b := 1)
    simp only [sub_self, sub_zero] at hsub
    rw [hsub, integral_rpow (Or.inl (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity] : (-1 : ℝ) < (k : ℝ) / 2))]
    rw [Real.zero_rpow (by positivity), Real.one_rpow, sub_zero, one_div]
  rw [hcalc, ← ENNReal.ofReal_mul hconst_nn]
  congr 1
  have hgam : Gamma ((k : ℝ) / 2 + 2) = ((k : ℝ) / 2 + 1) * Gamma ((k : ℝ) / 2 + 1) := by
    rw [show (k : ℝ) / 2 + 2 = ((k : ℝ) / 2 + 1) + 1 by ring,
      Gamma_add_one (by positivity)]
  rw [hgam]
  have hgp : Gamma ((k : ℝ) / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hkp : (k : ℝ) / 2 + 1 ≠ 0 := by positivity
  field_simp [hgp, hkp]

/-- Pointwise Blichfeldt sum bound: if every distinct pair in `L` has squared distance `≥ 2 * R²`,
then for every `x`, `∑' v ∈ L, max(0, 1 - ‖x + v‖² / R²) ≤ 1`. -/
private theorem blichfeldt_tsum_le_one {k : ℕ} {R : ℝ} (hR : 0 < R)
    (L : AddSubgroup (EuclideanSpace ℝ (Fin k)))
    (hsep : ∀ v ∈ L, v ≠ 0 → 2 * R ^ 2 ≤ ‖v‖ ^ 2)
    (hfin : ∀ x : EuclideanSpace ℝ (Fin k),
      {v : L | ‖x + (v : EuclideanSpace ℝ (Fin k))‖ < R}.Finite)
    (x : EuclideanSpace ℝ (Fin k)) :
    (∑' v : L, ENNReal.ofReal (max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2))) ≤ 1 := by
  let S : Finset L := (hfin x).toFinset
  have hsupp : ∀ v : L, v ∉ S →
      ENNReal.ofReal (max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2)) = 0 := by
    intro v hv
    have hge : R ≤ ‖x + (v : EuclideanSpace ℝ (Fin k))‖ := by
      simpa [S, Set.Finite.mem_toFinset, not_lt] using hv
    have hsq : R ^ 2 ≤ ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by nlinarith
    have hle : 1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2 ≤ 0 := by
      have : 1 ≤ ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2 :=
        (one_le_div (sq_pos_of_pos hR)).mpr hsq
      linarith
    rw [max_eq_left hle, ENNReal.ofReal_zero]
  rw [tsum_eq_sum hsupp]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left 0 _)]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  by_cases hempty : S = ∅
  · simp [hempty]
  have hm_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  have hmax : ∀ v ∈ S,
      max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2) =
        1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2 := by
    intro v hv
    have hlt : ‖x + (v : EuclideanSpace ℝ (Fin k))‖ < R := by
      simpa [S, Set.Finite.mem_toFinset] using hv
    have hsq : ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ R ^ 2 := by
      nlinarith [norm_nonneg (x + (v : EuclideanSpace ℝ (Fin k)))]
    exact max_eq_right (by have := (div_le_one (sq_pos_of_pos hR)).mpr hsq; linarith)
  rw [Finset.sum_congr rfl hmax]
  let w : L → EuclideanSpace ℝ (Fin k) := fun v => x + (v : EuclideanSpace ℝ (Fin k))
  have hpair : ∀ v ∈ S, ∀ u ∈ S,
      (if v = u then (0 : ℝ) else 2 * R ^ 2) ≤ ‖w v - w u‖ ^ 2 := by
    intro v _ u _
    by_cases hvu : v = u
    · simp [hvu]
    · rw [ite_eq_right hvu]
      have hdiff : w v - w u = ((v - u : L) : EuclideanSpace ℝ (Fin k)) := by
        simp only [w, AddSubgroup.coe_sub]; abel
      rw [hdiff]
      exact hsep _ (v - u).property (by
        intro hz; apply hvu; exact sub_eq_zero.mp (Subtype.ext hz))
  have hsum_lb : (S.card : ℝ) * ((S.card : ℝ) - 1) * (2 * R ^ 2) ≤
      ∑ v ∈ S, ∑ u ∈ S, ‖w v - w u‖ ^ 2 := by
    calc (S.card : ℝ) * ((S.card : ℝ) - 1) * (2 * R ^ 2)
        = ∑ v ∈ S, ∑ u ∈ S, (if v = u then (0 : ℝ) else 2 * R ^ 2) := by
          have hi : ∀ v ∈ S, (∑ u ∈ S, (if v = u then (0 : ℝ) else 2 * R ^ 2)) =
              ((S.card : ℝ) - 1) * (2 * R ^ 2) := by
            intro v hv
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
              Finset.sum_const, nsmul_eq_mul]
            have hfilt : (S.filter (fun u => ¬v = u)).card = S.card - 1 := by
              have h1 : S.filter (fun u => ¬v = u) = S.erase v := by
                ext u; simp [Finset.mem_erase, eq_comm, and_comm]
              rw [h1, Finset.card_erase_of_mem hv]
            rw [hfilt, Nat.cast_sub (Finset.one_le_card.mpr ⟨v, hv⟩), Nat.cast_one]
          rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ S, ∑ u ∈ S, ‖w v - w u‖ ^ 2 :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun u hu => hpair v hv u hu
  have hsum_ub : ∑ v ∈ S, ∑ u ∈ S, ‖w v - w u‖ ^ 2 ≤
      2 * (S.card : ℝ) * ∑ v ∈ S, ‖w v‖ ^ 2 := by
    have hexpand : ∀ v u : L,
        ‖w v - w u‖ ^ 2 = ‖w v‖ ^ 2 + ‖w u‖ ^ 2 - 2 * @inner ℝ _ _ (w v) (w u) := by
      intro v u; rw [norm_sub_sq_real]; ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    have hinner : ∑ v ∈ S, ∑ u ∈ S, 2 * @inner ℝ _ _ (w v) (w u) =
        2 * ‖∑ v ∈ S, w v‖ ^ 2 := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun v _ => (inner_sum S w (w v)).symm
    have hinner_nn : 0 ≤ ∑ v ∈ S, ∑ u ∈ S, 2 * @inner ℝ _ _ (w v) (w u) := by
      rw [hinner]; positivity
    have hswap : ∑ v ∈ S, ∑ u ∈ S, ‖w u‖ ^ 2 = (S.card : ℝ) * ∑ u ∈ S, ‖w u‖ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsum1 : ∑ v ∈ S, ((S.card : ℝ) * ‖w v‖ ^ 2) = (S.card : ℝ) * ∑ v ∈ S, ‖w v‖ ^ 2 := by
      rw [Finset.mul_sum]
    linarith
  have hsum_sq : ((S.card : ℝ) - 1) * R ^ 2 ≤ ∑ v ∈ S, ‖w v‖ ^ 2 := by
    have hcomb : (S.card : ℝ) * ((S.card : ℝ) - 1) * (2 * R ^ 2) ≤
        2 * (S.card : ℝ) * ∑ v ∈ S, ‖w v‖ ^ 2 := hsum_lb.trans hsum_ub
    nlinarith
  have hrew : ∑ v ∈ S, (1 - ‖w v‖ ^ 2 / R ^ 2) =
      (S.card : ℝ) - (∑ v ∈ S, ‖w v‖ ^ 2) / R ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  rw [hrew]
  have hdiv : (S.card : ℝ) - 1 ≤ (∑ v ∈ S, ‖w v‖ ^ 2) / R ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hR)).mpr hsum_sq
  linarith

/-- **Blichfeldt's 1914 Theorem** for any full-rank real lattice `B ∈ GL_k(ℝ)`. -/
theorem blichfeldt_svp_sq {k : ℕ} (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ)
    (hdet : B.det ≠ 0) :
    ∃ c : Fin k → ℤ, c ≠ 0 ∧
      (∑ i : Fin k, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2) ≤
        (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k) *
          (|B.det|) ^ ((2 : ℝ) / k) := by
  -- Build a Basis of EuclideanSpace ℝ (Fin k) from the columns of B
  let e : (Fin k → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearEquiv
  have hvol_e : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin k))
  let B_lin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    Matrix.toLin' B |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
  let b_pi : Basis (Fin k) ℝ (Fin k → ℝ) := (Pi.basisFun ℝ (Fin k)).map B_lin
  let b : Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := b_pi.map e
  let L : AddSubgroup (EuclideanSpace ℝ (Fin k)) :=
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let F : Set (EuclideanSpace ℝ (Fin k)) := ZSpan.fundamentalDomain b
  have : Countable L := by
    refine Function.Surjective.countable (f := fun c : Fin k → ℤ =>
      (⟨∑ i, c i • b i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : L)) ?_
    intro ⟨y, hy⟩
    have hy' : y ∈ Submodule.span ℤ (Set.range b) := hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hy'
    obtain ⟨c, hc⟩ := hy'
    exact ⟨c, Subtype.ext hc⟩
  have hfund : IsAddFundamentalDomain L F volume := ZSpan.isAddFundamentalDomain' b volume
  -- Covolume of L equals |B.det|
  have hdet_eq : |(Matrix.of b_pi).det| = |B.det| := by
    have hmat : Matrix.of b_pi = B.transpose := by
      ext i j
      simp [b_pi, B_lin, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    rw [hmat, Matrix.det_transpose]
  have hvolF : volume F = ENNReal.ofReal |B.det| := by
    have hF_eq : F = e '' ZSpan.fundamentalDomain b_pi := by
      simpa [F, b] using (ZSpan.map_fundamentalDomain b_pi e).symm
    have hpre : e ⁻¹' F = ZSpan.fundamentalDomain b_pi := by
      rw [hF_eq]; exact Set.preimage_image_eq _ e.injective
    rw [← hvol_e.measure_preimage (ZSpan.fundamentalDomain_measurableSet b).nullMeasurableSet,
      hpre, ZSpan.volume_fundamentalDomain b_pi, hdet_eq]
  -- Define Blichfeldt threshold R0 with (2 * R0^2) = RHS
  let C : ℝ := (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k) *
      (|B.det|) ^ ((2 : ℝ) / k)
  have hC_pos : 0 < C := by
    have : 0 < Gamma ((k : ℝ) / 2 + 2) := Gamma_pos_of_pos (by positivity)
    have : 0 < |B.det| := abs_pos.mpr hdet
    positivity
  -- Discreteness: every bounded ball contains only finitely many points of L
  have hfin : ∀ (x : EuclideanSpace ℝ (Fin k)) (R : ℝ),
      {v : L | ‖x + (v : EuclideanSpace ℝ (Fin k))‖ < R}.Finite := by
    intro x R
    have hdisc : DiscreteTopology (L : Set (EuclideanSpace ℝ (Fin k))) :=
      inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
    have hclosed : IsClosed (L : Set (EuclideanSpace ℝ (Fin k))) :=
      AddSubgroup.isClosed_of_discreteTopology
    have hbdd : IsCompact (Metric.closedBall (-x) R) := isCompact_closedBall (-x) R
    have hsub_disc : IsDiscrete (Metric.closedBall (-x) R ∩ (L : Set (EuclideanSpace ℝ (Fin k)))) :=
      (isDiscrete_iff_discreteTopology.mpr hdisc).mono Set.inter_subset_right
    have hfin_set : (Metric.closedBall (-x) R ∩ (L : Set (EuclideanSpace ℝ (Fin k)))).Finite :=
      (hbdd.inter_right hclosed).finite hsub_disc
    refine (hfin_set.preimage (Subtype.coe_injective.injOn)).subset ?_
    intro v hv
    simp only [mem_ofPred_eq] at hv
    refine ⟨?_, v.property⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]
    exact hv.le
  -- Prove by contradiction for every R > R0 = √(C/2) that ∃ v ∈ L \ {0} with ‖v‖² < 2 * R²
  have hstep : ∀ R : ℝ, 0 < R → C / 2 < R ^ 2 →
      ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ^ 2 < 2 * R ^ 2 := by
    intro R hR hRgt
    by_contra hno
    push Not at hno
    let g : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
      fun y => ENNReal.ofReal (max 0 (1 - ‖y‖ ^ 2 / R ^ 2))
    have hg_meas : Measurable g := by fun_prop
    have hint_eq : ∫⁻ y, g y = ∫⁻ x in F, ∑' v : L, g (v +ᵥ x) := by
      rw [hfund.lintegral_eq_tsum'' g]
      exact (lintegral_tsum fun v => (hg_meas.comp (measurable_const_vadd v)).aemeasurable).symm
    have hpt : ∀ x : EuclideanSpace ℝ (Fin k), (∑' v : L, g (v +ᵥ x)) ≤ 1 := by
      intro x
      have hcomm : ∀ v : L, g (v +ᵥ x) =
          ENNReal.ofReal (max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2)) := by
        intro v; simp [g, AddSubgroup.vadd_def, add_comm]
      simp_rw [hcomm]
      exact blichfeldt_tsum_le_one hR L hno (fun x' => hfin x' R) x
    have hle : ∫⁻ y, g y ≤ volume F := by
      rw [hint_eq]
      calc ∫⁻ x in F, ∑' v : L, g (v +ᵥ x)
          ≤ ∫⁻ _x in F, (1 : ℝ≥0∞) := lintegral_mono hpt
        _ = volume F := by simp
    rw [lintegral_blichfeldt_bump hk hR, hvolF] at hle
    have hreal : R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 2)) ≤ |B.det| := by
      have hgp : 0 < Gamma ((k : ℝ) / 2 + 2) := Gamma_pos_of_pos (by positivity)
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hle
    have hgp : 0 < Gamma ((k : ℝ) / 2 + 2) := Gamma_pos_of_pos (by positivity)
    have hRk_le : R ^ k ≤ (Gamma ((k : ℝ) / 2 + 2) / √π ^ k) * |B.det| := by
      have h1 : R ^ k * √π ^ k ≤ Gamma ((k : ℝ) / 2 + 2) * |B.det| := by
        have := (div_le_iff₀ hgp).mp (by rwa [mul_div_assoc'] at hreal : R ^ k * √π ^ k / Gamma ((k : ℝ) / 2 + 2) ≤ |B.det|)
        linarith
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (by positivity : 0 < √π ^ k)).mpr h1
    have hpow : (R ^ 2) ^ k ≤ (C / 2) ^ k := by
      have hL : (R ^ 2) ^ k = (R ^ k) ^ 2 := by ring
      have hR_eq : (C / 2) ^ k = ((Gamma ((k : ℝ) / 2 + 2) / √π ^ k) * |B.det|) ^ 2 := by
        have hC2 : C / 2 = (1 / Real.pi) * (Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k) *
            (|B.det|) ^ ((2 : ℝ) / k) := by dsimp [C]; ring
        rw [hC2, mul_pow, mul_pow, mul_pow, div_pow]
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        have hg_pow : ((Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k)) ^ k =
            Gamma ((k : ℝ) / 2 + 2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hgp.le, div_mul_cancel₀ _ hk0]; norm_cast
        have hd_pow : ((|B.det|) ^ ((2 : ℝ) / k)) ^ k = |B.det| ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hk0]; norm_cast
        have hpi_pow : (√π ^ k) ^ 2 = Real.pi ^ k := by
          rw [← pow_mul, mul_comm, pow_mul, sq_sqrt pi_nonneg]
        rw [hg_pow, hd_pow, div_pow (Gamma ((k : ℝ) / 2 + 2)) (√π ^ k) 2, hpi_pow, one_pow]; ring
      rw [hL, hR_eq]
      exact pow_le_pow_left₀ (by positivity) hRk_le 2
    have hlt_pow : (C / 2) ^ k < (R ^ 2) ^ k :=
      pow_lt_pow_left₀ hRgt (by positivity) (by omega)
    linarith
  -- Extract a minimizer using finiteness of L in the closed ball of radius √(2 * C)
  obtain ⟨v0, hv0_mem, hv0_ne, hv0_lt⟩ := hstep (√C) (sqrt_pos.mpr hC_pos) (by
    rw [sq_sqrt hC_pos.le]; linarith)
  have hfin_ball : {v : L | v ≠ 0 ∧ ‖(v : EuclideanSpace ℝ (Fin k))‖ < √(2 * C)}.Finite := by
    refine (hfin 0 (√(2 * C))).subset fun v hv => ?_
    simpa [zero_add] using hv.2
  let T : Finset L := hfin_ball.toFinset
  have hv0_in_T : (⟨v0, hv0_mem⟩ : L) ∈ T := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun h => hv0_ne (congrArg Subtype.val h), ?_⟩
    have hsq : ‖v0‖ ^ 2 < (√(2 * C)) ^ 2 := by
      rw [sq_sqrt (by positivity)]; rwa [sq_sqrt hC_pos.le] at hv0_lt
    nlinarith [norm_nonneg v0, sqrt_nonneg (2 * C)]
  obtain ⟨vmin, hvmin_mem, hvmin_min⟩ :=
    T.exists_min_image (fun v : L => ‖(v : EuclideanSpace ℝ (Fin k))‖ ^ 2) ⟨⟨v0, hv0_mem⟩, hv0_in_T⟩
  have hvmin_ne : (vmin : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
    have := (hfin_ball.mem_toFinset.mp hvmin_mem).1
    intro hz; exact this (Subtype.ext hz)
  have hvmin_le : ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ C := by
    by_contra hgt
    push Not at hgt
    let R := √((C / 2 + ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 / 2) / 2)
    have hR_pos : 0 < R := sqrt_pos.mpr (by linarith)
    have hR_sq : R ^ 2 = (C / 2 + ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 / 2) / 2 :=
      sq_sqrt (by linarith)
    obtain ⟨w, hw_mem, hw_ne, hw_lt⟩ := hstep R hR_pos (by linarith)
    have hw_lt_min : ‖w‖ ^ 2 < ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by linarith
    have hw_in_T : (⟨w, hw_mem⟩ : L) ∈ T := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨fun h => hw_ne (congrArg Subtype.val h), ?_⟩
      have : ‖w‖ ^ 2 < (√(2 * C)) ^ 2 := by
        rw [sq_sqrt (by positivity)]
        have hvmin_sq : ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 < 2 * C := by
          have h1 := (hfin_ball.mem_toFinset.mp hvmin_mem).2
          have := sq_lt_sq' (by linarith [norm_nonneg (vmin : EuclideanSpace ℝ (Fin k)), sqrt_nonneg (2 * C)]) h1
          rwa [sq_sqrt (by positivity)] at this
        linarith
      nlinarith [norm_nonneg w, sqrt_nonneg (2 * C)]
    have hmin := hvmin_min ⟨w, hw_mem⟩ hw_in_T
    linarith
  -- Extract integer coordinates c in basis b
  have hmem_span : (vmin : EuclideanSpace ℝ (Fin k)) ∈ Submodule.span ℤ (Set.range b) :=
    vmin.property
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  obtain ⟨c, hc⟩ := hmem_span
  refine ⟨c, ?_, ?_⟩
  · intro hcz; apply hvmin_ne; rw [← hc, hcz]; simp
  · have hcoord : (vmin : EuclideanSpace ℝ (Fin k)) = e (B.mulVec (fun j => (c j : ℝ))) := by
      rw [← hc]
      ext i
      simp [b, b_pi, B_lin, e, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Matrix.col_apply,
        zsmul_eq_mul, mul_comm]
    have hnorm : ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 =
        ∑ i : Fin k, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
      rw [hcoord, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, Real.norm_eq_abs, sq_abs]
    rw [← hnorm]; exact hvmin_le

end HermiteSVP.Blichfeldt

end _mod_Submission_Blichfeldt1914
