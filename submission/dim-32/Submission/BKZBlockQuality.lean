import Submission.BKZBlockArith

/-! Error and comparison bounds for projected enumeration.
These theorems use the actual fixed-point model of the baseline enumerator;
they do not certify the newly added RV64 driver. -/
namespace HermiteSVP.Gen
open scoped BigOperators Classical
open HermiteSVP.FP
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem scale_pos : (0 : ℚ) < (2 : ℚ)^FP_P := by positivity

private theorem eps_bound {k : Nat} (hk : k ≤ 32) :
    (8 : ℚ)^k / (2 : ℚ)^FP_P ≤ 1/(2 : ℚ)^160 := by
  have h : (8 : ℚ)^k ≤ (8 : ℚ)^32 := pow_le_pow_right₀ (by norm_num) hk
  exact (div_le_div_of_nonneg_right h scale_pos.le).trans (by norm_num [FP_P])

private theorem coeff_bound {q : Nat} (hq : q ≤ 32) :
    (256 : ℚ) * ((1502 / 1000 : ℚ)^q - 1) / (502/1000) ≤ (2 : ℚ)^29 := by
  have h : (1502/1000 : ℚ)^q ≤ (1502/1000 : ℚ)^32 := pow_le_pow_right₀ (by norm_num) hq
  have h32 : (256 : ℚ) * ((1502/1000 : ℚ)^32 - 1) / (502/1000) ≤ (2 : ℚ)^29 := by norm_num
  linarith

private theorem gs_lower {k l : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} (hk : k ≤ 32) (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    {r : Nat} (hr : r < l) : 1/(2 : ℚ)^14 ≤ gsSqQ B r (lt_of_lt_of_le hr inv.hi) := by
  have hlk := inv.hi
  have h := fp_gsSqQ_lower inv hr
  change (1 : ℚ) ≤ (1341/1000 : ℚ)^r * gsSqQ B r (by omega) at h
  have hpow : (1341/1000 : ℚ)^r ≤ (2 : ℚ)^14 :=
    (pow_le_pow_right₀ (by norm_num) (show r ≤ 32 by omega)).trans (by norm_num)
  have hpos := (bStar_props B inv.hdet r (by omega)).2.1
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℚ)^14)).2
  exact h.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hpow hpos.le)

theorem bkz_D_rel {k l : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} (hk : k ≤ 32) (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    {r : Nat} (hr : r < l) :
    (9999/10000 : ℚ)*gsSqQ B r (lt_of_lt_of_le hr inv.hi) ≤ (D r : ℚ)/(2 : ℚ)^FP_P ∧
    (D r : ℚ)/(2 : ℚ)^FP_P ≤ (10001/10000 : ℚ)*gsSqQ B r (lt_of_lt_of_le hr inv.hi) := by
  have hlk := inv.hi
  have he := inv.hD_err r hr
  have hb : (8 : ℚ)^r/(2 : ℚ)^FP_P ≤ 1/10000 :=
    (eps_bound (by omega : r ≤ 32)).trans (by norm_num)
  have he' := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right hb (bStar_props B inv.hdet r (by omega)).2.1.le))
  constructor <;> linarith

private theorem proj_err {k l a q : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D x : Nat → Int} (hk : k ≤ 32) (haq : a+q ≤ k) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (hx : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ)^29)
    (hu : ∀ r < q, |(x r : ℚ) + (fpSj MU a r q x : ℚ)/(2 : ℚ)^FP_P| ≤ 257) :
    |(fpRho FP_P MU D a q x : ℚ)/(2 : ℚ)^FP_P - fpProjQForm B a q haq x| < 1/(2 : ℚ)^50 := by
  let e : ℚ := (8 : ℚ)^k/(2 : ℚ)^FP_P
  let E : ℚ := 1/(2 : ℚ)^160
  let X : ℚ := (2 : ℚ)^29
  let M : ℚ := (2 : ℚ)^53
  let d : ℚ := 4*X*e
  let Dmax : ℚ := 4*X*E
  have hM : fpParams32.M_sq_0 = M := rfl
  have he : e ≤ E := eps_bound hk
  have hen : 0 ≤ e := by dsimp [e]; positivity
  have hd : d ≤ Dmax := by dsimp [d,Dmax]; gcongr
  have hdn : 0 ≤ d := by dsimp [d,X]; positivity
  have hDn : 0 ≤ Dmax := by dsimp [Dmax,X,E]; positivity
  have hq : (q : ℚ) ≤ 32 := by exact_mod_cast (show q ≤ 32 by omega)
  have hqn : (0 : ℚ) ≤ q := by positivity
  have hMn : 0 ≤ M := by dsimp [M]; positivity
  have ht := prefix_rho_approx_of_bounds inv hgs hp haq (x := x) (U := 257) (X_sum := X)
    (by norm_num) (by dsimp [X]; positivity) (by rw [hM]; exact hMn) hx hu
  dsimp only at ht
  change _ ≤ (q : ℚ)*(((2*257+d)*d+257^2*e+2/(2 : ℚ)^FP_P)*fpParams32.M_sq_0+1/(2 : ℚ)^FP_P) at ht
  rw [hM] at ht
  have hterm : (2*257+d)*d + 257^2*e + 2/(2 : ℚ)^FP_P ≤
      (2*257+Dmax)*Dmax + 257^2*E + 2/(2 : ℚ)^FP_P := by gcongr
  have houter : (q : ℚ)*(((2*257+d)*d+257^2*e+2/(2 : ℚ)^FP_P)*M+1/(2 : ℚ)^FP_P) ≤
      32*(((2*257+Dmax)*Dmax+257^2*E+2/(2 : ℚ)^FP_P)*M+1/(2 : ℚ)^FP_P) := by
    gcongr
  have hsmall : (32 : ℚ)*(((2*257+Dmax)*Dmax+257^2*E+2/(2 : ℚ)^FP_P)*M+1/(2 : ℚ)^FP_P) < 1/(2 : ℚ)^50 := by
    norm_num [Dmax,X,E,M,FP_P]
  exact ht.trans_lt (houter.trans_lt hsmall)

/-- The output of projected enumeration has very small *absolute* error even
when the projected squared norm is not an integer. Also bounds coefficient l1
norm for reconstructing the inserted vector. -/
theorem proj_tree_error {k l a q : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D x : Nat → Int} (hk : k ≤ 32) (hq : 1 ≤ q) (haq : a+q ≤ k) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (htree : fpRho FP_P MU D a q x < fpRem0 (D a)) :
    (∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ)^29) ∧
    |(fpRho FP_P MU D a q x : ℚ)/(2 : ℚ)^FP_P - fpProjQForm B a q haq x| < 1/(2 : ℚ)^50 := by
  obtain ⟨_,_,_,_,_,hU⟩ := inv_D_bounds_block hq hk hp inv hgs
  have hu := prefix_u_abs_of_in_tree inv hp (x := x) (U := 256) (by norm_num) htree (by simpa only [Nat.add_zero,show ((2 : ℚ)^8) = 256 by norm_num] using hU)
  have htri := fp_tri_x_bound (q := q) (x := x)
    (m := fun t r => (MU (a+t) (a+r) : ℚ)/(2 : ℚ)^FP_P) (U := 256) (by norm_num)
    (fun t r hrt htq => prefix_mu_abs_le inv (by omega) (by omega))
    (fun r hr => by
      have h := hu r hr
      have he : (fpSj MU a r q x : ℚ)/(2 : ℚ)^FP_P =
          ∑ t ∈ Finset.Ico (r+1) q, (x t : ℚ)*((MU (a+t) (a+r) : ℚ)/(2 : ℚ)^FP_P) := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => by simp [Int.cast_mul,mul_div_assoc]
      rwa [← he])
  have hs := htri.2 0 (Nat.zero_le q)
  rw [Nat.Ico_zero_eq_range,Nat.sub_zero] at hs
  have hx := hs.trans (coeff_bound (by omega : q ≤ 32))
  exact ⟨hx,proj_err hk haq hp inv hgs hx (fun r hr => (hu r hr).trans (by norm_num))⟩

/-- All vectors no longer than the first projected basis vector lie in the
enumeration tree. No integrality assumption on projected norms is made. -/
theorem proj_short_in_tree {k l a q : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D y : Nat → Int} (hk : k ≤ 32) (hq : 1 ≤ q) (haq : a+q ≤ k) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (hy : fpProjQForm B a q haq y ≤ gsSqQ B a (by omega)) :
    fpRho FP_P MU D a q y < fpRem0 (D a) ∧
    |(fpRho FP_P MU D a q y : ℚ)/(2 : ℚ)^FP_P - fpProjQForm B a q haq y| < 1/(2 : ℚ)^50 := by
  let m : Nat → Nat → ℚ := fun t r => if ht : a+t < k then if hr : a+r < k then gsMuQ B (a+t) (a+r) ht hr else 0 else 0
  let u : Nat → ℚ := fun r => (y r : ℚ) + ∑ t ∈ Finset.Ico (r+1) q, (y t : ℚ)*m t r
  have hform : fpProjQForm B a q haq y =
      ∑ r ∈ Finset.range q, if hr : r < q then gsSqQ B (a+r) (by omega)*(u r)^2 else 0 := by
    unfold fpProjQForm
    refine Finset.sum_congr rfl fun r hmem => ?_
    have hr := Finset.mem_range.mp hmem
    simp only [hr,dite_true]
    congr 2
    unfold u
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have htq := (Finset.mem_Ico.mp ht).2
    simp [m,htq,show a+t < k by omega,show a+r < k by omega]
  have hu : ∀ r < q, |u r| ≤ 256 := by
    intro r hr
    have hterm : gsSqQ B (a+r) (by omega)*(u r)^2 ≤ fpProjQForm B a q haq y := by
      rw [hform]
      have h := Finset.single_le_sum (f := fun j => if hj : j < q then gsSqQ B (a+j) (by omega)*(u j)^2 else 0)
          (fun j _ => by split_ifs with hj; exact mul_nonneg (bStar_props B inv.hdet (a+j) (by omega)).2.1.le (sq_nonneg _); exact le_rfl)
          (Finset.mem_range.mpr hr)
      simpa only [hr,dite_true] using h
    have hrat := fp_gsSqQ_ratio inv (l := a) (j := a+r) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hrat
    change gsSqQ B a _ ≤ (1341/1000 : ℚ)^r*gsSqQ B (a+r) _ at hrat
    have hrat2 : (1341/1000 : ℚ)^r ≤ 256^2 :=
      (pow_le_pow_right₀ (by norm_num) (show r ≤ 32 by omega)).trans (by norm_num)
    have hpos := (bStar_props B inv.hdet (a+r) (by omega)).2.1
    have hh : gsSqQ B (a+r) (by omega)*(u r)^2 ≤ gsSqQ B (a+r) (by omega)*256^2 := by
      calc _ ≤ gsSqQ B a (by omega) := hterm.trans hy
        _ ≤ (1341/1000 : ℚ)^r*gsSqQ B (a+r) (by omega) := hrat
        _ ≤ 256^2*gsSqQ B (a+r) (by omega) := mul_le_mul_of_nonneg_right hrat2 hpos.le
        _ = _ := mul_comm _ _
    have hsq := (le_of_mul_le_mul_left hh hpos)
    have hab : |u r|^2 ≤ (256 : ℚ)^2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (u r)]
  have hm : ∀ t r, r < t → t < q → |m t r| ≤ 502/1000 := by
    intro t r hrt htq
    simp only [m,show a+t < k by omega,show a+r < k by omega,dite_true]
    exact (inv.hmu (a+t) (a+r) (by omega) (by omega)).trans (by norm_num)
  have htri := fp_tri_x_bound (q := q) (x := y) (m := m) (U := 256) (by norm_num) hm hu
  have hs := htri.2 0 (Nat.zero_le q)
  rw [Nat.Ico_zero_eq_range,Nat.sub_zero] at hs
  have hx := hs.trans (coeff_bound (by omega : q ≤ 32))
  have hufp : ∀ r < q, |(y r : ℚ)+(fpSj MU a r q y : ℚ)/(2 : ℚ)^FP_P| ≤ 257 := by
    intro r hr
    let uf : ℚ := (y r : ℚ)+(fpSj MU a r q y : ℚ)/(2 : ℚ)^FP_P
    have he : uf-u r = ∑ t ∈ Finset.Ico (r+1) q, (y t : ℚ)*((MU (a+t) (a+r) : ℚ)/(2 : ℚ)^FP_P-m t r) := by
      dsimp only [uf,u,fpSj]
      rw [Int.cast_sum,Finset.sum_div,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by simp [Int.cast_mul,mul_div_assoc,mul_sub]
    have hdiff : |uf-u r| ≤ 4*(2 : ℚ)^29/(2 : ℚ)^160 := by
      rw [he]
      have h1 : |∑ t ∈ Finset.Ico (r+1) q, (y t : ℚ)*((MU (a+t) (a+r) : ℚ)/(2 : ℚ)^FP_P-m t r)| ≤
          ∑ t ∈ Finset.Ico (r+1) q, |(y t : ℚ)| * (4/(2 : ℚ)^160) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
        have htq := (Finset.mem_Ico.mp ht).2
        have hrt := (Finset.mem_Ico.mp ht).1
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simp only [m,show a+t < k by omega,show a+r < k by omega,dite_true]
        have h := inv.hMU_err (a+t) (a+r) (by omega) (by omega)
        exact h.trans (by have := eps_bound (show a+r ≤ 32 by omega); linarith)
      rw [← Finset.sum_mul] at h1
      have hsub : ∑ t ∈ Finset.Ico (r+1) q, |(y t : ℚ)| ≤ ∑ t ∈ Finset.range q, |(y t : ℚ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2) (fun _ _ _ => abs_nonneg _)
      calc _ ≤ (∑ t ∈ Finset.Ico (r+1) q, |(y t : ℚ)|)*(4/(2 : ℚ)^160) := h1
        _ ≤ (2 : ℚ)^29*(4/(2 : ℚ)^160) := mul_le_mul_of_nonneg_right (hsub.trans hx) (by positivity)
        _ = _ := by ring
    have h := abs_add_le (uf-u r) (u r)
    rw [sub_add_cancel] at h
    change |uf| ≤ 257
    linarith [hu r hr,show (4*(2 : ℚ)^29/(2 : ℚ)^160) ≤ 1 by norm_num]
  have herr := proj_err hk haq hp inv hgs hx hufp
  have hlo := (bkz_D_rel hk inv (r := a) (by omega)).1
  have hmin := gs_lower hk inv (r := a) (by omega)
  have hrem : (1001/1000 : ℚ)*(D a : ℚ) < (fpRem0 (D a) : ℚ) := by
    unfold fpRem0
    have hm := Int.mul_ediv_add_emod (1001 * D a) 1000
    have hlt := Int.emod_lt_of_pos (1001 * D a) (by norm_num : (0 : Int) < 1000)
    have hI : 1001 * D a < ((1001 * D a) / 1000 + 1) * 1000 := by nlinarith
    have hQ : 1001 * (D a : ℚ) < ((((1001 * D a) / 1000 + 1 : Int) : ℚ)) * 1000 := by exact_mod_cast hI
    push_cast at hQ ⊢; linarith
  have hrem' := div_lt_div_of_pos_right hrem scale_pos
  rw [mul_div_assoc] at hrem'
  have hy_rho : (fpRho FP_P MU D a q y : ℚ)/(2 : ℚ)^FP_P < (fpRem0 (D a) : ℚ)/(2 : ℚ)^FP_P := by
    linarith [(abs_lt.mp herr).2, hmin, mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℚ) ≤ 1001/1000)]
  exact ⟨by exact_mod_cast (div_lt_div_iff_of_pos_right scale_pos).mp hy_rho,herr⟩

/-- The nonzero coefficient at its largest nonzero index forces a strictly
positive projected norm, at least the smallest GSO diagonal. -/
theorem proj_nonzero_lower {k l a q : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D y : Nat → Int} (hk : k ≤ 32) (haq : a+q ≤ k) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hy : ∃ t < q, y t ≠ 0) : 1/(2 : ℚ)^14 ≤ fpProjQForm B a q haq y := by
  classical
  let s := (Finset.range q).filter (fun t => y t ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨t,ht,hn⟩ := hy
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hn⟩⟩
  let r := s.max' hs
  have hrp := Finset.mem_filter.mp (Finset.max'_mem s hs)
  have hr : r < q := Finset.mem_range.mp hrp.1
  have hn : y r ≠ 0 := hrp.2
  have ht0 : ∀ t ∈ Finset.Ico (r+1) q, y t = 0 := by
    intro t ht
    by_contra hn
    have hh := Finset.le_max' s t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2,hn⟩)
    have htr := (Finset.mem_Ico.mp ht).1
    change s.max' hs + 1 ≤ t at htr
    omega
  have hterm : gsSqQ B (a+r) (by omega)*((y r : ℚ)^2) ≤ fpProjQForm B a q haq y := by
    unfold fpProjQForm
    have h := Finset.single_le_sum (f := fun j => if hj : j < q then
      gsSqQ B (a+j) (by omega)*((y j : ℚ)+∑ t ∈ Finset.Ico (j+1) q,
         if ht : t < q then (y t : ℚ)*gsMuQ B (a+t) (a+j) (by omega) (by omega) else 0)^2 else 0)
      (fun j _ => by split_ifs with hj; exact mul_nonneg (bStar_props B inv.hdet (a+j) (by omega)).2.1.le (sq_nonneg _); exact le_rfl)
      (Finset.mem_range.mpr hr)
    simp only [hr,dite_true] at h
    have hz : (∑ t ∈ Finset.Ico (r+1) q, if ht : t < q then
        (y t : ℚ)*gsMuQ B (a+t) (a+r) (by omega) (by omega) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      simp [ht0 t ht]
    rwa [hz,add_zero] at h
  have hsq : (1 : ℚ) ≤ (y r : ℚ)^2 := by
    have hI : (1 : Int) ≤ (y r)^2 := by
      rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
    exact_mod_cast hI
  have hg := gs_lower hk inv (r := a+r) (by omega)
  calc _ ≤ gsSqQ B (a+r) (by omega) := hg
    _ = gsSqQ B (a+r) (by omega)*1 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsq (bStar_props B inv.hdet (a+r) (by omega)).2.1.le).trans hterm

/-- Certified mathematical interpretation of the driver's 999/1000 test.
When accepted the new projected vector is strictly shorter; when rejected the
old first projected vector is within squared factor 101/100 of every nonzero
competitor. The same factor holds for the accepted projected vector.
This assumes a correct block-enumerator return, not a proof of the driver. -/
theorem proj_threshold_sound {k l a q : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D x : Nat → Int} (hk : k ≤ 32) (hq : 1 ≤ q) (haq : a+q ≤ k) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (htree : fpRho FP_P MU D a q x < fpRem0 (D a))
    (hmin : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → fpRho FP_P MU D a q y < fpRem0 (D a) →
       fpRho FP_P MU D a q x ≤ fpRho FP_P MU D a q y) :
    let accept := 1000*fpRho FP_P MU D a q x < 999*D a
    (accept → fpProjQForm B a q haq x < gsSqQ B a (by omega)) ∧
    ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (if accept then fpProjQForm B a q haq x else gsSqQ B a (by omega)) ≤
         (101/100 : ℚ)*fpProjQForm B a q haq y := by
  dsimp only
  have hx := (proj_tree_error hk hq haq hp inv hgs htree).2
  have hD := bkz_D_rel hk inv (r := a) (by omega)
  have hlo := gs_lower hk inv (r := a) (by omega)
  have haccept : 1000*fpRho FP_P MU D a q x < 999*D a → fpProjQForm B a q haq x < gsSqQ B a (by omega) := by
    intro h
    have hQ : (1000 : ℚ)*(fpRho FP_P MU D a q x : ℚ) < 999*(D a : ℚ) := by exact_mod_cast h
    have hd := div_lt_div_of_pos_right hQ scale_pos
    rw [mul_div_assoc,mul_div_assoc] at hd
    linarith [(abs_lt.mp hx).1,hD.2,hlo]
  refine ⟨haccept,?_⟩
  intro y hyn
  have hylo := proj_nonzero_lower hk haq hp inv hyn
  by_cases hy : fpProjQForm B a q haq y ≤ gsSqQ B a (by omega)
  · obtain ⟨hyt,hye⟩ := proj_short_in_tree hk hq haq hp inv hgs hy
    have hmin' := hmin y hyn hyt
    have hminq : (fpRho FP_P MU D a q x : ℚ)/(2 : ℚ)^FP_P ≤
        (fpRho FP_P MU D a q y : ℚ)/(2 : ℚ)^FP_P :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmin') scale_pos.le
    split_ifs with h
    · linarith [(abs_lt.mp hx).1,(abs_lt.mp hye).2,hylo]
    · have hI : 999*D a ≤ 1000*fpRho FP_P MU D a q x := le_of_not_gt h
      have hQ : (999 : ℚ)*(D a : ℚ) ≤ 1000*(fpRho FP_P MU D a q x : ℚ) := by exact_mod_cast hI
      have hd := div_le_div_of_nonneg_right hQ scale_pos.le
      rw [mul_div_assoc,mul_div_assoc] at hd
      linarith [hD.1,(abs_lt.mp hye).2,hylo]
  · have hy' := le_of_not_ge hy
    split_ifs with h
    · linarith [haccept h,hylo]
    · linarith [hylo]

#print axioms proj_threshold_sound
#print axioms proj_nonzero_lower
#print axioms proj_tree_error
#print axioms proj_short_in_tree
end HermiteSVP.Gen
