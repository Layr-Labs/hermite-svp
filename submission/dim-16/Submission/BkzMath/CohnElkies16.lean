import Submission.BkzMath.CohnElkies

/-!
# Dimension-16 Cohn–Elkies Linear Programming Bound (`√γ₁₆ ≤ 1.74019`) & Primal BKZ-16 Bridge

Instantiates `cohnElkies_upperTriangular_of_intCert` at `d = 16`, degree `23`, `t₀ = 19` with
exact integer-scaled factored positivity certificates for `Q(t)` and `-P(19 + u)`, proving:
- `cohnElkies_upperTriangular_16`: `√γ₁₆ ≤ 174019 / 100000 = 1.74019` (vs Blichfeldt `1.77593`).
- `bkzRunRel_hermiteShortVector_ce16`: upgrades `dim-16` Primal BKZ-16 (`T = 1`) from
  `222 / 125 = 1.776` to `174019 / 100000 = 1.74019` with **zero changes** to the RV64IM binary!
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.CohnElkies16

open HermiteSVP.Bkz HermiteSVP.Bkz.CohnElkies
open scoped BigOperators Nat

/-! ## Section 1: Exact Degree-23 `d = 16` Cohn–Elkies Certificate Data -/

def cNum16 : List ℤ := [
  10456673142785975000000000,
  -405912143328661500000000,
  -223365681519409700000000,
  45921319258151165000000,
  11306647999332870000000,
  -4766222576920159000000,
  -914317365177309000000,
  695993481230411500000,
  98940123598078450000,
  -118975580819013750000,
  -13410101573924600000,
  24605225210827185000,
  2139242152175416000,
  -5603646425847725000,
  -390033323925626150,
  1437657346322115500,
  77123293969510800,
  -379006254901749400,
  -16125988229864365,
  105447228239821100,
  3147418026342482,
  -25814261026011580,
  -518893346606057,
  5532674417918805
]

def DQ16 : ℤ := 50000000000000000000000
def MpQ16 : ℤ := 492144538433677428160642519329643664038886896605617948807775974273681640625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def MfQ16 : ℤ := 19160532932601346657046298666919884441775991117277069261
def linQ16 : List ℤ := [
  129034726217516077629500
]
def quadQ16 : List (ℤ × ℤ) := [
  (1575643519737080306740000, 4592947884885330081355),
  (2223936700103220921455000, 1991746630384142874470),
  (2908459384988710214360000, 623798943897752370750),
  (952487066592479875705000, 7255723404747179382250),
  (-155019457677420014043500, 176266088623101930630500),
  (444485018887049796991000, 862347629458590613160000),
  (132990236464846420878000, 624945567491392851625000),
  (955924893163095405310000, 1137308946341147823225000),
  (3692538681484406191285000, 683588042449900680710),
  (-60006349425626188108000, 399175229224802941905500),
  (4697005236502856827485000, 352741450231511677278)
]

def DP16 : ℤ := 10000000000000000000000
def MpP16 : ℤ := 11613324971682104091996734496206045150756835937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def MfP16 : ℤ := 5389910989294153452823413763770351819471051442293322370023
def linP16 : List ℤ := [
  873043379375202791
]
def quadP16 : List (ℤ × ℤ) := [
  (390162616809124297000000, 108769073646025178000),
  (253613382589767543000000, 276598197109606563000),
  (546509680232369297000000, 136545678308329692000),
  (16443199834588710000000, 225695378144295584000000),
  (746963314318197629000000, 68538364395557511500),
  (-78889770035865258600000, 172645268038099412000000),
  (-138291827483213630000000, 130801315285587888000000),
  (-178778222725903668000000, 93251348133913874800000),
  (-205350522133061009000000, 58471818793946557600000),
  (-222453706245277103000000, 23108158325804734300000),
  (124286777823460444000000, 289888795349815249000)
]

def P0Int16 : ℤ := 1096865741655170043965862844425722902497277771776000000
def Q0Int16 : ℤ := 1084420603376930206574393992294379501382877052928000000

private theorem hresQ16 :
    (diffPolyInt MpQ16 MfQ16 (polyIntOfLaguerre 16 23 (alternateSignsInt cNum16))
      (facPolyInt DQ16 linQ16 quadQ16)).all (fun c => decide (0 ≤ c)) = true := by
  decide

private theorem hresP16 :
    (diffPolyInt MpP16 MfP16
      (scalePolyInt (-1) (shiftPolyInt (polyIntOfLaguerre 16 23 cNum16) 19))
      (facPolyInt DP16 linP16 quadP16)).all (fun c => decide (0 ≤ c)) = true := by
  decide

private theorem hP0_eq16 : (polyIntOfLaguerre 16 23 cNum16).headD 0 = P0Int16 := by decide
private theorem hQ0_eq16 :
    (polyIntOfLaguerre 16 23 (alternateSignsInt cNum16)).headD 0 = Q0Int16 := by decide

private theorem ce16_const_le :
    ((19 : ℝ) / (2 * Real.pi)) * ((P0Int16 : ℝ) / (Q0Int16 : ℝ)) ^ ((2 : ℝ) / (16 : ℝ)) ≤
      ((174019 : ℝ) / (100000 : ℝ)) ^ 2 := by
  have hP0_pos : (0 : ℝ) < (P0Int16 : ℝ) := by unfold P0Int16; norm_num
  have hQ0_pos : (0 : ℝ) < (Q0Int16 : ℝ) := by unfold Q0Int16; norm_num
  have hpi : (31415926535 : ℝ) / (10000000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20
    linarith
  have hpiLo_pos : (0 : ℝ) < (31415926535 : ℝ) / (10000000000 : ℝ) := by norm_num
  have h1 : (19 : ℝ) / (2 * Real.pi) ≤ (19 : ℝ) / (2 * ((31415926535 : ℝ) / (10000000000 : ℝ))) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  have hpow8 :
      (((19 : ℝ) / (2 * ((31415926535 : ℝ) / (10000000000 : ℝ)))) *
        ((P0Int16 : ℝ) / (Q0Int16 : ℝ)) ^ ((2 : ℝ) / (16 : ℝ))) ^ 8 ≤
      (((174019 : ℝ) / (100000 : ℝ)) ^ 2) ^ 8 := by
    rw [mul_pow, ← Real.rpow_natCast (((P0Int16 : ℝ) / (Q0Int16 : ℝ)) ^ _),
      ← Real.rpow_mul (div_nonneg hP0_pos.le hQ0_pos.le)]
    rw [show (2 : ℝ) / (16 : ℝ) * (8 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hnat :
        19 ^ 8 * 10000000000 ^ 8 * P0Int16 * 100000 ^ 16 ≤
        174019 ^ 16 * (2 * 31415926535) ^ 8 * Q0Int16 := by
      unfold P0Int16 Q0Int16; decide
    have hreal :
        ((19 : ℝ) ^ 8 * (10000000000 : ℝ) ^ 8 * (P0Int16 : ℝ) * (100000 : ℝ) ^ 16) ≤
        ((174019 : ℝ) ^ 16 * (2 * (31415926535 : ℝ)) ^ 8 * (Q0Int16 : ℝ)) := by
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < (2 * (31415926535 : ℝ)) ^ 8 * (Q0Int16 : ℝ) * (100000 : ℝ) ^ 16 := by
      positivity
    rw [← pow_mul, show 2 * 8 = 16 from rfl, div_pow, div_pow]
    have h2 : (19 : ℝ) ^ 8 / (2 * ((31415926535 : ℝ) / (10000000000 : ℝ))) ^ 8 *
        ((P0Int16 : ℝ) / (Q0Int16 : ℝ)) =
        ((19 : ℝ) ^ 8 * (10000000000 : ℝ) ^ 8 * (P0Int16 : ℝ)) /
          ((2 * (31415926535 : ℝ)) ^ 8 * (Q0Int16 : ℝ)) := by
      field_simp [hQ0_pos.ne']
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hle_mid :
      ((19 : ℝ) / (2 * ((31415926535 : ℝ) / (10000000000 : ℝ)))) *
        ((P0Int16 : ℝ) / (Q0Int16 : ℝ)) ^ ((2 : ℝ) / (16 : ℝ)) ≤
      ((174019 : ℝ) / (100000 : ℝ)) ^ 2 :=
    le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) hpow8
  calc
    ((19 : ℝ) / (2 * Real.pi)) * ((P0Int16 : ℝ) / (Q0Int16 : ℝ)) ^ ((2 : ℝ) / (16 : ℝ))
        ≤ ((19 : ℝ) / (2 * ((31415926535 : ℝ) / (10000000000 : ℝ)))) *
            ((P0Int16 : ℝ) / (Q0Int16 : ℝ)) ^ ((2 : ℝ) / (16 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (div_nonneg hP0_pos.le hQ0_pos.le) _)
    _ ≤ ((174019 : ℝ) / (100000 : ℝ)) ^ 2 := hle_mid

/-- **Dimension-16 Cohn–Elkies Theorem**: every upper-triangular `16 × 16` real matrix `R` with
positive diagonal contains a nonzero integer combination of squared norm at most
`(174019 / 100000)² · (∏ u, R u u ^ 2)^(1 / 16)`. -/
theorem cohnElkies_upperTriangular_16
    (R : _root_.Matrix (Fin 16) (Fin 16) ℝ)
    (hupper : R.IsUpperTriangular)
    (hdiag : ∀ u : Fin 16, 0 < R u u) :
    ∃ z : Fin 16 → ℤ, z ≠ 0 ∧
      ∑ u : Fin 16, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 ≤
        ((174019 / 100000 : Rat) : ℝ) ^ 2 * (∏ u : Fin 16, R u u ^ 2) ^ ((1 : ℝ) / (16 : ℝ)) := by
  obtain ⟨z, hz_ne, hz_le⟩ :=
    cohnElkies_upperTriangular_of_intCert (d := 16) (deg := 23) (by omega)
      cNum16 19 (by omega)
      DQ16 MpQ16 MfQ16 linQ16 quadQ16
      DP16 MpP16 MfP16 linP16 quadP16
      (by unfold MpQ16; decide) (by unfold MfQ16; decide) (by unfold DQ16; decide)
      (by unfold linQ16; decide)
      (by unfold MpP16; decide) (by unfold MfP16; decide) (by unfold DP16; decide)
      (by unfold linP16; decide)
      hresQ16 hresP16 P0Int16 Q0Int16 hP0_eq16 hQ0_eq16
      (by unfold P0Int16; decide) (by unfold Q0Int16; decide)
      R hupper hdiag
  refine ⟨z, hz_ne, hz_le.trans ?_⟩
  have hcast : ((174019 / 100000 : Rat) : ℝ) = (174019 : ℝ) / (100000 : ℝ) := by norm_num
  rw [hcast]
  exact mul_le_mul_of_nonneg_right ce16_const_le
    (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _)

/-! ## Section 2: Primal BKZ-16 Bridge (`dim-16`, `γ = 174019 / 100000 = 1.74019`) -/

private def ceGammaSq16 : Rat := (174019 / 100000 : Rat) ^ 2

private theorem exists_short_block_vector_ce16
    (b : Hex.Matrix Int 16 16) (hind : b.independent) :
    ∃ z : Fin 16 → ℤ, z ≠ 0 ∧
      ((projBlockNormSq b 0 16 le_rfl z : ℝ)) ^ 16 ≤
        ((ceGammaSq16 : ℝ)) ^ 16 * (Hex.GramSchmidt.Int.gramDet b 16 le_rfl : ℝ) := by
  let σ : Fin 16 → ℝ := fun u =>
    Real.sqrt ((((Hex.GramSchmidt.Int.basis b).row ⟨u.val, by omega⟩).normSq : Rat) : ℝ)
  have hσ_pos : ∀ u : Fin 16, 0 < σ u := fun u => by
    apply Real.sqrt_pos.mpr
    exact_mod_cast basis_normSq_pos b hind u.val (by omega)
  have hσ_sq : ∀ u : Fin 16, (σ u) ^ 2 =
      ((((Hex.GramSchmidt.Int.basis b).row ⟨u.val, by omega⟩).normSq : Rat) : ℝ) := fun u =>
    Real.sq_sqrt (le_of_lt (by exact_mod_cast basis_normSq_pos b hind u.val (by omega)))
  let R : _root_.Matrix (Fin 16) (Fin 16) ℝ := fun u t =>
    if u ≤ t then
      σ u * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
        ⟨t.val, by omega⟩ ⟨u.val, by omega⟩ : Rat) : ℝ)
    else 0
  have hupper : R.IsUpperTriangular := by
    intro u t htu
    have hnot : ¬ (u ≤ t) := not_le.mpr htu
    simp [R, hnot]
  have hdiag : ∀ u : Fin 16, 0 < R u u := by
    intro u
    have hμ := Hex.GramSchmidt.Int.coeffs_diag b u.val (by omega)
    simp [R, hμ, hσ_pos u]
  obtain ⟨z, hz_ne, hz_bound⟩ := cohnElkies_upperTriangular_16 R hupper hdiag
  have hlhs_eq :
      ∑ u : Fin 16, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 =
        (projBlockNormSq b 0 16 le_rfl z : ℝ) := by
    unfold projBlockNormSq; push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    have hu_not_mem : u ∉ Finset.Ioi u := by simp
    have hμ_diag := Hex.GramSchmidt.Int.coeffs_diag b u.val (by omega)
    have hinner :
        ∑ t ∈ Finset.Ici u, R u t * (z t : ℝ) =
          σ u * ((z u : ℝ) +
            ∑ t ∈ Finset.Ioi u,
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
                ⟨t.val, by omega⟩ ⟨u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)) := by
      rw [hsplit, Finset.sum_insert hu_not_mem]
      have hdiag_term : R u u * (z u : ℝ) = σ u * (z u : ℝ) := by simp [R, hμ_diag]
      have htail :
          ∑ t ∈ Finset.Ioi u, R u t * (z t : ℝ) =
            σ u * ∑ t ∈ Finset.Ioi u,
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
                ⟨t.val, by omega⟩ ⟨u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hut : u ≤ t := le_of_lt (Finset.mem_Ioi.mp ht)
        simp [R, hut, mul_assoc]
      rw [hdiag_term, htail, mul_add]
    rw [hinner, mul_pow, hσ_sq u, mul_comm]
    simp only [Nat.zero_add]
  have hprod_eq :
      (∏ u : Fin 16, R u u ^ 2) = (Hex.GramSchmidt.Int.gramDet b 16 le_rfl : ℝ) := by
    have hprod_rat := prod_basis_normSq_block b hind 0 16 (by omega)
    have hprod_real :
        (∏ u : Fin 16,
            ((((Hex.GramSchmidt.Int.basis b).row ⟨u.val, by omega⟩).normSq : Rat) : ℝ)) =
          (Hex.GramSchmidt.Int.gramDet b 16 le_rfl : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b 0 (by omega) : ℝ) := by
      have hcast := congrArg (fun q : Rat => (q : ℝ)) hprod_rat
      simpa using hcast
    rw [Hex.GramSchmidt.Int.gramDet_zero, Nat.cast_one, div_one] at hprod_real
    rw [← hprod_real]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hμ_diag := Hex.GramSchmidt.Int.coeffs_diag b u.val (by omega)
    simp [R, hμ_diag, hσ_sq u]
  have hlhs_nn : 0 ≤ (projBlockNormSq b 0 16 le_rfl z : ℝ) := by
    rw [← hlhs_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdet_nn : 0 ≤ (Hex.GramSchmidt.Int.gramDet b 16 le_rfl : ℝ) := Nat.cast_nonneg _
  rw [hlhs_eq, hprod_eq] at hz_bound
  have hpow := pow_le_pow_left₀ hlhs_nn hz_bound 16
  have hdet_pow : ((Hex.GramSchmidt.Int.gramDet b 16 le_rfl : ℝ) ^ ((1 : ℝ) / (16 : ℝ))) ^ 16 =
      (Hex.GramSchmidt.Int.gramDet b 16 le_rfl : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_nn]
    norm_num
  rw [mul_pow, hdet_pow] at hpow
  refine ⟨z, hz_ne, ?_⟩
  simpa only [ceGammaSq16, Rat.cast_pow] using hpow

private theorem blockClearedNorm_optimal_ce16
    (b : Hex.Matrix Int 16 16) (hind : b.independent)
    (z : Fin 16 → Int)
    (hopt : ∀ w : Fin 16 → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) 0 16 le_rfl z ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) 0 16 le_rfl w) :
    (projectedNormSq b 0 16 z : ℝ) ^ 16 * (Hex.GramSchmidt.Int.gramDet b 0 (by omega) : ℝ) ≤
      (ceGammaSq16 : ℝ) ^ 16 * (Hex.GramSchmidt.Int.gramDet b 16 le_rfl : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ := exists_short_block_vector_ce16 b hind
  have hopt_rat :
      ((blockClearedNorm sState 0 16 le_rfl z : Int) : Rat) ≤
        ((blockClearedNorm sState 0 16 le_rfl zM : Int) : Rat) := by
    exact_mod_cast hopt zM hzM_ne
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind 0 16 le_rfl,
    bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind 0 16 le_rfl] at hopt_rat
  have hP_pos : (0 : Rat) < (blockProd sState 0 16 le_rfl : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind 0 16 le_rfl
  have hproj_rat : projBlockNormSq b 0 16 le_rfl z ≤ projBlockNormSq b 0 16 le_rfl zM :=
    (mul_le_mul_iff_right₀ hP_pos).mp hopt_rat
  have hproj_real : (projBlockNormSq b 0 16 le_rfl z : ℝ) ≤
      (projBlockNormSq b 0 16 le_rfl zM : ℝ) := by exact_mod_cast hproj_rat
  have hproj_nn : (0 : ℝ) ≤ (projBlockNormSq b 0 16 le_rfl z : ℝ) := by
    rw [← projectedNormSq_eq_projBlockNormSq b 0 16 (by omega) le_rfl z]
    exact_mod_cast projectedNormSq_nonneg b 0 16 z
  have hpow := (pow_le_pow_left₀ hproj_nn hproj_real 16).trans hzM_bound
  rw [projectedNormSq_eq_projBlockNormSq b 0 16 (by omega) le_rfl z,
    Hex.GramSchmidt.Int.gramDet_zero, Nat.cast_one, mul_one]
  exact hpow

private theorem bkzStep0_gramDet_pow_le_ce16
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int 16 16} {improved : Bool}
    (hstep : BkzStepRel (by omega : 1 ≤ 16) (by omega : 2 ≤ 16) 0 (by omega) δ hδ hδ' b b' improved)
    (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ^ 16 ≤
      (ceGammaSq16 : ℝ) ^ 16 * (Hex.GramSchmidt.Int.gramDet b 16 le_rfl : ℝ) := by
  let gRat : Nat → Rat := fun _ => ceGammaSq16
  cases hstep with
  | improve z hz_ne _ hopt =>
    let bIns := euclideanInsert b 0 16 z
    have hins_ind : bIns.independent := euclideanInsert_independent b 0 16 z hind
    have hshort := blockClearedNorm_optimal_ce16 b hind z hopt
    have hpow_ins := euclideanInsert_gramDet_pow_le gRat b 0 16 (by omega) le_rfl hind z hz_ne hshort
    rw [Hex.GramSchmidt.Int.gramDet_zero, Nat.cast_one, one_pow, mul_one] at hpow_ins
    have hlll :
        (Hex.GramSchmidt.Int.gramDet (Hex.lllNative bIns δ hδ hδ' (by omega)) 1 (by omega) : ℝ) ≤
          (Hex.GramSchmidt.Int.gramDet bIns 1 (by omega) : ℝ) := by
      exact_mod_cast lllNative_gramDet_le bIns δ hδ hδ' (by omega) hins_ind 1 (by omega)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hlll 16).trans hpow_ins
  | no_improve hopt0 =>
    have hproj := blockClearedNorm_optimal_ce16 b hind (blockUnit0 0 16) hopt0
    rw [projectedNormSq_eq_projBlockNormSq b 0 16 (by omega) le_rfl,
      projBlockNormSq_unit0 b 0 16 (by omega) le_rfl,
      Hex.GramSchmidt.Int.gramDet_zero, Nat.cast_one, mul_one] at hproj
    have hnorm_rat := Hex.GramSchmidt.Int.basis_normSq b hind 0 (by omega)
    have hnorm_real :
        ((((Hex.GramSchmidt.Int.basis b).row ⟨0, by omega⟩).normSq : Rat) : ℝ) =
          (Hex.GramSchmidt.Int.gramDet b 1 (by omega) : ℝ) := by
      have hcast := congrArg (fun q : Rat => (q : ℝ)) hnorm_rat
      simpa [Hex.GramSchmidt.Int.gramDet_zero] using hcast
    rwa [hnorm_real] at hproj

private theorem bkzTourRel_gramDet_one_pow_le_ce16
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int 16 16} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ 16) (by omega : 2 ≤ 16) δ hδ hδ' b b' changed)
    (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ^ 16 ≤
      (ceGammaSq16 : ℝ) ^ 16 * (Hex.GramSchmidt.Int.gramDet b' 16 le_rfl : ℝ) := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ 16 - 1) (b0 b_m : Hex.Matrix Int 16 16) (ch : Bool),
      BkzTourPrefixRel (by omega : 1 ≤ 16) (by omega : 2 ≤ 16) δ hδ hδ' m hm b0 b_m ch →
      b0.independent → 1 ≤ m →
      (Hex.GramSchmidt.Int.gramDet b_m 1 (by omega) : ℝ) ^ 16 ≤
        (ceGammaSq16 : ℝ) ^ 16 * (Hex.GramSchmidt.Int.gramDet b_m 16 le_rfl : ℝ) := by
    intro m hm b0 b_m ch hp hind0 hm1
    induction hp with
    | zero _ => omega
    | @succ m' hm' b0 bMid bNext cPrev cStep hprev hstep ih =>
      rcases Nat.eq_zero_or_pos m' with rfl | hm'pos
      · cases hprev
        have hpow := bkzStep0_gramDet_pow_le_ce16 hstep hind0
        have hfull := bkzStepRel_fullDet hstep hind0
        rwa [hfull]
      · have hprev_pow := ih hind0 hm'pos
        have hmid_ind := bkzTourPrefixRel_independent hprev hind0
        have hfull := bkzStepRel_fullDet hstep hmid_ind
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bNext 1 (by omega) : ℝ) ≤
              (Hex.GramSchmidt.Int.gramDet bMid 1 (by omega) : ℝ) := by
          exact_mod_cast bkzStepRel_gramDet_le_outside hstep hmid_ind 1 (by omega) (Or.inl hm'pos)
        rw [hfull]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hd1_le 16).trans hprev_pow
  exact hprefix 15 le_rfl b b' changed htour hind (by omega)

/-- **Cohn–Elkies `dim-16` Coroutine-Exact `HermiteShortVector` Theorem**:
holds across ALL dimensions `1 ≤ k ≤ 16` with `γ = 174019 / 100000 = 1.74019`:
- `1 ≤ k ≤ 15`: Blichfeldt (`√γ₁₅ ≤ 1.73933 < 1.74019`)
- `k = 16`: Cohn–Elkies degree-23 LP certificate (`√γ₁₆ ≤ 1.74019`). -/
theorem bkzRunRel_hermiteShortVector_ce16
    {k : Nat} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {hk : 1 ≤ k} (hk16 : k ≤ 16)
    {T : Nat} (hT : 1 ≤ T)
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRel hk (by omega : 2 ≤ 16) δ hδ hδ' (bkzFromBasis basis) bOut T) :
    HermiteShortVector 174019 100000 basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  by_cases hk15 : k ≤ 15
  · exact bkzRunRel_hermiteShortVector_blich (n := 15) (β := 16) hk15 (by omega) hT
      174019 100000
      (bkzHermiteBound_blich_le_rat_small (by omega) (by omega) (by decide) (by decide)
        (by norm_num [gammaBarRatBlich]))
      basis hdet bOut hrun
  · have hk_eq : k = 16 := by omega
    subst hk_eq
    have hind0 := bkzFromBasis_independent basis hdet
    have hindOut : bOut.independent := bkzRunRel_independent hrun hind0
    have hfullOut : Hex.GramSchmidt.Int.gramDet bOut 16 le_rfl =
        Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) 16 le_rfl :=
      bkzRunRel_fullDet hrun hind0
    refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
    · apply bkzMemLattice_to_input basis
      apply (bkzRunRel_memLattice_iff hrun _).mp
      exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
    · have hpow_out :
          (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ 16 ≤
            (ceGammaSq16 : ℝ) ^ 16 * (Hex.GramSchmidt.Int.gramDet bOut 16 le_rfl : ℝ) := by
        cases hrun with
        | zero _ => omega
        | step hprev htour =>
          exact bkzTourRel_gramDet_one_pow_le_ce16 htour (bkzRunRel_independent hprev hind0)
        | earlyExit hprev _ hfix =>
          exact bkzTourRel_gramDet_one_pow_le_ce16 hfix (bkzRunRel_independent hprev hind0)
      have hC_nn : (0 : ℝ) ≤ (174019 : ℝ) / (100000 : ℝ) := by norm_num
      have hsq_eq : (ceGammaSq16 : ℝ) = ((174019 : ℝ) / (100000 : ℝ)) ^ 2 := by
        unfold ceGammaSq16; norm_num
      have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut 16 le_rfl : ℝ) := Nat.cast_nonneg _
      have hrhs_pow :
          ((ceGammaSq16 : ℝ) *
            (Hex.GramSchmidt.Int.gramDet bOut 16 le_rfl : ℝ) ^ ((1 : ℝ) / (16 : ℝ))) ^ 16 =
          (ceGammaSq16 : ℝ) ^ 16 * (Hex.GramSchmidt.Int.gramDet bOut 16 le_rfl : ℝ) := by
        rw [mul_pow,
          ← Real.rpow_natCast ((Hex.GramSchmidt.Int.gramDet bOut 16 le_rfl : ℝ) ^ ((1 : ℝ) / (16 : ℝ))),
          ← Real.rpow_mul hdk_nn]
        norm_num
      have hd1_le :
          (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
            ((174019 : ℝ) / (100000 : ℝ)) ^ 2 *
              (Hex.GramSchmidt.Int.gramDet bOut 16 le_rfl : ℝ) ^ ((1 : ℝ) / (16 : ℝ)) := by
        rw [← hsq_eq]
        apply le_of_pow_le_pow_left₀ (n := 16) (by omega)
          (mul_nonneg (by rw [hsq_eq]; positivity) (Real.rpow_nonneg hdk_nn _))
        rw [hrhs_pow]
        exact hpow_out
      exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut hC_nn hd1_le le_rfl

end HermiteSVP.Bkz.CohnElkies16
