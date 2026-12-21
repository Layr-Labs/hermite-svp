import Submission.BkzMath.CohnElkies

/-!
# Dimension-16 Cohn–Elkies Linear Programming Bound (`√γ₁₆ ≤ 1.7393637`) & Primal BKZ-16 Bridge

Instantiates `cohnElkies_upperTriangular_of_intCert` at `d = 16`, degree `39`, `t₀ = 19` with
exact integer-scaled factored positivity certificates for `Q(t)` and `-P(19 + u)`, proving:
- `cohnElkies_upperTriangular_16`: `√γ₁₆ ≤ 17393637 / 10000000 = 1.7393637` (vs Blichfeldt `1.77593` and
  our prior deg-23 bound `1.74019`).
- `bkzRunRel_hermiteShortVector_ce16`: upgrades `dim-16` Primal BKZ-16 (`T = 1`) to
  `17393637 / 10000000 = 1.7393637` with **zero changes** to the RV64IM binary!
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.CohnElkies16

open HermiteSVP.Bkz HermiteSVP.Bkz.CohnElkies
open scoped BigOperators Nat

/-! ## Section 1: Exact Degree-39 `d = 16` Cohn–Elkies Certificate Data -/

def cNum16 : List ℤ := [
  104145887938230408000000000000000,
  -4084088399910809630000000000000,
  -2225216413811370585000000000000,
  461142204701119485500000000000,
  112631519990379243500000000000,
  -48019261166471849500000000000,
  -9102159668343933350000000000,
  7056024598877525000000000000,
  987564672266651140000000000,
  -1220488193070933515000000000,
  -134419176088464052000000000,
  255835987518432386000000000,
  21799153589637300500000000,
  -60222898068905751000000000,
  -4103603450661918240000000,
  16030611380956801100000000,
  871808013384104225000000,
  -4633445721142876080000000,
  -205165077065493799500000,
  1457361265264284380000000,
  52315737190298519500000,
  -485325424092983603500000,
  -14374823729390738350000,
  171924677792516049500000,
  4172911987133650525000,
  -63214700331420615000000,
  -1259000164303764300000,
  24337486972182333700000,
  382432640640735401500,
  -9492036036052261950000,
  -111322762256972815000,
  3816632569462469375000,
  28423520127999547050,
  -1475927336664762205000,
  -6157762344233227650,
  576927047067654060000,
  571234723325613020,
  -183816596478050274500,
  406312381005653899,
  54360783248127743000
]

def DQ16 : ℤ := 1000000000000000000000000000000
def MpQ16 : ℤ := 159112632280645616637953034210056757395352571356903602991196750894575817625309355207718908786773681640625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def MfQ16 : ℤ := 4755105938817622000518634969083670478940447147441815273824092629728350662955989495237367
def linQ16 : List ℤ := [
  2702079180289060803834556999500
]
def quadQ16 : List (ℤ × ℤ) := [
  (31393937634406764036212167956000, 21116690438596372461072853225),
  (44039222204581474001219220777000, 10649954716333687857487773234),
  (56656324454741206706691555677000, 19502740164731866217875675029),
  (96502277693328306882427234849000, 550349351396880449687791385570),
  (82545323388514034142552826200000, 204145080470673187038260742370),
  (69415947490142065719094690985000, 89791108796225321696317841294),
  (19018578133642019206060535425000, 28325135461422229273311849858),
  (18778422921493552216424192139000, 21322701704101158528251966621000),
  (28130237042396290151557670036000, 25163763682182320415570425118000),
  (41986752232769639057610741132000, 30081443980931980808787098989000),
  (11853714864709354137422925941000, 17950645218345789446020033682000),
  (2662995001237294802764216994800, 11656133690486345182320588348000),
  (111969326623791702782569854540000, 1245620416023510522736760701500),
  (-229991991228764893547641388630, 8562439766978105773160265344300),
  (129821838715525767150445591750000, 2618136199584127914621439233900),
  (-2174134751598866033574090877700, 5483800074537709793140532396500),
  (-3118512916139459581893643349200, 2371803847553716791717369476000),
  (152338355183604015258359670720000, 5858383828999774823900174823200),
  (6614675530470410375100425403900, 14766632135077337914158204368000)
]

def DP16 : ℤ := 10000000000000000000000000000
def MpP16 : ℤ := 374043434447735138891647570536338185668100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def MfP16 : ℤ := 11178346627907655170044402903808296729506497642567322449701915401181081337610437815038833855329
def linP16 : List ℤ := [
  30041791226507036350077
]
def quadP16 : List (ℤ × ℤ) := [
  (249952523277074762370510000000, 66850229562988943672070000),
  (375788091421083524333270000000, 235225989016305571564930000),
  (503778182937305253481740000000, 596266575411986392267670000),
  (634827907719377585327890000000, 2121511511413983730572200000),
  (775288836328093645508230000000, 5304046284231655997052500000),
  (235035631171277071566330000000, 300628900852044798436500000000),
  (930722196273550245942620000000, 12193245063087291913939000000),
  (98810721755245261440826000000, 250616459401616800335710000000),
  (8838492906389019948243800000, 212059807698510202517180000000),
  (1108390947803590749964600000000, 26019811980366880140904000000),
  (123643464108237690793010000000, 96751710406811478803796000),
  (-56588672293234380257352000000, 178834819913626445736390000000),
  (1335587054891685531812600000000, 59069672405066761256626000000),
  (-106207532086890487934540000000, 148861696572130995300300000000),
  (-144712665659305515412160000000, 120893558772564963306760000000),
  (-174452834995848812018950000000, 93974027327392173863760000000),
  (-196619911324633125111320000000, 67932830099808286932110000000),
  (-212487991356019019789490000000, 42755182593994587642343000000),
  (-223136926499457378375870000000, 15855506932063320774374000000)
]

def P0Int16 : ℤ := 562837262606500266292377682753725091177176047992872552532536860681354637144489984000000000
def Q0Int16 : ℤ := 560694956027859065497704798374349270601129587299147690839649091689044340883062784000000000

private theorem hresQ16 :
    (diffPolyInt MpQ16 MfQ16 (polyIntOfLaguerre 16 39 (alternateSignsInt cNum16))
      (facPolyInt DQ16 linQ16 quadQ16)).all (fun c => decide (0 ≤ c)) = true := by
  decide

private theorem hresP16 :
    (diffPolyInt MpP16 MfP16
      (scalePolyInt (-1) (shiftPolyInt (polyIntOfLaguerre 16 39 cNum16) 19))
      (facPolyInt DP16 linP16 quadP16)).all (fun c => decide (0 ≤ c)) = true := by
  decide

private theorem hP0_eq16 : (polyIntOfLaguerre 16 39 cNum16).headD 0 = P0Int16 := by decide
private theorem hQ0_eq16 :
    (polyIntOfLaguerre 16 39 (alternateSignsInt cNum16)).headD 0 = Q0Int16 := by decide

private theorem ce16_const_le :
    ((19 : ℝ) / (2 * Real.pi)) * ((P0Int16 : ℝ) / (Q0Int16 : ℝ)) ^ ((2 : ℝ) / (16 : ℝ)) ≤
      ((17393637 : ℝ) / (10000000 : ℝ)) ^ 2 := by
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
      (((17393637 : ℝ) / (10000000 : ℝ)) ^ 2) ^ 8 := by
    rw [mul_pow, ← Real.rpow_natCast (((P0Int16 : ℝ) / (Q0Int16 : ℝ)) ^ _),
      ← Real.rpow_mul (div_nonneg hP0_pos.le hQ0_pos.le)]
    rw [show (2 : ℝ) / (16 : ℝ) * (8 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hnat :
        19 ^ 8 * 10000000000 ^ 8 * P0Int16 * 10000000 ^ 16 ≤
        17393637 ^ 16 * (2 * 31415926535) ^ 8 * Q0Int16 := by
      unfold P0Int16 Q0Int16; decide
    have hreal :
        ((19 : ℝ) ^ 8 * (10000000000 : ℝ) ^ 8 * (P0Int16 : ℝ) * (10000000 : ℝ) ^ 16) ≤
        ((17393637 : ℝ) ^ 16 * (2 * (31415926535 : ℝ)) ^ 8 * (Q0Int16 : ℝ)) := by
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < (2 * (31415926535 : ℝ)) ^ 8 * (Q0Int16 : ℝ) * (10000000 : ℝ) ^ 16 := by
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
      ((17393637 : ℝ) / (10000000 : ℝ)) ^ 2 :=
    le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) hpow8
  calc
    ((19 : ℝ) / (2 * Real.pi)) * ((P0Int16 : ℝ) / (Q0Int16 : ℝ)) ^ ((2 : ℝ) / (16 : ℝ))
        ≤ ((19 : ℝ) / (2 * ((31415926535 : ℝ) / (10000000000 : ℝ)))) *
            ((P0Int16 : ℝ) / (Q0Int16 : ℝ)) ^ ((2 : ℝ) / (16 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (div_nonneg hP0_pos.le hQ0_pos.le) _)
    _ ≤ ((17393637 : ℝ) / (10000000 : ℝ)) ^ 2 := hle_mid

/-- **Dimension-16 Cohn–Elkies Theorem**: every upper-triangular `16 × 16` real matrix `R` with
positive diagonal contains a nonzero integer combination of squared norm at most
`(17393637 / 10000000)² · (∏ u, R u u ^ 2)^(1 / 16)`. -/
theorem cohnElkies_upperTriangular_16
    (R : _root_.Matrix (Fin 16) (Fin 16) ℝ)
    (hupper : R.IsUpperTriangular)
    (hdiag : ∀ u : Fin 16, 0 < R u u) :
    ∃ z : Fin 16 → ℤ, z ≠ 0 ∧
      ∑ u : Fin 16, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 ≤
        ((17393637 / 10000000 : Rat) : ℝ) ^ 2 * (∏ u : Fin 16, R u u ^ 2) ^ ((1 : ℝ) / (16 : ℝ)) := by
  obtain ⟨z, hz_ne, hz_le⟩ :=
    cohnElkies_upperTriangular_of_intCert (d := 16) (deg := 39) (by omega)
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
  have hcast : ((17393637 / 10000000 : Rat) : ℝ) = (17393637 : ℝ) / (10000000 : ℝ) := by norm_num
  rw [hcast]
  exact mul_le_mul_of_nonneg_right ce16_const_le
    (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _)

private def ceGammaSq16 : Rat := (17393637 / 10000000 : Rat) ^ 2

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
holds across ALL dimensions `1 ≤ k ≤ 16` with `γ = 17393637 / 10000000 = 1.7393637`:
- `1 ≤ k ≤ 15`: Blichfeldt (`√γ₁₅ ≤ 1.73933 < 1.7393637`)
- `k = 16`: Cohn–Elkies degree-39 LP certificate (`√γ₁₆ ≤ 1.7393637`). -/
theorem bkzRunRel_hermiteShortVector_ce16
    {k : Nat} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {hk : 1 ≤ k} (hk16 : k ≤ 16)
    {T : Nat} (hT : 1 ≤ T)
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRel hk (by omega : 2 ≤ 16) δ hδ hδ' (bkzFromBasis basis) bOut T) :
    HermiteShortVector 17393637 10000000 basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  by_cases hk15 : k ≤ 15
  · exact bkzRunRel_hermiteShortVector_blich (n := 15) (β := 16) hk15 (by omega) hT
      17393637 10000000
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
      have hC_nn : (0 : ℝ) ≤ (17393637 : ℝ) / (10000000 : ℝ) := by norm_num
      have hsq_eq : (ceGammaSq16 : ℝ) = ((17393637 : ℝ) / (10000000 : ℝ)) ^ 2 := by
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
            ((17393637 : ℝ) / (10000000 : ℝ)) ^ 2 *
              (Hex.GramSchmidt.Int.gramDet bOut 16 le_rfl : ℝ) ^ ((1 : ℝ) / (16 : ℝ)) := by
        rw [← hsq_eq]
        apply le_of_pow_le_pow_left₀ (n := 16) (by omega)
          (mul_nonneg (by rw [hsq_eq]; positivity) (Real.rpow_nonneg hdk_nn _))
        rw [hrhs_pow]
        exact hpow_out
      exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut hC_nn hd1_le le_rfl

end HermiteSVP.Bkz.CohnElkies16
