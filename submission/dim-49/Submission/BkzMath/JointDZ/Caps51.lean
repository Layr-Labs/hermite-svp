import Submission.BkzMath.JointDZ.Harmonic51
import Submission.BkzMath.JointDZ.CapCore

open scoped BigOperators
open Finsupp MvPolynomial
open HermiteSVP.Bkz
namespace JointDZ.D51
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def capPoly0 : List Int := [36285578555209197182020172175722055188654089776860, -17262800545686484352818714200137927097601156288324191, 2592960259256257429899580853511404417900815943997494100, -126982069959200358524297187510082837153368266497435413788, 2724155974027282553595430429256981367977974993582589266338, -27614611329602868391366480046128360350838315721171554269637, 128693622569725536733234928306889701959244357156099094422678, -217349555467193320169433686173664979860435205784204431981000]
def capWitness0 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1108483957004, 63526004046069, -335811227371834, 281474976710656], [-199474434783, 3059902605278, -4270640369747], [13871052977499836000631400724970998419246968373948647637357174403995958795185822886712495647570698350886912, 3060310020721393391440241831899851170736266236563498725780392368234525070285271469303162705794436429]⟩
noncomputable def Fcap0 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly0 (t^2)
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1834836008827149271382950246334075927734375000000000 : ℝ) * G2 t + (2999179699790496670175343751907348632812500000000000 : ℝ) * G4 t + (23000511171959025156485219287057208199786324786324786 : ℝ) * G6 t + (7006391625130123212042017879649105235042735042735043 : ℝ) * G8 t + (10819112569165138559042089919301917550839964633068081 : ℝ) * G10 t + (1556238925512022669011254314823976983863837312113174 : ℝ) * G12 t + (362838735993452229277045363446364015572858731924360 : ℝ) * G14 t := by
  unfold Fcap0 capPoly0 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 1142420047 := by
  apply spherical_bound_generic u hu Fcap0 99500000000000000000000000000000000000000000000000 1142420047 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((6255001 : ℝ) / 25010001) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly0 6255001 25010001 (by decide) capWitness0
      (by decide) (by norm_num [capPoly0, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1834836008827149271382950246334075927734375000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2999179699790496670175343751907348632812500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (23000511171959025156485219287057208199786324786324786 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7006391625130123212042017879649105235042735042735043 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (10819112569165138559042089919301917550839964633068081 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1556238925512022669011254314823976983863837312113174 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (362838735993452229277045363446364015572858731924360 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap0, capPoly0, CohnElkiesCert.polyEvalR]

theorem raw0 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120024 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1142420047 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120024 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly1 : List Int := [36708763359009366926725422080814156698618234113399, -17459823477368532276747712415708460840032803876634568, 2621460760429297891178681538771659553175096840149901105, -128320133569870194458412627804106264649412363452266341666, 2751548801559457464518001690523510382358436457174616068244, -27878139100909178696958241797085819661639379403040324240791, 129854632784452758534631267477284107201179841027066943983292, -219201131012822623283971873867233284853722017519465961250375]
def capWitness1 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1109120180216, 63555522516774, -335937850403468, 281474976710656], [-198394410798, 3042982192319, -4245720253798], [858232724573991667575614548360062998786719626170655380029775913529141318330232177191412310021699263008, 187310080245687093447771405213807887378296180077532927330521192495052801272446188951066272292552]⟩
noncomputable def Fcap1 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly1 (t^2)
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1844441624035757286037551239132881164550781250000000 : ℝ) * G2 t + (3017627850616187900483894806641798753004807692307692 : ℝ) * G4 t + (23154223813272303201130822173550597622863247863247863 : ℝ) * G6 t + (7056380179715407494869497087266710069444444444444444 : ℝ) * G8 t + (10901119952193250555205830001493769341290893015030946 : ℝ) * G10 t + (1568750815112257391135319474521303050397877984084881 : ℝ) * G12 t + (365929716921057244766231461900846136911383018168335 : ℝ) * G14 t := by
  unfold Fcap1 capPoly1 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 1151746781 := by
  apply spherical_bound_generic u hu Fcap1 99500000000000000000000000000000000000000000000000 1151746781 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((1565001 : ℝ) / 6255001) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly1 1565001 6255001 (by decide) capWitness1
      (by decide) (by norm_num [capPoly1, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1844441624035757286037551239132881164550781250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3017627850616187900483894806641798753004807692307692 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (23154223813272303201130822173550597622863247863247863 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7056380179715407494869497087266710069444444444444444 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (10901119952193250555205830001493769341290893015030946 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1568750815112257391135319474521303050397877984084881 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (365929716921057244766231461900846136911383018168335 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap1, capPoly1, CohnElkiesCert.polyEvalR]

theorem raw1 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120048 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1151746781 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120048 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly2 : List Int := [37238401738035555332674924710111909177273552403917, -17689117082593770932332596144933830579584314881567586, 2652345581359727037207746020762117490912322897949511935, -129718061131098940039716605229692954244960271621844427929, 2779540609234489882893922816108696432367427483528745603704, -28144949254587261652017117905802403196476988320356112597391, 131028646946218034965809469874761791462627746106785631397240, -221077303058988903880311493182739240839430964961068077499250]
def capWitness2 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1111145735072, 63591996561241, -335973303658110, 281474976710656], [-197382966775, 3026297488024, -4222284020034], [14258124742021847035850777207258781524614664796827570426586240093364634322466798785542426773029367738925056, 3077489017182219495015309973821216260153593615214233515282310048096892250475563690729654461275971976]⟩
noncomputable def Fcap2 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly2 (t^2)
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1854213867449724602920468896627426147460937500000000 : ℝ) * G2 t + (3036484004959339822212663980630727914663461538461538 : ℝ) * G4 t + (23312104186359782997741658463437333066239316239316239 : ℝ) * G6 t + (7107675097677381072416264786679520566239316239316239 : ℝ) * G8 t + (10984864415315230591939045832707331730769230769230769 : ℝ) * G10 t + (1581456794611316884083098589478078719053934571175950 : ℝ) * G12 t + (369061758724749702953346402370182726177233963663330 : ℝ) * G14 t := by
  unfold Fcap2 capPoly2 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 1161217570 := by
  apply spherical_bound_generic u hu Fcap2 99500000000000000000000000000000000000000000000000 1161217570 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((6265009 : ℝ) / 25030009) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly2 6265009 25030009 (by decide) capWitness2
      (by decide) (by norm_num [capPoly2, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1854213867449724602920468896627426147460937500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3036484004959339822212663980630727914663461538461538 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (23312104186359782997741658463437333066239316239316239 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7107675097677381072416264786679520566239316239316239 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (10984864415315230591939045832707331730769230769230769 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1581456794611316884083098589478078719053934571175950 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (369061758724749702953346402370182726177233963663330 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap2, capPoly2, CohnElkiesCert.polyEvalR]

theorem raw2 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120072 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1161217570 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120072 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly3 : List Int := [37677093903938388551685653503170997902005648785921, -17893054624878456325134788713821198996649993159242447, 2681807179555729086936741973516799016304981184578235535, -131100092811390037496973366347402208127924961733358827766, 2807815946884577631246985628075092518371441024214933073287, -28416847533591939684986280160653931501400572395253975619476, 132226188360032387176199571336911349637799232944011885933131, -222986824419940486822094202654910697555117665461624076670625]
def capWitness3 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1111781710909, 63621543028726, -336099999844676, 281474976710656], [-196303014178, 3009390927874, -4197406410541], [53850173858047715578093235543880613716405100852818122850811983776763132861070619784620956546893341, 11496663339265131159470127575950322077203548429397216479310374250476331015648911226070959344]⟩
noncomputable def Fcap3 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly3 (t^2)
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1864125737912368549586972221732139587402343750000000 : ℝ) * G2 t + (3055512474209319267314500533617459810697115384615385 : ℝ) * G4 t + (23470618947042076665366816724467481303418803418803419 : ℝ) * G6 t + (7159218836517499075231389102772769764957264957264957 : ℝ) * G8 t + (11069419194315280188879642098694117484526967285587975 : ℝ) * G10 t + (1594357979419719836255494310832677110963748894783378 : ℝ) * G12 t + (372249473166911271260895904099715830088987764182425 : ℝ) * G14 t := by
  unfold Fcap3 capPoly3 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 1170835214 := by
  apply spherical_bound_generic u hu Fcap3 99500000000000000000000000000000000000000000000000 1170835214 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((391876 : ℝ) / 1565001) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly3 391876 1565001 (by decide) capWitness3
      (by decide) (by norm_num [capPoly3, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1864125737912368549586972221732139587402343750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3055512474209319267314500533617459810697115384615385 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (23470618947042076665366816724467481303418803418803419 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7159218836517499075231389102772769764957264957264957 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11069419194315280188879642098694117484526967285587975 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1594357979419719836255494310832677110963748894783378 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (372249473166911271260895904099715830088987764182425 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap3, capPoly3, CohnElkiesCert.polyEvalR]

theorem raw3 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120096 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1170835214 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120096 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap3 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly4 : List Int := [38134252294731812976688137710316588758655023417512, -18105167898293627019799891867394674926267769532472414, 2712303811056132432404305474683211005552432278742584960, -132511026607979577741821223031186690742637237005976605212, 2836356674039653105782360078189517246643572987079631585990, -28690344047343436455330526553616507830423560901000990577442, 133433351152327855276912837546535629142334074898034620674526, -224919630596508277195563552294079798612499130978865242535200]
def capWitness4 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1112438265932, 63650104771393, -336128700908623, 281474976710656], [-195198335118, 2992151433967, -4173484778701], [2401870710992258239975605882752681321944645635273835642858425661682929096989510846854293613706729, 507045076733419313638034748678253591773289564054153557164850935501841349090407214626544763]⟩
noncomputable def Fcap4 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly4 (t^2)
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1874220284590045366712729446589946746826171875000000 : ℝ) * G2 t + (3075023570416308267830083003410926231971153846153846 : ℝ) * G4 t + (23633887752981619654685004144652276976495726495726496 : ℝ) * G6 t + (7212246028993827983354910826071714743589743589743590 : ℝ) * G8 t + (11155934431340251444031136105484292108753315649867374 : ℝ) * G10 t + (1607473897247969862123066929986685593501326259946950 : ℝ) * G12 t + (375476058786185969373098690950919134686688913607712 : ℝ) * G14 t := by
  unfold Fcap4 capPoly4 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 1180603856 := by
  apply spherical_bound_generic u hu Fcap4 99500000000000000000000000000000000000000000000000 1180603856 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((251001 : ℝ) / 1002001) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly4 251001 1002001 (by decide) capWitness4
      (by decide) (by norm_num [capPoly4, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1874220284590045366712729446589946746826171875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3075023570416308267830083003410926231971153846153846 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (23633887752981619654685004144652276976495726495726496 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7212246028993827983354910826071714743589743589743590 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11155934431340251444031136105484292108753315649867374 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1607473897247969862123066929986685593501326259946950 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (375476058786185969373098690950919134686688913607712 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap4, capPoly4, CohnElkiesCert.polyEvalR]

theorem raw4 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120120 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1180603856 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120120 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap4 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly5 : List Int := [38588136365014319052871889022631128530447102460714, -18316071920868013319330906462062335436629955258782276, 2742757614325515067696657135051157881096266818901421380, -133938808094632623910444046812081159492284429280398830332, 2865553533499016851647731891810215701699471100367948281764, -28970998890999162301617219745781318231737520856507315592892, 134669149744268782080468056260058735758010926492399147356762, -226889875994383122945455337011641734699253510845383908989600]
def capWitness5 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1113073348642, 63679676251074, -336255470262092, 281474976710656], [-194118835216, 2975259796551, -4148649710646], [907245931728482680519020165759635522507786711210398053239589527908104950786535590619385602788946131968, 189418060153904530183172541634046474611046455463817070514392650271665419700326849100436685381218]⟩
noncomputable def Fcap5 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly5 (t^2)
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1884453262481549927542801015079021453857421875000000 : ℝ) * G2 t + (3094661021596514239298323026070227989783653846153846 : ℝ) * G4 t + (23797441398528574679333430070143479567307692307692308 : ℝ) * G6 t + (7265421532972393414148917564978966346153846153846154 : ℝ) * G8 t + (11243161437243571509891226690074809350132625994694960 : ℝ) * G10 t + (1620783336167486432271125989082532051282051282051282 : ℝ) * G12 t + (378765144647094156920445774235370029199110122358176 : ℝ) * G14 t := by
  unfold Fcap5 capPoly5 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 1190526492 := by
  apply spherical_bound_generic u hu Fcap5 99500000000000000000000000000000000000000000000000 1190526492 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((1570009 : ℝ) / 6265009) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly5 1570009 6265009 (by decide) capWitness5
      (by decide) (by norm_num [capPoly5, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1884453262481549927542801015079021453857421875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3094661021596514239298323026070227989783653846153846 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (23797441398528574679333430070143479567307692307692308 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7265421532972393414148917564978966346153846153846154 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11243161437243571509891226690074809350132625994694960 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1620783336167486432271125989082532051282051282051282 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (378765144647094156920445774235370029199110122358176 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap5, capPoly5, CohnElkiesCert.polyEvalR]

theorem raw5 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120144 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1190526492 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120144 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap5 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly6 : List Int := [39061115660402082831918124535257105499430345504978, -18535429102050734914545024443703710833964278886263134, 2774282467379186012862942611235988272368297618792997020, -135396718049410559339835034495653148276953916032059057312, 2895033850238516865681574453674738121734485967314114744073, -29253407302007021637638838472059580145564660965888043590695, 135915307613480069682605122241944704490721026835372674945205, -228884731504022535148036699364991554031117474276974446002375]
def capWitness6 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1113728816991, 63708256864395, -336284181879533, 281474976710656], [-193014820678, 2958038472537, -4124758484977], [15076455684802091726574938543505359646430752431803544619735095985816187276757569908922768122657471658065920, 3112115983731165241647064035334541935210717962635938423817874305077562407517373726002723545035099169]⟩
noncomputable def Fcap6 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly6 (t^2)
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1894876018428010411298600956797599792480468750000000 : ℝ) * G2 t + (3114797165969649190978648570867685171274038461538462 : ℝ) * G4 t + (23965902468279948354595237308078342013888888888888889 : ℝ) * G6 t + (7320131039141736025165798317672859909188034188034188 : ℝ) * G8 t + (11332424591091337138630456359485521662245800176834660 : ℝ) * G10 t + (1634317536897651618964159836503491793766578249336870 : ℝ) * G12 t + (382095314106384309856127843973501373053392658509455 : ℝ) * G14 t := by
  unfold Fcap6 capPoly6 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 1200607420 := by
  apply spherical_bound_generic u hu Fcap6 99500000000000000000000000000000000000000000000000 1200607420 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((6285049 : ℝ) / 25070049) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly6 6285049 25070049 (by decide) capWitness6
      (by decide) (by norm_num [capPoly6, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1894876018428010411298600956797599792480468750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3114797165969649190978648570867685171274038461538462 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (23965902468279948354595237308078342013888888888888889 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7320131039141736025165798317672859909188034188034188 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11332424591091337138630456359485521662245800176834660 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1634317536897651618964159836503491793766578249336870 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (382095314106384309856127843973501373053392658509455 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap6, capPoly6, CohnElkiesCert.polyEvalR]

theorem raw6 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120168 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1200607420 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120168 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap6 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly7 : List Int := [39625268931891265541928629085554589303397115028086, -18779498311370998231336279818680590984298459292372717, 2807241247425409511015028819619873171779379821952962770, -136906376818462596762826731740087053983258642080940553798, 2925565938360547847355382592365741117726627342346160925155, -29545164112289916365039686806718198997602225852799257273530, 137195486803146143327385605329113798668351843483499893274069, -230921322724689635766891672486259091284967237903225593894275]
def capWitness7 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1115735982346, 63745801258340, -336417791536431, 281474976710656], [-192026614609, 2941715372432, -4100463738973], [56952347674373756515343578867767756803628447384459798368354040867895621038756480808191913222425390, 11625994334513227990214580832372659025667817295578978554378978493786559575219303984092149068]⟩
noncomputable def Fcap7 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly7 (t^2)
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1905436910152635391568765044212341308593750000000000 : ℝ) * G2 t + (3135011770560257830836165409821730393629807692307692 : ℝ) * G4 t + (24134283323718944333621069916293152377136752136752137 : ℝ) * G6 t + (7374883229923769871457519694271250667735042735042735 : ℝ) * G8 t + (11422295253353438790554920199906056587091069849690539 : ℝ) * G10 t + (1648043271157933995259430005843401166003536693191866 : ℝ) * G12 t + (385495156276081087848832530360068044354838709677419 : ℝ) * G14 t := by
  unfold Fcap7 capPoly7 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 1210849769 := by
  apply spherical_bound_generic u hu Fcap7 99500000000000000000000000000000000000000000000000 1210849769 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((393129 : ℝ) / 1567504) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly7 393129 1567504 (by decide) capWitness7
      (by decide) (by norm_num [capPoly7, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1905436910152635391568765044212341308593750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3135011770560257830836165409821730393629807692307692 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (24134283323718944333621069916293152377136752136752137 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7374883229923769871457519694271250667735042735042735 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11422295253353438790554920199906056587091069849690539 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1648043271157933995259430005843401166003536693191866 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (385495156276081087848832530360068044354838709677419 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap7, capPoly7, CohnElkiesCert.polyEvalR]

theorem raw7 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120192 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1210849769 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120192 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap7 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly8 : List Int := [40116031257536075435493682286933220438226746777041, -19006766743646732375254074944806555905231532298171604, 2839861315673559540510435604675297375219845635107303800, -138413922377248605652797685309792778080635356949315498634, 2956035452437664158419930490306458644976289092581490338958, -29836937365776896131726331983975759470157814238042234676819, 138482577479845783581249232855955229275837446700037034663413, -232981269114382541704082755875401820436335511679644040725275]
def capWitness8 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1116391132734, 63774401607116, -336446513589231, 281474976710656], [-190922613664, 2924506886284, -4076597129223], [15508118367036726898789635601692340470911328575889738648683955415858060992877247218319325341416694795468800, 3129564833939432781540730085920516907277971564756619682426628743400970963726891221384349122989871677]⟩
noncomputable def Fcap8 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly8 (t^2)
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1916203933137353942584013566374778747558593750000000 : ℝ) * G2 t + (3155802909552212020991226801505455603966346153846154 : ℝ) * G4 t + (24308185407381602284363192370814135950854700854700855 : ℝ) * G6 t + (7431355607545858002307578029795589610042735042735043 : ℝ) * G8 t + (11514438370254689911553334810373321452254641909814324 : ℝ) * G10 t + (1662015955582067780493108916345894811007957559681698 : ℝ) * G12 t + (388933987069380161251277449752473813496477567667779 : ℝ) * G14 t := by
  unfold Fcap8 capPoly8 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 1221258157 := by
  apply spherical_bound_generic u hu Fcap8 99500000000000000000000000000000000000000000000000 1221258157 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((6295081 : ℝ) / 25090081) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly8 6295081 25090081 (by decide) capWitness8
      (by decide) (by norm_num [capPoly8, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1916203933137353942584013566374778747558593750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3155802909552212020991226801505455603966346153846154 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (24308185407381602284363192370814135950854700854700855 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7431355607545858002307578029795589610042735042735043 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11514438370254689911553334810373321452254641909814324 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1662015955582067780493108916345894811007957559681698 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (388933987069380161251277449752473813496477567667779 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap8, capPoly8, CohnElkiesCert.polyEvalR]

theorem raw8 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120216 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1221258157 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120216 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap8 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly9 : List Int := [40603759393770311383055964248028951003892100553327, -19232960486310305607480035747819861996884809911655894, 2872465077252695718085730486031433522832165502624101530, -139940408113987076286911993741968735418828078206556280570, 2987216460757228251723092088567146724943446778471823506350, -30136427030430099041894918068011336561746848350018611350026, 139800621360165310683314286898939000441933456154987164461803, -235082023259393903507941192196261498235887096774193651445200]
def capWitness9 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1117025103464, 63804026315338, -336573429444147, 281474976710656], [-189843111045, 2907635838865, -4051835502022], [157282730177223530999858537470022829178778895930422710779709003241378993950563678980980162912, 31383232594713676290967753506275522462241447494803160254121074718829709061238416569991]⟩
noncomputable def Fcap9 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly9 (t^2)
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1927127157409976462076883763074874877929687500000000 : ℝ) * G2 t + (3176748801719990017143293068959162785456730769230769 : ℝ) * G4 t + (24482565677432317493690384758843315972222222222222222 : ℝ) * G6 t + (7488036990070180235128117422772268963675213675213675 : ℝ) * G8 t + (11607406689676937460240592585529087919982316534040672 : ℝ) * G10 t + (1676202558642466347516373550860255719496021220159151 : ℝ) * G12 t + (392440941463515002240416824176747311827956989247312 : ℝ) * G14 t := by
  unfold Fcap9 capPoly9 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 1231836177 := by
  apply spherical_bound_generic u hu Fcap9 99500000000000000000000000000000000000000000000000 1231836177 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((63001 : ℝ) / 251001) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly9 63001 251001 (by decide) capWitness9
      (by decide) (by norm_num [capPoly9, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1927127157409976462076883763074874877929687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3176748801719990017143293068959162785456730769230769 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (24482565677432317493690384758843315972222222222222222 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7488036990070180235128117422772268963675213675213675 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11607406689676937460240592585529087919982316534040672 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1676202558642466347516373550860255719496021220159151 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (392440941463515002240416824176747311827956989247312 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap9, capPoly9, CohnElkiesCert.polyEvalR]

theorem raw9 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120240 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1231836177 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120240 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap9 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly10 : List Int := [41111999413160304655156445979398244137865207988695, -19468221062240447646562665911583002361424796637912918, 2906218381278485582375251937621787863222981018795783005, -141499710288480031341499636441693879399660888641699641919, 3018721035587191169254585865974589472118125374347552339521, -30438016790102205911418941033562775846317957452725172062746, 141130662264849269075471887825637735346312163978494417446767, -237210309519667214801496421054287402330171544771968656384325]
def capWitness10 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1117679222551, 63832645693767, -336602162148876, 281474976710656], [-188739508159, 2890441344610, -4027993423175], [15956728471536145729000174835081285279533909090118785887165088813056804508221125273510956613330733356154880, 3147104464885483241479237405452109742755978954167705846345826241599136075887031560354620629767413627]⟩
noncomputable def Fcap10 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly10 (t^2)
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1938255798129635195437003858387470245361328125000000 : ℝ) * G2 t + (3198228466610563023445697931142953725961538461538462 : ℝ) * G4 t + (24662186560926115156238914554954594017094017094017094 : ℝ) * G6 t + (7546362146644928675686192308735643696581196581196581 : ℝ) * G8 t + (11702576117611425960886067357556573275862068965517241 : ℝ) * G10 t + (1690635910061262976164105294764727011494252873563218 : ℝ) * G12 t + (395993857386668841535840867226062812847608453837597 : ℝ) * G14 t := by
  unfold Fcap10 capPoly10 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 1242588502 := by
  apply spherical_bound_generic u hu Fcap10 99500000000000000000000000000000000000000000000000 1242588502 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((6305121 : ℝ) / 25110121) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap10
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly10 6305121 25110121 (by decide) capWitness10
      (by decide) (by norm_num [capPoly10, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap10_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1938255798129635195437003858387470245361328125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3198228466610563023445697931142953725961538461538462 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (24662186560926115156238914554954594017094017094017094 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7546362146644928675686192308735643696581196581196581 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11702576117611425960886067357556573275862068965517241 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1690635910061262976164105294764727011494252873563218 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (395993857386668841535840867226062812847608453837597 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap10, capPoly10, CohnElkiesCert.polyEvalR]

theorem raw10 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120264 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1242588502 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120264 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap10 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly11 : List Int := [41716678392660424009701886147457019005889122261918, -19729641691422363027137168495843074294614396103845186, 2941504887501969825964237709859689063141320885385527665, -143114559698275932101562301729257269779589501155130440554, 3051352538538795368029501139633137583885607405664417179132, -30749630078756458309783887229984143419446085928809787233710, 142497373065351941835266269652278590387974485539488276163765, -239384052768770661136311312124249136885493430200222399668550]
def capWitness11 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1119689043050, 63870256560395, -336735922769521, 281474976710656], [-187748998000, 2874121586588, -4003753871062], [60292967347527519827124313091489595483443604271580135919601600756771167756288796594928508472729895, 11756675183325764485863451271122702118149873536333146500620046878330446665445032351312067105]⟩
noncomputable def Fcap11 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly11 (t^2)
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1949542238735545879535493440926074981689453125000000 : ℝ) * G2 t + (3219815700019101383916747111540574293870192307692308 : ℝ) * G4 t + (24841925546205771736736990447737212873931623931623932 : ℝ) * G6 t + (7604792061880945315600460411136985844017094017094017 : ℝ) * G8 t + (11798470818657237809121766836636894893899204244031830 : ℝ) * G10 t + (1705282308520462444656512886944542302166224580017683 : ℝ) * G12 t + (399622658242431545576918421297281991564701520207638 : ℝ) * G14 t := by
  unfold Fcap11 capPoly11 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 1253519096 := by
  apply spherical_bound_generic u hu Fcap11 99500000000000000000000000000000000000000000000000 1253519096 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((394384 : ℝ) / 1570009) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap11
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly11 394384 1570009 (by decide) capWitness11
      (by decide) (by norm_num [capPoly11, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap11_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1949542238735545879535493440926074981689453125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3219815700019101383916747111540574293870192307692308 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (24841925546205771736736990447737212873931623931623932 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7604792061880945315600460411136985844017094017094017 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11798470818657237809121766836636894893899204244031830 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1705282308520462444656512886944542302166224580017683 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (399622658242431545576918421297281991564701520207638 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap11, capPoly11, CohnElkiesCert.polyEvalR]

theorem raw11 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120288 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1253519096 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120288 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap11 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly12 : List Int := [42244554542723031711131984565116651882166081971416, -19973633814299617941020185860512835379488159921278592, 2976466623754306637267785192042557737123557870568380945, -144728623913529966950705117952673696539323874818173400643, 3083948449501620280385249129942692181934922349619233733720, -31061551297665010775601913310617794140118071004820184678945, 143872570138071112608432446557767399160960094549499516663409, -241584144306783120743117115985564846085494299221357157133350]
def capWitness12 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1120342860236, 63898895801702, -336764666006739, 281474976710656], [-186645130199, 2856935598891, -3979930332724], [16422016178108802021996290796123214270097834042935793237969671584443539684254129288902085848636375276191744, 3164735328057791792600080750710316949908313533542262404435134413423244627338496092927213133667772988]⟩
noncomputable def Fcap12 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly12 (t^2)
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1961050807770705432631075382232666015625000000000000 : ℝ) * G2 t + (3242018070410717672740037624652569110576923076923077 : ℝ) * G4 t + (25027549091446811420858925224369407719017094017094017 : ℝ) * G6 t + (7665061918877670143404577532385149572649572649572650 : ℝ) * G8 t + (11896817191892575676809044457662432305481874447391689 : ℝ) * G10 t + (1720199363893711532669505853762571839080459770114943 : ℝ) * G12 t + (403295444372619067491051175658862856878012606599926 : ℝ) * G14 t := by
  unfold Fcap12 capPoly12 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 1264632655 := by
  apply spherical_bound_generic u hu Fcap12 99500000000000000000000000000000000000000000000000 1264632655 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((6315169 : ℝ) / 25130169) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap12
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly12 6315169 25130169 (by decide) capWitness12
      (by decide) (by norm_num [capPoly12, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap12_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1961050807770705432631075382232666015625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3242018070410717672740037624652569110576923076923077 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (25027549091446811420858925224369407719017094017094017 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7665061918877670143404577532385149572649572649572650 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11896817191892575676809044457662432305481874447391689 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1720199363893711532669505853762571839080459770114943 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (403295444372619067491051175658862856878012606599926 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap12, capPoly12, CohnElkiesCert.polyEvalR]

theorem raw12 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120312 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1264632655 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120312 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap12 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly13 : List Int := [42769714726594900717051895588284209399655225149253, -20216722649634165736680512502943562317525581252581001, 3011444246252773112309316468522395061102212928895150915, -146364041228231941581352277322973911751108039084258862155, 3117318556243934841910948513245127653355491144006128916903, -31381818843928700675162710152734948123964416481275363216309, 145281343677296171237585180731539289554402171394141397570549, -243828877576786050387264257327998440310740232202446995379275]
def capWitness13 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1120975826524, 63928574226428, -336891728545020, 281474976710656], [-185565066692, 2840076454269, -3955229850078], [1016816940073287361024751280140452885538691386761444904353039440846675732132987250839451598079182184528, 193700264084418146021747611986213671198036681793904882272803663974487281389584837547227592251929]⟩
noncomputable def Fcap13 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly13 (t^2)
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1972735828595893735837307758629322052001953125000000 : ℝ) * G2 t + (3264407966929223710814347633948692908653846153846154 : ℝ) * G4 t + (25213877524307488193178278768164479834401709401709402 : ℝ) * G6 t + (7725612092280348476309042710524338942307692307692308 : ℝ) * G8 t + (11996120445337809398309200027155517793987621573828470 : ℝ) * G10 t + (1735353719190291724407388297569214190981432360742706 : ℝ) * G12 t + (407042754462946114476672092277914407211716722284019 : ℝ) * G14 t := by
  unfold Fcap13 capPoly13 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 1275933739 := by
  apply spherical_bound_generic u hu Fcap13 99500000000000000000000000000000000000000000000000 1275933739 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((1580049 : ℝ) / 6285049) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap13
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly13 1580049 6285049 (by decide) capWitness13
      (by decide) (by norm_num [capPoly13, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap13_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1972735828595893735837307758629322052001953125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3264407966929223710814347633948692908653846153846154 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (25213877524307488193178278768164479834401709401709402 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7725612092280348476309042710524338942307692307692308 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11996120445337809398309200027155517793987621573828470 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1735353719190291724407388297569214190981432360742706 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (407042754462946114476672092277914407211716722284019 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap13, capPoly13, CohnElkiesCert.polyEvalR]

theorem raw13 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120336 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1275933739 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120336 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap13 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly14 : List Int := [43316958990407260589453014723247036183575032621720, -20469560281493336649828701837639705837155424764162656, 3047658950337048351009234461222231882799882481603606535, -148035312380525945398655393410863261885033851715584172926, 3151058379463699096777081353135825815116756331821710311616, -31704587959319946042097819030483784744551237486095796105397, 146704000358229256990024596204084071752359392380422988042543, -246104480842458252613437885171977245767867074527252745100675]
def capWitness14 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1121628651240, 63957232611970, -336920482306112, 281474976710656], [-184461310276, 2822899988094, -3931424570597], [2769885483936479327266257787590140674133330316166186379875060612545520852512028675066954809636220, 521413902108564108421344520777315100769128216097453921792098774960098231042274497053946862]⟩
noncomputable def Fcap14 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly14 (t^2)
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1984644105781049347569933161139488220214843750000000 : ℝ) * G2 t + (3287371232905408900338583267652071439302884615384615 : ℝ) * G4 t + (25405820138458382441765732235378689236111111111111111 : ℝ) * G6 t + (7787929062347636263594668135683760683760683760683761 : ℝ) * G8 t + (12097810510872574201945600838496767241379310344827586 : ℝ) * G10 t + (1750779762579230871627965298086852757515473032714412 : ℝ) * G12 t + (410841598269018224755790351185924175009269558769003 : ℝ) * G14 t := by
  unfold Fcap14 capPoly14 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 1287427319 := by
  apply spherical_bound_generic u hu Fcap14 99500000000000000000000000000000000000000000000000 1287427319 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((253009 : ℝ) / 1006009) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap14
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly14 253009 1006009 (by decide) capWitness14
      (by decide) (by norm_num [capPoly14, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap14_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1984644105781049347569933161139488220214843750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3287371232905408900338583267652071439302884615384615 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (25405820138458382441765732235378689236111111111111111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7787929062347636263594668135683760683760683760683761 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12097810510872574201945600838496767241379310344827586 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1750779762579230871627965298086852757515473032714412 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (410841598269018224755790351185924175009269558769003 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap14, capPoly14, CohnElkiesCert.polyEvalR]

theorem raw14 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120360 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1287427319 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120360 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap14 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly15 : List Int := [49518495679890433415475522899603205158843693847865, -23289175751437508448619978656829591791736076944467732, 3446509390198183103754997739731927167049732296925309175, -166480402929126126003755897071900722294436393000768618468, 3524770874669188760275402028010645709964363448703669777677, -35282316204186862064527470617105132524817795235446689611019, 162449508667130132886414075305517576427693096496106518029597, -271235404501783257079702046792021847938138730533926332557775]
def capWitness15 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1130252444035, 64237120017596, -337685579647268, 281474976710656], [-173690667879, 2653945092701, -3690376395104], [527112782680034037703654641499571565115835273553367551778087691356945653494335397124914, 87844465494920171206541212004624966511568320691285087921558216007595352743790810]⟩
noncomputable def Fcap15 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly15 (t^2)
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (2116027950108273216756060719490051269531250000000000 : ℝ) * G2 t + (3539696945974366546859248326374934269831730769230769 : ℝ) * G4 t + (27509218826812416370798889388386000934829059829059829 : ℝ) * G6 t + (8470876040737784435797450888870108840811965811965812 : ℝ) * G8 t + (13214898873564149446581234244726907880194518125552608 : ℝ) * G10 t + (1920744979915367217057579708352329244031830238726790 : ℝ) * G12 t + (452794628977073973937745354199436005283648498331479 : ℝ) * G14 t := by
  unfold Fcap15 capPoly15 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 51 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 1414135662 := by
  apply spherical_bound_generic u hu Fcap15 99500000000000000000000000000000000000000000000000 1414135662 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((10201 : ℝ) / 40401) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap15
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly15 10201 40401 (by decide) capWitness15
      (by decide) (by norm_num [capPoly15, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap15_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2116027950108273216756060719490051269531250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3539696945974366546859248326374934269831730769230769 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (27509218826812416370798889388386000934829059829059829 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (8470876040737784435797450888870108840811965811965812 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (13214898873564149446581234244726907880194518125552608 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1920744979915367217057579708352329244031830238726790 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (452794628977073973937745354199436005283648498331479 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap15, capPoly15, CohnElkiesCert.polyEvalR]

theorem raw15 (N : ℕ) (u : Fin N → Fin 51 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120600 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 1414135662 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120600 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap15 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end JointDZ.D51
