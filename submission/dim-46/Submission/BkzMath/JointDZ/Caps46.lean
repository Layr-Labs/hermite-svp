import Submission.BkzMath.JointDZ.Harmonic46
import Submission.BkzMath.JointDZ.CapCore

open scoped BigOperators
open Finsupp MvPolynomial
open HermiteSVP.Bkz
namespace JointDZ.D46
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def capPoly0 : List Int := [3793166600709301948589858602727225482654066804566, -1874923961443310962118515374222323807852783046214130, 328103281555500708072568409651796764209629635623028880, -17903199582791037391076057320959383345290196198487130848, 419341154338844344281768778012212459620963050647345720192, -4551750670745601727133068537234190513239672255472659420416, 22373922286664947076479771498984629101346497595283978248192, -39247582314874836753386229691718926648885025356110528430080]
def capWitness0 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-685240093433, 50299109615037, -304234555694697, 281474976710656], [-413579216493, 6982256565193, -10352500578397], [2871348711293957104909224943103182438076819944551828485949059667669739653124599554581310543576927095488512, 3060289869042678949805609413730120962038680400622139646862371446002925458014757715889063345632767034]⟩
noncomputable def Fcap0 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly0 (t^2)
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1090191656299055011913878843188285827636718750000000 : ℝ) * G2 t + (4588639134571790333559855501702491273271276595744681 : ℝ) * G4 t + (10516346070869052846010039452792835884353741496598639 : ℝ) * G6 t + (2905033067237987418987233929060320936885392454854282 : ℝ) * G8 t + (12222895687565466014361887356589815773760327093502997 : ℝ) * G10 t + (1944973495036826176146940006871375607649723879917282 : ℝ) * G12 t + (31348325839470291964093060862820833855878903499253 : ℝ) * G14 t := by
  unfold Fcap0 capPoly0 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 211292930 := by
  apply spherical_bound_generic u hu Fcap0 99500000000000000000000000000000000000000000000000 211292930 (by norm_num)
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
    have hg1 : 0 ≤ (1090191656299055011913878843188285827636718750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4588639134571790333559855501702491273271276595744681 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10516346070869052846010039452792835884353741496598639 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2905033067237987418987233929060320936885392454854282 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12222895687565466014361887356589815773760327093502997 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1944973495036826176146940006871375607649723879917282 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (31348325839470291964093060862820833855878903499253 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap0, capPoly0, CohnElkiesCert.polyEvalR]

theorem raw0 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120024 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 211292930 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120024 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly1 : List Int := [3842919537075268432230199166174064837595642391258, -1897905064766378269938835779489176936311306891306262, 331273161545606675438423687816425342345177205450482160, -18045524996393703015184981564813586788615803396294401568, 422102076085329533328029312748570106696358105455553430528, -4576853122832637056286081485332676035615285646046223691776, 22477813324117998476219803721526642307708014220498755362816, -39401848536836524616163615079448923392383004882740261109760]
def capWitness1 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-689145871975, 50406047421048, -304438212767831, 281474976710656], [-412757237575, 6960673841609, -10316980231131], [176755876993662175095770956570034212094215265457729448153179355977468063097396370686635290536874864772, 187308855581253632570556829252583392916384105222930172726066350319227238403789433108973393433249]⟩
noncomputable def Fcap1 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly1 (t^2)
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1091419989782830649952908667425314585367838541666667 : ℝ) * G2 t + (4596157962914021869011698885166898686835106382978723 : ℝ) * G4 t + (10538005178202730387164570174422204054494138080764221 : ℝ) * G6 t + (2912198447302894637447187196091313298368992987265828 : ℝ) * G8 t + (12258284641283779649807302530575407601820334717588360 : ℝ) * G10 t + (1951535626456254258528960121282555575421658024912092 : ℝ) * G12 t + (31471543309358779829281129646522557130777684523491 : ℝ) * G14 t := by
  unfold Fcap1 capPoly1 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 212025150 := by
  apply spherical_bound_generic u hu Fcap1 99500000000000000000000000000000000000000000000000 212025150 (by norm_num)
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
    have hg1 : 0 ≤ (1091419989782830649952908667425314585367838541666667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4596157962914021869011698885166898686835106382978723 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10538005178202730387164570174422204054494138080764221 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2912198447302894637447187196091313298368992987265828 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12258284641283779649807302530575407601820334717588360 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1951535626456254258528960121282555575421658024912092 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (31471543309358779829281129646522557130777684523491 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap1, capPoly1, CohnElkiesCert.polyEvalR]

theorem raw1 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120048 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 212025150 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120048 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly2 : List Int := [3886358874433258765635410796302448479968469934571, -1919353800562740161428670058600972632068494689654616, 334472262033432116851962014396782569759175723364613560, -18193267426525015242318964362889999145509584594047719632, 425001214838398976229196751698256765783919264001737274752, -4603156344027859904922763285084893261325320764068042905088, 22585383472142445479471835499044286592773840363615542304768, -39559105008725925261811359658345650020944238020449206353920]
def capWitness2 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-692441610409, 50529584576805, -304749557239806, 281474976710656], [-411811044529, 6938214098543, -10277557275171], [2919838565513301347189200293257978979602103080436887873460187363035276117643116761573348590894625748910080, 3077469049922721537372861345431188031305582949319682010145247570944909003468180207715854219831019180]⟩
noncomputable def Fcap2 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly2 (t^2)
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1092584196877157485990513426562150319417317708333333 : ℝ) * G2 t + (4603185617080108895864839672196841409020390070921986 : ℝ) * G4 t + (10558383786571702105313310886813169416702851353307280 : ℝ) * G6 t + (2919066224956374072885523725849493166060750541351292 : ℝ) * G8 t + (12292981980958336492972344380157221459438853823343870 : ℝ) * G10 t + (1958111894020785448518300774243860530964694187590733 : ℝ) * G12 t + (31597149189527507188123777985632053465106946805147 : ℝ) * G14 t := by
  unfold Fcap2 capPoly2 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 212761180 := by
  apply spherical_bound_generic u hu Fcap2 99500000000000000000000000000000000000000000000000 212761180 (by norm_num)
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
    have hg1 : 0 ≤ (1092584196877157485990513426562150319417317708333333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4603185617080108895864839672196841409020390070921986 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10558383786571702105313310886813169416702851353307280 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2919066224956374072885523725849493166060750541351292 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12292981980958336492972344380157221459438853823343870 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1958111894020785448518300774243860530964694187590733 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (31597149189527507188123777985632053465106946805147 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap2, capPoly2, CohnElkiesCert.polyEvalR]

theorem raw2 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120072 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 212761180 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120072 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly3 : List Int := [3939401530498793017478783469100046016971364715268, -1943939410396685018097284210534557039398532712202022, 337884187554794794943086141446040825369465646344283640, -18346844143709213941643784526473527963658577166630690928, 427975247238024824733070659770209056599038863363804751104, -4629925986505869589865878696737415835145991883621956588032, 22694271411751569947324351768780504799833827056286104150016, -39717664975664703600581663747217635953928713124977570201600]
def capWitness3 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-696724326172, 50659919667274, -305067410377611, 281474976710656], [-411055499076, 6917118859603, -10239551427176], [10966581117055040238595499162367361526729843361616465118772058304218950254310841474979719773319774, 11496589269976950918573040127854262069338099771171495180467737335017181694501298581829573093]⟩
noncomputable def Fcap3 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly3 (t^2)
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1093741152063341814937302842736244201660156250000000 : ℝ) * G2 t + (4610169548064617151955922021933481202903368794326241 : ℝ) * G4 t + (10578680079489612604364297689862181574757562599507888 : ℝ) * G6 t + (2925921718270100689730996712528650644655025130619624 : ℝ) * G8 t + (12327709477460070811575632689973821724595096970944138 : ℝ) * G10 t + (1964713740134746121818826684502584654897687698122204 : ℝ) * G12 t + (31723796213764936620708492281572844509633668873185 : ℝ) * G14 t := by
  unfold Fcap3 capPoly3 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 213501058 := by
  apply spherical_bound_generic u hu Fcap3 99500000000000000000000000000000000000000000000000 213501058 (by norm_num)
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
    have hg1 : 0 ≤ (1093741152063341814937302842736244201660156250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4610169548064617151955922021933481202903368794326241 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10578680079489612604364297689862181574757562599507888 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2925921718270100689730996712528650644655025130619624 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12327709477460070811575632689973821724595096970944138 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1964713740134746121818826684502584654897687698122204 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (31723796213764936620708492281572844509633668873185 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap3, capPoly3, CohnElkiesCert.polyEvalR]

theorem raw3 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120096 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 213501058 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120096 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap3 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly4 : List Int := [3993260209553753576563467491550740374929947764751, -1968838986443717162294478906722322660673243209732456, 341331945413833768304303606361969896185261592224031560, -18501797777897576343916542496971274161960416865519630864, 430972372972304277714712716350141653990929338838205605504, -4656878592088216442378810151798205812782126520874151653120, 22803826580558576821569151352850999753222367637358022369280, -39877117308432018252931208155542073435965130275173090344960]
def capWitness4 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-701020335461, 50790543616599, -305385617394386, 281474976710656], [-410300026708, 6896077926283, -10201673769604], [486278106911008202115268555536156833205751321270318783280505247921807421645062375761505369989989, 507041833693022671902847931974534090880553293702952761510524846185185566935202573140004453]⟩
noncomputable def Fcap4 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly4 (t^2)
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1094904858662508660118975159194734361436631944444444 : ℝ) * G2 t + (4617187579500812278393365389911840993461879432624113 : ℝ) * G4 t + (10599068933915129700563184810212732034303082935301780 : ℝ) * G6 t + (2932808258494067576203563276485239485865268093052824 : ℝ) * G8 t + (12362600395746949325235478516382717277999116145856175 : ℝ) * G10 t + (1971349046711179122313191635546229732358619883119848 : ℝ) * G12 t + (31851155999734707538709786171233197089748165882311 : ℝ) * G14 t := by
  unfold Fcap4 capPoly4 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 214244818 := by
  apply spherical_bound_generic u hu Fcap4 99500000000000000000000000000000000000000000000000 214244818 (by norm_num)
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
    have hg1 : 0 ≤ (1094904858662508660118975159194734361436631944444444 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4617187579500812278393365389911840993461879432624113 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10599068933915129700563184810212732034303082935301780 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2932808258494067576203563276485239485865268093052824 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12362600395746949325235478516382717277999116145856175 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1971349046711179122313191635546229732358619883119848 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (31851155999734707538709786171233197089748165882311 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap4, capPoly4, CohnElkiesCert.polyEvalR]

theorem raw4 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120120 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 214244818 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120120 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap4 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly5 : List Int := [4045993410481695710104503234805292608317740092452, -1992972589698523778057018701527780920411203165036868, 344633997822849891305976348966591720945651813937709880, -18649213694516170488859525098714127602196618257257363184, 433819180186446096921545983942860485274631308713047052160, -4682670412354701229511789200945754709583129666326616926976, 22910277852441318539745812331144294012477056575127710105600, -40034872896628959374361737342151041996802524174747769569280]
def capWitness5 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-704967649078, 50898332635034, -305590118567941, 281474976710656], [-409479501403, 6874725136265, -10166617902978], [182708396853004903899815752944122597193487014032107167945469412326194716634025433119991915810493072688, 189416857239108095727516802655717633799439124823165148145042209174585330346622980716918156017679]⟩
noncomputable def Fcap5 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly5 (t^2)
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1096159925140431268017790797683927747938368055555556 : ℝ) * G2 t + (4624847142683193071065008217561329510195035460992908 : ℝ) * G4 t + (10621117128589920678567844942451506866044290056448111 : ℝ) * G6 t + (2940103696454991321468802286747478246617796054592050 : ℝ) * G8 t + (12398661291488254805293801481288521028644295935957683 : ℝ) * G10 t + (1978045329308520470262941775967713460333952930831104 : ℝ) * G12 t + (31977160540399641872525955410582327545313800476348 : ℝ) * G14 t := by
  unfold Fcap5 capPoly5 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 214992491 := by
  apply spherical_bound_generic u hu Fcap5 99500000000000000000000000000000000000000000000000 214992491 (by norm_num)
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
    have hg1 : 0 ≤ (1096159925140431268017790797683927747938368055555556 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4624847142683193071065008217561329510195035460992908 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10621117128589920678567844942451506866044290056448111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2940103696454991321468802286747478246617796054592050 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12398661291488254805293801481288521028644295935957683 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1978045329308520470262941775967713460333952930831104 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (31977160540399641872525955410582327545313800476348 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap5, capPoly5, CohnElkiesCert.polyEvalR]

theorem raw5 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120144 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 214992491 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120144 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap5 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly6 : List Int := [4092070518001570615417060600346545852216669667606, -2015508719197967433265328293657336744188118082401118, 347966605731197127731724793581894866768729930646674640, -18802225630113327158330164866272491332283721661252976224, 436807973265581844414957746287277350459294622368459976448, -4709691277905798436368445910613236399379206985040369214976, 23020488013637107138556899831777316418619537090615783432192, -40195686338109213224259380553618758524841476097577600040960]
def capWitness6 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-708296521679, 51022892935581, -305902716171038, 281474976710656], [-408535288634, 6852502637213, -10127719552488], [3018207327107893785361409586152150606670461392092140039521612777204457133906754714070468076415523844980736, 3112096377055556336271676843989599010283905854567646904937951415957771473276253339439914338469000233]⟩
noncomputable def Fcap6 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly6 (t^2)
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1097351238763416934792379227777322133382161458333333 : ℝ) * G2 t + (4632013638662803895005308989937423814273049645390071 : ℝ) * G4 t + (10641873860952010256114132343247513433564915327833261 : ℝ) * G6 t + (2947098136471975307241797099075667501042970379641218 : ℝ) * G8 t + (12434021494859488866369319765836633730168100961781742 : ℝ) * G10 t + (1984756298359998933614680841663742976114572685758366 : ℝ) * G12 t + (32105607488352890907639044462714551194068167245911 : ℝ) * G14 t := by
  unfold Fcap6 capPoly6 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 215744100 := by
  apply spherical_bound_generic u hu Fcap6 99500000000000000000000000000000000000000000000000 215744100 (by norm_num)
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
    have hg1 : 0 ≤ (1097351238763416934792379227777322133382161458333333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4632013638662803895005308989937423814273049645390071 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10641873860952010256114132343247513433564915327833261 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2947098136471975307241797099075667501042970379641218 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12434021494859488866369319765836633730168100961781742 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1984756298359998933614680841663742976114572685758366 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (32105607488352890907639044462714551194068167245911 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap6, capPoly6, CohnElkiesCert.polyEvalR]

theorem raw6 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120168 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 215744100 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120168 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap6 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly7 : List Int := [4148291392953382199585650122851136336738538378324, -2041327453418407031463270448013559206884478293115672, 351520636826908118886380665302061183243488504447347640, -18961279643309473737579665090824432072687512749407868208, 439874067138552242917563467329157227555392838958635532544, -4737192532795887484154629720260296643325081305526374972928, 23132054678832325592655375534537732071143373503697904771072, -40357843883138770230266826070931376346660844537411168092160]
def capWitness7 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-712627528942, 51154311816192, -306221854371261, 281474976710656], [-407780537550, 6831628882642, -10090217180552], [11336189675107028997453532421147191599699333358697143858337135669479128102056748954431160006529458, 11625921586129801297830985291873907826780932958114275977782366130950785005224430108543183084]⟩
noncomputable def Fcap7 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly7 (t^2)
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1098535581888008007606711342102951473659939236111111 : ℝ) * G2 t + (4639137034256696838931781603089461089871453900709220 : ℝ) * G4 t + (10662549868575354585393601137471278404979012881748444 : ℝ) * G6 t + (2954080816606456680993351575517729254822496374436299 : ℝ) * G8 t + (12469415370980356673943650941314151112070681343593238 : ℝ) * G10 t + (1991493801791492208865122105458502148350307605980971 : ℝ) * G12 t + (32235128015710025275628923750976511657999068404081 : ℝ) * G14 t := by
  unfold Fcap7 capPoly7 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 216499694 := by
  apply spherical_bound_generic u hu Fcap7 99500000000000000000000000000000000000000000000000 216499694 (by norm_num)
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
    have hg1 : 0 ≤ (1098535581888008007606711342102951473659939236111111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4639137034256696838931781603089461089871453900709220 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10662549868575354585393601137471278404979012881748444 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2954080816606456680993351575517729254822496374436299 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12469415370980356673943650941314151112070681343593238 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1991493801791492208865122105458502148350307605980971 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (32235128015710025275628923750976511657999068404081 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap7, capPoly7, CohnElkiesCert.polyEvalR]

theorem raw7 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120192 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 216499694 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120192 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap7 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly8 : List Int := [4202133854072015868802910017877336196755529684427, -2065745481185318317174241933403562354949155199336618, 354843327830406238681062426153111698525426883551358360, -19111537875315157838065379777627590281342734224418947248, 442819256429902898202694965896073535374554647653026512512, -4764001914194182641741917921878337423836825397614759069952, 23242168215499773843682852647633598996586246040318353440768, -40519527806169407483377083146780372582734770822413039206400]
def capWitness8 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-716556056711, 51262398794218, -306515210029983, 281474976710656], [-407012687832, 6811471245775, -10053429139006], [3068452247154595668850649197561010512900415977342675058373783161515419780849387363877130692254962545557504, 3129545388554914248591497534518911153516993132734094610874540702489081964906131290041383902042973357]⟩
noncomputable def Fcap8 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly8 (t^2)
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1099771823249122033101027934915489620632595486111111 : ℝ) * G2 t + (4646571148504321533585535296311615206671099290780142 : ℝ) * G4 t + (10683957729102821392758673533877064788681430018816037 : ℝ) * G6 t + (2961250231007153017457388774367792329697836581441087 : ℝ) * G8 t + (12505452824163793758657702326590009749383494867236337 : ℝ) * G10 t + (1998288159568062270572130617351316279221443695904697 : ℝ) * G12 t + (32364270245707904203596670124098432572406370338990 : ℝ) * G14 t := by
  unfold Fcap8 capPoly8 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 217259307 := by
  apply spherical_bound_generic u hu Fcap8 99500000000000000000000000000000000000000000000000 217259307 (by norm_num)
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
    have hg1 : 0 ≤ (1099771823249122033101027934915489620632595486111111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4646571148504321533585535296311615206671099290780142 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10683957729102821392758673533877064788681430018816037 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2961250231007153017457388774367792329697836581441087 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12505452824163793758657702326590009749383494867236337 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1998288159568062270572130617351316279221443695904697 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (32364270245707904203596670124098432572406370338990 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap8, capPoly8, CohnElkiesCert.polyEvalR]

theorem raw8 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120216 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 217259307 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120216 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap8 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly9 : List Int := [4248178399805369003751085030487486164491210342447, -2087981596848223591576766576353438255009534807076440, 358089533568913398989686964102283881279090477916061560, -19259394746143520460726571433316774420870420893323945872, 445699089674297024025787910748121403054238661806700869888, -4790202448696388433548439084744591068906592407293957142784, 23350569881194055942913882823020113550853937608482980405248, -40680448422969686125115159771501549269936516656286706483200]
def capWitness9 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-719541574731, 51364383866200, -306714313964754, 281474976710656], [-406005483595, 6789058296466, -10017571636500], [30949484949509322157464070923956448994247926756968467342511833644752119031646792633113514540, 31383039049256656182669910999673497122994620469762251254822398430270898235794702338879]⟩
noncomputable def Fcap9 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly9 (t^2)
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1101068811831523311815948949919806586371527777777778 : ℝ) * G2 t + (4654457103750212918900957344271612505540780141843972 : ℝ) * G4 t + (10706590481277369272801202809108392359603415834418874 : ℝ) * G6 t + (2968725465658862231601266678892855901225738522359298 : ℝ) * G8 t + (12542348120564569975453765251333371566209783793083673 : ℝ) * G10 t + (2005131370784876535162212631000312609989800817958657 : ℝ) * G12 t + (32492802798089653623763146318096072195349718271245 : ℝ) * G14 t := by
  unfold Fcap9 capPoly9 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 218022968 := by
  apply spherical_bound_generic u hu Fcap9 99500000000000000000000000000000000000000000000000 218022968 (by norm_num)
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
    have hg1 : 0 ≤ (1101068811831523311815948949919806586371527777777778 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4654457103750212918900957344271612505540780141843972 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10706590481277369272801202809108392359603415834418874 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2968725465658862231601266678892855901225738522359298 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12542348120564569975453765251333371566209783793083673 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2005131370784876535162212631000312609989800817958657 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (32492802798089653623763146318096072195349718271245 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap9, capPoly9, CohnElkiesCert.polyEvalR]

theorem raw9 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120240 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 218022968 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120240 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap9 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly10 : List Int := [4306816402372735238949592390257369668986560125727, -2114733309383894786789606403061633800630263786268990, 361750809715058331687302438082699120635941629710127520, -19422590925001473131131331276616225505578639154955721312, 448835082384515793711403850565420816428158028196781991040, -4818261685555626636669573339501343861933625950961323218432, 23464189077215989804280069659196124377899511414219891523584, -40845374822646567308533569639339885911755167391246599127040]
def capWitness10 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-723906622784, 51496555343570, -307034358103482, 281474976710656], [-405251509426, 6768344722530, -9980433571945], [3120440160475418438347318409061040780662963590701328395606797629832345539893634988713345547884915159105536, 3147085186308198046191793051709640509289070124653359183072919784526920362954637130362142324678621181]⟩
noncomputable def Fcap10 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly10 (t^2)
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1102274505386286212645548706253369649251302083333333 : ℝ) * G2 t + (4661689887887771209992521198083322944370567375886525 : ℝ) * G4 t + (10727564250527997214747745129078268607975104935591258 : ℝ) * G6 t + (2975807584479080700468415026277576633490275542841250 : ℝ) * G8 t + (12578260716340811795683156020022922858424783000313734 : ℝ) * G10 t + (2011973902224296778376633954715969085345900704721873 : ℝ) * G12 t + (32624534900085706657102511042431015945575480644764 : ℝ) * G14 t := by
  unfold Fcap10 capPoly10 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 218790707 := by
  apply spherical_bound_generic u hu Fcap10 99500000000000000000000000000000000000000000000000 218790707 (by norm_num)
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
    have hg1 : 0 ≤ (1102274505386286212645548706253369649251302083333333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4661689887887771209992521198083322944370567375886525 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10727564250527997214747745129078268607975104935591258 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2975807584479080700468415026277576633490275542841250 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12578260716340811795683156020022922858424783000313734 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2011973902224296778376633954715969085345900704721873 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (32624534900085706657102511042431015945575480644764 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap10, capPoly10, CohnElkiesCert.polyEvalR]

theorem raw10 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120264 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 218790707 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120264 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap10 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly11 : List Int := [4366358511059426325848995854129842380021617214715, -2141828066521803931699912925986529318818859690761468, 365450788747599400280193321456355456417232742787900960, -19587263439570713468330379359271761586456509963539276896, 451995715985053100608676965412873932771570459196441076864, -4846515603957952289398293768834944233561919770972336605184, 23578517508156018512208382088635210399878996299795986210816, -41011250093232297242163476066051653957589007980945737236480]
def capWitness11 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-728285626896, 51629020744973, -307354759311110, 281474976710656], [-404497631393, 6747683932689, -9943419722771], [11720332599018155499043075067639656310009029436381549734684831149452293123995153759916307033911533, 11756603715124654400495729380557998277515177738030567142229202216353339698882856569834603789]⟩
noncomputable def Fcap11 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly11 (t^2)
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1103487528425257424815855402913358476426866319444444 : ℝ) * G2 t + (4668959516860436935453338825956304022606382978723404 : ℝ) * G4 t + (10748637597416618895252045302750629839701838182081343 : ℝ) * G6 t + (2982922952139143376644346790134493513717543755090689 : ℝ) * G8 t + (12614347627465826624987564376977707984036649585566864 : ℝ) * G10 t + (2018852029398303881388129334054978876335761120987938 : ℝ) * G12 t + (32757024896267229336149863897593378523488529416993 : ℝ) * G14 t := by
  unfold Fcap11 capPoly11 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 219562578 := by
  apply spherical_bound_generic u hu Fcap11 99500000000000000000000000000000000000000000000000 219562578 (by norm_num)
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
    have hg1 : 0 ≤ (1103487528425257424815855402913358476426866319444444 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4668959516860436935453338825956304022606382978723404 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10748637597416618895252045302750629839701838182081343 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2982922952139143376644346790134493513717543755090689 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12614347627465826624987564376977707984036649585566864 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2018852029398303881388129334054978876335761120987938 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (32757024896267229336149863897593378523488529416993 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap11, capPoly11, CohnElkiesCert.polyEvalR]

theorem raw11 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120288 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 219562578 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120288 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap11 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly12 : List Int := [4416609867534290321749500338893404396365735657352, -2166074477296432998022931507476617873811533923023758, 368992668305698383336326011907619775385644971927862080, -19748525270601568805093175281594701104099439433498424960, 455124847404288977436347760373416095082204531329830066176, -4874659855699160777580172789029670901934269873091501896192, 23692861453548273732406955348360195282800873453539627032576, -41177636819009266652490213725133119162149988915820192153600]
def capWitness12 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-731664158204, 51755112379438, -307669282201420, 281474976710656], [-403556593979, 6725806100141, -9905292466149], [3172192561691198961322163931512943574438758654974731039398668177899253943389377330584654217390994297159680, 3164716240865472179481594650596345414394354378831882530738144167677327567548279447394979394717081590]⟩
noncomputable def Fcap12 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly12 (t^2)
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1104721959554600769277183442480034298366970486111111 : ℝ) * G2 t + (4676346198747209884252742672642917497783687943262411 : ℝ) * G4 t + (10769991508828757665345043845486582265885077435229411 : ℝ) * G6 t + (2990116767222440484089355662754906927309931064624431 : ℝ) * G8 t + (12650748896240536865923063822170528187188163101450938 : ℝ) * G10 t + (2025774244275036289496353539408537401311387662250769 : ℝ) * G12 t + (32889923408414363152949743457559307467273358102635 : ℝ) * G14 t := by
  unfold Fcap12 capPoly12 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 220338614 := by
  apply spherical_bound_generic u hu Fcap12 99500000000000000000000000000000000000000000000000 220338614 (by norm_num)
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
    have hg1 : 0 ≤ (1104721959554600769277183442480034298366970486111111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4676346198747209884252742672642917497783687943262411 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10769991508828757665345043845486582265885077435229411 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2990116767222440484089355662754906927309931064624431 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12650748896240536865923063822170528187188163101450938 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2025774244275036289496353539408537401311387662250769 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (32889923408414363152949743457559307467273358102635 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap12, capPoly12, CohnElkiesCert.polyEvalR]

theorem raw12 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120312 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 220338614 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120312 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap12 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly13 : List Int := [4472192255910288638139584916496884445315047918259, -2190808277715809533734071641537673873285708352974964, 372291692245549873817559035680348274085617259432847800, -19896007195578873110484802194080157866565248931235010640, 458002139225450758720047469306155003360764534426200947072, -4900990767941816573318568233670108158203381502614565961216, 23802488407353006936283291849281424134797206648440309243904, -41341297244197948236235556608636538489271485954280518041600]
def capWitness13 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-735270175424, 51840739574691, -307849169432515, 281474976710656], [-402726380555, 6705538014368, -9871697814407], [195307646665371209898965204076257745186670539026521932002008058856208272809134862573276044880428004244, 193699102959958799742741289597385854480449107150468819190086852823270977258589282876402265109615]⟩
noncomputable def Fcap13 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly13 (t^2)
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1106079023231928001930807820624775356716579861111111 : ℝ) * G2 t + (4684584244247767430274410450712163397606382978723404 : ℝ) * G4 t + (10793511780188253796692435623060726950354609929078014 : ℝ) * G6 t + (2997844966545870576950748621769740697697518723801577 : ℝ) * G8 t + (12688713586545765806708839321557607386591730228823766 : ℝ) * G10 t + (2032776083269084095909988131204408700453284485211186 : ℝ) * G12 t + (33020644335239366309337814688396927647082694417185 : ℝ) * G14 t := by
  unfold Fcap13 capPoly13 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 221118828 := by
  apply spherical_bound_generic u hu Fcap13 99500000000000000000000000000000000000000000000000 221118828 (by norm_num)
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
    have hg1 : 0 ≤ (1106079023231928001930807820624775356716579861111111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4684584244247767430274410450712163397606382978723404 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10793511780188253796692435623060726950354609929078014 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2997844966545870576950748621769740697697518723801577 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12688713586545765806708839321557607386591730228823766 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2032776083269084095909988131204408700453284485211186 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (33020644335239366309337814688396927647082694417185 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap13, capPoly13, CohnElkiesCert.polyEvalR]

theorem raw13 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120336 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 221118828 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120336 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap13 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly14 : List Int := [4523828420618621338721519303919490453277026026652, -2215620705232153472098797852631964794305001424429468, 375902868666591596207006193924423642825598831728114840, -20060009900832563090731062529949118065928435647756331888, 461178154404201539375700245997428239820511441069976974336, -4929513029206038352902132819311248343069400423864404133888, 23918234843527209903558342861467236151082518127720470282240, -41509590114181268888421772851773485634332049848963835494400]
def capWitness14 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-738663026816, 51967270374472, -308164231345197, 281474976710656], [-401786696325, 6683772302962, -9833813358291], [528618245580316323839692749806058010961838925154118124832186624356656871094498025209964676713639, 521410798737044776450378078675937700181808217617735391471000016564774437690003691888903103]⟩
noncomputable def Fcap14 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly14 (t^2)
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1107328412130631502602934940821594662136501736111111 : ℝ) * G2 t + (4692048365403023913357380434130945949689716312056738 : ℝ) * G4 t + (10815076471899916403203715220738602954479664206107975 : ℝ) * G6 t + (3005108923796246998580587652212369877028825714683036 : ℝ) * G8 t + (12725478328432055603434822688358763818654720017272264 : ℝ) * G10 t + (2039771316063831208082627197933569252670959993792780 : ℝ) * G12 t + (33155065347019683143729460471242593539208100856040 : ℝ) * G14 t := by
  unfold Fcap14 capPoly14 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 221903282 := by
  apply spherical_bound_generic u hu Fcap14 99500000000000000000000000000000000000000000000000 221903282 (by norm_num)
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
    have hg1 : 0 ≤ (1107328412130631502602934940821594662136501736111111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4692048365403023913357380434130945949689716312056738 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10815076471899916403203715220738602954479664206107975 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3005108923796246998580587652212369877028825714683036 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12725478328432055603434822688358763818654720017272264 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2039771316063831208082627197933569252670959993792780 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (33155065347019683143729460471242593539208100856040 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap14, capPoly14, CohnElkiesCert.polyEvalR]

theorem raw14 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120360 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 221903282 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120360 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap14 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly15 : List Int := [4586741179838328164239338025676614730321471701952, -2244019327861938582613813713419151635913403022885322, 379753343576949767513444023234882420134061780388249400, -20230486679925974723723884905870768785709470671572306288, 464436483374954883624489148297153883421567828466697639040, -4958544877544730307688057039758211383182020510458517303040, 24035419226974664521607622444979033962532451830767673663488, -41679313334905630450608510604760261418969610564615588331520]
def capWitness15 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-743087083071, 52100775930231, -308485893234213, 281474976710656], [-401033942175, 6663324128841, -9797283487014], [12118607981731331155801175925955337093555118589996899048537449923028087676736051387170781785790730, 11888648714882378186363918652671923645012460432105384345666689716399015529196823172619202970]⟩
noncomputable def Fcap15 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly15 (t^2)
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1108571454963638037346148242553075154622395833333333 : ℝ) * G2 t + (4699470864742348657537859382358848625886524822695035 : ℝ) * G4 t + (10836564219875880856083657224265620476914169923288464 : ℝ) * G6 t + (3012362350390443881902170472092316536543695492381350 : ℝ) * G8 t + (12762284656924314797201070041092259866612241042543071 : ℝ) * G10 t + (2046795166042962168806774328057196383169887786507618 : ℝ) * G12 t + (33290628826652800282112783515557476274261033760557 : ℝ) * G14 t := by
  unfold Fcap15 capPoly15 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((629 : ℝ) / 1254)) : N ≤ 222692015 := by
  apply spherical_bound_generic u hu Fcap15 99500000000000000000000000000000000000000000000000 222692015 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((395641 : ℝ) / 1572516) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap15
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly15 395641 1572516 (by decide) capWitness15
      (by decide) (by norm_num [capPoly15, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap15_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1108571454963638037346148242553075154622395833333333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4699470864742348657537859382358848625886524822695035 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10836564219875880856083657224265620476914169923288464 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3012362350390443881902170472092316536543695492381350 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12762284656924314797201070041092259866612241042543071 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2046795166042962168806774328057196383169887786507618 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (33290628826652800282112783515557476274261033760557 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap15, capPoly15, CohnElkiesCert.polyEvalR]

theorem raw15 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120384 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 222692015 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120384 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap15 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly16 : List Int := [4633986516192621769851789733395492426958091989079, -2266321574938733988735965576915454787267144692033978, 382949089617589726044878948410161710468880869341150040, -20376835240724204073483341778041566329541599225411495408, 467323098939853982783604377190002910670067853886179191808, -4985111022110639516326768902232764474295285525310798257152, 24146400864237135990774001748572121419014195859134144315392, -41845379038461178201791696557062400414256570101822993530880]
def capWitness16 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-745692240957, 52180159021950, -308660034350920, 281474976710656], [-400019231386, 6641947580770, -9762776239005], [3281647198746351010116523629028735370214463227377331462488589081421343171761253121790358254781905253629952, 3200253789238010369882774693433149389729291188361357371504230472121953433873182524604384051112814175]⟩
noncomputable def Fcap16 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly16 (t^2)
lemma Fcap16_expand (t : ℝ) : Fcap16 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1109965382278407004277040768000814649793836805555556 : ℝ) * G2 t + (4707911670359241873593934884308077764849290780141844 : ℝ) * G4 t + (10860602875444550446778824850798239841149225647705891 : ℝ) * G6 t + (3020247438914701172366605402827132626100085424240618 : ℝ) * G8 t + (12800958994330017249198591261261128297163907714832220 : ℝ) * G10 t + (2053917322263615094758282027747369521875390059677022 : ℝ) * G12 t + (33423270927866947210697510034847747828099384724908 : ℝ) * G14 t := by
  unfold Fcap16 capPoly16 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap16 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2517 : ℝ) / 5017)) : N ≤ 223485048 := by
  apply spherical_bound_generic u hu Fcap16 99500000000000000000000000000000000000000000000000 223485048 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((6335289 : ℝ) / 25170289) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap16
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly16 6335289 25170289 (by decide) capWitness16
      (by decide) (by norm_num [capPoly16, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap16_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1109965382278407004277040768000814649793836805555556 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4707911670359241873593934884308077764849290780141844 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10860602875444550446778824850798239841149225647705891 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3020247438914701172366605402827132626100085424240618 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12800958994330017249198591261261128297163907714832220 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2053917322263615094758282027747369521875390059677022 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (33423270927866947210697510034847747828099384724908 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap16, capPoly16, CohnElkiesCert.polyEvalR]

theorem raw16 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120408 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 223485048 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120408 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap16 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly17 : List Int := [4698611960032017127620732430240185720082038714806, -2295377167069936344909703358461643999059798172682694, 386874895370945896015753015990819882684316727811232800, -20550216942410587264660532263325267044266205288350019584, 470630461251488644328256676076782394802033302492595716736, -5014535118313178232317412605122655032982366180641826602752, 24265033392406178562249345814374965759578849675333750620160, -42017064354887664825698118908941026458827384264220429516800]
def capWitness17 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-750137487401, 52314132374678, -308982250522636, 281474976710656], [-399267146007, 6621602842317, -9726477108068], [201950890131230370973702793406663643148230536819977618555696623680392156056340630630265070823657104256, 195873772988344878555051049477025979469417300304686451867484928256982798973868095297044150902390]⟩
noncomputable def Fcap17 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly17 (t^2)
lemma Fcap17_expand (t : ℝ) : Fcap17 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1111223877859437784031292216645346747504340277777778 : ℝ) * G2 t + (4715413625667004595041697752391192929964539007092199 : ℝ) * G4 t + (10882306623949943211984834548170581397452598060500796 : ℝ) * G6 t + (3027572671720446103979052705759276228221785167967896 : ℝ) * G8 t + (12838137518783310924811715327753441802252816020025031 : ℝ) * G10 t + (2061016028887605810869920623558536220590203162758480 : ℝ) * G12 t + (33560401597420324201192353633950076188574410656880 : ℝ) * G14 t := by
  unfold Fcap17 capPoly17 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap17 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1259 : ℝ) / 2509)) : N ≤ 224282425 := by
  apply spherical_bound_generic u hu Fcap17 99500000000000000000000000000000000000000000000000 224282425 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((1585081 : ℝ) / 6295081) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap17
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly17 1585081 6295081 (by decide) capWitness17
      (by decide) (by norm_num [capPoly17, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap17_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1111223877859437784031292216645346747504340277777778 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4715413625667004595041697752391192929964539007092199 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10882306623949943211984834548170581397452598060500796 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3027572671720446103979052705759276228221785167967896 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12838137518783310924811715327753441802252816020025031 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2061016028887605810869920623558536220590203162758480 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (33560401597420324201192353633950076188574410656880 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap17, capPoly17, CohnElkiesCert.polyEvalR]

theorem raw17 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120432 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 224282425 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120432 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap17 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly18 : List Int := [4753212640825570562966247464272193421952435226996, -2321398944845778458517562916264021640637573872506842, 390633907100897607664209514391726069171409187816918400, -20720035148532608558518659344604355930290728558746660224, 473905295534807885582774139383744660787681296186865437184, -5043848690397194951921727421180128752466567983233049953792, 24383696641403039505655602687735704055756554349010661752832, -42189299897409063282186170967362203179566741019550276648960]
def capWitness18 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-753562053860, 52441656666148, -309298551530620, 281474976710656], [-398329932976, 6600061956095, -9689088477324], [3336226639137624654816536502025879196850194264274951781877387466737507923893076806460197774280055468818432, 3218161201301042252635691109345510598587362016283650594440144517223011040042520580310047118354425190]⟩
noncomputable def Fcap18 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly18 (t^2)
lemma Fcap18_expand (t : ℝ) : Fcap18 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1112504371821923617365731236835320790608723958333333 : ℝ) * G2 t + (4723036626122286295557909823478536402925531914893617 : ℝ) * G4 t + (10904301159845077106344974201449196699956578376031264 : ℝ) * G6 t + (3034979532300795912257128833983172169577050678427399 : ℝ) * G8 t + (12875644708541279647370973809943738635558599192386710 : ℝ) * G10 t + (2068161212737238883670822640514957488414876187327601 : ℝ) * G12 t + (33697971750526351470187408055776558547524737884336 : ℝ) * G14 t := by
  unfold Fcap18 capPoly18 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap18 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2519 : ℝ) / 5019)) : N ≤ 225084205 := by
  apply spherical_bound_generic u hu Fcap18 99500000000000000000000000000000000000000000000000 225084205 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((6345361 : ℝ) / 25190361) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap18
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly18 6345361 25190361 (by decide) capWitness18
      (by decide) (by norm_num [capPoly18, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap18_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1112504371821923617365731236835320790608723958333333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4723036626122286295557909823478536402925531914893617 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10904301159845077106344974201449196699956578376031264 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3034979532300795912257128833983172169577050678427399 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12875644708541279647370973809943738635558599192386710 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2068161212737238883670822640514957488414876187327601 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (33697971750526351470187408055776558547524737884336 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap18, capPoly18, CohnElkiesCert.polyEvalR]

theorem raw18 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120456 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 225084205 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120456 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap18 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly19 : List Int := [4813553273678211502857956912422804249460779266341, -2347934293673967299302431341175411783868075764383998, 394137076001984038906123540913491223397147952548469120, -20875452685617722303417762760477102401526014280709663968, 476918716551786223122190483816082767489721067492638226048, -5071290697751255095266458399073832241595321811033147777024, 24497515397545174492045201735535854773780035371920531472384, -42358753843195308925493304719043695147141237276249310658560]
def capWitness19 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-757218895317, 52528224779689, -309479464728708, 281474976710656], [-397502770406, 6580087980261, -9656106733962], [2054121696972419515388710961148722032978007529684284630649765977543618660492907670263612, 1969695884465321276505022984531917290342185241668422773824115114358376634476079456]⟩
noncomputable def Fcap19 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly19 (t^2)
lemma Fcap19_expand (t : ℝ) : Fcap19 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1113907833463392004584117482105890909830729166666667 : ℝ) * G2 t + (4731522528641816544022860256492668855274822695035461 : ℝ) * G4 t + (10928503508543651478217054955916874728614850195397308 : ℝ) * G6 t + (3042933484820812694302242182126064078113514909509903 : ℝ) * G8 t + (12914762067964439764417546632293272588039631749930000 : ℝ) * G10 t + (2075389796619774406940335072771079527756506054850684 : ℝ) * G12 t + (33833320151471748734338853129041343766055514728446 : ℝ) * G14 t := by
  unfold Fcap19 capPoly19 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap19 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 225890393 := by
  apply spherical_bound_generic u hu Fcap19 99500000000000000000000000000000000000000000000000 225890393 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((15876 : ℝ) / 63001) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap19
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly19 15876 63001 (by decide) capWitness19
      (by decide) (by norm_num [capPoly19, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap19_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1113907833463392004584117482105890909830729166666667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4731522528641816544022860256492668855274822695035461 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10928503508543651478217054955916874728614850195397308 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3042933484820812694302242182126064078113514909509903 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12914762067964439764417546632293272588039631749930000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2075389796619774406940335072771079527756506054850684 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (33833320151471748734338853129041343766055514728446 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap19, capPoly19, CohnElkiesCert.polyEvalR]

theorem raw19 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120480 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 225890393 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120480 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap19 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly20 : List Int := [4869662267417010574573112561248259723355285739424, -2374566057967360824170310214751581586062723652889438, 397970108385944478620732761649912543295831506344011120, -21048182077687593476858380869949379329686194239368559680, 480243158833482960587441748256183561129664314752965705856, -5101003342846618608557636009694238784909471828199860684288, 24617657869547683656541470197916687011173291814560498327552, -42532999913785377550087269055818993489343591817762267709440]
def capWitness20 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-760658448661, 52656194704753, -309796308885784, 281474976710656], [-396566903111, 6558656394595, -9618954368308], [3393435034158699145449258956935397309582571892159417221616592518698425781652837388992508691442952343486464, 3236161596130969999649608063552851055241512639065442727810012417305293154818750513211264120836528369]⟩
noncomputable def Fcap20 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly20 (t^2)
lemma Fcap20_expand (t : ℝ) : Fcap20 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1115204325189622775522164172596401638454861111111111 : ℝ) * G2 t + (4739228042195362644930574910860535100842198581560284 : ℝ) * G4 t + (10950721946243583058237701650120653314517296280214213 : ℝ) * G6 t + (3050414635206288321073114425568543020044897391580746 : ℝ) * G8 t + (12952653263412111276326015861012459981985568213636318 : ℝ) * G10 t + (2082612001777508535320004783326417680681264878492545 : ℝ) * G12 t + (33972496179011019403714174808057347894259227069729 : ℝ) * G14 t := by
  unfold Fcap20 capPoly20 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap20 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2521 : ℝ) / 5021)) : N ≤ 226701054 := by
  apply spherical_bound_generic u hu Fcap20 99500000000000000000000000000000000000000000000000 226701054 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((6355441 : ℝ) / 25210441) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap20
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly20 6355441 25210441 (by decide) capWitness20
      (by decide) (by norm_num [capPoly20, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap20_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1115204325189622775522164172596401638454861111111111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4739228042195362644930574910860535100842198581560284 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10950721946243583058237701650120653314517296280214213 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3050414635206288321073114425568543020044897391580746 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12952653263412111276326015861012459981985568213636318 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2082612001777508535320004783326417680681264878492545 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (33972496179011019403714174808057347894259227069729 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap20, capPoly20, CohnElkiesCert.polyEvalR]

theorem raw20 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120504 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 226701054 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120504 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap20 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly21 : List Int := [4931651878519620091362795121841055551793215835945, -2401720408204928009692621541051042121222370544225438, 401542971748539309157257556826060054606420733900484320, -21206304787928400621282362135733089302878708160992933408, 483303033805949795858045353270206326736149888973780473472, -5128825547042673135893936250166676994278029832652039705600, 24732916503902565235567134144466099877096492776719047581696, -42704452108037967471129671663435317854384388644567672832000]
def capWitness21 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-764331702739, 52743056295645, -309977537632665, 281474976710656], [-395740801425, 6538777768947, -9586168456971], [208936380516966814517888029916208633129304598782136403845225825878886423743287066510325730204666678560, 198071093973943151583302438008419890611573323557586975726545626237405076140194527846350107737432]⟩
noncomputable def Fcap21 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly21 (t^2)
lemma Fcap21_expand (t : ℝ) : Fcap21 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1116624013795252873630185301105181376139322916666667 : ℝ) * G2 t + (4747801005038643728096223046593632258421985815602837 : ℝ) * G4 t + (10975163840283907977962549109934449178607613258069185 : ℝ) * G6 t + (3058447634669710776233572683007156763414585692433002 : ℝ) * G8 t + (12992172374117493215641941734730323281460315960988972 : ℝ) * G10 t + (2089919194378491867924364678880383948039271911092819 : ℝ) * G12 t + (34109440646270224766509414041601413819417207465575 : ℝ) * G14 t := by
  unfold Fcap21 capPoly21 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap21 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1261 : ℝ) / 2511)) : N ≤ 227516234 := by
  apply spherical_bound_generic u hu Fcap21 99500000000000000000000000000000000000000000000000 227516234 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((1590121 : ℝ) / 6305121) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap21
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly21 1590121 6305121 (by decide) capWitness21
      (by decide) (by norm_num [capPoly21, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap21_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1116624013795252873630185301105181376139322916666667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4747801005038643728096223046593632258421985815602837 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10975163840283907977962549109934449178607613258069185 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3058447634669710776233572683007156763414585692433002 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12992172374117493215641941734730323281460315960988972 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2089919194378491867924364678880383948039271911092819 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (34109440646270224766509414041601413819417207465575 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap21, capPoly21, CohnElkiesCert.polyEvalR]

theorem raw21 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120528 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 227516234 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120528 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap21 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly22 : List Int := [4989312068696445647608974406431811056192290267204, -2428977326818366190430629190730464509805775631058664, 405451648576230037369426033268853285186092649995144040, -21382003951505173563603851923584193044492617981506774512, 486678023633597806564871543243147689044558641982462542592, -5158944554633594906236704431443762190798269909075129670400, 24854564848387692602143562690346902986088263613671134371840, -42880745068937595255002910226187709337575170362679279206400]
def capWitness22 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-767786444131, 52871473792477, -310294926110302, 281474976710656], [-394806272370, 6517454529995, -9549250222247], [3451684836513171862818516129976127023976014042958018154595769878310732136781929222709838503145168741498880, 3254255444552713196863596154830569044515345764468706653965676723861991760958600576729935182110212596]⟩
noncomputable def Fcap22 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly22 (t^2)
lemma Fcap22_expand (t : ℝ) : Fcap22 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1117936865306206249846986287997828589545355902777778 : ℝ) * G2 t + (4755590806175934618127578539205781111480496453900709 : ℝ) * G4 t + (10997610780907546332218416141935705465696917064698220 : ℝ) * G6 t + (3066004530392875960215313096371083894550728092655502 : ℝ) * G8 t + (13030454774550825569672450038231119424887578475790155 : ℝ) * G10 t + (2097219820880566978538451782070214677601269331498155 : ℝ) * G12 t + (34250251591952144839211689064451870460622711760865 : ℝ) * G14 t := by
  unfold Fcap22 capPoly22 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap22 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2523 : ℝ) / 5023)) : N ≤ 228335937 := by
  apply spherical_bound_generic u hu Fcap22 99500000000000000000000000000000000000000000000000 228335937 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((6365529 : ℝ) / 25230529) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap22
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly22 6365529 25230529 (by decide) capWitness22
      (by decide) (by norm_num [capPoly22, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap22_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1117936865306206249846986287997828589545355902777778 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4755590806175934618127578539205781111480496453900709 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10997610780907546332218416141935705465696917064698220 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3066004530392875960215313096371083894550728092655502 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (13030454774550825569672450038231119424887578475790155 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2097219820880566978538451782070214677601269331498155 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (34250251591952144839211689064451870460622711760865 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap22, capPoly22, CohnElkiesCert.polyEvalR]

theorem raw22 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120552 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 228335937 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120552 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap22 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly23 : List Int := [5059467090242034345505471857338610294142095144916, -2460144118878467853528424307652388029228057625654358, 409618593249006974651719686889346629345076152965472400, -21564634836680599727307088372656209495936809932832478784, 490140647455671551526663849116064293198104951376500722816, -5189604310525095098772758690971634697530895981541299947520, 24977738920367027309522217103790955415317049087166577737728, -43058562658406292154222305563185362040186777662743908679680]
def capWitness23 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-772300252337, 53006975544532, -310618969846625, 281474976710656], [-394055929640, 6497417205933, -9513645829489], [12965100562654215904099579854267714611763035596707644964282139797565527137359586015053457405715070, 12156879733380675470329438988312902375926795749263894445676725005891506843953761924892187257]⟩
noncomputable def Fcap23 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly23 (t^2)
lemma Fcap23_expand (t : ℝ) : Fcap23 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1119244097296629863396649145417743259006076388888889 : ℝ) * G2 t + (4763340847505259010544482697831823470744680851063830 : ℝ) * G4 t + (11019985531976851309142938863180328647416413373860182 : ℝ) * G6 t + (3073552418543281138392046262972720116415360470429306 : ℝ) * G8 t + (13068788123791781656185414073516550337517584311926296 : ℝ) * G10 t + (2104551425925259870652095816121510828337758226534291 : ℝ) * G12 t + (34392280308267269745679611559042894979200664186738 : ℝ) * G14 t := by
  unfold Fcap23 capPoly23 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap23 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((631 : ℝ) / 1256)) : N ≤ 229160250 := by
  apply spherical_bound_generic u hu Fcap23 99500000000000000000000000000000000000000000000000 229160250 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((398161 : ℝ) / 1577536) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap23
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly23 398161 1577536 (by decide) capWitness23
      (by decide) (by norm_num [capPoly23, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap23_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1119244097296629863396649145417743259006076388888889 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4763340847505259010544482697831823470744680851063830 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11019985531976851309142938863180328647416413373860182 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3073552418543281138392046262972720116415360470429306 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (13068788123791781656185414073516550337517584311926296 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2104551425925259870652095816121510828337758226534291 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (34392280308267269745679611559042894979200664186738 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap23, capPoly23, CohnElkiesCert.polyEvalR]

theorem raw23 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120576 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 229160250 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120576 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap23 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly24 : List Int := [5112252058038117352782010915808556712926231431484, -2484663492837814555699910242055408499482851243699122, 413081724702767328062269559624989474145291026466107440, -21721615654776560857989603090825806383742197252886977152, 493211739850087469085879012028719134128328590622022267648, -5217686778905852076958492718902674425218121223431065637632, 25094470813962754865211438533874535679174794851914268450816, -43232608456547305443118094815521340484893486224594523504640]
def capWitness24 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-774946375003, 53087496727595, -310794404670985, 281474976710656], [-393048012960, 6476454495965, -9479972061264], [94247624971584059654262251852167170517929001471992230056312932372800095357091339723728, 87843977874308747842721165472985120241373050843208267839320396635031657054343574]⟩
noncomputable def Fcap24 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly24 (t^2)
lemma Fcap24_expand (t : ℝ) : Fcap24 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1120702715070975727940094657242298126220703125000000 : ℝ) * G2 t + (4772128502225171211538902411224148797650709219858156 : ℝ) * G4 t + (11044977025776958091159963559476317122593718338399189 : ℝ) * G6 t + (3081752186274359826666309843141600611875956056181338 : ℝ) * G8 t + (13109063907239853583158868792806414014823111099116483 : ℝ) * G10 t + (2111987506975845979232165834644777220402412269604751 : ℝ) * G12 t + (34531296371660487119507798263006738751618460987049 : ℝ) * G14 t := by
  unfold Fcap24 capPoly24 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap24 {N : ℕ} (u : Fin N → Fin 46 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 229989183 := by
  apply spherical_bound_generic u hu Fcap24 99500000000000000000000000000000000000000000000000 229989183 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 ≤ ((10201 : ℝ) / 40401) := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap24
    apply neg_nonpos.mpr
    exact cap_interval_nonneg capPoly24 10201 40401 (by decide) capWitness24
      (by decide) (by norm_num [capPoly24, CohnElkiesCert.polyEvalR]) _ (sq_nonneg _) hsq
  · simp_rw [Fcap24_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1120702715070975727940094657242298126220703125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4772128502225171211538902411224148797650709219858156 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11044977025776958091159963559476317122593718338399189 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3081752186274359826666309843141600611875956056181338 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (13109063907239853583158868792806414014823111099116483 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2111987506975845979232165834644777220402412269604751 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (34531296371660487119507798263006738751618460987049 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap24, capPoly24, CohnElkiesCert.polyEvalR]

theorem raw24 (N : ℕ) (u : Fin N → Fin 46 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120600 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 229989183 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120600 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap24 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end JointDZ.D46
