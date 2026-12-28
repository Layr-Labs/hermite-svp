import Submission.BkzMath.JointDZ.Harmonic47
import Submission.BkzMath.JointDZ.CapCore

open scoped BigOperators
open Finsupp MvPolynomial
open HermiteSVP.Bkz
namespace JointDZ.D47
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def capPoly0 : List Int := [6290239765940706668543170077683067475755436584602, -3075570059097060195584530158861523538304324775716107, 505213729678720696083900989030954660265997372407689417, -26439267347265515485280397640001227120345326135011890996, 599289706853092893049925351550856506572904202946623523777, -6346449229543121017640102178168256486369101356773617168471, 30617306129495414389579648571810324391027142678660829441508, -53013006501813558280893170606644674279223913433908166804046]
def capWitness0 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-826684477916, 54619346091650, -314308689826641, 281474976710656], [-373097163163, 6069893895224, -8824903832943], [3708062268917966824982673548396487227964284253264783554830816945301353688905070115076127126734514581635072, 3060296798182617483018696411514116980942609979142888762351371545855440665847578477339577286869747130]⟩
noncomputable def Fcap0 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly0 (t^2)
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1154662426203386461486883016060227933137313179347826 : ℝ) * G2 t + (4984351622794252248043093182470487511676290760869565 : ℝ) * G4 t + (11663271598486462607979774475097656250000000000000000 : ℝ) * G6 t + (2348027752606532739687175256352759523933946488294314 : ℝ) * G8 t + (2017384821739661768950945557559214308110367892976589 : ℝ) * G10 t + (626746726422042915817669934386526594725473801560758 : ℝ) * G12 t + (134629304052810250399359639199717768069090454772614 : ℝ) * G14 t := by
  unfold Fcap0 capPoly0 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 283103488 := by
  apply spherical_bound_generic u hu Fcap0 99500000000000000000000000000000000000000000000000 283103488 (by norm_num)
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
    have hg1 : 0 ≤ (1154662426203386461486883016060227933137313179347826 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4984351622794252248043093182470487511676290760869565 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11663271598486462607979774475097656250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2348027752606532739687175256352759523933946488294314 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2017384821739661768950945557559214308110367892976589 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (626746726422042915817669934386526594725473801560758 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (134629304052810250399359639199717768069090454772614 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap0, capPoly0, CohnElkiesCert.polyEvalR]

theorem raw0 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120024 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 283103488 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120024 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly1 : List Int := [6366910876435632067883419215149869007052963902656, -3111225187994934729330922691653088541155166106847869, 510261244805320111100083619602617726021515421676054593, -26665289979970906159376771613993877697874507758137918888, 603634891385870749203810508665155247183208651083094525687, -6385411142279481748838925676556594166583184144105764905360, 30775964434632253160926756618459751342666679355634569892058, -53245531992288920948339255537366730043257790050287291185441]
def capWitness1 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-830266196532, 54751666923710, -314630828192653, 281474976710656], [-372156922606, 6049300933515, -8789784596344], [228270504406015141215380922245604990363751888708478165965095373345843652787180307642349022154466158584, 187309277573287980314381471837924784601014795928283016586860436838317808451398311837798681227659]⟩
noncomputable def Fcap1 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly1 (t^2)
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1156226389629885330657049527634745058806046195652174 : ℝ) * G2 t + (4993517145672389351998192622609760450280230978260870 : ℝ) * G4 t + (11689555004925127634677388097928917926290760869565217 : ℝ) * G6 t + (2354339732989119085480138210947298285953177257525084 : ℝ) * G8 t + (2023788045431918985290305404492976806368450390189521 : ℝ) * G10 t + (629086680622072695726435320034473636078595317725753 : ℝ) * G12 t + (135219814703364761186477871074609789831646676661669 : ℝ) * G14 t := by
  unfold Fcap1 capPoly1 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 284196000 := by
  apply spherical_bound_generic u hu Fcap1 99500000000000000000000000000000000000000000000000 284196000 (by norm_num)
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
    have hg1 : 0 ≤ (1156226389629885330657049527634745058806046195652174 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4993517145672389351998192622609760450280230978260870 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11689555004925127634677388097928917926290760869565217 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2354339732989119085480138210947298285953177257525084 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2023788045431918985290305404492976806368450390189521 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (629086680622072695726435320034473636078595317725753 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (135219814703364761186477871074609789831646676661669 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap1, capPoly1, CohnElkiesCert.polyEvalR]

theorem raw1 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120048 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 284196000 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120048 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly2 : List Int := [6436241022204062082263414717903371107086555880717, -3143017730694092564683673210824147248879457131411479, 514709361433689608647981038215334465936939320303859702, -26866479272561172942392535324944567387983817586400501980, 607577487293279810710150502941912764822493162973813948237, -6421642349003581357015108436848573727219665595387454542961, 30927743360807211807533230571805135063503099524456621463352, -53474203089953018788837653119117021560668945312500068481772]
def capWitness2 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-832988424218, 54834361692029, -314808707685669, 281474976710656], [-371147551068, 6028959416350, -8757488464308], [3774083476576519194412422352689690730548125805969080550377458836454644835578147115572870865452311631429632, 3077475919204822460363278157090102427953950615092876023707178938374583181996860360195234271989865117]⟩
noncomputable def Fcap2 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly2 (t^2)
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1157931205858564591993775178232918614926545516304348 : ℝ) * G2 t + (5003703717138457408430479952822560849397078804347826 : ℝ) * G4 t + (11718489864772239778413558783738509468410326086956522 : ℝ) * G6 t + (2361132161351650630911955466637244591346153846153846 : ℝ) * G8 t + (2030484178414266040484309860960961451365663322185061 : ℝ) * G10 t + (631459194367906878029547606822240312761287625418060 : ℝ) * G12 t + (135800536921684081038541120031605596127717391304348 : ℝ) * G14 t := by
  unfold Fcap2 capPoly2 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 285295272 := by
  apply spherical_bound_generic u hu Fcap2 99500000000000000000000000000000000000000000000000 285295272 (by norm_num)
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
    have hg1 : 0 ≤ (1157931205858564591993775178232918614926545516304348 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5003703717138457408430479952822560849397078804347826 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11718489864772239778413558783738509468410326086956522 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2361132161351650630911955466637244591346153846153846 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2030484178414266040484309860960961451365663322185061 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (631459194367906878029547606822240312761287625418060 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (135800536921684081038541120031605596127717391304348 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap2, capPoly2, CohnElkiesCert.polyEvalR]

theorem raw2 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120072 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 285295272 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120072 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly3 : List Int := [6509717053679763253322045518164769802035580767316, -3176872603316819179336959304598721144305964505730155, 519472179345677897211121622502645699984198856100905910, -27082249986093346551349376548222410671072967122210054747, 611793413036118583007538551355480153324263724507953534648, -6459978044673677850999859632223263673339111694152981357817, 31085670591794040931348643463006292445131804215080061247527, -53707855742556984719063286487569754151092178520115005500480]
def capWitness3 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-836128063693, 54942165783446, -315104430150869, 281474976710656], [-370197637988, 6008979232454, -8723004333274], [14182543897599417002758553587217563973854074792518640073083345516115365641982843939332167778414220, 11496614746090782066944704603137375744382597331915838582460635645813826077501711154611412073]⟩
noncomputable def Fcap3 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly3 (t^2)
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1159562832922654746178760314765183821968410326086957 : ℝ) * G2 t + (5013289766172012763411697486172551694123641304347826 : ℝ) * G4 t + (11745810241319325185664322065270465353260869565217391 : ℝ) * G6 t + (2367646319947440455976038872198915003135451505016722 : ℝ) * G8 t + (2037044300985234904278447662574657495471014492753623 : ℝ) * G10 t + (633835678994068422317380291163722009563127090301003 : ℝ) * G12 t + (136393910059445827472387165620528358867441279360320 : ℝ) * G14 t := by
  unfold Fcap3 capPoly3 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 286401365 := by
  apply spherical_bound_generic u hu Fcap3 99500000000000000000000000000000000000000000000000 286401365 (by norm_num)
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
    have hg1 : 0 ≤ (1159562832922654746178760314765183821968410326086957 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5013289766172012763411697486172551694123641304347826 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11745810241319325185664322065270465353260869565217391 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2367646319947440455976038872198915003135451505016722 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2037044300985234904278447662574657495471014492753623 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (633835678994068422317380291163722009563127090301003 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (136393910059445827472387165620528358867441279360320 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap3, capPoly3, CohnElkiesCert.polyEvalR]

theorem raw3 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120096 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 286401365 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120096 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap3 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly4 : List Int := [6596229959987702668932028735176170453826196877525, -3214000385446420902748713786634477104222500003004621, 524286519108402249197514978917799289996514100221621289, -27293796647983311744730399608410422568163033867683779771, 615876474230954777322573708954261797675944179352652693971, -6497158667796830736039861964133961896456791511095507894748, 31240476874326362450992946733144865460183726496127125886092, -53940099466893537532955163222705495768579943426724277846379]
def capWitness4 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-839972504948, 55032146541860, -315289014991113, 281474976710656], [-369363427736, 5989869221528, -8691980675486], [629428947459500223394840959728912808249538038615609873901633478625092081405527562728432083530538, 507042946402835660149875499973740122036552409094305202093492997808762369609039084474882332]⟩
noncomputable def Fcap4 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly4 (t^2)
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1161275857496465475734389063132845837136973505434783 : ℝ) * G2 t + (5023508610999935982640043063008266946543817934782609 : ℝ) * G4 t + (11774873155205451716344965540844461192255434782608696 : ℝ) * G6 t + (2374479154841514945927272273545281145484949832775920 : ℝ) * G8 t + (2043795120847780880940830960055790351518952062430323 : ℝ) * G10 t + (636234244585224427153027243704567253257385730211817 : ℝ) * G12 t + (136983705150146695165273578449346493745314842578711 : ℝ) * G14 t := by
  unfold Fcap4 capPoly4 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 287514347 := by
  apply spherical_bound_generic u hu Fcap4 99500000000000000000000000000000000000000000000000 287514347 (by norm_num)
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
    have hg1 : 0 ≤ (1161275857496465475734389063132845837136973505434783 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5023508610999935982640043063008266946543817934782609 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11774873155205451716344965540844461192255434782608696 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2374479154841514945927272273545281145484949832775920 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2043795120847780880940830960055790351518952062430323 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (636234244585224427153027243704567253257385730211817 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (136983705150146695165273578449346493745314842578711 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap4, capPoly4, CohnElkiesCert.polyEvalR]

theorem raw4 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120120 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 287514347 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120120 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap4 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly5 : List Int := [6671740601455067106864369604563999949581999865456, -3248657414463536732879829752071961552581769511879298, 529145448599319851259146113873355250152727497429160962, -27513426151260197919705926418781042218148738130933617058, 620160288518851568175350414127986727071386745028914200332, -6536059256368992421779464491092481172488542575166664383084, 31400570536494160247789547939937019991552990594546279868029, -54176796056076940104213390022987264326249045887212469128357]
def capWitness5 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-843125702933, 55140295077796, -315585223955215, 281474976710656], [-368414940095, 5969977970584, -8657699076390], [236534724694594051989630629273498805398740388531644368043584382818932384524627339213599894392767999124, 189417270842890920981048884874779903936175915138412940935530454630830432330457264010135181168905]⟩
noncomputable def Fcap5 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly5 (t^2)
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1162930349920819263270064054623894069505774456521739 : ℝ) * G2 t + (5033214760174231465182105160277822743291440217391304 : ℝ) * G4 t + (11802518315476799730474696211192918860394021739130435 : ℝ) * G6 t + (2381069403728051169504439551694736034176421404682274 : ℝ) * G8 t + (2050432744886705181026704601087963567795429208472687 : ℝ) * G10 t + (638639858772543754346602271366013066558667781493868 : ℝ) * G12 t + (137584808524133705063725354849011346377592453773113 : ℝ) * G14 t := by
  unfold Fcap5 capPoly5 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 288634292 := by
  apply spherical_bound_generic u hu Fcap5 99500000000000000000000000000000000000000000000000 288634292 (by norm_num)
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
    have hg1 : 0 ≤ (1162930349920819263270064054623894069505774456521739 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5033214760174231465182105160277822743291440217391304 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11802518315476799730474696211192918860394021739130435 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2381069403728051169504439551694736034176421404682274 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2050432744886705181026704601087963567795429208472687 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (638639858772543754346602271366013066558667781493868 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (137584808524133705063725354849011346377592453773113 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap5, capPoly5, CohnElkiesCert.polyEvalR]

theorem raw5 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120144 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 288634292 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120144 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap5 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly6 : List Int := [6744792964540181569649259490819326189660202951412, -3281933345526891724430311779874579485681822925677990, 533773488913374637130049790677081451134455683816836473, -27721882008925716893145739281781976419955587110293069173, 624231664021714317350698014637425628375856768130378569611, -6573374611977108345114350465626098501711152386547209296591, 31556568420333096925568952656135536443585458247438994105913, -54411478897925257411197994717921333751459231321839249105973]
def capWitness6 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-845866653032, 55223484562591, -315763679473310, 281474976710656], [-367409461391, 5949822227679, -8625774102116], [3910821744610874462860676672513354297159334457605122942064579470106038791373922242322153443624057155420160, 3112103110473965070539581380386078304404898005223067823616180998206216758783307076032370950466663305]⟩
noncomputable def Fcap6 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly6 (t^2)
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1164680638527218918724152583466923755148182744565217 : ℝ) * G2 t + (5043646592123642498652612709480783213739809782608696 : ℝ) * G4 t + (11832124452040424448964388474174167798913043478260870 : ℝ) * G6 t + (2388018919781412435602085247486331391095317725752508 : ℝ) * G8 t + (2057287131496364110094415171356371281006131549609810 : ℝ) * G10 t + (641070905834490811912220390876931623205824972129320 : ℝ) * G12 t + (138180797881388774738348703989679964705147426286857 : ℝ) * G14 t := by
  unfold Fcap6 capPoly6 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 289761255 := by
  apply spherical_bound_generic u hu Fcap6 99500000000000000000000000000000000000000000000000 289761255 (by norm_num)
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
    have hg1 : 0 ≤ (1164680638527218918724152583466923755148182744565217 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5043646592123642498652612709480783213739809782608696 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11832124452040424448964388474174167798913043478260870 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2388018919781412435602085247486331391095317725752508 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2057287131496364110094415171356371281006131549609810 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (641070905834490811912220390876931623205824972129320 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (138180797881388774738348703989679964705147426286857 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap6, capPoly6, CohnElkiesCert.polyEvalR]

theorem raw6 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120168 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 289761255 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120168 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap6 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly7 : List Int := [6827654712401333373604118470279411456991230947030, -3320093635478386562353733645283994398621893605481865, 539128191732384316093398793905713367282517094818024179, -27960142305072906758818496229881115338796196853497360142, 628788936898223890823930823907032147853591608642804692876, -6614077282139059754989047534620604227099988542387514905826, 31721828768457876503320578925557311685725130598763247599134, -54653201873689342716904644768727921891486507722701259625840]
def capWitness7 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-849490641801, 55357084175260, -316087420969207, 281474976710656], [-366474056038, 5929528336590, -8591299027054], [14694924365263262733489747932034029774120026817136451617496141031694819537845238094913388213043299, 11625946550529176734962959166334324548602397422819614783345690443525751768701311464755277654]⟩
noncomputable def Fcap7 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly7 (t^2)
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1166313346494957198481880249860494033150050951086957 : ℝ) * G2 t + (5053167747276632365790884131970612899116847826086957 : ℝ) * G4 t + (11859367512140214903806538685508396314538043478260870 : ℝ) * G6 t + (2394556129809772092724424540797204875627090301003344 : ℝ) * G8 t + (2063920490181702279995549615543157094829988851727982 : ℝ) * G10 t + (643497936867993237261754879053088201992753623188406 : ℝ) * G12 t + (138794666027115990532499769221300604580522238880560 : ℝ) * G14 t := by
  unfold Fcap7 capPoly7 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 290895335 := by
  apply spherical_bound_generic u hu Fcap7 99500000000000000000000000000000000000000000000000 290895335 (by norm_num)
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
    have hg1 : 0 ≤ (1166313346494957198481880249860494033150050951086957 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5053167747276632365790884131970612899116847826086957 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11859367512140214903806538685508396314538043478260870 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2394556129809772092724424540797204875627090301003344 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2063920490181702279995549615543157094829988851727982 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (643497936867993237261754879053088201992753623188406 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (138794666027115990532499769221300604580522238880560 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap7, capPoly7, CohnElkiesCert.polyEvalR]

theorem raw7 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120192 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 290895335 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120192 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap7 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly8 : List Int := [6902620408101145020389943161839474280006180803831, -3354143578973316846865139883665327647655007382126962, 543851454209501229266889891033874811682739422055837933, -28172432054055391275147657518651399013745268291335824904, 632927792830114392660851897965754778177200274562243788320, -6651957187921523949488420715092339831157818213789759760003, 31880012809970046495983623863448729102817670754466546561382, -54890988876788186213888021202051434023626919450431048061041]
def capWitness8 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-852240799668, 55440548291854, -316266183061178, 281474976710656], [-365470681937, 5909469751312, -8559562970800], [3980762670905059223814092163420259718106119215189476565486272803900722422905745922085107039015028828340224, 3129552055334510612003584676657311839917026685836303592792651408480630087048662822042866850002296522]⟩
noncomputable def Fcap8 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly8 (t^2)
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1168087159554065989220322555173998293669327445652174 : ℝ) * G2 t + (5063725531601799838940876171640727830969769021739130 : ℝ) * G4 t + (11889317748706756822724381218785824983016304347826087 : ℝ) * G6 t + (2401586169496377778977753725338939041596989966555184 : ℝ) * G8 t + (2070856052447402945313698206192407852564102564102564 : ℝ) * G10 t + (645959078283217965174620034569747737684643255295429 : ℝ) * G12 t + (139398538564299965871433759557789769665948275862069 : ℝ) * G14 t := by
  unfold Fcap8 capPoly8 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 292036557 := by
  apply spherical_bound_generic u hu Fcap8 99500000000000000000000000000000000000000000000000 292036557 (by norm_num)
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
    have hg1 : 0 ≤ (1168087159554065989220322555173998293669327445652174 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5063725531601799838940876171640727830969769021739130 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11889317748706756822724381218785824983016304347826087 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2401586169496377778977753725338939041596989966555184 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2070856052447402945313698206192407852564102564102564 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (645959078283217965174620034569747737684643255295429 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (139398538564299965871433759557789769665948275862069 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap8, capPoly8, CohnElkiesCert.polyEvalR]

theorem raw8 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120216 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 292036557 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120216 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap8 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly9 : List Int := [6978510286576331165648221139566335501025779177727, -3388565182423264843602275106524168237501310192262852, 548620286039622091273482512405280885786964915979697595, -28386568675941565810697643808158115912981384908511023720, 637099500581821038825545370193820637054144201937525495313, -6690115347531300079471802596769413815894552348225062194418, 32039288271261649177510168348466498085643457568091216853631, -55130343416142470421336943165923672160883059446839266226416]
def capWitness9 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-854994549964, 55524115115681, -316445055176900, 281474976710656], [-364468429113, 5889457903491, -8527913946776], [40172458827857513151389516901224914055020652550212210120172927338129107799016900442193689957, 31383105440442300541933364582599332869677260390020942493713799624876315505770392091426]⟩
noncomputable def Fcap9 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly9 (t^2)
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1169872995285445837077492362131243166716202445652174 : ℝ) * G2 t + (5074348894947345046523917952309484067170516304347826 : ℝ) * G4 t + (11919448077640649305818521458169688349184782608695652 : ℝ) * G6 t + (2408658238586234388231334080265517218854515050167224 : ℝ) * G8 t + (2077833655947742650416184428543550114966555183946488 : ℝ) * G10 t + (648435627325714676518412670297101721449972129319955 : ℝ) * G12 t + (140006391941829985563830844406364322721451774112944 : ℝ) * G14 t := by
  unfold Fcap9 capPoly9 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 293185049 := by
  apply spherical_bound_generic u hu Fcap9 99500000000000000000000000000000000000000000000000 293185049 (by norm_num)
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
    have hg1 : 0 ≤ (1169872995285445837077492362131243166716202445652174 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5074348894947345046523917952309484067170516304347826 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11919448077640649305818521458169688349184782608695652 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2408658238586234388231334080265517218854515050167224 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2077833655947742650416184428543550114966555183946488 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (648435627325714676518412670297101721449972129319955 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (140006391941829985563830844406364322721451774112944 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap9, capPoly9, CohnElkiesCert.polyEvalR]

theorem raw9 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120240 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 293185049 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120240 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap9 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly10 : List Int := [7058933486716133388855832853779378327944651472344, -3425214384277943932276961139064917023452385135557824, 553725127069489932473090940604012661297712772219669943, -28616138273710479755594563156587462640984570815553646635, 641558402573753632923095851864658443040466132618783879957, -6730473481754554516822623908163871025675258637207821708039, 32204976101607729319284321943429233073473334133714356668354, -55374908157143458418855286369250081051355120779453997799808]
def capWitness10 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-858175088116, 55633121554999, -316742432908122, 281474976710656], [-363524504560, 5869798092396, -8494140133705], [4052574258258726684488864318215321872523316793023875964369689562074159731175323473142113048733730678112256, 3147091797116878907857268957023428939137273088492634633331334124067648435759947719291885488785696313]⟩
noncomputable def Fcap10 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly10 (t^2)
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1171586887854101385765597629158393196437669836956522 : ℝ) * G2 t + (5084367195567894826956984141598577084748641304347826 : ℝ) * G4 t + (11947937345425916251058325819347215735394021739130435 : ℝ) * G6 t + (2415446099653517586774002748189562539193143812709030 : ℝ) * G8 t + (2084672188757289781929756885388224419941471571906355 : ℝ) * G10 t + (650916633985607333636013095328374584117196209587514 : ℝ) * G12 t + (140627476899078966129798328560748617390523488255872 : ℝ) * G14 t := by
  unfold Fcap10 capPoly10 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 294340834 := by
  apply spherical_bound_generic u hu Fcap10 99500000000000000000000000000000000000000000000000 294340834 (by norm_num)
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
    have hg1 : 0 ≤ (1171586887854101385765597629158393196437669836956522 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5084367195567894826956984141598577084748641304347826 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11947937345425916251058325819347215735394021739130435 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2415446099653517586774002748189562539193143812709030 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2084672188757289781929756885388224419941471571906355 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (650916633985607333636013095328374584117196209587514 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (140627476899078966129798328560748617390523488255872 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap10, capPoly10, CohnElkiesCert.polyEvalR]

theorem raw10 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120264 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 294340834 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120264 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap10 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly11 : List Int := [7136752320308165952773140410772405803370850632372, -3460411882650147941948946533024446254773191829564913, 558589101643290387758574975999687633881752032637490056, -28834125371419769390810660577384501607416318883826963189, 645798366605806644914229306027654664251478339856513682904, -6769206288594356414930013303730128587096527419883815996302, 32366488443145243186736170327926668031760181920758401820368, -55617451970545167050747305888083131834008227819683940318996]
def capWitness11 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-860937352375, 55716934198829, -316921592460090, 281474976710656], [-362524359430, 5849878381405, -8462673463891], [15235592453072906890428769260618743725805185681559348402293278155091755818505308557539094888461223, 11756628195216965839994202727985482527265114389705155171480544771357365014033542460818065752]⟩
noncomputable def Fcap11 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly11 (t^2)
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1173397052466337141674518099297647890837296195652174 : ℝ) * G2 t + (5095121550378573137214002401932426120923913043478261 : ℝ) * G4 t + (11978425522675314151337775199309639308763586956521739 : ℝ) * G6 t + (2422601777367354378440607351602917929556856187290970 : ℝ) * G8 t + (2091733896302373951597922090171039968297101449275362 : ℝ) * G10 t + (653424257331112723635590594747792119565217391304348 : ℝ) * G12 t + (141243429604939359822252328725888215560188655672164 : ℝ) * G14 t := by
  unfold Fcap11 capPoly11 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 295504025 := by
  apply spherical_bound_generic u hu Fcap11 99500000000000000000000000000000000000000000000000 295504025 (by norm_num)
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
    have hg1 : 0 ≤ (1173397052466337141674518099297647890837296195652174 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5095121550378573137214002401932426120923913043478261 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11978425522675314151337775199309639308763586956521739 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2422601777367354378440607351602917929556856187290970 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2091733896302373951597922090171039968297101449275362 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (653424257331112723635590594747792119565217391304348 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (141243429604939359822252328725888215560188655672164 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap11, capPoly11, CohnElkiesCert.polyEvalR]

theorem raw11 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120288 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 295504025 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120288 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap11 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly12 : List Int := [7219216954915805585738225648024913207271063987247, -3497885356414046069112938519399553710364994786263860, 563795396735642834402756131409983529913674285153252603, -29067799373648729629765108109009709044943236014207201651, 650329690061819920060009906034861790360782274127381654454, -6810168055260799155983924286801115807440987288807607456911, 32534494937736209896481442632901108544924925232696318778795, -55865280037523861353478967158616274252705190373563338627479]
def capWitness12 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-864128831870, 55826278718161, -317219456471005, 281474976710656], [-361582190509, 5830307950519, -8429099756545], [4125797046017536090322093420977539058592284034035503675331595847913322898007177763564214559663181202128896, 3164722779160732957777370975902017301803843275924616883220934113174668961935447595678212766670264143]⟩
noncomputable def Fcap12 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly12 (t^2)
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1175135750226012453862020502919736115828804347826087 : ℝ) * G2 t + (5105270080263367953707727239183757616126019021739130 : ℝ) * G4 t + (12007266189560777211622537478156711744225543478260870 : ℝ) * G6 t + (2429471775672431018228415262738996524874581939799331 : ℝ) * G8 t + (2098655873064095854713532704041820173146599777034560 : ℝ) * G10 t + (655936558704739691530756129070269224237040133779264 : ℝ) * G12 t + (141872801949270622295582074037139145271114442778611 : ℝ) * G14 t := by
  unfold Fcap12 capPoly12 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 296674684 := by
  apply spherical_bound_generic u hu Fcap12 99500000000000000000000000000000000000000000000000 296674684 (by norm_num)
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
    have hg1 : 0 ≤ (1175135750226012453862020502919736115828804347826087 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5105270080263367953707727239183757616126019021739130 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12007266189560777211622537478156711744225543478260870 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2429471775672431018228415262738996524874581939799331 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2098655873064095854713532704041820173146599777034560 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (655936558704739691530756129070269224237040133779264 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (141872801949270622295582074037139145271114442778611 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap12, capPoly12, CohnElkiesCert.polyEvalR]

theorem raw12 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120312 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 296674684 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120312 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap12 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly13 : List Int := [7299016910552725827697838963393324025384017726708, -3533878101223490346671528940068675504489482647496766, 568756733181599652460075009547493905338848567002489038, -29289722164193555314109825070854179752751516369218265407, 654639362820299908206936713116625777505487415547028119123, -6849487430479755154604418210395112131328697880626977165052, 32698289975644400636769189994534601395515011049162899884073, -56111078284669694872723555128122198170629040948275859117165]
def capWitness13 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-866899675156, 55910338856597, -317398904801480, 281474976710656], [-360584118722, 5810479379896, -8397813580275], [254133794182368995538896289532109052756944026120427188018676125177154892559787552630082165168020749680, 193699500380599134041448296679222328059867809771191796820322012807615744340256924289969666374944]⟩
noncomputable def Fcap13 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly13 (t^2)
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1176970802958000515149172354975472325864045516304348 : ℝ) * G2 t + (5116158317527510521556351981733156287151834239130435 : ℝ) * G4 t + (12038119896473010316106450298558110776154891304347826 : ℝ) * G6 t + (2436712815349264168507578380929187787416387959866221 : ℝ) * G8 t + (2105803415818587532152765437777890276616499442586399 : ℝ) * G10 t + (658475889303394548004179561683033886827619843924192 : ℝ) * G12 t + (142497019459920808968917540703220167260119940029985 : ℝ) * G14 t := by
  unfold Fcap13 capPoly13 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 297852874 := by
  apply spherical_bound_generic u hu Fcap13 99500000000000000000000000000000000000000000000000 297852874 (by norm_num)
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
    have hg1 : 0 ≤ (1176970802958000515149172354975472325864045516304348 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5116158317527510521556351981733156287151834239130435 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12038119896473010316106450298558110776154891304347826 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2436712815349264168507578380929187787416387959866221 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2105803415818587532152765437777890276616499442586399 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (658475889303394548004179561683033886827619843924192 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (142497019459920808968917540703220167260119940029985 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap13, capPoly13, CohnElkiesCert.polyEvalR]

theorem raw13 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120336 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 297852874 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120336 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap13 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly14 : List Int := [7379806991863608883960325839000466244491936723941, -3570266652420401118176053602695098473383875970666591, 573766351468901511641042399925937318235460469885137546, -29513595455093523160985791135967586644769186920960369797, 658983656221886743567377803591924046753361412743128058701, -6889099650493505752142869944770884560598330079251155578115, 32863232868290376225229521168685373456879653435001076485964, -56358524793282951742086419701875968911181921246407909997401]
def capWitness14 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-869674332195, 55994502576407, -317578463384380, 281474976710656], [-359587153478, 5790696540690, -8366612437331], [688462115523587665444853988030396518156974185911913555140843285461995944890684835818552413589800, 521411859455258981298889336420449138235917816119457139186122250357223458969565606898459182]⟩
noncomputable def Fcap14 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly14 (t^2)
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1178818569830904696415097493192423944887907608695652 : ℝ) * G2 t + (5127115745999263590024581745914790941321331521739130 : ℝ) * G4 t + (12069163347224927312471782383711441703464673913043478 : ℝ) * G6 t + (2443998089739319383257059349264189551107859531772575 : ℝ) * G8 t + (2112995171683803530370478114422614226240245261984392 : ℝ) * G10 t + (661031417151007372621185205453215634145066889632107 : ℝ) * G12 t + (143125422816817023550978918066029546262025237381309 : ℝ) * G14 t := by
  unfold Fcap14 capPoly14 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 299038707 := by
  apply spherical_bound_generic u hu Fcap14 99500000000000000000000000000000000000000000000000 299038707 (by norm_num)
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
    have hg1 : 0 ≤ (1178818569830904696415097493192423944887907608695652 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5127115745999263590024581745914790941321331521739130 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12069163347224927312471782383711441703464673913043478 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2443998089739319383257059349264189551107859531772575 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2112995171683803530370478114422614226240245261984392 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (661031417151007372621185205453215634145066889632107 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (143125422816817023550978918066029546262025237381309 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap14, capPoly14, CohnElkiesCert.polyEvalR]

theorem raw14 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120360 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 299038707 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120360 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap14 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly15 : List Int := [7465415689799967957401952088653654053710449462771, -3609004967353433397330605871465598607069709210899996, 579127839474475383998433633204120640678993811387596341, -29753537138101689392364579631148914159276844450371092542, 663625516288303063035558966676110018451279918934761972350, -6930983542496149202839591417702081243513328221706437450171, 33034787761218038623404611988381288577055466407421232017004, -56611356977702786117548259488981345604205953663793041460465]
def capWitness15 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-872881827009, 56104331445782, -317876993945950, 281474976710656], [-358647666721, 5771259126405, -8333330615140], [15792039882413945701513116515504308228052156179947017690355902892864084479726296849913460383149512, 11888672716773121955368190462485739370389970096627957986786293999820168190442324690199492506]⟩
noncomputable def Fcap15 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly15 (t^2)
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1180595412781713341009099562854870505954908288043478 : ℝ) * G2 t + (5137465186120981224635413483433101488196331521739130 : ℝ) * G4 t + (12098547030430413344773747350858605426290760869565217 : ℝ) * G6 t + (2450994956589858343569331344553459448160535117056856 : ℝ) * G8 t + (2120045773403164504953517828763793809225195094760312 : ℝ) * G10 t + (663591826933287753782742796932973191889632107023411 : ℝ) * G12 t + (143767503379243333520984899872603981212518740629685 : ℝ) * G14 t := by
  unfold Fcap15 capPoly15 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((629 : ℝ) / 1254)) : N ≤ 300232214 := by
  apply spherical_bound_generic u hu Fcap15 99500000000000000000000000000000000000000000000000 300232214 (by norm_num)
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
    have hg1 : 0 ≤ (1180595412781713341009099562854870505954908288043478 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5137465186120981224635413483433101488196331521739130 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12098547030430413344773747350858605426290760869565217 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2450994956589858343569331344553459448160535117056856 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2120045773403164504953517828763793809225195094760312 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (663591826933287753782742796932973191889632107023411 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (143767503379243333520984899872603981212518740629685 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap15, capPoly15, CohnElkiesCert.polyEvalR]

theorem raw15 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120384 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 300232214 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120384 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap15 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly16 : List Int := [7548268934359421432257103065828392947691193465765, -3646218940632073116673495768817626485471535190937487, 584238239200628974329485693287791913618784996023584225, -29981477023509674713421600250300205148444595310516970919, 668041750706605606781831444382704202954581152933139960375, -6971200693499219534701283890675935659818077739976120898250, 33202084125205144906241243341188321168395294540229780960078, -56862158849512105550658460920569540440351113505747039260273]
def capWitness16 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-875665234722, 56188743784008, -318056841685229, 281474976710656], [-357652738402, 5751566076957, -8302307350680], [4278212289123695077235124870552197475186778661134896275790697251808954298472463082723674858768920043913216, 3200260207553439239097474875372081564443440151186929109389971849754545961804364883463561865033133236]⟩
noncomputable def Fcap16 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly16 (t^2)
lemma Fcap16_expand (t : ℝ) : Fcap16 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1182468937018782516252426633044429447339928668478261 : ℝ) * G2 t + (5148561006259847485837425388719724572223165760869565 : ℝ) * G4 t + (12129968006520536184088205513746842094089673913043478 : ℝ) * G6 t + (2458368329898608333733319040126226418791806020066890 : ℝ) * G8 t + (2127326062415995003827904644884260468924191750278707 : ℝ) * G10 t + (666180045671719245803661835499298878205128205128205 : ℝ) * G12 t + (144404427856553929100657391107302793915542228885557 : ℝ) * G14 t := by
  unfold Fcap16 capPoly16 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap16 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2517 : ℝ) / 5017)) : N ≤ 301433514 := by
  apply spherical_bound_generic u hu Fcap16 99500000000000000000000000000000000000000000000000 301433514 (by norm_num)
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
    have hg1 : 0 ≤ (1182468937018782516252426633044429447339928668478261 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5148561006259847485837425388719724572223165760869565 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12129968006520536184088205513746842094089673913043478 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2458368329898608333733319040126226418791806020066890 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2127326062415995003827904644884260468924191750278707 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (666180045671719245803661835499298878205128205128205 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (144404427856553929100657391107302793915542228885557 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap16, capPoly16, CohnElkiesCert.polyEvalR]

theorem raw16 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120408 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 301433514 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120408 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap16 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly17 : List Int := [7636062858637453694063746224123177880147966881949, -3685834608132106977812736489390555180760168293259046, 589707209627792984199951537387658305698459739481310656, -30225753530112258490229443778110862039472113402434813120, 672759942164909848632491724658352883359861910991628420904, -7013720116070274336898611897762140334832536781489084955092, 33376079468256438992953092068794934169344160927348838726123, -57118426624965979175645645290356257866168844288793092821794]
def capWitness17 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-878884055770, 56298914702144, -318355861572898, 281474976710656], [-356714950069, 5732215744233, -8269220825028], [263430975237733722715550324527111728735180243732019644713340766458501404107172801672500431918421844700, 195874163081880091667916809750541294519901876892098415900364156733827439844901942332257123660720]⟩
noncomputable def Fcap17 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly17 (t^2)
lemma Fcap17_expand (t : ℝ) : Fcap17 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1184272082997193572974419626204863838527513586956522 : ℝ) * G2 t + (5159048325180789185611976553564486296280570652173913 : ℝ) * G4 t + (12159723230764491587330627700556879458220108695652174 : ℝ) * G6 t + (2465451913119697114795346722555001045150501672240803 : ℝ) * G8 t + (2134464633832166517525080720184904542920847268673356 : ℝ) * G10 t + (668773412437600410961802454962246659873188405797101 : ℝ) * G12 t + (145055233282187289133880181291114086511431784107946 : ℝ) * G14 t := by
  unfold Fcap17 capPoly17 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap17 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1259 : ℝ) / 2509)) : N ≤ 302642684 := by
  apply spherical_bound_generic u hu Fcap17 99500000000000000000000000000000000000000000000000 302642684 (by norm_num)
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
    have hg1 : 0 ≤ (1184272082997193572974419626204863838527513586956522 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5159048325180789185611976553564486296280570652173913 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12159723230764491587330627700556879458220108695652174 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2465451913119697114795346722555001045150501672240803 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2134464633832166517525080720184904542920847268673356 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (668773412437600410961802454962246659873188405797101 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (145055233282187289133880181291114086511431784107946 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap17, capPoly17, CohnElkiesCert.polyEvalR]

theorem raw17 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120432 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 302642684 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120432 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap17 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly18 : List Int := [7714849117552196549261512259653739825080698833283, -3720847149317974222494996667761215723514538554042747, 594481299032288718536322212960658837633232287101763193, -30441839582622655040374130889334004262517178910546826952, 677029333263317254932773010161883717465326456363180941850, -7053242628011847429621635903584816434485769434994104354965, 33542631852532587286751158640201928197354569785419905414242, -57370614548510277222347882008929362242249236709770194444356]
def capWitness18 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-881205128130, 56358080167768, -318508732350970, 281474976710656], [-355711139957, 5713068624894, -8238731904638], [4356447446821932161888861161225292234444946351956840207807517639793673947873002575560180008020165369167872, 3218167550496888872635163789289668292031804857876112698714590400806603970992772561675278417069379430]⟩
noncomputable def Fcap18 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly18 (t^2)
lemma Fcap18_expand (t : ℝ) : Fcap18 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1186216868803180956171633189787035403044327445652174 : ℝ) * G2 t + (5170602330423585242343783054662787395974864130434783 : ℝ) * G4 t + (12192291549547827225583403006843898607336956521739130 : ℝ) * G6 t + (2473051787415419294059675274086636444397993311036789 : ℝ) * G8 t + (2141923180278511344140588639173220631270903010033445 : ℝ) * G10 t + (671403949424181672237780248308128603591833890746934 : ℝ) * G12 t + (145695677710407572835199776915893859710769615192404 : ℝ) * G14 t := by
  unfold Fcap18 capPoly18 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap18 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2519 : ℝ) / 5019)) : N ≤ 303859770 := by
  apply spherical_bound_generic u hu Fcap18 99500000000000000000000000000000000000000000000000 303859770 (by norm_num)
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
    have hg1 : 0 ≤ (1186216868803180956171633189787035403044327445652174 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5170602330423585242343783054662787395974864130434783 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12192291549547827225583403006843898607336956521739130 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2473051787415419294059675274086636444397993311036789 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2141923180278511344140588639173220631270903010033445 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (671403949424181672237780248308128603591833890746934 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (145695677710407572835199776915893859710769615192404 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap18, capPoly18, CohnElkiesCert.polyEvalR]

theorem raw18 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120456 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 303859770 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120456 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap18 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly19 : List Int := [7800811348436761379049291732342136051490480721175, -3759298678104488119684520176433295163894540109751477, 599742326873997804830773728794578275378818253132963199, -30675879652398320828858886658200177199397033754755328006, 681554106015124369087041566562345319107155969791527415446, -7094377970875380537341367741633914486968622246869260741380, 33713521277878489438362107855379060171414231848919076998633, -57626564799950654400579397828885536084229918732040046479852]
def capWitness19 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-884000415371, 56442816516285, -318688961410459, 281474976710656], [-354719330590, 5693505596667, -8207964077222], [2683532326774888671257859996367385512999974406033819357386450105543633541351404637383163, 1969699745300391124776271705449543465137811572425773171727859168415848711167505628]⟩
noncomputable def Fcap19 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly19 (t^2)
lemma Fcap19_expand (t : ℝ) : Fcap19 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1188130160735238899613487655701844588569972826086957 : ℝ) * G2 t + (5181913455433732451638206839561462402343750000000000 : ℝ) * G4 t + (12224300803675960987279920474342677904211956521739130 : ℝ) * G6 t + (2480562245901100715952473739317827001463210702341137 : ℝ) * G8 t + (2149340788789806392255634767155982180183946488294314 : ℝ) * G10 t + (674042631117190710536786744427122798651755852842809 : ℝ) * G12 t + (146345676767193400718761363189140598157952273863068 : ℝ) * G14 t := by
  unfold Fcap19 capPoly19 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap19 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 305084898 := by
  apply spherical_bound_generic u hu Fcap19 99500000000000000000000000000000000000000000000000 305084898 (by norm_num)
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
    have hg1 : 0 ≤ (1188130160735238899613487655701844588569972826086957 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5181913455433732451638206839561462402343750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12224300803675960987279920474342677904211956521739130 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2480562245901100715952473739317827001463210702341137 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2149340788789806392255634767155982180183946488294314 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (674042631117190710536786744427122798651755852842809 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (146345676767193400718761363189140598157952273863068 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap19, capPoly19, CohnElkiesCert.polyEvalR]

theorem raw19 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120480 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 305084898 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120480 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap19 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly20 : List Int := [7891895270826201905629853267770130109224234036823, -3800228457695283498600045491804902640537641335581342, 605371756802549791528654081651487184754110136938732351, -30926650085240766582410543041002084533130632700477081458, 686387284079432353513339110575474583006911508188221155468, -7137860297501660849115920771478034768720282286741291227606, 33891234471290934844506011558124150472066212987256489381795, -57888090852594331547138869933698369168687140804597806036737]
def capWitness20 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-887234604143, 56553433767115, -318988630612949, 281474976710656], [-353784169679, 5674281892284, -8175159075561], [4435689974769074674409666488415854080350372462183338273076825761498832897182354192319518772564756731068416, 3236167894880697510711317090542898740559171206099423046351260723276875690336363393758101458539554274]⟩
noncomputable def Fcap20 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly20 (t^2)
lemma Fcap20_expand (t : ℝ) : Fcap20 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1189973718038890104292912165755810944930366847826087 : ℝ) * G2 t + (5192614247727799366934366686188656350840692934782609 : ℝ) * G4 t + (12254632549246932245770712261614592179008152173913043 : ℝ) * G6 t + (2487780280558958518814083724516291283444816053511706 : ℝ) * G8 t + (2156615383068117528007580683781550480769230769230769 : ℝ) * G10 t + (676686730576658539926693458089328795638238573021182 : ℝ) * G12 t + (147009835862903099419592857837438702523738130934533 : ℝ) * G14 t := by
  unfold Fcap20 capPoly20 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap20 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2521 : ℝ) / 5021)) : N ≤ 306318136 := by
  apply spherical_bound_generic u hu Fcap20 99500000000000000000000000000000000000000000000000 306318136 (by norm_num)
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
    have hg1 : 0 ≤ (1189973718038890104292912165755810944930366847826087 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5192614247727799366934366686188656350840692934782609 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12254632549246932245770712261614592179008152173913043 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2487780280558958518814083724516291283444816053511706 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2156615383068117528007580683781550480769230769230769 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (676686730576658539926693458089328795638238573021182 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (147009835862903099419592857837438702523738130934533 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap20, capPoly20, CohnElkiesCert.polyEvalR]

theorem raw20 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120504 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 306318136 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120504 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap20 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly21 : List Int := [7980064721811243415645674591094148900046671375849, -3839558216400117993162105458775720752857870944335075, 610739539776069979559701968059479349355074753788939079, -31164985836897985207076462885273308076280369430668371576, 690987914361350138759788612878107673563777756554403909845, -7179632852600538264248912644325914677326019231970490833245, 34064601962479076007566554867464682270681065717141275783536, -58147574309667456132878653769349229746851427801724003919291]
def capWitness21 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-890038921003, 56638420241638, -319169149385841, 281474976710656], [-352794334030, 5654806437298, -8144564810316], [273238810709399820612079137317400844392244969099466113097820138292847431060919286170001582625227567478, 198071476915986307550854430864811802510482935625232117421916132494877202814501734810327289059235]⟩
noncomputable def Fcap21 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly21 (t^2)
lemma Fcap21_expand (t : ℝ) : Fcap21 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1191914299775204278336351980333742888077445652173913 : ℝ) * G2 t + (5204071725084317340983746006436969922936480978260870 : ℝ) * G4 t + (12287040504758713169671271158301311990489130434782609 : ℝ) * G6 t + (2495383668418548417972232585766642388691471571906355 : ℝ) * G8 t + (2164126285853147895543637748811821740872352285395764 : ℝ) * G10 t + (679359838295730531429550055011591916631828316610925 : ℝ) * G12 t + (147668807680277330828816636927660437359445277361319 : ℝ) * G14 t := by
  unfold Fcap21 capPoly21 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap21 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1261 : ℝ) / 2511)) : N ≤ 307559552 := by
  apply spherical_bound_generic u hu Fcap21 99500000000000000000000000000000000000000000000000 307559552 (by norm_num)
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
    have hg1 : 0 ≤ (1191914299775204278336351980333742888077445652173913 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5204071725084317340983746006436969922936480978260870 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12287040504758713169671271158301311990489130434782609 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2495383668418548417972232585766642388691471571906355 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2164126285853147895543637748811821740872352285395764 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (679359838295730531429550055011591916631828316610925 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (147668807680277330828816636927660437359445277361319 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap21, capPoly21, CohnElkiesCert.polyEvalR]

theorem raw21 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120528 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 307559552 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120528 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap21 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly22 : List Int := [8069337288420258576460837130956628150017539307266, -3879325239913499473287872609218062448221126816397857, 616160306307506778149027004129106288219650316067831820, -31405452517379729554174326484674117476525972290295409459, 695626253382986452691092835703810775531587984553383272551, -7221723773618356436087998699095250963271111026517947172471, 34239216151836758267855911399528704423537437824056658840242, -58408847546240608232851784499683256806998417295258591171650]
def capWitness22 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-892847238154, 56723512440916, -319349779862075, 281474976710656], [-351805547991, 5635374869453, -8114052205281], [4518216233307499330492569853283778607731271162651877315224889370615729374421819545608283205658213028265984, 3254261677823863165571120370376904104453825315756297690170836926934206970459117123456498083018433467]⟩
noncomputable def Fcap22 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly22 (t^2)
lemma Fcap22_expand (t : ℝ) : Fcap22 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1193868808354520059884120912655540134595788043478261 : ℝ) * G2 t + (5215604734265274521970676015252652375594429347826087 : ℝ) * G4 t + (12319655152247426525244246358456818953804347826086957 : ℝ) * G6 t + (2503035164126307438018678821448897039611204013377926 : ℝ) * G8 t + (2171685215369152897240027137424634850543478260869565 : ℝ) * G10 t + (682050529077089411245997467700188508134754738015608 : ℝ) * G12 t + (148332324736346682234118501285741711663699400299850 : ℝ) * G14 t := by
  unfold Fcap22 capPoly22 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap22 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2523 : ℝ) / 5023)) : N ≤ 308809268 := by
  apply spherical_bound_generic u hu Fcap22 99500000000000000000000000000000000000000000000000 308809268 (by norm_num)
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
    have hg1 : 0 ≤ (1193868808354520059884120912655540134595788043478261 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5215604734265274521970676015252652375594429347826087 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12319655152247426525244246358456818953804347826086957 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2503035164126307438018678821448897039611204013377926 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2171685215369152897240027137424634850543478260869565 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (682050529077089411245997467700188508134754738015608 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (148332324736346682234118501285741711663699400299850 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap22, capPoly22, CohnElkiesCert.polyEvalR]

theorem raw22 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120552 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 308809268 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120552 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap22 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly23 : List Int := [8163925441865160064180050604768595480842811767201, -3921652320604688944766530095791956941474612753721930, 621959946583504185735323048262501635481979187689942281, -31663065424391675046412021388424605466830699734269932919, 700579748456490783289402087340035094103268565536964410052, -7266208278502287276339455233468739891924788619812784360078, 34420784369759213632073017682690268334956362150955975041281, -58675812577718960802927937749345069644094883710488670654382]
def capWitness23 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-896098251420, 56834621311201, -319650120686159, 281474976710656], [-350872914981, 5616278672287, -8081527837745], [16981335912296305962319925656997186793029706591940372224108054048614472375908321220724956954702610, 12156902877257465465948878761427137808663425247011351009261439938458626058658361291649208407]⟩
noncomputable def Fcap23 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly23 (t^2)
lemma Fcap23_expand (t : ℝ) : Fcap23 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1195754287595272928782556529926217120626698369565217 : ℝ) * G2 t + (5226525809056841393138039047303407088569972826086957 : ℝ) * G4 t + (12350581040739473436311211275017779806385869565217391 : ℝ) * G6 t + (2510391698250227103969175680026561520171404682274247 : ℝ) * G8 t + (2179099920999553753322648629961470962235228539576366 : ℝ) * G10 t + (684746946683536126504682311777818694694119286510591 : ℝ) * G12 t + (149010296403415548562331461179619845838799350324838 : ℝ) * G14 t := by
  unfold Fcap23 capPoly23 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap23 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((631 : ℝ) / 1256)) : N ≤ 310067355 := by
  apply spherical_bound_generic u hu Fcap23 99500000000000000000000000000000000000000000000000 310067355 (by norm_num)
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
    have hg1 : 0 ≤ (1195754287595272928782556529926217120626698369565217 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5226525809056841393138039047303407088569972826086957 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12350581040739473436311211275017779806385869565217391 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2510391698250227103969175680026561520171404682274247 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2179099920999553753322648629961470962235228539576366 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (684746946683536126504682311777818694694119286510591 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (149010296403415548562331461179619845838799350324838 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap23, capPoly23, CohnElkiesCert.polyEvalR]

theorem raw23 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120576 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 310067355 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120576 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap23 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly24 : List Int := [8255498539887457463392873888932191683558386071393, -3962331683307104740521445120450835168758065753783121, 627491314296088215287039996944065715039115057855737310, -31907974714306001237026285248372957413434771496463951882, 705296448925476459520387372727859337812970768221662263129, -7308957010853311596786246893833868003050101301512716924052, 34597956057751841820633023286583660722434193059720156857909, -58940732361617819815230135666741721931545213721264375687560]
def capWitness24 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-898915797944, 56919965092039, -319831041591385, 281474976710656], [-349886065666, 5596933319673, -8051186200213], [123498983867659696293522350898825179552445134044162316043231042337471303900949945732360, 87844144622131063569230036733589588466454892328119909057321007421750153850809932]⟩
noncomputable def Fcap24 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly24 (t^2)
lemma Fcap24_expand (t : ℝ) : Fcap24 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1197737064942351312508791401658369147259256114130435 : ℝ) * G2 t + (5238210246867018450638684241668037746263586956521739 : ℝ) * G4 t + (12383607892090865631041157504786615786345108695652174 : ℝ) * G6 t + (2518139203103672597015332617488593162102842809364548 : ℝ) * G8 t + (2186755179003754943721370154798628893185618729096990 : ℝ) * G10 t + (687473168868768692625024114032519966729375696767001 : ℝ) * G12 t + (149683074057233468771375518390859501889680159920040 : ℝ) * G14 t := by
  unfold Fcap24 capPoly24 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap24 {N : ℕ} (u : Fin N → Fin 47 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 311333883 := by
  apply spherical_bound_generic u hu Fcap24 99500000000000000000000000000000000000000000000000 311333883 (by norm_num)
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
    have hg1 : 0 ≤ (1197737064942351312508791401658369147259256114130435 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5238210246867018450638684241668037746263586956521739 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12383607892090865631041157504786615786345108695652174 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2518139203103672597015332617488593162102842809364548 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2186755179003754943721370154798628893185618729096990 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (687473168868768692625024114032519966729375696767001 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (149683074057233468771375518390859501889680159920040 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap24, capPoly24, CohnElkiesCert.polyEvalR]

theorem raw24 (N : ℕ) (u : Fin N → Fin 47 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120600 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 311333883 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120600 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap24 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end JointDZ.D47
