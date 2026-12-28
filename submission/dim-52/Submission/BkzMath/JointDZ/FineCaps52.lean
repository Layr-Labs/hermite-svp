import Submission.BkzMath.JointDZ.Harmonic52
open scoped BigOperators
namespace JointDZ.D52
set_option maxHeartbeats 2000000

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (f : ℝ → ℝ) (c : ℝ) (cap : ℕ) (hc : 0 < c)
    (hoff : ∀ i j, i ≠ j → f (∑ a, u i a * u j a) ≤ 0)
    (hlo : c * (N : ℝ)^2 ≤ ∑ i, ∑ j, f (∑ a, u i a * u j a))
    (hval : f 1 ≤ c * cap) : N ≤ cap := by
  classical
  have hup : (∑ i, ∑ j, f (∑ a, u i a * u j a)) ≤ (N : ℝ)*f 1 := by
    calc
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, if i=j then f 1 else 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases h : i=j
        · subst j
          simp only [if_true]
          have h1 : ∑ a, u i a * u i a = 1 := by simpa only [← pow_two] using hu i
          rw [h1]
        · simp only [h, if_false]
          exact hoff i j h
      _ = _ := by simp [mul_comm]
  have h := hlo.trans (hup.trans (mul_le_mul_of_nonneg_left hval (by positivity)))
  by_cases hN : N = 0
  · simp [hN]
  · have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hcN : 0 < c*(N : ℝ) := mul_pos hc hNp
    have h' : c*(N : ℝ)*(N : ℝ) ≤ c*(N : ℝ)*(cap : ℝ) := by nlinarith only [h]
    exact_mod_cast (le_of_mul_le_mul_left h' hcN)

noncomputable def Fcap0 (t : ℝ) : ℝ := (8455770554647505835721520526217236000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1002001 : ℝ) / 4004001)) * t^2 * (t^2 - ((587727 : ℝ) / 100000000))^2 * (t^2 - ((4461833 : ℝ) / 100000000))^2 * (t^2 - ((6179391 : ℝ) / 50000000))^2 * ((t^2 + ((-1718458715480119 : ℝ) / 2202200550000000))^2 + ((34379008286327209483620998838653 : ℝ) / 139024368189382005000000000000000))
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (731646269765757687043862039851397168434188900245564333046889487019060376633624488604474 : ℝ) + (9222700747704072270683527245993121273369625573105603262482659203535610674380604802925675 : ℝ) * G2 t + (44053598846462127427316717506295368868907571354337363821949509489901180067284975969321201 : ℝ) * G4 t + (114054505977833797289221219874064220378129025870033205110370407854283709232920808155000000 : ℝ) * G6 t + (25600029754099883977047551907232070654746748049213332380481992290214154209054687500000000 : ℝ) * G8 t + (8303610426107553488301699632399143797421441513128630530934467546568750000000000000000000 : ℝ) * G10 t + (4718820669920658848523693908967605124526792652705772892345847167968750000000000000000000 : ℝ) * G12 t + (2002162792927313797904602754528606362860689929773648925781250000000000000000000000000000 : ℝ) * G14 t + (0 : ℝ) * G16 t + (0 : ℝ) * G18 t + (3210986730431355156734011894226074218750000000000000000000000000000000000000000000000 : ℝ) * G20 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1001 : ℝ) / 2001)) : N ≤ 1774330920 := by
  apply spherical_bound u hu Fcap0 731646269765757687043862039851397168434188900245564333046889487019060376633624488604474 1774330920 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1002001 : ℝ) / 4004001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (8455770554647505835721520526217236000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (9222700747704072270683527245993121273369625573105603262482659203535610674380604802925675 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (44053598846462127427316717506295368868907571354337363821949509489901180067284975969321201 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (114054505977833797289221219874064220378129025870033205110370407854283709232920808155000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (25600029754099883977047551907232070654746748049213332380481992290214154209054687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (8303610426107553488301699632399143797421441513128630530934467546568750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4718820669920658848523693908967605124526792652705772892345847167968750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2002162792927313797904602754528606362860689929773648925781250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (3210986730431355156734011894226074218750000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (95372857992257766619394215955435000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((152893 : ℝ) / 25000000))^2 * (t^2 - ((4489587 : ℝ) / 100000000))^2 * (t^2 - ((12385207 : ℝ) / 100000000))^2 * ((t^2 + ((-39049578140817 : ℝ) / 50100050000000))^2 + ((53108668526294780969806289997 : ℝ) / 215861290860215000000000000000))
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (8114192814937542131586658254513069884163824352256151269971574580421656174272121843658 : ℝ) + (102483619107621316390479209797361811089927258868196982926820586921364120485083726013475 : ℝ) * G2 t + (490103699511911726109016779078972372871899399957684607717392964902916186074379541669817 : ℝ) * G4 t + (1270231713000002373512079268315530729344397796094948328410148922260228419370989812500000 : ℝ) * G6 t + (285427707514335944386213569684908846231709754107041080193225222283693193408203125000000 : ℝ) * G8 t + (92696198498696675695512323387805562497675350939509789993631814051269531250000000000000 : ℝ) * G10 t + (52753237351971145429776751644857469166527288703457750200149536132812500000000000000000 : ℝ) * G12 t + (22420528539335909932101123219750399472156510856845397949218750000000000000000000000000 : ℝ) * G14 t + (0 : ℝ) * G16 t + (0 : ℝ) * G18 t + (36216803599068319017228136062622070312500000000000000000000000000000000000000000000 : ℝ) * G20 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 1795694473 := by
  apply spherical_bound u hu Fcap1 8114192814937542131586658254513069884163824352256151269971574580421656174272121843658 1795694473 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (95372857992257766619394215955435000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (102483619107621316390479209797361811089927258868196982926820586921364120485083726013475 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (490103699511911726109016779078972372871899399957684607717392964902916186074379541669817 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1270231713000002373512079268315530729344397796094948328410148922260228419370989812500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (285427707514335944386213569684908846231709754107041080193225222283693193408203125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (92696198498696675695512323387805562497675350939509789993631814051269531250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (52753237351971145429776751644857469166527288703457750200149536132812500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (22420528539335909932101123219750399472156510856845397949218750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (36216803599068319017228136062622070312500000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (33671984862663208548213199892551632500000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1006009 : ℝ) / 4012009)) * t^2 * (t^2 - ((158779 : ℝ) / 25000000))^2 * (t^2 - ((2257659 : ℝ) / 50000000))^2 * (t^2 - ((12411661 : ℝ) / 100000000))^2 * ((t^2 + ((-687180724462519 : ℝ) / 882641980000000))^2 + ((102513072951513214906813790416509 : ℝ) / 418743064861347215000000000000000))
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (2817089984832979113003303427594801490624701118643457094892400872760456477023059761712354 : ℝ) + (35654529686067252558119287375091518617882838715439513273843522342171199749207223009507175 : ℝ) * G2 t + (170715010942645465571812348767199782432509023193921274665539656760204591735466066735294821 : ℝ) * G4 t + (442927384098102653557815340051188789286287031648983710328573886535064260571514325362500000 : ℝ) * G6 t + (99638836991678255930822263022595214649710232678876701263150449347836516740908203125000000 : ℝ) * G8 t + (32398793923455695468239049806465928537452679509161182689453141465013916015625000000000000 : ℝ) * G10 t + (18464087184169724028164118719830132801554230862881766507786036682128906250000000000000000 : ℝ) * G12 t + (7860330232921817689153287026412353876974285952185436706542968750000000000000000000000000 : ℝ) * G14 t + (0 : ℝ) * G16 t + (0 : ℝ) * G18 t + (12786569347233690459515605540275573730468750000000000000000000000000000000000000000000 : ℝ) * G20 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1003 : ℝ) / 2003)) : N ≤ 1817393515 := by
  apply spherical_bound u hu Fcap2 2817089984832979113003303427594801490624701118643457094892400872760456477023059761712354 1817393515 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1006009 : ℝ) / 4012009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (33671984862663208548213199892551632500000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (35654529686067252558119287375091518617882838715439513273843522342171199749207223009507175 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (170715010942645465571812348767199782432509023193921274665539656760204591735466066735294821 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (442927384098102653557815340051188789286287031648983710328573886535064260571514325362500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (99638836991678255930822263022595214649710232678876701263150449347836516740908203125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (32398793923455695468239049806465928537452679509161182689453141465013916015625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (18464087184169724028164118719830132801554230862881766507786036682128906250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (7860330232921817689153287026412353876974285952185436706542968750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (12786569347233690459515605540275573730468750000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (154600412732311215434844327232359375000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((20547 : ℝ) / 3125000))^2 * (t^2 - ((227057 : ℝ) / 5000000))^2 * (t^2 - ((2487629 : ℝ) / 20000000))^2 * ((t^2 + ((-214717769066321 : ℝ) / 276101100000000))^2 + ((133090695047232889460201942981 : ℝ) / 546328024852005000000000000000))
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (12719281537053312553597981107098873229570400875193739676638504016481857457536434 : ℝ) + (161328372885938887975171813755802349983017516810581747045973982614550165847237925 : ℝ) * G2 t + (773383250983612280837987543996441387541922872791369394248997948108269139293763991 : ℝ) * G4 t + (2008731003908346132942003687987677766269717215737466913053932674316812751070078125 : ℝ) * G6 t + (452376545871761092065343386113413503902435307959229252577676159025369085693359375 : ℝ) * G8 t + (147276343082266684259569190739406102481380626605579835962672639511108398437500000 : ℝ) * G10 t + (84050658656819679227620504626730432458414109122724545860280990600585937500000000 : ℝ) * G12 t + (35839843587309747910892479816537571188476039784089088439941406250000000000000000 : ℝ) * G14 t + (0 : ℝ) * G16 t + (0 : ℝ) * G18 t + (58707822142810757116101175546646118164062500000000000000000000000000000000000 : ℝ) * G20 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 1839436384 := by
  apply spherical_bound u hu Fcap3 12719281537053312553597981107098873229570400875193739676638504016481857457536434 1839436384 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (154600412732311215434844327232359375000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (161328372885938887975171813755802349983017516810581747045973982614550165847237925 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (773383250983612280837987543996441387541922872791369394248997948108269139293763991 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2008731003908346132942003687987677766269717215737466913053932674316812751070078125 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (452376545871761092065343386113413503902435307959229252577676159025369085693359375 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (147276343082266684259569190739406102481380626605579835962672639511108398437500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (84050658656819679227620504626730432458414109122724545860280990600585937500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (35839843587309747910892479816537571188476039784089088439941406250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (58707822142810757116101175546646118164062500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (13007699872021645583512215851355000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((40401 : ℝ) / 160801)) * t^2 * (t^2 - ((679471 : ℝ) / 100000000))^2 * (t^2 - ((1141763 : ℝ) / 25000000))^2 * (t^2 - ((12464659 : ℝ) / 100000000))^2 * ((t^2 + ((-68701451977699 : ℝ) / 88440550000000))^2 + ((6522584629495227516478788037 : ℝ) / 26906754242000600000000000000))
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (1052354100639401924980890341803468529321331538762735035467893943513514102484270160954 : ℝ) + (13377030768998718417823225455136840380508330697595132397329065233388037706355690737275 : ℝ) * G2 t + (64205440626234355316904195789286771115713498372914897558101407839175744566468483076321 : ℝ) * G4 t + (166941768773489934392454444959406664002555780442354185775686759332046586929393937500000 : ℝ) * G6 t + (37637875280121243024762901689092923466723359411947697558264743965127128173828125000000 : ℝ) * G8 t + (12268461659341036362793994862185840854249945503580455763997585119628906250000000000000 : ℝ) * G10 t + (7011429211079134067407842323492514629029692092317495265286254882812500000000000000000 : ℝ) * G12 t + (2994625636135725876469324338657603678680493309141540527343750000000000000000000000000 : ℝ) * G14 t + (0 : ℝ) * G16 t + (0 : ℝ) * G18 t + (4939532288933577498730974197387695312500000000000000000000000000000000000000000000 : ℝ) * G20 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((201 : ℝ) / 401)) : N ≤ 1861831643 := by
  apply spherical_bound u hu Fcap4 1052354100639401924980890341803468529321331538762735035467893943513514102484270160954 1861831643 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((40401 : ℝ) / 160801) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (13007699872021645583512215851355000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (13377030768998718417823225455136840380508330697595132397329065233388037706355690737275 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (64205440626234355316904195789286771115713498372914897558101407839175744566468483076321 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (166941768773489934392454444959406664002555780442354185775686759332046586929393937500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (37637875280121243024762901689092923466723359411947697558264743965127128173828125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12268461659341036362793994862185840854249945503580455763997585119628906250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (7011429211079134067407842323492514629029692092317495265286254882812500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2994625636135725876469324338657603678680493309141540527343750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (4939532288933577498730974197387695312500000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (4246964266066141086643437494293060000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((700983 : ℝ) / 100000000))^2 * (t^2 - ((2296527 : ℝ) / 50000000))^2 * (t^2 - ((12491203 : ℝ) / 100000000))^2 * ((t^2 + ((-21466687773031 : ℝ) / 27665247500000))^2 + ((6351155681349263599140850865101 : ℝ) / 26328587621727215000000000000000))
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (337861937959562091313800111964166461837509857777817459449751652416057890571387926288482 : ℝ) + (4304309387996181448513045768886066500797613545941488004297022847848575269990021093972775 : ℝ) * G2 t + (20684494161891661200591012726101696105843207199999777926002163490426013117237834092684293 : ℝ) * G4 t + (53839897630062784409708199904696124615596010883976179144904435677418940253795763425000000 : ℝ) * G6 t + (12151942459323132638704882673313464159393055725855275602169592089981257698710937500000000 : ℝ) * G8 t + (3965903601226332679433078720576195898560834146970219235412955318888671875000000000000000 : ℝ) * G10 t + (2269687261769986162100347501165904374041068382754263911739587402343750000000000000000000 : ℝ) * G12 t + (970983480760584003514095975284599926184973204639368896484375000000000000000000000000000 : ℝ) * G14 t + (0 : ℝ) * G16 t + (0 : ℝ) * G18 t + (1612738403297770080496563682556152343750000000000000000000000000000000000000000000000 : ℝ) * G20 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 1884588160 := by
  apply spherical_bound u hu Fcap5 337861937959562091313800111964166461837509857777817459449751652416057890571387926288482 1884588160 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (4246964266066141086643437494293060000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (4304309387996181448513045768886066500797613545941488004297022847848575269990021093972775 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (20684494161891661200591012726101696105843207199999777926002163490426013117237834092684293 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (53839897630062784409708199904696124615596010883976179144904435677418940253795763425000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (12151942459323132638704882673313464159393055725855275602169592089981257698710937500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (3965903601226332679433078720576195898560834146970219235412955318888671875000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2269687261769986162100347501165904374041068382754263911739587402343750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (970983480760584003514095975284599926184973204639368896484375000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (1612738403297770080496563682556152343750000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (301978750253092376313182257687438368000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1014049 : ℝ) / 4028049)) * t^2 * (t^2 - ((721143 : ℝ) / 100000000))^2 * (t^2 - ((4619147 : ℝ) / 100000000))^2 * (t^2 - ((12517777 : ℝ) / 100000000))^2 * ((t^2 + ((-3434316379365887 : ℝ) / 4430853900000000))^2 + ((16888130917718803790312638769269 : ℝ) / 70349670847937002500000000000000))
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (23623700763032570983305821926807746929892555971621411474593141522592357759231197765776934 : ℝ) + (301657214498482913510106860144722975484256138702302346358566880780900769087139496865609925 : ℝ) * G2 t + (1451405807548752622339735798724484594694334661287635879320937818376293981115978526739832991 : ℝ) * G4 t + (3781941419680691490680470291527617989566122790310693131245005139417266745624820227640000000 : ℝ) * G6 t + (854548777580952556351099035092868504703965025777740536178307182866931239405250000000000000 : ℝ) * G8 t + (279230490533239127751555288853068480605536780894852050940986538366987500000000000000000000 : ℝ) * G10 t + (160026185812396245571875670933131370912301864693391677799493242187500000000000000000000000 : ℝ) * G12 t + (68571215017415859367270359913639013257686171419982902343750000000000000000000000000000000 : ℝ) * G14 t + (0 : ℝ) * G16 t + (0 : ℝ) * G18 t + (114673139918866384800154762390136718750000000000000000000000000000000000000000000000000 : ℝ) * G20 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1007 : ℝ) / 2007)) : N ≤ 1907715099 := by
  apply spherical_bound u hu Fcap6 23623700763032570983305821926807746929892555971621411474593141522592357759231197765776934 1907715099 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1014049 : ℝ) / 4028049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (301978750253092376313182257687438368000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (301657214498482913510106860144722975484256138702302346358566880780900769087139496865609925 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1451405807548752622339735798724484594694334661287635879320937818376293981115978526739832991 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3781941419680691490680470291527617989566122790310693131245005139417266745624820227640000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (854548777580952556351099035092868504703965025777740536178307182866931239405250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (279230490533239127751555288853068480605536780894852050940986538366987500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (160026185812396245571875670933131370912301864693391677799493242187500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (68571215017415859367270359913639013257686171419982902343750000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (114673139918866384800154762390136718750000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (834459617802462580172659727312000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((74161 : ℝ) / 10000000))^2 * (t^2 - ((464533 : ℝ) / 10000000))^2 * (t^2 - ((12544381 : ℝ) / 100000000))^2 * ((t^2 + ((-53655284802469 : ℝ) / 69301100000000))^2 + ((24666877376936349062895322003 : ℝ) / 103256812916015000000000000000))
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (64188518767570725450494302521330562250741518390510728766066969970212832395314982 : ℝ) + (821537741401533190975972223464165761803090419692355673515912258693738533684691775 : ℝ) * G2 t + (3957628248999755316173927528009906310715269226456736037165633103519816900119376793 : ℝ) * G4 t + (10323503926612874644657721794222371999847796470062984010472385247780956823830000000 : ℝ) * G6 t + (2335230423213285442878959334402912258717297693258738302444908559622809375000000000 : ℝ) * G8 t + (763986489475208250684347068675574976646246849240434163363334671875000000000000000 : ℝ) * G10 t + (438449170243460971152926041886754984506542426257093900908203125000000000000000000 : ℝ) * G12 t + (188181565193189668393073481485596593261724217327148437500000000000000000000000000 : ℝ) * G14 t + (0 : ℝ) * G16 t + (0 : ℝ) * G18 t + (316876947231241995328094482421875000000000000000000000000000000000000000000000 : ℝ) * G20 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 1931221987 := by
  apply spherical_bound u hu Fcap7 64188518767570725450494302521330562250741518390510728766066969970212832395314982 1931221987 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (834459617802462580172659727312000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (821537741401533190975972223464165761803090419692355673515912258693738533684691775 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3957628248999755316173927528009906310715269226456736037165633103519816900119376793 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10323503926612874644657721794222371999847796470062984010472385247780956823830000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2335230423213285442878959334402912258717297693258738302444908559622809375000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (763986489475208250684347068675574976646246849240434163363334671875000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (438449170243460971152926041886754984506542426257093900908203125000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (188181565193189668393073481485596593261724217327148437500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (316876947231241995328094482421875000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (770586243260225649248593842448336128000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1018081 : ℝ) / 4036081)) * t^2 * (t^2 - ((760627 : ℝ) / 100000000))^2 * (t^2 - ((934321 : ℝ) / 20000000))^2 * (t^2 - ((2514203 : ℝ) / 20000000))^2 * ((t^2 + ((-3433613442794923 : ℝ) / 4439689100000000))^2 + ((50375055497518211384024547516151 : ℝ) / 211891522525082207500000000000000))
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (58286309566822556415351122150775983265457703062077857128541577009367047602410011168278 : ℝ) + (747789934065117608831566190071774738876192369805754488777945308968512688242902583419725 : ℝ) * G2 t + (3606818448790346902038804377556744735438178558883433616751926242430384202930690612251447 : ℝ) * G4 t + (9418530456999374263662867529578025118364118902346090899015522633974889729440198040000000 : ℝ) * G6 t + (2132875403660642525255555243702108725414878454423725041309967884666164452450000000000000 : ℝ) * G8 t + (698633448930968046263951956472832617553107112901979839857735881269500000000000000000000 : ℝ) * G10 t + (401499540981179467491696501248301350609317066052371409785984687500000000000000000000000 : ℝ) * G12 t + (172601568410737037302098218426532537676760245147535718750000000000000000000000000000000 : ℝ) * G14 t + (0 : ℝ) * G16 t + (0 : ℝ) * G18 t + (292621729240461905861138573730468750000000000000000000000000000000000000000000000000 : ℝ) * G20 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1009 : ℝ) / 2009)) : N ≤ 1955118683 := by
  apply spherical_bound u hu Fcap8 58286309566822556415351122150775983265457703062077857128541577009367047602410011168278 1955118683 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1018081 : ℝ) / 4036081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (770586243260225649248593842448336128000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (747789934065117608831566190071774738876192369805754488777945308968512688242902583419725 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3606818448790346902038804377556744735438178558883433616751926242430384202930690612251447 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (9418530456999374263662867529578025118364118902346090899015522633974889729440198040000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2132875403660642525255555243702108725414878454423725041309967884666164452450000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (698633448930968046263951956472832617553107112901979839857735881269500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (401499540981179467491696501248301350609317066052371409785984687500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (172601568410737037302098218426532537676760245147535718750000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (292621729240461905861138573730468750000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (24017110694703772364800985128968022763729095458984375000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((6093 : ℝ) / 781250))^2 * (t^2 - ((293487 : ℝ) / 6250000))^2 * (t^2 - ((196783 : ℝ) / 1562500))^2 * ((t^2 + ((-2145951003557 : ℝ) / 2777568750000))^2 + ((13085216464225369495794749 : ℝ) / 55290031820332031250000000))
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (1786742642309357997210416153454256613084812276850190597624371228367973384 : ℝ) + (22984419071378224293138403628983269260168927895000250770637254725734082475 : ℝ) * G2 t + (111011616341032360908273392117704471361417386965015632295502709949464546591 : ℝ) * G4 t + (290210484427238323378334680065184290112839821233840148865734621526561328125 : ℝ) * G6 t + (65791578510394355867024222879242658430921940126981967962588535614013671875 : ℝ) * G8 t + (21575416470510530275632792061218531088856622486522956458270549774169921875 : ℝ) * G10 t + (12415358062055137810506429517224248059893406947563192807137966156005859375 : ℝ) * G12 t + (5345289432917569025926677401460142764579573122318834066390991210937500000 : ℝ) * G14 t + (0 : ℝ) * G16 t + (0 : ℝ) * G18 t + (9120236085593458831658475460812951496336609125137329101562500000000000 : ℝ) * G20 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 52 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 1979414936 := by
  apply spherical_bound u hu Fcap9 1786742642309357997210416153454256613084812276850190597624371228367973384 1979414936 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (24017110694703772364800985128968022763729095458984375000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (22984419071378224293138403628983269260168927895000250770637254725734082475 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (111011616341032360908273392117704471361417386965015632295502709949464546591 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (290210484427238323378334680065184290112839821233840148865734621526561328125 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (65791578510394355867024222879242658430921940126981967962588535614013671875 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (21575416470510530275632792061218531088856622486522956458270549774169921875 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (12415358062055137810506429517224248059893406947563192807137966156005859375 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (5345289432917569025926677401460142764579573122318834066390991210937500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (9120236085593458831658475460812951496336609125137329101562500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap9]

end JointDZ.D52
