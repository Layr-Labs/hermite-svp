import Submission.BkzMath.JointDZ.Harmonic49
import Submission.BkzMath.JointDZ.CapCore

open scoped BigOperators
open Finsupp MvPolynomial
open HermiteSVP.Bkz
namespace JointDZ.D49
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def capPoly0 : List Int := [15204316095165553509196343867675308769444185409306, -7283542118108385225598540552267340864714991543944641, 1121630460383554840681065803609465625199672924955975818, -56022449655048463777006973506706568332608034924849042200, 1222271699093804876122178606998593695494688052608345006991, -12561998630119823483727476291957942918799389367816236221104, 59199007521595358130956176575630103948015819564176531618089, -100799573007411596672796002871060736791384174449233927411539]
def capWitness0 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1014615439197, 60513309911116, -328376577441240, 281474976710656], [-285807918110, 4462352726960, -6316156421723], [6635537384366524392284876809065310065524773677545625729103574264522062306251242622205233014459556624269312, 3060305345258175241588755478198966239400129845049846628275203955625841495928414748983752780388852634]⟩
noncomputable def Fcap0 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly0 (t^2)
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1364292742247481271533615654334425926208496093750000 : ℝ) * G2 t + (6236913474633753139642067253589630126953125000000000 : ℝ) * G4 t + (15231918952657243398089821522052471454326923076923077 : ℝ) * G6 t + (3188693874886040038500840847308819110576923076923077 : ℝ) * G8 t + (19939422199245417663732018226232284154647435897435897 : ℝ) * G10 t + (921725259469700332856173013607871732703359858532272 : ℝ) * G12 t + (206892624995250935519963388698767884937739463601533 : ℝ) * G14 t := by
  unfold Fcap0 capPoly0 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 532615081 := by
  apply spherical_bound_generic u hu Fcap0 99500000000000000000000000000000000000000000000000 532615081 (by norm_num)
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
    have hg1 : 0 ≤ (1364292742247481271533615654334425926208496093750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6236913474633753139642067253589630126953125000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15231918952657243398089821522052471454326923076923077 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3188693874886040038500840847308819110576923076923077 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (19939422199245417663732018226232284154647435897435897 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (921725259469700332856173013607871732703359858532272 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (206892624995250935519963388698767884937739463601533 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap0, capPoly0, CohnElkiesCert.polyEvalR]

theorem raw0 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120024 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 532615081 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120024 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly1 : List Int := [15346514603651366024240555817844890191988575398803, -7350699450548034579587802761141018655986656595957199, 1131411161332337682039908625047149961759936588196367197, -56473880116563425655072314635626236105822476882554076671, 1231292146464648250883215075046386193147002157474966024228, -12646535481297540800585816266421956577520260865661005000568, 59561069211695141273332494123699678771797267869971458144935, -101359582368606044464572429812202850977579752604166829069061]
def capWitness1 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1015797479595, 60568617666199, -328528023085371, 281474976710656], [-284696648827, 4444014697779, -6288459541158], [409284194087876335354581628218477568440826178011694211366253836478899289152116593384862100803660831028, 187309796543860244719731961185360308089399702022634971076134081668545714958374344889834572263998]⟩
noncomputable def Fcap1 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly1 (t^2)
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1367795744419167884113145798134307066599527994791667 : ℝ) * G2 t + (6257280143215390125988051295280456542968750000000000 : ℝ) * G4 t + (15288877212046119474017849335303673377403846153846154 : ℝ) * G6 t + (3201979721704442959485782517327202690972222222222222 : ℝ) * G8 t + (20031094950279735852606021440946138822115384615384615 : ℝ) * G10 t + (926385979549909380258816095920498659924845269672856 : ℝ) * G12 t + (208042052550374743683884541193644205729166666666667 : ℝ) * G14 t := by
  unfold Fcap1 capPoly1 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 535367903 := by
  apply spherical_bound_generic u hu Fcap1 99500000000000000000000000000000000000000000000000 535367903 (by norm_num)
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
    have hg1 : 0 ≤ (1367795744419167884113145798134307066599527994791667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6257280143215390125988051295280456542968750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15288877212046119474017849335303673377403846153846154 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3201979721704442959485782517327202690972222222222222 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20031094950279735852606021440946138822115384615384615 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (926385979549909380258816095920498659924845269672856 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (208042052550374743683884541193644205729166666666667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap1, capPoly1, CohnElkiesCert.polyEvalR]

theorem raw1 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120048 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 535367903 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120048 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly2 : List Int := [15527120886906076916033901393696078735105718958766, -7428979701895531674252368636329214855617197525621341, 1141898399834603839585147278601314127006047319389318272, -56944186248564108302528426557653415693797815969155316595, 1240559743665062913443378200217450528192150064624502754614, -12732718094059515679454756766857429482470983746408187420643, 59928400156943722354829099726902456575883302652059687152588, -101925945404941341046009096093975378635742655202346980365181]
def capWitness2 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1018260517386, 60631607148712, -328686211409489, 281474976710656], [-283721091803, 4426550062479, -6261598376858], [6776513496422377525956531580334872942484078739409407597865419934544769923475629779086565643271907904651264, 3077484397175202958113674784790764998851530207058160254082041082898958960126100421435941494737276411]⟩
noncomputable def Fcap2 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly2 (t^2)
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1371318889341078772758919512853026390075683593750000 : ℝ) * G2 t + (6277715981874383032845798879861831665039062500000000 : ℝ) * G4 t + (15346066964745587029028683900833129882812500000000000 : ℝ) * G6 t + (3215329258361883710889395145948795851139601139601140 : ℝ) * G8 t + (20123330492050538454443598404908791566506410256410256 : ℝ) * G10 t + (931083469740428660636410367478320916915340406719717 : ℝ) * G12 t + (209204521118362372432446456960334631675047892720307 : ℝ) * G14 t := by
  unfold Fcap2 capPoly2 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 538145863 := by
  apply spherical_bound_generic u hu Fcap2 99500000000000000000000000000000000000000000000000 538145863 (by norm_num)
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
    have hg1 : 0 ≤ (1371318889341078772758919512853026390075683593750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6277715981874383032845798879861831665039062500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15346066964745587029028683900833129882812500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3215329258361883710889395145948795851139601139601140 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20123330492050538454443598404908791566506410256410256 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (931083469740428660636410367478320916915340406719717 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (209204521118362372432446456960334631675047892720307 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap2, capPoly2, CohnElkiesCert.polyEvalR]

theorem raw2 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120072 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 538145863 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120072 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly3 : List Int := [15673002898040362367888321835715669535831684142902, -7497759270705450181647113193041430069850041316105267, 1151899616248300357090429588987646010151803229995568824, -57405261094937892650199637246270675839065205478190427885, 1249764186517184386861470963415049396360865603356176129857, -12818914062186996935163514190835171732409247036637941800154, 60297355558474075226395178391773011035846110961446387822325, -102496397439098201689209149645505851255979574503113052953642]
def capWitness3 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1019443082704, 60687011343303, -328837818607094, 281474976710656], [-282612513255, 4408277250337, -6234025960482], [25512372992604798655948683728397436056934690540635073105065408766271367792483606208755238750269990, 11496646161693573136684897080747924381948735136694579531759236028884943678489864325275687189]⟩
noncomputable def Fcap3 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly3 (t^2)
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1374889613567773238855806994251906871795654296875000 : ℝ) * G2 t + (6298459187090958948829211294651031494140625000000000 : ℝ) * G4 t + (15404055749059815962727253253643329326923076923076923 : ℝ) * G6 t + (3228853528493515098403789039350982405181623931623932 : ℝ) * G8 t + (20216652717444603928388693393805088141025641025641026 : ℝ) * G10 t + (935829127017882813977046312219162729332449160035367 : ℝ) * G12 t + (210375382415283893072670789514008152987308429118774 : ℝ) * G14 t := by
  unfold Fcap3 capPoly3 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 540949273 := by
  apply spherical_bound_generic u hu Fcap3 99500000000000000000000000000000000000000000000000 540949273 (by norm_num)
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
    have hg1 : 0 ≤ (1374889613567773238855806994251906871795654296875000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6298459187090958948829211294651031494140625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15404055749059815962727253253643329326923076923076923 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3228853528493515098403789039350982405181623931623932 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20216652717444603928388693393805088141025641025641026 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (935829127017882813977046312219162729332449160035367 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (210375382415283893072670789514008152987308429118774 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap3, capPoly3, CohnElkiesCert.polyEvalR]

theorem raw3 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120096 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 540949273 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120096 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap3 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly4 : List Int := [15858133709020492860581482803519119482305549031709, -7577887411803821287296383873209934043022325903438644, 1162621313546027430764963978562792809776173486774303645, -57885582879192694525602592272633290124532105775372516635, 1259220763469317963168338173886014291141388961802504460220, -12906790766031836969865336826863302581611720994971366204149, 60671701525404400540060071333514890451540892151580709810614, -103073365127589805925433639699229221234376403107040453888360]
def capWitness4 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1021910144839, 60750109969742, -328996173027767, 281474976710656], [-281638652351, 4390870513791, -6207281510781], [1133934208643928545380491094037527743769919062650547271249973981996502539374810102118512306142468, 507044322435913691472266120957183897076735897469540872218614319770504397928607086414532041]⟩
noncomputable def Fcap4 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly4 (t^2)
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1378481526175023930136376293376088142395019531250000 : ℝ) * G2 t + (6319276100218199644587002694606781005859375000000000 : ℝ) * G4 t + (15462288451958582020149781153752253605769230769230769 : ℝ) * G6 t + (3242444339388300050474554724842734486289173789173789 : ℝ) * G8 t + (20310558239282414806672395803989508213141025641025641 : ℝ) * G10 t + (940612672441659206409208232802063042246905393457118 : ℝ) * G12 t + (211559617189777364028382232819480457525143678160920 : ℝ) * G14 t := by
  unfold Fcap4 capPoly4 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 543778534 := by
  apply spherical_bound_generic u hu Fcap4 99500000000000000000000000000000000000000000000000 543778534 (by norm_num)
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
    have hg1 : 0 ≤ (1378481526175023930136376293376088142395019531250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6319276100218199644587002694606781005859375000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15462288451958582020149781153752253605769230769230769 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3242444339388300050474554724842734486289173789173789 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20310558239282414806672395803989508213141025641025641 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (940612672441659206409208232802063042246905393457118 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (211559617189777364028382232819480457525143678160920 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap4, capPoly4, CohnElkiesCert.polyEvalR]

theorem raw4 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120120 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 543778534 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120120 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap4 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly5 : List Int := [16007816373903786625227921753803379515297392494659, -7648338895423562053564809964709818328055807035509964, 1172849582470198567263681614881827702678272304652976916, -58356582597164016096709508008567625675937822354848466666, 1268614488917419731379959504061037904563429360540083930241, -12994693214090044650866134204612723712263436153017242614228, 61047746963553401058431946934768180737550231232040220671879, -103654557360388376439532921408656342276211442618534465958373]
def capWitness5 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1023093277627, 60805610852274, -329147942012305, 281474976710656], [-280532712883, 4372661925188, -6179831921571], [426921851362707338721459891460489268050251873976554265614222667382153350301458655554521927415680754580, 189417781673012521731809598709871954189763197416757000284499899027168429487454480813664193507930]⟩
noncomputable def Fcap5 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly5 (t^2)
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1382121962355671721904097163739303747812906901041667 : ℝ) * G2 t + (6340406806781961677188519388437271118164062500000000 : ℝ) * G4 t + (15521337578607700169623757784183208759014423076923077 : ℝ) * G6 t + (3256213890296973200498992561275123530982905982905983 : ℝ) * G8 t + (20405577131214395660954790237622383313301282051282051 : ℝ) * G10 t + (945445688081029480385777699430888991351679929266136 : ℝ) * G12 t + (212752522904384963551600431573802027209051724137931 : ℝ) * G14 t := by
  unfold Fcap5 capPoly5 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 546633975 := by
  apply spherical_bound_generic u hu Fcap5 99500000000000000000000000000000000000000000000000 546633975 (by norm_num)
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
    have hg1 : 0 ≤ (1382121962355671721904097163739303747812906901041667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6340406806781961677188519388437271118164062500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15521337578607700169623757784183208759014423076923077 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3256213890296973200498992561275123530982905982905983 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20405577131214395660954790237622383313301282051282051 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (945445688081029480385777699430888991351679929266136 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (212752522904384963551600431573802027209051724137931 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap5, capPoly5, CohnElkiesCert.polyEvalR]

theorem raw5 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120144 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 546633975 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120144 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap5 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly6 : List Int := [16210847200908019496803649991490140810545915610569, -7736592455625796285248987121603228697105502904263220, 1184671911933700894795090576725488491828484483219115396, -58877743267228786590109565861172544451450385751301692767, 1278679225175647338138837915348308659546126292489440686372, -13086751599382346037052700231815206593480603448275875482977, 61435123908158304578339648914748224718817349137931073723314, -104246193833574694612031687457842388372311646910919579430463]
def capWitness6 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1026083792897, 60895996488049, -329334645960046, 281474976710656], [-279569074539, 4355024243520, -6153009208977], [7068141070723920270947688062721432104686365148239661033256557529490511703596177236813818533078780326445056, 3112111442200332870672874259040231881999466363937639826960241934234095657056005704173603619490524633]⟩
noncomputable def Fcap6 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly6 (t^2)
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1385742684490279922708092878262201944986979166666667 : ℝ) * G2 t + (6361216193135321191221009939908981323242187500000000 : ℝ) * G4 t + (15579618874247151744874337544808020958533653846153846 : ℝ) * G6 t + (3269860992697123113085656424193640380163817663817664 : ℝ) * G8 t + (20500280189635728348571902666336450821314102564102564 : ℝ) * G10 t + (950302116410414941294347681269826981791556145004421 : ℝ) * G12 t + (213966865577954121854627269437943381824712643678161 : ℝ) * G14 t := by
  unfold Fcap6 capPoly6 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 549516011 := by
  apply spherical_bound_generic u hu Fcap6 99500000000000000000000000000000000000000000000000 549516011 (by norm_num)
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
    have hg1 : 0 ≤ (1385742684490279922708092878262201944986979166666667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6361216193135321191221009939908981323242187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15579618874247151744874337544808020958533653846153846 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3269860992697123113085656424193640380163817663817664 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20500280189635728348571902666336450821314102564102564 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (950302116410414941294347681269826981791556145004421 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (213966865577954121854627269437943381824712643678161 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap6, capPoly6, CohnElkiesCert.polyEvalR]

theorem raw6 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120168 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 549516011 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120168 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap6 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly7 : List Int := [16364579507413002255901329737932136993603079102809, -7808824531247670133971256984260344226581196101501363, 1195141494367972074888515605371925214592629816902405886, -59359204862718127223613013152257435119670879537527324925, 1288270791776787438806345492485379619956285900352433055666, -13176426309485936769713254929145519760833389457614909729870, 61818499373893972307648488554132966702925291097940555745996, -104838455987339006879608769289135818737220033375239428134343]
def capWitness7 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1027267873681, 60951616856456, -329486587400236, 281474976710656], [-278465698986, 4336880858822, -6125682647447], [26612278844749362067716718712968531119908048842197120754577107021692031292079478488547443526106505, 11625977406701802120790427184733662336739447405717399775285395743057467178805966151154364626]⟩
noncomputable def Fcap7 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly7 (t^2)
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1389454967117921076654359543075164159138997395833333 : ℝ) * G2 t + (6382744229191546764923259615898132324218750000000000 : ℝ) * G4 t + (15639754385079448603881666293511023888221153846153846 : ℝ) * G6 t + (3283881906975371059311548529187498608885327635327635 : ℝ) * G8 t + (20597038876893911480855865356249686999198717948717949 : ℝ) * G10 t + (955224862612476684589508779274479253011715296198055 : ℝ) * G12 t + (215182492470229050132064184466541041816331417624521 : ℝ) * G14 t := by
  unfold Fcap7 capPoly7 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 552424965 := by
  apply spherical_bound_generic u hu Fcap7 99500000000000000000000000000000000000000000000000 552424965 (by norm_num)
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
    have hg1 : 0 ≤ (1389454967117921076654359543075164159138997395833333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6382744229191546764923259615898132324218750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15639754385079448603881666293511023888221153846153846 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3283881906975371059311548529187498608885327635327635 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20597038876893911480855865356249686999198717948717949 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (955224862612476684589508779274479253011715296198055 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (215182492470229050132064184466541041816331417624521 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap7, capPoly7, CohnElkiesCert.polyEvalR]

theorem raw7 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120192 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 552424965 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120192 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap7 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly8 : List Int := [16559343144755312547647797307511018458301841375321, -7892882864493551584210940396921642022910972090785995, 1206360988399142888635225147870774118730953721356459609, -59860695755156204472084902126280939851883223886186948136, 1298125000047161571919096416766955747341100166396500471915, -13267855630905077163189925231981551510164107399425284897571, 62207522388551207633523009110855873517149709650383155534499, -105437578006247699792854023126749700056638754190613052953642]
def capWitness8 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1029744081760, 61014957647674, -329645284978367, 281474976710656], [-277495039199, 4319588534896, -6099168184884], [7219910405554691368310260215122172951968792539441852323314133753315823948124461127501992678759276342214656, 3129560304734443823519551904804359913787941538247983141602937512585728078713172424396397263502144433]⟩
noncomputable def Fcap8 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly8 (t^2)
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1393190676847638798108164337463676929473876953125000 : ℝ) * G2 t + (6404355742006987384229432791471481323242187500000000 : ℝ) * G4 t + (15700160547075213868923198718291062575120192307692308 : ℝ) * G6 t + (3297975486866016062958288056897981214387464387464387 : ℝ) * G8 t + (20694424800361776784157905823145157251602564102564103 : ℝ) * G10 t + (960187883980687352343669093677578090461980548187445 : ℝ) * G12 t + (216412199337889687461471648965302098299808429118774 : ℝ) * G14 t := by
  unfold Fcap8 capPoly8 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 555361292 := by
  apply spherical_bound_generic u hu Fcap8 99500000000000000000000000000000000000000000000000 555361292 (by norm_num)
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
    have hg1 : 0 ≤ (1393190676847638798108164337463676929473876953125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6404355742006987384229432791471481323242187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15700160547075213868923198718291062575120192307692308 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3297975486866016062958288056897981214387464387464387 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20694424800361776784157905823145157251602564102564103 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (960187883980687352343669093677578090461980548187445 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (216412199337889687461471648965302098299808429118774 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap8, capPoly8, CohnElkiesCert.polyEvalR]

theorem raw8 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120216 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 555361292 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120216 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap8 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly9 : List Int := [16717128386702589667281263551545501493121753426168, -7966893707813497667946047511916841478288753384724541, 1217071659330462226190038250181181677456559806034398588, -60352682298817270569233592976221741739009426576773915719, 1307917122482758160818902169860133090414131000405229201015, -13359337569687881701525358279803018460328551544540153953434, 62598404856365794313731378076376814495101285620210568555898, -106041211646822437190213269675400293649841542444923246578999]
def capWitness9 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1030928826631, 61070675481882, -329797388768394, 281474976710656], [-276394197066, 4301507339271, -6071961132349], [72973518238509402629298751703114156154736573768291698375609721840199479181334027387937112392, 31383187666714240407135125945550010973963753830228095902359146567666930859599724318427]⟩
noncomputable def Fcap9 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly9 (t^2)
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1396976897495621490937386018534501393636067708333333 : ℝ) * G2 t + (6426294517495474792667664587497711181640625000000000 : ℝ) * G4 t + (15761419570643226436984080534714918870192307692307692 : ℝ) * G6 t + (3312256209767512125400905935173360710470085470085470 : ℝ) * G8 t + (20792980137686610806924410355396759815705128205128205 : ℝ) * G10 t + (965203120155374169148748475402778065594606542882405 : ℝ) * G12 t + (217651166376219944175603974367923663493773946360153 : ℝ) * G14 t := by
  unfold Fcap9 capPoly9 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 558325335 := by
  apply spherical_bound_generic u hu Fcap9 99500000000000000000000000000000000000000000000000 558325335 (by norm_num)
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
    have hg1 : 0 ≤ (1396976897495621490937386018534501393636067708333333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6426294517495474792667664587497711181640625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15761419570643226436984080534714918870192307692307692 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3312256209767512125400905935173360710470085470085470 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20792980137686610806924410355396759815705128205128205 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (965203120155374169148748475402778065594606542882405 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (217651166376219944175603974367923663493773946360153 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap9, capPoly9, CohnElkiesCert.polyEvalR]

theorem raw9 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120240 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 558325335 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120240 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap9 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly10 : List Int := [16876794812003194240985438582194713422387577787302, -8041763158539615209664972424159004518683362609104182, 1227902902964387016405925628032799916670732079373110357, -60849991934488263984530145057758585574503017087879854427, 1317811197190816898187238780040704193325100812641249561473, -13451740713317094437590493799197947841951216774425416817269, 62993120223752797257619447403112818911614545917145881235831, -106650657563184701116848212909452988270142069264846980365181]
def capWitness10 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1032113254510, 61126440240272, -329949573748668, 281474976710656], [-275294864602, 4283458608685, -6044814919491], [7375768963556252616975458881927327662033623936673918421969556936237294777260459026797169112939905042481152, 3147099979469873467660965499823754105967798283602212926224335115494113802912282064193483430796355167]⟩
noncomputable def Fcap10 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly10 (t^2)
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1400800979912550540499675359266499678293863932291667 : ℝ) * G2 t + (6448443820943640275800134986639022827148437500000000 : ℝ) * G4 t + (15823254269733955040394973296385544996995192307692308 : ℝ) * G6 t + (3326670024112221254884899511636152566328347578347578 : ℝ) * G8 t + (20892455405447167905572897348648462540064102564102564 : ℝ) * G10 t + (970265687792857361185034221510882929929266136162688 : ℝ) * G12 t + (218902063197177249163931585363044592612547892720307 : ℝ) * G14 t := by
  unfold Fcap10 capPoly10 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 561317558 := by
  apply spherical_bound_generic u hu Fcap10 99500000000000000000000000000000000000000000000000 561317558 (by norm_num)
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
    have hg1 : 0 ≤ (1400800979912550540499675359266499678293863932291667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6448443820943640275800134986639022827148437500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15823254269733955040394973296385544996995192307692308 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3326670024112221254884899511636152566328347578347578 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20892455405447167905572897348648462540064102564102564 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (970265687792857361185034221510882929929266136162688 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (218902063197177249163931585363044592612547892720307 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap10, capPoly10, CohnElkiesCert.polyEvalR]

theorem raw10 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120264 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 561317558 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120264 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap10 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly11 : List Int := [17078824445826501628033418607459706329786422644047, -8128819760349190504559514407085508960135876166234471, 1239506443953881741636945047950212350469263753039402092, -61367929003448605565405436350933542091376374613175512726, 1327975971948667099038700475979178063538515072391701571145, -13545955181347631910752442172974690623667048311781665896855, 63393680233742590997395584256284766727023654513889004249005, -107267226655576671747766804017868763642292826568486677772941]
def capWitness11 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1034594644166, 61189941947066, -330108519428391, 281474976710656], [-274326712467, 4266249869422, -6018469258659], [27771723117248683712964422609847561842757911735137172410139286724199105987385768061308094233803905, 11756658557592227067027189498706747563370933436477094064206116257929868367042052877280598172]⟩
noncomputable def Fcap11 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly11 (t^2)
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1404650132258101299006132952248056729634602864583333 : ℝ) * G2 t + (6470683845502960139128845185041427612304687500000000 : ℝ) * G4 t + (15885379610058709938759700610087468073918269230769231 : ℝ) * G6 t + (3341161116024386734725573124029697516025641025641026 : ℝ) * G8 t + (20992591199806976454475751289954552283653846153846154 : ℝ) * G10 t + (975370349534333825183852808755862828801945181255526 : ℝ) * G12 t + (220167580443034378965153319625562178220785440613027 : ℝ) * G14 t := by
  unfold Fcap11 capPoly11 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 564338314 := by
  apply spherical_bound_generic u hu Fcap11 99500000000000000000000000000000000000000000000000 564338314 (by norm_num)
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
    have hg1 : 0 ≤ (1404650132258101299006132952248056729634602864583333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6470683845502960139128845185041427612304687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15885379610058709938759700610087468073918269230769231 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3341161116024386734725573124029697516025641025641026 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (20992591199806976454475751289954552283653846153846154 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (975370349534333825183852808755862828801945181255526 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (220167580443034378965153319625562178220785440613027 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap11, capPoly11, CohnElkiesCert.polyEvalR]

theorem raw11 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120288 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 564338314 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120288 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap11 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly12 : List Int := [17233624747189634236317539702625514271334494386421, -8201150095799564296878220915341200271328747044121031, 1249940607507894797447825579020457390027168469551256870, -61847185381212469856103876292169744062662616508251452001, 1337555096256323480512127682353643551710394677460938840983, -13636381316658524747571778141133401585721421515804542431779, 63785684780781534009657867548994405973003285141283389651542, -107881365362199474302536936858633240520725761793582254143805]
def capWitness12 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1035284473006, 61217766108322, -330136771550430, 281474976710656], [-273186798503, 4248036047004, -5992953229168], [7538236950537087517359789603122246669283031384661326350660758596107167010179818854580490701908583945469952, 3164730881940760108890290707131501968987371052942737818295194247807592888882254951003949836953390852]⟩
noncomputable def Fcap12 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly12 (t^2)
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1408627481833804750976923969574272632598876953125000 : ℝ) * G2 t + (6494100518772015675494913011789321899414062500000000 : ℝ) * G4 t + (15950937235650576789899227710870596078725961538461538 : ℝ) * G6 t + (3356338126928097534622264723492483807425213675213675 : ℝ) * G8 t + (21095995299988605368595856886643629807692307692307692 : ℝ) * G10 t + (980551653418363519523467351439566237013704686118479 : ℝ) * G12 t + (221428109285899987033928719516914923072318007662835 : ℝ) * G14 t := by
  unfold Fcap12 capPoly12 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 567388063 := by
  apply spherical_bound_generic u hu Fcap12 99500000000000000000000000000000000000000000000000 567388063 (by norm_num)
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
    have hg1 : 0 ≤ (1408627481833804750976923969574272632598876953125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6494100518772015675494913011789321899414062500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15950937235650576789899227710870596078725961538461538 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3356338126928097534622264723492483807425213675213675 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (21095995299988605368595856886643629807692307692307692 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (980551653418363519523467351439566237013704686118479 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (221428109285899987033928719516914923072318007662835 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap12, capPoly12, CohnElkiesCert.polyEvalR]

theorem raw12 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120312 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 567388063 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120312 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap12 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly13 : List Int := [17440733487278960817672934776854773895341622266132, -8290273399751016401850056821606747322249288396878019, 1261805772483822905065455958285612445857157371334473366, -62376292455451599757649613218075494328701305230132410618, 1347930957664973352454809358694637930806627769181661425546, -13732495492144321959251979494403148519581761853448322937437, 64194152408631770085187346078598179579694609075670578092468, -108509947951021373215686664577587810969444070282567098342478]
def capWitness13 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1037769007436, 61281347386565, -330295813432113, 281474976710656], [-272220270438, 4230881651881, -5966709967451], [465053378390535280168809910645340335098213996354570007009532895342134258477399546512011942101829012944, 193699993537651486864636868081674276062398633578745280441155876918106458964866538627777261316504]⟩
noncomputable def Fcap13 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly13 (t^2)
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1412554895590810843941653729416429996490478515625000 : ℝ) * G2 t + (6516777334732677445572335273027420043945312500000000 : ℝ) * G4 t + (16014261825320340554194095043035653921274038461538462 : ℝ) * G6 t + (3371106479121044167367863519239289808137464387464387 : ℝ) * G8 t + (21198043410336055482427279154459635416666666666666667 : ℝ) * G10 t + (985754348883022886481066913756514733919098143236074 : ℝ) * G12 t + (222718284412119131699432815171749655771072796934866 : ℝ) * G14 t := by
  unfold Fcap13 capPoly13 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 570467165 := by
  apply spherical_bound_generic u hu Fcap13 99500000000000000000000000000000000000000000000000 570467165 (by norm_num)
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
    have hg1 : 0 ≤ (1412554895590810843941653729416429996490478515625000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6516777334732677445572335273027420043945312500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16014261825320340554194095043035653921274038461538462 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3371106479121044167367863519239289808137464387464387 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (21198043410336055482427279154459635416666666666666667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (985754348883022886481066913756514733919098143236074 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (222718284412119131699432815171749655771072796934866 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap13, capPoly13, CohnElkiesCert.polyEvalR]

theorem raw13 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120336 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 570467165 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120336 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap13 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly14 : List Int := [17608942404013323643941956775626916994993714080466, -8368883477764015673412976907541486249362125953251652, 1273143099049901442666409447028323889411096547579704059, -62895687568099915432375011020860171690473435657974688664, 1358246208037074957501628778429112882695646367521386527869, -13828701440141340603277852608897220129254220545977081078433, 64604705636984057382552463461384462670804897030651453963401, -109143444379676710994912612954889677493508291427203128601702]
def capWitness14 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1038954431082, 61337280115677, -330448252929791, 281474976710656], [-271125960823, 4212954172491, -5939788944124], [1261885083540409951354028252177673331843814671700203695623387678102932100683103072949440063761570, 521413175857882629442117678734113882110355942706489170218763755794483839361253653252486752]⟩
noncomputable def Fcap14 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly14 (t^2)
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1416535650326941701374986829857031504313151041666667 : ℝ) * G2 t + (6539800242530506693583447486162185668945312500000000 : ℝ) * G4 t + (16078490219057496757998775977354783278245192307692308 : ℝ) * G6 t + (3386073690493427949328707833575387286324786324786325 : ℝ) * G8 t + (21301338995911363058556348849565554887820512820512821 : ℝ) * G10 t + (991013076804813450889103608675281312168435013262599 : ℝ) * G12 t + (224018545267787464034397483328749850335249042145594 : ℝ) * G14 t := by
  unfold Fcap14 capPoly14 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 573576130 := by
  apply spherical_bound_generic u hu Fcap14 99500000000000000000000000000000000000000000000000 573576130 (by norm_num)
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
    have hg1 : 0 ≤ (1416535650326941701374986829857031504313151041666667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6539800242530506693583447486162185668945312500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16078490219057496757998775977354783278245192307692308 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3386073690493427949328707833575387286324786324786325 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (21301338995911363058556348849565554887820512820512821 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (991013076804813450889103608675281312168435013262599 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (224018545267787464034397483328749850335249042145594 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap14, capPoly14, CohnElkiesCert.polyEvalR]

theorem raw14 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120360 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 573576130 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120360 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap14 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly15 : List Int := [17821406872192014252145844930275119654449993552910, -8460186619510042165636155550386520602729093561194979, 1285284204172355817369197019327277108486725312223867144, -63436558120477173192756851756823930703817199473183612567, 1368843716585945501790878337152212234573521657640762647660, -13926801159484974774156848300548120476733679058908181013325, 65021394086823415722120970298475460987894927861590304352493, -109784457416047756218345792539474836254485265505268393369912]
def capWitness15 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1041443245274, 61400972314306, -330607462140712, 281474976710656], [-270160836747, 4195852128742, -5913653408471], [29002198293390207502648727831906183795353136615470174584800019737207963901066717068297402775369094, 11888702529713208038398026642187719633391656833012437751993494573189844918539484103966288774]⟩
noncomputable def Fcap15 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly15 (t^2)
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1420544064205749161070950018862883249918619791666667 : ℝ) * G2 t + (6562925367660363917821086943149566650390625000000000 : ℝ) * G4 t + (16143040666572081905682213031328641451322115384615385 : ℝ) * G6 t + (3401125376081702589956868408072707999465811965811966 : ℝ) * G8 t + (21405346481513108114879100750654171674679487179487179 : ℝ) * G10 t + (996316670907884448145826657613118489583333333333333 : ℝ) * G12 t + (225334234072751255431194643407945888709291187739464 : ℝ) * G14 t := by
  unfold Fcap15 capPoly15 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((629 : ℝ) / 1254)) : N ≤ 576715382 := by
  apply spherical_bound_generic u hu Fcap15 99500000000000000000000000000000000000000000000000 576715382 (by norm_num)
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
    have hg1 : 0 ≤ (1420544064205749161070950018862883249918619791666667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6562925367660363917821086943149566650390625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16143040666572081905682213031328641451322115384615385 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3401125376081702589956868408072707999465811965811966 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (21405346481513108114879100750654171674679487179487179 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (996316670907884448145826657613118489583333333333333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (225334234072751255431194643407945888709291187739464 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap15, capPoly15, CohnElkiesCert.polyEvalR]

theorem raw15 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120384 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 576715382 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120384 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap15 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly16 : List Int := [17994146895701797197276962260799014927865667443385, -8540778669992043653980830711592473722836956995174841, 1296889420806184018260027174754169814325945938789269003, -63967629102234685012789968816944653164111908555601326339, 1379381235067330828843042665944476881363570122157105699578, -14025009058009731274102255835829452536571985003591814500918, 65440262470983090469380757027444825775321872755028449734085, -110430551384289902440720621159235978948658910290948057458849]
def capWitness16 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1042629467472, 61457003447470, -330760064638444, 281474976710656], [-269068866913, 4177983236926, -5886846108987], [7869843615680102135214752368719318752350955416257961770479635612072361630881340059622115057049120431407104, 3200268186056165763935987027608761012094969468443051670070163478141763064180229645821939798577056782]⟩
noncomputable def Fcap16 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly16 (t^2)
lemma Fcap16_expand (t : ℝ) : Fcap16 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1424606957005672806341560014213124910990397135416667 : ℝ) * G2 t + (6586404273159866534115280956029891967773437500000000 : ℝ) * G4 t + (16208515760143368075100275186391977163461538461538462 : ℝ) * G6 t + (3416380731323157653392974467698665086360398860398860 : ℝ) * G8 t + (21510633613642813333381827060992901141826923076923077 : ℝ) * G10 t + (1001677878063713289117135904617377027381741821396994 : ℝ) * G12 t + (226660351566060351866201080124953697467672413793103 : ℝ) * G14 t := by
  unfold Fcap16 capPoly16 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap16 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2517 : ℝ) / 5017)) : N ≤ 579885387 := by
  apply spherical_bound_generic u hu Fcap16 99500000000000000000000000000000000000000000000000 579885387 (by norm_num)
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
    have hg1 : 0 ≤ (1424606957005672806341560014213124910990397135416667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6586404273159866534115280956029891967773437500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16208515760143368075100275186391977163461538461538462 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3416380731323157653392974467698665086360398860398860 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (21510633613642813333381827060992901141826923076923077 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1001677878063713289117135904617377027381741821396994 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (226660351566060351866201080124953697467672413793103 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap16, capPoly16, CohnElkiesCert.polyEvalR]

theorem raw16 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120408 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 579885387 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120408 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap16 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly17 : List Int := [18212139095301207898208941740146442414829124108158, -8634330179552185310711248021593231567641772693592336, 1309315019494919565243060497340334224166892602877430401, -64520623674221236433414638275577951969619302761817375181, 1390207133451633704040037063990267359070909528041836416583, -14125154497475602064447041906031041309751313308189803307563, 65865420725205404598111139790608165821353137721504124933406, -111084371869100112384937852362377776039971245659722438758748]
def capWitness17 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1045122599794, 61520806795086, -330919441326608, 281474976710656], [-268105089860, 4160932498529, -5860816620742], [485551723691973476019407416526768604951098043684839171787045928542070355087809650850330113674945416252, 195874646471872624263685548545597910919662323502359084182877711871163344391432984109124321309593]⟩
noncomputable def Fcap17 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly17 (t^2)
lemma Fcap17_expand (t : ℝ) : Fcap17 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1428698898858144872292541549541056156158447265625000 : ℝ) * G2 t + (6609991596663242489739786833524703979492187500000000 : ℝ) * G4 t + (16274329834275933815381274773524357722355769230769231 : ℝ) * G6 t + (3431724433447258378461300477682695089921652421652422 : ℝ) * G8 t + (21616660223487340725767306792430388621794871794871795 : ℝ) * G10 t + (1007085435734444305467049597007420925204465075154730 : ℝ) * G12 t + (228002327849710935778501960966322157118055555555556 : ℝ) * G14 t := by
  unfold Fcap17 capPoly17 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap17 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1259 : ℝ) / 2509)) : N ≤ 583086618 := by
  apply spherical_bound_generic u hu Fcap17 99500000000000000000000000000000000000000000000000 583086618 (by norm_num)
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
    have hg1 : 0 ≤ (1428698898858144872292541549541056156158447265625000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6609991596663242489739786833524703979492187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16274329834275933815381274773524357722355769230769231 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3431724433447258378461300477682695089921652421652422 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (21616660223487340725767306792430388621794871794871795 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1007085435734444305467049597007420925204465075154730 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (228002327849710935778501960966322157118055555555556 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap17, capPoly17, CohnElkiesCert.polyEvalR]

theorem raw17 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120432 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 583086618 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120432 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap17 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly18 : List Int := [18389562340315620767078270110217406972474205855805, -8716968501470302910709786630610831360742471719118208, 1321196567743169830817489198859448352817093556587075604, -65063732320531855089690448700362800532936030982905399634, 1400973736163161671836264334034944332492692330717645223741, -14225425400330329185096318191238518418936893857758564219410, 66292857371583100467600997526669639280472678699712487577075, -111743447026323218582854867142079205348573882004310193625357]
def capWitness18 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1046309664283, 61576936779530, -331072207176903, 281474976710656], [-267015402509, 4143121137323, -5834121353629], [8042098151513401620902286642259346396935589408700008078157970043539976043299419210890142637956727170990080, 3218175461014286098136607210344967161099474260670315503160979657759000312408027553797065468334714183]⟩
noncomputable def Fcap18 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly18 (t^2)
lemma Fcap18_expand (t : ℝ) : Fcap18 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1432846497547314375727485942964752515157063802083333 : ℝ) * G2 t + (6633940647668168821837753057479858398437500000000000 : ℝ) * G4 t + (16341090104700986278028442309452937199519230769230769 : ℝ) * G6 t + (3447276781203264308870475516360030215010683760683761 : ℝ) * G8 t + (21723999785349337915436197549868852664262820512820513 : ℝ) * G10 t + (1012552244805511609864422012281881614030725022104332 : ℝ) * G12 t + (229355089426756704001334206811312971443965517241379 : ℝ) * G14 t := by
  unfold Fcap18 capPoly18 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap18 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2519 : ℝ) / 5019)) : N ≤ 586319524 := by
  apply spherical_bound_generic u hu Fcap18 99500000000000000000000000000000000000000000000000 586319524 (by norm_num)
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
    have hg1 : 0 ≤ (1432846497547314375727485942964752515157063802083333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6633940647668168821837753057479858398437500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16341090104700986278028442309452937199519230769230769 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3447276781203264308870475516360030215010683760683761 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (21723999785349337915436197549868852664262820512820513 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1012552244805511609864422012281881614030725022104332 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (229355089426756704001334206811312971443965517241379 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap18, capPoly18, CohnElkiesCert.polyEvalR]

theorem raw18 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120456 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 586319524 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120456 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap18 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly19 : List Int := [18559333381498164842127582189330641044499024109073, -8795877686904100436674255448463882968050755010699383, 1332524557265617280252802938073566098357947428529355627, -65582135141585960076653865149630955903067993080116888199, 1411303600453853064806531305109304509985972767155429965083, -14322688542716557379272912264983544404479278915229951830899, 66713621733770930148561391890248804713574405830938865053248, -112401647913347310469243231664814939900833071420019310157046]
def capWitness19 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1046996228523, 61604885150330, -331100531998751, 281474976710656], [-265885199759, 4125120138451, -5808946503028], [4964104028112822781852048490957704348449720979681858488727494010112674984449606973379449, 1969704555586038225373987126346289960221036181005023613469750861337232861059520007]⟩
noncomputable def Fcap19 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly19 (t^2)
lemma Fcap19_expand (t : ℝ) : Fcap19 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1437111859635907743874364920581380526224772135416667 : ℝ) * G2 t + (6658986177833714464213699102401733398437500000000000 : ℝ) * G4 t + (16411139383644524339335755659983708308293269230769231 : ℝ) * G6 t + (3463491928602364497986274567085113960113960113960114 : ℝ) * G8 t + (21834532443249813812331129343081743289262820512820513 : ℝ) * G10 t + (1018096481560149734838150118853959438549955791335102 : ℝ) * G12 t + (230706056551196845694377276175780314595306513409962 : ℝ) * G14 t := by
  unfold Fcap19 capPoly19 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap19 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 589584619 := by
  apply spherical_bound_generic u hu Fcap19 99500000000000000000000000000000000000000000000000 589584619 (by norm_num)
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
    have hg1 : 0 ≤ (1437111859635907743874364920581380526224772135416667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6658986177833714464213699102401733398437500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16411139383644524339335755659983708308293269230769231 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3463491928602364497986274567085113960113960113960114 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (21834532443249813812331129343081743289262820512820513 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1018096481560149734838150118853959438549955791335102 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (230706056551196845694377276175780314595306513409962 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap19, capPoly19, CohnElkiesCert.polyEvalR]

theorem raw19 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120480 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 589584619 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120480 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap19 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly20 : List Int := [18785566680345504250546246847559232493493420891048, -8892818634067025978706859738207048441808857773969583, 1345383421071540703801660887148223582390589310713132082, -66153671060427736252515196574423493260613053682824966514, 1422479933609610433778744406629617631827722728012304721473, -14425984704488452156823099692534098679991974227729768001726, 67151877019613989980881004478297128531211180705220048792561, -113075341655668431511187810634559027536618755238266072588461]
def capWitness20 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1049493740744, 61668820241620, -331260086976336, 281474976710656], [-264923727205, 4108147085843, -5783067970034], [8222020813280827385699036598827639648322735998357441464958588371803958652070733255218346080299178996662272, 3236175731667947439133988161552078441935543513334490246457565542555834286298990215670098777134957960]⟩
noncomputable def Fcap20 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly20 (t^2)
lemma Fcap20_expand (t : ℝ) : Fcap20 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1441333525035895490873372182250022888183593750000000 : ℝ) * G2 t + (6683295504090627218829467892646789550781250000000000 : ℝ) * G4 t + (16478932262255537072913004801823542668269230769230769 : ℝ) * G6 t + (3479292916595430277218973195111310040509259259259259 : ℝ) * G8 t + (21943714541374543048919011385012895633012820512820513 : ℝ) * G10 t + (1023665990421624809328983780770677048795313881520778 : ℝ) * G12 t + (232088822991898359411478156787682310374760536398467 : ℝ) * G14 t := by
  unfold Fcap20 capPoly20 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap20 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2521 : ℝ) / 5021)) : N ≤ 592882278 := by
  apply spherical_bound_generic u hu Fcap20 99500000000000000000000000000000000000000000000000 592882278 (by norm_num)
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
    have hg1 : 0 ≤ (1441333525035895490873372182250022888183593750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6683295504090627218829467892646789550781250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16478932262255537072913004801823542668269230769230769 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3479292916595430277218973195111310040509259259259259 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (21943714541374543048919011385012895633012820512820513 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1023665990421624809328983780770677048795313881520778 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (232088822991898359411478156787682310374760536398467 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap20, capPoly20, CohnElkiesCert.polyEvalR]

theorem raw20 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120504 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 592882278 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120504 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap20 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly21 : List Int := [18969986790716655941608081858044102098468900816020, -8978546497989055615010477043290296171465490618323384, 1357686388969052584296401493765156844566608297413831143, -66715209445821885957834813820685112051228805168730334610, 1433598374153066436949094435331298298024864208020191962882, -14529435793896502859095374427350430653013032058189659126682, 67592574540080897278335085718524981275828862098898451397316, -113754577406701187046238245091033507124217533973898435699149]
def capWitness21 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1050680975582, 61725068608591, -331413026711701, 281474976710656], [-263837794977, 4090422809074, -5756532304017], [507342639602369842114211090875327393529360883234504421429165740745253179235404976169471977977227087312, 198071952991341217843394438814353000333873778376157741425438813053869838523671563093588979006893]⟩
noncomputable def Fcap21 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly21 (t^2)
lemma Fcap21_expand (t : ℝ) : Fcap21 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1445612869830200016470674502973755200703938802083333 : ℝ) * G2 t + (6707979805921435399795882403850555419921875000000000 : ℝ) * G4 t + (16547707192401425205529309236086331881009615384615385 : ℝ) * G6 t + (3495310792179819759634188097766321948450854700854701 : ℝ) * G8 t + (22054264574640505881502460210751264523237179487179487 : ℝ) * G10 t + (1029297446206322669197338329386015469578912466843501 : ℝ) * G12 t + (233482964488028057349553167591606520144875478927203 : ℝ) * G14 t := by
  unfold Fcap21 capPoly21 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap21 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1261 : ℝ) / 2511)) : N ≤ 596213134 := by
  apply spherical_bound_generic u hu Fcap21 99500000000000000000000000000000000000000000000000 596213134 (by norm_num)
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
    have hg1 : 0 ≤ (1445612869830200016470674502973755200703938802083333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6707979805921435399795882403850555419921875000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16547707192401425205529309236086331881009615384615385 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3495310792179819759634188097766321948450854700854701 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (22054264574640505881502460210751264523237179487179487 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1029297446206322669197338329386015469578912466843501 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (233482964488028057349553167591606520144875478927203 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap21, capPoly21, CohnElkiesCert.polyEvalR]

theorem raw21 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120528 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 596213134 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120528 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap21 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly22 : List Int := [19202199699755423363909666952664719336228914539132, -9077916854831401016424010748827581274941576781474078, 1370852451447629202179710881390948932219352688439617983, -67299828339397230416719909184254132784329927884619136227, 1445021058017800666152206107489863504465442121187035928582, -14634938225255773053095651249904399630667149335488646228274, 68039964959971862113208061046684267877162187948994528793510, -114442087307753741413485589999191719910194133890086408499524]
def capWitness22 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1053182916787, 61789115669850, -331572749778807, 281474976710656], [-262877526008, 4073498431036, -5730755650688], [8403469293822488935985281569977472972395012438040696136982429520398126150274594958929375004082893203570688, 3254269457983494371918429617896699523326681787180866513725760981229566005939153635270255208269700848]⟩
noncomputable def Fcap22 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly22 (t^2)
lemma Fcap22_expand (t : ℝ) : Fcap22 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1449924819413296953977502804870406786600748697916667 : ℝ) * G2 t + (6732788545207195056718774139881134033203125000000000 : ℝ) * G4 t + (16616865023375727245225929296933687650240384615384615 : ℝ) * G6 t + (3511427099433114143231740364661583533653846153846154 : ℝ) * G8 t + (22165626062705615857759347328772911658653846153846154 : ℝ) * G10 t + (1034979131032669552166268532514361340213306808134394 : ℝ) * G12 t + (234894088800315863597367344231441103178879310344828 : ℝ) * G14 t := by
  unfold Fcap22 capPoly22 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap22 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2523 : ℝ) / 5023)) : N ≤ 599577664 := by
  apply spherical_bound_generic u hu Fcap22 99500000000000000000000000000000000000000000000000 599577664 (by norm_num)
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
    have hg1 : 0 ≤ (1449924819413296953977502804870406786600748697916667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6732788545207195056718774139881134033203125000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16616865023375727245225929296933687650240384615384615 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3511427099433114143231740364661583533653846153846154 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (22165626062705615857759347328772911658653846153846154 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1034979131032669552166268532514361340213306808134394 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (234894088800315863597367344231441103178879310344828 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap22, capPoly22, CohnElkiesCert.polyEvalR]

theorem raw22 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120552 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 599577664 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120552 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap22 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly23 : List Int := [19391703087859327743261614243017484144185893790219, -9165860918815227309404651949010417560707060055667935, 1383454160605903900307256130311136360966699017278224209, -67874366752873058067924682128164737535396672990961543151, 1456386743327156599663383790981439888764252209665727921385, -14740615272799762219678755747903695051697478897270075706209, 68489907454752899429679053641099240131305095336446246256819, -115135331425237730330947475013647842224530333303400269273417]
def capWitness23 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1054371095017, 61845463638747, -331725853440026, 281474976710656], [-261793729641, 4055829013458, -5704327793730], [31650549451348111880172250053188217182243012532798172897351587959710823840778296245177746431779265, 12156931691040865689694334672854447111095886131242223384050670614289148148778676258157091093]⟩
noncomputable def Fcap23 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly23 (t^2)
lemma Fcap23_expand (t : ℝ) : Fcap23 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1454295741276944653463942813687026500701904296875000 : ℝ) * G2 t + (6757980943142667456413619220256805419921875000000000 : ℝ) * G4 t + (16687028467526109195135247248869675856370192307692308 : ℝ) * G6 t + (3527765738083485134497836784080222800925925925925926 : ℝ) * G8 t + (22278391982627713915485984239822778946314102564102564 : ℝ) * G10 t + (1040724562551407385362224911926701256493147656940760 : ℝ) * G12 t + (236316982677239654594639822897783184416906130268199 : ℝ) * G14 t := by
  unfold Fcap23 capPoly23 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap23 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((631 : ℝ) / 1256)) : N ≤ 602976408 := by
  apply spherical_bound_generic u hu Fcap23 99500000000000000000000000000000000000000000000000 602976408 (by norm_num)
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
    have hg1 : 0 ≤ (1454295741276944653463942813687026500701904296875000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6757980943142667456413619220256805419921875000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16687028467526109195135247248869675856370192307692308 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3527765738083485134497836784080222800925925925925926 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (22278391982627713915485984239822778946314102564102564 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1040724562551407385362224911926701256493147656940760 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (236316982677239654594639822897783184416906130268199 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap23, capPoly23, CohnElkiesCert.polyEvalR]

theorem raw23 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120576 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 602976408 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120576 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap23 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

def capPoly24 : List Int := [19630093782316961513978406848311453533612952179422, -9267739648044433804625928511134277352510049964041038, 1396937280970931412361634835779816219668243615071422012, -68472484249362121794320828133030389331743049415462328933, 1468063551960871816675127166647162837028409727594795156228, -14848393370169649068539210825344954413929204831178124151040, 68946720212439239227118991338558694868708935733955855180851, -115837092455927529668926400305539141212843387062978856268686]
def capWitness24 : CohnElkiesFast.SosWitnessSlimI := ⟨79228162514264337593543950336, [-1056877507298, 61909622970815, -331885744772294, 281474976710656], [-260834604036, 4038952222813, -5678651296194], [230578265864228464616965027213569442573045225107482603312300375864704457495614356879964, 87844350967844321208001945005152757099909960343382641229506257224172027175214506]⟩
noncomputable def Fcap24 (t : ℝ) : ℝ := -CohnElkiesCert.polyEvalR capPoly24 (t^2)
lemma Fcap24_expand (t : ℝ) : Fcap24 t = (99500000000000000000000000000000000000000000000000 : ℝ) + (1458700892406099332750576043811937173207600911458333 : ℝ) * G2 t + (6783305127968950728245545178651809692382812500000000 : ℝ) * G4 t + (16757594852634331171150104357646061823918269230769231 : ℝ) * G6 t + (3544207388730438182692964192469235499020655270655271 : ℝ) * G8 t + (22392001828549348432809496537233010316506410256410256 : ℝ) * G10 t + (1046521960438598950115995107763747426917550839964633 : ℝ) * G12 t + (237757357645376771197822016317725638320162835249042 : ℝ) * G14 t := by
  unfold Fcap24 capPoly24 G2 G4 G6 G8 G10 G12 G14
  simp only [CohnElkiesCert.polyEvalR, Int.cast_ofNat, Int.cast_neg]
  ring

theorem cap24 {N : ℕ} (u : Fin N → Fin 49 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 606409919 := by
  apply spherical_bound_generic u hu Fcap24 99500000000000000000000000000000000000000000000000 606409919 (by norm_num)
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
    have hg1 : 0 ≤ (1458700892406099332750576043811937173207600911458333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6783305127968950728245545178651809692382812500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16757594852634331171150104357646061823918269230769231 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3544207388730438182692964192469235499020655270655271 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (22392001828549348432809496537233010316506410256410256 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1046521960438598950115995107763747426917550839964633 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (237757357645376771197822016317725638320162835249042 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap24, capPoly24, CohnElkiesCert.polyEvalR]

theorem raw24 (N : ℕ) (u : Fin N → Fin 49 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (120600 : ℝ) / 120000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 606409919 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code_generic (by norm_num : (1 : ℝ) ≤ (120600 : ℝ) / 120000)
    (by norm_num) u hn hs
  exact cap24 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end JointDZ.D49
