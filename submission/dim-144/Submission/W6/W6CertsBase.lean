import Submission.W6.W6MathBase
import Submission.W6.W6PolyTop34Cut
import Submission.W6.W6FarkasDataL0
import Submission.W6.W6FarkasDataL1
import Submission.W6.W6FarkasDataL2

/-!
# Wave-9 Verified Inner-Level Node-Count Certificates (`L0: 2..44`, `L1: 45..101`, `L2: 102..125`)

Uses `mkDm2HkzW9PolyConstrs` (telescoped `HKZ_TAIL`/`HKZ_DROP` + precomputed `uSplit` proved once
per dimension) across `L1` and `L2`.
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.W6.CertsBase

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34Cut HermiteSVP.W6.PolyDirect
open HermiteSVP.W6.W6FarkasDataL0 HermiteSVP.W6.W6FarkasDataL1 HermiteSVP.W6.W6FarkasDataL2

theorem log_bound_of_cert_ge {s b_prev m_split cMin : Nat} {isTop : Bool}
    {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s b_prev m_split isTop t0Q24 t1Opt 25 z)
    (cert : W6FastCert)
    (hchk : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split isTop t0Q24 t1Opt) (mkStepFn b_prev m_split) cert = true)
    (hs : cert.s = s) (hc_ge : cMin ≤ cert.cInt)
    (hlo_eq : cert.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT)
    (hhi_eq : cert.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    {boundQ24 : Nat} (hb : cert.boundQ24 ≤ boundQ24) :
    ∃ c : Nat, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  have hvalid : PolyConstrsValid cert.s (mkDm2HkzPolyConstrs s b_prev m_split isTop t0Q24 t1Opt) z := by
    rw [hs]; exact mkDm2HkzPolyConstrs_valid hyp
  have hstep : ∀ i < cert.s - 1, z i - z (i + 1) ≤ (mkStepFn b_prev m_split i : ℝ) / (D24 : ℝ) := by
    rw [hs]; exact mkStepFn_valid hyp
  have hlo' : (cert.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; exact hlgsLo
  have hhi' : lgsR ≤ (cert.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; exact hlgsHi
  have hmain := checkW6FastCert_sound hvalid hstep hlo' hhi' hchk
  rw [hs] at hmain
  have hdiv : (cert.boundQ24 : ℝ) / (D24 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb) (by unfold D24; positivity)
  exact ⟨cert.cInt, hc_ge, hmain.trans hdiv⟩

theorem log_bound_of_w9_inner_cert_ge {s b_prev m_split uSplit cMin : Nat}
    {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt 25 z)
    (hbp : b_prev ≠ 2) (hu : (gsIterUQ24 s b_prev 25).getD m_split 0 = uSplit)
    (cert : W6FastCert)
    (hchk : checkW6Direct4Cert (mkInnerDirectSpec s m_split uSplit t0Q24 t1Opt) (mkStepFn b_prev m_split) cert = true)
    (hs : cert.s = s) (hc_ge : cMin ≤ cert.cInt)
    (hlo_eq : cert.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT)
    (hhi_eq : cert.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    {boundQ24 : Nat} (hb : cert.boundQ24 ≤ boundQ24) :
    ∃ c : Nat, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  have hsp : DirectSpecOk (mkInnerDirectSpec s m_split uSplit t0Q24 t1Opt) z := mkInnerDirectSpec_ok hyp hbp hu
  have hstep : ∀ i < cert.s - 1, z i - z (i + 1) ≤ (mkStepFn b_prev m_split i : ℝ) / (D24 : ℝ) := by
    rw [hs]; exact mkStepFn_valid hyp
  have hlo' : (cert.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; exact hlgsLo
  have hhi' : lgsR ≤ (cert.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; exact hlgsHi
  have hmain := checkW6Direct4Cert_sound hsp hstep hlo' hhi' hchk
  rw [hs] at hmain
  have hdiv : (cert.boundQ24 : ℝ) / (D24 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb) (by unfold D24; positivity)
  exact ⟨cert.cInt, hc_ge, hmain.trans hdiv⟩

theorem withBucket {s b_prev m_split : Nat} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m_split false 0 none 25 z)
    (t0 : Int) (t1Opt : Option Int)
    (ht0 : -(∑ j ∈ Finset.Ico 0 s, z j) ≤ ((-(s : Int) * t0 : Int) : ℝ) / (D24 : ℝ))
    (ht1 : ∀ t1, t1Opt = some t1 → (∑ j ∈ Finset.Ico 0 s, z j) ≤ (((s : Int) * t1 : Int) : ℝ) / (D24 : ℝ)) :
    W6BlockHyp s b_prev m_split false t0 t1Opt 25 z :=
  { hyp with
    hinner_t0 := fun _ => ht0
    hinner_t1 := fun _ => ht1 }

inductive BucketsOkW9 (s b_prev m_split uSplit boundQ24 cMin : Nat) :
    Int → List (Option Int × W6FastCert) → Prop where
  | last {tCur : Int} {cert : W6FastCert}
      (hs : cert.s = s) (hc : cMin ≤ cert.cInt)
      (hlo : cert.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT)
      (hhi : cert.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT)
      (hb : cert.boundQ24 ≤ boundQ24)
      (hok : checkW6Direct4Cert (mkInnerDirectSpec s m_split uSplit tCur none) (mkStepFn b_prev m_split) cert = true) :
      BucketsOkW9 s b_prev m_split uSplit boundQ24 cMin tCur [(none, cert)]
  | step {tCur tNext : Int} {cert : W6FastCert} {rest : List (Option Int × W6FastCert)}
      (hs : cert.s = s) (hc : cMin ≤ cert.cInt)
      (hlo : cert.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT)
      (hhi : cert.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT)
      (hb : cert.boundQ24 ≤ boundQ24)
      (hok : checkW6Direct4Cert (mkInnerDirectSpec s m_split uSplit tCur (some tNext)) (mkStepFn b_prev m_split) cert = true)
      (hrest : BucketsOkW9 s b_prev m_split uSplit boundQ24 cMin tNext rest) :
      BucketsOkW9 s b_prev m_split uSplit boundQ24 cMin tCur ((some tNext, cert) :: rest)

private theorem log_bound_of_w9_buckets_aux {s b_prev m_split uSplit boundQ24 cMin : Nat}
    {tCur : Int} {bs : List (Option Int × W6FastCert)} {z : Nat → ℝ} {lgsR : ℝ}
    (hbp : b_prev ≠ 2) (hu : (gsIterUQ24 s b_prev 25).getD m_split 0 = uSplit)
    (hb : BucketsOkW9 s b_prev m_split uSplit boundQ24 cMin tCur bs)
    (hyp : W6BlockHyp s b_prev m_split false 0 none 25 z)
    (hge : -(∑ j ∈ Finset.Ico 0 s, z j) ≤ ((-(s : Int) * tCur : Int) : ℝ) / (D24 : ℝ))
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  induction hb with
  | @last tCur cert hs hc hlo hhi hbd hok =>
    exact log_bound_of_w9_inner_cert_ge
      (withBucket hyp tCur none hge (fun _ ht => by cases ht))
      hbp hu cert hok hs hc hlo hhi hlgsLo hlgsHi hbd
  | @step tCur tNext cert rest hs hc hlo hhi hbd hok _ ih =>
    by_cases hle : (∑ j ∈ Finset.Ico 0 s, z j) ≤ (((s : Int) * tNext : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_w9_inner_cert_ge
        (withBucket hyp tCur (some tNext) hge (fun t1 ht => by cases ht; exact hle))
        hbp hu cert hok hs hc hlo hhi hlgsLo hlgsHi hbd
    · exact ih (by push_cast at hle ⊢; rw [neg_mul, neg_div]; linarith)

theorem log_bound_of_w9_buckets_ge {s b_prev m_split uSplit boundQ24 cMin : Nat}
    {bs : List (Option Int × W6FastCert)} {z : Nat → ℝ} {lgsR : ℝ}
    (hbp : b_prev ≠ 2) (hu : (gsIterUQ24 s b_prev 25).getD m_split 0 = uSplit)
    (hb : BucketsOkW9 s b_prev m_split uSplit boundQ24 cMin 0 bs)
    (hyp : W6BlockHyp s b_prev m_split false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) :=
  log_bound_of_w9_buckets_aux hbp hu hb hyp (hyp.hinner_t0 rfl) hlgsLo hlgsHi

/-! ## Section 1: Exact Q24 Bound Tables & Per-Dim Integer Node Caps -/

def l0BoundQ24Arr : Array Nat := #[
  70385823, 73875081, 78714461, 85293255, 93412729, 103209631, 114602227, 127512667, 141890351, 157672826, 174855591, 192254434, 210645640, 230367059, 250650189, 271761197, 294150210, 317755086, 341750977, 366743488, 392238514, 418954641, 446884292, 476016613, 506015612, 536564587, 567840436, 600182703, 633801920, 668562067, 704489691, 740614476, 777700570, 815949874, 855322516, 895811618, 937183182, 979444855, 1022769441, 1067450678, 1112289951, 1158297673, 1205126508
]
def l0BoundQ24 (s : Nat) : Nat := l0BoundQ24Arr.getD (s - 2) 0
def W6_L0_NODE_CAP : Nat := 471488247270295353819437019555135

def l1BoundQ24Arr : Array Nat := #[
  1194027851, 1239288285, 1285519487, 1333387242, 1380420210, 1430004139, 1480603928, 1532399781, 1585189186, 1425335670, 1468096957, 1511732519, 1556296715, 1865236349, 1924341166, 1695153794, 1742974630, 1784156305, 1834299920, 1883570814, 1929281045, 1716343539, 1752121431, 1819757479, 1863036260, 1906276346, 1916284768, 1770646463, 1850273698, 1848117119, 1884564741, 1920121134, 1946890531, 1871412478, 1906725669, 1941744025, 1921922738, 1946655571, 1981733232, 1948281038, 1930839571, 1942567935, 1916095109, 1948439031, 2037291402, 2004210098, 2041768289, 2045234335, 2027215819, 2047523814, 2067760994, 2067292136, 2066974815, 2067783746, 2103425101, 2103302736, 2102660385
]
def l1BoundQ24 (s : Nat) : Nat := l1BoundQ24Arr.getD (s - 45) 0
def w6L1NodeCapArr : Array Nat := #[
  8101531560110029177742899480141,
  120278790528034038007412727351684,
  1891987491537771596926671402698155,
  32811054399886871883130211810148578,
  541394496880815896602404212982880246,
  10400203726659677689594632822727246572,
  212259131704682205402508876149495710561,
  4652134035662584798142474336849294066190,
  108182588049030847751593958263392571468002,
  7874355739981763536200091628142720518,
  100719075945437497039701879705924473049,
  1357250779773064377813760549659790436171,
  19330935133633170169191766339773936828021,
  1920653604669620483599568571872268725769640469022,
  65078516814076085760959974875576630110507294138365,
  75979671976327684481931421164556767700918715,
  1314013191064627683747285155197631166700361313,
  15297259285191666096381339535477411205857065755,
  303829298492696030545395234290258001870816332162,
  5728678265875737193407803145777043543906572505788,
  87364368986603494649498275235468167969980960192222,
  268667105309077282895654895620793719988994484,
  2266522397653466619143332830230985178233229208,
  127698177558242980852583428011540480272553309104,
  1684603160506095525729995450372357779107710132676,
  22172295047401939207547586937022966319339743793959,
  40261208257576499212388054565754027245987454544011,
  6837524060216446366458105466732863791682278391,
  787274790444905585014838496174422148739035810999,
  692310948798180106592104719244600323513248819043,
  6078315139984652066715820571538479432660506719199,
  50605187608579258269613958008124043827909812710735,
  249543702239018066609731768888913081902059694969976,
  2775394899553091429811223301880072317551256101663,
  22774155156908987012711196678097585801449144076090,
  183623686942995166573888966599281995416244772808529,
  56341948564941067955360544193056874155762654098198,
  246073273611734667988803543944088392762487520904201,
  1991056886372730014926908739256063204457301828513832,
  271107313971438925979742618024246934265215434867156,
  95863211004014346802143298187660577288415465652070,
  192867268052354630060993025650058695754533717187778,
  39808635959597598540589978395110567877005506381176,
  273672422190192117861591778534840475250562300283859,
  54608575184680147868198027698374222422107047785504428,
  7601850652036072099303170631679172228525149550594348,
  71310324112847763142960993625345262939285820346019979,
  87677147150761141203736609282302860484517857137310432,
  29953915755386871984832585951716385036415868803896723,
  100493180176160445983183591003675910241550150884285416,
  335734208283951775961336121473277770064335910294108563,
  326481629043895202981341212241802447660124877245298044,
  320364648488412272142954762462681320172559348381027498,
  336189814764804819444119934738926659266797757563390943,
  2813167504293043630886894823539032774044440927105067339,
  2792724201479199221411330735200831954416132274624593665,
  2687819774606494875514733669167755621909569603675004932
]
def w6L1NodeCap (s : Nat) : Nat := w6L1NodeCapArr.getD (s - 45) 0

def l2BoundQ24Arr : Array Nat := #[
  2275530016, 2215810585, 2255057735, 2275556156, 2273715243, 2271190706, 2277708658, 2235884827, 2270486510, 2271475665, 2275309674, 2277890468, 2309070091, 2307378752, 2308873065, 2304843549, 2269462988, 2301629120, 2308469752, 2323272378, 2324597728, 2339463052, 2339279648, 2363915374
]
def l2BoundQ24 (s : Nat) : Nat := l2BoundQ24Arr.getD (s - 102) 0
def w6L2NodeCapArr : Array Nat := #[
  80223130097367402875637170728101682760594858107105794022822,
  2282457046435247338790166100000358050227221599730491394044,
  23678446385355209095622407247832883740360941445833675310064,
  80348225268698024040397437615280919633991318610751262506175,
  71998138997465789861968785233245367277410706914634455921265,
  61939932601080366730285666592936131019191676370733725728711,
  91348105846471150829024896463111133979663133220057406800906,
  7551684063974921981334267636642342696708288471278596563945,
  59393908002005653459437357533972777937348003134611355487939,
  63000962940452651431128793520383937074350600532229937202644,
  79176377568168526543725163806387392887338897217839515446983,
  92343505789644167326463543033298673692629901423386707727470,
  592266144220872564317830595151115205468219247357480817596417,
  535468392901963997777921041748157818590755121255770531615036,
  585351199401611881877138880789041760346810120656702593441247,
  460370156259831032215206723821410422846212871367472847400932,
  55878794015552170034093242955942108010068669610417906155592,
  380100545088431464880755051190074344498010003493783983012198,
  571447104316182927188853390536630436551155615046276460174845,
  1380878499253800133592406960477269179376951941758771214625162,
  1494389851777584607385497454432686666913377787259465598145720,
  3624654625782174647415080117931715325931318371307134013507003,
  3585246454597925483104890267462267205688834068952005729700439,
  15568729989105470372600627216347528856683910846077774935912919
]
def w6L2NodeCap (s : Nat) : Nat := w6L2NodeCapArr.getD (s - 102) 0

/-! ## Section 2: Decidable `exp(boundQ24 / D24) ≤ cap` Verification -/

private def checkL0ExpCaps : Bool :=
  (List.range' 2 43).all fun s => expMulCheckNat 1 (l0BoundQ24 s) D24 W6_L0_NODE_CAP 1

private theorem checkL0ExpCaps_true : checkL0ExpCaps = true := by decide

theorem exp_l0Bound_le {s : Nat} (h1 : 2 ≤ s) (h2 : s ≤ 44) :
    Real.exp ((l0BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (W6_L0_NODE_CAP : ℝ) := by
  have hmem : s ∈ List.range' 2 43 := by rw [List.mem_range']; exact ⟨s - 2, by omega, by omega⟩
  have h := (expMulCheckNat_sound (List.all_eq_true.mp checkL0ExpCaps_true s hmem)).2.2
  simpa using h

private def checkL1ExpCaps : Bool :=
  (List.range' 45 57).all fun s => expMulCheckNat 1 (l1BoundQ24 s) D24 (w6L1NodeCap s) 1

private theorem checkL1ExpCaps_true : checkL1ExpCaps = true := by decide

theorem exp_l1Bound_le {s : Nat} (h1 : 45 ≤ s) (h2 : s ≤ 101) :
    Real.exp ((l1BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (w6L1NodeCap s : ℝ) := by
  have hmem : s ∈ List.range' 45 57 := by rw [List.mem_range']; exact ⟨s - 45, by omega, by omega⟩
  have h := (expMulCheckNat_sound (List.all_eq_true.mp checkL1ExpCaps_true s hmem)).2.2
  simpa using h

private def checkL2ExpCaps : Bool :=
  (List.range' 102 24).all fun s => expMulCheckNat 1 (l2BoundQ24 s) D24 (w6L2NodeCap s) 1

private theorem checkL2ExpCaps_true : checkL2ExpCaps = true := by decide

theorem exp_l2Bound_le {s : Nat} (h1 : 102 ≤ s) (h2 : s ≤ 125) :
    Real.exp ((l2BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (w6L2NodeCap s : ℝ) := by
  have hmem : s ∈ List.range' 102 24 := by rw [List.mem_range']; exact ⟨s - 102, by omega, by omega⟩
  have h := (expMulCheckNat_sound (List.all_eq_true.mp checkL2ExpCaps_true s hmem)).2.2
  simpa using h

/-! ## Section 3: Dimension-Indexed Master Log-Bound Dispatchers (`L0`, `L1`, `L2`) -/

theorem w6_l0_log_bound {s : Nat} (h1 : 2 ≤ s) (h2 : s ≤ 44) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 2 0 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 4 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l0BoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 22 then
    if hle : s ≤ 11 then
      if hle : s ≤ 6 then
        if hle : s ≤ 3 then
          if hle : s ≤ 2 then
            have hs : s = 2 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_2_b0 ok_l0_2_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 3 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_3_b0 ok_l0_3_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 4 then
            have hs : s = 4 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_4_b0 ok_l0_4_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 5 then
              have hs : s = 5 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_5_b0 ok_l0_5_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 6 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_6_b0 ok_l0_6_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 8 then
          if hle : s ≤ 7 then
            have hs : s = 7 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_7_b0 ok_l0_7_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 8 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_8_b0 ok_l0_8_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 9 then
            have hs : s = 9 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_9_b0 ok_l0_9_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 10 then
              have hs : s = 10 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_10_b0 ok_l0_10_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 11 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_11_b0 ok_l0_11_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 16 then
        if hle : s ≤ 13 then
          if hle : s ≤ 12 then
            have hs : s = 12 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_12_b0 ok_l0_12_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 13 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_13_b0 ok_l0_13_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 14 then
            have hs : s = 14 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_14_b0 ok_l0_14_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 15 then
              have hs : s = 15 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_15_b0 ok_l0_15_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 16 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_16_b0 ok_l0_16_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 19 then
          if hle : s ≤ 17 then
            have hs : s = 17 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_17_b0 ok_l0_17_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 18 then
              have hs : s = 18 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_18_b0 ok_l0_18_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 19 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_19_b0 ok_l0_19_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 20 then
            have hs : s = 20 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_20_b0 ok_l0_20_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 21 then
              have hs : s = 21 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_21_b0 ok_l0_21_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 22 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_22_b0 ok_l0_22_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 33 then
      if hle : s ≤ 27 then
        if hle : s ≤ 24 then
          if hle : s ≤ 23 then
            have hs : s = 23 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_23_b0 ok_l0_23_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 24 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_24_b0 ok_l0_24_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 25 then
            have hs : s = 25 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_25_b0 ok_l0_25_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 26 then
              have hs : s = 26 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_26_b0 ok_l0_26_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 27 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_27_b0 ok_l0_27_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 30 then
          if hle : s ≤ 28 then
            have hs : s = 28 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_28_b0 ok_l0_28_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 29 then
              have hs : s = 29 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_29_b0 ok_l0_29_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 30 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_30_b0 ok_l0_30_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 31 then
            have hs : s = 31 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_31_b0 ok_l0_31_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 32 then
              have hs : s = 32 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_32_b0 ok_l0_32_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 33 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_33_b0 ok_l0_33_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 38 then
        if hle : s ≤ 35 then
          if hle : s ≤ 34 then
            have hs : s = 34 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_34_b0 ok_l0_34_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 35 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_35_b0 ok_l0_35_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 36 then
            have hs : s = 36 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_36_b0 ok_l0_36_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 37 then
              have hs : s = 37 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_37_b0 ok_l0_37_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 38 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_38_b0 ok_l0_38_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 41 then
          if hle : s ≤ 39 then
            have hs : s = 39 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_39_b0 ok_l0_39_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 40 then
              have hs : s = 40 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_40_b0 ok_l0_40_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 41 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_41_b0 ok_l0_41_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 42 then
            have hs : s = 42 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_42_b0 ok_l0_42_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 43 then
              have hs : s = 43 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_43_b0 ok_l0_43_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 44 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_44_b0 ok_l0_44_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)






theorem w6_l1_log_bound {s : Nat} (h1 : 45 ≤ s) (h2 : s ≤ 101) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 44 (s - 44) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 14 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 72 then
    if hle : s ≤ 58 then
      if hle : s ≤ 51 then
        if hle : s ≤ 47 then
          if hle : s ≤ 45 then
            have hs : s = 45 := by omega
            subst hs
            exact log_bound_of_w9_inner_cert_ge (m_split := 1) (uSplit := 32237815) hyp (by decide) uSplit_l1_45 cert_l1_45_b0 ok_l1_45_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 46 then
              have hs : s = 46 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 2) (uSplit := 64828115) hyp (by decide) uSplit_l1_46 cert_l1_46_b0 ok_l1_46_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 47 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 3) (uSplit := 97695471) hyp (by decide) uSplit_l1_47 cert_l1_47_b0 ok_l1_47_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 49 then
            if hle : s ≤ 48 then
              have hs : s = 48 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 4) (uSplit := 130778501) hyp (by decide) uSplit_l1_48 cert_l1_48_b0 ok_l1_48_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 49 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 5) (uSplit := 164026757) hyp (by decide) uSplit_l1_49 cert_l1_49_b0 ok_l1_49_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 50 then
              have hs : s = 50 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 6) (uSplit := 197398541) hyp (by decide) uSplit_l1_50 cert_l1_50_b0 ok_l1_50_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 51 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 7) (uSplit := 230859156) hyp (by decide) uSplit_l1_51 cert_l1_51_b0 ok_l1_51_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 54 then
          if hle : s ≤ 52 then
            have hs : s = 52 := by omega
            subst hs
            exact log_bound_of_w9_inner_cert_ge (m_split := 8) (uSplit := 264379690) hyp (by decide) uSplit_l1_52 cert_l1_52_b0 ok_l1_52_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 53 then
              have hs : s = 53 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 9) (uSplit := 297935994) hyp (by decide) uSplit_l1_53 cert_l1_53_b0 ok_l1_53_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 54 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 10) (uSplit := 331507906) hyp (by decide) uSplit_l1_54 cert_l1_54_b0 ok_l1_54_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 56 then
            if hle : s ≤ 55 then
              have hs : s = 55 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 11) (uSplit := 365078757) hyp (by decide) uSplit_l1_55 cert_l1_55_b0 ok_l1_55_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 56 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 12) (uSplit := 398634631) hyp (by decide) uSplit_l1_56 cert_l1_56_b0 ok_l1_56_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 57 then
              have hs : s = 57 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 13) (uSplit := 432164043) hyp (by decide) uSplit_l1_57 cert_l1_57_b0 ok_l1_57_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 58 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 14) (uSplit := 465657577) hyp (by decide) uSplit_l1_58 cert_l1_58_b0 ok_l1_58_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 65 then
        if hle : s ≤ 61 then
          if hle : s ≤ 59 then
            have hs : s = 59 := by omega
            subst hs
            exact log_bound_of_w9_inner_cert_ge (m_split := 15) (uSplit := 499107612) hyp (by decide) uSplit_l1_59 cert_l1_59_b0 ok_l1_59_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 60 then
              have hs : s = 60 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 16) (uSplit := 532508069) hyp (by decide) uSplit_l1_60 cert_l1_60_b0 ok_l1_60_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 61 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 17) (uSplit := 565854204) hyp (by decide) uSplit_l1_61 cert_l1_61_b0 ok_l1_61_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 63 then
            if hle : s ≤ 62 then
              have hs : s = 62 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 18) (uSplit := 599142438) hyp (by decide) uSplit_l1_62 cert_l1_62_b0 ok_l1_62_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 63 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 19) (uSplit := 632370438) hyp (by decide) uSplit_l1_63 cert_l1_63_b0 ok_l1_63_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 64 then
              have hs : s = 64 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 20) (uSplit := 665536568) hyp (by decide) uSplit_l1_64 cert_l1_64_b0 ok_l1_64_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 65 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 21) (uSplit := 698639967) hyp (by decide) uSplit_l1_65 cert_l1_65_b0 ok_l1_65_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 68 then
          if hle : s ≤ 66 then
            have hs : s = 66 := by omega
            subst hs
            exact log_bound_of_w9_inner_cert_ge (m_split := 22) (uSplit := 731680442) hyp (by decide) uSplit_l1_66 cert_l1_66_b0 ok_l1_66_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 67 then
              have hs : s = 67 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 23) (uSplit := 764658410) hyp (by decide) uSplit_l1_67 cert_l1_67_b0 ok_l1_67_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 68 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 24) (uSplit := 797574808) hyp (by decide) uSplit_l1_68 cert_l1_68_b0 ok_l1_68_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 70 then
            if hle : s ≤ 69 then
              have hs : s = 69 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 25) (uSplit := 830431041) hyp (by decide) uSplit_l1_69 cert_l1_69_b0 ok_l1_69_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 70 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 26) (uSplit := 863228926) hyp (by decide) uSplit_l1_70 cert_l1_70_b0 ok_l1_70_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 71 then
              have hs : s = 71 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 27) (uSplit := 895970646) hyp (by decide) uSplit_l1_71 cert_l1_71_b0 ok_l1_71_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 72 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 28) (uSplit := 928658709) hyp (by decide) uSplit_l1_72 cert_l1_72_b0 ok_l1_72_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 86 then
      if hle : s ≤ 79 then
        if hle : s ≤ 75 then
          if hle : s ≤ 73 then
            have hs : s = 73 := by omega
            subst hs
            exact log_bound_of_w9_inner_cert_ge (m_split := 29) (uSplit := 961296262) hyp (by decide) uSplit_l1_73 cert_l1_73_b0 ok_l1_73_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 74 then
              have hs : s = 74 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 30) (uSplit := 993886362) hyp (by decide) uSplit_l1_74 cert_l1_74_b0 ok_l1_74_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 75 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 31) (uSplit := 1026432368) hyp (by decide) uSplit_l1_75 cert_l1_75_b0 ok_l1_75_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 77 then
            if hle : s ≤ 76 then
              have hs : s = 76 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 32) (uSplit := 1058937810) hyp (by decide) uSplit_l1_76 cert_l1_76_b0 ok_l1_76_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 77 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 33) (uSplit := 1091406409) hyp (by decide) uSplit_l1_77 cert_l1_77_b0 ok_l1_77_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 78 then
              have hs : s = 78 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 34) (uSplit := 1123842046) hyp (by decide) uSplit_l1_78 cert_l1_78_b0 ok_l1_78_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 79 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 35) (uSplit := 1156248714) hyp (by decide) uSplit_l1_79 cert_l1_79_b0 ok_l1_79_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 82 then
          if hle : s ≤ 80 then
            have hs : s = 80 := by omega
            subst hs
            exact log_bound_of_w9_inner_cert_ge (m_split := 36) (uSplit := 1188630589) hyp (by decide) uSplit_l1_80 cert_l1_80_b0 ok_l1_80_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 81 then
              have hs : s = 81 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 37) (uSplit := 1220992025) hyp (by decide) uSplit_l1_81 cert_l1_81_b0 ok_l1_81_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 82 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 38) (uSplit := 1253337433) hyp (by decide) uSplit_l1_82 cert_l1_82_b0 ok_l1_82_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 84 then
            if hle : s ≤ 83 then
              have hs : s = 83 := by omega
              subst hs
              exact log_bound_of_w9_inner_cert_ge (m_split := 39) (uSplit := 1285671360) hyp (by decide) uSplit_l1_83 cert_l1_83_b0 ok_l1_83_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 84 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 40) (uSplit := 1317998575) (by decide) uSplit_l1_84 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_84_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_84_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_84_b2))) hyp hlgsLo hlgsHi
          else
            if hle : s ≤ 85 then
              have hs : s = 85 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 41) (uSplit := 1350323468) (by decide) uSplit_l1_85 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_85_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_85_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_85_b2))) hyp hlgsLo hlgsHi
            else
              have hs : s = 86 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 42) (uSplit := 1382651203) (by decide) uSplit_l1_86 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_86_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_86_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_86_b2))) hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 93 then
        if hle : s ≤ 89 then
          if hle : s ≤ 87 then
            have hs : s = 87 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 43) (uSplit := 1414986410) (by decide) uSplit_l1_87 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_87_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_87_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_87_b2))) hyp hlgsLo hlgsHi
          else
            if hle : s ≤ 88 then
              have hs : s = 88 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 44) (uSplit := 1447334317) (by decide) uSplit_l1_88 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_88_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_88_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_88_b2))) hyp hlgsLo hlgsHi
            else
              have hs : s = 89 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 45) (uSplit := 1479689795) (by decide) uSplit_l1_89 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_89_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_89_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_89_b2))) hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 91 then
            if hle : s ≤ 90 then
              have hs : s = 90 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 46) (uSplit := 1512048637) (by decide) uSplit_l1_90 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_90_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_90_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_90_b2))) hyp hlgsLo hlgsHi
            else
              have hs : s = 91 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 47) (uSplit := 1544407358) (by decide) uSplit_l1_91 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_91_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_91_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_91_b2))) hyp hlgsLo hlgsHi
          else
            if hle : s ≤ 92 then
              have hs : s = 92 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 48) (uSplit := 1576763085) (by decide) uSplit_l1_92 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_92_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_92_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_92_b2))) hyp hlgsLo hlgsHi
            else
              have hs : s = 93 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 49) (uSplit := 1609113460) (by decide) uSplit_l1_93 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_93_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_93_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_93_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_93_b3 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_93_b4))))) hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 97 then
          if hle : s ≤ 95 then
            if hle : s ≤ 94 then
              have hs : s = 94 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 50) (uSplit := 1641456565) (by decide) uSplit_l1_94 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_94_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_94_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_94_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_94_b3 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_94_b4))))) hyp hlgsLo hlgsHi
            else
              have hs : s = 95 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 51) (uSplit := 1673790848) (by decide) uSplit_l1_95 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_95_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_95_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_95_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_95_b3 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_95_b4))))) hyp hlgsLo hlgsHi
          else
            if hle : s ≤ 96 then
              have hs : s = 96 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 52) (uSplit := 1706115088) (by decide) uSplit_l1_96 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_96_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_96_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_96_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_96_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_96_b4 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_96_b5)))))) hyp hlgsLo hlgsHi
            else
              have hs : s = 97 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 53) (uSplit := 1738428337) (by decide) uSplit_l1_97 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_97_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_97_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_97_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_97_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_97_b4 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_97_b5)))))) hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 99 then
            if hle : s ≤ 98 then
              have hs : s = 98 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 54) (uSplit := 1770729897) (by decide) uSplit_l1_98 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_98_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_98_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_98_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_98_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_98_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_98_b5 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_98_b6 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_98_b7)))))))) hyp hlgsLo hlgsHi
            else
              have hs : s = 99 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 55) (uSplit := 1803019280) (by decide) uSplit_l1_99 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_99_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_99_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_99_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_99_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_99_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_99_b5 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_99_b6))))))) hyp hlgsLo hlgsHi
          else
            if hle : s ≤ 100 then
              have hs : s = 100 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 56) (uSplit := 1835296163) (by decide) uSplit_l1_100 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_100_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_100_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_100_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_100_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_100_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_100_b5 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_100_b6 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_100_b7)))))))) hyp hlgsLo hlgsHi
            else
              have hs : s = 101 := by omega
              subst hs
              exact log_bound_of_w9_buckets_ge (m_split := 57) (uSplit := 1867560409) (by decide) uSplit_l1_101 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b5 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b6 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b7 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b8 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b9 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b10 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b11 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b12 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b13 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l1_101_b14 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l1_101_b15)))))))))))))))) hyp hlgsLo hlgsHi

theorem w6_l2_log_bound {s : Nat} (h1 : 102 ≤ s) (h2 : s ≤ 125) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 101 (s - 101) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2BoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 113 then
    if hle : s ≤ 107 then
      if hle : s ≤ 104 then
        if hle : s ≤ 102 then
          have hs : s = 102 := by omega
          subst hs
          exact log_bound_of_w9_buckets_ge (m_split := 1) (uSplit := 43434013) (by decide) uSplit_l2_102 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_102_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_102_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_102_b2))) hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 103 then
            have hs : s = 103 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 2) (uSplit := 87207099) (by decide) uSplit_l2_103 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_103_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_103_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_103_b2))) hyp hlgsLo hlgsHi
          else
            have hs : s = 104 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 3) (uSplit := 131279769) (by decide) uSplit_l2_104 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_104_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_104_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_104_b2))) hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 105 then
          have hs : s = 105 := by omega
          subst hs
          exact log_bound_of_w9_buckets_ge (m_split := 4) (uSplit := 175617786) (by decide) uSplit_l2_105 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_105_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_105_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_105_b2))) hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 106 then
            have hs : s = 106 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 5) (uSplit := 220191118) (by decide) uSplit_l2_106 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_106_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_106_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_106_b2))) hyp hlgsLo hlgsHi
          else
            have hs : s = 107 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 6) (uSplit := 264973191) (by decide) uSplit_l2_107 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_107_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_107_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_107_b2))) hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 110 then
        if hle : s ≤ 108 then
          have hs : s = 108 := by omega
          subst hs
          exact log_bound_of_w9_buckets_ge (m_split := 7) (uSplit := 309940305) (by decide) uSplit_l2_108 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_108_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_108_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_108_b2))) hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 109 then
            have hs : s = 109 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 8) (uSplit := 355071193) (by decide) uSplit_l2_109 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_109_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_109_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_109_b2))) hyp hlgsLo hlgsHi
          else
            have hs : s = 110 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 9) (uSplit := 400346715) (by decide) uSplit_l2_110 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_110_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_110_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_110_b2))) hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 111 then
          have hs : s = 111 := by omega
          subst hs
          exact log_bound_of_w9_buckets_ge (m_split := 10) (uSplit := 445749532) (by decide) uSplit_l2_111 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_111_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_111_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_111_b2))) hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 112 then
            have hs : s = 112 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 11) (uSplit := 491263991) (by decide) uSplit_l2_112 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_112_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_112_b1 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_112_b2))) hyp hlgsLo hlgsHi
          else
            have hs : s = 113 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 12) (uSplit := 536875808) (by decide) uSplit_l2_113 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_113_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_113_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_113_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_113_b3 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_113_b4))))) hyp hlgsLo hlgsHi
  else
    if hle : s ≤ 119 then
      if hle : s ≤ 116 then
        if hle : s ≤ 114 then
          have hs : s = 114 := by omega
          subst hs
          exact log_bound_of_w9_buckets_ge (m_split := 13) (uSplit := 582571966) (by decide) uSplit_l2_114 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_114_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_114_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_114_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_114_b3 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_114_b4))))) hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 115 then
            have hs : s = 115 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 14) (uSplit := 628340569) (by decide) uSplit_l2_115 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_115_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_115_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_115_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_115_b3 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_115_b4))))) hyp hlgsLo hlgsHi
          else
            have hs : s = 116 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 15) (uSplit := 674170737) (by decide) uSplit_l2_116 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_116_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_116_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_116_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_116_b3 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_116_b4))))) hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 117 then
          have hs : s = 117 := by omega
          subst hs
          exact log_bound_of_w9_buckets_ge (m_split := 16) (uSplit := 720052509) (by decide) uSplit_l2_117 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_117_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_117_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_117_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_117_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_117_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_117_b5 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_117_b6))))))) hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 118 then
            have hs : s = 118 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 17) (uSplit := 765976754) (by decide) uSplit_l2_118 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_118_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_118_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_118_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_118_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_118_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_118_b5 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_118_b6))))))) hyp hlgsLo hlgsHi
          else
            have hs : s = 119 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 18) (uSplit := 811935095) (by decide) uSplit_l2_119 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_119_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_119_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_119_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_119_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_119_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_119_b5 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_119_b6))))))) hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 122 then
        if hle : s ≤ 120 then
          have hs : s = 120 := by omega
          subst hs
          exact log_bound_of_w9_buckets_ge (m_split := 19) (uSplit := 857919961) (by decide) uSplit_l2_120 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_120_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_120_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_120_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_120_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_120_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_120_b5 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_120_b6))))))) hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 121 then
            have hs : s = 121 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 20) (uSplit := 903924322) (by decide) uSplit_l2_121 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_121_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_121_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_121_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_121_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_121_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_121_b5 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_121_b6))))))) hyp hlgsLo hlgsHi
          else
            have hs : s = 122 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 21) (uSplit := 949941713) (by decide) uSplit_l2_122 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_122_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_122_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_122_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_122_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_122_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_122_b5 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_122_b6 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_122_b7 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_122_b8))))))))) hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 123 then
          have hs : s = 123 := by omega
          subst hs
          exact log_bound_of_w9_buckets_ge (m_split := 22) (uSplit := 995966191) (by decide) uSplit_l2_123 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b5 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b6 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b7 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b8 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b9 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_123_b10 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_123_b11)))))))))))) hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 124 then
            have hs : s = 124 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 23) (uSplit := 1041992316) (by decide) uSplit_l2_124 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b5 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b6 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b7 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b8 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b9 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b10 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b11 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b12 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_124_b13 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_124_b14))))))))))))))) hyp hlgsLo hlgsHi
          else
            have hs : s = 125 := by omega
            subst hs
            exact log_bound_of_w9_buckets_ge (m_split := 24) (uSplit := 1088015083) (by decide) uSplit_l2_125 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b0 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b1 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b2 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b3 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b4 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b5 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b6 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b7 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b8 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b9 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b10 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b11 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b12 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b13 (BucketsOkW9.step rfl (by decide) rfl rfl (by decide) ok_l2_125_b14 (BucketsOkW9.last rfl (by decide) rfl rfl (by decide) ok_l2_125_b15)))))))))))))))) hyp hlgsLo hlgsHi

#print axioms w6_l0_log_bound
#print axioms w6_l1_log_bound
#print axioms w6_l2_log_bound
#print axioms exp_l0Bound_le
#print axioms exp_l1Bound_le
#print axioms exp_l2Bound_le

end HermiteSVP.W6.CertsBase
