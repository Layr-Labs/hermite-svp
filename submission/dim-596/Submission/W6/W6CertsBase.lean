import Submission.W6.W6CertsHelpers
import Submission.W6.W6FarkasDataL0
import Submission.W6.W6FarkasDataL1a
import Submission.W6.W6FarkasDataL1b
import Submission.W6.W6FarkasDataL2a
import Submission.W6.W6FarkasDataL2b
import Submission.W6.W6FarkasDataL3a
import Submission.W6.W6FarkasDataL3b
import Submission.W6.W6FarkasDataL3c1
import Submission.W6.W6FarkasDataL3c2
import Submission.W6.W6FarkasDataL3d1
import Submission.W6.W6FarkasDataL3d2
import Submission.W6.W6FarkasDataL3d3

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.W6.CertsBase

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.W6FarkasDataL0 HermiteSVP.W6.W6FarkasDataL1a HermiteSVP.W6.W6FarkasDataL1b
open HermiteSVP.W6.W6FarkasDataL2a HermiteSVP.W6.W6FarkasDataL2b
open HermiteSVP.W6.W6FarkasDataL3a HermiteSVP.W6.W6FarkasDataL3b
open HermiteSVP.W6.W6FarkasDataL3c1 HermiteSVP.W6.W6FarkasDataL3c2
open HermiteSVP.W6.W6FarkasDataL3d1 HermiteSVP.W6.W6FarkasDataL3d2 HermiteSVP.W6.W6FarkasDataL3d3

def l0BoundQ24Arr : Array Nat := #[
  69985777, 73343319, 78437786, 85376292, 94153230, 104720824, 117021452, 131007219, 146638797, 163868124, 182691978, 203077359, 223909105, 246126988, 269867483, 295117359, 321265964, 348477004, 377884177, 407276223, 438136728, 471765971, 504846427, 539371614, 576065939, 613621476, 651554124, 691656889, 733310717, 775619919, 818749594, 864022378, 910693966, 958785333, 1006393504, 1056698389, 1108418545, 1160547237, 1214474487, 1270089687, 1326611068, 1383397887, 1442299127, 1502928538
]
def l0BoundQ24 (s : Nat) : Nat := l0BoundQ24Arr.getD (s - 2) 0
def W6_L0_NODE_CAP : Nat := 803085021227930103826507993637553065999

def l1BoundQ24Arr : Array Nat := #[
  1116891197, 1152069389, 1188647649, 1616641779, 1263541942, 1302562586, 1342579759, 1603067167, 1668695112, 1735233065, 1727726738, 1788376544, 1602808502, 1649201856, 1696740783, 1745013035, 1794129835, 1610784446, 1652463498, 1570818323, 1615461856, 1652631417, 1648277702, 1749273115, 1773154992, 1794787454, 1775647262, 1794926017, 1787542428, 1784632574, 1782949799, 1802767653, 1795161382, 1771972605, 1783391067, 1789250222, 1773343053, 1797708564, 1787288106, 1787347994, 1795173031, 1786884992, 1794293471, 1802550527, 1801879080
]
def l1BoundQ24 (s : Nat) : Nat := l1BoundQ24Arr.getD (s - 46) 0
def W6_L1_NODE_CAP : Nat := 46385961378074052236671252057433296628902213271

def W6_TOP_INNER_BOUND_Q24 : Nat := 2480000000
def W6_TOP_INNER_NODE_CAP : Nat := 15747434347082635494724877600725974969740343368368527501133455397

def l2LowBoundQ24Arr : Array Nat := #[
  2025771752,
  2061154140,
  2054109117,
  2053768222,
  2048694987,
  1971709636,
  1999191992,
  2031132146,
  2065009121,
  2052968912,
  2082247646,
  2092805958,
  2073010101,
  2076391771,
  2070069240,
  2077745493,
  2082550308,
  2079191660,
  2090215530,
  2088379488,
  2083845789,
  2091986857,
  2096964732,
  2113841763
]
def l2LowBoundQ24 (s : Nat) : Nat := l2LowBoundQ24Arr.getD (s - 91) 0
def l2LowNodeCapArr : Array Nat := #[
  27483250721179666349916729458586789012084559279088126,
  226454797081494433333949291851374431015890565026666521,
  148800259483733745871594127615205671463361352474304430,
  145807294034510651466694543860151324433768517098326653,
  107758996201346962060706310447341686728468183255821285,
  1095503296905066648107583643102806428156231335774505,
  5636643616489767936442866569917627893283645250379677,
  37828784887413815182803842597608241869714831453795739,
  284944771942872828705032227752819037295078632536964266,
  139023518213346029852373165158133624140453362724398900,
  796153127038362631385891994450236745483331861567463548,
  1493871574221196481926376073435854210322909825922357492,
  459065445289213690111247845908219835762684631981631924,
  561586955718051415256567410989254839210803065942991546,
  385253722670421010425538833410952808878721614543066879,
  608785013633197320730050353836372765855113513395897111,
  810646112183432860008743647399058927660186657832325788,
  663601253145328373368118108734345945717507856611148717,
  1280129934364813074603020427348147641021355846408953748,
  1147428294537214008840701390285683844980690905427357551,
  875721647389534044211381135029694813116218727991137870,
  1422684129703929074419204961063691977736588732020848642,
  1914203698249709783033138966267630729296163955894969669,
  5234405320361832043204595259673624114084690375585517387
]
def l2LowNodeCap (s : Nat) : Nat := l2LowNodeCapArr.getD (s - 91) 0
def w6L2Enum8CapArr : Array Nat := #[
  3267094298980239198976212638848005270343358665165493766250,
  27474820578310103510426267523652839919022823822319929952350,
  18421601074391106342567525322233453464399025585266944399200,
  18415590144787351191110482594183339035770895604264624526200,
  13882149860007321857127202736811896444344463272327134667900,
  143922753083122547217050067049238982917386384911619950000,
  755033697627691416717427582694305539569138418698328421900,
  5165556735020391097707107189756352351147551401937455530600,
  39657466235469771980304405457520672005669177481312786347950,
  19717148489681094938417610838321341109828504206975054596800,
  115044932165931399539063040027811596136809510386676461046000,
  219899435010630199660417534947663808063710643102055655222400,
  68825868662693557387466262799622943405732630493300317929950,
  85740888646272749598795199547790792067887393658352885608300,
  59888110402955269889272506203814190268496256361644614741900,
  96340902789052328179862507207885452438503089496895184624500,
  130575736543704087551043864363484450396781975962303250921100,
  108781596887695906540043991555604479095356537592310321763800,
  213527167731762185199529713768321998219547811716099753832000,
  194719944613036298056788127800662068857062699213749136887400,
  151172507580763978710190342362180108621657057230275614919750,
  249789514587129856612582599102134990295134504335526874024850,
  341783462789977939160339286395822456314097085135567111210100,
  950312938055691989278046375953632214137280922216314497817200
]
def w6L2Enum8Cap (s : Nat) : Nat := w6L2Enum8CapArr.getD (s - 91) 0

def l3LowBoundQ24Arr : Array Nat := #[
  2325914515,
  2339797211,
  2339309928,
  2335043779,
  2340031073,
  2339664706,
  2337709734,
  2336792182,
  2338159684
]
def l3LowBoundQ24 (s : Nat) : Nat := l3LowBoundQ24Arr.getD (s - 115) 0
def l3LowNodeCapArr : Array Nat := #[
  1616408783037023568117884330539122709513643131436335714542648,
  3697572668712490171614927651030248219849813357494107168273457,
  3591723086565383734939852190371630741633056638283753884858478,
  2785282796120682137330418977243550340829726053851609025317914,
  3749475423034404737600633533814330455346526404507821865407237,
  3668484372327181230093522219378039576153624800720181828181375,
  3264977199102431282822791582285640096936686308441594634261157,
  3091209291613632737513577389591731564709989575984673244022951,
  3353725891170864684014305968663648093346774863537959731050023
]
def l3LowNodeCap (s : Nat) : Nat := l3LowNodeCapArr.getD (s - 115) 0
def w6L3Enum8CapArr : Array Nat := #[
  298350739569616528495734097818760738918499440349628558543363104650,
  693761928266684738716029945280153994101576976448450256270311972000,
  684946387199166934383777583912558909519300906888018310825574573400,
  539791584402829415532022700236184584653193278842806484199419521600,
  738370616239183920303075422679697549628289146010688274765069850450,
  733977148597436338136453734772267562627813874559464407906046279950,
  663611260963879181217840025226280046596829408861199444692348748500,
  638184625514742254101028669827577550025248088603471525479079913300,
  703197398578584671378067948876778270825382826907458292859864383350,
  930878430014963451940983093029374876403251363513971493867168353000,
  2860207539263824551773495830179436824644475353064437240079675585800,
  1722638200367381234667867278856663476548355051838078464058497837200,
  2869443917507905575510961474402868560985771657092747246712130455250,
  2586030125320869497340116645646791062455083460332976427276360196300,
  2599034409454243571529914892036642583573474012351847667701727095000,
  5541529166477910568157621195658961691069927079885479118551566064650
]
def w6L3Enum8Cap (s : Nat) : Nat := w6L3Enum8CapArr.getD (s - 115) 0

private def checkL0ExpCaps : Bool :=
  (List.range' 2 44).all fun s => expMulCheckNat 1 (l0BoundQ24 s) D24 W6_L0_NODE_CAP 1
private theorem checkL0ExpCaps_true : checkL0ExpCaps = true := by decide

theorem exp_l0Bound_le {s : Nat} (h1 : 2 ≤ s) (h2 : s ≤ 45) :
    Real.exp ((l0BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (W6_L0_NODE_CAP : ℝ) := by
  have hmem : s ∈ List.range' 2 44 := by rw [List.mem_range']; exact ⟨s - 2, by omega, by omega⟩
  simpa using (expMulCheckNat_sound (List.all_eq_true.mp checkL0ExpCaps_true s hmem)).2.2

private def checkL1ExpCaps : Bool :=
  (List.range' 46 45).all fun s => expMulCheckNat 1 (l1BoundQ24 s) D24 W6_L1_NODE_CAP 1
private theorem checkL1ExpCaps_true : checkL1ExpCaps = true := by decide

theorem exp_l1Bound_le {s : Nat} (h1 : 46 ≤ s) (h2 : s ≤ 90) :
    Real.exp ((l1BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (W6_L1_NODE_CAP : ℝ) := by
  have hmem : s ∈ List.range' 46 45 := by rw [List.mem_range']; exact ⟨s - 46, by omega, by omega⟩
  simpa using (expMulCheckNat_sound (List.all_eq_true.mp checkL1ExpCaps_true s hmem)).2.2

private theorem checkTopInnerExp_true : expMulCheckNat 1 W6_TOP_INNER_BOUND_Q24 D24 W6_TOP_INNER_NODE_CAP 1 = true := by decide

private def checkL2LowExpCaps : Bool :=
  (List.range' 91 24).all fun s =>
    let N := l2LowNodeCap s
    let c := DW5Caps.unif N
    expMulCheckNat 1 (l2LowBoundQ24 s) D24 N 1 &&
    Nat.ble (w6EnumCyFn s c.toFn + 7 * w6EnumCyFn s (c.div 1000000).toFn) (w6L2Enum8Cap s)
private theorem checkL2LowExpCaps_true : checkL2LowExpCaps = true := by decide

private theorem exp_l2LowBound_le {s : Nat} (h1 : 91 ≤ s) (h2 : s ≤ 114) :
    Real.exp ((l2LowBoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (l2LowNodeCap s : ℝ) := by
  have hmem : s ∈ List.range' 91 24 := by rw [List.mem_range']; exact ⟨s - 91, by omega, by omega⟩
  have hall := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkL2LowExpCaps_true s hmem)
  simpa using (expMulCheckNat_sound hall.1).2.2

private theorem cy_l2Low_le {s : Nat} (h1 : 91 ≤ s) (h2 : s ≤ 114) :
    w6EnumCyFn s (DW5Caps.unif (l2LowNodeCap s)).toFn +
      7 * w6EnumCyFn s ((DW5Caps.unif (l2LowNodeCap s)).div 1000000).toFn ≤ w6L2Enum8Cap s := by
  have hmem : s ∈ List.range' 91 24 := by rw [List.mem_range']; exact ⟨s - 91, by omega, by omega⟩
  have hall := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkL2LowExpCaps_true s hmem)
  exact Nat.le_of_ble_eq_true hall.2

private def checkL3LowExpCaps : Bool :=
  (List.range' 115 9).all fun s =>
    let N := l3LowNodeCap s
    let c := DW5Caps.unif N
    expMulCheckNat 1 (l3LowBoundQ24 s) D24 N 1 &&
    Nat.ble (w6EnumCyFn s c.toFn + 7 * w6EnumCyFn s (c.div 1000000).toFn) (w6L3Enum8Cap s)
private theorem checkL3LowExpCaps_true : checkL3LowExpCaps = true := by decide

private theorem exp_l3LowBound_le {s : Nat} (h1 : 115 ≤ s) (h2 : s ≤ 123) :
    Real.exp ((l3LowBoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (l3LowNodeCap s : ℝ) := by
  have hmem : s ∈ List.range' 115 9 := by rw [List.mem_range']; exact ⟨s - 115, by omega, by omega⟩
  have hall := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkL3LowExpCaps_true s hmem)
  simpa using (expMulCheckNat_sound hall.1).2.2

private theorem cy_l3Low_le {s : Nat} (h1 : 115 ≤ s) (h2 : s ≤ 123) :
    w6EnumCyFn s (DW5Caps.unif (l3LowNodeCap s)).toFn +
      7 * w6EnumCyFn s ((DW5Caps.unif (l3LowNodeCap s)).div 1000000).toFn ≤ w6L3Enum8Cap s := by
  have hmem : s ∈ List.range' 115 9 := by rw [List.mem_range']; exact ⟨s - 115, by omega, by omega⟩
  have hall := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkL3LowExpCaps_true s hmem)
  exact Nat.le_of_ble_eq_true hall.2

theorem exp_topInnerBound_le :
    Real.exp ((W6_TOP_INNER_BOUND_Q24 : ℝ) / (D24 : ℝ)) ≤ (W6_TOP_INNER_NODE_CAP : ℝ) := by
  simpa using (expMulCheckNat_sound checkTopInnerExp_true).2.2

def W6_TOP_INNER_CY_CAP : Nat :=
  (25 * 130 * 130 + 350 * 130 + 1500) * (W6_TOP_INNER_NODE_CAP / 2 + 1) + 2000

theorem w6TopInner_le_cap {s : Nat} (h1 : 1 ≤ s) (h2 : s ≤ 130) :
    w6EnumCyFn s (fun _ => W6_TOP_INNER_NODE_CAP) ≤ W6_TOP_INNER_CY_CAP := by
  have hconst := w6EnumCyFn_const_le (N := W6_TOP_INNER_NODE_CAP) h1
  have hmono : 25 * s * s + 350 * s + 1500 ≤ 25 * 130 * 130 + 350 * 130 + 1500 := by nlinarith
  have hmul : (25 * s * s + 350 * s + 1500) * (W6_TOP_INNER_NODE_CAP / 2 + 1) + 2000 ≤ W6_TOP_INNER_CY_CAP :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hmono) 2000
  exact hconst.trans hmul

theorem w6_l0_log_bound {s : Nat} (h1 : 2 ≤ s) (h2 : s ≤ 45) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 2 0 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 4 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l0BoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 23 then
    if hle : s ≤ 12 then
      if hle : s ≤ 7 then
        if hle : s ≤ 4 then
          if hle : s ≤ 3 then
            if hle : s ≤ 2 then
              have hs : s = 2 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_2 ok_l0_2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 3 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_3 ok_l0_3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 4 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_4 ok_l0_4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 6 then
            if hle : s ≤ 5 then
              have hs : s = 5 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_5 ok_l0_5 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 6 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_6 ok_l0_6 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 7 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_7 ok_l0_7 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 10 then
          if hle : s ≤ 9 then
            if hle : s ≤ 8 then
              have hs : s = 8 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_8 ok_l0_8 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 9 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_9 ok_l0_9 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 10 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_10 ok_l0_10 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 11 then
            have hs : s = 11 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_11 ok_l0_11 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 12 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_12 ok_l0_12 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 18 then
        if hle : s ≤ 15 then
          if hle : s ≤ 14 then
            if hle : s ≤ 13 then
              have hs : s = 13 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_13 ok_l0_13 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 14 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_14 ok_l0_14 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 15 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_15 ok_l0_15 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 17 then
            if hle : s ≤ 16 then
              have hs : s = 16 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_16 ok_l0_16 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 17 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_17 ok_l0_17 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 18 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_18 ok_l0_18 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 21 then
          if hle : s ≤ 20 then
            if hle : s ≤ 19 then
              have hs : s = 19 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_19 ok_l0_19 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 20 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_20 ok_l0_20 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 21 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_21 ok_l0_21 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 22 then
            have hs : s = 22 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_22 ok_l0_22 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 23 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_23 ok_l0_23 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 34 then
      if hle : s ≤ 29 then
        if hle : s ≤ 26 then
          if hle : s ≤ 25 then
            if hle : s ≤ 24 then
              have hs : s = 24 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_24 ok_l0_24 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 25 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_25 ok_l0_25 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 26 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_26 ok_l0_26 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 28 then
            if hle : s ≤ 27 then
              have hs : s = 27 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_27 ok_l0_27 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 28 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_28 ok_l0_28 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 29 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_29 ok_l0_29 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 32 then
          if hle : s ≤ 31 then
            if hle : s ≤ 30 then
              have hs : s = 30 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_30 ok_l0_30 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 31 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_31 ok_l0_31 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 32 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_32 ok_l0_32 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 33 then
            have hs : s = 33 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_33 ok_l0_33 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 34 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_34 ok_l0_34 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 40 then
        if hle : s ≤ 37 then
          if hle : s ≤ 36 then
            if hle : s ≤ 35 then
              have hs : s = 35 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_35 ok_l0_35 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 36 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_36 ok_l0_36 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 37 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_37 ok_l0_37 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 39 then
            if hle : s ≤ 38 then
              have hs : s = 38 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_38 ok_l0_38 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 39 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_39 ok_l0_39 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 40 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_40 ok_l0_40 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 43 then
          if hle : s ≤ 42 then
            if hle : s ≤ 41 then
              have hs : s = 41 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_41 ok_l0_41 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 42 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_42 ok_l0_42 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 43 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_43 ok_l0_43 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 44 then
            have hs : s = 44 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_44 ok_l0_44 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 45 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_45 ok_l0_45 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l3_dw5_s130 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 130 114 16 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 130 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 130 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 130 18 z lgsR caps ∧
      w6EnumCyFn 130 caps.toFn + 7 * w6EnumCyFn 130 (caps.div 1000000).toFn ≤ w6L3Enum8Cap 130 := by
  by_cases h1 : (∑ j ∈ Finset.Ico 0 130, z j) ≤ (((130 : Int) * 11576279 : Int) : ℝ) / (D24 : ℝ)
  · exact w6_l3_dw5_130_slice1 hyp hlgsLo hlgsHi h1
  · by_cases h2 : (∑ j ∈ Finset.Ico 0 130, z j) ≤ (((130 : Int) * 22145925 : Int) : ℝ) / (D24 : ℝ)
    · exact w6_l3_dw5_130_slice2 hyp hlgsLo hlgsHi h1 h2
    · exact w6_l3_dw5_130_slice3 hyp hlgsLo hlgsHi h2

theorem w6_l1_log_bound {s : Nat} (h1 : 46 ≤ s) (h2 : s ≤ 90) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 45 (s - 45) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 10 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 68 then
    if hle : s ≤ 57 then
      if hle : s ≤ 51 then
        if hle : s ≤ 48 then
          if hle : s ≤ 47 then
            if hle : s ≤ 46 then
              have hs : s = 46 := by omega
              subst hs
              exact w6_l1_log_s46 hyp hlgsLo hlgsHi
            else
              have hs : s = 47 := by omega
              subst hs
              exact w6_l1_log_s47 hyp hlgsLo hlgsHi
          else
            have hs : s = 48 := by omega
            subst hs
            exact w6_l1_log_s48 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 50 then
            if hle : s ≤ 49 then
              have hs : s = 49 := by omega
              subst hs
              exact w6_l1_log_s49 hyp hlgsLo hlgsHi
            else
              have hs : s = 50 := by omega
              subst hs
              exact w6_l1_log_s50 hyp hlgsLo hlgsHi
          else
            have hs : s = 51 := by omega
            subst hs
            exact w6_l1_log_s51 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 54 then
          if hle : s ≤ 53 then
            if hle : s ≤ 52 then
              have hs : s = 52 := by omega
              subst hs
              exact w6_l1_log_s52 hyp hlgsLo hlgsHi
            else
              have hs : s = 53 := by omega
              subst hs
              exact w6_l1_log_s53 hyp hlgsLo hlgsHi
          else
            have hs : s = 54 := by omega
            subst hs
            exact w6_l1_log_s54 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 56 then
            if hle : s ≤ 55 then
              have hs : s = 55 := by omega
              subst hs
              exact w6_l1_log_s55 hyp hlgsLo hlgsHi
            else
              have hs : s = 56 := by omega
              subst hs
              exact w6_l1_log_s56 hyp hlgsLo hlgsHi
          else
            have hs : s = 57 := by omega
            subst hs
            exact w6_l1_log_s57 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 63 then
        if hle : s ≤ 60 then
          if hle : s ≤ 59 then
            if hle : s ≤ 58 then
              have hs : s = 58 := by omega
              subst hs
              exact w6_l1_log_s58 hyp hlgsLo hlgsHi
            else
              have hs : s = 59 := by omega
              subst hs
              exact w6_l1_log_s59 hyp hlgsLo hlgsHi
          else
            have hs : s = 60 := by omega
            subst hs
            exact w6_l1_log_s60 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 62 then
            if hle : s ≤ 61 then
              have hs : s = 61 := by omega
              subst hs
              exact w6_l1_log_s61 hyp hlgsLo hlgsHi
            else
              have hs : s = 62 := by omega
              subst hs
              exact w6_l1_log_s62 hyp hlgsLo hlgsHi
          else
            have hs : s = 63 := by omega
            subst hs
            exact w6_l1_log_s63 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 66 then
          if hle : s ≤ 65 then
            if hle : s ≤ 64 then
              have hs : s = 64 := by omega
              subst hs
              exact w6_l1_log_s64 hyp hlgsLo hlgsHi
            else
              have hs : s = 65 := by omega
              subst hs
              exact w6_l1_log_s65 hyp hlgsLo hlgsHi
          else
            have hs : s = 66 := by omega
            subst hs
            exact w6_l1_log_s66 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 67 then
            have hs : s = 67 := by omega
            subst hs
            exact w6_l1_log_s67 hyp hlgsLo hlgsHi
          else
            have hs : s = 68 := by omega
            subst hs
            exact w6_l1_log_s68 hyp hlgsLo hlgsHi
  else
    if hle : s ≤ 79 then
      if hle : s ≤ 74 then
        if hle : s ≤ 71 then
          if hle : s ≤ 70 then
            if hle : s ≤ 69 then
              have hs : s = 69 := by omega
              subst hs
              exact w6_l1_log_s69 hyp hlgsLo hlgsHi
            else
              have hs : s = 70 := by omega
              subst hs
              exact w6_l1_log_s70 hyp hlgsLo hlgsHi
          else
            have hs : s = 71 := by omega
            subst hs
            exact w6_l1_log_s71 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 73 then
            if hle : s ≤ 72 then
              have hs : s = 72 := by omega
              subst hs
              exact w6_l1_log_s72 hyp hlgsLo hlgsHi
            else
              have hs : s = 73 := by omega
              subst hs
              exact w6_l1_log_s73 hyp hlgsLo hlgsHi
          else
            have hs : s = 74 := by omega
            subst hs
            exact w6_l1_log_s74 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 77 then
          if hle : s ≤ 76 then
            if hle : s ≤ 75 then
              have hs : s = 75 := by omega
              subst hs
              exact w6_l1_log_s75 hyp hlgsLo hlgsHi
            else
              have hs : s = 76 := by omega
              subst hs
              exact w6_l1_log_s76 hyp hlgsLo hlgsHi
          else
            have hs : s = 77 := by omega
            subst hs
            exact w6_l1_log_s77 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 78 then
            have hs : s = 78 := by omega
            subst hs
            exact w6_l1_log_s78 hyp hlgsLo hlgsHi
          else
            have hs : s = 79 := by omega
            subst hs
            exact w6_l1_log_s79 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 85 then
        if hle : s ≤ 82 then
          if hle : s ≤ 81 then
            if hle : s ≤ 80 then
              have hs : s = 80 := by omega
              subst hs
              exact w6_l1_log_s80 hyp hlgsLo hlgsHi
            else
              have hs : s = 81 := by omega
              subst hs
              exact w6_l1_log_s81 hyp hlgsLo hlgsHi
          else
            have hs : s = 82 := by omega
            subst hs
            exact w6_l1_log_s82 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 84 then
            if hle : s ≤ 83 then
              have hs : s = 83 := by omega
              subst hs
              exact w6_l1_log_s83 hyp hlgsLo hlgsHi
            else
              have hs : s = 84 := by omega
              subst hs
              exact w6_l1_log_s84 hyp hlgsLo hlgsHi
          else
            have hs : s = 85 := by omega
            subst hs
            exact w6_l1_log_s85 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 88 then
          if hle : s ≤ 87 then
            if hle : s ≤ 86 then
              have hs : s = 86 := by omega
              subst hs
              exact w6_l1_log_s86 hyp hlgsLo hlgsHi
            else
              have hs : s = 87 := by omega
              subst hs
              exact w6_l1_log_s87 hyp hlgsLo hlgsHi
          else
            have hs : s = 88 := by omega
            subst hs
            exact w6_l1_log_s88 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 89 then
            have hs : s = 89 := by omega
            subst hs
            exact w6_l1_log_s89 hyp hlgsLo hlgsHi
          else
            have hs : s = 90 := by omega
            subst hs
            exact w6_l1_log_s90 hyp hlgsLo hlgsHi

theorem w6_l2_log_bound {s : Nat} (h1 : 91 ≤ s) (h2 : s ≤ 114) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 90 (s - 90) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 102 then
    if hle : s ≤ 96 then
      if hle : s ≤ 93 then
        if hle : s ≤ 92 then
          if hle : s ≤ 91 then
            have hs : s = 91 := by omega
            subst hs
            exact w6_l2_log_s91 hyp hlgsLo hlgsHi
          else
            have hs : s = 92 := by omega
            subst hs
            exact w6_l2_log_s92 hyp hlgsLo hlgsHi
        else
          have hs : s = 93 := by omega
          subst hs
          exact w6_l2_log_s93 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 95 then
          if hle : s ≤ 94 then
            have hs : s = 94 := by omega
            subst hs
            exact w6_l2_log_s94 hyp hlgsLo hlgsHi
          else
            have hs : s = 95 := by omega
            subst hs
            exact w6_l2_log_s95 hyp hlgsLo hlgsHi
        else
          have hs : s = 96 := by omega
          subst hs
          exact w6_l2_log_s96 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 99 then
        if hle : s ≤ 98 then
          if hle : s ≤ 97 then
            have hs : s = 97 := by omega
            subst hs
            exact w6_l2_log_s97 hyp hlgsLo hlgsHi
          else
            have hs : s = 98 := by omega
            subst hs
            exact w6_l2_log_s98 hyp hlgsLo hlgsHi
        else
          have hs : s = 99 := by omega
          subst hs
          exact w6_l2_log_s99 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 101 then
          if hle : s ≤ 100 then
            have hs : s = 100 := by omega
            subst hs
            exact w6_l2_log_s100 hyp hlgsLo hlgsHi
          else
            have hs : s = 101 := by omega
            subst hs
            exact w6_l2_log_s101 hyp hlgsLo hlgsHi
        else
          have hs : s = 102 := by omega
          subst hs
          exact w6_l2_log_s102 hyp hlgsLo hlgsHi
  else
    if hle : s ≤ 108 then
      if hle : s ≤ 105 then
        if hle : s ≤ 104 then
          if hle : s ≤ 103 then
            have hs : s = 103 := by omega
            subst hs
            exact w6_l2_log_s103 hyp hlgsLo hlgsHi
          else
            have hs : s = 104 := by omega
            subst hs
            exact w6_l2_log_s104 hyp hlgsLo hlgsHi
        else
          have hs : s = 105 := by omega
          subst hs
          exact w6_l2_log_s105 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 107 then
          if hle : s ≤ 106 then
            have hs : s = 106 := by omega
            subst hs
            exact w6_l2_log_s106 hyp hlgsLo hlgsHi
          else
            have hs : s = 107 := by omega
            subst hs
            exact w6_l2_log_s107 hyp hlgsLo hlgsHi
        else
          have hs : s = 108 := by omega
          subst hs
          exact w6_l2_log_s108 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 111 then
        if hle : s ≤ 110 then
          if hle : s ≤ 109 then
            have hs : s = 109 := by omega
            subst hs
            exact w6_l2_log_s109 hyp hlgsLo hlgsHi
          else
            have hs : s = 110 := by omega
            subst hs
            exact w6_l2_log_s110 hyp hlgsLo hlgsHi
        else
          have hs : s = 111 := by omega
          subst hs
          exact w6_l2_log_s111 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 113 then
          if hle : s ≤ 112 then
            have hs : s = 112 := by omega
            subst hs
            exact w6_l2_log_s112 hyp hlgsLo hlgsHi
          else
            have hs : s = 113 := by omega
            subst hs
            exact w6_l2_log_s113 hyp hlgsLo hlgsHi
        else
          have hs : s = 114 := by omega
          subst hs
          exact w6_l2_log_s114 hyp hlgsLo hlgsHi

theorem w6_l2_dw5_bound {s : Nat} (h1 : 91 ≤ s) (h2 : s ≤ 114) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 90 (s - 90) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ w6L2Enum8Cap s := by
  obtain ⟨c, hc, hlog⟩ := w6_l2_log_bound h1 h2 hyp hlgsLo hlgsHi
  exact ⟨DW5Caps.unif (l2LowNodeCap s), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le h1 h2), cy_l2Low_le h1 h2⟩

private theorem w6_l3_log_bound {s : Nat} (h1 : 115 ≤ s) (h2 : s ≤ 123) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 114 (s - 114) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l3LowBoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 119 then
    if hle : s ≤ 117 then
      if hle : s ≤ 116 then
        if hle : s ≤ 115 then
          have hs : s = 115 := by omega
          subst hs
          exact w6_l3_log_s115 hyp hlgsLo hlgsHi
        else
          have hs : s = 116 := by omega
          subst hs
          exact w6_l3_log_s116 hyp hlgsLo hlgsHi
      else
        have hs : s = 117 := by omega
        subst hs
        exact w6_l3_log_s117 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 118 then
        have hs : s = 118 := by omega
        subst hs
        exact w6_l3_log_s118 hyp hlgsLo hlgsHi
      else
        have hs : s = 119 := by omega
        subst hs
        exact w6_l3_log_s119 hyp hlgsLo hlgsHi
  else
    if hle : s ≤ 121 then
      if hle : s ≤ 120 then
        have hs : s = 120 := by omega
        subst hs
        exact w6_l3_log_s120 hyp hlgsLo hlgsHi
      else
        have hs : s = 121 := by omega
        subst hs
        exact w6_l3_log_s121 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 122 then
        have hs : s = 122 := by omega
        subst hs
        exact w6_l3_log_s122 hyp hlgsLo hlgsHi
      else
        have hs : s = 123 := by omega
        subst hs
        exact w6_l3_log_s123 hyp hlgsLo hlgsHi

theorem w6_l3_dw5_bound {s : Nat} (h1 : 115 ≤ s) (h2 : s ≤ 130) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 114 (s - 114) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ w6L3Enum8Cap s := by
  if hle : s ≤ 123 then
    obtain ⟨c, hc, hlog⟩ := w6_l3_log_bound h1 hle hyp hlgsLo hlgsHi
    exact ⟨DW5Caps.unif (l3LowNodeCap s), dw5_of_uniform (by omega) hc hlog (exp_l3LowBound_le h1 hle), cy_l3Low_le h1 hle⟩
  else
    if hle : s ≤ 127 then
      if hle : s ≤ 125 then
        if hle : s ≤ 124 then
          have hs : s = 124 := by omega
          subst hs
          exact w6_l3_dw5_s124 hyp hlgsLo hlgsHi
        else
          have hs : s = 125 := by omega
          subst hs
          exact w6_l3_dw5_s125 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 126 then
          have hs : s = 126 := by omega
          subst hs
          exact w6_l3_dw5_s126 hyp hlgsLo hlgsHi
        else
          have hs : s = 127 := by omega
          subst hs
          exact w6_l3_dw5_s127 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 129 then
        if hle : s ≤ 128 then
          have hs : s = 128 := by omega
          subst hs
          exact w6_l3_dw5_s128 hyp hlgsLo hlgsHi
        else
          have hs : s = 129 := by omega
          subst hs
          exact w6_l3_dw5_s129 hyp hlgsLo hlgsHi
      else
        have hs : s = 130 := by omega
        subst hs
        exact w6_l3_dw5_s130 hyp hlgsLo hlgsHi

#print axioms w6_l0_log_bound
#print axioms w6_l1_log_bound
#print axioms w6_l2_dw5_bound
#print axioms w6_l3_dw5_bound

end HermiteSVP.W6.CertsBase
