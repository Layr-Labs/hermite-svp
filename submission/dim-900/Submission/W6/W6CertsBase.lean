import Submission.W6.W6MathBase
import Submission.W6.W6FarkasDataL0
import Submission.W6.W6FarkasDataL1
import Submission.W6.W6FarkasDataL2a
import Submission.W6.W6FarkasDataL2b

/-!
# Wave-6 Verified Inner-Level Node-Count Certificates (`L0: 2..44`, `L1: 45..76`, `L2: 77..109`)

Wraps all 184 verified pure-`Nat` Farkas certificates from `W6FarkasData{L0,L1,L2a,L2b}`
into clean dimension-indexed node-count theorems with exhaustive 5-bucket `t`-dispatch on `L2`
and exact `Nat` integer node caps (`W6_L0_NODE_CAP`, `W6_L1_NODE_CAP`, `w6L2NodeCap`, `W6_L2_HKZ_SUM_CAP`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace HermiteSVP.W6.CertsBase

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.W6FarkasDataL0 HermiteSVP.W6.W6FarkasDataL1
open HermiteSVP.W6.W6FarkasDataL2a HermiteSVP.W6.W6FarkasDataL2b

/-! ## Helper: Applying a Verified `W6FastCert` to `W6BlockHyp` -/

theorem log_bound_of_cert {s b_prev m_split : Nat} {isTop : Bool}
    {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s b_prev m_split isTop t0Q24 t1Opt 25 z)
    (cert : W6FastCert)
    (hchk : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split isTop t0Q24 t1Opt) (mkStepFn b_prev m_split) cert = true)
    (hs : cert.s = s) (hc_pos : 0 < cert.cInt)
    (hlo_eq : cert.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT)
    (hhi_eq : cert.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    {boundQ24 : Nat} (hb : cert.boundQ24 ≤ boundQ24) :
    ∃ c : Nat, 0 < c ∧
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
  exact ⟨cert.cInt, hc_pos, hmain.trans hdiv⟩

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

/-- Refine an unbounded-above inner `W6BlockHyp` (`t0 = 0, t1 = none`) to a specific `t`-bucket `[t0, t1Opt]`. -/
theorem withBucket {s b_prev m_split : Nat} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m_split false 0 none 25 z)
    (t0 : Int) (t1Opt : Option Int)
    (ht0 : -(∑ j ∈ Finset.Ico 0 s, z j) ≤ ((-(s : Int) * t0 : Int) : ℝ) / (D24 : ℝ))
    (ht1 : ∀ t1, t1Opt = some t1 → (∑ j ∈ Finset.Ico 0 s, z j) ≤ (((s : Int) * t1 : Int) : ℝ) / (D24 : ℝ)) :
    W6BlockHyp s b_prev m_split false t0 t1Opt 25 z :=
  { hyp with
    hinner_t0 := fun _ => ht0
    hinner_t1 := fun _ => ht1 }

/-- Exhaustive 5-bucket dispatch on `S = ∑_{j < s} z_j ≥ 0` over `[0, 1/4], [1/4, 3/4], [3/4, 3/2], [3/2, 3], [3, +∞)`. -/
theorem log_bound_of_5buckets {s b_prev m_split boundQ24 : Nat}
    {c0 c1 c2 c3 c4 : W6FastCert} {z : Nat → ℝ} {lgsR : ℝ}
    (hs0 : c0.s = s) (hc0 : 0 < c0.cInt) (hlo0 : c0.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT) (hhi0 : c0.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT) (hb0 : c0.boundQ24 ≤ boundQ24)
    (hok0 : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split false 0 (some 4194304)) (mkStepFn b_prev m_split) c0 = true)
    (hs1 : c1.s = s) (hc1 : 0 < c1.cInt) (hlo1 : c1.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT) (hhi1 : c1.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT) (hb1 : c1.boundQ24 ≤ boundQ24)
    (hok1 : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split false 4194304 (some 12582912)) (mkStepFn b_prev m_split) c1 = true)
    (hs2 : c2.s = s) (hc2 : 0 < c2.cInt) (hlo2 : c2.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT) (hhi2 : c2.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT) (hb2 : c2.boundQ24 ≤ boundQ24)
    (hok2 : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split false 12582912 (some 25165824)) (mkStepFn b_prev m_split) c2 = true)
    (hs3 : c3.s = s) (hc3 : 0 < c3.cInt) (hlo3 : c3.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT) (hhi3 : c3.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT) (hb3 : c3.boundQ24 ≤ boundQ24)
    (hok3 : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split false 25165824 (some 50331648)) (mkStepFn b_prev m_split) c3 = true)
    (hs4 : c4.s = s) (hc4 : 0 < c4.cInt) (hlo4 : c4.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT) (hhi4 : c4.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT) (hb4 : c4.boundQ24 ≤ boundQ24)
    (hok4 : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split false 50331648 none) (mkStepFn b_prev m_split) c4 = true)
    (hyp : W6BlockHyp s b_prev m_split false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases h0 : S ≤ (((s : Int) * 4194304 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert
      (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact h0))
      c0 hok0 hs0 hc0 hlo0 hhi0 hlgsLo hlgsHi hb0
  · by_cases h1 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert
        (withBucket hyp 4194304 (some 12582912) (by push_cast at h0 ⊢; rw [neg_mul, neg_div]; linarith)
          (fun t1 ht => by cases ht; exact h1))
        c1 hok1 hs1 hc1 hlo1 hhi1 hlgsLo hlgsHi hb1
    · by_cases h2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert
          (withBucket hyp 12582912 (some 25165824) (by push_cast at h1 ⊢; rw [neg_mul, neg_div]; linarith)
            (fun t1 ht => by cases ht; exact h2))
          c2 hok2 hs2 hc2 hlo2 hhi2 hlgsLo hlgsHi hb2
      · by_cases h3 : S ≤ (((s : Int) * 50331648 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert
            (withBucket hyp 25165824 (some 50331648) (by push_cast at h2 ⊢; rw [neg_mul, neg_div]; linarith)
              (fun t1 ht => by cases ht; exact h3))
            c3 hok3 hs3 hc3 hlo3 hhi3 hlgsLo hlgsHi hb3
        · exact log_bound_of_cert
            (withBucket hyp 50331648 none (by push_cast at h3 ⊢; rw [neg_mul, neg_div]; linarith)
              (fun _ ht => by cases ht))
            c4 hok4 hs4 hc4 hlo4 hhi4 hlgsLo hlgsHi hb4

theorem log_bound_of_5buckets_ge {s b_prev m_split boundQ24 cMin : Nat}
    {c0 c1 c2 c3 c4 : W6FastCert} {z : Nat → ℝ} {lgsR : ℝ}
    (hs0 : c0.s = s) (hc0 : cMin ≤ c0.cInt) (hlo0 : c0.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT) (hhi0 : c0.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT) (hb0 : c0.boundQ24 ≤ boundQ24)
    (hok0 : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split false 0 (some 4194304)) (mkStepFn b_prev m_split) c0 = true)
    (hs1 : c1.s = s) (hc1 : cMin ≤ c1.cInt) (hlo1 : c1.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT) (hhi1 : c1.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT) (hb1 : c1.boundQ24 ≤ boundQ24)
    (hok1 : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split false 4194304 (some 12582912)) (mkStepFn b_prev m_split) c1 = true)
    (hs2 : c2.s = s) (hc2 : cMin ≤ c2.cInt) (hlo2 : c2.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT) (hhi2 : c2.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT) (hb2 : c2.boundQ24 ≤ boundQ24)
    (hok2 : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split false 12582912 (some 25165824)) (mkStepFn b_prev m_split) c2 = true)
    (hs3 : c3.s = s) (hc3 : cMin ≤ c3.cInt) (hlo3 : c3.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT) (hhi3 : c3.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT) (hb3 : c3.boundQ24 ≤ boundQ24)
    (hok3 : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split false 25165824 (some 50331648)) (mkStepFn b_prev m_split) c3 = true)
    (hs4 : c4.s = s) (hc4 : cMin ≤ c4.cInt) (hlo4 : c4.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT) (hhi4 : c4.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT) (hb4 : c4.boundQ24 ≤ boundQ24)
    (hok4 : checkW6FastCert (mkDm2HkzPolyConstrs s b_prev m_split false 50331648 none) (mkStepFn b_prev m_split) c4 = true)
    (hyp : W6BlockHyp s b_prev m_split false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases h0 : S ≤ (((s : Int) * 4194304 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge
      (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact h0))
      c0 hok0 hs0 hc0 hlo0 hhi0 hlgsLo hlgsHi hb0
  · by_cases h1 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge
        (withBucket hyp 4194304 (some 12582912) (by push_cast at h0 ⊢; rw [neg_mul, neg_div]; linarith)
          (fun t1 ht => by cases ht; exact h1))
        c1 hok1 hs1 hc1 hlo1 hhi1 hlgsLo hlgsHi hb1
    · by_cases h2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge
          (withBucket hyp 12582912 (some 25165824) (by push_cast at h1 ⊢; rw [neg_mul, neg_div]; linarith)
            (fun t1 ht => by cases ht; exact h2))
          c2 hok2 hs2 hc2 hlo2 hhi2 hlgsLo hlgsHi hb2
      · by_cases h3 : S ≤ (((s : Int) * 50331648 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge
            (withBucket hyp 25165824 (some 50331648) (by push_cast at h2 ⊢; rw [neg_mul, neg_div]; linarith)
              (fun t1 ht => by cases ht; exact h3))
            c3 hok3 hs3 hc3 hlo3 hhi3 hlgsLo hlgsHi hb3
        · exact log_bound_of_cert_ge
            (withBucket hyp 50331648 none (by push_cast at h3 ⊢; rw [neg_mul, neg_div]; linarith)
              (fun _ ht => by cases ht))
            c4 hok4 hs4 hc4 hlo4 hhi4 hlgsLo hlgsHi hb4

/-! ## Section 1: Exact Q24 Bound Tables & Integer Node Caps -/

def l0BoundQ24Arr : Array Nat := #[
  70691850, 74486492, 79385207, 86378497, 95103299, 105652080, 117982461, 131376117, 146404661, 162860991, 180805264, 200004402, 219579496, 240685101, 263062435, 285119213, 308477296, 333517146, 358571206, 385033307, 412813524, 441341855, 471311764, 502274514, 532899860, 564829951, 597976092, 631825238, 667159773, 704425991, 741963525, 780544829, 818734421, 858226307, 899397597, 940981502, 983926953, 1028731381, 1073873417, 1119166669, 1166621626, 1213928976, 1262207790
]
def l0BoundQ24 (s : Nat) : Nat := l0BoundQ24Arr.getD (s - 2) 0
def W6_L0_NODE_CAP : Nat := 471488247270295353819437019555135

def l1BoundQ24Arr : Array Nat := #[
  1195008832, 1240740149, 1287441509, 1335783064, 1385107588, 1434629384, 1485483399, 1538708212, 1591530314, 1645094773, 1700047255, 1756578872, 1813270669, 1871052195, 1930124868, 1989772474, 1967591968, 1661706112, 1708405968, 1711780386, 1755651285, 1809944576, 1857417205, 1904703893, 1910747808, 1949038749, 1992021215, 1883727996, 1930669408, 1967067607, 1966928720, 1992021215
]
def l1BoundQ24 (s : Nat) : Nat := l1BoundQ24Arr.getD (s - 45) 0
def W6_L1_NODE_CAP : Nat := 3676227113151807718522859782286558167366320564381941

def l2BoundQ24Arr : Array Nat := #[
  2130934538, 2181341853, 2161327629, 2208381453, 2243741619, 2293710330, 2328560978, 2193473576, 2240016475, 2289662854, 2186915506, 2230444881, 2268850688, 2316379298, 2190254277, 2239600593, 2281471870, 2324070784, 2296141479, 2326617292, 2281163500, 2255358880, 2292158931, 2305615687, 2326115718, 2271663771, 2307346773, 2297418949, 2329311950, 2326810835, 2319207108, 2345370772, 2351773276
]
def l2BoundQ24 (s : Nat) : Nat := l2BoundQ24Arr.getD (s - 77) 0
def w6L2NodeCapArr : Array Nat := #[
  14497861590131980185301957345855760535063295001829295094,
  292513630860900338221241743523585352675183027682771728684,
  88729341682236092445351007804938080972636314565867820429,
  1465865045627688361304937207833676264596350442480259677006,
  12062265182813208455956733303688476626509158352576969214345,
  237091839289365145299690131683940435502472856575024733803024,
  1892616279561520099723359155536388603429124058142577333354873,
  602826095225840906195097404250775407981145586325691207833,
  9660419329017743196021430915893728349735286643406288419369,
  186268913583347790730667774075070636738948791133391668443741,
  407779652198180147394015690411400040870591174014239949901,
  5460659412267716021986104962410688649107280083745812859641,
  53876210607147995543140852624065379121120099624128495858226,
  915632358586932664560147882241352058301632783470211760219433,
  497569246639587425526954640515139377248530696525514685027,
  9423892952779154478111197564654226905705538100683151466961,
  114323024082823070328188209153099356874846859285948371621302,
  1448182246864919230416675109428716094851485939583320043537099,
  274067050164568584535527529811687969107805442079893366401378,
  1685559619233804221964232282831958809416399470036294769575581,
  112240251032657780862181341342225808260370267397290663053480,
  24107305324711170846206949575067434314796325279121520423762,
  216149894060143085864135563583728553678025241499790230787502,
  482052981105628470159613900984903171286197215430704005349224,
  1635911301085094249583199006413498267492370161336020281012720,
  63711306205307254043405711648089353955870915970733389931842,
  534448694763513577950031464323739005555321379967370489025967,
  295755434349199495339873955176715505744299172794949471709791,
  1979269391025398618891768438535410204364725316902428917921109,
  1705118056806299762179537725420466642465439206426464092982064,
  1083731595276886862605971124255430257246184297746140361604173,
  5154665274267180851570224809510057842231547567434399281621982,
  7549679686446544023030091387014071346450846289631815547822460
]
def w6L2NodeCap (s : Nat) : Nat := w6L2NodeCapArr.getD (s - 77) 0
def W6_L2_MAX_CAP : Nat := 7549679686446544023030091387014071346450846289631815547822460
def W6_L2_HKZ_SUM_CAP : Nat := 27684435731473696393431218671568015227205766421465027192385023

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
  (List.range' 45 32).all fun s => expMulCheckNat 1 (l1BoundQ24 s) D24 W6_L1_NODE_CAP 1

private theorem checkL1ExpCaps_true : checkL1ExpCaps = true := by decide

theorem exp_l1Bound_le {s : Nat} (h1 : 45 ≤ s) (h2 : s ≤ 76) :
    Real.exp ((l1BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (W6_L1_NODE_CAP : ℝ) := by
  have hmem : s ∈ List.range' 45 32 := by rw [List.mem_range']; exact ⟨s - 45, by omega, by omega⟩
  have h := (expMulCheckNat_sound (List.all_eq_true.mp checkL1ExpCaps_true s hmem)).2.2
  simpa using h

private def checkL2ExpCaps : Bool :=
  (List.range' 77 33).all fun s =>
    expMulCheckNat 1 (l2BoundQ24 s) D24 (w6L2NodeCap s) 1 && Nat.ble (w6L2NodeCap s) W6_L2_MAX_CAP

private theorem checkL2ExpCaps_true : checkL2ExpCaps = true := by decide

theorem exp_l2Bound_le {s : Nat} (h1 : 77 ≤ s) (h2 : s ≤ 109) :
    Real.exp ((l2BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (w6L2NodeCap s : ℝ) := by
  have hmem : s ∈ List.range' 77 33 := by rw [List.mem_range']; exact ⟨s - 77, by omega, by omega⟩
  have hall := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkL2ExpCaps_true s hmem)
  have h := (expMulCheckNat_sound hall.1).2.2
  simpa using h

theorem w6L2NodeCap_le_max {s : Nat} (h1 : 77 ≤ s) (h2 : s ≤ 109) :
    w6L2NodeCap s ≤ W6_L2_MAX_CAP := by
  have hmem : s ∈ List.range' 77 33 := by rw [List.mem_range']; exact ⟨s - 77, by omega, by omega⟩
  have hall := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkL2ExpCaps_true s hmem)
  exact Nat.le_of_ble_eq_true hall.2

theorem sum_w6L2NodeCap_le :
    (∑ s ∈ Finset.Icc 77 109, w6L2NodeCap s) ≤ W6_L2_HKZ_SUM_CAP := by decide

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

theorem w6_l1_log_bound {s : Nat} (h1 : 45 ≤ s) (h2 : s ≤ 76) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 44 (s - 44) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 60 then
    if hle : s ≤ 52 then
      if hle : s ≤ 48 then
        if hle : s ≤ 46 then
          if hle : s ≤ 45 then
            have hs : s = 45 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 1) hyp cert_l1_45_b0 ok_l1_45_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 46 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 2) hyp cert_l1_46_b0 ok_l1_46_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 47 then
            have hs : s = 47 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 3) hyp cert_l1_47_b0 ok_l1_47_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 48 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 4) hyp cert_l1_48_b0 ok_l1_48_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 50 then
          if hle : s ≤ 49 then
            have hs : s = 49 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 5) hyp cert_l1_49_b0 ok_l1_49_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 50 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 6) hyp cert_l1_50_b0 ok_l1_50_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 51 then
            have hs : s = 51 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 7) hyp cert_l1_51_b0 ok_l1_51_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 52 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 8) hyp cert_l1_52_b0 ok_l1_52_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 56 then
        if hle : s ≤ 54 then
          if hle : s ≤ 53 then
            have hs : s = 53 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 9) hyp cert_l1_53_b0 ok_l1_53_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 54 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 10) hyp cert_l1_54_b0 ok_l1_54_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 55 then
            have hs : s = 55 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 11) hyp cert_l1_55_b0 ok_l1_55_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 56 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 12) hyp cert_l1_56_b0 ok_l1_56_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 58 then
          if hle : s ≤ 57 then
            have hs : s = 57 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 13) hyp cert_l1_57_b0 ok_l1_57_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 58 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 14) hyp cert_l1_58_b0 ok_l1_58_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 59 then
            have hs : s = 59 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 15) hyp cert_l1_59_b0 ok_l1_59_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 60 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 16) hyp cert_l1_60_b0 ok_l1_60_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 68 then
      if hle : s ≤ 64 then
        if hle : s ≤ 62 then
          if hle : s ≤ 61 then
            have hs : s = 61 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 17) hyp cert_l1_61_b0 ok_l1_61_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 62 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 18) hyp cert_l1_62_b0 ok_l1_62_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 63 then
            have hs : s = 63 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 19) hyp cert_l1_63_b0 ok_l1_63_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 64 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 20) hyp cert_l1_64_b0 ok_l1_64_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 66 then
          if hle : s ≤ 65 then
            have hs : s = 65 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 21) hyp cert_l1_65_b0 ok_l1_65_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 66 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 22) hyp cert_l1_66_b0 ok_l1_66_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 67 then
            have hs : s = 67 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 23) hyp cert_l1_67_b0 ok_l1_67_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 68 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 24) hyp cert_l1_68_b0 ok_l1_68_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 72 then
        if hle : s ≤ 70 then
          if hle : s ≤ 69 then
            have hs : s = 69 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 25) hyp cert_l1_69_b0 ok_l1_69_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 70 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 26) hyp cert_l1_70_b0 ok_l1_70_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 71 then
            have hs : s = 71 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 27) hyp cert_l1_71_b0 ok_l1_71_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 72 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 28) hyp cert_l1_72_b0 ok_l1_72_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 74 then
          if hle : s ≤ 73 then
            have hs : s = 73 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 29) hyp cert_l1_73_b0 ok_l1_73_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 74 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 30) hyp cert_l1_74_b0 ok_l1_74_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 75 then
            have hs : s = 75 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 31) hyp cert_l1_75_b0 ok_l1_75_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 76 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 32) hyp cert_l1_76_b0 ok_l1_76_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

theorem w6_l2_log_bound {s : Nat} (h1 : 77 ≤ s) (h2 : s ≤ 109) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 76 (s - 76) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2BoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 92 then
    if hle : s ≤ 84 then
      if hle : s ≤ 80 then
        if hle : s ≤ 78 then
          if hle : s ≤ 77 then
            have hs : s = 77 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 1) hyp cert_l2_77_b0 ok_l2_77_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 78 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 2) hyp cert_l2_78_b0 ok_l2_78_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 79 then
            have hs : s = 79 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 3) hyp cert_l2_79_b0 ok_l2_79_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 80 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 4) hyp cert_l2_80_b0 ok_l2_80_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 82 then
          if hle : s ≤ 81 then
            have hs : s = 81 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 5) hyp cert_l2_81_b0 ok_l2_81_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 82 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 6) hyp cert_l2_82_b0 ok_l2_82_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 83 then
            have hs : s = 83 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 7) hyp cert_l2_83_b0 ok_l2_83_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 84 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 8) hyp cert_l2_84_b0 ok_l2_84_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 88 then
        if hle : s ≤ 86 then
          if hle : s ≤ 85 then
            have hs : s = 85 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 9) hyp cert_l2_85_b0 ok_l2_85_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 86 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 10) hyp cert_l2_86_b0 ok_l2_86_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 87 then
            have hs : s = 87 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 11) hyp cert_l2_87_b0 ok_l2_87_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 88 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 12) hyp cert_l2_88_b0 ok_l2_88_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 90 then
          if hle : s ≤ 89 then
            have hs : s = 89 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 13) hyp cert_l2_89_b0 ok_l2_89_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 90 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 14) hyp cert_l2_90_b0 ok_l2_90_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 91 then
            have hs : s = 91 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 15) rfl (by decide) rfl rfl (by decide) ok_l2_91_b0 rfl (by decide) rfl rfl (by decide) ok_l2_91_b1 rfl (by decide) rfl rfl (by decide) ok_l2_91_b2 rfl (by decide) rfl rfl (by decide) ok_l2_91_b3 rfl (by decide) rfl rfl (by decide) ok_l2_91_b4 hyp hlgsLo hlgsHi
          else
            have hs : s = 92 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 16) rfl (by decide) rfl rfl (by decide) ok_l2_92_b0 rfl (by decide) rfl rfl (by decide) ok_l2_92_b1 rfl (by decide) rfl rfl (by decide) ok_l2_92_b2 rfl (by decide) rfl rfl (by decide) ok_l2_92_b3 rfl (by decide) rfl rfl (by decide) ok_l2_92_b4 hyp hlgsLo hlgsHi
  else
    if hle : s ≤ 100 then
      if hle : s ≤ 96 then
        if hle : s ≤ 94 then
          if hle : s ≤ 93 then
            have hs : s = 93 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 17) rfl (by decide) rfl rfl (by decide) ok_l2_93_b0 rfl (by decide) rfl rfl (by decide) ok_l2_93_b1 rfl (by decide) rfl rfl (by decide) ok_l2_93_b2 rfl (by decide) rfl rfl (by decide) ok_l2_93_b3 rfl (by decide) rfl rfl (by decide) ok_l2_93_b4 hyp hlgsLo hlgsHi
          else
            have hs : s = 94 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 18) rfl (by decide) rfl rfl (by decide) ok_l2_94_b0 rfl (by decide) rfl rfl (by decide) ok_l2_94_b1 rfl (by decide) rfl rfl (by decide) ok_l2_94_b2 rfl (by decide) rfl rfl (by decide) ok_l2_94_b3 rfl (by decide) rfl rfl (by decide) ok_l2_94_b4 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 95 then
            have hs : s = 95 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 19) rfl (by decide) rfl rfl (by decide) ok_l2_95_b0 rfl (by decide) rfl rfl (by decide) ok_l2_95_b1 rfl (by decide) rfl rfl (by decide) ok_l2_95_b2 rfl (by decide) rfl rfl (by decide) ok_l2_95_b3 rfl (by decide) rfl rfl (by decide) ok_l2_95_b4 hyp hlgsLo hlgsHi
          else
            have hs : s = 96 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 20) rfl (by decide) rfl rfl (by decide) ok_l2_96_b0 rfl (by decide) rfl rfl (by decide) ok_l2_96_b1 rfl (by decide) rfl rfl (by decide) ok_l2_96_b2 rfl (by decide) rfl rfl (by decide) ok_l2_96_b3 rfl (by decide) rfl rfl (by decide) ok_l2_96_b4 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 98 then
          if hle : s ≤ 97 then
            have hs : s = 97 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 21) rfl (by decide) rfl rfl (by decide) ok_l2_97_b0 rfl (by decide) rfl rfl (by decide) ok_l2_97_b1 rfl (by decide) rfl rfl (by decide) ok_l2_97_b2 rfl (by decide) rfl rfl (by decide) ok_l2_97_b3 rfl (by decide) rfl rfl (by decide) ok_l2_97_b4 hyp hlgsLo hlgsHi
          else
            have hs : s = 98 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 22) rfl (by decide) rfl rfl (by decide) ok_l2_98_b0 rfl (by decide) rfl rfl (by decide) ok_l2_98_b1 rfl (by decide) rfl rfl (by decide) ok_l2_98_b2 rfl (by decide) rfl rfl (by decide) ok_l2_98_b3 rfl (by decide) rfl rfl (by decide) ok_l2_98_b4 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 99 then
            have hs : s = 99 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 23) rfl (by decide) rfl rfl (by decide) ok_l2_99_b0 rfl (by decide) rfl rfl (by decide) ok_l2_99_b1 rfl (by decide) rfl rfl (by decide) ok_l2_99_b2 rfl (by decide) rfl rfl (by decide) ok_l2_99_b3 rfl (by decide) rfl rfl (by decide) ok_l2_99_b4 hyp hlgsLo hlgsHi
          else
            have hs : s = 100 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 24) rfl (by decide) rfl rfl (by decide) ok_l2_100_b0 rfl (by decide) rfl rfl (by decide) ok_l2_100_b1 rfl (by decide) rfl rfl (by decide) ok_l2_100_b2 rfl (by decide) rfl rfl (by decide) ok_l2_100_b3 rfl (by decide) rfl rfl (by decide) ok_l2_100_b4 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 104 then
        if hle : s ≤ 102 then
          if hle : s ≤ 101 then
            have hs : s = 101 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 25) rfl (by decide) rfl rfl (by decide) ok_l2_101_b0 rfl (by decide) rfl rfl (by decide) ok_l2_101_b1 rfl (by decide) rfl rfl (by decide) ok_l2_101_b2 rfl (by decide) rfl rfl (by decide) ok_l2_101_b3 rfl (by decide) rfl rfl (by decide) ok_l2_101_b4 hyp hlgsLo hlgsHi
          else
            have hs : s = 102 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 26) rfl (by decide) rfl rfl (by decide) ok_l2_102_b0 rfl (by decide) rfl rfl (by decide) ok_l2_102_b1 rfl (by decide) rfl rfl (by decide) ok_l2_102_b2 rfl (by decide) rfl rfl (by decide) ok_l2_102_b3 rfl (by decide) rfl rfl (by decide) ok_l2_102_b4 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 103 then
            have hs : s = 103 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 27) rfl (by decide) rfl rfl (by decide) ok_l2_103_b0 rfl (by decide) rfl rfl (by decide) ok_l2_103_b1 rfl (by decide) rfl rfl (by decide) ok_l2_103_b2 rfl (by decide) rfl rfl (by decide) ok_l2_103_b3 rfl (by decide) rfl rfl (by decide) ok_l2_103_b4 hyp hlgsLo hlgsHi
          else
            have hs : s = 104 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 28) rfl (by decide) rfl rfl (by decide) ok_l2_104_b0 rfl (by decide) rfl rfl (by decide) ok_l2_104_b1 rfl (by decide) rfl rfl (by decide) ok_l2_104_b2 rfl (by decide) rfl rfl (by decide) ok_l2_104_b3 rfl (by decide) rfl rfl (by decide) ok_l2_104_b4 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 106 then
          if hle : s ≤ 105 then
            have hs : s = 105 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 29) rfl (by decide) rfl rfl (by decide) ok_l2_105_b0 rfl (by decide) rfl rfl (by decide) ok_l2_105_b1 rfl (by decide) rfl rfl (by decide) ok_l2_105_b2 rfl (by decide) rfl rfl (by decide) ok_l2_105_b3 rfl (by decide) rfl rfl (by decide) ok_l2_105_b4 hyp hlgsLo hlgsHi
          else
            have hs : s = 106 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 30) rfl (by decide) rfl rfl (by decide) ok_l2_106_b0 rfl (by decide) rfl rfl (by decide) ok_l2_106_b1 rfl (by decide) rfl rfl (by decide) ok_l2_106_b2 rfl (by decide) rfl rfl (by decide) ok_l2_106_b3 rfl (by decide) rfl rfl (by decide) ok_l2_106_b4 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 107 then
            have hs : s = 107 := by omega
            subst hs
            exact log_bound_of_5buckets_ge (m_split := 31) rfl (by decide) rfl rfl (by decide) ok_l2_107_b0 rfl (by decide) rfl rfl (by decide) ok_l2_107_b1 rfl (by decide) rfl rfl (by decide) ok_l2_107_b2 rfl (by decide) rfl rfl (by decide) ok_l2_107_b3 rfl (by decide) rfl rfl (by decide) ok_l2_107_b4 hyp hlgsLo hlgsHi
          else
            if hle : s ≤ 108 then
              have hs : s = 108 := by omega
              subst hs
              exact log_bound_of_5buckets_ge (m_split := 32) rfl (by decide) rfl rfl (by decide) ok_l2_108_b0 rfl (by decide) rfl rfl (by decide) ok_l2_108_b1 rfl (by decide) rfl rfl (by decide) ok_l2_108_b2 rfl (by decide) rfl rfl (by decide) ok_l2_108_b3 rfl (by decide) rfl rfl (by decide) ok_l2_108_b4 hyp hlgsLo hlgsHi
            else
              have hs : s = 109 := by omega
              subst hs
              exact log_bound_of_5buckets_ge (m_split := 33) rfl (by decide) rfl rfl (by decide) ok_l2_109_b0 rfl (by decide) rfl rfl (by decide) ok_l2_109_b1 rfl (by decide) rfl rfl (by decide) ok_l2_109_b2 rfl (by decide) rfl rfl (by decide) ok_l2_109_b3 rfl (by decide) rfl rfl (by decide) ok_l2_109_b4 hyp hlgsLo hlgsHi

#print axioms w6_l0_log_bound
#print axioms w6_l1_log_bound
#print axioms w6_l2_log_bound
#print axioms exp_l0Bound_le
#print axioms exp_l1Bound_le
#print axioms exp_l2Bound_le
#print axioms sum_w6L2NodeCap_le

end HermiteSVP.W6.CertsBase
