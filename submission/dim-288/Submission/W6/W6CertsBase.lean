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
  70627894, 74398579, 79250018, 86176405, 94852981, 105352557, 117604365, 131556508, 147174971, 164393349, 183208109, 203585927, 224957739, 247166061, 271751598, 296013458, 321780613, 350824931, 377715409, 407912441, 439571507, 472265022, 505045016, 540246670, 576882906, 613223147, 652043839, 692144761, 733731330, 775838028, 819702132, 864971240, 909909819, 957485041, 1006427873, 1056732823, 1108396071, 1161023966, 1214951120, 1187824430, 1239502033, 1261150670, 1255954707
]
def l0BoundQ24 (s : Nat) : Nat := l0BoundQ24Arr.getD (s - 2) 0
def W6_L0_NODE_CAP : Nat := 442696710135591521628724502239241

def l1BoundQ24Arr : Array Nat := #[
  1192305343, 1237935966, 1284566159, 1332815363, 1381626840, 1431310083, 1482543102, 1534796948, 1588091878, 1642280493, 1697140017, 1753638295, 1810248908, 1867926304, 1927050198, 1986611783, 1964307281, 1658446279, 1704693073, 1708454572, 1750128318, 1804093136, 1851628204, 1898563245, 1898541815, 1942430681, 1985243542, 1876857629, 1923474920, 1949492255, 1959541927, 1986611783
]
def l1BoundQ24 (s : Nat) : Nat := l1BoundQ24Arr.getD (s - 45) 0
def W6_L1_NODE_CAP : Nat := 2662991575926681455523036520786490441681387559295158

def l2BoundQ24Arr : Array Nat := #[
  2123416759, 2173465474, 2166459260, 2199560718, 2237146848, 2285653070, 2141634015, 2185129650, 2231370643, 2279175449, 2177762713, 2220449848, 2260571818, 2306060182, 2192186798, 2234648183, 2280954394, 2280816286, 2284523905, 2302312523, 2262498034, 2314026432, 2276783375, 2308612805, 2307989390, 2266801174, 2304224483, 2287687974, 2318474139, 2311532795, 2310977763, 2319371903, 2340187698
]
def l2BoundQ24 (s : Nat) : Nat := l2BoundQ24Arr.getD (s - 77) 0
def w6L2NodeCapArr : Array Nat := #[
  9261893807038628174205366034335233607840289175184356080,
  182919119332082616101517003748955633151061753767973221044,
  120474678965094598723354791532243670289375236100434067482,
  866481053556618481881431063686308854284254441345231724077,
  8141650867817626924346261204236681835806479045593744842508,
  146670566789540827917650700381190766590666299469924907674413,
  27432937251688827717842511954770858044609959122288147815,
  366603751733144842271308111064698301642470908410359056223,
  5770185589068370304381503771202834364772342931425369435295,
  99695110151169085704790517342140981366157632396573153434723,
  236321970261125202591919134208341757873047818891928288765,
  3009500813302233558806670461681561024341975378908817752115,
  32892356378966384803345195108355304789690894635827909820155,
  494995237983398716156759845490436223159783649273769508092335,
  558316317426326448371535480159623334042433565579594635828,
  7015071133162060863364827562104341422508406363054388921354,
  110849584394039938583176097944967263297261175684543914536808,
  109940567519387580111156590419591032384418614331080281143560,
  137123988958526790492989273975777331299814425455220804928901,
  395903227654081215259115267050000215910738704324680466993291,
  36894638985644767686064073204603109748059650042040377475214,
  795852084147099319295661090906591672740878855241400299090562,
  86446161122398500029657510625989204062245970084462323538430,
  576340595253543579202779740444987312797983782399693729492568,
  555317154638297516545705653932691649730222184732935584897757,
  47680783690628556906622851018956615987916131928211946262250,
  443692419194537334974131484572928227753987627817698519563364,
  165584038449643680007857683682595332539146376986801544609573,
  1037404483787050850878790455093434318820884909903862976484832,
  685915813974148566614075592229187155640154084188338402235509,
  663593083476064779468530839284977893179662275669108900379527,
  1094429054525283869407067529357550269247761827627659090142508,
  3784643165611670498353552020638426926653161049760872825436871
]
def w6L2NodeCap (s : Nat) : Nat := w6L2NodeCapArr.getD (s - 77) 0
def W6_L2_MAX_CAP : Nat := 3784643165611670498353552020638426926653161049760872825436871
def W6_L2_HKZ_SUM_CAP : Nat := 11528168336810805769696212389166993503990960419646082780681737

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
