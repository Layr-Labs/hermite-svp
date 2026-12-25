import Submission.W6.W6MathBase
import Submission.W6.W6FarkasDataL0
import Submission.W6.W6FarkasDataL1a
import Submission.W6.W6FarkasDataL1b
import Submission.W6.W6FarkasDataL2a
import Submission.W6.W6FarkasDataL2b
import Submission.W6.W6FarkasDataL2c
import Submission.W6.W6FarkasDataL2d
import Submission.W6.W6FarkasDataL2_124a
import Submission.W6.W6FarkasDataL2_124b
import Submission.W6.W6FarkasDataL2_125a
import Submission.W6.W6FarkasDataL2_125b

/-!
# Wave-7 Verified Inner-Level Certificates (`L0: 2..52`, `L1: 53..96`, `L2: 97..125`, DW5 Shared-Box)

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.W6.CertsBase

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.W6FarkasDataL0 HermiteSVP.W6.W6FarkasDataL1a HermiteSVP.W6.W6FarkasDataL1b
open HermiteSVP.W6.W6FarkasDataL2a HermiteSVP.W6.W6FarkasDataL2b HermiteSVP.W6.W6FarkasDataL2c HermiteSVP.W6.W6FarkasDataL2d
open HermiteSVP.W6.W6FarkasDataL2_124a HermiteSVP.W6.W6FarkasDataL2_124b
open HermiteSVP.W6.W6FarkasDataL2_125a HermiteSVP.W6.W6FarkasDataL2_125b

/-! ## Section 0: `DW5Caps`, `DW5LogBoundsCap`, & Shared-Box Soundness Helpers -/

structure DW5Caps where
  n0  : Nat
  n16 : Nat
  n24 : Nat
  n32 : Nat
  n44 : Nat
  deriving Repr

def DW5Caps.toFn (c : DW5Caps) : Nat → Nat :=
  mkDW5Cap c.n0 c.n16 c.n24 c.n32 c.n44

def DW5Caps.div (c : DW5Caps) (d : Nat) : DW5Caps :=
  { n0 := c.n0 / d + 1, n16 := c.n16 / d + 1, n24 := c.n24 / d + 1,
    n32 := c.n32 / d + 1, n44 := c.n44 / d + 1 }

def DW5Caps.unif (N : Nat) : DW5Caps :=
  { n0 := N, n16 := N, n24 := N, n32 := N, n44 := N }

def DW5LogBoundsCap (s cMin : Nat) (z : Nat → ℝ) (lgsR : ℝ) (caps : DW5Caps) : Prop :=
  (∃ c : Nat, ∃ b : ℝ, cMin ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 0 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧ Real.exp b ≤ (caps.n0 : ℝ)) ∧
  (∃ c : Nat, ∃ b : ℝ, cMin ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 16 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧ Real.exp b ≤ (caps.n16 : ℝ)) ∧
  (∃ c : Nat, ∃ b : ℝ, cMin ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 24 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧ Real.exp b ≤ (caps.n24 : ℝ)) ∧
  (∃ c : Nat, ∃ b : ℝ, cMin ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 32 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧ Real.exp b ≤ (caps.n32 : ℝ)) ∧
  (∃ c : Nat, ∃ b : ℝ, cMin ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 44 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧ Real.exp b ≤ (caps.n44 : ℝ))

private theorem suffix_log_congr {s j0 : Nat} {f g : Nat → ℝ} {c avg lgsR b : ℝ}
    (hfg : ∀ u < s, f u = g u)
    (h : c + ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 (c * Real.exp (-(lgsR - (Real.log (f u) - avg))))) ≤ b) :
    c + ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 (c * Real.exp (-(lgsR - (Real.log (g u) - avg))))) ≤ b := by
  have heq : ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 (c * Real.exp (-(lgsR - (Real.log (f u) - avg))))) =
      ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 (c * Real.exp (-(lgsR - (Real.log (g u) - avg))))) :=
    Finset.sum_congr rfl fun u hu => by rw [hfg u (Finset.mem_Ico.mp hu).2]
  rwa [← heq]

theorem DW5LogBoundsCap.congr {s cMin : Nat} {f g : Nat → ℝ} {avg lgsR : ℝ} {caps : DW5Caps}
    (h : DW5LogBoundsCap s cMin (fun u => Real.log (f u) - avg) lgsR caps)
    (hfg : ∀ u < s, f u = g u) :
    DW5LogBoundsCap s cMin (fun u => Real.log (g u) - avg) lgsR caps := by
  obtain ⟨⟨c0, b0, hc0, hl0, he0⟩, ⟨c16, b16, hc16, hl16, he16⟩, ⟨c24, b24, hc24, hl24, he24⟩,
          ⟨c32, b32, hc32, hl32, he32⟩, ⟨c44, b44, hc44, hl44, he44⟩⟩ := h
  exact ⟨⟨c0, b0, hc0, suffix_log_congr hfg hl0, he0⟩,
         ⟨c16, b16, hc16, suffix_log_congr hfg hl16, he16⟩,
         ⟨c24, b24, hc24, suffix_log_congr hfg hl24, he24⟩,
         ⟨c32, b32, hc32, suffix_log_congr hfg hl32, he32⟩,
         ⟨c44, b44, hc44, suffix_log_congr hfg hl44, he44⟩⟩

private theorem sum_ico_theta_le_range {s j0 c : Nat} (hc : 0 < c) {z : Nat → ℝ} {lgsR : ℝ} :
    ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) := by
  have hsub : Finset.Ico j0 s ⊆ Finset.range s := fun u hu => Finset.mem_range.mpr (Finset.mem_Ico.mp hu).2
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
    Real.log_nonneg (MathBase.theta3_ge_one (mul_pos (Nat.cast_pos.mpr hc) (Real.exp_pos _)))

theorem dw5_of_uniform {s cMin N : Nat} {z : Nat → ℝ} {lgsR b : ℝ} {c : Nat}
    (hc_pos : 0 < c) (hc : cMin ≤ c)
    (hlog : (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b)
    (hexp : Real.exp b ≤ (N : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR (DW5Caps.unif N) := by
  have mk : ∀ j0, ∃ c' : Nat, ∃ b' : ℝ, cMin ≤ c' ∧
      (c' : ℝ) + ∑ u ∈ Finset.Ico j0 s, Real.log (theta3 ((c' : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b' ∧
      Real.exp b' ≤ (N : ℝ) := fun j0 =>
    ⟨c, b, hc, (add_le_add le_rfl (sum_ico_theta_le_range hc_pos)).trans hlog, hexp⟩
  exact ⟨mk 0, mk 16, mk 24, mk 32, mk 44⟩

def checkDW5ObjMeta (s cMin : Nat) (o : W6ObjCert) (cap : Nat) : Bool :=
  let lo : Int := (lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat)
  let hi : Int := (lnGbCENat160 s + EPS_TOP_NAT : Nat)
  Nat.ble cMin o.cInt &&
  decide (o.lgsRLoQ24 = lo) &&
  decide (o.lgsRHiQ24 = hi) &&
  decide (0 ≤ o.boundQ24) &&
  expMulCheckNat 1 o.boundQ24.toNat D24 cap 1

def checkDW5Meta (s cMin : Nat) (o0 o16 o24 o32 o44 : W6ObjCert) (caps : DW5Caps) : Bool :=
  checkDW5ObjMeta s cMin o0 caps.n0 &&
  checkDW5ObjMeta s cMin o16 caps.n16 &&
  checkDW5ObjMeta s cMin o24 caps.n24 &&
  checkDW5ObjMeta s cMin o32 caps.n32 &&
  checkDW5ObjMeta s cMin o44 caps.n44

private theorem dw5_one_obj_sound {s cMin jStart cap : Nat}
    {constrs : Array PolyConstraint} {stepFn : Nat → Nat}
    {box : W6BoxCert} {objs : List (Nat × W6ObjCert)} {obj : W6ObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hs_box : box.s = s)
    (hvalid : PolyConstrsValid s constrs z)
    (hstep : ∀ i < s - 1, z i - z (i + 1) ≤ (stepFn i : ℝ) / (D24 : ℝ))
    (hchk : checkW6BoxWithObjs constrs stepFn box objs = true)
    (hmem : (jStart, obj) ∈ objs)
    (hmeta : checkDW5ObjMeta s cMin obj cap = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, ∃ b : ℝ, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧
      Real.exp b ≤ (cap : ℝ) := by
  unfold checkDW5ObjMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨⟨hc_ble, hlo_eq⟩, hhi_eq⟩, hnn⟩, hexp_ok⟩ := hmeta
  have hlo' : (obj.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; simpa using hlgsLo
  have hhi' : lgsR ≤ (obj.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; simpa using hlgsHi
  have hmain := checkW6BoxWithObjs_sound (hs_box ▸ hvalid) (hs_box ▸ hstep) hchk hmem hlo' hhi'
  rw [hs_box] at hmain
  have hexp_n := (expMulCheckNat_sound hexp_ok).2.2
  have hb_eq : ((obj.boundQ24.toNat : Nat) : ℝ) = (obj.boundQ24 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hexp' : Real.exp ((obj.boundQ24 : ℝ) / (D24 : ℝ)) ≤ (cap : ℝ) := by
    rw [← hb_eq]; simpa using hexp_n
  exact ⟨obj.cInt, (obj.boundQ24 : ℝ) / (D24 : ℝ), Nat.le_of_ble_eq_true hc_ble, hmain, hexp'⟩

theorem dw5_of_box_sound {s cMin : Nat}
    {constrs : Array PolyConstraint} {stepFn : Nat → Nat}
    {box : W6BoxCert} {o0 o16 o24 o32 o44 : W6ObjCert} {caps : DW5Caps}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hs_box : box.s = s)
    (hvalid : PolyConstrsValid s constrs z)
    (hstep : ∀ i < s - 1, z i - z (i + 1) ≤ (stepFn i : ℝ) / (D24 : ℝ))
    (hchk : checkW6BoxWithObjs constrs stepFn box [(0, o0), (16, o16), (24, o24), (32, o32), (44, o44)] = true)
    (hmeta : checkDW5Meta s cMin o0 o16 o24 o32 o44 caps = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR caps := by
  unfold checkDW5Meta at hmeta
  simp only [Bool.and_eq_true] at hmeta
  obtain ⟨⟨⟨⟨m0, m16⟩, m24⟩, m32⟩, m44⟩ := hmeta
  exact ⟨dw5_one_obj_sound hs_box hvalid hstep hchk (by simp) m0 hlgsLo hlgsHi,
         dw5_one_obj_sound hs_box hvalid hstep hchk (by simp) m16 hlgsLo hlgsHi,
         dw5_one_obj_sound hs_box hvalid hstep hchk (by simp) m24 hlgsLo hlgsHi,
         dw5_one_obj_sound hs_box hvalid hstep hchk (by simp) m32 hlgsLo hlgsHi,
         dw5_one_obj_sound hs_box hvalid hstep hchk (by simp) m44 hlgsLo hlgsHi⟩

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
  have hlo' : (cert.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; simpa using hlgsLo
  have hhi' : lgsR ≤ (cert.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; simpa using hlgsHi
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
  have hlo' : (cert.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; simpa using hlgsLo
  have hhi' : lgsR ≤ (cert.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; simpa using hlgsHi
  have hmain := checkW6FastCert_sound hvalid hstep hlo' hhi' hchk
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
  { hyp with hinner_t0 := fun _ => ht0, hinner_t1 := fun _ => ht1 }

theorem withBucket_of_gt {s b_prev m_split : Nat} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m_split false 0 none 25 z)
    (t0 : Int) (t1Opt : Option Int)
    (hgt : ¬ (∑ j ∈ Finset.Ico 0 s, z j) ≤ (((s : Int) * t0 : Int) : ℝ) / (D24 : ℝ))
    (ht1 : ∀ t1, t1Opt = some t1 → (∑ j ∈ Finset.Ico 0 s, z j) ≤ (((s : Int) * t1 : Int) : ℝ) / (D24 : ℝ)) :
    W6BlockHyp s b_prev m_split false t0 t1Opt 25 z :=
  withBucket hyp t0 t1Opt (by
    have hne : ((-(s : Int) * t0 : Int) : ℝ) / (D24 : ℝ) = -((((s : Int) * t0 : Int) : ℝ) / (D24 : ℝ)) := by
      push_cast; ring
    rw [hne]; linarith) ht1

/-! ## Section 1: Exact Q24 Bound Tables & Integer Node/Cycle Caps -/

def l0BoundQ24Arr : Array Nat := #[
  69985777, 73343319, 78437786, 85376292, 94153230, 104720824, 117021452, 131007219, 146638797, 163868124, 182691978, 203077359, 223909105, 246126988, 269867483, 295117359, 321265964, 348477004, 377884177, 407276223, 438136728, 471765971, 504846427, 539371614, 576065939, 613621476, 651554124, 691656889, 733310717, 775619919, 818749594, 864022378, 910693966, 958785333, 1006393504, 1056698389, 1108418545, 1160547237, 1214474487, 1270089687, 1326611068, 1383397887, 1442299127, 1502928538, 1564724637, 1469278284, 1524048058, 1581218299, 1575979566, 1595726937, 1618911112
]
def l0BoundQ24 (s : Nat) : Nat := l0BoundQ24Arr.getD (s - 2) 0
def W6_L0_NODE_CAP : Nat := 807388388734943479090449349561094514784867

def l1BoundQ24Arr : Array Nat := #[
  1580405170, 1633137367, 1686749190, 1741429219, 1797172442, 1854133970, 1911358023, 1970049011, 1837867592, 1814684367, 1846091119, 1887625593, 1936706046, 1778122302, 1764637897, 1811492510, 1856349143, 1889784550, 1930976318, 1952843418, 1790138263, 1834010253, 1878938394, 1906166912, 1942071004, 1866048665, 1900084993, 1938824243, 1974911820, 1935353831, 1885598847, 1926474080, 1964191182, 1926208839, 1964912631, 1949040279, 1973493235, 1949546352, 1960074536, 1956983631, 1958599805, 1967100131, 1975765799, 1965427491
]
def l1BoundQ24 (s : Nat) : Nat := l1BoundQ24Arr.getD (s - 53) 0
def W6_L1_NODE_CAP : Nat := 1395155205884436907340033981151609298580324596833279

def W6_TOP_INNER_BOUND_Q24 : Nat := 2393167700
def W6_TOP_INNER_NODE_CAP : Nat := 89015830592773107579357032174035027792406961286347536053855222

def l2LowBoundQ24Arr : Array Nat := #[
  2248451229, 2288245170, 2275310806, 2172186169, 2209936884, 2238702717, 2275356911, 2307586158, 2285891640, 2240047022, 2270194220, 2288794391, 2259790619, 2298298401, 2282199526, 2278633824, 2255311388, 2295163268
]
def l2LowBoundQ24 (s : Nat) : Nat := l2LowBoundQ24Arr.getD (s - 97) 0
def l2LowNodeCapArr : Array Nat := #[
  15971190502412629064887240580430740142295840952699080361790,
  171175711711928558706543441382768686843118246843036826898107,
  79182015016066970691283281179226344241950984720744628050029,
  169489543142540746495094019031602354591649305644357080560,
  1608289967906121574708835871982806124549456818447820765547,
  8932806912437494491998597473903781123566590759474489309000,
  79399928290124654724202607792463544948097809428993701603142,
  542130111350156963819801870831464415661047892839780169218005,
  148771105796221044337250559631960222332691594676327276906132,
  9678036062973245587101207264474381318049812544774941866706,
  58368119760847999851351749734560249529436262313870514734560,
  176872114799010768784510764301095032182642553002275408902347,
  31396030577892760672939075783542669338287796888099905895770,
  311698634276688509620502524039305771181446330299739509636813,
  119383590699497233603593662361459741459843490883459275948878,
  96529591528048316394879194222055508142128039422092153459676,
  24039167940526061724081219218536833999243944575335660923861,
  258546869964859813619942600068068581629332425177574075289475
]
def l2LowNodeCap (s : Nat) : Nat := l2LowNodeCapArr.getD (s - 97) 0

def w6L2Enum8CapArr : Array Nat := #[
  2139355943184946250443288567269827882944022319309311112756291700,
  23374207052567884538291346570365509907877115600992923629688707200,
  11020234080959699673803872373573433291658747413207723176300103000,
  24038022721172034707556310916121748038988242497650354030220650,
  232399527147737104587399601488999995605791492041281960593655000,
  1314918381875041764816518103513473691845071882809763388801667200,
  11904117577136681138098092655816909972022398483590431206018885600,
  82770294138388467147689408946948234017858114392722712529423402750,
  23126630281301333500154995073984680079132839710793822240586102000,
  1531559927809964872771565160965418065077287904890481024850773000,
  9401710701992824926197515483875911652999296629828358607723143050,
  28993964374757769267882838044546269549561734278661502690293501650,
  5236894558397815227833599564359802110047123905766710848867366400,
  52895628503561697360879856524418495660817028691961557845933656600,
  20608736604647121455790011707638743898420569152135453810780479250,
  16948301669818310910612971741939074603825024900447480580495008750,
  4292223481134978787332947534381591998826980258970309741232726800,
  46939512816409994004794717946411147499762265428101110288821410100,
  98580825240001243877538224743242463189118153790079333647444445200,
  99571337615198631778716615766179190317030019021884870714930653600,
  232823877871519833453818457147125427892121489658031558025297619800,
  109171279440978202003392265871504789761227515701169740423177087100,
  368607954105701709037985550020864889005224127431754357425579219350,
  545403003190194335517760377562657353443078115561130908587115989750,
  558854860450508252425952690570807325050014204194595047826055872000,
  796204132021075265079581656768391129320443588953336584436532962650,
  1468972929849077495807916146852968355067456062735474468677733243550,
  2760287029595898385813610019766038211511510006009342572649212395750,
  5075217302125858546016344205860367871331265671960095231450148222500
]
def w6L2Enum8Cap (s : Nat) : Nat := w6L2Enum8CapArr.getD (s - 97) 0

/-! ## Section 2: Decidable `exp(boundQ24 / D24) ≤ cap` Verification -/

private def checkL0ExpCaps : Bool :=
  (List.range' 2 51).all fun s => expMulCheckNat 1 (l0BoundQ24 s) D24 W6_L0_NODE_CAP 1

private theorem checkL0ExpCaps_true : checkL0ExpCaps = true := by decide

theorem exp_l0Bound_le {s : Nat} (h1 : 2 ≤ s) (h2 : s ≤ 52) :
    Real.exp ((l0BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (W6_L0_NODE_CAP : ℝ) := by
  have hmem : s ∈ List.range' 2 51 := by rw [List.mem_range']; exact ⟨s - 2, by omega, by omega⟩
  have h := (expMulCheckNat_sound (List.all_eq_true.mp checkL0ExpCaps_true s hmem)).2.2
  simpa using h

private def checkL1ExpCaps : Bool :=
  (List.range' 53 44).all fun s => expMulCheckNat 1 (l1BoundQ24 s) D24 W6_L1_NODE_CAP 1

private theorem checkL1ExpCaps_true : checkL1ExpCaps = true := by decide

theorem exp_l1Bound_le {s : Nat} (h1 : 53 ≤ s) (h2 : s ≤ 96) :
    Real.exp ((l1BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (W6_L1_NODE_CAP : ℝ) := by
  have hmem : s ∈ List.range' 53 44 := by rw [List.mem_range']; exact ⟨s - 53, by omega, by omega⟩
  have h := (expMulCheckNat_sound (List.all_eq_true.mp checkL1ExpCaps_true s hmem)).2.2
  simpa using h

private theorem checkTopInnerExp_true : expMulCheckNat 1 W6_TOP_INNER_BOUND_Q24 D24 W6_TOP_INNER_NODE_CAP 1 = true := by decide

private def checkL2LowExpCaps : Bool :=
  (List.range' 97 18).all fun s =>
    let N := l2LowNodeCap s
    let c := DW5Caps.unif N
    expMulCheckNat 1 (l2LowBoundQ24 s) D24 N 1 &&
    Nat.ble (w6EnumCyFn s c.toFn + 7 * w6EnumCyFn s (c.div 1000000).toFn) (w6L2Enum8Cap s)

private theorem checkL2LowExpCaps_true : checkL2LowExpCaps = true := by decide

private theorem exp_l2LowBound_le {s : Nat} (h1 : 97 ≤ s) (h2 : s ≤ 114) :
    Real.exp ((l2LowBoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (l2LowNodeCap s : ℝ) := by
  have hmem : s ∈ List.range' 97 18 := by rw [List.mem_range']; exact ⟨s - 97, by omega, by omega⟩
  have hall := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkL2LowExpCaps_true s hmem)
  simpa using (expMulCheckNat_sound hall.1).2.2

private theorem cy_l2Low_le {s : Nat} (h1 : 97 ≤ s) (h2 : s ≤ 114) :
    w6EnumCyFn s (DW5Caps.unif (l2LowNodeCap s)).toFn +
      7 * w6EnumCyFn s ((DW5Caps.unif (l2LowNodeCap s)).div 1000000).toFn ≤ w6L2Enum8Cap s := by
  have hmem : s ∈ List.range' 97 18 := by rw [List.mem_range']; exact ⟨s - 97, by omega, by omega⟩
  have hall := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkL2LowExpCaps_true s hmem)
  exact Nat.le_of_ble_eq_true hall.2

theorem exp_topInnerBound_le :
    Real.exp ((W6_TOP_INNER_BOUND_Q24 : ℝ) / (D24 : ℝ)) ≤ (W6_TOP_INNER_NODE_CAP : ℝ) := by
  have h := (expMulCheckNat_sound checkTopInnerExp_true).2.2
  simpa using h

def W6_TOP_INNER_CY_CAP : Nat :=
  (25 * 125 * 125 + 350 * 125 + 1500) * (W6_TOP_INNER_NODE_CAP / 2 + 1) + 2000

theorem w6TopInner_le_cap {s : Nat} (h1 : 1 ≤ s) (h2 : s ≤ 125) :
    w6EnumCyFn s (fun _ => W6_TOP_INNER_NODE_CAP) ≤ W6_TOP_INNER_CY_CAP := by
  have hconst := w6EnumCyFn_const_le (N := W6_TOP_INNER_NODE_CAP) h1
  have hmono : 25 * s * s + 350 * s + 1500 ≤ 25 * 125 * 125 + 350 * 125 + 1500 := by nlinarith
  have hmul : (25 * s * s + 350 * s + 1500) * (W6_TOP_INNER_NODE_CAP / 2 + 1) + 2000 ≤ W6_TOP_INNER_CY_CAP :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hmono) 2000
  exact hconst.trans hmul

/-! ## Section 3: Dimension-Indexed Master Dispatchers (`L0`, `L1`, `L2 DW5`) -/

theorem w6_l0_log_bound {s : Nat} (h1 : 2 ≤ s) (h2 : s ≤ 52) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 2 0 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 4 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l0BoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 26 then
    if hle : s ≤ 13 then
      if hle : s ≤ 7 then
        if hle : s ≤ 4 then
          if hle : s ≤ 2 then
            have hs : s = 2 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_2 ok_l0_2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 3 then
              have hs : s = 3 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_3 ok_l0_3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 4 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_4 ok_l0_4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 5 then
            have hs : s = 5 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_5 ok_l0_5 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 6 then
              have hs : s = 6 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_6 ok_l0_6 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 7 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_7 ok_l0_7 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 10 then
          if hle : s ≤ 8 then
            have hs : s = 8 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_8 ok_l0_8 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 9 then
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
            if hle : s ≤ 12 then
              have hs : s = 12 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_12 ok_l0_12 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 13 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_13 ok_l0_13 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 19 then
        if hle : s ≤ 16 then
          if hle : s ≤ 14 then
            have hs : s = 14 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_14 ok_l0_14 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 15 then
              have hs : s = 15 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_15 ok_l0_15 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 16 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_16 ok_l0_16 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 17 then
            have hs : s = 17 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_17 ok_l0_17 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 18 then
              have hs : s = 18 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_18 ok_l0_18 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 19 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_19 ok_l0_19 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 22 then
          if hle : s ≤ 20 then
            have hs : s = 20 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_20 ok_l0_20 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 21 then
              have hs : s = 21 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_21 ok_l0_21 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 22 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_22 ok_l0_22 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 24 then
            if hle : s ≤ 23 then
              have hs : s = 23 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_23 ok_l0_23 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 24 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_24 ok_l0_24 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 25 then
              have hs : s = 25 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_25 ok_l0_25 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 26 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_26 ok_l0_26 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 39 then
      if hle : s ≤ 32 then
        if hle : s ≤ 29 then
          if hle : s ≤ 27 then
            have hs : s = 27 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_27 ok_l0_27 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 28 then
              have hs : s = 28 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_28 ok_l0_28 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 29 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_29 ok_l0_29 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 30 then
            have hs : s = 30 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_30 ok_l0_30 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 31 then
              have hs : s = 31 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_31 ok_l0_31 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 32 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_32 ok_l0_32 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 35 then
          if hle : s ≤ 33 then
            have hs : s = 33 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_33 ok_l0_33 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 34 then
              have hs : s = 34 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_34 ok_l0_34 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 35 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_35 ok_l0_35 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 37 then
            if hle : s ≤ 36 then
              have hs : s = 36 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_36 ok_l0_36 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 37 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_37 ok_l0_37 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 38 then
              have hs : s = 38 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_38 ok_l0_38 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 39 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_39 ok_l0_39 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 45 then
        if hle : s ≤ 42 then
          if hle : s ≤ 40 then
            have hs : s = 40 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_40 ok_l0_40 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 41 then
              have hs : s = 41 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_41 ok_l0_41 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 42 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_42 ok_l0_42 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 43 then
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
      else
        if hle : s ≤ 48 then
          if hle : s ≤ 46 then
            have hs : s = 46 := by omega
            subst hs
            exact log_bound_of_cert_ge hyp cert_l0_46 ok_l0_46 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 47 then
              have hs : s = 47 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_47 ok_l0_47 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 48 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_48 ok_l0_48 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 50 then
            if hle : s ≤ 49 then
              have hs : s = 49 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_49 ok_l0_49 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 50 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_50 ok_l0_50 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 51 then
              have hs : s = 51 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_51 ok_l0_51 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 52 := by omega
              subst hs
              exact log_bound_of_cert_ge hyp cert_l0_52 ok_l0_52 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s83 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 83 52 31 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 83 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 83 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 83, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 83 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 83
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 31) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_83_b0 ok_l1_83_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 31) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_83_b1 ok_l1_83_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 31) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l1_83_b2 ok_l1_83_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s84 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 84 52 32 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 84 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 84 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 84, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 84 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 84
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 32) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_84_b0 ok_l1_84_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 32) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_84_b1 ok_l1_84_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 32) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l1_84_b2 ok_l1_84_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s85 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 85 52 33 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 85 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 85 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 85, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 85 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 85
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 33) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_85_b0 ok_l1_85_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 33) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_85_b1 ok_l1_85_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 33) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l1_85_b2 ok_l1_85_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s86 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 86 52 34 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 86 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 86 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 86, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 86 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 86
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 34) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_86_b0 ok_l1_86_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 34) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_86_b1 ok_l1_86_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 34) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l1_86_b2 ok_l1_86_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s87 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 87 52 35 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 87 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 87 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 87, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 87 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 87
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 35) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_87_b0 ok_l1_87_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 35) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_87_b1 ok_l1_87_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 35) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l1_87_b2 ok_l1_87_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s88 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 88 52 36 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 88 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 88 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 88, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 88 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 88
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 36) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_88_b0 ok_l1_88_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 36) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_88_b1 ok_l1_88_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 36) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l1_88_b2 ok_l1_88_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s89 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 89 52 37 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 89 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 89 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 89, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 89 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 89
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 37) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_89_b0 ok_l1_89_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 37) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_89_b1 ok_l1_89_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 37) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l1_89_b2 ok_l1_89_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s90 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 90 52 38 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 90 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 90 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 90, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 90 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 90
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 38) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_90_b0 ok_l1_90_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 38) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_90_b1 ok_l1_90_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 38) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l1_90_b2 ok_l1_90_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s91 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 91 52 39 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 91 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 91 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 91, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 91 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 91
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 39) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_91_b0 ok_l1_91_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 39) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_91_b1 ok_l1_91_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 39) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l1_91_b2 ok_l1_91_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 39) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l1_91_b3 ok_l1_91_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 39) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l1_91_b4 ok_l1_91_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s92 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 92 52 40 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 92 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 92 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 92, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 92 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 92
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 40) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_92_b0 ok_l1_92_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 40) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_92_b1 ok_l1_92_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 40) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l1_92_b2 ok_l1_92_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 40) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l1_92_b3 ok_l1_92_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 40) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l1_92_b4 ok_l1_92_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s93 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 93 52 41 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 93 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 93 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 93, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 93 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 93
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 41) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_93_b0 ok_l1_93_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 41) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_93_b1 ok_l1_93_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 41) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l1_93_b2 ok_l1_93_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 41) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l1_93_b3 ok_l1_93_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 41) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l1_93_b4 ok_l1_93_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s94 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 94 52 42 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 94 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 94 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 94, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 94 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 94
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 42) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_94_b0 ok_l1_94_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 42) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_94_b1 ok_l1_94_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 42) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l1_94_b2 ok_l1_94_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 42) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l1_94_b3 ok_l1_94_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 42) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l1_94_b4 ok_l1_94_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s95 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 95 52 43 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 95 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 95 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 95, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 95 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 95
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 4194304 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 43) (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_95_b0 ok_l1_95_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 43) (withBucket_of_gt hyp 4194304 (some 8388608) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_95_b1 ok_l1_95_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 13631488 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 43) (withBucket_of_gt hyp 8388608 (some 13631488) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l1_95_b2 ok_l1_95_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 19922944 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 43) (withBucket_of_gt hyp 13631488 (some 19922944) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l1_95_b3 ok_l1_95_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · by_cases hb4 : S ≤ (((s : Int) * 29360128 : Int) : ℝ) / (D24 : ℝ)
          · exact log_bound_of_cert_ge (m_split := 43) (withBucket_of_gt hyp 19922944 (some 29360128) hb3 (fun t1 ht => by cases ht; exact hb4)) cert_l1_95_b4 ok_l1_95_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          · by_cases hb5 : S ≤ (((s : Int) * 44040192 : Int) : ℝ) / (D24 : ℝ)
            · exact log_bound_of_cert_ge (m_split := 43) (withBucket_of_gt hyp 29360128 (some 44040192) hb4 (fun t1 ht => by cases ht; exact hb5)) cert_l1_95_b5 ok_l1_95_b5 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            · exact log_bound_of_cert_ge (m_split := 43) (withBucket_of_gt hyp 44040192 none hb5 (fun _ ht => by cases ht)) cert_l1_95_b6 ok_l1_95_b6 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s96 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 96 52 44 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 96 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 96 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 96, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 96 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 96
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 4194304 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 44) (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_96_b0 ok_l1_96_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 44) (withBucket_of_gt hyp 4194304 (some 8388608) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_96_b1 ok_l1_96_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 13631488 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 44) (withBucket_of_gt hyp 8388608 (some 13631488) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l1_96_b2 ok_l1_96_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 19922944 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 44) (withBucket_of_gt hyp 13631488 (some 19922944) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l1_96_b3 ok_l1_96_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · by_cases hb4 : S ≤ (((s : Int) * 29360128 : Int) : ℝ) / (D24 : ℝ)
          · exact log_bound_of_cert_ge (m_split := 44) (withBucket_of_gt hyp 19922944 (some 29360128) hb3 (fun t1 ht => by cases ht; exact hb4)) cert_l1_96_b4 ok_l1_96_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          · by_cases hb5 : S ≤ (((s : Int) * 44040192 : Int) : ℝ) / (D24 : ℝ)
            · exact log_bound_of_cert_ge (m_split := 44) (withBucket_of_gt hyp 29360128 (some 44040192) hb4 (fun t1 ht => by cases ht; exact hb5)) cert_l1_96_b5 ok_l1_96_b5 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            · exact log_bound_of_cert_ge (m_split := 44) (withBucket_of_gt hyp 44040192 none hb5 (fun _ ht => by cases ht)) cert_l1_96_b6 ok_l1_96_b6 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s97 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 97 96 1 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 97 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 97 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 97, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 97 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 97
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 1) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_97_b0 ok_l2_97_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 1) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_97_b1 ok_l2_97_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 1) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_97_b2 ok_l2_97_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s98 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 98 96 2 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 98 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 98 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 98, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 98 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 98
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 2) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_98_b0 ok_l2_98_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 2) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_98_b1 ok_l2_98_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 2) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_98_b2 ok_l2_98_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s99 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 99 96 3 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 99 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 99 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 99, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 99 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 99
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 3) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_99_b0 ok_l2_99_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 3) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_99_b1 ok_l2_99_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 3) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_99_b2 ok_l2_99_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s100 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 100 96 4 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 100 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 100 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 100, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 100 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 100
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 4) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_100_b0 ok_l2_100_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 4) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_100_b1 ok_l2_100_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 4) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_100_b2 ok_l2_100_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s101 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 101 96 5 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 101 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 101 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 101, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 101 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 101
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 5) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_101_b0 ok_l2_101_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 5) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_101_b1 ok_l2_101_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 5) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_101_b2 ok_l2_101_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s102 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 102 96 6 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 102 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 102 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 102, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 102 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 102
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 6) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_102_b0 ok_l2_102_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 6) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_102_b1 ok_l2_102_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 6) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_102_b2 ok_l2_102_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s103 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 103 96 7 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 103 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 103 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 103, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 103 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 103
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 7) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_103_b0 ok_l2_103_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 7) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_103_b1 ok_l2_103_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 7) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_103_b2 ok_l2_103_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s104 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 104 96 8 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 104 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 104 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 104, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 104 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 104
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 8) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_104_b0 ok_l2_104_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 8) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_104_b1 ok_l2_104_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 8) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_104_b2 ok_l2_104_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s105 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 105 96 9 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 105 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 105 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 105, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 105 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 105
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 9) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_105_b0 ok_l2_105_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 9) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_105_b1 ok_l2_105_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 9) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_105_b2 ok_l2_105_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s106 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 106 96 10 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 106 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 106 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 106, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 106 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 106
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 10) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_106_b0 ok_l2_106_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 10) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_106_b1 ok_l2_106_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 10) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_106_b2 ok_l2_106_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s107 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 107 96 11 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 107 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 107 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 107, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 107 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 107
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 11) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_107_b0 ok_l2_107_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 11) (withBucket_of_gt hyp 8388608 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_107_b1 ok_l2_107_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_cert_ge (m_split := 11) (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l2_107_b2 ok_l2_107_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s108 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 108 96 12 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 108 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 108 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 108, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 108 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 108
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 12) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_108_b0 ok_l2_108_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 12) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_108_b1 ok_l2_108_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 12) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l2_108_b2 ok_l2_108_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 12) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l2_108_b3 ok_l2_108_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 12) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l2_108_b4 ok_l2_108_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s109 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 109 96 13 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 109 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 109 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 109, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 109 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 109
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 13) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_109_b0 ok_l2_109_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 13) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_109_b1 ok_l2_109_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 13) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l2_109_b2 ok_l2_109_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 13) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l2_109_b3 ok_l2_109_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 13) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l2_109_b4 ok_l2_109_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s110 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 110 96 14 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 110 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 110 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 110, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 110 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 110
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 14) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_110_b0 ok_l2_110_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 14) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_110_b1 ok_l2_110_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 14) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l2_110_b2 ok_l2_110_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 14) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l2_110_b3 ok_l2_110_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 14) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l2_110_b4 ok_l2_110_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s111 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 111 96 15 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 111 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 111 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 111, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 111 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 111
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 15) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_111_b0 ok_l2_111_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 15) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_111_b1 ok_l2_111_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 15) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l2_111_b2 ok_l2_111_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 15) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l2_111_b3 ok_l2_111_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 15) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l2_111_b4 ok_l2_111_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s112 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 112 96 16 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 112 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 112 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 112, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 112 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 112
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 16) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_112_b0 ok_l2_112_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 16) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_112_b1 ok_l2_112_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 16) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l2_112_b2 ok_l2_112_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 16) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l2_112_b3 ok_l2_112_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 16) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l2_112_b4 ok_l2_112_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s113 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 113 96 17 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 113 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 113 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 113, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 113 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 113
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 17) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_113_b0 ok_l2_113_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 17) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_113_b1 ok_l2_113_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 17) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l2_113_b2 ok_l2_113_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 17) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l2_113_b3 ok_l2_113_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 17) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l2_113_b4 ok_l2_113_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_log_s114 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 114 96 18 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 114 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 114 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 114, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2LowBoundQ24 114 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 114
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_cert_ge (m_split := 18) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l2_114_b0 ok_l2_114_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_cert_ge (m_split := 18) (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l2_114_b1 ok_l2_114_b1 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_cert_ge (m_split := 18) (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l2_114_b2 ok_l2_114_b2 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_cert_ge (m_split := 18) (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l2_114_b3 ok_l2_114_b3 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_cert_ge (m_split := 18) (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l2_114_b4 ok_l2_114_b4 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_dw5_s115 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 115 96 19 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 115 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 115 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 115 18 z lgsR caps ∧
      w6EnumCyFn 115 caps.toFn + 7 * w6EnumCyFn 115 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 115 := by
  let s : Nat := 115
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 152876350528826474010909846309616708958229162481745171544573, n16 := 39874477372411688166421322473308731454088518658634643197015, n24 := 4280013102029417554662063430690916393185559597331655506410, n32 := 289823710961699022435579761497097796324608198909162801163, n44 := 1002123855283306391597861441857489622878872441935806712 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_115_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 561291285095867436915392481448196765890666711812874895260087, n16 := 225612866557250284779019668397075243150665679041838174377682, n24 := 38875341167902110820416668450556659250200895134944033677551, n32 := 3575609644362740021787542426505825310308433701548830075293, n44 := 14734679282006200882217891779062881504966799712499211244 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_115_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 213324169467255857131162591440946304809829529845053686838771, n16 := 92177080869119231825473240841232191535541694823118753586849, n24 := 15257036374717383295860435675941878083496800394700804507653, n32 := 1167500930808953306654446452184375298321366739647456245324, n44 := 3446852881672948376827668437468438157901794242816401462 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_115_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 1922625884474849092157789186231863340048259113258328710650144, n16 := 668307859253019650822661341214618268399996336170701337999320, n24 := 63006326003310062107352335755484405961764748122593030461942, n32 := 2156751956649589588166528434337638786256495883030857716870, n44 := 1373942332458198328316701369804528636954695266927651032 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_115_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · exact ⟨{ n0 := 9102351955650342456733884977488240591242114583096503900300, n16 := 1946736810755355988290062537054554628724300730864373509614, n24 := 40390944015004193157887834078988168570282120479935776751, n32 := 118896576004504567732547037310149057222196172653965619, n44 := 2279727575689560534736901171774558537866074469387 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht))) ok_l2_115_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s116 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 116 96 20 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 116 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 116 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 116 18 z lgsR caps ∧
      w6EnumCyFn 116 caps.toFn + 7 * w6EnumCyFn 116 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 116 := by
  let s : Nat := 116
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 730175847316117944665957238131005262361711272437170850142488, n16 := 196357705182808928879677923800629780213147145130838685532655, n24 := 18123181494810121670219377894869159412845514756174526692692, n32 := 1250150938061486331923634441151276883121429573652958068065, n44 := 4488159041178581177880941270489694945078475995017908439 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_116_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 533398224842954210079993930388735099070044482294593764006999, n16 := 255548828593033693052516422990695882733041512389352195187807, n24 := 45868649380509973917960437783624215511308957348124569587091, n32 := 4669516805875516605168945842303844583720032452917575713605, n44 := 23504684945810147735657235883327752114314133709988008728 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_116_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 1828424197768660246428753796479642696975325973537630928584292, n16 := 808075768521547623682871159481522712796129210690425521133447, n24 := 124369015415815851492932955512610106546184138681856432038284, n32 := 9502187069918879873730164754975812435304606817997035646810, n44 := 27857502334363015784940025003193222567957580499693800072 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_116_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 72081990584469877409232045842921716751094050202685681661702, n16 := 33886260449785054604727451505756013152972896287232432939409, n24 := 4803011840753398747464466536467070469779902375587985717799, n32 := 242817466024951241043134888463960055720918790464007071851, n44 := 271078868936658162550257280383451413596490793800656175 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_116_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · exact ⟨{ n0 := 81634713361267101101903773050072068603565908001204610995706, n16 := 17789793572763177005573844305541314125469164577710387345197, n24 := 484547769015099920864285792399424232020951032994524967405, n32 := 1285678550593405755566543292098552932714418367278567764, n44 := 21523986918045905499455124741424325072885034701245 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht))) ok_l2_116_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s117 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 117 96 21 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 117 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 117 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 117 18 z lgsR caps ∧
      w6EnumCyFn 117 caps.toFn + 7 * w6EnumCyFn 117 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 117 := by
  let s : Nat := 117
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 152719483416901988743243563095697223621766695073296228378428, n16 := 55859790192413912121859010076698783793845818684664925572367, n24 := 6706701217317361190734973543346172455313038101166579985270, n32 := 682350603810662762304291047291311528272562438154525845399, n44 := 4559326127715477361357792719061075553325830907156189425 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_117_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 4122298689707156886175248642284017801971047472388831174354860, n16 := 2059612903357532812435977020635191438996674284229369892311199, n24 := 334884266331454734700626164395717092758071973693920562898606, n32 := 34202201688136893211319287754045048465876514824593641555484, n44 := 171954446633452315506300139321607504262920035601554215096 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 6291456 (some 14680064) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_117_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 2056754407650313894586289148014674164988013730643675531856737, n16 := 1072827115782836218452247506687016532239913584329414880736481, n24 := 181789148134472483482831224909724358045668917298528468584585, n32 := 15547428734427784357382915105002536458936129888083834041824, n44 := 52241770320086564638567263184181340321932937726114255670 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 14680064 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_117_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 590640790783324411715821489381213941613624400619579281744466, n16 := 278173018362727053315823937587476336872044497293122627713381, n24 := 39326124077265835020476702345462594819274620205424776301512, n32 := 1978551159239598671955290670245030516709942510522915434025, n44 := 2229031269155347687568490472755776115869534590392680237 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 25165824 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_117_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · exact ⟨{ n0 := 939558730135048460693169212098448763395943992867078628987327, n16 := 198480184106374269349292313835927564023078425438122653675354, n24 := 4495707868806819911336917361435358922482484316981923172368, n32 := 13315820199737380243836587015395697501430958900980744427, n44 := 218297348418513136922910984545109014216804128603615 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht))) ok_l2_117_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s118 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 118 96 22 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 118 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 118 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 118 18 z lgsR caps ∧
      w6EnumCyFn 118 caps.toFn + 7 * w6EnumCyFn 118 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 118 := by
  let s : Nat := 118
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 5242880 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 2188402135049109019958503767135236817037944856450314471629284, n16 := 513720119622174453648653942290262553911672577276721355543869, n24 := 31263333283259037420299403052031953585095931654802317503997, n32 := 2401460794571339812515077235587532223372291089675455737813, n44 := 10957812281208814943896115545500500043677354090341266631 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 5242880) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 5242880) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_118_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 827507031501785041863118883922513421041340792193594384871215, n16 := 337868830906286368227056683508275326277753458347157750940380, n24 := 35845980010633177974629046597752007159716999696904534058830, n32 := 3938427834012462580216727764514016630045110780187265302631, n44 := 30942315582945287421501578680592677336652370434426265564 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 5242880 (some 10485760) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 5242880 (some 10485760) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_118_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 15728640 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 750774240523427738555934316424167426073152309355780902192296, n16 := 300637224942349275526128436798213339066331344229026274701580, n24 := 41913612472240857681375978220961014557410211715833476753082, n32 := 5359677155172487077754619637410506921627054875433131880765, n44 := 39661748275509467023660650625686924175421967183149100652 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 10485760 (some 15728640) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 10485760 (some 15728640) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_118_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 22020096 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 645336184331294038400757746643221822719160365220891404991120, n16 := 262889284340274611021029429255966209328861985316893894064668, n24 := 34577223094932660113242557288528684395020252234316184603992, n32 := 3970592074620372677769107476010298597969191380727576058227, n44 := 23004697645121373686749075502849411092128633353270656905 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 15728640 (some 22020096) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 15728640 (some 22020096) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_118_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 30408704 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 103762713688927247730477469366693431903648740006038202788853, n16 := 45620198555570711663531439183898754954146932686471658096618, n24 := 6729844239451797196103021164140894252125026295322869864369, n32 := 644049503874974447310652271196529333703184326316543378659, n44 := 2571688589967711422175397335146751991164422676139443663 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 22020096 (some 30408704) hb3 (fun t1 ht => by cases ht; exact hb4))) (mkStepFn_valid (withBucket_of_gt hyp 22020096 (some 30408704) hb3 (fun t1 ht => by cases ht; exact hb4))) ok_l2_118_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 104109673964764685527699087796024300877024428690528657037401, n16 := 37221232096745188975730114901777032417539172505948690736375, n24 := 4106347425804416157723996810762005234462877872460311496092, n32 := 219049990767153615920635709749836652040110299572866177850, n44 := 300006613988233450136065870454905871025690607612632339 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 30408704 (some 41943040) hb4 (fun t1 ht => by cases ht; exact hb5))) (mkStepFn_valid (withBucket_of_gt hyp 30408704 (some 41943040) hb4 (fun t1 ht => by cases ht; exact hb5))) ok_l2_118_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · exact ⟨{ n0 := 791479522041491891480976943858476757985950526291096659689, n16 := 293617016689299723263395096931430035962463620635572224788, n24 := 16286322523441887515139629879367267900186697393872695109, n32 := 103443367124832307917296016791566304468065859145571742, n44 := 4984183155627654887943550011608303594012234431474 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 41943040 none hb5 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 41943040 none hb5 (fun _ ht => by cases ht))) ok_l2_118_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s119 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 119 96 23 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 119 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 119 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 119 18 z lgsR caps ∧
      w6EnumCyFn 119 caps.toFn + 7 * w6EnumCyFn 119 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 119 := by
  let s : Nat := 119
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 5242880 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 371336159982054086629346757479219158537241387120532958893586, n16 := 127879831838972197500740865395682096986802737679680929246225, n24 := 10191018304805621489726649682764835060285337133008643349467, n32 := 1161806411577982180955103208450021496783864435831524487462, n44 := 9945145795871226391073083162823000276166098763695739066 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 5242880) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 5242880) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_119_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 6752559410565270247294137524795255049172535905434381186549651, n16 := 2766429066518854624906133969193236047517367092213016264306007, n24 := 260930398296970046599475615663595693156385120854354555517275, n32 := 24803066744537458712957919232462146171686029745260381697905, n44 := 194500826999565747945322287999951579952750000700276110459 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 5242880 (some 10485760) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 5242880 (some 10485760) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_119_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 15728640 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 5750351165014002326668491781013585114344550841079486848989399, n16 := 2314372470985612065368174753465474305300394808440516087318853, n24 := 264202940341363598725773577364556435188737992237382663725666, n32 := 35127771262745356174261000673890345080002572455897783801603, n44 := 261024721635296156232665447454089905267043069811221970835 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 10485760 (some 15728640) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 10485760 (some 15728640) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_119_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 22020096 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 4417426113761793866643179269022217070795126740941432137456721, n16 := 1927187849512568334889071292948429951101123593552935965146154, n24 := 224413524904149647571983106991197286451735224883966210848325, n32 := 27039551731154313995579091180168985412027672046243110205176, n44 := 159970531818930928492709415138363600109011499372547349445 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 15728640 (some 22020096) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 15728640 (some 22020096) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_119_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 30408704 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 854830312935424332963831510726715364157269430915156521208737, n16 := 393124208405152477715570748499753654188411891690865485107092, n24 := 48226709469762739766060231621502276662059336276218856187583, n32 := 4752433062882540560280492407925918469213673021717232227440, n44 := 19154033785997051355938460431189100121282648070916943075 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 22020096 (some 30408704) hb3 (fun t1 ht => by cases ht; exact hb4))) (mkStepFn_valid (withBucket_of_gt hyp 22020096 (some 30408704) hb3 (fun t1 ht => by cases ht; exact hb4))) ok_l2_119_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 783127204754320084375848369603899026159102506758992446403270, n16 := 277500898319477866478734609182625658476419949997963142542471, n24 := 28917330401854458504393439387956591438349611655577794058593, n32 := 1618220034983294396637919118304303033527108057039050727634, n44 := 2243369268755956431752467561605614808818133385265385308 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 30408704 (some 41943040) hb4 (fun t1 ht => by cases ht; exact hb5))) (mkStepFn_valid (withBucket_of_gt hyp 30408704 (some 41943040) hb4 (fun t1 ht => by cases ht; exact hb5))) ok_l2_119_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · exact ⟨{ n0 := 12573595712087831224391759885488258696569534494869660156163, n16 := 4540391027601806759007105828092603553834486390637932505547, n24 := 233495979153746282056113941333944088764229383718335538428, n32 := 1498487323663289852814348611467168578586556363228319220, n44 := 64764654793192460452939770695982087529040405447866 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 41943040 none hb5 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 41943040 none hb5 (fun _ ht => by cases ht))) ok_l2_119_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s120 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 120 96 24 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 120 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 120 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 120 18 z lgsR caps ∧
      w6EnumCyFn 120 caps.toFn + 7 * w6EnumCyFn 120 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 120 := by
  let s : Nat := 120
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 5242880 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 2287748683987166839397268748508807060043958251686437600916336, n16 := 865861086860280134820063844420736041729124930858170335901056, n24 := 59704211075445389260034933975503999179567617236649162889675, n32 := 6809102086101196778081311369019014670216122821815059657427, n44 := 58295671522647494081125727343203676988674287866537640053 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 5242880) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 5242880) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_120_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 9406007361033250125013352526514990174870580648119070941001337, n16 := 4927280694108596745395911272385522547411325620219915034354302, n24 := 568837993812710814227742157039264845931183571704752655858025, n32 := 48763324792327229723263024550774601204328530303324251198983, n44 := 415212471151862025633782610607934883128235249005038402949 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 5242880 (some 10485760) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 5242880 (some 10485760) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_120_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 15728640 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 3774915104673204336770000770156620336029715544632013753140386, n16 := 1904493097953835265507437178980136026094287349640008919559333, n24 := 235919731369925099986139767747343187923854821091018107532664, n32 := 34520022973458951110859524617214151548216328004722443162217, n44 := 316260949352555474881508229271408152468878142840609871845 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 10485760 (some 15728640) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 10485760 (some 15728640) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_120_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 22020096 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 2995277841713064902273991675583848948302321278635198130282783, n16 := 1552482555640941934523665813912495795986687242923774591848833, n24 := 208911453355703205957053036428325877748721153736597566808854, n32 := 27689462060638278966793015902086715308738218878772683077249, n44 := 201574320385304606464391830236246236361040955109780598827 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 15728640 (some 22020096) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 15728640 (some 22020096) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_120_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 30408704 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 5100606289968875281041369159706337563079151000383164561957078, n16 := 2329435897490321084213575145613366562030014562783723213111026, n24 := 270732500665990662408563864922481118352970094725002097201022, n32 := 27532433588837884430000605289671252247357900319284944160327, n44 := 114595157933820365560896348609143892408609258142076872373 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 22020096 (some 30408704) hb3 (fun t1 ht => by cases ht; exact hb4))) (mkStepFn_valid (withBucket_of_gt hyp 22020096 (some 30408704) hb3 (fun t1 ht => by cases ht; exact hb4))) ok_l2_120_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 43397631120282781631570522386556602565967090510054162544567, n16 := 19941485460377460208589162861141281594407740348274133439060, n24 := 2431787436345958617786863514004712372686742273705363721111, n32 := 194993880512540170927255701016082152512799844508076505679, n44 := 465337615671515587817327806505028217259672355386061623 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 30408704 (some 41943040) hb4 (fun t1 ht => by cases ht; exact hb5))) (mkStepFn_valid (withBucket_of_gt hyp 30408704 (some 41943040) hb4 (fun t1 ht => by cases ht; exact hb5))) ok_l2_120_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · exact ⟨{ n0 := 90134579760246464467746084445361659455807249191312209578584, n16 := 33320444139637034503563046320337652012850816405289558931297, n24 := 1548232755797635881925186790835774637924904182661847897974, n32 := 10384019344527208310515302795543971145851578903689329394, n44 := 451619659408118775655064089912527711591374085924847 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 41943040 none hb5 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 41943040 none hb5 (fun _ ht => by cases ht))) ok_l2_120_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s121 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 121 96 25 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 121 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 121 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 121 18 z lgsR caps ∧
      w6EnumCyFn 121 caps.toFn + 7 * w6EnumCyFn 121 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 121 := by
  let s : Nat := 121
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 4194304 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 560159698674401747271205896443201594174319912185176683644578, n16 := 197612125979033527416203655050151226336250605933839436412499, n24 := 14352382319619711801048181409516390437153412326487162599304, n32 := 1437211361493541403213768039250309250628920480087402066162, n44 := 15474587561001347673379516573392665633586864596245607406 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_121_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 7340032 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 2129767775937179728935992980657222088323167474111063439700749, n16 := 878464620365193558157217162119494496808203698374725758055062, n24 := 82396755490697849933605282250418101303696466697438483997950, n32 := 4304742240652058423367496906657703336345600557287463904764, n44 := 54367680908444551364355924731706836381974085579999300214 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 4194304 (some 7340032) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 4194304 (some 7340032) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_121_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 11534336 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 4108558630147916952025773287815435680499175627723292983706168, n16 := 2572117438683685832072201438766816227852627293627513935286272, n24 := 370527094451012328718627081680124868101350262405795027827997, n32 := 30951066892251298306257857506299511114308385753518478839435, n44 := 352365999060021758605194786747514170026000760150735375768 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 7340032 (some 11534336) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 7340032 (some 11534336) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_121_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 15728640 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 3968564637327393505782811762196935563852715386090806364139827, n16 := 2132170498642278711513426638779453189225493363420953252598874, n24 := 296354413224886483873918382470772035503033681579991410548864, n32 := 38895541316732569431911217322379684850280074585197400184958, n44 := 426259452100247099788313829406547158962594337945493683813 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 11534336 (some 15728640) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 11534336 (some 15728640) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_121_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 20971520 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 5272429060860803284125116902377898778252792753872290699068040, n16 := 2798852843669584500784957149268547383080322400665254116052393, n24 := 411705148025976688132194655453484752313485107089288739057464, n32 := 49987555357281540033655502481831860658323103314930347134277, n44 := 451608242222293806003182065991447780874646017010627317491 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 15728640 (some 20971520) hb3 (fun t1 ht => by cases ht; exact hb4))) (mkStepFn_valid (withBucket_of_gt hyp 15728640 (some 20971520) hb3 (fun t1 ht => by cases ht; exact hb4))) ok_l2_121_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 27262976 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 9783924353223037557167027753544739161461169037769754954515490, n16 := 4521666359983646626390135701614622725457694718055996111999181, n24 := 573270835023705729010212236609760078515330017265087146101282, n32 := 57589118006876462873278294361337561128333683974822740194001, n44 := 338351037905298602067123392124065166398244674815417579791 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 20971520 (some 27262976) hb4 (fun t1 ht => by cases ht; exact hb5))) (mkStepFn_valid (withBucket_of_gt hyp 20971520 (some 27262976) hb4 (fun t1 ht => by cases ht; exact hb5))) ok_l2_121_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · by_cases hb6 : S ≤ (((s : Int) * 35651584 : Int) : ℝ) / (D24 : ℝ)
              · exact ⟨{ n0 := 700347090225526067429828037458694060785948274473700243473299, n16 := 316099056706416861894720938148207788051004900541820111611930, n24 := 40725414303203252925413174665644644510913833969975864600477, n32 := 3402130552907457785432765382487848820770248079325146360231, n44 := 13356164499851363550799462514106243183363920856832846848 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 27262976 (some 35651584) hb5 (fun t1 ht => by cases ht; exact hb6))) (mkStepFn_valid (withBucket_of_gt hyp 27262976 (some 35651584) hb5 (fun t1 ht => by cases ht; exact hb6))) ok_l2_121_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
              · by_cases hb7 : S ≤ (((s : Int) * 48234496 : Int) : ℝ) / (D24 : ℝ)
                · exact ⟨{ n0 := 594486717751352962449314036003158407436925556357331123869402, n16 := 194544084434007500832281151281772051972719646371362700231841, n24 := 15065235488117253533640195302904633886910114905478209286232, n32 := 693927552755766051130920197528066904828159989210565148827, n44 := 799023015910936084950262497421930203091194824307460134 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 35651584 (some 48234496) hb6 (fun t1 ht => by cases ht; exact hb7))) (mkStepFn_valid (withBucket_of_gt hyp 35651584 (some 48234496) hb6 (fun t1 ht => by cases ht; exact hb7))) ok_l2_121_b7 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                · exact ⟨{ n0 := 90285076972901010520634441171697730006987212448003437938268, n16 := 20755300291598222439013401739057687684515152934056351987858, n24 := 456551575089283379683376294612156260708500388158382775272, n32 := 1854523885143438225220755587375087256530561308200017890, n44 := 49608235729370798158256791741798042813088532065170 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 48234496 none hb7 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 48234496 none hb7 (fun _ ht => by cases ht))) ok_l2_121_b8 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s122 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 122 96 26 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 122 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 122 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 122 18 z lgsR caps ∧
      w6EnumCyFn 122 caps.toFn + 7 * w6EnumCyFn 122 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 122 := by
  let s : Nat := 122
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 3145728 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 2189945381798705027131519978655129521245378610032366927811856, n16 := 422302517968540095111876611736622334870019448132133617651900, n24 := 17068487761225900592370718818307073416326983711703928286730, n32 := 986375059680894811689579345457318359335997765110066432417, n44 := 8158341266831955523893978380029821357933362022005612853 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 3145728) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 3145728) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_122_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 6105268662491500050843817484214484003766995240289034940993872, n16 := 2391418890425644911472576136279001509884510307427838621276869, n24 := 220801915069940246769435887843297308915519744052509804976636, n32 := 12202412535484635283835648818413561885801266748465838756485, n44 := 125928837961180183891539065817178342464975661940481729926 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 3145728 (some 6291456) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 3145728 (some 6291456) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_122_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 9437184 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 7992141581381666921591573979242403036933801149559508791213329, n16 := 4182505446684759033547860075287597136372461204053801037058194, n24 := 590029338405821999710633366550933692117186719505273226266145, n32 := 24535195048482449724108827609440751558075950887506651572148, n44 := 334695080688732065005966008470802659484761832655113643833 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 6291456 (some 9437184) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 6291456 (some 9437184) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_122_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 13126336391489660239630677557002453122753115268382800585332836, n16 := 7271010811485355127704697186599521662975414848656167191722704, n24 := 1123766419667712982896038574085743870423466238989231742401686, n32 := 60286240583630679658125220548477402402468229343203358151896, n44 := 755560178468913510981049344250328202221675281036340603635 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 9437184 (some 12582912) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 9437184 (some 12582912) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_122_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 15728640 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 4519894747241540621590709890412849562746313089186300312602818, n16 := 2457517517614819604149609620949754221436006130992247359577216, n24 := 398346751534959612296110800932122014064782257302684519709870, n32 := 42658464804442086867922384677078292234934272101553946166430, n44 := 564307156108112386053843331788538923763453737316187440868 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 12582912 (some 15728640) hb3 (fun t1 ht => by cases ht; exact hb4))) (mkStepFn_valid (withBucket_of_gt hyp 12582912 (some 15728640) hb3 (fun t1 ht => by cases ht; exact hb4))) ok_l2_122_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 19922944 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 8699595637394802067244312589148082864536280902706688428096336, n16 := 4782314753413052460804722627642587861854791882119964259729746, n24 := 750668013977376187013594395353811170770111487012568532577126, n32 := 82898656246381262897896293930263302234240126330801579807349, n44 := 907360348504011471789898852305933344805772269750349597633 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 15728640 (some 19922944) hb4 (fun t1 ht => by cases ht; exact hb5))) (mkStepFn_valid (withBucket_of_gt hyp 15728640 (some 19922944) hb4 (fun t1 ht => by cases ht; exact hb5))) ok_l2_122_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · by_cases hb6 : S ≤ (((s : Int) * 24117248 : Int) : ℝ) / (D24 : ℝ)
              · exact ⟨{ n0 := 13894633279489892103016763666767786278867007095685888079932525, n16 := 6209073555974732262214388545512058885142837252770534986982824, n24 := 833145987911951680759024879413241243327343876034299940768902, n32 := 85580071156473508626945410774848121607983674545283427261491, n44 := 748290388631047149622137765802551862108213192783294348452 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 19922944 (some 24117248) hb5 (fun t1 ht => by cases ht; exact hb6))) (mkStepFn_valid (withBucket_of_gt hyp 19922944 (some 24117248) hb5 (fun t1 ht => by cases ht; exact hb6))) ok_l2_122_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
              · by_cases hb7 : S ≤ (((s : Int) * 29360128 : Int) : ℝ) / (D24 : ℝ)
                · exact ⟨{ n0 := 2615548692844626693948515390035638565502082542047678723439706, n16 := 1219271269740279310516718882855857002895785269369362434578416, n24 := 169274524414430618464566442797472950745409634509392981871788, n32 := 16195118223873021648170459505398940448435024220551792921646, n44 := 111584091191989221127383540327775036607550189215170824121 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 24117248 (some 29360128) hb6 (fun t1 ht => by cases ht; exact hb7))) (mkStepFn_valid (withBucket_of_gt hyp 24117248 (some 29360128) hb6 (fun t1 ht => by cases ht; exact hb7))) ok_l2_122_b7 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                · by_cases hb8 : S ≤ (((s : Int) * 37748736 : Int) : ℝ) / (D24 : ℝ)
                  · exact ⟨{ n0 := 666190307368095037747376358480861142806898921442047718265235, n16 := 332657644934419275630807381335162128506403718325076106397912, n24 := 48258578476412258689094959113206080034873675590744309661657, n32 := 3595573588326637873084764599336867402381166769018190151425, n44 := 14224696792386278255217107094115153798821820921792708078 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 29360128 (some 37748736) hb7 (fun t1 ht => by cases ht; exact hb8))) (mkStepFn_valid (withBucket_of_gt hyp 29360128 (some 37748736) hb7 (fun t1 ht => by cases ht; exact hb8))) ok_l2_122_b8 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                  · by_cases hb9 : S ≤ (((s : Int) * 48234496 : Int) : ℝ) / (D24 : ℝ)
                    · exact ⟨{ n0 := 113161793430771378751753830884026058971991221439048322559789, n16 := 38163215296097495504279003723275111568762334885061533348979, n24 := 3121972102937283608557790716061095651764105966725903920602, n32 := 139964985593000764816784386349740966888851213036598623937, n44 := 224018791788216146817871281897220875095292233850290122 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 37748736 (some 48234496) hb8 (fun t1 ht => by cases ht; exact hb9))) (mkStepFn_valid (withBucket_of_gt hyp 37748736 (some 48234496) hb8 (fun t1 ht => by cases ht; exact hb9))) ok_l2_122_b9 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                    · exact ⟨{ n0 := 1010630345952897524180686601595872458854890685764781654183190, n16 := 227473115122709123675468758978649380211288646101136567221624, n24 := 4836815901370508844149033804941211263772517521977976522962, n32 := 24985545296676821916620098047104430127191893791006268079, n44 := 632608144254628784712086663807677820708553788899985 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 48234496 none hb9 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 48234496 none hb9 (fun _ ht => by cases ht))) ok_l2_122_b10 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s123 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 123 96 27 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 123 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 123 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 123 18 z lgsR caps ∧
      w6EnumCyFn 123 caps.toFn + 7 * w6EnumCyFn 123 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 123 := by
  let s : Nat := 123
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 3145728 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 14891213752054409278964516614310214006216823700185666839752534, n16 := 2936650842170220330683564754102690271954659930212348276393514, n24 := 122326917451655295358946137374822186937922685598743570915537, n32 := 4591375991552153667635247454404555334586817681347475968266, n44 := 35456786197729799441122129414135897683292047298774462369 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 3145728) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 3145728) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_123_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 6065350805755959316860222560428836291074506861243107897341859, n16 := 3207620444592958547659985229518504758822761749616213415483001, n24 := 426073569078490377194189763117174583641155858937024959257321, n32 := 21707292242531525629522630156840256379413031754874628402209, n44 := 225113604397385533033726862564681854770976322611279964024 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 3145728 (some 6291456) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 3145728 (some 6291456) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_123_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 4437921032760563217353164843636261642411547785251500768814836, n16 := 2425675171656367727561756027990834393342318056721981395952256, n24 := 363293447909161696949270154516419174165479582305648085156681, n32 := 14967370255935427252229375513801618262081423667702211053368, n44 := 175718340479858908121115682019528062125841445077725236835 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 6291456 (some 8388608) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 6291456 (some 8388608) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_123_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 11277454828233220658533837370750523870260799667502767331615063, n16 := 6387073605010897981202957319090382933706959930127192071073951, n24 := 1018371971054115425448698880110753237865784556339780182301655, n32 := 33311321617418844930866708409870023787662133907216276935327, n44 := 491500024107419395420232088515790758564509203827937981459 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 8388608 (some 10485760) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 8388608 (some 10485760) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_123_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 14366959086414803026346873286330739166275452814554111332267140, n16 := 8285866531968647726077058452073908704859082456767012027319302, n24 := 1410624388309931737897496272882650330050354814927744435147199, n32 := 51379872990767841363016844148055118097561793590743859079825, n44 := 800946616525851462104677515402905545623503281073802025449 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 10485760 (some 12582912) hb3 (fun t1 ht => by cases ht; exact hb4))) (mkStepFn_valid (withBucket_of_gt hyp 10485760 (some 12582912) hb3 (fun t1 ht => by cases ht; exact hb4))) ok_l2_123_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 15728640 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 23208094331669995797847874268297195387741837088681918676291632, n16 := 14813966275459987362744151251480030370669240565946684301149626, n24 := 2716953298855094810601381352843269072323656350866732732948811, n32 := 230938436818821791251009163266227559690844201006022697484714, n44 := 3140552135474800245048334707315388786915054406340820914170 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 12582912 (some 15728640) hb4 (fun t1 ht => by cases ht; exact hb5))) (mkStepFn_valid (withBucket_of_gt hyp 12582912 (some 15728640) hb4 (fun t1 ht => by cases ht; exact hb5))) ok_l2_123_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · by_cases hb6 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
              · exact ⟨{ n0 := 14176482864912136207567120071221707687158986515944864902648689, n16 := 7678961349544704671700185547012580482068419081799558427398235, n24 := 1305496859423230948139527600196376133230202590891633472089304, n32 := 127869626077636863097260284431619342064340244754572878498239, n44 := 1678600825508412530598621314020822195570835173706538975944 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 15728640 (some 18874368) hb5 (fun t1 ht => by cases ht; exact hb6))) (mkStepFn_valid (withBucket_of_gt hyp 15728640 (some 18874368) hb5 (fun t1 ht => by cases ht; exact hb6))) ok_l2_123_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
              · by_cases hb7 : S ≤ (((s : Int) * 23068672 : Int) : ℝ) / (D24 : ℝ)
                · exact ⟨{ n0 := 16908472275177937613229653597974010626957110993644296728586305, n16 := 9510805307010955467777024340484539426341826091083144228981688, n24 := 1643493505400798821728590472898953359839190048840562331999991, n32 := 154193632659722870432199460129007974299246486682641174777239, n44 := 1644059710081980286042976622185971138896355486452973258167 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 18874368 (some 23068672) hb6 (fun t1 ht => by cases ht; exact hb7))) (mkStepFn_valid (withBucket_of_gt hyp 18874368 (some 23068672) hb6 (fun t1 ht => by cases ht; exact hb7))) ok_l2_123_b7 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                · by_cases hb8 : S ≤ (((s : Int) * 27262976 : Int) : ℝ) / (D24 : ℝ)
                  · exact ⟨{ n0 := 14022990354993751260325980257859740686260520590884352669100159, n16 := 6421993179313163068850900389570220001200077289786239097743704, n24 := 892999787099854802702304499159640203405166205655341073743888, n32 := 73543758903378211343733766991830441586583779621746617935286, n44 := 643303839516717152851857218390378747351425946630126212258 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 23068672 (some 27262976) hb7 (fun t1 ht => by cases ht; exact hb8))) (mkStepFn_valid (withBucket_of_gt hyp 23068672 (some 27262976) hb7 (fun t1 ht => by cases ht; exact hb8))) ok_l2_123_b8 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                  · by_cases hb9 : S ≤ (((s : Int) * 33554432 : Int) : ℝ) / (D24 : ℝ)
                    · exact ⟨{ n0 := 5900019068240690421523947876489509962617437257523667423609973, n16 := 2751939497652771143907211026590712242875831502687585678004097, n24 := 398006915908942019955346750639398720328153837893939490531870, n32 := 29917396280602551168050043699368992170000653876395125319823, n44 := 175565216011951393213455145209135397555575721324246256266 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 27262976 (some 33554432) hb8 (fun t1 ht => by cases ht; exact hb9))) (mkStepFn_valid (withBucket_of_gt hyp 27262976 (some 33554432) hb8 (fun t1 ht => by cases ht; exact hb9))) ok_l2_123_b9 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                    · by_cases hb10 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
                      · exact ⟨{ n0 := 10535197335768319767656066580466680380095636160807933372371596, n16 := 4230361678476897794830661421903113770787520789994123197879480, n24 := 427392414106081931878614304819539129543537390390237736897577, n32 := 22498900912690041892783932729164704101615331484099104853750, n44 := 54304875987085663641179621671410195058796222323401040797 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 33554432 (some 41943040) hb9 (fun t1 ht => by cases ht; exact hb10))) (mkStepFn_valid (withBucket_of_gt hyp 33554432 (some 41943040) hb9 (fun t1 ht => by cases ht; exact hb10))) ok_l2_123_b10 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                      · by_cases hb11 : S ≤ (((s : Int) * 52428800 : Int) : ℝ) / (D24 : ℝ)
                        · exact ⟨{ n0 := 27541122822056400281869282686989134738346733058711473803654457, n16 := 5730790290264267213705223391955272090228844594595506430731518, n24 := 245998687652362666277724348634237060340488237242889311291503, n32 := 3615184409893003235562772398370846218166423686681250839644, n44 := 2328004400462468862649622720608414909191493150135964224 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 41943040 (some 52428800) hb10 (fun t1 ht => by cases ht; exact hb11))) (mkStepFn_valid (withBucket_of_gt hyp 41943040 (some 52428800) hb10 (fun t1 ht => by cases ht; exact hb11))) ok_l2_123_b11 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                        · exact ⟨{ n0 := 4128651440750262768794213150709788357673839733676768760845, n16 := 789819119190664257577793558449615228363255655603705348711, n24 := 22591692949720125062524909922593998895428533116485574061, n32 := 173686322843290948152841510336745272760135807943588361, n44 := 5586655401525894507547959205443819914309957620629 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 52428800 none hb11 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 52428800 none hb11 (fun _ ht => by cases ht))) ok_l2_123_b12 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s124 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 124 96 28 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 124 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 124 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 124 18 z lgsR caps ∧
      w6EnumCyFn 124 caps.toFn + 7 * w6EnumCyFn 124 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 124 := by
  let s : Nat := 124
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 3145728 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 2970567875150166747075159940898699472716862686389110479952870, n16 := 1065384855072460896746082644791328806840583712645742610451831, n24 := 98817665397762380604590320482709844470572698166019864292768, n32 := 4808925829597047228041192883322873809238189874787979331572, n44 := 70548910467202260534181682577020288746608310329313109751 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 3145728) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 3145728) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_124_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 19525199868487353605081367204406531761126824138686267054290469, n16 := 12055413457454288237774496321267629450114293955926320637532142, n24 := 1810079613616357563151096958982108648090920354005278887934955, n32 := 82310349585442945238072863249540521848443475731488523842157, n44 := 846519180876352950303043477360188124551636287707040534653 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 3145728 (some 6291456) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 3145728 (some 6291456) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_124_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 36334350168597630586857101898648596445710846982718715266312881, n16 := 19882544686654277484347619335173668541271370396758562640117250, n24 := 3114070173614422986453191792727052936052398755595677327139073, n32 := 114776805307480074002791600763705595715727858661864365757441, n44 := 1090848308978443844473677121878508026871685648470139660665 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 6291456 (some 8388608) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 6291456 (some 8388608) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_124_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 33079878273308371561102198835315803216545376474283598523286186, n16 := 21405501145764095397644896330256605532691404882292854868775543, n24 := 3839051499399827636842271654219399818306654933673673024661093, n32 := 129839755707670565216798257701130545614858207715959550516323, n44 := 1832187889714198033795539654048205253373166243170402560000 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 8388608 (some 10485760) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 8388608 (some 10485760) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_124_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 42408674732675364367633216278953428072323269055352593648130006, n16 := 29300785711571960960207145944438363244920599757782429939828829, n24 := 5475272506764175807691817523295116312582713254305327301572938, n32 := 189121157237948375998073811493923610404666329756402557079952, n44 := 3269146412515862019911957813998824123715135653932706130079 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 10485760 (some 12582912) hb3 (fun t1 ht => by cases ht; exact hb4))) (mkStepFn_valid (withBucket_of_gt hyp 10485760 (some 12582912) hb3 (fun t1 ht => by cases ht; exact hb4))) ok_l2_124_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 35646600733525122631976922716536419455605050179148222114407409, n16 := 23879309904944757291087555329588201584238649613105922507807854, n24 := 4672087696005883677782452361708927746304725531893863524253467, n32 := 223965613901627580892802051968893190481721711997505911770911, n44 := 3846617131226929767723083820877390718380904776226777757799 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 12582912 (some 14680064) hb4 (fun t1 ht => by cases ht; exact hb5))) (mkStepFn_valid (withBucket_of_gt hyp 12582912 (some 14680064) hb4 (fun t1 ht => by cases ht; exact hb5))) ok_l2_124_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · by_cases hb6 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
              · exact ⟨{ n0 := 24835759446333091758723899701157808360434230979697814389010732, n16 := 14929358019438375203662065749821171722814880010890244717899537, n24 := 2917442419958840378737313850328492461761836863882340217815420, n32 := 200439108907211277974176466791949975665758602353597585885723, n44 := 3243055313929004799932813989514390181654710598997457540211 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 14680064 (some 16777216) hb5 (fun t1 ht => by cases ht; exact hb6))) (mkStepFn_valid (withBucket_of_gt hyp 14680064 (some 16777216) hb5 (fun t1 ht => by cases ht; exact hb6))) ok_l2_124_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
              · by_cases hb7 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
                · exact ⟨{ n0 := 13741040485553439601981060268607012135032435414821703156946070, n16 := 8083021110737037398798025309286843791402738060226375252604202, n24 := 1426579006869423577440272214065125278790253818183788042697229, n32 := 123527699617747126991491433337535764062861572523003743504905, n44 := 1990522090040971002014938558176839119793528858816247437343 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 16777216 (some 18874368) hb6 (fun t1 ht => by cases ht; exact hb7))) (mkStepFn_valid (withBucket_of_gt hyp 16777216 (some 18874368) hb6 (fun t1 ht => by cases ht; exact hb7))) ok_l2_124_b7 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                · by_cases hb8 : S ≤ (((s : Int) * 21495808 : Int) : ℝ) / (D24 : ℝ)
                  · exact ⟨{ n0 := 13543382187740491810908612390286413959620255836961630696273931, n16 := 7912334108503767199030811179947230007260288860669758982986482, n24 := 1434231684299594878846937673409041443201886240214391756575789, n32 := 124169766273492996907655502077404457632569149581596489522979, n44 := 1793995157860858169402872657405402072219333516009047901006 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 18874368 (some 21495808) hb7 (fun t1 ht => by cases ht; exact hb8))) (mkStepFn_valid (withBucket_of_gt hyp 18874368 (some 21495808) hb7 (fun t1 ht => by cases ht; exact hb8))) ok_l2_124_b8 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                  · by_cases hb9 : S ≤ (((s : Int) * 24641536 : Int) : ℝ) / (D24 : ℝ)
                    · exact ⟨{ n0 := 7388837794407431522221604486060705091729199960568449559812972, n16 := 4378013684531995777680401613312031163169288016733392207943861, n24 := 811572446632381409087319011374561022151205892105158913351914, n32 := 69397793991916121339798260407786801333021231759499552835329, n44 := 882832386301131912861304854994322404374704708708621658945 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 21495808 (some 24641536) hb8 (fun t1 ht => by cases ht; exact hb9))) (mkStepFn_valid (withBucket_of_gt hyp 21495808 (some 24641536) hb8 (fun t1 ht => by cases ht; exact hb9))) ok_l2_124_b9 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                    · by_cases hb10 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
                      · exact ⟨{ n0 := 15720947853362543838554116594895959934508634579756512801258439, n16 := 7956045029343545667856474832819158981966074001086044084182590, n24 := 1230575177864207663102136825938359311266354408194784381749718, n32 := 90122420389787664632351936762684967484346680946061114254873, n44 := 865911582153963826581496498679410353793101823646481504057 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 24641536 (some 28311552) hb9 (fun t1 ht => by cases ht; exact hb10))) (mkStepFn_valid (withBucket_of_gt hyp 24641536 (some 28311552) hb9 (fun t1 ht => by cases ht; exact hb10))) ok_l2_124_b10 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                      · by_cases hb11 : S ≤ (((s : Int) * 32505856 : Int) : ℝ) / (D24 : ℝ)
                        · exact ⟨{ n0 := 1832032014114922023980098726026821206186319229692568975403412, n16 := 956904951635480643144521975478717018375647318336748825414128, n24 := 151411329653614818081636262542238702717540186962234021343747, n32 := 11257917325258076601422945472569059995886691281082010913084, n44 := 92298080928196641469822097174721126948796970183399608605 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 28311552 (some 32505856) hb10 (fun t1 ht => by cases ht; exact hb11))) (mkStepFn_valid (withBucket_of_gt hyp 28311552 (some 32505856) hb10 (fun t1 ht => by cases ht; exact hb11))) ok_l2_124_b11 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                        · by_cases hb12 : S ≤ (((s : Int) * 37748736 : Int) : ℝ) / (D24 : ℝ)
                          · exact ⟨{ n0 := 22336085175345977807442883186425103140326016776343670659789493, n16 := 8612722554071132522903384229983648782988810080137560083512231, n24 := 996565847121594670650683561102308579110482121909168242232494, n32 := 45529946054335390258958861060060183769816932196984519436487, n44 := 181118127178300501923517988530731990940290243215565725448 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 32505856 (some 37748736) hb11 (fun t1 ht => by cases ht; exact hb12))) (mkStepFn_valid (withBucket_of_gt hyp 32505856 (some 37748736) hb11 (fun t1 ht => by cases ht; exact hb12))) ok_l2_124_b12 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                          · by_cases hb13 : S ≤ (((s : Int) * 45088768 : Int) : ℝ) / (D24 : ℝ)
                            · exact ⟨{ n0 := 841153481236854105138062562259839813308545144636926921213768, n16 := 317219418754839398377628714115189836413471327145336163658886, n24 := 29218299627051422389330200317027317800917308228656888356323, n32 := 1223971610766129513343262203553135716591962868113101863273, n44 := 3226811882235926525361895871334699074820897867127035233 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 37748736 (some 45088768) hb12 (fun t1 ht => by cases ht; exact hb13))) (mkStepFn_valid (withBucket_of_gt hyp 37748736 (some 45088768) hb12 (fun t1 ht => by cases ht; exact hb13))) ok_l2_124_b13 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                            · by_cases hb14 : S ≤ (((s : Int) * 54525952 : Int) : ℝ) / (D24 : ℝ)
                              · exact ⟨{ n0 := 1925307122694317761199035057873430558801043584403019877661703, n16 := 398995781133362618144853866608231541133414673985974898636137, n24 := 18525054430873250040686596833626417866883856360603741917761, n32 := 380832147050738259760894042941308895943990642008541759749, n44 := 266863852928865714294845198910717085077316749882178361 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 45088768 (some 54525952) hb13 (fun t1 ht => by cases ht; exact hb14))) (mkStepFn_valid (withBucket_of_gt hyp 45088768 (some 54525952) hb13 (fun t1 ht => by cases ht; exact hb14))) ok_l2_124_b14 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                              · exact ⟨{ n0 := 793343366793975521070684076035976942524977628454726022361, n16 := 154592191806253376409814258915476868899970443024877795062, n24 := 4806528981930306323777142562212762032007410181917536275, n32 := 37754097263225491585628612327083776132161822957508937, n44 := 1456757798113280068018782930691037029159040513746 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 54525952 none hb14 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 54525952 none hb14 (fun _ ht => by cases ht))) ok_l2_124_b15 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s125 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 125 96 29 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 125 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 125 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 125 18 z lgsR caps ∧
      w6EnumCyFn 125 caps.toFn + 7 * w6EnumCyFn 125 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 125 := by
  let s : Nat := 125
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 3145728 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 19972160050162677070838709649264015047594894679070989299135043, n16 := 7526620285875688517969502214687184556865595630713286829342768, n24 := 738197787099741334723166588429163668982643243733413424227398, n32 := 26616854859339332389265082556670022163912642962010065745902, n44 := 390584600123207860804620627741922284493321094273738768127 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket hyp 0 (some 3145728) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) (mkStepFn_valid (withBucket hyp 0 (some 3145728) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0))) ok_l2_125_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 5242880 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 76350033734624078686170505682599720169633313778030508527309614, n16 := 31882878380557665999379004952857422464942781408532159364726442, n24 := 3711134758343677242921146496369934066740561160736102226963245, n32 := 116943630608308040883750727936089282865023802383936268146771, n44 := 968795939252092553288082101963975212775944422941257662848 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 3145728 (some 5242880) hb0 (fun t1 ht => by cases ht; exact hb1))) (mkStepFn_valid (withBucket_of_gt hyp 3145728 (some 5242880) hb0 (fun t1 ht => by cases ht; exact hb1))) ok_l2_125_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 7340032 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 46294855945461704874215939521638139095109834685795484944141092, n16 := 29531732628079830074073302122893916238752934821709701593575330, n24 := 5006753944685576107023274377554784267526867163380242908419250, n32 := 191331917567508412940612400490860319173628183839651071687497, n44 := 1725054561390494760640939145757854984455137049845671015808 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 5242880 (some 7340032) hb1 (fun t1 ht => by cases ht; exact hb2))) (mkStepFn_valid (withBucket_of_gt hyp 5242880 (some 7340032) hb1 (fun t1 ht => by cases ht; exact hb2))) ok_l2_125_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 37166218447233726909227622346587827068715402114137428687573936, n16 := 20600657530777246574637562171641939547744825028790075850816892, n24 := 3488242373473604475141965817787627499269335129384794508050695, n32 := 122400311333858451583302717718979930239170972744399053656783, n44 := 961536522017233340392387367486328290972027629983502634524 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 7340032 (some 8388608) hb2 (fun t1 ht => by cases ht; exact hb3))) (mkStepFn_valid (withBucket_of_gt hyp 7340032 (some 8388608) hb2 (fun t1 ht => by cases ht; exact hb3))) ok_l2_125_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 9437184 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 67967087392699694595721450171031389942548337257910657884524681, n16 := 37780999320861080293390068114131030683844877184805984439168967, n24 := 6630912500064625778767645755939015039909169135469429552493304, n32 := 220955911609615417436244070005192383015020029122114010217008, n44 := 1812567530613036860131565173671053294509295730787496752829 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 8388608 (some 9437184) hb3 (fun t1 ht => by cases ht; exact hb4))) (mkStepFn_valid (withBucket_of_gt hyp 8388608 (some 9437184) hb3 (fun t1 ht => by cases ht; exact hb4))) ok_l2_125_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 35848540092382947568431317627232479257331199901315334272086506, n16 := 23935179313336506279218859652495131845891556506765802430465498, n24 := 4617103699808920880843972316582132879258249821648172601935216, n32 := 157483996348681845113983238657551941646540205977671534089968, n44 := 1757436788654405427294640319122102432284615826146044624938 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 9437184 (some 10485760) hb4 (fun t1 ht => by cases ht; exact hb5))) (mkStepFn_valid (withBucket_of_gt hyp 9437184 (some 10485760) hb4 (fun t1 ht => by cases ht; exact hb5))) ok_l2_125_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · by_cases hb6 : S ≤ (((s : Int) * 11534336 : Int) : ℝ) / (D24 : ℝ)
              · exact ⟨{ n0 := 47275306781059599561826570387306939581028209670672842009164027, n16 := 31324158553762222884744720819969111636642808172219246361794950, n24 := 6189097864286658427479237935599827831647739875593431747012533, n32 := 203800810324895995318865133578561671147682091868539598407643, n44 := 2581906235371144031750350960833622980230664096288538274961 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 10485760 (some 11534336) hb5 (fun t1 ht => by cases ht; exact hb6))) (mkStepFn_valid (withBucket_of_gt hyp 10485760 (some 11534336) hb5 (fun t1 ht => by cases ht; exact hb6))) ok_l2_125_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
              · by_cases hb7 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
                · exact ⟨{ n0 := 52586783718466339510583498663088717224922249576063597277714857, n16 := 35191668137164233484972528428645754698617879770365667497698766, n24 := 7097109646556361141708785518358218627612490843550698894971023, n32 := 226050275684058527564853796160352047740829922282752288465271, n44 := 3365817556020473021821466576107095743963483540678962419744 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 11534336 (some 12582912) hb6 (fun t1 ht => by cases ht; exact hb7))) (mkStepFn_valid (withBucket_of_gt hyp 11534336 (some 12582912) hb6 (fun t1 ht => by cases ht; exact hb7))) ok_l2_125_b7 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                · by_cases hb8 : S ≤ (((s : Int) * 13631488 : Int) : ℝ) / (D24 : ℝ)
                  · exact ⟨{ n0 := 51251765844131222845271680740166348783903028700136095762142710, n16 := 34536920400710503141680871331580740522596619796416431303093787, n24 := 7104996169921816152995382246059728124035666863843526347448802, n32 := 216522387112097488234761385561874500503784758777673780420537, n44 := 3925293298959636854173790799831472125193940206558763515139 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 12582912 (some 13631488) hb7 (fun t1 ht => by cases ht; exact hb8))) (mkStepFn_valid (withBucket_of_gt hyp 12582912 (some 13631488) hb7 (fun t1 ht => by cases ht; exact hb8))) ok_l2_125_b8 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                  · by_cases hb9 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
                    · exact ⟨{ n0 := 44001528206740920909828314323313475043521798580269594224942848, n16 := 29835438216606273184361835556858648039340215803804668971322255, n24 := 6293390445730964631438892085408794409463100481748157658809668, n32 := 198925151863255755718481555179636962236154009750260968252088, n44 := 4177450619821970200824685228062451718911178757869354451932 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 13631488 (some 14680064) hb8 (fun t1 ht => by cases ht; exact hb9))) (mkStepFn_valid (withBucket_of_gt hyp 13631488 (some 14680064) hb8 (fun t1 ht => by cases ht; exact hb9))) ok_l2_125_b9 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                    · by_cases hb10 : S ≤ (((s : Int) * 15728640 : Int) : ℝ) / (D24 : ℝ)
                      · exact ⟨{ n0 := 68929345782496181136489313586656068833107272778866190065862610, n16 := 41788022251466958364274808195613865914049481959069551326400911, n24 := 8451122113602457257777385911116122991458187071863271600344479, n32 := 269985881826203698083470160798953306348785619649180098938482, n44 := 5290789419918471060088769912634031571778791634940956218263 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 14680064 (some 15728640) hb9 (fun t1 ht => by cases ht; exact hb10))) (mkStepFn_valid (withBucket_of_gt hyp 14680064 (some 15728640) hb9 (fun t1 ht => by cases ht; exact hb10))) ok_l2_125_b10 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                      · by_cases hb11 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
                        · exact ⟨{ n0 := 32358474360663897389345375864512748868509297411145663373648940, n16 := 19641893876431287357440401324696069276012324306198675356586605, n24 := 4051007756117445909175837086149242961520463031341384773085042, n32 := 188115136125460952990872846391625385751072418975030649907997, n44 := 3675096664076444028369343683205928481544263971802107865260 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 15728640 (some 16777216) hb10 (fun t1 ht => by cases ht; exact hb11))) (mkStepFn_valid (withBucket_of_gt hyp 15728640 (some 16777216) hb10 (fun t1 ht => by cases ht; exact hb11))) ok_l2_125_b11 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                        · by_cases hb12 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
                          · exact ⟨{ n0 := 77597973516980047928850890245260631216647627330166116311214966, n16 := 52076773924378593443708132688158224662740826800303549504848031, n24 := 10257419569432483931150650252001529837029054972030103506748802, n32 := 752912982550592066428141049641804260101395629682351224539232, n44 := 12602487871952218697696542014079285716450604499337770691776 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 16777216 (some 18874368) hb11 (fun t1 ht => by cases ht; exact hb12))) (mkStepFn_valid (withBucket_of_gt hyp 16777216 (some 18874368) hb11 (fun t1 ht => by cases ht; exact hb12))) ok_l2_125_b12 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                          · by_cases hb13 : S ≤ (((s : Int) * 20971520 : Int) : ℝ) / (D24 : ℝ)
                            · exact ⟨{ n0 := 47336022023191504537824176588979128304615328411736439347522605, n16 := 28173678766093838099421396672090401476960143629371093754139145, n24 := 5339028046448924353289496213523153743236836985644566173403493, n32 := 395782687503946914768496662436570375890467978320718852224477, n44 := 6313121147145502993228343222553860317312064042072289006100 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 18874368 (some 20971520) hb12 (fun t1 ht => by cases ht; exact hb13))) (mkStepFn_valid (withBucket_of_gt hyp 18874368 (some 20971520) hb12 (fun t1 ht => by cases ht; exact hb13))) ok_l2_125_b13 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                            · by_cases hb14 : S ≤ (((s : Int) * 24117248 : Int) : ℝ) / (D24 : ℝ)
                              · exact ⟨{ n0 := 74024511037994889573932637654854019070480547709729747141884842, n16 := 43699275744565446788644636672086939139849296630693482786858932, n24 := 8520730597691444998585611679557339227780121247318991259176481, n32 := 607151531906959044099427560537050411565461528465202379260130, n44 := 8019059319612863726545684687321020382804176104638768844348 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 20971520 (some 24117248) hb13 (fun t1 ht => by cases ht; exact hb14))) (mkStepFn_valid (withBucket_of_gt hyp 20971520 (some 24117248) hb13 (fun t1 ht => by cases ht; exact hb14))) ok_l2_125_b14 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                              · by_cases hb15 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
                                · exact ⟨{ n0 := 40509190034597706218171077896373002628530067439058558180252281, n16 := 24141512824153917785907450536553228090294165186620199901491646, n24 := 4770566547428043102339249547444484376486522735144877414329618, n32 := 333866505085146381120298549610566385207585081273194987593122, n44 := 3391908077243001744454266340965109033664449535943767500754 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 24117248 (some 28311552) hb14 (fun t1 ht => by cases ht; exact hb15))) (mkStepFn_valid (withBucket_of_gt hyp 24117248 (some 28311552) hb14 (fun t1 ht => by cases ht; exact hb15))) ok_l2_125_b15 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                                · by_cases hb16 : S ≤ (((s : Int) * 33554432 : Int) : ℝ) / (D24 : ℝ)
                                  · exact ⟨{ n0 := 46581294686576336568821857527696835605545848866444049431787369, n16 := 22925266567991702743383427897613086837449464702404886999692049, n24 := 3877040650737394106422246450050135155183829336786333405580040, n32 := 221343312911833202702633412810176111087154121884169974722522, n44 := 1563663017747781178425187909073114559489201856820094407657 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 28311552 (some 33554432) hb15 (fun t1 ht => by cases ht; exact hb16))) (mkStepFn_valid (withBucket_of_gt hyp 28311552 (some 33554432) hb15 (fun t1 ht => by cases ht; exact hb16))) ok_l2_125_b16 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                                  · by_cases hb17 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
                                    · exact ⟨{ n0 := 4064187512107003402261295247802433077791835087254188799364149, n16 := 2085714004275976032056873697381882955943363096732350466294484, n24 := 352894602093966462216122501581504200019471085390943110581877, n32 := 18515477047494536707284566622843734661315731470256153453937, n44 := 77978441613310332487367472500950692019389135787661099937 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 33554432 (some 41943040) hb16 (fun t1 ht => by cases ht; exact hb17))) (mkStepFn_valid (withBucket_of_gt hyp 33554432 (some 41943040) hb16 (fun t1 ht => by cases ht; exact hb17))) ok_l2_125_b17 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                                    · by_cases hb18 : S ≤ (((s : Int) * 52428800 : Int) : ℝ) / (D24 : ℝ)
                                      · exact ⟨{ n0 := 130256769500442107172421605452267724979719253455917887235037, n16 := 51472903360372353839681410263078627119698312935211985663716, n24 := 5169612673819272433266728372298599178420696750448858796027, n32 := 181047028811544966138734410122726398160843194464389735445, n44 := 348184555422446731596782792530481183775826416388739203 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 41943040 (some 52428800) hb17 (fun t1 ht => by cases ht; exact hb18))) (mkStepFn_valid (withBucket_of_gt hyp 41943040 (some 52428800) hb17 (fun t1 ht => by cases ht; exact hb18))) ok_l2_125_b18 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                                      · exact ⟨{ n0 := 306975496413892569030505393945660227972802888107099986896100, n16 := 61115572237176021470218538368738644026928254586013606411402, n24 := 1690794159949727250117328629838422632033008224843336388642, n32 := 8002346802178822764125984866871835823847070319055759870, n44 := 302138736099449208711089817281248017326138434342329 }, dw5_of_box_sound rfl (mkDm2HkzPolyConstrs_valid (withBucket_of_gt hyp 52428800 none hb18 (fun _ ht => by cases ht))) (mkStepFn_valid (withBucket_of_gt hyp 52428800 none hb18 (fun _ ht => by cases ht))) ok_l2_125_b19 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

theorem w6_l1_log_bound {s : Nat} (h1 : 53 ≤ s) (h2 : s ≤ 96) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 52 (s - 52) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 74 then
    if hle : s ≤ 63 then
      if hle : s ≤ 57 then
        if hle : s ≤ 54 then
          if hle : s ≤ 53 then
            have hs : s = 53 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 1) hyp cert_l1_53_b0 ok_l1_53_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 54 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 2) hyp cert_l1_54_b0 ok_l1_54_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 55 then
            have hs : s = 55 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 3) hyp cert_l1_55_b0 ok_l1_55_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 56 then
              have hs : s = 56 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 4) hyp cert_l1_56_b0 ok_l1_56_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 57 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 5) hyp cert_l1_57_b0 ok_l1_57_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 60 then
          if hle : s ≤ 58 then
            have hs : s = 58 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 6) hyp cert_l1_58_b0 ok_l1_58_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 59 then
              have hs : s = 59 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 7) hyp cert_l1_59_b0 ok_l1_59_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 60 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 8) hyp cert_l1_60_b0 ok_l1_60_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 61 then
            have hs : s = 61 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 9) hyp cert_l1_61_b0 ok_l1_61_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 62 then
              have hs : s = 62 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 10) hyp cert_l1_62_b0 ok_l1_62_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 63 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 11) hyp cert_l1_63_b0 ok_l1_63_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 68 then
        if hle : s ≤ 65 then
          if hle : s ≤ 64 then
            have hs : s = 64 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 12) hyp cert_l1_64_b0 ok_l1_64_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 65 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 13) hyp cert_l1_65_b0 ok_l1_65_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 66 then
            have hs : s = 66 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 14) hyp cert_l1_66_b0 ok_l1_66_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 67 then
              have hs : s = 67 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 15) hyp cert_l1_67_b0 ok_l1_67_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 68 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 16) hyp cert_l1_68_b0 ok_l1_68_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 71 then
          if hle : s ≤ 69 then
            have hs : s = 69 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 17) hyp cert_l1_69_b0 ok_l1_69_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 70 then
              have hs : s = 70 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 18) hyp cert_l1_70_b0 ok_l1_70_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 71 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 19) hyp cert_l1_71_b0 ok_l1_71_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 72 then
            have hs : s = 72 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 20) hyp cert_l1_72_b0 ok_l1_72_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 73 then
              have hs : s = 73 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 21) hyp cert_l1_73_b0 ok_l1_73_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 74 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 22) hyp cert_l1_74_b0 ok_l1_74_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 85 then
      if hle : s ≤ 79 then
        if hle : s ≤ 76 then
          if hle : s ≤ 75 then
            have hs : s = 75 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 23) hyp cert_l1_75_b0 ok_l1_75_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 76 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 24) hyp cert_l1_76_b0 ok_l1_76_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 77 then
            have hs : s = 77 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 25) hyp cert_l1_77_b0 ok_l1_77_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 78 then
              have hs : s = 78 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 26) hyp cert_l1_78_b0 ok_l1_78_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 79 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 27) hyp cert_l1_79_b0 ok_l1_79_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 82 then
          if hle : s ≤ 80 then
            have hs : s = 80 := by omega
            subst hs
            exact log_bound_of_cert_ge (m_split := 28) hyp cert_l1_80_b0 ok_l1_80_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 81 then
              have hs : s = 81 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 29) hyp cert_l1_81_b0 ok_l1_81_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 82 := by omega
              subst hs
              exact log_bound_of_cert_ge (m_split := 30) hyp cert_l1_82_b0 ok_l1_82_b0 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 83 then
            have hs : s = 83 := by omega
            subst hs
            exact w6_l1_s83 hyp hlgsLo hlgsHi
          else
            if hle : s ≤ 84 then
              have hs : s = 84 := by omega
              subst hs
              exact w6_l1_s84 hyp hlgsLo hlgsHi
            else
              have hs : s = 85 := by omega
              subst hs
              exact w6_l1_s85 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 90 then
        if hle : s ≤ 87 then
          if hle : s ≤ 86 then
            have hs : s = 86 := by omega
            subst hs
            exact w6_l1_s86 hyp hlgsLo hlgsHi
          else
            have hs : s = 87 := by omega
            subst hs
            exact w6_l1_s87 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 88 then
            have hs : s = 88 := by omega
            subst hs
            exact w6_l1_s88 hyp hlgsLo hlgsHi
          else
            if hle : s ≤ 89 then
              have hs : s = 89 := by omega
              subst hs
              exact w6_l1_s89 hyp hlgsLo hlgsHi
            else
              have hs : s = 90 := by omega
              subst hs
              exact w6_l1_s90 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 93 then
          if hle : s ≤ 91 then
            have hs : s = 91 := by omega
            subst hs
            exact w6_l1_s91 hyp hlgsLo hlgsHi
          else
            if hle : s ≤ 92 then
              have hs : s = 92 := by omega
              subst hs
              exact w6_l1_s92 hyp hlgsLo hlgsHi
            else
              have hs : s = 93 := by omega
              subst hs
              exact w6_l1_s93 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 94 then
            have hs : s = 94 := by omega
            subst hs
            exact w6_l1_s94 hyp hlgsLo hlgsHi
          else
            if hle : s ≤ 95 then
              have hs : s = 95 := by omega
              subst hs
              exact w6_l1_s95 hyp hlgsLo hlgsHi
            else
              have hs : s = 96 := by omega
              subst hs
              exact w6_l1_s96 hyp hlgsLo hlgsHi

theorem w6_l2_dw5_bound {s : Nat} (h1 : 97 ≤ s) (h2 : s ≤ 125) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ w6L2Enum8Cap s := by
  if hle : s ≤ 110 then
    if hle : s ≤ 103 then
      if hle : s ≤ 99 then
        if hle : s ≤ 97 then
          have hs : s = 97 := by omega
          subst hs
          obtain ⟨c, hc, hlog⟩ := w6_l2_log_s97 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 97), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
        else
          if hle : s ≤ 98 then
            have hs : s = 98 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s98 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 98), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
          else
            have hs : s = 99 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s99 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 99), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
      else
        if hle : s ≤ 101 then
          if hle : s ≤ 100 then
            have hs : s = 100 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s100 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 100), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
          else
            have hs : s = 101 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s101 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 101), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
        else
          if hle : s ≤ 102 then
            have hs : s = 102 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s102 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 102), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
          else
            have hs : s = 103 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s103 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 103), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
    else
      if hle : s ≤ 106 then
        if hle : s ≤ 104 then
          have hs : s = 104 := by omega
          subst hs
          obtain ⟨c, hc, hlog⟩ := w6_l2_log_s104 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 104), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
        else
          if hle : s ≤ 105 then
            have hs : s = 105 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s105 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 105), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
          else
            have hs : s = 106 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s106 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 106), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
      else
        if hle : s ≤ 108 then
          if hle : s ≤ 107 then
            have hs : s = 107 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s107 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 107), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
          else
            have hs : s = 108 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s108 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 108), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
        else
          if hle : s ≤ 109 then
            have hs : s = 109 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s109 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 109), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
          else
            have hs : s = 110 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s110 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 110), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
  else
    if hle : s ≤ 117 then
      if hle : s ≤ 113 then
        if hle : s ≤ 111 then
          have hs : s = 111 := by omega
          subst hs
          obtain ⟨c, hc, hlog⟩ := w6_l2_log_s111 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 111), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
        else
          if hle : s ≤ 112 then
            have hs : s = 112 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s112 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 112), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
          else
            have hs : s = 113 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s113 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 113), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
      else
        if hle : s ≤ 115 then
          if hle : s ≤ 114 then
            have hs : s = 114 := by omega
            subst hs
            obtain ⟨c, hc, hlog⟩ := w6_l2_log_s114 hyp hlgsLo hlgsHi; exact ⟨DW5Caps.unif (l2LowNodeCap 114), dw5_of_uniform (by omega) hc hlog (exp_l2LowBound_le (by decide) (by decide)), cy_l2Low_le (by decide) (by decide)⟩
          else
            have hs : s = 115 := by omega
            subst hs
            exact w6_l2_dw5_s115 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 116 then
            have hs : s = 116 := by omega
            subst hs
            exact w6_l2_dw5_s116 hyp hlgsLo hlgsHi
          else
            have hs : s = 117 := by omega
            subst hs
            exact w6_l2_dw5_s117 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 121 then
        if hle : s ≤ 119 then
          if hle : s ≤ 118 then
            have hs : s = 118 := by omega
            subst hs
            exact w6_l2_dw5_s118 hyp hlgsLo hlgsHi
          else
            have hs : s = 119 := by omega
            subst hs
            exact w6_l2_dw5_s119 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 120 then
            have hs : s = 120 := by omega
            subst hs
            exact w6_l2_dw5_s120 hyp hlgsLo hlgsHi
          else
            have hs : s = 121 := by omega
            subst hs
            exact w6_l2_dw5_s121 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 123 then
          if hle : s ≤ 122 then
            have hs : s = 122 := by omega
            subst hs
            exact w6_l2_dw5_s122 hyp hlgsLo hlgsHi
          else
            have hs : s = 123 := by omega
            subst hs
            exact w6_l2_dw5_s123 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 124 then
            have hs : s = 124 := by omega
            subst hs
            exact w6_l2_dw5_s124 hyp hlgsLo hlgsHi
          else
            have hs : s = 125 := by omega
            subst hs
            exact w6_l2_dw5_s125 hyp hlgsLo hlgsHi

#print axioms w6_l0_log_bound
#print axioms w6_l1_log_bound
#print axioms w6_l2_dw5_bound
#print axioms exp_l0Bound_le
#print axioms exp_l1Bound_le
#print axioms exp_topInnerBound_le
#print axioms w6TopInner_le_cap

end HermiteSVP.W6.CertsBase
