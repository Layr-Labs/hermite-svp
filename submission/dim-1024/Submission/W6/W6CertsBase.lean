import Submission.W6.W6MathBase
import Submission.W6.W6AnBoxSparse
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

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.W6.CertsBase

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.SparseObj HermiteSVP.W6.AnBoxSparse
open HermiteSVP.W6.W6FarkasDataL0 HermiteSVP.W6.W6FarkasDataL1a HermiteSVP.W6.W6FarkasDataL1b
open HermiteSVP.W6.W6FarkasDataL2a HermiteSVP.W6.W6FarkasDataL2b HermiteSVP.W6.W6FarkasDataL2c HermiteSVP.W6.W6FarkasDataL2d
open HermiteSVP.W6.W6FarkasDataL2_124a HermiteSVP.W6.W6FarkasDataL2_124b
open HermiteSVP.W6.W6FarkasDataL2_125a HermiteSVP.W6.W6FarkasDataL2_125b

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

private theorem sum_ico_theta_le_ico {s j1 j2 c : Nat} (hj : j1 ≤ j2) (hc : 0 < c) {z : Nat → ℝ} {lgsR : ℝ} :
    ∑ u ∈ Finset.Ico j2 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      ∑ u ∈ Finset.Ico j1 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) := by
  have hsub : Finset.Ico j2 s ⊆ Finset.Ico j1 s := fun u hu => by
    have h := Finset.mem_Ico.mp hu
    exact Finset.mem_Ico.mpr ⟨by omega, h.2⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
    Real.log_nonneg (MathBase.theta3_ge_one (mul_pos (Nat.cast_pos.mpr hc) (Real.exp_pos _)))

private theorem dw5_mono_j {s cMin j1 j2 cap : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hcMin_pos : 0 < cMin) (hj : j1 ≤ j2)
    (h : ∃ c : Nat, ∃ b : ℝ, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico j1 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧
      Real.exp b ≤ (cap : ℝ)) :
    ∃ c : Nat, ∃ b : ℝ, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico j2 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧
      Real.exp b ≤ (cap : ℝ) := by
  obtain ⟨c, b, hc, hl, he⟩ := h
  exact ⟨c, b, hc, (add_le_add le_rfl (sum_ico_theta_le_ico hj (by omega))).trans hl, he⟩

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

def checkDW3Meta (s cMin : Nat) (o0 o16 o32 : W6ObjCert) (n0 n16 n32 : Nat) : Bool :=
  checkDW5ObjMeta s cMin o0 n0 &&
  checkDW5ObjMeta s cMin o16 n16 &&
  checkDW5ObjMeta s cMin o32 n32

def checkDW2Meta (s cMin : Nat) (o0 o24 : W6ObjCert) (n0 n24 : Nat) : Bool :=
  checkDW5ObjMeta s cMin o0 n0 &&
  checkDW5ObjMeta s cMin o24 n24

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

theorem dw5_of_box3_sound {s cMin n0 n16 n32 : Nat}
    {constrs : Array PolyConstraint} {stepFn : Nat → Nat}
    {box : W6BoxCert} {o0 o16 o32 : W6ObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hcMin_pos : 0 < cMin)
    (hs_box : box.s = s)
    (hvalid : PolyConstrsValid s constrs z)
    (hstep : ∀ i < s - 1, z i - z (i + 1) ≤ (stepFn i : ℝ) / (D24 : ℝ))
    (hchk : checkW6BoxWithObjs constrs stepFn box [(0, o0), (16, o16), (32, o32)] = true)
    (hmeta : checkDW3Meta s cMin o0 o16 o32 n0 n16 n32 = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR { n0 := n0, n16 := n16, n24 := n16, n32 := n32, n44 := n32 } := by
  unfold checkDW3Meta at hmeta
  simp only [Bool.and_eq_true] at hmeta
  obtain ⟨⟨m0, m16⟩, m32⟩ := hmeta
  have h0  := dw5_one_obj_sound (jStart := 0) hs_box hvalid hstep hchk (by simp) m0 hlgsLo hlgsHi
  have h16 := dw5_one_obj_sound (jStart := 16) hs_box hvalid hstep hchk (by simp) m16 hlgsLo hlgsHi
  have h32 := dw5_one_obj_sound (jStart := 32) hs_box hvalid hstep hchk (by simp) m32 hlgsLo hlgsHi
  exact ⟨h0, h16, dw5_mono_j hcMin_pos (by omega) h16, h32, dw5_mono_j hcMin_pos (by omega) h32⟩

theorem dw5_of_box2_sound {s cMin n0 n24 : Nat}
    {constrs : Array PolyConstraint} {stepFn : Nat → Nat}
    {box : W6BoxCert} {o0 o24 : W6ObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hcMin_pos : 0 < cMin)
    (hs_box : box.s = s)
    (hvalid : PolyConstrsValid s constrs z)
    (hstep : ∀ i < s - 1, z i - z (i + 1) ≤ (stepFn i : ℝ) / (D24 : ℝ))
    (hchk : checkW6BoxWithObjs constrs stepFn box [(0, o0), (24, o24)] = true)
    (hmeta : checkDW2Meta s cMin o0 o24 n0 n24 = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR { n0 := n0, n16 := n0, n24 := n24, n32 := n24, n44 := n24 } := by
  unfold checkDW2Meta at hmeta
  simp only [Bool.and_eq_true] at hmeta
  obtain ⟨m0, m24⟩ := hmeta
  have h0  := dw5_one_obj_sound (jStart := 0) hs_box hvalid hstep hchk (by simp) m0 hlgsLo hlgsHi
  have h24 := dw5_one_obj_sound (jStart := 24) hs_box hvalid hstep hchk (by simp) m24 hlgsLo hlgsHi
  exact ⟨h0, dw5_mono_j hcMin_pos (by omega) h0, h24, dw5_mono_j hcMin_pos (by omega) h24, dw5_mono_j hcMin_pos (by omega) h24⟩

theorem dw5_of_box1_sound {s cMin n0 : Nat}
    {constrs : Array PolyConstraint} {stepFn : Nat → Nat}
    {box : W6BoxCert} {o0 : W6ObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hcMin_pos : 0 < cMin)
    (hs_box : box.s = s)
    (hvalid : PolyConstrsValid s constrs z)
    (hstep : ∀ i < s - 1, z i - z (i + 1) ≤ (stepFn i : ℝ) / (D24 : ℝ))
    (hchk : checkW6BoxWithObjs constrs stepFn box [(0, o0)] = true)
    (hmeta : checkDW5ObjMeta s cMin o0 n0 = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR (DW5Caps.unif n0) := by
  have h0 := dw5_one_obj_sound (jStart := 0) hs_box hvalid hstep hchk (by simp) hmeta hlgsLo hlgsHi
  exact ⟨h0, dw5_mono_j hcMin_pos (by omega) h0, dw5_mono_j hcMin_pos (by omega) h0,
         dw5_mono_j hcMin_pos (by omega) h0, dw5_mono_j hcMin_pos (by omega) h0⟩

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


/-! ### Shared-Base `overrideBucket` Soundness Wrappers (`dw5_of_over*_sound`, `log_bound_of_over_ge`) -/

private theorem dw5_one_over_sound {s b_prev m_split cMin jStart cap : Nat}
    {t0Q24 : Int} {t1Opt : Option Int}
    {box : W6BoxCert} {objs : List (Nat × W6ObjCert)} {obj : W6ObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hs_box : box.s = s)
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt 25 z)
    (hchk : checkW6BoxOver (mkDm2HkzBasePair s b_prev m_split).1 (mkDm2HkzBasePair s b_prev m_split).2
              (mkStepFn b_prev m_split) s t0Q24 t1Opt box objs = true)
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
  have hmain := checkW6BoxOver_sound hs_box (bucketConstrs_valid_of_hyp hyp) (mkStepFn_valid hyp) hchk hmem hlo' hhi'
  have hexp_n := (expMulCheckNat_sound hexp_ok).2.2
  have hb_eq : ((obj.boundQ24.toNat : Nat) : ℝ) = (obj.boundQ24 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
  have hexp' : Real.exp ((obj.boundQ24 : ℝ) / (D24 : ℝ)) ≤ (cap : ℝ) := by rw [← hb_eq]; simpa using hexp_n
  exact ⟨obj.cInt, (obj.boundQ24 : ℝ) / (D24 : ℝ), Nat.le_of_ble_eq_true hc_ble, hmain, hexp'⟩

theorem dw5_of_over_sound {s b_prev m_split cMin : Nat} {t0Q24 : Int} {t1Opt : Option Int}
    {box : W6BoxCert} {o0 o16 o24 o32 o44 : W6ObjCert} {caps : DW5Caps}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hs_box : box.s = s)
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt 25 z)
    (hchk : checkW6BoxOver (mkDm2HkzBasePair s b_prev m_split).1 (mkDm2HkzBasePair s b_prev m_split).2
              (mkStepFn b_prev m_split) s t0Q24 t1Opt box [(0, o0), (16, o16), (24, o24), (32, o32), (44, o44)] = true)
    (hmeta : checkDW5Meta s cMin o0 o16 o24 o32 o44 caps = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR caps := by
  unfold checkDW5Meta at hmeta; simp only [Bool.and_eq_true] at hmeta
  obtain ⟨⟨⟨⟨m0, m16⟩, m24⟩, m32⟩, m44⟩ := hmeta
  exact ⟨dw5_one_over_sound hs_box hyp hchk (by simp) m0 hlgsLo hlgsHi,
         dw5_one_over_sound hs_box hyp hchk (by simp) m16 hlgsLo hlgsHi,
         dw5_one_over_sound hs_box hyp hchk (by simp) m24 hlgsLo hlgsHi,
         dw5_one_over_sound hs_box hyp hchk (by simp) m32 hlgsLo hlgsHi,
         dw5_one_over_sound hs_box hyp hchk (by simp) m44 hlgsLo hlgsHi⟩

theorem dw5_of_over3_sound {s b_prev m_split cMin n0 n16 n32 : Nat} {t0Q24 : Int} {t1Opt : Option Int}
    {box : W6BoxCert} {o0 o16 o32 : W6ObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hcMin_pos : 0 < cMin) (hs_box : box.s = s)
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt 25 z)
    (hchk : checkW6BoxOver (mkDm2HkzBasePair s b_prev m_split).1 (mkDm2HkzBasePair s b_prev m_split).2
              (mkStepFn b_prev m_split) s t0Q24 t1Opt box [(0, o0), (16, o16), (32, o32)] = true)
    (hmeta : checkDW3Meta s cMin o0 o16 o32 n0 n16 n32 = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR { n0 := n0, n16 := n16, n24 := n16, n32 := n32, n44 := n32 } := by
  unfold checkDW3Meta at hmeta; simp only [Bool.and_eq_true] at hmeta
  obtain ⟨⟨m0, m16⟩, m32⟩ := hmeta
  have h0  := dw5_one_over_sound (jStart := 0) hs_box hyp hchk (by simp) m0 hlgsLo hlgsHi
  have h16 := dw5_one_over_sound (jStart := 16) hs_box hyp hchk (by simp) m16 hlgsLo hlgsHi
  have h32 := dw5_one_over_sound (jStart := 32) hs_box hyp hchk (by simp) m32 hlgsLo hlgsHi
  exact ⟨h0, h16, dw5_mono_j hcMin_pos (by omega) h16, h32, dw5_mono_j hcMin_pos (by omega) h32⟩

theorem dw5_of_over2_sound {s b_prev m_split cMin n0 n24 : Nat} {t0Q24 : Int} {t1Opt : Option Int}
    {box : W6BoxCert} {o0 o24 : W6ObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hcMin_pos : 0 < cMin) (hs_box : box.s = s)
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt 25 z)
    (hchk : checkW6BoxOver (mkDm2HkzBasePair s b_prev m_split).1 (mkDm2HkzBasePair s b_prev m_split).2
              (mkStepFn b_prev m_split) s t0Q24 t1Opt box [(0, o0), (24, o24)] = true)
    (hmeta : checkDW2Meta s cMin o0 o24 n0 n24 = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR { n0 := n0, n16 := n0, n24 := n24, n32 := n24, n44 := n24 } := by
  unfold checkDW2Meta at hmeta; simp only [Bool.and_eq_true] at hmeta
  obtain ⟨m0, m24⟩ := hmeta
  have h0  := dw5_one_over_sound (jStart := 0) hs_box hyp hchk (by simp) m0 hlgsLo hlgsHi
  have h24 := dw5_one_over_sound (jStart := 24) hs_box hyp hchk (by simp) m24 hlgsLo hlgsHi
  exact ⟨h0, dw5_mono_j hcMin_pos (by omega) h0, h24, dw5_mono_j hcMin_pos (by omega) h24, dw5_mono_j hcMin_pos (by omega) h24⟩

theorem dw5_of_over1_sound {s b_prev m_split cMin n0 : Nat} {t0Q24 : Int} {t1Opt : Option Int}
    {box : W6BoxCert} {o0 : W6ObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hcMin_pos : 0 < cMin) (hs_box : box.s = s)
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt 25 z)
    (hchk : checkW6BoxOver (mkDm2HkzBasePair s b_prev m_split).1 (mkDm2HkzBasePair s b_prev m_split).2
              (mkStepFn b_prev m_split) s t0Q24 t1Opt box [(0, o0)] = true)
    (hmeta : checkDW5ObjMeta s cMin o0 n0 = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR (DW5Caps.unif n0) := by
  have h0 := dw5_one_over_sound (jStart := 0) hs_box hyp hchk (by simp) hmeta hlgsLo hlgsHi
  exact ⟨h0, dw5_mono_j hcMin_pos (by omega) h0, dw5_mono_j hcMin_pos (by omega) h0,
         dw5_mono_j hcMin_pos (by omega) h0, dw5_mono_j hcMin_pos (by omega) h0⟩

theorem log_bound_of_over_ge {s b_prev m_split cMin : Nat}
    {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt 25 z)
    (cert : W6FastCert)
    (hchk : checkW6FastOver (mkDm2HkzBasePair s b_prev m_split).1 (mkDm2HkzBasePair s b_prev m_split).2
              (mkStepFn b_prev m_split) s t0Q24 t1Opt cert = true)
    (hs : cert.s = s) (hc_ge : cMin ≤ cert.cInt)
    (hlo_eq : cert.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT)
    (hhi_eq : cert.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    {boundQ24 : Nat} (hb : cert.boundQ24 ≤ boundQ24) :
    ∃ c : Nat, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  have hlo' : (cert.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; simpa using hlgsLo
  have hhi' : lgsR ≤ (cert.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; simpa using hlgsHi
  have hmain := checkW6FastOver_sound hs (bucketConstrs_valid_of_hyp hyp) (mkStepFn_valid hyp) hlo' hhi' hchk
  have hdiv : (cert.boundQ24 : ℝ) / (D24 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb) (by unfold D24; positivity)
  exact ⟨cert.cInt, hc_ge, hmain.trans hdiv⟩


/-! ### Analytic-Box + Sparse-Objective Soundness Wrappers (`dw5_of_anbox*_sound`, `log_bound_of_anbox_ge`) -/

def checkSparseObjMeta (s cMin : Nat) (o : SparseObjCert) (cap : Nat) : Bool :=
  let lo : Int := (lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat)
  let hi : Int := (lnGbCENat160 s + EPS_TOP_NAT : Nat)
  Nat.ble cMin o.cInt &&
  decide (o.lgsRLoQ24 = lo) &&
  decide (o.lgsRHiQ24 = hi) &&
  decide (0 ≤ o.boundQ24) &&
  expMulCheckNat 1 o.boundQ24.toNat D24 cap 1

def checkSparse5Meta (s cMin : Nat) (o0 o16 o24 o32 o44 : SparseObjCert) (caps : DW5Caps) : Bool :=
  checkSparseObjMeta s cMin o0 caps.n0 &&
  checkSparseObjMeta s cMin o16 caps.n16 &&
  checkSparseObjMeta s cMin o24 caps.n24 &&
  checkSparseObjMeta s cMin o32 caps.n32 &&
  checkSparseObjMeta s cMin o44 caps.n44

def checkSparse3Meta (s cMin : Nat) (o0 o16 o32 : SparseObjCert) (n0 n16 n32 : Nat) : Bool :=
  checkSparseObjMeta s cMin o0 n0 &&
  checkSparseObjMeta s cMin o16 n16 &&
  checkSparseObjMeta s cMin o32 n32

def checkSparse2Meta (s cMin : Nat) (o0 o24 : SparseObjCert) (n0 n24 : Nat) : Bool :=
  checkSparseObjMeta s cMin o0 n0 &&
  checkSparseObjMeta s cMin o24 n24

private theorem dw5_one_anbox_sound {s b_prev k uVal cMin jStart cap : Nat}
    {t0Q24 : Int} {t1Opt : Option Int}
    {objs : List (Nat × SparseObjCert)} {obj : SparseObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hbne : b_prev ≠ 2) (hk : k ≤ 25)
    (hyp : W6BlockHyp s b_prev (s - b_prev) false t0Q24 t1Opt 25 z)
    (hok : AnBoxSparseOk s b_prev k uVal t0Q24 t1Opt objs)
    (hmem : (jStart, obj) ∈ objs)
    (hmeta : checkSparseObjMeta s cMin obj cap = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, ∃ b : ℝ, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧
      Real.exp b ≤ (cap : ℝ) := by
  unfold checkSparseObjMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨⟨hc_ble, hlo_eq⟩, hhi_eq⟩, hnn⟩, hexp_ok⟩ := hmeta
  have hlo' : (obj.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; simpa using hlgsLo
  have hhi' : lgsR ≤ (obj.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; simpa using hlgsHi
  have hmain := checkAnBoxSparse_sound hbne hk hyp hok hmem hlo' hhi'
  have hexp_n := (expMulCheckNat_sound hexp_ok).2.2
  have hb_eq : ((obj.boundQ24.toNat : Nat) : ℝ) = (obj.boundQ24 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
  have hexp' : Real.exp ((obj.boundQ24 : ℝ) / (D24 : ℝ)) ≤ (cap : ℝ) := by rw [← hb_eq]; simpa using hexp_n
  exact ⟨obj.cInt, (obj.boundQ24 : ℝ) / (D24 : ℝ), Nat.le_of_ble_eq_true hc_ble, hmain, hexp'⟩

theorem dw5_of_anbox_sound {s b_prev k uVal cMin : Nat} {t0Q24 : Int} {t1Opt : Option Int}
    {o0 o16 o24 o32 o44 : SparseObjCert} {caps : DW5Caps}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hbne : b_prev ≠ 2) (hk : k ≤ 25)
    (hyp : W6BlockHyp s b_prev (s - b_prev) false t0Q24 t1Opt 25 z)
    (hok : AnBoxSparseOk s b_prev k uVal t0Q24 t1Opt [(0, o0), (16, o16), (24, o24), (32, o32), (44, o44)])
    (hmeta : checkSparse5Meta s cMin o0 o16 o24 o32 o44 caps = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR caps := by
  unfold checkSparse5Meta at hmeta; simp only [Bool.and_eq_true] at hmeta
  obtain ⟨⟨⟨⟨m0, m16⟩, m24⟩, m32⟩, m44⟩ := hmeta
  exact ⟨dw5_one_anbox_sound hbne hk hyp hok (by simp) m0 hlgsLo hlgsHi,
         dw5_one_anbox_sound hbne hk hyp hok (by simp) m16 hlgsLo hlgsHi,
         dw5_one_anbox_sound hbne hk hyp hok (by simp) m24 hlgsLo hlgsHi,
         dw5_one_anbox_sound hbne hk hyp hok (by simp) m32 hlgsLo hlgsHi,
         dw5_one_anbox_sound hbne hk hyp hok (by simp) m44 hlgsLo hlgsHi⟩

theorem dw5_of_anbox3_sound {s b_prev k uVal cMin n0 n16 n32 : Nat} {t0Q24 : Int} {t1Opt : Option Int}
    {o0 o16 o32 : SparseObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hcMin_pos : 0 < cMin) (hbne : b_prev ≠ 2) (hk : k ≤ 25)
    (hyp : W6BlockHyp s b_prev (s - b_prev) false t0Q24 t1Opt 25 z)
    (hok : AnBoxSparseOk s b_prev k uVal t0Q24 t1Opt [(0, o0), (16, o16), (32, o32)])
    (hmeta : checkSparse3Meta s cMin o0 o16 o32 n0 n16 n32 = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR { n0 := n0, n16 := n16, n24 := n16, n32 := n32, n44 := n32 } := by
  unfold checkSparse3Meta at hmeta; simp only [Bool.and_eq_true] at hmeta
  obtain ⟨⟨m0, m16⟩, m32⟩ := hmeta
  have h0  := dw5_one_anbox_sound (jStart := 0) hbne hk hyp hok (by simp) m0 hlgsLo hlgsHi
  have h16 := dw5_one_anbox_sound (jStart := 16) hbne hk hyp hok (by simp) m16 hlgsLo hlgsHi
  have h32 := dw5_one_anbox_sound (jStart := 32) hbne hk hyp hok (by simp) m32 hlgsLo hlgsHi
  exact ⟨h0, h16, dw5_mono_j hcMin_pos (by omega) h16, h32, dw5_mono_j hcMin_pos (by omega) h32⟩

theorem dw5_of_anbox2_sound {s b_prev k uVal cMin n0 n24 : Nat} {t0Q24 : Int} {t1Opt : Option Int}
    {o0 o24 : SparseObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hcMin_pos : 0 < cMin) (hbne : b_prev ≠ 2) (hk : k ≤ 25)
    (hyp : W6BlockHyp s b_prev (s - b_prev) false t0Q24 t1Opt 25 z)
    (hok : AnBoxSparseOk s b_prev k uVal t0Q24 t1Opt [(0, o0), (24, o24)])
    (hmeta : checkSparse2Meta s cMin o0 o24 n0 n24 = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR { n0 := n0, n16 := n0, n24 := n24, n32 := n24, n44 := n24 } := by
  unfold checkSparse2Meta at hmeta; simp only [Bool.and_eq_true] at hmeta
  obtain ⟨m0, m24⟩ := hmeta
  have h0  := dw5_one_anbox_sound (jStart := 0) hbne hk hyp hok (by simp) m0 hlgsLo hlgsHi
  have h24 := dw5_one_anbox_sound (jStart := 24) hbne hk hyp hok (by simp) m24 hlgsLo hlgsHi
  exact ⟨h0, dw5_mono_j hcMin_pos (by omega) h0, h24, dw5_mono_j hcMin_pos (by omega) h24, dw5_mono_j hcMin_pos (by omega) h24⟩

theorem dw5_of_anbox1_sound {s b_prev k uVal cMin n0 : Nat} {t0Q24 : Int} {t1Opt : Option Int}
    {o0 : SparseObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hcMin_pos : 0 < cMin) (hbne : b_prev ≠ 2) (hk : k ≤ 25)
    (hyp : W6BlockHyp s b_prev (s - b_prev) false t0Q24 t1Opt 25 z)
    (hok : AnBoxSparseOk s b_prev k uVal t0Q24 t1Opt [(0, o0)])
    (hmeta : checkSparseObjMeta s cMin o0 n0 = true)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    DW5LogBoundsCap s cMin z lgsR (DW5Caps.unif n0) := by
  have h0 := dw5_one_anbox_sound (jStart := 0) hbne hk hyp hok (by simp) hmeta hlgsLo hlgsHi
  exact ⟨h0, dw5_mono_j hcMin_pos (by omega) h0, dw5_mono_j hcMin_pos (by omega) h0,
         dw5_mono_j hcMin_pos (by omega) h0, dw5_mono_j hcMin_pos (by omega) h0⟩

theorem log_bound_of_anbox_ge {s b_prev m_split k uVal cMin : Nat}
    {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hbne : b_prev ≠ 2) (hk : k ≤ 25) (hm : m_split = s - b_prev)
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt 25 z)
    (cert : SparseObjCert)
    (hok : AnBoxSparseOk s b_prev k uVal t0Q24 t1Opt [(0, cert)])
    (hc_ge : cMin ≤ cert.cInt)
    (hlo_eq : cert.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT)
    (hhi_eq : cert.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    {boundQ24 : Nat} (hb : cert.boundQ24 ≤ boundQ24) :
    ∃ c : Nat, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  subst hm
  have hlo' : (cert.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; simpa using hlgsLo
  have hhi' : lgsR ≤ (cert.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; simpa using hlgsHi
  have hmain := checkAnBoxSparse_sound (jStart := 0) hbne hk hyp hok (by simp) hlo' hhi'
  rw [Nat.Ico_zero_eq_range] at hmain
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

def l0BoundQ24Arr : Array Nat := #[
  69985777, 73343319, 78437786, 85376292, 94153230, 104720824, 117021452, 131007219, 146638797, 163868124, 182691978, 203077359, 223909105, 246126988, 269867483, 295117359, 321265964, 348477004, 377884177, 407276223, 438136728, 471765971, 504846427, 539371614, 576065939, 613621476, 651554124, 691656889, 733310717, 775619919, 818749594, 864022378, 910693966, 958785333, 1006393504, 1056698389, 1108418545, 1160547237, 1214474487, 1270089687, 1326611068, 1383397887, 1442299127, 1502928538, 1564724637, 1469278284, 1524048058, 1581218299, 1575979566, 1595726937, 1618911112
]
def l0BoundQ24 (s : Nat) : Nat := l0BoundQ24Arr.getD (s - 2) 0
def W6_L0_NODE_CAP : Nat := 807388388734943479090449349561094514784867

def l1BoundQ24Arr : Array Nat := #[
  943344118, 970955214, 1000837747, 1031867703, 1064349926, 1097706563, 1131568634, 1165987387, 1200996859, 1236618403, 1272453837, 1308673010, 1344631993, 1381568391, 1418660924, 1456539589, 1493405261, 1529831653, 1566608719, 1603550565, 1640704370, 1677802983, 1714887901, 1752075929, 1789330925, 1826637351, 1864111310, 1901752023, 1938398130, 1910406892, 1947716755, 1967054952, 1950382147, 1944273183, 1951593230, 1942426109, 1946923354, 1974350027, 1962743114, 1973282535, 1968499761, 1963950667, 1967144401, 1971902408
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
  40610320777710865161947681909120739979331085156417278596410769300,
  53867961278127999337851728926500107413967276054154391640309820250,
  232823877871519833453818457147125427892121489658031558025297619800,
  160371985301084876434660231211261030279518830210037281618185724400,
  322191623358587712152900586618450345623436171998601761200704539850,
  545403003190194335517760377562657353443078115561130908587115989750,
  432878330586334994528699917002593619514409950899597435634689559000,
  789228753434049860426033239688937852358578964899951294742782304000,
  1468972929849077495807916146852968355067456062735474468677733243550,
  2760287029595898385813610019766038211511510006009342572649212395750,
  5075217302125858546016344205860367871331265671960095231450148222500
]
def w6L2Enum8Cap (s : Nat) : Nat := w6L2Enum8CapArr.getD (s - 97) 0

private def checkL0ExpCaps : Bool :=
  (List.range' 2 51).all fun s => expMulCheckNat 1 (l0BoundQ24 s) D24 W6_L0_NODE_CAP 1
private theorem checkL0ExpCaps_true : checkL0ExpCaps = true := by decide

theorem exp_l0Bound_le {s : Nat} (h1 : 2 ≤ s) (h2 : s ≤ 52) :
    Real.exp ((l0BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (W6_L0_NODE_CAP : ℝ) := by
  have hmem : s ∈ List.range' 2 51 := by rw [List.mem_range']; exact ⟨s - 2, by omega, by omega⟩
  simpa using (expMulCheckNat_sound (List.all_eq_true.mp checkL0ExpCaps_true s hmem)).2.2

private def checkL1ExpCaps : Bool :=
  (List.range' 53 44).all fun s => expMulCheckNat 1 (l1BoundQ24 s) D24 W6_L1_NODE_CAP 1
private theorem checkL1ExpCaps_true : checkL1ExpCaps = true := by decide

theorem exp_l1Bound_le {s : Nat} (h1 : 53 ≤ s) (h2 : s ≤ 96) :
    Real.exp ((l1BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (W6_L1_NODE_CAP : ℝ) := by
  have hmem : s ∈ List.range' 53 44 := by rw [List.mem_range']; exact ⟨s - 53, by omega, by omega⟩
  simpa using (expMulCheckNat_sound (List.all_eq_true.mp checkL1ExpCaps_true s hmem)).2.2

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
  simpa using (expMulCheckNat_sound checkTopInnerExp_true).2.2

def W6_TOP_INNER_CY_CAP : Nat :=
  (25 * 125 * 125 + 350 * 125 + 1500) * (W6_TOP_INNER_NODE_CAP / 2 + 1) + 2000

theorem w6TopInner_le_cap {s : Nat} (h1 : 1 ≤ s) (h2 : s ≤ 125) :
    w6EnumCyFn s (fun _ => W6_TOP_INNER_NODE_CAP) ≤ W6_TOP_INNER_CY_CAP := by
  have hconst := w6EnumCyFn_const_le (N := W6_TOP_INNER_NODE_CAP) h1
  have hmono : 25 * s * s + 350 * s + 1500 ≤ 25 * 125 * 125 + 350 * 125 + 1500 := by nlinarith
  have hmul : (25 * s * s + 350 * s + 1500) * (W6_TOP_INNER_NODE_CAP / 2 + 1) + 2000 ≤ W6_TOP_INNER_CY_CAP :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hmono) 2000
  exact hconst.trans hmul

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


private theorem w6_l1_s85 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 85 52 33 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 85 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 85 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 85, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 85 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 85
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 20971520 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_anbox_ge (m_split := 33) (by decide) (by decide) rfl (withBucket hyp 0 (some 20971520) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_85_b0 ok_l1_85_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · exact log_bound_of_anbox_ge (m_split := 33) (by decide) (by decide) rfl (withBucket_of_gt hyp 20971520 none hb0 (fun _ ht => by cases ht)) cert_l1_85_b1 ok_l1_85_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s86 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 86 52 34 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 86 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 86 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 86, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 86 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 86
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_anbox_ge (m_split := 34) (by decide) (by decide) rfl (withBucket hyp 0 (some 16777216) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_86_b0 ok_l1_86_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · exact log_bound_of_anbox_ge (m_split := 34) (by decide) (by decide) rfl (withBucket_of_gt hyp 16777216 none hb0 (fun _ ht => by cases ht)) cert_l1_86_b1 ok_l1_86_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s87 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 87 52 35 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 87 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 87 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 87, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 87 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 87
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 20971520 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_anbox_ge (m_split := 35) (by decide) (by decide) rfl (withBucket hyp 0 (some 20971520) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_87_b0 ok_l1_87_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · exact log_bound_of_anbox_ge (m_split := 35) (by decide) (by decide) rfl (withBucket_of_gt hyp 20971520 none hb0 (fun _ ht => by cases ht)) cert_l1_87_b1 ok_l1_87_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s88 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 88 52 36 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 88 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 88 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 88, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 88 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 88
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_anbox_ge (m_split := 36) (by decide) (by decide) rfl (withBucket hyp 0 (some 16777216) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_88_b0 ok_l1_88_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · exact log_bound_of_anbox_ge (m_split := 36) (by decide) (by decide) rfl (withBucket_of_gt hyp 16777216 none hb0 (fun _ ht => by cases ht)) cert_l1_88_b1 ok_l1_88_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s89 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 89 52 37 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 89 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 89 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 89, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 89 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 89
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_anbox_ge (m_split := 37) (by decide) (by decide) rfl (withBucket hyp 0 (some 16777216) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_89_b0 ok_l1_89_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · exact log_bound_of_anbox_ge (m_split := 37) (by decide) (by decide) rfl (withBucket_of_gt hyp 16777216 none hb0 (fun _ ht => by cases ht)) cert_l1_89_b1 ok_l1_89_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s90 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 90 52 38 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 90 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 90 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 90, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 90 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 90
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_anbox_ge (m_split := 38) (by decide) (by decide) rfl (withBucket hyp 0 (some 16777216) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_90_b0 ok_l1_90_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · exact log_bound_of_anbox_ge (m_split := 38) (by decide) (by decide) rfl (withBucket_of_gt hyp 16777216 none hb0 (fun _ ht => by cases ht)) cert_l1_90_b1 ok_l1_90_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s91 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 91 52 39 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 91 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 91 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 91, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 91 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 91
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_anbox_ge (m_split := 39) (by decide) (by decide) rfl (withBucket hyp 0 (some 10485760) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_91_b0 ok_l1_91_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_anbox_ge (m_split := 39) (by decide) (by decide) rfl (withBucket_of_gt hyp 10485760 (some 25165824) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_91_b1 ok_l1_91_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_anbox_ge (m_split := 39) (by decide) (by decide) rfl (withBucket_of_gt hyp 25165824 none hb1 (fun _ ht => by cases ht)) cert_l1_91_b2 ok_l1_91_b2 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s92 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 92 52 40 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 92 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 92 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 92, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 92 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 92
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_anbox_ge (m_split := 40) (by decide) (by decide) rfl (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_92_b0 ok_l1_92_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 20971520 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_anbox_ge (m_split := 40) (by decide) (by decide) rfl (withBucket_of_gt hyp 8388608 (some 20971520) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_92_b1 ok_l1_92_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_anbox_ge (m_split := 40) (by decide) (by decide) rfl (withBucket_of_gt hyp 20971520 none hb1 (fun _ ht => by cases ht)) cert_l1_92_b2 ok_l1_92_b2 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s93 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 93 52 41 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 93 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 93 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 93, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 93 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 93
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_anbox_ge (m_split := 41) (by decide) (by decide) rfl (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_93_b0 ok_l1_93_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 20971520 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_anbox_ge (m_split := 41) (by decide) (by decide) rfl (withBucket_of_gt hyp 8388608 (some 20971520) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_93_b1 ok_l1_93_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · exact log_bound_of_anbox_ge (m_split := 41) (by decide) (by decide) rfl (withBucket_of_gt hyp 20971520 none hb1 (fun _ ht => by cases ht)) cert_l1_93_b2 ok_l1_93_b2 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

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
  · exact log_bound_of_anbox_ge (m_split := 42) (by decide) (by decide) rfl (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_94_b0 ok_l1_94_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_anbox_ge (m_split := 42) (by decide) (by decide) rfl (withBucket_of_gt hyp 6291456 (some 12582912) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_94_b1 ok_l1_94_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_anbox_ge (m_split := 42) (by decide) (by decide) rfl (withBucket_of_gt hyp 12582912 (some 25165824) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l1_94_b2 ok_l1_94_b2 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · exact log_bound_of_anbox_ge (m_split := 42) (by decide) (by decide) rfl (withBucket_of_gt hyp 25165824 none hb2 (fun _ ht => by cases ht)) cert_l1_94_b3 ok_l1_94_b3 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l1_s95 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 95 52 43 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 95 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 95 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 13 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.range 95, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l1BoundQ24 95 : ℝ) / (D24 : ℝ) := by
  let s : Nat := 95
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact log_bound_of_anbox_ge (m_split := 43) (by decide) (by decide) rfl (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_95_b0 ok_l1_95_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_anbox_ge (m_split := 43) (by decide) (by decide) rfl (withBucket_of_gt hyp 6291456 (some 12582912) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_95_b1 ok_l1_95_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 20971520 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_anbox_ge (m_split := 43) (by decide) (by decide) rfl (withBucket_of_gt hyp 12582912 (some 20971520) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l1_95_b2 ok_l1_95_b2 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_anbox_ge (m_split := 43) (by decide) (by decide) rfl (withBucket_of_gt hyp 20971520 (some 41943040) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l1_95_b3 ok_l1_95_b3 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · exact log_bound_of_anbox_ge (m_split := 43) (by decide) (by decide) rfl (withBucket_of_gt hyp 41943040 none hb3 (fun _ ht => by cases ht)) cert_l1_95_b4 ok_l1_95_b4 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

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
  · exact log_bound_of_anbox_ge (m_split := 44) (by decide) (by decide) rfl (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) cert_l1_96_b0 ok_l1_96_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  · by_cases hb1 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
    · exact log_bound_of_anbox_ge (m_split := 44) (by decide) (by decide) rfl (withBucket_of_gt hyp 4194304 (some 8388608) hb0 (fun t1 ht => by cases ht; exact hb1)) cert_l1_96_b1 ok_l1_96_b1 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    · by_cases hb2 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
      · exact log_bound_of_anbox_ge (m_split := 44) (by decide) (by decide) rfl (withBucket_of_gt hyp 8388608 (some 12582912) hb1 (fun t1 ht => by cases ht; exact hb2)) cert_l1_96_b2 ok_l1_96_b2 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      · by_cases hb3 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
        · exact log_bound_of_anbox_ge (m_split := 44) (by decide) (by decide) rfl (withBucket_of_gt hyp 12582912 (some 16777216) hb2 (fun t1 ht => by cases ht; exact hb3)) cert_l1_96_b3 ok_l1_96_b3 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        · by_cases hb4 : S ≤ (((s : Int) * 25165824 : Int) : ℝ) / (D24 : ℝ)
          · exact log_bound_of_anbox_ge (m_split := 44) (by decide) (by decide) rfl (withBucket_of_gt hyp 16777216 (some 25165824) hb3 (fun t1 ht => by cases ht; exact hb4)) cert_l1_96_b4 ok_l1_96_b4 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          · exact log_bound_of_anbox_ge (m_split := 44) (by decide) (by decide) rfl (withBucket_of_gt hyp 25165824 none hb4 (fun _ ht => by cases ht)) cert_l1_96_b5 ok_l1_96_b5 (by decide) rfl rfl hlgsLo hlgsHi (by decide)

private theorem w6_l2_dw5_s97 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 97 96 1 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 97 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 97 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 97 18 z lgsR caps ∧
      w6EnumCyFn 97 caps.toFn + 7 * w6EnumCyFn 97 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 97 := by
  exact ⟨DW5Caps.unif 70772917243798642757916557653111524234841648956722867454, dw5_of_anbox1_sound (by omega) (by decide) (by decide) hyp ok_l2_97_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s98 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 98 96 2 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 98 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 98 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 98 18 z lgsR caps ∧
      w6EnumCyFn 98 caps.toFn + 7 * w6EnumCyFn 98 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 98 := by
  exact ⟨DW5Caps.unif 588967644468088463134991205969999077551479919657508266363, dw5_of_anbox1_sound (by omega) (by decide) (by decide) hyp ok_l2_98_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s99 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 99 96 3 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 99 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 99 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 99 18 z lgsR caps ∧
      w6EnumCyFn 99 caps.toFn + 7 * w6EnumCyFn 99 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 99 := by
  exact ⟨DW5Caps.unif 5587191212369291257734358005525413934085054396115994948678, dw5_of_anbox1_sound (by omega) (by decide) (by decide) hyp ok_l2_99_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s100 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 100 96 4 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 100 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 100 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 100 18 z lgsR caps ∧
      w6EnumCyFn 100 caps.toFn + 7 * w6EnumCyFn 100 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 100 := by
  let s : Nat := 100
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 37748736 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 392867218139432850457649225723274040103710733037309936592, n16 := 392867218139432850457649225723274040103710733037309936592, n24 := 24667390907042817054315136950375443187626004134334576225, n32 := 24667390907042817054315136950375443187626004134334576225, n44 := 24667390907042817054315136950375443187626004134334576225 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 37748736) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_100_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · exact ⟨DW5Caps.unif 40184855210424594419143518174636017734256, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 37748736 none hb0 (fun _ ht => by cases ht)) ok_l2_100_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s101 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 101 96 5 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 101 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 101 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 101 18 z lgsR caps ∧
      w6EnumCyFn 101 caps.toFn + 7 * w6EnumCyFn 101 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 101 := by
  let s : Nat := 101
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 37748736 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 3609142579140779672589156251097525768200831487890732239689, n16 := 3609142579140779672589156251097525768200831487890732239689, n24 := 213378779155091265331591099592030821931949047638568117958, n32 := 213378779155091265331591099592030821931949047638568117958, n44 := 213378779155091265331591099592030821931949047638568117958 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 37748736) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_101_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · exact ⟨DW5Caps.unif 282371902471934881579543009834382789429746, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 37748736 none hb0 (fun _ ht => by cases ht)) ok_l2_101_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s102 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 102 96 6 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 102 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 102 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 102 18 z lgsR caps ∧
      w6EnumCyFn 102 caps.toFn + 7 * w6EnumCyFn 102 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 102 := by
  let s : Nat := 102
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 33554432 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 8708424560633076845833209521601943053267049809242447324323, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 33554432) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_102_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · exact ⟨DW5Caps.unif 603782164702463885823580381817828103051147835, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 33554432 none hb0 (fun _ ht => by cases ht)) ok_l2_102_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s103 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 103 96 7 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 103 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 103 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 103 18 z lgsR caps ∧
      w6EnumCyFn 103 caps.toFn + 7 * w6EnumCyFn 103 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 103 := by
  let s : Nat := 103
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 33554432 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 89183297476219279674428811837819550070117639277188940649918, n16 := 89183297476219279674428811837819550070117639277188940649918, n24 := 4882351794742453606873129285284329696326428208132929311618, n32 := 4882351794742453606873129285284329696326428208132929311618, n44 := 4882351794742453606873129285284329696326428208132929311618 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 33554432) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_103_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · exact ⟨DW5Caps.unif 5153168997554339267845942074504966067317691285, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 33554432 none hb0 (fun _ ht => by cases ht)) ok_l2_103_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s104 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 104 96 8 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 104 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 104 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 104 18 z lgsR caps ∧
      w6EnumCyFn 104 caps.toFn + 7 * w6EnumCyFn 104 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 104 := by
  let s : Nat := 104
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 33554432 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 479760234835525540967826339976147167194886040695538314055798, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 33554432) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_104_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · exact ⟨DW5Caps.unif 23426320648170361991772010867000412604659290400, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 33554432 none hb0 (fun _ ht => by cases ht)) ok_l2_104_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s105 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 105 96 9 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 105 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 105 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 105 18 z lgsR caps ∧
      w6EnumCyFn 105 caps.toFn + 7 * w6EnumCyFn 105 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 105 := by
  let s : Nat := 105
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 24641536 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 98920688059757716618774895536864278104205054425569426929378, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 24641536) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_105_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · exact ⟨DW5Caps.unif 53437999587500787960927737096655620553501472209990648, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 24641536 none hb0 (fun _ ht => by cases ht)) ok_l2_105_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s106 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 106 96 10 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 106 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 106 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 106 18 z lgsR caps ∧
      w6EnumCyFn 106 caps.toFn + 7 * w6EnumCyFn 106 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 106 := by
  let s : Nat := 106
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 10513846739231852236293429760734889310564398688946761642110, n16 := 10513846739231852236293429760734889310564398688946761642110, n24 := 783729593536054491610634754875963670944000758183891011201, n32 := 783729593536054491610634754875963670944000758183891011201, n44 := 783729593536054491610634754875963670944000758183891011201 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 18874368) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_106_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · exact ⟨DW5Caps.unif 764118516080048996599770693035925453950373775066915491974, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 18874368 none hb0 (fun _ ht => by cases ht)) ok_l2_106_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s107 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 107 96 11 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 107 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 107 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 107 18 z lgsR caps ∧
      w6EnumCyFn 107 caps.toFn + 7 * w6EnumCyFn 107 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 107 := by
  let s : Nat := 107
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 20511381708469195094238908370225009320193544424731805915779, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 18874368) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_107_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · exact ⟨DW5Caps.unif 2545643266636007472115294493582817391341095291925620353608, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 18874368 none hb0 (fun _ ht => by cases ht)) ok_l2_107_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s108 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 108 96 12 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 108 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 108 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 108 18 z lgsR caps ∧
      w6EnumCyFn 108 caps.toFn + 7 * w6EnumCyFn 108 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 108 := by
  let s : Nat := 108
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 153627881459841562770704381232530470190174448648683233187853, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 18874368) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_108_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · exact ⟨DW5Caps.unif 25135685544699522003584989345414122391011028604915260231770, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 18874368 none hb0 (fun _ ht => by cases ht)) ok_l2_108_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s109 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 109 96 13 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 109 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 109 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 109 18 z lgsR caps ∧
      w6EnumCyFn 109 caps.toFn + 7 * w6EnumCyFn 109 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 109 := by
  let s : Nat := 109
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 7816895980491647656829964300224293692786726182982022002429, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 12582912) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_109_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 33554432 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 26697499111043558924197156933207023026324350179630036664265, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 12582912 (some 33554432) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_109_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · exact ⟨DW5Caps.unif 4483547905506828994275264506083252378780265068641067, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 33554432 none hb1 (fun _ ht => by cases ht)) ok_l2_109_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s110 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 110 96 14 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 110 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 110 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 110 18 z lgsR caps ∧
      w6EnumCyFn 110 caps.toFn + 7 * w6EnumCyFn 110 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 110 := by
  let s : Nat := 110
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 77677397153957882149071978759254322180393973850686730911605, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 12582912) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_110_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 33554432 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 285842023166587909601101738499031103953586132854957092170218, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 12582912 (some 33554432) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_110_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · exact ⟨DW5Caps.unif 48173253681274677310030084312253442131170096629762634, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 33554432 none hb1 (fun _ ht => by cases ht)) ok_l2_110_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s111 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 111 96 15 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 111 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 111 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 111 18 z lgsR caps ∧
      w6EnumCyFn 111 caps.toFn + 7 * w6EnumCyFn 111 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 111 := by
  let s : Nat := 111
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 36054338206564749687678723652863315325294642395069259735773, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 10485760) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_111_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 24641536 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 77083893197512977618356073106396345965725069221100535837748, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 10485760 (some 24641536) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_111_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · exact ⟨{ n0 := 146860028672915787696838463908314839603154598566323176770668, n16 := 146860028672915787696838463908314839603154598566323176770668, n24 := 4297775293566474661946391263291852135676174382521127444907, n32 := 4297775293566474661946391263291852135676174382521127444907, n44 := 4297775293566474661946391263291852135676174382521127444907 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 24641536 none hb1 (fun _ ht => by cases ht)) ok_l2_111_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s112 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 112 96 16 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 112 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 112 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 112 18 z lgsR caps ∧
      w6EnumCyFn 112 caps.toFn + 7 * w6EnumCyFn 112 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 112 := by
  let s : Nat := 112
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 183029840394946641202765921985356999871595542368589849174375, n16 := 183029840394946641202765921985356999871595542368589849174375, n24 := 19982461740183595003705114181704647833512549971379087552561, n32 := 19982461740183595003705114181704647833512549971379087552561, n44 := 19982461740183595003705114181704647833512549971379087552561 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 12582912) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_112_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 30516775196740649133093951527099230983814403114636304067798, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 12582912 (some 28311552) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_112_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · exact ⟨DW5Caps.unif 707796792829230496597575632604983366582099208582047361495, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 28311552 none hb1 (fun _ ht => by cases ht)) ok_l2_112_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s113 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 113 96 17 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 113 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 113 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 113 18 z lgsR caps ∧
      w6EnumCyFn 113 caps.toFn + 7 * w6EnumCyFn 113 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 113 := by
  let s : Nat := 113
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 39716523923588202411603856446237002616128304562298236243459, n16 := 39716523923588202411603856446237002616128304562298236243459, n24 := 4681357995406753548151831460187169957352765975202169242883, n32 := 4681357995406753548151831460187169957352765975202169242883, n44 := 4681357995406753548151831460187169957352765975202169242883 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 10485760) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_113_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 23068672 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 38230716013761718049624204570736808630638166819556725452251, n16 := 38230716013761718049624204570736808630638166819556725452251, n24 := 4661321816072044405567436041463892857020159723246199279027, n32 := 4661321816072044405567436041463892857020159723246199279027, n44 := 4661321816072044405567436041463892857020159723246199279027 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 10485760 (some 23068672) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_113_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 54525952 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 46886547343422241797118049703049216744641151402746295703295, n16 := 46886547343422241797118049703049216744641151402746295703295, n24 := 3701159415909653058789841531876144970822521365548546921481, n32 := 3701159415909653058789841531876144970822521365548546921481, n44 := 3701159415909653058789841531876144970822521365548546921481 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 23068672 (some 54525952) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_113_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · exact ⟨DW5Caps.unif 8374441972891243388055778008030785145495, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 54525952 none hb2 (fun _ ht => by cases ht)) ok_l2_113_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s114 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 114 96 18 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 114 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 114 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 114 18 z lgsR caps ∧
      w6EnumCyFn 114 caps.toFn + 7 * w6EnumCyFn 114 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 114 := by
  let s : Nat := 114
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 246960390008282909918594631257134674067440494641574759964626, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 10485760) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_114_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 23068672 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 260934445879427649937597355536412884627334373709894987875411, n16 := 260934445879427649937597355536412884627334373709894987875411, n24 := 30884810651702627264502266554186517383433932468853837828684, n32 := 30884810651702627264502266554186517383433932468853837828684, n44 := 30884810651702627264502266554186517383433932468853837828684 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 10485760 (some 23068672) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_114_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 54525952 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 366026753055616879721250118265049174476830060036383720171011, n16 := 366026753055616879721250118265049174476830060036383720171011, n24 := 30602874889368139710146557837802318727818710943354335464233, n32 := 30602874889368139710146557837802318727818710943354335464233, n44 := 30602874889368139710146557837802318727818710943354335464233 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 23068672 (some 54525952) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_114_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · exact ⟨DW5Caps.unif 48738362125532728868668770928120046043946, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 54525952 none hb2 (fun _ ht => by cases ht)) ok_l2_114_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s115 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 115 96 19 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 115 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 115 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 115 18 z lgsR caps ∧
      w6EnumCyFn 115 caps.toFn + 7 * w6EnumCyFn 115 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 115 := by
  let s : Nat := 115
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 30408701885209191270225114135799966590159392257489146022688, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_115_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 401346177012700031429787534284746784970851490385397071426417, n16 := 401346177012700031429787534284746784970851490385397071426417, n24 := 48431681421100109808007546269578873656415983217821367945397, n32 := 48431681421100109808007546269578873656415983217821367945397, n44 := 48431681421100109808007546269578873656415983217821367945397 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 8388608 (some 18874368) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_115_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 33554432 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨DW5Caps.unif 53067724981384157432438081177741445266214141546162433833203, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 18874368 (some 33554432) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_115_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · exact ⟨DW5Caps.unif 209822892535567809055883409967743492324918431211143978283, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 33554432 none hb2 (fun _ ht => by cases ht)) ok_l2_115_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s116 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 116 96 20 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 116 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 116 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 116 18 z lgsR caps ∧
      w6EnumCyFn 116 caps.toFn + 7 * w6EnumCyFn 116 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 116 := by
  let s : Nat := 116
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 206609875783340410882078770628879445000902349542060809552492, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_116_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 167880904037436778927800920968411790577788089603417501680934, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 8388608 (some 16777216) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_116_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨DW5Caps.unif 129269274671381063292339203882214879804027820404318280170724, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 16777216 (some 28311552) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_116_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 54525952 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨DW5Caps.unif 9965734463171745641209816912591353263270522406744298756374, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 28311552 (some 54525952) hb2 (fun t1 ht => by cases ht; exact hb3)) ok_l2_116_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · exact ⟨DW5Caps.unif 2096894069132561073808852291966726185262741, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 54525952 none hb3 (fun _ ht => by cases ht)) ok_l2_116_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s117 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 117 96 21 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 117 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 117 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 117 18 z lgsR caps ∧
      w6EnumCyFn 117 caps.toFn + 7 * w6EnumCyFn 117 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 117 := by
  let s : Nat := 117
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 1200081849543347903070727096781564161908502149047615727592245, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 8388608) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_117_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 1066159792333847960683332625427477970823452266566757987028730, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 8388608 (some 16777216) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_117_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨DW5Caps.unif 858593219545110793745472464783517742333995614247517356296810, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 16777216 (some 28311552) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_117_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 54525952 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨DW5Caps.unif 71444003240466569965165359725465300137540180598512713663455, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 28311552 (some 54525952) hb2 (fun t1 ht => by cases ht; exact hb3)) ok_l2_117_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · exact ⟨DW5Caps.unif 12153577154938839193549693130010325614906910, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 54525952 none hb3 (fun _ ht => by cases ht)) ok_l2_117_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s118 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 118 96 22 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 118 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 118 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 118 18 z lgsR caps ∧
      w6EnumCyFn 118 caps.toFn + 7 * w6EnumCyFn 118 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 118 := by
  let s : Nat := 118
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 65266216233293491082589246861729332759806321173540588573301, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_118_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 392151553350607802810580376589646165270631952740017370956615, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 6291456 (some 12582912) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_118_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨DW5Caps.unif 116622535413345429450201035269615267392140774441613044393466, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 12582912 (some 18874368) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_118_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨DW5Caps.unif 220922614301258667821922077819529276509494761912114365874955, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 18874368 (some 28311552) hb2 (fun t1 ht => by cases ht; exact hb3)) ok_l2_118_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 54525952 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨DW5Caps.unif 661076641813929638734200782018055702564708513750997559314579, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 28311552 (some 54525952) hb3 (fun t1 ht => by cases ht; exact hb4)) ok_l2_118_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · exact ⟨DW5Caps.unif 89155995850013230601354128962476997045557737, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 54525952 none hb4 (fun _ ht => by cases ht)) ok_l2_118_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s119 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 119 96 23 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 119 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 119 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 119 18 z lgsR caps ∧
      w6EnumCyFn 119 caps.toFn + 7 * w6EnumCyFn 119 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 119 := by
  let s : Nat := 119
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 447432775408807047154332681664192241177762346657656098745406, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_119_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 2855228112850835670767175870289490566772901407419508549369797, n16 := 2855228112850835670767175870289490566772901407419508549369797, n24 := 265935359424177004280755704421580332362673082431674832623967, n32 := 265935359424177004280755704421580332362673082431674832623967, n44 := 265935359424177004280755704421580332362673082431674832623967 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 6291456 (some 12582912) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_119_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨DW5Caps.unif 856522881152821945005361313362746064408000716333250817273356, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 12582912 (some 18874368) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_119_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 1686322078050505907533682268898143193044872782471337133402852, n16 := 1686322078050505907533682268898143193044872782471337133402852, n24 := 188910535566983833102531888462190233615331453226488140654122, n32 := 188910535566983833102531888462190233615331453226488140654122, n44 := 188910535566983833102531888462190233615331453226488140654122 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 18874368 (some 28311552) hb2 (fun t1 ht => by cases ht; exact hb3)) ok_l2_119_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 52428800 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 2518722402524694739218460278991531086666511890714913547836589, n16 := 2518722402524694739218460278991531086666511890714913547836589, n24 := 268313131713508336844249959005154620479241084161727561600589, n32 := 268313131713508336844249959005154620479241084161727561600589, n44 := 268313131713508336844249959005154620479241084161727561600589 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 28311552 (some 52428800) hb3 (fun t1 ht => by cases ht; exact hb4)) ok_l2_119_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · exact ⟨DW5Caps.unif 23992857961136714452235560893638788513395256517, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 52428800 none hb4 (fun _ ht => by cases ht)) ok_l2_119_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s120 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 120 96 24 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 120 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 120 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 120 18 z lgsR caps ∧
      w6EnumCyFn 120 caps.toFn + 7 * w6EnumCyFn 120 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 120 := by
  let s : Nat := 120
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 2310013498338054913610506612232579871984531033385225410605207, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 6291456) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_120_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 302536857504492435064583261795738725306478497538943169388615, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 6291456 (some 10485760) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_120_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 15728640 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨DW5Caps.unif 1831988449950407814841966777370107232120193401465864082859246, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 10485760 (some 15728640) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_120_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 23068672 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 5592434797932445223502741757097560417443466773509533084824211, n16 := 5592434797932445223502741757097560417443466773509533084824211, n24 := 531248779382932420829436318631073443594696675225519562647895, n32 := 531248779382932420829436318631073443594696675225519562647895, n44 := 531248779382932420829436318631073443594696675225519562647895 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 15728640 (some 23068672) hb2 (fun t1 ht => by cases ht; exact hb3)) ok_l2_120_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 33554432 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨DW5Caps.unif 1181935732550257731919996545624086814909432990355314212666817, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 23068672 (some 33554432) hb3 (fun t1 ht => by cases ht; exact hb4)) ok_l2_120_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · exact ⟨{ n0 := 8202610533760562585611953877581453471330087086334498659639674, n16 := 5272245905868030272442588713319206599537168909532968768656218, n24 := 528702768760580261339726054393743055186044008775591817453787, n32 := 5890558510008559481273462266697265451322119413963802211744, n44 := 357829696209197203356231459189922662297734424686765710 }, dw5_of_anbox_sound (by decide) (by decide) (withBucket_of_gt hyp 33554432 none hb4 (fun _ ht => by cases ht)) ok_l2_120_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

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
  · exact ⟨DW5Caps.unif 38912452725129359200288911482656324093350164615087667448566, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_121_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 1548144125104776967640937933758346188534064158351216353876909, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 4194304 (some 8388608) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_121_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 3582794889937349683618327008104137169255959668629704611871488, n16 := 3582794889937349683618327008104137169255959668629704611871488, n24 := 387388727423796392475341869604248644515076386582793383811510, n32 := 387388727423796392475341869604248644515076386582793383811510, n44 := 387388727423796392475341869604248644515076386582793383811510 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 8388608 (some 12582912) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_121_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨DW5Caps.unif 2017146066619592066440245845569987626512704144371366728132870, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 12582912 (some 16777216) hb2 (fun t1 ht => by cases ht; exact hb3)) ok_l2_121_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 21495808 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨DW5Caps.unif 1017330289509376041446415950959989374863267222883082834381426, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 16777216 (some 21495808) hb3 (fun t1 ht => by cases ht; exact hb4)) ok_l2_121_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨DW5Caps.unif 1013981703757509043666885867240853848562084603523289670509421, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 21495808 (some 28311552) hb4 (fun t1 ht => by cases ht; exact hb5)) ok_l2_121_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · by_cases hb6 : S ≤ (((s : Int) * 45088768 : Int) : ℝ) / (D24 : ℝ)
              · exact ⟨{ n0 := 5330334307520561764271226562864743362554469157371052956551997, n16 := 3726745466894535804715325535381435106635842085182808253433280, n24 := 3726745466894535804715325535381435106635842085182808253433280, n32 := 39257071521073317146504487294396561740040934119716946095408, n44 := 39257071521073317146504487294396561740040934119716946095408 }, dw5_of_anbox3_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 28311552 (some 45088768) hb5 (fun t1 ht => by cases ht; exact hb6)) ok_l2_121_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
              · exact ⟨DW5Caps.unif 447914849506955813437455243055301673277366331712897216, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 45088768 none hb6 (fun _ ht => by cases ht)) ok_l2_121_b7 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s122 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 122 96 26 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 122 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 122 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 122 18 z lgsR caps ∧
      w6EnumCyFn 122 caps.toFn + 7 * w6EnumCyFn 122 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 122 := by
  let s : Nat := 122
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 4194304 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 173682022558363737285272459072576962894698792790412419348452, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_122_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 8066847320801188676867492052790633265814790926533748218427223, n16 := 8066847320801188676867492052790633265814790926533748218427223, n24 := 769267273842238059203519296939708903033337697745208935365844, n32 := 769267273842238059203519296939708903033337697745208935365844, n44 := 769267273842238059203519296939708903033337697745208935365844 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 4194304 (some 8388608) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_122_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨DW5Caps.unif 347400224010310923020233919752294725268424984535828505706381, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 8388608 (some 10485760) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_122_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨DW5Caps.unif 446883222693172931473040056283926873877942942980178166439543, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 10485760 (some 12582912) hb2 (fun t1 ht => by cases ht; exact hb3)) ok_l2_122_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 11272293336782025486346091502054432016448970838557664103984437, n16 := 7673378947334447480053187426419048842053055248920191258247021, n24 := 1239873717524778535618096889561055498234547967585285381920159, n32 := 141729074419244094200029972641299879217861184851082336244185, n44 := 1659129662607619942216851878077558732644742881513596717148 }, dw5_of_anbox_sound (by decide) (by decide) (withBucket_of_gt hyp 12582912 (some 16777216) hb3 (fun t1 ht => by cases ht; exact hb4)) ok_l2_122_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 21495808 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 5808826022599585478739998777373378420652494236040793196940216, n16 := 5808826022599585478739998777373378420652494236040793196940216, n24 := 678070560209434852747720683208108485104463877687301719282802, n32 := 678070560209434852747720683208108485104463877687301719282802, n44 := 678070560209434852747720683208108485104463877687301719282802 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 16777216 (some 21495808) hb4 (fun t1 ht => by cases ht; exact hb5)) ok_l2_122_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · by_cases hb6 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
              · exact ⟨{ n0 := 5892398588609147537281142753156503643322767145389894479409147, n16 := 5892398588609147537281142753156503643322767145389894479409147, n24 := 718952972317841216457457268882693922460890783624510838458070, n32 := 718952972317841216457457268882693922460890783624510838458070, n44 := 718952972317841216457457268882693922460890783624510838458070 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 21495808 (some 28311552) hb5 (fun t1 ht => by cases ht; exact hb6)) ok_l2_122_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
              · by_cases hb7 : S ≤ (((s : Int) * 41943040 : Int) : ℝ) / (D24 : ℝ)
                · exact ⟨{ n0 := 4903320383152975517638669168799494244280035879046499436936356, n16 := 4903320383152975517638669168799494244280035879046499436936356, n24 := 613835277531457752354284380602206425620708490062710767904997, n32 := 613835277531457752354284380602206425620708490062710767904997, n44 := 613835277531457752354284380602206425620708490062710767904997 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 28311552 (some 41943040) hb6 (fun t1 ht => by cases ht; exact hb7)) ok_l2_122_b7 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                · exact ⟨DW5Caps.unif 592311186262988520820872112180954078409707819737637951652, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 41943040 none hb7 (fun _ ht => by cases ht)) ok_l2_122_b8 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s123 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 123 96 27 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 123 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 123 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 123 18 z lgsR caps ∧
      w6EnumCyFn 123 caps.toFn + 7 * w6EnumCyFn 123 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 123 := by
  let s : Nat := 123
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 4194304 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 1009555303112304464453891194380148085110701816874392505986502, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_123_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 203591399079056660297537476573298069846421851864508576529950, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 4194304 (some 6291456) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_123_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨DW5Caps.unif 1039479731392675719998726454108320466980132385949826874442405, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 6291456 (some 8388608) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_123_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨DW5Caps.unif 2609185172128693224482817894480431564169002223293831826320187, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 8388608 (some 10485760) hb2 (fun t1 ht => by cases ht; exact hb3)) ok_l2_123_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨DW5Caps.unif 3531027556861371590090123474762496956940945614872821453788075, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 10485760 (some 12582912) hb3 (fun t1 ht => by cases ht; exact hb4)) ok_l2_123_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 15728640 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 14353844631105328025802288381416894339935265817607590317102858, n16 := 14353844631105328025802288381416894339935265817607590317102858, n24 := 1895110620273119258263830760003747171315489403165926097475130, n32 := 1895110620273119258263830760003747171315489403165926097475130, n44 := 1895110620273119258263830760003747171315489403165926097475130 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 12582912 (some 15728640) hb4 (fun t1 ht => by cases ht; exact hb5)) ok_l2_123_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · by_cases hb6 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
              · exact ⟨DW5Caps.unif 6716437248380059603276180432472307321045281186759206537547607, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 15728640 (some 18874368) hb5 (fun t1 ht => by cases ht; exact hb6)) ok_l2_123_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
              · by_cases hb7 : S ≤ (((s : Int) * 23068672 : Int) : ℝ) / (D24 : ℝ)
                · exact ⟨{ n0 := 8198899539638096716655722088546490327572203992182150325989377, n16 := 8198899539638096716655722088546490327572203992182150325989377, n24 := 1064416443058846663834684340284375032703584568890725256530902, n32 := 1064416443058846663834684340284375032703584568890725256530902, n44 := 1064416443058846663834684340284375032703584568890725256530902 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 18874368 (some 23068672) hb6 (fun t1 ht => by cases ht; exact hb7)) ok_l2_123_b7 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                · by_cases hb8 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
                  · exact ⟨DW5Caps.unif 2674488242621625278319945395179053473198016137290403209542158, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 23068672 (some 28311552) hb7 (fun t1 ht => by cases ht; exact hb8)) ok_l2_123_b8 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                  · by_cases hb9 : S ≤ (((s : Int) * 37748736 : Int) : ℝ) / (D24 : ℝ)
                    · exact ⟨DW5Caps.unif 1976383755043450760205147449273332225301671677513246181696505, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 28311552 (some 37748736) hb8 (fun t1 ht => by cases ht; exact hb9)) ok_l2_123_b9 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                    · exact ⟨DW5Caps.unif 6375862345634301118250739927334593208649953551718711162067575, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 37748736 none hb9 (fun _ ht => by cases ht)) ok_l2_123_b10 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s124 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 124 96 28 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 124 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 124 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 124 18 z lgsR caps ∧
      w6EnumCyFn 124 caps.toFn + 7 * w6EnumCyFn 124 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 124 := by
  let s : Nat := 124
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 4194304 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨DW5Caps.unif 7615370751626191873734202398336323661158493353038322756053279, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_124_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 1562873787568695081076148873129688467453642622632469710993444, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 4194304 (some 6291456) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_124_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨DW5Caps.unif 8212146959376824327510426218437345893789980217680462877803078, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 6291456 (some 8388608) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_124_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 20763438335829879267325035800957048783471750227896415445403267, n16 := 20763438335829879267325035800957048783471750227896415445403267, n24 := 2674434043117004846606030638273706511593991115218417351558327, n32 := 2674434043117004846606030638273706511593991115218417351558327, n44 := 2674434043117004846606030638273706511593991115218417351558327 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 8388608 (some 10485760) hb2 (fun t1 ht => by cases ht; exact hb3)) ok_l2_124_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 28446782924221739879220808468291047262893829788673717585226308, n16 := 28446782924221739879220808468291047262893829788673717585226308, n24 := 3886053789315845983560114387791964037591512609025373261113401, n32 := 3886053789315845983560114387791964037591512609025373261113401, n44 := 3886053789315845983560114387791964037591512609025373261113401 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 10485760 (some 12582912) hb3 (fun t1 ht => by cases ht; exact hb4)) ok_l2_124_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 22677657455514803810375687301726326875175296260413185866727073, n16 := 22677657455514803810375687301726326875175296260413185866727073, n24 := 3253652402800517209124235070544670190022470987267718821372327, n32 := 3253652402800517209124235070544670190022470987267718821372327, n44 := 3253652402800517209124235070544670190022470987267718821372327 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 12582912 (some 14680064) hb4 (fun t1 ht => by cases ht; exact hb5)) ok_l2_124_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · by_cases hb6 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
              · exact ⟨DW5Caps.unif 12008395565798024630742046095901342310940047231110875669690830, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 14680064 (some 16777216) hb5 (fun t1 ht => by cases ht; exact hb6)) ok_l2_124_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
              · by_cases hb7 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
                · exact ⟨DW5Caps.unif 6742913535088197852410172904855004325977286036455127877880776, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 16777216 (some 18874368) hb6 (fun t1 ht => by cases ht; exact hb7)) ok_l2_124_b7 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                · by_cases hb8 : S ≤ (((s : Int) * 21495808 : Int) : ℝ) / (D24 : ℝ)
                  · exact ⟨DW5Caps.unif 6690646736337727004828233876148737666578822551686172470964604, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 18874368 (some 21495808) hb7 (fun t1 ht => by cases ht; exact hb8)) ok_l2_124_b8 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                  · by_cases hb9 : S ≤ (((s : Int) * 24641536 : Int) : ℝ) / (D24 : ℝ)
                    · exact ⟨DW5Caps.unif 3656798582890158785034822140686251306271342622633741065199956, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 21495808 (some 24641536) hb8 (fun t1 ht => by cases ht; exact hb9)) ok_l2_124_b9 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                    · by_cases hb10 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
                      · exact ⟨DW5Caps.unif 1012037948420715624550166552719539980936919403344285639669643, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 24641536 (some 28311552) hb9 (fun t1 ht => by cases ht; exact hb10)) ok_l2_124_b10 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                      · by_cases hb11 : S ≤ (((s : Int) * 37748736 : Int) : ℝ) / (D24 : ℝ)
                        · exact ⟨{ n0 := 13917425247016618736946378041494978788057601468305595874816766, n16 := 13917425247016618736946378041494978788057601468305595874816766, n24 := 1993341786212202294313637085306574387808157166249863980277170, n32 := 1993341786212202294313637085306574387808157166249863980277170, n44 := 1993341786212202294313637085306574387808157166249863980277170 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 28311552 (some 37748736) hb10 (fun t1 ht => by cases ht; exact hb11)) ok_l2_124_b11 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                        · by_cases hb12 : S ≤ (((s : Int) * 54525952 : Int) : ℝ) / (D24 : ℝ)
                          · exact ⟨DW5Caps.unif 17118634781304210876700462702718583259584578054151193559949, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 37748736 (some 54525952) hb11 (fun t1 ht => by cases ht; exact hb12)) ok_l2_124_b12 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                          · exact ⟨DW5Caps.unif 6359730243512026076653590681284624573830049837458, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 54525952 none hb12 (fun _ ht => by cases ht)) ok_l2_124_b13 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_l2_dw5_s125 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6BlockHyp 125 96 29 false 0 none 25 z)
    (hlgsLo : ((lnGbCENat160Lo 125 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 125 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 125 18 z lgsR caps ∧
      w6EnumCyFn 125 caps.toFn + 7 * w6EnumCyFn 125 (caps.div 1000000).toFn ≤ w6L2Enum8Cap 125 := by
  let s : Nat := 125
  set S := ∑ j ∈ Finset.Ico 0 s, z j
  by_cases hb0 : S ≤ (((s : Int) * 4194304 : Int) : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 51236289289827779856136024102681478463006442270353922828854488, n16 := 51236289289827779856136024102681478463006442270353922828854488, n24 := 4892058096574013524159043572994679237619537842127576287225363, n32 := 4892058096574013524159043572994679237619537842127576287225363, n44 := 4892058096574013524159043572994679237619537842127576287225363 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket hyp 0 (some 4194304) (hyp.hinner_t0 rfl) (fun t1 ht => by cases ht; exact hb0)) ok_l2_125_b0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hb1 : S ≤ (((s : Int) * 6291456 : Int) : ℝ) / (D24 : ℝ)
    · exact ⟨DW5Caps.unif 11156724319340634975907556550463252371177740876579769644762587, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 4194304 (some 6291456) hb0 (fun t1 ht => by cases ht; exact hb1)) ok_l2_125_b1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hb2 : S ≤ (((s : Int) * 8388608 : Int) : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 62478077552299668526405679660549611732231899347810120283817758, n16 := 43463578645646898486740024733896823757356241051815501778908510, n24 := 43463578645646898486740024733896823757356241051815501778908510, n32 := 299397296311334086735817613645454212137059900331006888954771, n44 := 299397296311334086735817613645454212137059900331006888954771 }, dw5_of_anbox3_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 6291456 (some 8388608) hb1 (fun t1 ht => by cases ht; exact hb2)) ok_l2_125_b2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hb3 : S ≤ (((s : Int) * 9437184 : Int) : ℝ) / (D24 : ℝ)
        · exact ⟨DW5Caps.unif 15108902318533584338552061074402614690008469768880267298351899, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 8388608 (some 9437184) hb2 (fun t1 ht => by cases ht; exact hb3)) ok_l2_125_b3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hb4 : S ≤ (((s : Int) * 10485760 : Int) : ℝ) / (D24 : ℝ)
          · exact ⟨DW5Caps.unif 22929063703629049231942611742976168256741799554688709046438487, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 9437184 (some 10485760) hb3 (fun t1 ht => by cases ht; exact hb4)) ok_l2_125_b4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hb5 : S ≤ (((s : Int) * 11534336 : Int) : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 29736348184994892048738480724164674384455865689173892460501377, n16 := 29736348184994892048738480724164674384455865689173892460501377, n24 := 4330979925932761850197240589590125961916332179618834078716109, n32 := 4330979925932761850197240589590125961916332179618834078716109, n44 := 4330979925932761850197240589590125961916332179618834078716109 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 10485760 (some 11534336) hb4 (fun t1 ht => by cases ht; exact hb5)) ok_l2_125_b5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · by_cases hb6 : S ≤ (((s : Int) * 12582912 : Int) : ℝ) / (D24 : ℝ)
              · exact ⟨{ n0 := 33325386415885233317054831618883404229567667319306852462672691, n16 := 33325386415885233317054831618883404229567667319306852462672691, n24 := 4963206353601936982835773497387282190547907740988089170629347, n32 := 4963206353601936982835773497387282190547907740988089170629347, n44 := 4963206353601936982835773497387282190547907740988089170629347 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 11534336 (some 12582912) hb5 (fun t1 ht => by cases ht; exact hb6)) ok_l2_125_b6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
              · by_cases hb7 : S ≤ (((s : Int) * 13631488 : Int) : ℝ) / (D24 : ℝ)
                · exact ⟨{ n0 := 32335303941958237199648133568814984803087498329560474178314350, n16 := 32335303941958237199648133568814984803087498329560474178314350, n24 := 4944061993645697670269067455138376272102942418855376356935974, n32 := 4944061993645697670269067455138376272102942418855376356935974, n44 := 4944061993645697670269067455138376272102942418855376356935974 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 12582912 (some 13631488) hb6 (fun t1 ht => by cases ht; exact hb7)) ok_l2_125_b7 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                · by_cases hb8 : S ≤ (((s : Int) * 14680064 : Int) : ℝ) / (D24 : ℝ)
                  · exact ⟨{ n0 := 27825700936908849784754408038727246926892196243660008685396845, n16 := 27825700936908849784754408038727246926892196243660008685396845, n24 := 4374195670517457877885805208252317267675821555008797218145756, n32 := 4374195670517457877885805208252317267675821555008797218145756, n44 := 4374195670517457877885805208252317267675821555008797218145756 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 13631488 (some 14680064) hb7 (fun t1 ht => by cases ht; exact hb8)) ok_l2_125_b8 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                  · by_cases hb9 : S ≤ (((s : Int) * 15728640 : Int) : ℝ) / (D24 : ℝ)
                    · exact ⟨DW5Caps.unif 21491518898247372608215610954637318684282988974320858526368649, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 14680064 (some 15728640) hb8 (fun t1 ht => by cases ht; exact hb9)) ok_l2_125_b9 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                    · by_cases hb10 : S ≤ (((s : Int) * 16777216 : Int) : ℝ) / (D24 : ℝ)
                      · exact ⟨DW5Caps.unif 14940972497439372094129422251057338454755990618296317778746340, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 15728640 (some 16777216) hb9 (fun t1 ht => by cases ht; exact hb10)) ok_l2_125_b10 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                      · by_cases hb11 : S ≤ (((s : Int) * 18874368 : Int) : ℝ) / (D24 : ℝ)
                        · exact ⟨{ n0 := 49940110435582226290823862062125377864594268801707567582259895, n16 := 49940110435582226290823862062125377864594268801707567582259895, n24 := 7195094103360146977857062303771443169503766751279257251784443, n32 := 7195094103360146977857062303771443169503766751279257251784443, n44 := 7195094103360146977857062303771443169503766751279257251784443 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 16777216 (some 18874368) hb10 (fun t1 ht => by cases ht; exact hb11)) ok_l2_125_b11 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                        · by_cases hb12 : S ≤ (((s : Int) * 21495808 : Int) : ℝ) / (D24 : ℝ)
                          · exact ⟨{ n0 := 49941557114531554167721585803990865397408939749505167711664508, n16 := 49941557114531554167721585803990865397408939749505167711664508, n24 := 7386868104562007646119769027496817655622176773626840442403203, n32 := 7386868104562007646119769027496817655622176773626840442403203, n44 := 7386868104562007646119769027496817655622176773626840442403203 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 18874368 (some 21495808) hb11 (fun t1 ht => by cases ht; exact hb12)) ok_l2_125_b12 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                          · by_cases hb13 : S ≤ (((s : Int) * 24641536 : Int) : ℝ) / (D24 : ℝ)
                            · exact ⟨{ n0 := 27485023376080726782089115802533645451570346859955171939272568, n16 := 27485023376080726782089115802533645451570346859955171939272568, n24 := 4169615195469508311115505500726006735689314208108168328249141, n32 := 4169615195469508311115505500726006735689314208108168328249141, n44 := 4169615195469508311115505500726006735689314208108168328249141 }, dw5_of_anbox2_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 21495808 (some 24641536) hb12 (fun t1 ht => by cases ht; exact hb13)) ok_l2_125_b13 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                            · by_cases hb14 : S ≤ (((s : Int) * 28311552 : Int) : ℝ) / (D24 : ℝ)
                              · exact ⟨DW5Caps.unif 7515749514103669604232684229606622196619260594855831634792341, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 24641536 (some 28311552) hb13 (fun t1 ht => by cases ht; exact hb14)) ok_l2_125_b14 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                              · by_cases hb15 : S ≤ (((s : Int) * 33554432 : Int) : ℝ) / (D24 : ℝ)
                                · exact ⟨DW5Caps.unif 2479658451124416324606652860070318603930143966311835810135797, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 28311552 (some 33554432) hb14 (fun t1 ht => by cases ht; exact hb15)) ok_l2_125_b15 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                                · by_cases hb16 : S ≤ (((s : Int) * 45088768 : Int) : ℝ) / (D24 : ℝ)
                                  · exact ⟨DW5Caps.unif 1660178016582898238087675290771314336666070745394759446863636, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 33554432 (some 45088768) hb15 (fun t1 ht => by cases ht; exact hb16)) ok_l2_125_b16 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
                                  · exact ⟨DW5Caps.unif 1206664779115185876057209634469794886891401634698589997595, dw5_of_anbox1_sound (by omega) (by decide) (by decide) (withBucket_of_gt hyp 45088768 none hb16 (fun _ ht => by cases ht)) ok_l2_125_b17 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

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
            exact log_bound_of_anbox_ge (m_split := 1) (by decide) (by decide) rfl hyp cert_l1_53_b0 ok_l1_53_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 54 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 2) (by decide) (by decide) rfl hyp cert_l1_54_b0 ok_l1_54_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 55 then
            have hs : s = 55 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 3) (by decide) (by decide) rfl hyp cert_l1_55_b0 ok_l1_55_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 56 then
              have hs : s = 56 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 4) (by decide) (by decide) rfl hyp cert_l1_56_b0 ok_l1_56_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 57 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 5) (by decide) (by decide) rfl hyp cert_l1_57_b0 ok_l1_57_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 60 then
          if hle : s ≤ 58 then
            have hs : s = 58 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 6) (by decide) (by decide) rfl hyp cert_l1_58_b0 ok_l1_58_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 59 then
              have hs : s = 59 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 7) (by decide) (by decide) rfl hyp cert_l1_59_b0 ok_l1_59_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 60 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 8) (by decide) (by decide) rfl hyp cert_l1_60_b0 ok_l1_60_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 61 then
            have hs : s = 61 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 9) (by decide) (by decide) rfl hyp cert_l1_61_b0 ok_l1_61_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 62 then
              have hs : s = 62 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 10) (by decide) (by decide) rfl hyp cert_l1_62_b0 ok_l1_62_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 63 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 11) (by decide) (by decide) rfl hyp cert_l1_63_b0 ok_l1_63_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 68 then
        if hle : s ≤ 65 then
          if hle : s ≤ 64 then
            have hs : s = 64 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 12) (by decide) (by decide) rfl hyp cert_l1_64_b0 ok_l1_64_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 65 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 13) (by decide) (by decide) rfl hyp cert_l1_65_b0 ok_l1_65_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 66 then
            have hs : s = 66 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 14) (by decide) (by decide) rfl hyp cert_l1_66_b0 ok_l1_66_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 67 then
              have hs : s = 67 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 15) (by decide) (by decide) rfl hyp cert_l1_67_b0 ok_l1_67_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 68 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 16) (by decide) (by decide) rfl hyp cert_l1_68_b0 ok_l1_68_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 71 then
          if hle : s ≤ 69 then
            have hs : s = 69 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 17) (by decide) (by decide) rfl hyp cert_l1_69_b0 ok_l1_69_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 70 then
              have hs : s = 70 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 18) (by decide) (by decide) rfl hyp cert_l1_70_b0 ok_l1_70_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 71 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 19) (by decide) (by decide) rfl hyp cert_l1_71_b0 ok_l1_71_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 72 then
            have hs : s = 72 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 20) (by decide) (by decide) rfl hyp cert_l1_72_b0 ok_l1_72_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 73 then
              have hs : s = 73 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 21) (by decide) (by decide) rfl hyp cert_l1_73_b0 ok_l1_73_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 74 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 22) (by decide) (by decide) rfl hyp cert_l1_74_b0 ok_l1_74_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 85 then
      if hle : s ≤ 79 then
        if hle : s ≤ 76 then
          if hle : s ≤ 75 then
            have hs : s = 75 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 23) (by decide) (by decide) rfl hyp cert_l1_75_b0 ok_l1_75_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 76 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 24) (by decide) (by decide) rfl hyp cert_l1_76_b0 ok_l1_76_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 77 then
            have hs : s = 77 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 25) (by decide) (by decide) rfl hyp cert_l1_77_b0 ok_l1_77_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 78 then
              have hs : s = 78 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 26) (by decide) (by decide) rfl hyp cert_l1_78_b0 ok_l1_78_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 79 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 27) (by decide) (by decide) rfl hyp cert_l1_79_b0 ok_l1_79_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 82 then
          if hle : s ≤ 80 then
            have hs : s = 80 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 28) (by decide) (by decide) rfl hyp cert_l1_80_b0 ok_l1_80_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 81 then
              have hs : s = 81 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 29) (by decide) (by decide) rfl hyp cert_l1_81_b0 ok_l1_81_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 82 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 30) (by decide) (by decide) rfl hyp cert_l1_82_b0 ok_l1_82_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 83 then
            have hs : s = 83 := by omega
            subst hs
            exact log_bound_of_anbox_ge (m_split := 31) (by decide) (by decide) rfl hyp cert_l1_83_b0 ok_l1_83_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 84 then
              have hs : s = 84 := by omega
              subst hs
              exact log_bound_of_anbox_ge (m_split := 32) (by decide) (by decide) rfl hyp cert_l1_84_b0 ok_l1_84_b0 (by decide) rfl rfl hlgsLo hlgsHi (by decide)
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
          exact w6_l2_dw5_s97 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 98 then
            have hs : s = 98 := by omega
            subst hs
            exact w6_l2_dw5_s98 hyp hlgsLo hlgsHi
          else
            have hs : s = 99 := by omega
            subst hs
            exact w6_l2_dw5_s99 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 101 then
          if hle : s ≤ 100 then
            have hs : s = 100 := by omega
            subst hs
            exact w6_l2_dw5_s100 hyp hlgsLo hlgsHi
          else
            have hs : s = 101 := by omega
            subst hs
            exact w6_l2_dw5_s101 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 102 then
            have hs : s = 102 := by omega
            subst hs
            exact w6_l2_dw5_s102 hyp hlgsLo hlgsHi
          else
            have hs : s = 103 := by omega
            subst hs
            exact w6_l2_dw5_s103 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 106 then
        if hle : s ≤ 104 then
          have hs : s = 104 := by omega
          subst hs
          exact w6_l2_dw5_s104 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 105 then
            have hs : s = 105 := by omega
            subst hs
            exact w6_l2_dw5_s105 hyp hlgsLo hlgsHi
          else
            have hs : s = 106 := by omega
            subst hs
            exact w6_l2_dw5_s106 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 108 then
          if hle : s ≤ 107 then
            have hs : s = 107 := by omega
            subst hs
            exact w6_l2_dw5_s107 hyp hlgsLo hlgsHi
          else
            have hs : s = 108 := by omega
            subst hs
            exact w6_l2_dw5_s108 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 109 then
            have hs : s = 109 := by omega
            subst hs
            exact w6_l2_dw5_s109 hyp hlgsLo hlgsHi
          else
            have hs : s = 110 := by omega
            subst hs
            exact w6_l2_dw5_s110 hyp hlgsLo hlgsHi
  else
    if hle : s ≤ 117 then
      if hle : s ≤ 113 then
        if hle : s ≤ 111 then
          have hs : s = 111 := by omega
          subst hs
          exact w6_l2_dw5_s111 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 112 then
            have hs : s = 112 := by omega
            subst hs
            exact w6_l2_dw5_s112 hyp hlgsLo hlgsHi
          else
            have hs : s = 113 := by omega
            subst hs
            exact w6_l2_dw5_s113 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 115 then
          if hle : s ≤ 114 then
            have hs : s = 114 := by omega
            subst hs
            exact w6_l2_dw5_s114 hyp hlgsLo hlgsHi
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
