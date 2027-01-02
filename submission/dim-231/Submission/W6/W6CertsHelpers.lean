import Submission.W6.W6MathBase

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.W6.CertsBase

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase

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

end HermiteSVP.W6.CertsBase
