import Submission.Bkz.BkzSlideDualCutFast

/-!
# FP-SlideDual-96 Root-Cached Cut-Tree Verifier (`FPSlideDualCutFast`)

Extends `HermiteSVP.Bkz.SlideDualCutFast` with:
1. `LO_SHIFT_MIN_FP := 393000000` (`exp((536870912 - 393000000) / 2^24) < 5305 ≤ 73^2 = 5329`),
   covering the full `60 → 96` and `62 → 96` Level-2 polytopes (`min loShift = 393,895,182`).
2. `checkFastSlideDualBundleFP`: exact kernel-checked `Bool` verifier matching
   `FPSlideDualCerts30`, `FPSlideDualCerts60`, `FPSlideDualCerts60CutA`, `FPSlideDualCerts60CutB`.
3. `fastCutBundleFP_to_provider`: proves both:
   - `∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3`,
   - `∀ j < s, (1 : ℝ) / 73 ^ 2 ≤ gsRatio j`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

namespace HermiteSVP.Gen.FPSlideDualCutFast

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.SlideDualFastCheck
open HermiteSVP.Bkz.SlideDualCutTree HermiteSVP.Bkz.SlideDualCutFast

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_blt_true' {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

/-- `exp((536870912 - 393000000) / 2^24) = exp(143870912 / 16777216) ≈ 5304.60 ≤ 5329 = 73^2`. -/
theorem exp_le_73sq_fast (x : ℝ) (hx : x ≤ (143870912 : ℝ) / 16777216) :
    Real.exp x ≤ 73 ^ 2 := by
  have hx' : x ≤ ((143870912 : Rat) / 16777216 : Rat) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using hx
  have h1 : Real.exp x ≤ Real.exp (((143870912 : Rat) / 16777216 : Rat) : ℝ) :=
    Real.exp_le_exp.mpr hx'
  have h2 := exp_le_expUpperRat (by norm_num : (0 : Rat) ≤ (143870912 : Rat) / 16777216)
    10 4 (by omega) (by norm_num)
  have h3 : expUpperRat 10 4 ((143870912 : Rat) / 16777216) ≤ (5329 : Rat) := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h3R : (expUpperRat 10 4 ((143870912 : Rat) / 16777216) : ℝ) ≤ (5329 : ℝ) := by
    exact_mod_cast h3
  have h4 : (5329 : ℝ) = 73 ^ 2 := by norm_num
  linarith

/-- For any `c ≥ 1`, `θ_3(c) ≤ 1 + 2 e^{-1} / (1 - e^{-3}) < 3`. -/
theorem theta3_le_three_of_ge_one {c : ℝ} (hc : 1 ≤ c) : theta3 c ≤ 3 := by
  have hc0 : 0 < c := by linarith
  have hmono : theta3 c ≤ theta3 1 := theta3_antitone (by norm_num) hc
  have hdir := theta3_le_direct (by norm_num : (0 : ℝ) < 1)
  have he1 : Real.exp (-1 : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [Real.exp_neg]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith)
  have he3 : Real.exp (-3 : ℝ) ≤ (1 : ℝ) / 8 := by
    rw [show (-3 : ℝ) = (-1 : ℝ) + (-1 : ℝ) + (-1 : ℝ) by ring, Real.exp_add, Real.exp_add]
    have hnn : 0 ≤ Real.exp (-1 : ℝ) := (Real.exp_pos _).le
    nlinarith
  have hden_pos : (0 : ℝ) < 1 - Real.exp (-3 : ℝ) := by linarith
  have hdiv : 2 * Real.exp (-1 : ℝ) / (1 - Real.exp (-3 : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ hden_pos]; linarith
  linarith

/-! ## Section 1: FP Root-Box Checker (`LO_SHIFT_MIN = 393000000`) & Bundle Verifier -/

def checkRootBoxListFP (s β₁ pbCap slackNat dBox : Nat) : Nat → List FastRootBound → Bool
  | _, [] => true
  | j, rb :: rest =>
      Nat.ble 393000000 rb.loShift &&
      checkRootLo s β₁ pbCap slackNat dBox j rb.loShift rb.loW &&
      checkRootHi s β₁ pbCap slackNat dBox j rb.hiShift rb.hiW &&
      checkRootBoxListFP s β₁ pbCap slackNat dBox (Nat.add j 1) rest

def checkTreeCLe50 : FastSlideDualCutTree → Bool
  | .leaf cert => Nat.ble cert.c 50
  | .split _ _ leT geT => checkTreeCLe50 leT && checkTreeCLe50 geT

def checkFastSlideDualBundleFP (s β₁ pbCap slackNat nodeCap : Nat) (b : FastSlideDualBundle) : Bool :=
  Nat.ble 1 s && Nat.ble s 148 &&
  Nat.blt 0 b.dRootBox &&
  Nat.beq b.rootBox.length (Nat.sub s 1) &&
  checkRootBoxListFP s β₁ pbCap slackNat b.dRootBox 1 b.rootBox &&
  checkFastSlideDualCutTree s β₁ pbCap slackNat nodeCap b.rootBox [] b.tree

/-! ## Section 2: Soundness Proofs -/

private theorem lll_tele_le_fp {s : Nat} {d : Nat → ℝ}
    (hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (5051776 : ℝ) / 16777216) :
    ∀ (k a : Nat), a + k < s → d a - d (a + k) ≤ ((k : Nat) : ℝ) * 5051776 / 16777216
  | 0, _, _ => by simp
  | k + 1, a, h => by
      have ih := lll_tele_le_fp hlll k a (by omega)
      have hstep := hlll (a + k) (by omega)
      have heq : a + (k + 1) = (a + k) + 1 := by omega
      rw [heq]; push_cast; linarith

private theorem lll_tele_sub_fp {s : Nat} {d : Nat → ℝ}
    (hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (5051776 : ℝ) / 16777216)
    {a b : Nat} (hab : a ≤ b) (hbs : b < s) :
    d a - d b ≤ (((b - a : Nat) : ℝ) * 5051776) / 16777216 := by
  have h := lll_tele_le_fp hlll (b - a) a (by omega)
  rwa [show a + (b - a) = b by omega] at h

private theorem cutsHold_listGetCut_fp {s : Nat} {d : Nat → ℝ} :
    ∀ (cuts : List (Nat × Bool × Nat)) (k : Nat) (c : Nat × Bool × Nat),
      CutsHold s d cuts →
      listGetCut k cuts = some c →
      1 ≤ c.1 ∧ c.1 < s ∧
        (if c.2.1 then d c.1 ≤ ((c.2.2 : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
         else ((c.2.2 : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d c.1)
  | [], _, _, _, h => by simp [listGetCut] at h
  | x :: rest, 0, c, hcuts, h => by
      simp only [listGetCut, Option.some.injEq] at h
      subst h
      exact ⟨hcuts.1, hcuts.2.1, hcuts.2.2.1⟩
  | _ :: rest, k + 1, c, hcuts, h =>
      cutsHold_listGetCut_fp rest k c hcuts.2.2.2 h

private theorem checkRootLo_sound_fp {s β₁ pbCap slackNat dBox j loShift : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfileCap s β₁ pbCap slackNat d) (hdBox : 0 < dBox) (hj1 : 1 ≤ j) (hjs : j < s)
    (w : RootBoundWitness) (hchk : checkRootLo s β₁ pbCap slackNat dBox j loShift w = true) :
    ((loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d j := by
  cases w with
  | lllZero =>
    unfold checkRootLo at hchk
    simp only [nat_add_eq, nat_mul_eq] at hchk
    have hle : loShift + j * 5051776 ≤ CUT_SHIFT := Nat.le_of_ble_eq_true hchk
    have hleR : (loShift : ℝ) + (j : ℝ) * 5051776 ≤ (CUT_SHIFT : ℝ) := by exact_mod_cast hle
    have htele := lll_tele_sub_fp hprof.hlll (Nat.zero_le j) hjs
    simp only [hprof.hd0, Nat.sub_zero, zero_sub] at htele
    linarith
  | tele t0 vP0 vPb mD =>
    unfold checkRootLo at hchk
    simp only [nat_mul_eq] at hchk
    have ht := slideCutTeleCheckNat_sound hprof (cuts := []) trivial dBox (.unitNeg j) t0 vP0 vPb mD []
      (dBox * CUT_SHIFT) (dBox * loShift) hchk
    have hsum : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitNeg j) 1 i * d i = -d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot
    rw [hsum] at ht
    have hdBoxR : (0 : ℝ) < (dBox : ℝ) := by exact_mod_cast hdBox
    push_cast at ht
    nlinarith [show ((dBox : ℝ) * (CUT_SHIFT : ℝ) - (dBox : ℝ) * (loShift : ℝ)) / 16777216 =
      (dBox : ℝ) * (((CUT_SHIFT : ℝ) - (loShift : ℝ)) / 16777216) by ring]

private theorem checkRootHi_sound_fp {s β₁ pbCap slackNat dBox j hiShift : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfileCap s β₁ pbCap slackNat d) (hdBox : 0 < dBox) (hj1 : 1 ≤ j) (hjs : j < s)
    (w : RootBoundWitness) (hchk : checkRootHi s β₁ pbCap slackNat dBox j hiShift w = true) :
    d j ≤ ((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
  cases w with
  | lllZero =>
    unfold checkRootHi at hchk
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
    have hle : CUT_SHIFT + (s - 1 - j) * 5051776 ≤ hiShift := Nat.le_of_ble_eq_true hchk
    have hleR : (CUT_SHIFT : ℝ) + ((s - 1 - j : Nat) : ℝ) * 5051776 ≤ (hiShift : ℝ) := by exact_mod_cast hle
    have htele := lll_tele_sub_fp hprof.hlll (show j ≤ s - 1 by omega) (by omega)
    have htrim := hprof.htrim
    linarith
  | tele t0 vP0 vPb mD =>
    unfold checkRootHi at hchk
    simp only [nat_mul_eq] at hchk
    have ht := slideCutTeleCheckNat_sound hprof (cuts := []) trivial dBox (.unitPos j) t0 vP0 vPb mD []
      (dBox * hiShift) (dBox * CUT_SHIFT) hchk
    have hsum : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitPos j) 1 i * d i = d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot
    rw [hsum] at ht
    have hdBoxR : (0 : ℝ) < (dBox : ℝ) := by exact_mod_cast hdBox
    push_cast at ht
    nlinarith [show ((dBox : ℝ) * (hiShift : ℝ) - (dBox : ℝ) * (CUT_SHIFT : ℝ)) / 16777216 =
      (dBox : ℝ) * (((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) by ring]

private lemma checkRootBoxListFP_getElem {s β₁ pbCap slackNat dBox : Nat} :
    ∀ (j0 : Nat) (l : List FastRootBound),
      checkRootBoxListFP s β₁ pbCap slackNat dBox j0 l = true →
      ∀ (k : Nat) (hk : k < l.length),
        393000000 ≤ l[k].loShift ∧
        checkRootLo s β₁ pbCap slackNat dBox (j0 + k) l[k].loShift l[k].loW = true ∧
        checkRootHi s β₁ pbCap slackNat dBox (j0 + k) l[k].hiShift l[k].hiW = true
  | _, [], _, _, hk => by simp at hk
  | j0, rb :: rest, h, 0, _ => by
      unfold checkRootBoxListFP at h
      simp only [Bool.and_eq_true] at h
      exact ⟨Nat.le_of_ble_eq_true h.1.1.1, h.1.1.2, h.1.2⟩
  | j0, _ :: rest, h, k + 1, hk => by
      unfold checkRootBoxListFP at h
      simp only [Bool.and_eq_true, nat_add_eq] at h
      have ih := checkRootBoxListFP_getElem (j0 + 1) rest h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private theorem checkLeafLo_sound_fp {s β₁ pbCap slackNat dBox j loShift rootLo : Nat}
    {d : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hprof : SlideDualProfileCap s β₁ pbCap slackNat d) (hcuts : CutsHold s d cuts)
    (hdBox : 0 < dBox) (hj1 : 1 ≤ j) (hjs : j < s)
    (hroot : ((rootLo : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d j)
    (w : LeafBoundWitness) (hchk : checkLeafLo s β₁ pbCap slackNat dBox j loShift rootLo cuts w = true) :
    ((loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d j := by
  cases w with
  | root =>
    unfold checkLeafLo at hchk
    have hle : (loShift : ℝ) ≤ (rootLo : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hchk
    linarith
  | cutLLL idx =>
    dsimp only [checkLeafLo] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | true => rw [hget] at hchk; simp at hchk
      | false =>
        rw [hget] at hchk
        simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
        have hij : i ≤ j := Nat.le_of_ble_eq_true hchk.1
        have hle : loShift + (j - i) * 5051776 ≤ cutNat := Nat.le_of_ble_eq_true hchk.2
        have hleR : (loShift : ℝ) + ((j - i : Nat) : ℝ) * 5051776 ≤ (cutNat : ℝ) := by exact_mod_cast hle
        have hcut := cutsHold_listGetCut_fp cuts idx (i, false, cutNat) hcuts hget
        simp only [Bool.false_eq_true, ↓reduceIte] at hcut
        have htele := lll_tele_sub_fp hprof.hlll hij hjs
        linarith [hcut.2.2]
  | tele t0 vP0 vPb mD mC =>
    unfold checkLeafLo at hchk
    simp only [nat_mul_eq] at hchk
    have ht := slideCutTeleCheckNat_sound hprof hcuts dBox (.unitNeg j) t0 vP0 vPb mD mC
      (dBox * CUT_SHIFT) (dBox * loShift) hchk
    have hsum : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitNeg j) 1 i * d i = -d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot
    rw [hsum] at ht
    have hdBoxR : (0 : ℝ) < (dBox : ℝ) := by exact_mod_cast hdBox
    push_cast at ht
    nlinarith [show ((dBox : ℝ) * (CUT_SHIFT : ℝ) - (dBox : ℝ) * (loShift : ℝ)) / 16777216 =
      (dBox : ℝ) * (((CUT_SHIFT : ℝ) - (loShift : ℝ)) / 16777216) by ring]

private theorem checkLeafHi_sound_fp {s β₁ pbCap slackNat dBox j hiShift rootHi : Nat}
    {d : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hprof : SlideDualProfileCap s β₁ pbCap slackNat d) (hcuts : CutsHold s d cuts)
    (hdBox : 0 < dBox) (hj1 : 1 ≤ j) (hjs : j < s)
    (hroot : d j ≤ ((rootHi : ℝ) - (CUT_SHIFT : ℝ)) / 16777216)
    (w : LeafBoundWitness) (hchk : checkLeafHi s β₁ pbCap slackNat dBox j hiShift rootHi cuts w = true) :
    d j ≤ ((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
  cases w with
  | root =>
    unfold checkLeafHi at hchk
    have hle : (rootHi : ℝ) ≤ (hiShift : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hchk
    linarith
  | cutLLL idx =>
    dsimp only [checkLeafHi] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | false => rw [hget] at hchk; simp at hchk
      | true =>
        rw [hget] at hchk
        simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
        have hji : j ≤ i := Nat.le_of_ble_eq_true hchk.1
        have hle : cutNat + (i - j) * 5051776 ≤ hiShift := Nat.le_of_ble_eq_true hchk.2
        have hleR : (cutNat : ℝ) + ((i - j : Nat) : ℝ) * 5051776 ≤ (hiShift : ℝ) := by exact_mod_cast hle
        have hcut := cutsHold_listGetCut_fp cuts idx (i, true, cutNat) hcuts hget
        simp only [↓reduceIte] at hcut
        have htele := lll_tele_sub_fp hprof.hlll hji hcut.2.1
        linarith [hcut.2.2]
  | tele t0 vP0 vPb mD mC =>
    unfold checkLeafHi at hchk
    simp only [nat_mul_eq] at hchk
    have ht := slideCutTeleCheckNat_sound hprof hcuts dBox (.unitPos j) t0 vP0 vPb mD mC
      (dBox * hiShift) (dBox * CUT_SHIFT) hchk
    have hsum : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitPos j) 1 i * d i = d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot
    rw [hsum] at ht
    have hdBoxR : (0 : ℝ) < (dBox : ℝ) := by exact_mod_cast hdBox
    push_cast at ht
    nlinarith [show ((dBox : ℝ) * (hiShift : ℝ) - (dBox : ℝ) * (CUT_SHIFT : ℝ)) / 16777216 =
      (dBox : ℝ) * (((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) by ring]

private lemma checkFastCoordsList_getElem_fp {s β₁ pbCap slackNat : Nat} {cuts : List (Nat × Bool × Nat)}
    {cert : FastSlideDualLeafCert} :
    ∀ (j0 : Nat) (rbs : List FastRootBound) (ccs : List FastCutCoordCert),
      checkFastCoordsList s β₁ pbCap slackNat cuts cert j0 rbs ccs = true →
      ∀ (k : Nat) (hk : k < ccs.length) (hkr : k < rbs.length),
        checkFastCoordAt s β₁ pbCap slackNat cuts cert (j0 + k) rbs[k] ccs[k] = true
  | _, [], [], _, _, hk, _ => by simp at hk
  | _, [], _ :: _, h, _, _, _ => by simp [checkFastCoordsList] at h
  | _, _ :: _, [], h, _, _, _ => by simp [checkFastCoordsList] at h
  | j0, rb :: rbRest, cc :: ccRest, h, 0, _, _ => by
      unfold checkFastCoordsList at h; simp only [Bool.and_eq_true] at h; simpa using h.1
  | j0, _ :: rbRest, _ :: ccRest, h, k + 1, hk, hkr => by
      unfold checkFastCoordsList at h; simp only [Bool.and_eq_true, nat_add_eq] at h
      have ih := checkFastCoordsList_getElem_fp (j0 + 1) rbRest ccRest h.2 k (by simpa using hk) (by simpa using hkr)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma fastAlphaList_getD_fp :
    ∀ (l : List FastCutCoordCert) (k : Nat),
      (fastAlphaList l).getD k 0 = (l[k]?.map (fun cc => cc.alphaNum)).getD 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => fastAlphaList_getD_fp rest k

private lemma fastSumAlphas_eq_fp :
    ∀ (l : List FastCutCoordCert),
      (fastSumAlphas l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ)
  | [] => by simp [fastSumAlphas]
  | cc :: rest => by
      simp only [fastSumAlphas, nat_add_eq, List.length_cons, Finset.sum_range_succ',
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [fastSumAlphas_eq_fp rest]; ring

private lemma fastSumBetas_eq_fp :
    ∀ (l : List FastCutCoordCert),
      (fastSumBetas l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.betaNum)).getD 0 : ℝ)
  | [] => by simp [fastSumBetas]
  | cc :: rest => by
      simp only [fastSumBetas, nat_add_eq, List.length_cons, Finset.sum_range_succ',
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [fastSumBetas_eq_fp rest]; ring

private lemma fastSumLnC_eq_fp :
    ∀ (l : List FastCutCoordCert),
      (fastSumLnC l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => tierLnC24 cc.tier)).getD 0 : ℝ)
  | [] => by simp [fastSumLnC]
  | cc :: rest => by
      simp only [fastSumLnC, nat_add_eq, List.length_cons, Finset.sum_range_succ',
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [fastSumLnC_eq_fp rest]; ring

private lemma sum_Ico_eq_range_shift_fp (n : Nat) (f : Nat → ℝ) :
    ∑ j ∈ Finset.Ico 1 (n + 1), f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]

private lemma prod_le_prod_nn_fp {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))

private theorem checkFastSlideDualLeaf_sound_fp {s β₁ pbCap slackNat nodeCap : Nat}
    {rootBox : List FastRootBound} {cuts : List (Nat × Bool × Nat)} (cert : FastSlideDualLeafCert)
    (hrLen : rootBox.length = s - 1)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfileCap s β₁ pbCap slackNat (fun j => Real.log (gsRatio j)))
    (hroot : ∀ (k : Nat) (hk : k < rootBox.length),
      ((rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216)
    (hcuts : CutsHold s (fun j => Real.log (gsRatio j)) cuts)
    (hc50 : cert.c ≤ 50)
    (hchk : checkFastSlideDualLeaf s β₁ pbCap slackNat nodeCap rootBox cuts cert = true) :
    ∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3 := by
  unfold checkFastSlideDualLeaf at hchk
  simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1_b, hs148_b⟩, hdBox_b⟩, hdMain_b⟩, hsAlpha_b⟩, hcap_b⟩, hlen_b⟩, hcx_b⟩, hln_b⟩, hcoords_b⟩, hmain_b⟩, hexp_b⟩
  have hs1 : 1 ≤ s := Nat.le_of_ble_eq_true hs1_b
  have hs148 : s ≤ 148 := Nat.le_of_ble_eq_true hs148_b
  have hdBox : 0 < cert.dBox := Nat.le_of_ble_eq_true hdBox_b
  have hdMain : 0 < cert.dMain := Nat.le_of_ble_eq_true hdMain_b
  have hsAlpha : 0 < cert.sAlpha := Nat.le_of_ble_eq_true hsAlpha_b
  have hcap : cert.nodeUB ≤ nodeCap := Nat.le_of_ble_eq_true hcap_b
  have hlen : cert.coords.length = s - 1 := Nat.eq_of_beq_eq_true hlen_b
  have hcxN : (cert.c + 5) * 16777216 ≤ cert.xNum24 := Nat.le_of_ble_eq_true hcx_b
  have hln := lnCDivPiCheck_sound hln_b
  have hexp := (expMulCheckNat_sound hexp_b).2.2
  have hc_ge1_nat : 1 ≤ cert.c := by omega
  have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by exact_mod_cast (by omega : 0 < cert.c)
  have hc_ge1 : (1 : ℝ) ≤ (cert.c : ℝ) := by exact_mod_cast hc_ge1_nat
  have hc_le50 : (cert.c : ℝ) ≤ 50 := by exact_mod_cast hc50
  have hdMainR : (0 : ℝ) < (cert.dMain : ℝ) := by exact_mod_cast hdMain
  have hsAlphaR : (0 : ℝ) < (cert.sAlpha : ℝ) := by exact_mod_cast hsAlpha
  set d : Nat → ℝ := fun j => Real.log (gsRatio j)
  have hcoord_all : ∀ j ∈ Finset.Ico 1 s,
      theta3 ((cert.c : ℝ) * gsRatio j) ≤
        Real.exp (((cert.coords[j - 1]?.map (fun cc => tierLnC24 cc.tier)).getD 0 : ℝ) / 16777216) *
          Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2) ∧
      max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤
        ((cert.coords[j - 1]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
        ((cert.coords[j - 1]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) * (cert.lnCDivPiLo : ℝ) /
          ((cert.sAlpha : ℝ) * 16777216) +
        (weightValR (.negList (fastAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjs : j < s := (Finset.mem_Ico.mp hj).2
    have hk_lt : j - 1 < cert.coords.length := by omega
    have hkr_lt : j - 1 < rootBox.length := by omega
    have hget : cert.coords[j - 1]? = some cert.coords[j - 1] := List.getElem?_eq_getElem hk_lt
    set cc := cert.coords[j - 1]
    set rb := rootBox[j - 1]
    have hcc := checkFastCoordsList_getElem_fp 1 rootBox cert.coords hcoords_b (j - 1) hk_lt hkr_lt
    rw [show 1 + (j - 1) = j by omega] at hcc
    unfold checkFastCoordAt at hcc
    simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hcc
    rcases hcc with ⟨⟨⟨⟨⟨⟨hα_b, ⟨hshHi_b, hshLo_b⟩⟩, hlo_b⟩, hhi_b⟩, hL_b⟩, hR_b⟩, hT_b⟩
    have hα_le : cc.alphaNum ≤ cert.sAlpha := Nat.le_of_ble_eq_true hα_b
    have hshHi : cc.hiShift + cert.lnCDivPiHi ≤ 2 * CUT_SHIFT := Nat.le_of_ble_eq_true hshHi_b
    have hshLo : cc.loShift + cert.lnCDivPiLo ≤ 2 * CUT_SHIFT := Nat.le_of_ble_eq_true hshLo_b
    have hrt := hroot (j - 1) hkr_lt
    rw [show j - 1 + 1 = j by omega] at hrt
    have hd_ge : ((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d j :=
      checkLeafLo_sound_fp hprof hcuts hdBox hj1 hjs hrt.1 cc.loW hlo_b
    have hd_le : d j ≤ ((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 :=
      checkLeafHi_sound_fp hprof hcuts hdBox hj1 hjs hrt.2 cc.hiW hhi_b
    set aShift : Nat := 2 * CUT_SHIFT - (cc.hiShift + cert.lnCDivPiHi)
    set bShift : Nat := 2 * CUT_SHIFT - (cc.loShift + cert.lnCDivPiLo)
    set aR : ℝ := ((aShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
    set bR : ℝ := ((bShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
    have haShift_R : (aShift : ℝ) = 2 * (CUT_SHIFT : ℝ) - ((cc.hiShift : ℝ) + (cert.lnCDivPiHi : ℝ)) := by
      dsimp only [aShift]; rw [Nat.cast_sub hshHi]; push_cast; ring
    have hbShift_R : (bShift : ℝ) = 2 * (CUT_SHIFT : ℝ) - ((cc.loShift : ℝ) + (cert.lnCDivPiLo : ℝ)) := by
      dsimp only [bShift]; rw [Nat.cast_sub hshLo]; push_cast; ring
    have ha : aR ≤ Real.log (Real.pi / (cert.c : ℝ)) - d j := by
      dsimp only [aR]; rw [haShift_R]; linarith [hln.2.1]
    have hb : Real.log (Real.pi / (cert.c : ℝ)) - d j ≤ bR := by
      dsimp only [bR]; rw [hbShift_R]; linarith [hln.2.2]
    have hlog_eq : Real.log (Real.pi / ((cert.c : ℝ) * gsRatio j)) = Real.log (Real.pi / (cert.c : ℝ)) - d j := by
      rw [show Real.pi / ((cert.c : ℝ) * gsRatio j) = (Real.pi / (cert.c : ℝ)) / gsRatio j by ring,
        Real.log_div (div_pos Real.pi_pos hc_pos).ne' (hpos j hjs).ne']
    have hth : theta3 ((cert.c : ℝ) * gsRatio j) ≤
        Real.exp ((tierLnC24 cc.tier : ℝ) / 16777216) *
          Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2) := by
      rw [← hlog_eq]
      refine theta3_le_exp_tier (mul_pos hc_pos (hpos j hjs)) cc.tier ?_
      rw [hlog_eq]
      match htier : cc.tier with
      | 2 =>
        rw [htier] at hT_b; simp only [Bool.or_eq_true] at hT_b
        rcases hT_b with h1 | h2
        · left
          have h1R : (bShift : ℝ) + (LOG3_HI24 : ℝ) ≤ (CUT_SHIFT : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h1
          dsimp only [bR] at hb; linarith
        · right
          have h2R : (CUT_SHIFT : ℝ) + (LOG3_HI24 : ℝ) ≤ (aShift : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h2
          dsimp only [aR] at ha; linarith
      | 1 =>
        rw [htier] at hT_b; simp only [Bool.or_eq_true] at hT_b
        rcases hT_b with h1 | h2
        · left
          have h1R : (bShift : ℝ) + (LOG2_HI24 : ℝ) ≤ (CUT_SHIFT : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h1
          dsimp only [bR] at hb; linarith
        · right
          have h2R : (CUT_SHIFT : ℝ) + (LOG2_HI24 : ℝ) ≤ (aShift : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h2
          dsimp only [aR] at ha; linarith
      | 0 => trivial
      | _ + 3 => trivial
    set αR : ℝ := (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ)
    set βR : ℝ := (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216)
    have hα0 : 0 ≤ αR := by positivity
    have hα1 : αR ≤ 1 := (div_le_one hsAlphaR).mpr (by exact_mod_cast hα_le)
    have hL_real : 0 ≤ αR * aR + βR := by
      by_cases hlt : aShift < CUT_SHIFT
      · rw [nat_blt_true' hlt] at hL_b
        have hLN := Nat.le_of_ble_eq_true hL_b
        have hLR : (cc.alphaNum : ℝ) * ((CUT_SHIFT : ℝ) - (aShift : ℝ)) ≤ (cc.betaNum : ℝ) := by
          have hc : ((cc.alphaNum * (CUT_SHIFT - aShift) : Nat) : ℝ) ≤ (cc.betaNum : ℝ) := by exact_mod_cast hLN
          rw [Nat.cast_mul, Nat.cast_sub hlt.le] at hc; exact hc
        dsimp only [αR, βR, aR]
        have hden : (0 : ℝ) < (cert.sAlpha : ℝ) * 16777216 := by positivity
        rw [show (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (((aShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) +
              (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) =
            ((cc.betaNum : ℝ) - (cc.alphaNum : ℝ) * ((CUT_SHIFT : ℝ) - (aShift : ℝ))) /
              ((cert.sAlpha : ℝ) * 16777216) by ring]
        exact div_nonneg (by linarith) hden.le
      · have ha_nn : 0 ≤ aR := by
          dsimp only [aR]
          have : (CUT_SHIFT : ℝ) ≤ (aShift : ℝ) := by exact_mod_cast (show CUT_SHIFT ≤ aShift by omega)
          linarith
        have hβ_nn : 0 ≤ βR := by dsimp only [βR]; positivity
        nlinarith
    have hR_real : bR ≤ αR * bR + βR := by
      by_cases hgt : CUT_SHIFT < bShift
      · rw [nat_blt_true' hgt] at hR_b
        have hRN := Nat.le_of_ble_eq_true hR_b
        have hRR : ((cert.sAlpha : ℝ) - (cc.alphaNum : ℝ)) * ((bShift : ℝ) - (CUT_SHIFT : ℝ)) ≤ (cc.betaNum : ℝ) := by
          have hc : (((cert.sAlpha - cc.alphaNum) * (bShift - CUT_SHIFT) : Nat) : ℝ) ≤ (cc.betaNum : ℝ) := by exact_mod_cast hRN
          rw [Nat.cast_mul, Nat.cast_sub hα_le, Nat.cast_sub hgt.le] at hc; exact hc
        dsimp only [αR, βR, bR]
        have hden : (0 : ℝ) < (cert.sAlpha : ℝ) * 16777216 := by positivity
        rw [← sub_nonneg,
          show (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (((bShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) +
                (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
                ((bShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 =
              ((cc.betaNum : ℝ) - ((cert.sAlpha : ℝ) - (cc.alphaNum : ℝ)) * ((bShift : ℝ) - (CUT_SHIFT : ℝ))) /
                ((cert.sAlpha : ℝ) * 16777216) by field_simp [hsAlphaR.ne']; ring]
        exact div_nonneg (by linarith) hden.le
      · have hb_np : bR ≤ 0 := by
          dsimp only [bR]
          have : (bShift : ℝ) ≤ (CUT_SHIFT : ℝ) := by exact_mod_cast (show bShift ≤ CUT_SHIFT by omega)
          linarith
        have hβ_nn : 0 ≤ βR := by dsimp only [βR]; positivity
        nlinarith
    have hmax := max_zero_le_linear_of_bounds ha hb hα0 hα1 hL_real hR_real
    have hlog_step := mul_le_mul_of_nonneg_left hln.2.2 hα0
    have hmw : weightValR (.negList (fastAlphaList cert.coords)) 1 j = -(cc.alphaNum : ℝ) := by
      unfold weightValR; dsimp only []; rw [fastAlphaList_getD_fp, hget]; simp
    refine ⟨by rw [hget]; simpa using hth, ?_⟩
    rw [hget, hmw]; simp only [Option.map_some, Option.getD_some]
    dsimp only [αR, βR] at hmax hlog_step
    linarith [show (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
        (cc.alphaNum : ℝ) * (cert.lnCDivPiLo : ℝ) / ((cert.sAlpha : ℝ) * 16777216) +
        (-(cc.alphaNum : ℝ) * d j) / (cert.sAlpha : ℝ) =
      (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (-(cert.lnCDivPiLo : ℝ) / 16777216) -
        (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * d j +
        (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) by ring]
  let fZ : Nat → ℝ := fun u => if u < s then theta3 ((cert.c : ℝ) * gsRatio u) else 1
  let fP : Nat → ℝ := fun u => (fZ u - 1) / 2
  have hfZ_ge1 : ∀ u, (1 : ℝ) ≤ fZ u := fun u => by
    dsimp only [fZ]; split_ifs with hu
    · exact theta3_ge_one (mul_pos hc_pos (hpos u hu))
    · exact le_rfl
  have hfP_eq : ∀ u < s, (theta3 ((cert.c : ℝ) * gsRatio u) - 1) / 2 ≤ fP u := fun u hu => by
    dsimp only [fP, fZ]; simp [hu]
  have hfZ0_le3 : fZ 0 ≤ 3 := by
    dsimp only [fZ]; rw [ite_eq_left (by omega : 0 < s)]
    have hg0 : gsRatio 0 = 1 := by
      have := congrArg Real.exp hprof.hd0
      rw [Real.exp_log (hpos 0 (by omega)), Real.exp_zero] at this; exact this
    rw [hg0, mul_one]
    exact theta3_le_three_of_ge_one hc_ge1
  have hprod_le :
      (∏ j ∈ Finset.Ico 1 s, fZ j) ≤
        Real.exp ((fastSumLnC cert.coords : ℝ) / 16777216) *
          Real.exp ((∑ j ∈ Finset.Ico 1 s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
    have hpt : ∀ j ∈ Finset.Ico 1 s, fZ j ≤
        Real.exp (((cert.coords[j - 1]?.map (fun cc => tierLnC24 cc.tier)).getD 0 : ℝ) / 16777216) *
          Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2) := fun j hj => by
      dsimp only [fZ]; rw [ite_eq_left (Finset.mem_Ico.mp hj).2]
      exact (hcoord_all j hj).1
    have h1 := prod_le_prod_nn_fp (Finset.Ico 1 s) (fun j _ => by linarith [hfZ_ge1 j]) hpt
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_div] at h1
    have hsumC : ∑ j ∈ Finset.Ico 1 s, ((cert.coords[j - 1]?.map (fun cc => tierLnC24 cc.tier)).getD 0 : ℝ) =
        (fastSumLnC cert.coords : ℝ) := by
      rw [show s = (s - 1) + 1 by omega, sum_Ico_eq_range_shift_fp, ← hlen, fastSumLnC_eq_fp]
      exact Finset.sum_congr rfl fun k _ => by simp
    rwa [hsumC] at h1
  have hmain_tele := slideCutTeleCheckNat_sound hprof hcuts cert.dMain (.negList (fastAlphaList cert.coords))
    cert.mainT0 cert.mainP0 cert.mainPb cert.mainD cert.mainC
    (cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * fastSumAlphas cert.coords * cert.lnCDivPiLo)
    (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) + fastSumLnC cert.coords * (2 * cert.sAlpha * cert.dMain) +
      cert.dMain * fastSumBetas cert.coords)
    hmain_b
  have hsum_max :
      ∑ j ∈ Finset.Ico 1 s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤
        ((fastSumBetas cert.coords : ℝ) - (fastSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
          ((cert.sAlpha : ℝ) * 16777216) +
        (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * fastSumAlphas cert.coords * cert.lnCDivPiLo : Nat) : ℝ) -
          ((cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) + fastSumLnC cert.coords * (2 * cert.sAlpha * cert.dMain) +
            cert.dMain * fastSumBetas cert.coords : Nat) : ℝ)) /
          ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) := by
    have h1 := Finset.sum_le_sum fun j hj => (hcoord_all j hj).2
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.sum_mul] at h1
    have hbeta_eq : ∑ j ∈ Finset.Ico 1 s, ((cert.coords[j - 1]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) =
        (fastSumBetas cert.coords : ℝ) := by
      rw [show s = (s - 1) + 1 by omega, sum_Ico_eq_range_shift_fp, ← hlen, fastSumBetas_eq_fp]
      exact Finset.sum_congr rfl fun k _ => by simp
    have halpha_eq : ∑ j ∈ Finset.Ico 1 s, ((cert.coords[j - 1]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) =
        (fastSumAlphas cert.coords : ℝ) := by
      rw [show s = (s - 1) + 1 by omega, sum_Ico_eq_range_shift_fp, ← hlen, fastSumAlphas_eq_fp]
      exact Finset.sum_congr rfl fun k _ => by simp
    have hmain_div :
        (∑ j ∈ Finset.Ico 1 s, weightValR (.negList (fastAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) ≤
          (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * fastSumAlphas cert.coords * cert.lnCDivPiLo : Nat) : ℝ) -
            ((cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) + fastSumLnC cert.coords * (2 * cert.sAlpha * cert.dMain) +
              cert.dMain * fastSumBetas cert.coords : Nat) : ℝ)) /
            ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) := by
      have hdiv1 := div_le_div_of_nonneg_right hmain_tele (by positivity : (0 : ℝ) ≤ (cert.sAlpha : ℝ) * (cert.dMain : ℝ))
      have hlhs_eq : ((cert.dMain : ℝ) * ∑ j ∈ Finset.Ico 1 s, weightValR (.negList (fastAlphaList cert.coords)) 1 j * d j) /
          ((cert.sAlpha : ℝ) * (cert.dMain : ℝ)) =
        (∑ j ∈ Finset.Ico 1 s, weightValR (.negList (fastAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) := by
        field_simp [hdMainR.ne', hsAlphaR.ne']
      rw [hlhs_eq] at hdiv1; convert hdiv1 using 1; ring
    rw [hbeta_eq, halpha_eq] at h1
    linarith [show ((fastSumBetas cert.coords : ℝ) - (fastSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
        ((cert.sAlpha : ℝ) * 16777216) =
      (fastSumBetas cert.coords : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
        (fastSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ) / ((cert.sAlpha : ℝ) * 16777216) by ring]
  have htot_real :
      (cert.c : ℝ) + (fastSumLnC cert.coords : ℝ) / 16777216 +
        (∑ j ∈ Finset.Ico 1 s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2 ≤
      (cert.xNum24 : ℝ) / 16777216 := by
    push_cast at hsum_max
    have halg :
        (cert.c : ℝ) + (fastSumLnC cert.coords : ℝ) / 16777216 +
          (((fastSumBetas cert.coords : ℝ) - (fastSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
              ((cert.sAlpha : ℝ) * 16777216) +
            (((cert.xNum24 : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
                (cert.dMain : ℝ) * (fastSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) -
              ((cert.c : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) +
                (fastSumLnC cert.coords : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
                (cert.dMain : ℝ) * (fastSumBetas cert.coords : ℝ))) /
              ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216)) / 2 =
        (cert.xNum24 : ℝ) / 16777216 := by
      field_simp [hsAlphaR.ne', hdMainR.ne']; ring
    linarith
  have hprod_exp : Real.exp (cert.c : ℝ) * ∏ j ∈ Finset.Ico 1 s, fZ j ≤
      Real.exp ((cert.xNum24 : ℝ) / 16777216) := by
    calc Real.exp (cert.c : ℝ) * ∏ j ∈ Finset.Ico 1 s, fZ j
        ≤ Real.exp (cert.c : ℝ) * (Real.exp ((fastSumLnC cert.coords : ℝ) / 16777216) *
            Real.exp ((∑ j ∈ Finset.Ico 1 s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = Real.exp ((cert.c : ℝ) + (fastSumLnC cert.coords : ℝ) / 16777216 +
            (∑ j ∈ Finset.Ico 1 s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
          rw [Real.exp_add, Real.exp_add, mul_assoc]
      _ ≤ Real.exp ((cert.xNum24 : ℝ) / 16777216) := Real.exp_le_exp.mpr htot_real
  have hcxR : (cert.c : ℝ) + 5 ≤ (cert.xNum24 : ℝ) / 16777216 := by
    have h : (((cert.c + 5) * 16777216 : Nat) : ℝ) ≤ (cert.xNum24 : ℝ) := by exact_mod_cast hcxN
    push_cast at h; linarith
  have hnode_le : Real.exp (cert.c : ℝ) * chernoffSR fZ fP (s - 1) ≤ (cert.nodeUB : ℝ) := by
    have h1 := exp_mul_chernoffSR_le_half_succ hs1 hs148 hcxR hfZ_ge1 hprod_exp
    have h2 : (((s + 1 : Nat) : ℝ) / 2) * Real.exp ((cert.xNum24 : ℝ) / 16777216) ≤ (cert.nodeUB : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp
      push_cast at hexp ⊢; linarith
    exact h1.trans h2
  exact ⟨{
    c := (cert.c : ℝ)
    hc_pos := hc_pos
    fZ := fZ
    fP := fP
    hfZ_nn := fun u => by linarith [hfZ_ge1 u]
    hfP_nn := fun u => by dsimp only [fP]; linarith [hfZ_ge1 u]
    hfZ := fun u hu => by dsimp only [fZ]; simp [hu]
    hfP := hfP_eq
    nodeUB := cert.nodeUB
    hnodeUB := hnode_le
  }, hcap, hc_ge1, hc_le50, hfZ0_le3⟩

private theorem checkFastSlideDualCutTree_sound_fp {s β₁ pbCap slackNat nodeCap : Nat}
    {rootBox : List FastRootBound} (hrLen : rootBox.length = s - 1)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfileCap s β₁ pbCap slackNat (fun j => Real.log (gsRatio j)))
    (hroot : ∀ (k : Nat) (hk : k < rootBox.length),
      ((rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) :
    ∀ (cuts : List (Nat × Bool × Nat)) (tree : FastSlideDualCutTree),
      CutsHold s (fun j => Real.log (gsRatio j)) cuts →
      checkTreeCLe50 tree = true →
      checkFastSlideDualCutTree s β₁ pbCap slackNat nodeCap rootBox cuts tree = true →
      ∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3
  | cuts, .leaf cert, hcuts, hc50, hchk =>
      checkFastSlideDualLeaf_sound_fp cert hrLen hpos hprof hroot hcuts
        (Nat.le_of_ble_eq_true hc50) hchk
  | cuts, .split j cutNat leT geT, hcuts, hc50, hchk => by
      unfold checkFastSlideDualCutTree at hchk
      unfold checkTreeCLe50 at hc50
      simp only [Bool.and_eq_true] at hchk hc50
      rcases hchk with ⟨⟨⟨hj1_b, hjs_b⟩, hle_b⟩, hge_b⟩
      have hj1 : 1 ≤ j := Nat.le_of_ble_eq_true hj1_b
      have hjs : j < s := Nat.le_of_ble_eq_true hjs_b
      rcases le_total (Real.log (gsRatio j)) (((cutNat : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) with hle | hge
      · exact checkFastSlideDualCutTree_sound_fp hrLen hpos hprof hroot ((j, true, cutNat) :: cuts) leT
          ⟨hj1, hjs, by simpa using hle, hcuts⟩ hc50.1 hle_b
      · exact checkFastSlideDualCutTree_sound_fp hrLen hpos hprof hroot ((j, false, cutNat) :: cuts) geT
          ⟨hj1, hjs, by simpa using hge, hcuts⟩ hc50.2 hge_b

/-- **Master `FastSlideDualBundle` FP Soundness Theorem**:
any passing `checkFastSlideDualBundleFP s β₁ pbCap 168621 nodeCap bundle = true` (with `checkTreeCLe50`)
yields both a bounded-`c` `ChernoffProfile s gsRatio` (`nodeUB ≤ nodeCap`, `c ∈ [1, 50]`, `fZ 0 ≤ 3`)
and the uniform GS lower bound `∀ j < s, 1 / 73^2 ≤ gsRatio j`! -/
theorem fastCutBundleFP_to_provider {s β₁ pbCap nodeCap : Nat} (b : FastSlideDualBundle)
    (hchk : checkFastSlideDualBundleFP s β₁ pbCap 168621 nodeCap b = true)
    (hc50 : checkTreeCLe50 b.tree = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfileCap s β₁ pbCap 168621 (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 73 ^ 2 ≤ gsRatio j) := by
  unfold checkFastSlideDualBundleFP at hchk
  simp only [Bool.and_eq_true, nat_sub_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hs1_b, _⟩, hdRoot_b⟩, hrLen_b⟩, hrb_b⟩, htree_b⟩
  have hs1 : 1 ≤ s := Nat.le_of_ble_eq_true hs1_b
  have hdRoot : 0 < b.dRootBox := Nat.le_of_ble_eq_true hdRoot_b
  have hrLen : b.rootBox.length = s - 1 := Nat.eq_of_beq_eq_true hrLen_b
  have hroot_all : ∀ (k : Nat) (hk : k < b.rootBox.length),
      393000000 ≤ b.rootBox[k].loShift ∧
      ((b.rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((b.rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
    intro k hk
    have hget := checkRootBoxListFP_getElem 1 b.rootBox hrb_b k hk
    rw [show 1 + k = k + 1 by omega] at hget
    exact ⟨hget.1,
      checkRootLo_sound_fp hprof hdRoot (by omega) (by omega) b.rootBox[k].loW hget.2.1,
      checkRootHi_sound_fp hprof hdRoot (by omega) (by omega) b.rootBox[k].hiW hget.2.2⟩
  refine ⟨checkFastSlideDualCutTree_sound_fp hrLen hpos hprof
      (fun k hk => ⟨(hroot_all k hk).2.1, (hroot_all k hk).2.2⟩) [] b.tree trivial hc50 htree_b, ?_⟩
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    have hd0 : Real.log (gsRatio 0) = 0 := hprof.hd0
    have hg0 : gsRatio 0 = 1 := by
      have := congrArg Real.exp hd0
      rw [Real.exp_log (hpos 0 hj), Real.exp_zero] at this; exact this
    rw [hg0]; norm_num
  · have hk : j - 1 < b.rootBox.length := by omega
    have hr := hroot_all (j - 1) hk
    rw [show j - 1 + 1 = j by omega] at hr
    have hneg_le : -Real.log (gsRatio j) ≤ (143870912 : ℝ) / 16777216 := by
      have hloR : (393000000 : ℝ) ≤ (b.rootBox[j - 1].loShift : ℝ) := by exact_mod_cast hr.1
      have hshR : (CUT_SHIFT : ℝ) = 536870912 := by unfold CUT_SHIFT; norm_num
      linarith [hr.2.1]
    have hexp73 := exp_le_73sq_fast (-Real.log (gsRatio j)) hneg_le
    rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp73
    have hgpos := hpos j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 73 ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp73 hgpos.le
    rw [mul_inv_cancel₀ hgpos.ne'] at hmul; linarith

/-- Provider interface for `FP-SlideDual-96`: covers `β₁ < s ≤ sMax` with bounded `c ∈ [1, 50]`. -/
structure FPSlideDualCertProvider (β₁ pbCap sMax nodeCap : Nat) : Prop where
  provide : ∀ (s : Nat) (gsRatio : Nat → ℝ),
    β₁ < s → s ≤ sMax →
    (∀ j < s, 0 < gsRatio j) →
    SlideDualProfileCap s β₁ pbCap 168621 (fun j => Real.log (gsRatio j)) →
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 73 ^ 2 ≤ gsRatio j)

end HermiteSVP.Gen.FPSlideDualCutFast
