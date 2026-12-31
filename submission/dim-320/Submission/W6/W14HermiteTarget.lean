import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 320` Hermite Multiplier (`gamma = 17807849 / 1000000 = 17.807849`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `96624457` (`gamma_exact = 17.807740 <= 17.807849`).

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W14.HermiteTarget

open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W8.Poly180
open HermiteSVP.W14.SdbkzChord HermiteSVP.W14.OuterSched

def W14_EPS_PRE   : Nat := 1024
def W14_EPS_172   : Nat := 44000
def W14_D_FIN     : Nat := 172
def W14_GAMMA_NUM : Nat := 17807849
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 11 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

/-! ### Section 1: Generic Zero-Division `Nat` Super-Fixed-Point & Perron Contraction Engine -/

private def ListRealBound (S F E : List Nat) (α : ℝ) : Prop :=
  ∀ r, (S.getD r 0 : ℝ) ≤ (F.getD r 0 : ℝ) + α * (E.getD r 0 : ℝ)

private theorem ListRealBound_cons {a f e : Nat} {as fs es : List Nat} {α : ℝ}
    (h0 : (a : ℝ) ≤ (f : ℝ) + α * (e : ℝ)) (htl : ListRealBound as fs es α) :
    ListRealBound (a :: as) (f :: fs) (e :: es) α := by
  intro r
  cases r with
  | zero => simpa [List.getD] using h0
  | succ r' => simpa [List.getD] using htl r'

private theorem ListRealBound_drop {S F E : List Nat} {α : ℝ} (b : Nat)
    (h : ListRealBound S F E α) :
    ListRealBound (S.drop b) (F.drop b) (E.drop b) α := by
  intro r
  have hr := h (b + r)
  simpa [List.getD, List.getElem?_drop] using hr

private theorem ListRealBound_reverse {A F E : List Nat} {α : ℝ} (hα : 0 ≤ α)
    (hAF : A.length = F.length) (hAE : A.length = E.length)
    (h : ListRealBound A F E α) :
    ListRealBound A.reverse F.reverse E.reverse α := by
  intro r
  by_cases hr : r < A.length
  · have hidx : A.length - 1 - r < A.length := by omega
    have h1 : A.reverse.getD r 0 = A.getD (A.length - 1 - r) 0 := by
      simp only [List.getD, List.getElem?_eq_getElem (by simp; omega : r < A.reverse.length),
        List.getElem?_eq_getElem hidx, List.getElem_reverse, Option.getD_some]
    have h2 : F.reverse.getD r 0 = F.getD (A.length - 1 - r) 0 := by
      have hFr : r < F.reverse.length := by simp [← hAF, hr]
      have hFi : A.length - 1 - r < F.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hFr, List.getElem?_eq_getElem hFi,
        List.getElem_reverse, Option.getD_some]
      congr 1; omega
    have h3 : E.reverse.getD r 0 = E.getD (A.length - 1 - r) 0 := by
      have hEr : r < E.reverse.length := by simp [← hAE, hr]
      have hEi : A.length - 1 - r < E.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hEr, List.getElem?_eq_getElem hEi,
        List.getElem_reverse, Option.getD_some]
      congr 1; omega
    rw [h1, h2, h3]
    exact h (A.length - 1 - r)
  · have h0 : A.reverse.getD r 0 = 0 := by
      simp only [List.getD, List.getElem?_eq_none (by simp; omega : A.reverse.length ≤ r), Option.getD_none]
    rw [h0]
    positivity

private theorem nat_div_cast_le (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private def checkFPTail : Nat → List Nat → Nat → List Nat → Bool
  | _, [], _, [_] => true
  | L, c :: cs, fPrev, fCur :: fs =>
    let l1 := Nat.sub L 1
    match Nat.ble (Nat.add (Nat.add (Nat.mul l1 fPrev) l1) (Nat.mul L c)) (Nat.mul L fCur) with
    | true => checkFPTail l1 cs fCur fs
    | false => false
  | _, _, _, _ => false

private def checkFPBulk (b b1 cTerm : Nat) (tailC : List Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, fPrev, fs, _ => checkFPTail b tailC fPrev fs
  | Nat.succ rem, fPrev, fCur :: fs, t :: ts =>
    match Nat.ble (Nat.add (Nat.add (Nat.mul b1 fPrev) t) cTerm) (Nat.mul b fCur) with
    | true => checkFPBulk b b1 cTerm tailC rem fCur fs ts
    | false => false
  | Nat.succ _, _, _, _ => false

private def checkEigenTail (p : Nat) : Nat → List Nat → Nat → List Nat → Bool
  | _, [], _, [_] => true
  | L, _ :: cs, ePrev, eCur :: es =>
    let l1 := Nat.sub L 1
    match Nat.ble (Nat.mul (Nat.mul l1 p) ePrev) (Nat.mul (Nat.mul L p) eCur) with
    | true => checkEigenTail p l1 cs eCur es
    | false => false
  | _, _, _, _ => false

private def checkEigenBulk (b b1p bp q : Nat) (tailC : List Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, ePrev, es, _ => checkEigenTail (Nat.div bp b) b tailC ePrev es
  | Nat.succ rem, ePrev, eCur :: es, t :: ts =>
    match Nat.ble (Nat.add (Nat.mul b1p ePrev) (Nat.mul q t)) (Nat.mul bp eCur) with
    | true => checkEigenBulk b b1p bp q tailC rem eCur es ts
    | false => false
  | Nat.succ _, _, _, _ => false

private theorem perron_step_real {L l1 c prev t fPrev ft fCur ePrev et eCur p q : Nat} {α : ℝ}
    (hL : 0 < L) (_hl1 : l1 = L - 1) (hq : 0 < q) (hα : 0 ≤ α)
    (hprev : (prev : ℝ) ≤ (fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ))
    (ht : (t : ℝ) ≤ (ft : ℝ) + α * (et : ℝ))
    (hfp : l1 * fPrev + ft + l1 + L * c ≤ L * fCur)
    (heig : l1 * p * ePrev + q * et ≤ L * p * eCur) :
    (((l1 * prev + t + l1) / L + c : Nat) : ℝ) ≤
      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiv : (((l1 * prev + t + l1) / L : Nat) : ℝ) ≤ ((l1 * prev + t + l1 : Nat) : ℝ) / (L : ℝ) :=
    nat_div_cast_le _ L hL
  have hfpR : (l1 : ℝ) * (fPrev : ℝ) + (ft : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) ≤ (L : ℝ) * (fCur : ℝ) := by
    exact_mod_cast hfp
  have heigR : (l1 : ℝ) * (p : ℝ) * (ePrev : ℝ) + (q : ℝ) * (et : ℝ) ≤ (L : ℝ) * (p : ℝ) * (eCur : ℝ) := by
    exact_mod_cast heig
  have hmul : (L : ℝ) * ((((l1 * prev + t + l1) / L + c : Nat) : ℝ)) ≤
      (l1 : ℝ) * (prev : ℝ) + (t : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) := by
    have h1 : ((((l1 * prev + t + l1) / L + c : Nat) : ℝ)) ≤
        ((l1 * prev + t + l1 : Nat) : ℝ) / (L : ℝ) + (c : ℝ) := by
      rw [Nat.cast_add]; linarith
    have h2 : (L : ℝ) * (((l1 * prev + t + l1 : Nat) : ℝ) / (L : ℝ) + (c : ℝ)) =
        (l1 : ℝ) * (prev : ℝ) + (t : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) := by
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hL_pos)]; push_cast; ring
    nlinarith
  have hcomb : (l1 : ℝ) * (prev : ℝ) + (t : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) ≤
      (L : ℝ) * ((fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ)) := by
    have h1 : (l1 : ℝ) * (prev : ℝ) ≤ (l1 : ℝ) * ((fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ)) :=
      mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg l1)
    have h2 : (α / (q : ℝ)) * ((l1 : ℝ) * (p : ℝ) * (ePrev : ℝ) + (q : ℝ) * (et : ℝ)) ≤
        (α / (q : ℝ)) * ((L : ℝ) * (p : ℝ) * (eCur : ℝ)) :=
      mul_le_mul_of_nonneg_left heigR (div_nonneg hα (le_of_lt hq_pos))
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hid1 : (l1 : ℝ) * ((fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ)) + ((ft : ℝ) + α * (et : ℝ)) +
        (l1 : ℝ) + (L : ℝ) * (c : ℝ) =
        ((l1 : ℝ) * (fPrev : ℝ) + (ft : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ)) +
        (α / (q : ℝ)) * ((l1 : ℝ) * (p : ℝ) * (ePrev : ℝ) + (q : ℝ) * (et : ℝ)) := by
      field_simp [hq_ne]; ring
    have hid2 : (L : ℝ) * (fCur : ℝ) + (α / (q : ℝ)) * ((L : ℝ) * (p : ℝ) * (eCur : ℝ)) =
        (L : ℝ) * ((fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ)) := by
      field_simp [hq_ne]
    linarith
  nlinarith

private theorem reverseAux_singleton {α : Type _} (x : α) (xs : List α) :
    List.reverseAux [x] xs = x :: xs := rfl

private theorem reverseAux_nil_eq_reverse {α : Type _} (xs : List α) :
    List.reverseAux xs [] = xs.reverse := rfl

private theorem reverseAux_singleton_eq_reverse_cons {α : Type _} (xs : List α) (x : α) :
    List.reverseAux xs [x] = (x :: xs).reverse := rfl

private theorem gsTailRaw_perron (p q : Nat) (hq : 0 < q) (α : ℝ) (hα : 0 ≤ α) :
    ∀ (L : Nat) (cs : List Nat) (prev fPrev ePrev : Nat)
      (rest fRest eRest fs es : List Nat),
      cs.length < L →
      rest.length = fRest.length →
      rest.length = eRest.length →
      ListRealBound (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) ((p : ℝ) / (q : ℝ) * α) →
      checkFPTail L cs fPrev fs = true →
      checkEigenTail p L cs ePrev es = true →
      ListRealBound (gsTailRaw L cs (prev :: rest))
        (List.reverseAux (fPrev :: fRest) fs)
        (List.reverseAux (ePrev :: eRest) es)
        ((p : ℝ) / (q : ℝ) * α)
  | _, [], prev, fPrev, ePrev, rest, fRest, eRest, fs, es, _, hlenF, hlenE, hacc, hfp, heig => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fLast fs' =>
      cases fs' with
      | cons _ _ => simp [checkFPTail] at hfp
      | nil =>
        cases es with
        | nil => simp [checkEigenTail] at heig
        | cons eLast es' =>
          cases es' with
          | cons _ _ => simp [checkEigenTail] at heig
          | nil =>
            unfold gsTailRaw
            rw [reverseAux_nil_eq_reverse, reverseAux_singleton_eq_reverse_cons,
              reverseAux_singleton_eq_reverse_cons]
            have hρ : 0 ≤ (p : ℝ) / (q : ℝ) * α := by positivity
            have h0 : ListRealBound (0 :: prev :: rest) (fLast :: fPrev :: fRest) (eLast :: ePrev :: eRest)
                ((p : ℝ) / (q : ℝ) * α) :=
              ListRealBound_cons (by simp; positivity) hacc
            exact ListRealBound_reverse hρ (by simp [hlenF]) (by simp [hlenE]) h0
  | L, c :: cs, prev, fPrev, ePrev, rest, fRest, eRest, fs, es, hlen, hlenF, hlenE, hacc, hfp, heig => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fCur fs' =>
      cases es with
      | nil => simp [checkEigenTail] at heig
      | cons eCur es' =>
        simp only [checkFPTail] at hfp
        split at hfp
        · rename_i hfp_step
          simp only [checkEigenTail] at heig
          split at heig
          · rename_i heig_step
            have hfp_nat : (L - 1) * fPrev + 0 + (L - 1) + L * c ≤ L * fCur := by
              have h := Nat.le_of_ble_eq_true hfp_step
              change ((L - 1) * fPrev + (L - 1)) + L * c ≤ L * fCur at h
              omega
            have heig_nat : (L - 1) * p * ePrev + q * 0 ≤ L * p * eCur := by
              have h := Nat.le_of_ble_eq_true heig_step
              change ((L - 1) * p) * ePrev ≤ (L * p) * eCur at h
              omega
            have hprev : (prev : ℝ) ≤ (fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ) := by
              simpa [List.getD] using hacc 0
            have hval : ((((L - 1) * prev + 0 + (L - 1)) / L + c : Nat) : ℝ) ≤
                (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) :=
              perron_step_real (by simp at hlen; omega) rfl hq hα hprev (by simp) hfp_nat heig_nat
            have hval' : ((Nat.add (Nat.div (Nat.add (Nat.mul (Nat.sub L 1) prev) (Nat.sub L 1)) L) c : Nat) : ℝ) ≤
                (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := by
              change ((((L - 1) * prev + (L - 1)) / L + c : Nat) : ℝ) ≤ _
              simpa [Nat.add_zero] using hval
            have hacc' := ListRealBound_cons hval' hacc
            simp only [gsTailRaw]
            exact gsTailRaw_perron p q hq α hα (Nat.sub L 1) cs _ fCur eCur
              (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) fs' es'
              (by change cs.length < L - 1; simp at hlen; omega)
              (by simp [hlenF]) (by simp [hlenE]) hacc' hfp heig
          · simp at heig
        · simp at hfp

private theorem gsBulkRaw_perron (b b1 cBulk cTerm b1p bp p q : Nat) (tailC : List Nat)
    (hb : 1 ≤ b) (hb1 : b1 = b - 1) (hcTerm : cTerm = b1 + b * cBulk)
    (hb1p : b1p = b1 * p) (hbp : bp = b * p) (hq : 0 < q)
    (htail : tailC.length < b) (α : ℝ) (hα : 0 ≤ α) :
    ∀ (rem prev fPrev ePrev : Nat) (rest fRest eRest fs es sTail fTail eTail : List Nat),
      rest.length = fRest.length →
      rest.length = eRest.length →
      ListRealBound (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) ((p : ℝ) / (q : ℝ) * α) →
      ListRealBound sTail fTail eTail α →
      checkFPBulk b b1 cTerm tailC rem fPrev fs fTail = true →
      checkEigenBulk b b1p bp q tailC rem ePrev es eTail = true →
      ListRealBound (gsTailRaw b tailC (gsBulkRaw b b1 cBulk rem sTail (prev :: rest)))
        (List.reverseAux (fPrev :: fRest) fs)
        (List.reverseAux (ePrev :: eRest) es)
        ((p : ℝ) / (q : ℝ) * α)
  | 0, prev, fPrev, ePrev, rest, fRest, eRest, fs, es, sTail, fTail, eTail,
      hlenF, hlenE, hacc, _, hfp, heig => by
    simp only [gsBulkRaw, checkFPBulk, checkEigenBulk] at hfp heig ⊢
    have hdiv : Nat.div bp b = p := by
      rw [hbp]; exact Nat.mul_div_cancel_left p (by omega)
    rw [hdiv] at heig
    exact gsTailRaw_perron p q hq α hα b tailC prev fPrev ePrev rest fRest eRest fs es
      htail hlenF hlenE hacc hfp heig
  | Nat.succ rem, prev, fPrev, ePrev, rest, fRest, eRest, fs, es, sTail, fTail, eTail,
      hlenF, hlenE, hacc, htailB, hfp, heig => by
    cases fs with
    | nil => simp [checkFPBulk] at hfp
    | cons fCur fs' =>
      cases fTail with
      | nil => simp [checkFPBulk] at hfp
      | cons ft fts =>
        cases es with
        | nil => simp [checkEigenBulk] at heig
        | cons eCur es' =>
          cases eTail with
          | nil => simp [checkEigenBulk] at heig
          | cons et ets =>
            simp only [checkFPBulk] at hfp
            split at hfp
            · rename_i hfp_step
              simp only [checkEigenBulk] at heig
              split at heig
              · rename_i heig_step
                have hfp_nat : b1 * fPrev + ft + b1 + b * cBulk ≤ b * fCur := by
                  have h := Nat.le_of_ble_eq_true hfp_step
                  change (b1 * fPrev + ft) + cTerm ≤ b * fCur at h
                  omega
                have heig_nat : b1 * p * ePrev + q * et ≤ b * p * eCur := by
                  have h := Nat.le_of_ble_eq_true heig_step
                  change b1p * ePrev + q * et ≤ bp * eCur at h
                  rw [hb1p, hbp] at h; exact h
                have hprev : (prev : ℝ) ≤ (fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ) := by
                  simpa [List.getD] using hacc 0
                cases sTail with
                | nil =>
                  have hval : (((b1 * prev + 0 + b1) / b + cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) :=
                    perron_step_real (by omega) hb1 hq hα hprev (by simp; positivity) hfp_nat heig_nat
                  have hval' : ((Nat.add (Nat.div (Nat.add (Nat.mul b1 prev) b1) b) cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := by
                    change (((b1 * prev + b1) / b + cBulk : Nat) : ℝ) ≤ _
                    simpa [Nat.add_zero] using hval
                  have hacc' := ListRealBound_cons hval' hacc
                  have htailB' : ListRealBound [] fts ets α := fun r => by simp [List.getD]; positivity
                  simp only [gsBulkRaw]
                  exact gsBulkRaw_perron b b1 cBulk cTerm b1p bp p q tailC hb hb1 hcTerm hb1p hbp hq htail α hα
                    rem _ fCur eCur (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) fs' es' [] fts ets
                    (by simp [hlenF]) (by simp [hlenE]) hacc' htailB' hfp heig
                | cons t ts =>
                  have ht : (t : ℝ) ≤ (ft : ℝ) + α * (et : ℝ) := by
                    simpa [List.getD] using htailB 0
                  have hval : (((b1 * prev + t + b1) / b + cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) :=
                    perron_step_real (by omega) hb1 hq hα hprev ht hfp_nat heig_nat
                  have hval' : ((Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul b1 prev) t) b1) b) cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := hval
                  have hacc' := ListRealBound_cons hval' hacc
                  have htailB' : ListRealBound ts fts ets α := fun r => by
                    simpa [List.getD] using htailB (r + 1)
                  simp only [gsBulkRaw]
                  exact gsBulkRaw_perron b b1 cBulk cTerm b1p bp p q tailC hb hb1 hcTerm hb1p hbp hq htail α hα
                    rem _ fCur eCur (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) fs' es' ts fts ets
                    (by simp [hlenF]) (by simp [hlenE]) hacc' htailB' hfp heig
              · simp at heig
            · simp at hfp

private theorem mkTailCRaw_length (epsP : Nat) : ∀ b, 1 ≤ b → (mkTailCRaw epsP b).length = b - 1
  | 0, h => by omega
  | 1, _ => rfl
  | b' + 2, _ => by simp [mkTailCRaw, mkTailCRaw_length epsP (b' + 1) (by omega)]

private theorem gsPrimalTourEps_perron
    {s b epsP s_sub_b b1 cBulk cTerm b1p bp p q : Nat} {tailC : List Nat}
    {f0 e0 : Nat} {fTail eTail : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b)
    (hcTerm : cTerm = b1 + b * cBulk) (hb1p : b1p = b1 * p) (hbp : bp = b * p) (hq : 0 < q)
    (hfp : checkFPBulk b b1 cTerm tailC s_sub_b f0 fTail ((f0 :: fTail).drop b) = true)
    (heig : checkEigenBulk b b1p bp q tailC s_sub_b e0 eTail ((e0 :: eTail).drop b) = true)
    {S : List Nat} {α : ℝ} (hα : 0 ≤ α)
    (hS : ListRealBound S (f0 :: fTail) (e0 :: eTail) α) :
    ListRealBound (gsPrimalTourEps s b epsP S) (f0 :: fTail) (e0 :: eTail) ((p : ℝ) / (q : ℝ) * α) := by
  rw [gsPrimalTourEps_eq_raw hb hbs hsb hb1 hc ht S]
  unfold gsTourRaw
  have htail_len : tailC.length < b := by rw [ht, mkTailCRaw_length epsP b hb]; omega
  have hacc0 : ListRealBound [0] [f0] [e0] ((p : ℝ) / (q : ℝ) * α) := by
    intro r; cases r with
    | zero => simp [List.getD]; positivity
    | succ _ => simp [List.getD]
  have hres := gsBulkRaw_perron b b1 cBulk cTerm b1p bp p q tailC hb hb1 hcTerm hb1p hbp hq htail_len α hα
    s_sub_b 0 f0 e0 [] [] [] fTail eTail (S.drop b) ((f0 :: fTail).drop b) ((e0 :: eTail).drop b)
    rfl rfl hacc0 (ListRealBound_drop b hS) hfp heig
  rw [reverseAux_singleton, reverseAux_singleton] at hres
  exact hres

private theorem runPrimalTours_perron
    {s b epsP s_sub_b b1 cBulk cTerm b1p bp p q : Nat} {tailC : List Nat}
    {f0 e0 : Nat} {fTail eTail : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b)
    (hcTerm : cTerm = b1 + b * cBulk) (hb1p : b1p = b1 * p) (hbp : bp = b * p) (hq : 0 < q)
    (hfp : checkFPBulk b b1 cTerm tailC s_sub_b f0 fTail ((f0 :: fTail).drop b) = true)
    (heig : checkEigenBulk b b1p bp q tailC s_sub_b e0 eTail ((e0 :: eTail).drop b) = true) :
    ∀ (t : Nat) {S : List Nat} {α : ℝ}, 0 ≤ α →
      ListRealBound S (f0 :: fTail) (e0 :: eTail) α →
      ListRealBound (runPrimalTours s b epsP t S) (f0 :: fTail) (e0 :: eTail) (((p : ℝ) / (q : ℝ)) ^ t * α)
  | 0, _, _, _, hS => by simpa [runPrimalTours] using hS
  | t + 1, S, α, hα, hS => by
    unfold runPrimalTours
    have h1 := gsPrimalTourEps_perron hb hbs hsb hb1 hc ht hcTerm hb1p hbp hq hfp heig hα hS
    have h2 := runPrimalTours_perron hb hbs hsb hb1 hc ht hcTerm hb1p hbp hq hfp heig t (by positivity) h1
    have hpow : ((p : ℝ) / (q : ℝ)) ^ t * ((p : ℝ) / (q : ℝ) * α) = ((p : ℝ) / (q : ℝ)) ^ (t + 1) * α := by ring
    rwa [hpow] at h2

private def checkInitBound (D A : Nat) : List Nat → List Nat → List Nat → Bool
  | [], _, _ => true
  | s :: ss, f :: fs, e :: es =>
    match Nat.ble (Nat.mul D s) (Nat.add (Nat.mul D f) (Nat.mul A e)) with
    | true => checkInitBound D A ss fs es
    | false => false
  | _ :: _, _, _ => false

private theorem checkInitBound_sound {D A : Nat} (hD : 0 < D) :
    ∀ (S F E : List Nat), checkInitBound D A S F E = true →
      ListRealBound S F E ((A : ℝ) / (D : ℝ))
  | [], F, E, _ => fun r => by simp [List.getD]; positivity
  | s :: ss, f :: fs, e :: es, h => by
    simp only [checkInitBound] at h
    split at h
    · rename_i hstep
      have hnat : D * s ≤ D * f + A * e := Nat.le_of_ble_eq_true hstep
      have h0 : (s : ℝ) ≤ (f : ℝ) + ((A : ℝ) / (D : ℝ)) * (e : ℝ) := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
        have hR : (D : ℝ) * (s : ℝ) ≤ (D : ℝ) * (f : ℝ) + (A : ℝ) * (e : ℝ) := by exact_mod_cast hnat
        have hR2 : (D : ℝ) * (s : ℝ) ≤ (D : ℝ) * ((f : ℝ) + ((A : ℝ) / (D : ℝ)) * (e : ℝ)) := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hD_pos)]
          exact hR
        nlinarith
      exact ListRealBound_cons h0 (checkInitBound_sound hD ss fs es h)
    · simp at h
  | _ :: _, [], _, h => by simp [checkInitBound] at h
  | _ :: _, _ :: _, [], h => by simp [checkInitBound] at h

private def checkOutBound (D B : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], _ => true
  | f :: fs, e :: es, u :: us =>
    match Nat.ble (Nat.add (Nat.mul D f) (Nat.mul B e)) (Nat.mul D u) with
    | true => checkOutBound D B fs es us
    | false => false
  | _, _, _ => false

private theorem checkOutBound_sound {D B : Nat} (hD : 0 < D) :
    ∀ (F E U : List Nat), checkOutBound D B F E U = true →
      ∀ r, (F.getD r 0 : ℝ) + ((B : ℝ) / (D : ℝ)) * (E.getD r 0 : ℝ) ≤ (U.getD r 0 : ℝ)
  | [], [], U, _ => fun r => by simp [List.getD]
  | f :: fs, e :: es, u :: us, h => by
    simp only [checkOutBound] at h
    split at h
    · rename_i hstep
      have hnat : D * f + B * e ≤ D * u := Nat.le_of_ble_eq_true hstep
      have h0 : (f : ℝ) + ((B : ℝ) / (D : ℝ)) * (e : ℝ) ≤ (u : ℝ) := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
        have hR : (D : ℝ) * (f : ℝ) + (B : ℝ) * (e : ℝ) ≤ (D : ℝ) * (u : ℝ) := by exact_mod_cast hnat
        have hR2 : (D : ℝ) * ((f : ℝ) + ((B : ℝ) / (D : ℝ)) * (e : ℝ)) ≤ (D : ℝ) * (u : ℝ) := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hD_pos)]
          exact hR
        nlinarith
      intro r
      cases r with
      | zero => simpa [List.getD] using h0
      | succ r' => simpa [List.getD] using checkOutBound_sound hD fs es us h r'
    · simp at h
  | [], _ :: _, _, h => by simp [checkOutBound] at h
  | _ :: _, [], _, h => by simp [checkOutBound] at h
  | _ :: _, _ :: _, [], h => by simp [checkOutBound] at h

private theorem perron_stage_le
    {s b epsP s_sub_b b1 cBulk cTerm b1p bp p q D A B t : Nat} {tailC : List Nat}
    {f0 e0 : Nat} {fTail eTail S_in U : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b)
    (hcTerm : cTerm = b1 + b * cBulk) (hb1p : b1p = b1 * p) (hbp : bp = b * p)
    (hq : 0 < q) (hD : 0 < D)
    (hfp : checkFPBulk b b1 cTerm tailC s_sub_b f0 fTail ((f0 :: fTail).drop b) = true)
    (heig : checkEigenBulk b b1p bp q tailC s_sub_b e0 eTail ((e0 :: eTail).drop b) = true)
    (hinit : checkInitBound D A S_in (f0 :: fTail) (e0 :: eTail) = true)
    (hpow : A * p ^ t ≤ B * q ^ t)
    (hout : checkOutBound D B (f0 :: fTail) (e0 :: eTail) U = true) :
    ∀ r ≤ s, (runPrimalTours s b epsP t S_in).getD r 0 ≤ U.getD r 0 := by
  have hS0 := checkInitBound_sound hD S_in (f0 :: fTail) (e0 :: eTail) hinit
  have hSt := runPrimalTours_perron hb hbs hsb hb1 hc ht hcTerm hb1p hbp hq hfp heig t (by positivity) hS0
  have hcoef : ((p : ℝ) / (q : ℝ)) ^ t * ((A : ℝ) / (D : ℝ)) ≤ (B : ℝ) / (D : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hq) t
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hpowR : (A : ℝ) * (p : ℝ) ^ t ≤ (B : ℝ) * (q : ℝ) ^ t := by exact_mod_cast hpow
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (mul_pos hq_pos hD_pos) hD_pos]
    nlinarith
  have houtR := checkOutBound_sound hD (f0 :: fTail) (e0 :: eTail) U hout
  intro r _
  have h1 := hSt r
  have h2 : ((p : ℝ) / (q : ℝ)) ^ t * ((A : ℝ) / (D : ℝ)) * ((e0 :: eTail).getD r 0 : ℝ) ≤
      ((B : ℝ) / (D : ℝ)) * ((e0 :: eTail).getD r 0 : ℝ) :=
    mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
  have h3 := houtR r
  exact_mod_cast (show ((runPrimalTours s b epsP t S_in).getD r 0 : ℝ) ≤ (U.getD r 0 : ℝ) by linarith)

/-! ### Section 2: Pure-`Nat` Super-Fixed-Point Lemma for Stage 1 (`52 × 20`) -/

private theorem gsTailRaw_superFP :
    ∀ (L : Nat) (cs : List Nat) (prev fPrev : Nat) (rest fRest fs : List Nat),
      cs.length < L →
      rest.length = fRest.length →
      (∀ r, (prev :: rest).getD r 0 ≤ (fPrev :: fRest).getD r 0) →
      checkFPTail L cs fPrev fs = true →
      ∀ r, (gsTailRaw L cs (prev :: rest)).getD r 0 ≤ (List.reverseAux (fPrev :: fRest) fs).getD r 0
  | _, [], prev, fPrev, rest, fRest, fs, _, hlenF, hacc, hfp => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fLast fs' =>
      cases fs' with
      | cons _ _ => simp [checkFPTail] at hfp
      | nil =>
        unfold gsTailRaw
        rw [reverseAux_nil_eq_reverse, reverseAux_singleton_eq_reverse_cons]
        have haccR : ListRealBound (0 :: prev :: rest) (fLast :: fPrev :: fRest) (fLast :: fPrev :: fRest) 0 := by
          intro r
          cases r with
          | zero => simp [List.getD]
          | succ r' =>
            have hr := hacc r'
            simpa [List.getD] using (Nat.cast_le (α := ℝ).mpr hr)
        have hrev := ListRealBound_reverse (le_refl 0) (by simp [hlenF]) (by simp [hlenF]) haccR
        intro r
        have hr := hrev r
        simp only [zero_mul, add_zero] at hr
        exact_mod_cast hr
  | L, c :: cs, prev, fPrev, rest, fRest, fs, hlen, hlenF, hacc, hfp => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fCur fs' =>
      simp only [checkFPTail] at hfp
      split at hfp
      · rename_i hfp_step
        have hLpos : 0 < L := by simp at hlen; omega
        have hfp_nat : (L - 1) * fPrev + (L - 1) + L * c ≤ L * fCur := Nat.le_of_ble_eq_true hfp_step
        have hprev : prev ≤ fPrev := by simpa [List.getD] using hacc 0
        have hsum : (L - 1) * prev + (L - 1) + L * c ≤ L * fCur := by
          have := Nat.mul_le_mul_left (L - 1) hprev
          omega
        have hval : ((L - 1) * prev + (L - 1)) / L + c ≤ fCur := by
          rw [← Nat.add_mul_div_left _ _ hLpos]
          exact Nat.le_trans (Nat.div_le_div_right hsum) (by rw [Nat.mul_div_cancel_left _ hLpos])
        have hacc' : ∀ r, (Nat.add (Nat.div (Nat.add (Nat.mul (Nat.sub L 1) prev) (Nat.sub L 1)) L) c :: prev :: rest).getD r 0 ≤
            (fCur :: fPrev :: fRest).getD r 0 := by
          intro r; cases r with
          | zero => change ((L - 1) * prev + (L - 1)) / L + c ≤ fCur; exact hval
          | succ r' => simpa [List.getD] using hacc r'
        simp only [gsTailRaw]
        exact gsTailRaw_superFP (Nat.sub L 1) cs _ fCur (prev :: rest) (fPrev :: fRest) fs'
          (by change cs.length < L - 1; simp at hlen; omega) (by simp [hlenF]) hacc' hfp
      · simp at hfp

private theorem gsBulkRaw_superFP (b b1 cBulk cTerm : Nat) (tailC : List Nat)
    (hb : 1 ≤ b) (hb1 : b1 = b - 1) (hcTerm : cTerm = b1 + b * cBulk) (htail : tailC.length < b) :
    ∀ (rem prev fPrev : Nat) (rest fRest fs sTail fTail : List Nat),
      rest.length = fRest.length →
      (∀ r, (prev :: rest).getD r 0 ≤ (fPrev :: fRest).getD r 0) →
      (∀ r, sTail.getD r 0 ≤ fTail.getD r 0) →
      checkFPBulk b b1 cTerm tailC rem fPrev fs fTail = true →
      ∀ r, (gsTailRaw b tailC (gsBulkRaw b b1 cBulk rem sTail (prev :: rest))).getD r 0 ≤
        (List.reverseAux (fPrev :: fRest) fs).getD r 0
  | 0, prev, fPrev, rest, fRest, fs, _, _, hlenF, hacc, _, hfp => by
    simp only [gsBulkRaw, checkFPBulk] at hfp ⊢
    exact gsTailRaw_superFP b tailC prev fPrev rest fRest fs htail hlenF hacc hfp
  | Nat.succ rem, prev, fPrev, rest, fRest, fs, sTail, fTail, hlenF, hacc, htailLe, hfp => by
    cases fs with
    | nil => simp [checkFPBulk] at hfp
    | cons fCur fs' =>
      cases fTail with
      | nil => simp [checkFPBulk] at hfp
      | cons ft fts =>
        simp only [checkFPBulk] at hfp
        split at hfp
        · rename_i hfp_step
          have hbpos : 0 < b := by omega
          have hfp_nat : b1 * fPrev + ft + b1 + b * cBulk ≤ b * fCur := by
            have h := Nat.le_of_ble_eq_true hfp_step
            change (b1 * fPrev + ft) + cTerm ≤ b * fCur at h
            omega
          have hprev : prev ≤ fPrev := by simpa [List.getD] using hacc 0
          cases sTail with
          | nil =>
            have hsum : b1 * prev + b1 + b * cBulk ≤ b * fCur := by
              have := Nat.mul_le_mul_left b1 hprev
              omega
            have hval : (b1 * prev + b1) / b + cBulk ≤ fCur := by
              rw [← Nat.add_mul_div_left _ _ hbpos]
              exact Nat.le_trans (Nat.div_le_div_right hsum) (by rw [Nat.mul_div_cancel_left _ hbpos])
            have hacc' : ∀ r, (Nat.add (Nat.div (Nat.add (Nat.mul b1 prev) b1) b) cBulk :: prev :: rest).getD r 0 ≤
                (fCur :: fPrev :: fRest).getD r 0 := by
              intro r; cases r with
              | zero => change (b1 * prev + b1) / b + cBulk ≤ fCur; exact hval
              | succ r' => simpa [List.getD] using hacc r'
            simp only [gsBulkRaw]
            exact gsBulkRaw_superFP b b1 cBulk cTerm tailC hb hb1 hcTerm htail
              rem _ fCur (prev :: rest) (fPrev :: fRest) fs' [] fts
              (by simp [hlenF]) hacc' (fun r => by simp [List.getD]) hfp
          | cons t ts =>
            have ht : t ≤ ft := by simpa [List.getD] using htailLe 0
            have hsum : b1 * prev + t + b1 + b * cBulk ≤ b * fCur := by
              have := Nat.mul_le_mul_left b1 hprev
              omega
            have hval : (b1 * prev + t + b1) / b + cBulk ≤ fCur := by
              rw [← Nat.add_mul_div_left _ _ hbpos]
              exact Nat.le_trans (Nat.div_le_div_right hsum) (by rw [Nat.mul_div_cancel_left _ hbpos])
            have hacc' : ∀ r, (Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul b1 prev) t) b1) b) cBulk :: prev :: rest).getD r 0 ≤
                (fCur :: fPrev :: fRest).getD r 0 := by
              intro r; cases r with
              | zero => change (b1 * prev + t + b1) / b + cBulk ≤ fCur; exact hval
              | succ r' => simpa [List.getD] using hacc r'
            have htailLe' : ∀ r, ts.getD r 0 ≤ fts.getD r 0 := fun r => by
              simpa [List.getD] using htailLe (r + 1)
            simp only [gsBulkRaw]
            exact gsBulkRaw_superFP b b1 cBulk cTerm tailC hb hb1 hcTerm htail
              rem _ fCur (prev :: rest) (fPrev :: fRest) fs' ts fts
              (by simp [hlenF]) hacc' htailLe' hfp
        · simp at hfp

private theorem runPrimalTours_mono_same {n β epsP : Nat} (hn : 2 ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180) :
    ∀ (t : Nat) {S1 S2 : List Nat},
      (∀ r ≤ n, S1.getD r 0 ≤ S2.getD r 0) →
      ∀ r ≤ n, (runPrimalTours n β epsP t S1).getD r 0 ≤ (runPrimalTours n β epsP t S2).getD r 0
  | 0, _, _, hle => hle
  | t + 1, _, _, hle =>
    runPrimalTours_mono_same hn hβ2 hβ180 t
      (gsPrimalTourEps_mono hn (le_refl n) hβ2 hβ180 hle).2.2

private theorem runPrimalTours_superFP_of_one {n β epsP : Nat} (hn : 2 ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180)
    {S : List Nat} (h1 : ∀ r ≤ n, (gsPrimalTourEps n β epsP S).getD r 0 ≤ S.getD r 0) :
    ∀ t r, r ≤ n → (runPrimalTours n β epsP t S).getD r 0 ≤ S.getD r 0
  | 0, _, _ => le_refl _
  | t + 1, r, hr =>
    Nat.le_trans
      (runPrimalTours_mono_same hn hβ2 hβ180 t h1 r hr)
      (runPrimalTours_superFP_of_one hn hβ2 hβ180 h1 t r hr)

private theorem runPrimalTours_add (k β epsP t1 t2 : Nat) (S : List Nat) :
    runPrimalTours k β epsP (t1 + t2) S = runPrimalTours k β epsP t2 (runPrimalTours k β epsP t1 S) := by
  induction t1 generalizing S with
  | zero => simp [runPrimalTours]
  | succ n ih => rw [Nat.succ_add, runPrimalTours, runPrimalTours, ih]

/-! ### Section 3: Witness Data -/

private def s0Lit : List Nat :=
[0, 805758272, 1606464768, 2402119488, 3192722432, 3978273600, 4758772992, 5534220608, 6304616448, 7069960512,
  7830252800, 8585493312, 9335682048, 10080819008, 10820904192, 11555937600, 12285919232, 13010849088, 13730727168, 14445553472,
  15155328000, 15860050752, 16559721728, 17254340928, 17943908352, 18628424000, 19307887872, 19982299968, 20651660288, 21315968832,
  21975225600, 22629430592, 23278583808, 23922685248, 24561734912, 25195732800, 25824678912, 26448573248, 27067415808, 27681206592,
  28289945600, 28893632832, 29492268288, 30085851968, 30674383872, 31257864000, 31836292352, 32409668928, 32977993728, 33541266752,
  34099488000, 34652657472, 35200775168, 35743841088, 36281855232, 36814817600, 37342728192, 37865587008, 38383394048, 38896149312,
  39403852800, 39906504512, 40404104448, 40896652608, 41384148992, 41866593600, 42343986432, 42816327488, 43283616768, 43745854272,
  44203040000, 44655173952, 45102256128, 45544286528, 45981265152, 46413192000, 46840067072, 47261890368, 47678661888, 48090381632,
  48497049600, 48898665792, 49295230208, 49686742848, 50073203712, 50454612800, 50830970112, 51202275648, 51568529408, 51929731392,
  52285881600, 52636980032, 52983026688, 53324021568, 53659964672, 53990856000, 54316695552, 54637483328, 54953219328, 55263903552,
  55569536000, 55870116672, 56165645568, 56456122688, 56741548032, 57021921600, 57297243392, 57567513408, 57832731648, 58092898112,
  58348012800, 58598075712, 58843086848, 59083046208, 59317953792, 59547809600, 59772613632, 59992365888, 60207066368, 60416715072,
  60621312000, 60820857152, 61015350528, 61204792128, 61389181952, 61568520000, 61742806272, 61912040768, 62076223488, 62235354432,
  62389433600, 62538460992, 62682436608, 62821360448, 62955232512, 63084052800, 63207821312, 63326538048, 63440203008, 63548816192,
  63652377600, 63750887232, 63844345088, 63932751168, 64016105472, 64094408000, 64167658752, 64235857728, 64299004928, 64357100352,
  64410144000, 64458135872, 64501075968, 64538964288, 64571800832, 64599585600, 64622318592, 64639999808, 64652629248, 64660206912,
  64662732800, 64660206912, 64652629248, 64639999808, 64622318592, 64599585600, 64571800832, 64538964288, 64501075968, 64458135872,
  64410144000, 64357100352, 64299004928, 64235857728, 64167658752, 64094408000, 64016105472, 63932751168, 63844345088, 63750887232,
  63652377600, 63548816192, 63440203008, 63326538048, 63207821312, 63084052800, 62955232512, 62821360448, 62682436608, 62538460992,
  62389433600, 62235354432, 62076223488, 61912040768, 61742806272, 61568520000, 61389181952, 61204792128, 61015350528, 60820857152,
  60621312000, 60416715072, 60207066368, 59992365888, 59772613632, 59547809600, 59317953792, 59083046208, 58843086848, 58598075712,
  58348012800, 58092898112, 57832731648, 57567513408, 57297243392, 57021921600, 56741548032, 56456122688, 56165645568, 55870116672,
  55569536000, 55263903552, 54953219328, 54637483328, 54316695552, 53990856000, 53659964672, 53324021568, 52983026688, 52636980032,
  52285881600, 51929731392, 51568529408, 51202275648, 50830970112, 50454612800, 50073203712, 49686742848, 49295230208, 48898665792,
  48497049600, 48090381632, 47678661888, 47261890368, 46840067072, 46413192000, 45981265152, 45544286528, 45102256128, 44655173952,
  44203040000, 43745854272, 43283616768, 42816327488, 42343986432, 41866593600, 41384148992, 40896652608, 40404104448, 39906504512,
  39403852800, 38896149312, 38383394048, 37865587008, 37342728192, 36814817600, 36281855232, 35743841088, 35200775168, 34652657472,
  34099488000, 33541266752, 32977993728, 32409668928, 31836292352, 31257864000, 30674383872, 30085851968, 29492268288, 28893632832,
  28289945600, 27681206592, 27067415808, 26448573248, 25824678912, 25195732800, 24561734912, 23922685248, 23278583808, 22629430592,
  21975225600, 21315968832, 20651660288, 19982299968, 19307887872, 18628424000, 17943908352, 17254340928, 16559721728, 15860050752,
  15155328000, 14445553472, 13730727168, 13010849088, 12285919232, 11555937600, 10820904192, 10080819008, 9335682048, 8585493312,
  7830252800, 7069960512, 6304616448, 5534220608, 4758772992, 3978273600, 3192722432, 2402119488, 1606464768, 805758272,
  0]

private def tailC_130_1024 : List Nat :=
[46408076, 46292180, 46186112, 46068677, 45934212, 45809538, 45683941, 45651022, 45446577, 45323821,
  45200160, 45075581, 44950070, 44823613, 44696196, 44567805, 44432522, 44302089, 44170634, 44038141,
  43904594, 43769975, 43628077, 43491213, 43353223, 43214101, 43073803, 42925855, 42783116, 42639166,
  42493957, 42347480, 42199713, 42050634, 41900218, 41741515, 41588289, 41433652, 41277576, 41120034,
  40961000, 40888219, 40888219, 40712221, 40549254, 40369660, 40188107, 40019944, 39834547, 39647093,
  39552560, 39361911, 39169056, 38973974, 38776581, 38576838, 38374705, 38187242, 37980314, 37770820,
  37558659, 37361798, 37144367, 36924101, 36719606, 36493634, 36322151, 36110138, 35875749, 35638060,
  35396934, 35152292, 34924886, 34673212, 34417704, 34158267, 33894734, 33649475, 33377784, 33101598,
  32820789, 32569502, 32297784, 31969339, 31689241, 31391890, 31066671, 30776340, 30436138, 30140935,
  29782515, 29455427, 29111036, 28757464, 28400016, 28030905, 27649326, 27262270, 26865667, 26459253,
  26044455, 25613456, 25195102, 24739803, 24271054, 23788058, 23289655, 22774482, 22242139, 21690187,
  21118169, 20523786, 19916684, 19269078, 18592421, 17883913, 17139811, 16356044, 15528408, 14650881,
  13721208, 12719931, 11643102, 10477479, 9205217, 7805231, 6243849, 4480664, 2456062]

private def tailC_172_44000 : List Nat :=
[50593546, 50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153,
  49829983, 49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762,
  48839834, 48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395,
  47816652, 47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293,
  46685646, 46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998,
  45489553, 45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065,
  44213610, 44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831,
  42826092, 42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628,
  41320552, 41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920,
  39877523, 39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218,
  38023290, 37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114,
  35918725, 35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451,
  33420760, 33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316,
  30479114, 30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246,
  26908643, 26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458,
  22285115, 21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020,
  15571384, 14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640,
  2499038]

private def sStar130 : List Nat :=
[0, 116548347, 232382213, 347501713, 461906950, 575598019, 688575006, 800837985, 912387019, 1023222159,
  1133343445, 1242750905, 1351444553, 1459424390, 1566690404, 1673242569, 1779080843, 1884205167, 1988615468, 2092311654,
  2195293616, 2297561227, 2399114341, 2499952793, 2600076396, 2699484943, 2798178205, 2896155930, 2993417843, 3089963644,
  3185793008, 3280905582, 3375300986, 3468978813, 3561938624, 3654179951, 3745702295, 3836505121, 3926587860, 4015949906,
  4104590614, 4192509300, 4279705237, 4366177653, 4451925732, 4536948608, 4621245364, 4704815029, 4787656575, 4869768912,
  4951150887, 5031801277, 5111718787, 5190902042, 5269349582, 5347059857, 5424031215, 5500261895, 5575750016, 5650493560,
  5724490359, 5797738068, 5870234132, 5941980675, 6012979864, 6083233747, 6152744210, 6221513187, 6289542573, 6356834947,
  6423391527, 6489214140, 6554304575, 6618664584, 6682295882, 6745200146, 6807379017, 6868834097, 6929566905, 6989578970,
  7048871782, 7107446793, 7165305418, 7222449034, 7278878932, 7334596412, 7389602738, 7443899133, 7497486783, 7550366785,
  7602540247, 7654008238, 7704771788, 7754831888, 7804189488, 7852845498, 7900800789, 7948056137, 7994612332, 8040470123,
  8085630217, 8130093280, 8173859936, 8216931441, 8259309569, 8300994685, 8341987224, 8382287462, 8421895632, 8460812039,
  8499036824, 8536570082, 8573412593, 8609564353, 8645025310, 8679795365, 8713874368, 8747262122, 8779958380, 8811962975,
  8843275555, 8873895718, 8903823007, 8933057051, 8961597283, 8989443081, 9016593910, 9043049033, 9068808096, 9093870387,
  9118234984, 9141900900, 9164867086, 9187132428, 9208695906, 9229556269, 9249712198, 9269162302, 9287905117, 9305939278,
  9323263169, 9339875094, 9355773278, 9370956125, 9385421829, 9399168093, 9412192951, 9424494247, 9436069558, 9446916678,
  9457032954, 9466416027, 9475062984, 9482971097, 9490137437, 9496558939, 9502232437, 9507154605, 9511321944, 9514730839,
  9517377520, 9519258057, 9520368368, 9520704155, 9520261121, 9519034576, 9517019622, 9514211140, 9510603776, 9506191923,
  9500969712, 9494930983, 9488069275, 9480377795, 9471849486, 9462476792, 9452251739, 9441165898, 9429210341, 9416375587,
  9402651549, 9388027457, 9372491814, 9356032202, 9338635215, 9320286302, 9300969566, 9280667521, 9259360726, 9237027337,
  9213642443, 9189176348, 9164234604, 9138825135, 9112934560, 9086543896, 9059661084, 9032283244, 9004501070, 8976140263,
  8947281108, 8917920594, 8888055667, 8857683233, 8826800153, 8795403246, 8763489285, 8731049095, 8698085264, 8664594424,
  8630573157, 8596017997, 8560925423, 8525285673, 8489101320, 8452368683, 8415084036, 8377243571, 8338836966, 8299866780,
  8260329049, 8220219717, 8179534676, 8138269751, 8096420698, 8053983202, 8010945948, 7967311409, 7923075047, 7878232244,
  7832778299, 7786708430, 7740105545, 7693038021, 7645324519, 7596974652, 7547968141, 7498299486, 7447978474, 7396984017,
  7345310321, 7293046503, 7240091371, 7186438744, 7132082346, 7077015740, 7021232370, 6964725558, 6907505602, 6849548340,
  6790846650, 6731393215, 6671198591, 6610237098, 6548500945, 6486000841, 6422709848, 6358677159, 6293855915, 6228217860,
  6161753989, 6094455025, 6026311471, 5957334437, 5887493011, 5816776913, 5745175601, 5672678196, 5599296008, 5524995024,
  5449763388, 5373588911, 5296493335, 5218447509, 5139386051, 5059349510, 4978311412, 4896234643, 4813145063, 4728982510,
  4643782410, 4557470366, 4470067580, 4381545260, 4291882583, 4201063640, 4109064157, 4015858656, 3921428241, 3825749277,
  3728797264, 3630548478, 3530970609, 3430059619, 3327760178, 3224040457, 3118866898, 3012203767, 2904012869, 2794254424,
  2682884878, 2569858805, 2455126866, 2338647614, 2220349187, 2100169785, 1978042380, 1853893451, 1727642308, 1599200525,
  1468469541, 1335343796, 1199692195, 1061373774, 920226429, 776060576, 628653693, 477734120, 322970078, 163941102,
  0]

private def eVec130 : List Nat :=
[0, 17955185, 35750343, 53384935, 70858443, 88170364, 105320214, 122307526, 139131847, 155792744,
  172289798, 188622609, 204790788, 220793967, 236631790, 252303918, 267810025, 283149802, 298322953, 313329197,
  328168268, 342839913, 357343893, 371679981, 385847967, 399847652, 413678849, 427341385, 440835101, 454159847,
  467315489, 480301903, 493118977, 505766612, 518244718, 530553218, 542692048, 554661152, 566460486, 578090018,
  589549724, 600839592, 611959621, 622909819, 633690203, 644300801, 654741651, 665012800, 675114303, 685046227,
  694808646, 704401643, 713825310, 723079748, 732165066, 741081381, 749828819, 758407514, 766817608, 775059250,
  783132597, 791037814, 798775073, 806345666, 813750876, 820991973, 828070221, 834986873, 841743171, 848340349,
  854779630, 861062231, 867189355, 873162198, 878981949, 884649783, 890166870, 895534369, 900753432, 905825199,
  910750804, 915531371, 920168016, 924661846, 929013959, 933225446, 937297389, 941230860, 945026925, 948686641,
  952211057, 955601213, 958858143, 961982871, 964976414, 967839781, 970573973, 973179985, 975658802, 978011403,
  980238758, 982341831, 984321578, 986178947, 987914881, 989530313, 991026169, 992403371, 993662830, 994805452,
  995832137, 996743775, 997541252, 998225446, 998797229, 999257464, 999607011, 999846720, 999977437, 1000000000,
  999915241, 999723985, 999427051, 999025254, 998519398, 997910285, 997198709, 996385458, 995471315, 994457054,
  993343447, 992131258, 990821245, 989414160, 987910750, 986311756, 984617914, 982829953, 980948596, 978974564,
  976908567, 974751314, 972503507, 970165842, 967739011, 965223698, 962620586, 959930350, 957153658, 954291178,
  951343568, 948311483, 945195574, 941996484, 938714854, 935351319, 931906509, 928381049, 924775559, 921090655,
  917326948, 913485044, 909565544, 905569046, 901496142, 897347419, 893123460, 888824846, 884452148, 880005939,
  875486782, 870895240, 866231869, 861497221, 856691845, 851816285, 846871080, 841856767, 836773877, 831622938,
  826404473, 821119001, 815767038, 810349096, 804865681, 799317298, 793704446, 788027622, 782287316, 776484019,
  770618213, 764690381, 758762549, 752834717, 746906885, 740979053, 735051221, 729123389, 723195557, 717267725,
  711339893, 705412061, 699484229, 693556397, 687628565, 681700733, 675772901, 669845069, 663917237, 657989405,
  652061573, 646133741, 640205909, 634278077, 628350245, 622422413, 616494581, 610566749, 604638917, 598711085,
  592783253, 586855421, 580927589, 574999757, 569071925, 563144093, 557216261, 551288429, 545360597, 539432765,
  533504933, 527577101, 521649269, 515721437, 509793605, 503865773, 497937941, 492010109, 486082277, 480154445,
  474226613, 468298781, 462370949, 456443117, 450515285, 444587453, 438659621, 432731789, 426803957, 420876125,
  414948293, 409020461, 403092629, 397164797, 391236965, 385309133, 379381301, 373453469, 367525637, 361597805,
  355669973, 349742141, 343814309, 337886477, 331958645, 326030813, 320102981, 314175149, 308247316, 302319483,
  296391650, 290463817, 284535984, 278608151, 272680318, 266752485, 260824652, 254896819, 248968986, 243041153,
  237113320, 231185487, 225257654, 219329821, 213401988, 207474155, 201546322, 195618489, 189690656, 183762823,
  177834990, 171907157, 165979324, 160051491, 154123658, 148195825, 142267992, 136340159, 130412326, 124484493,
  118556660, 112628827, 106700994, 100773161, 94845328, 88917495, 82989662, 77061829, 71133996, 65206163,
  59278330, 53350497, 47422664, 41494831, 35566998, 29639165, 23711332, 17783499, 11855666, 5927833,
  0]

private def u130 : List Nat :=
[0, 116548348, 232382214, 347501714, 461906951, 575598020, 688575007, 800837986, 912387020, 1023222160,
  1133343446, 1242750906, 1351444554, 1459424391, 1566690405, 1673242570, 1779080844, 1884205168, 1988615469, 2092311655,
  2195293617, 2297561228, 2399114342, 2499952794, 2600076397, 2699484944, 2798178206, 2896155931, 2993417844, 3089963645,
  3185793009, 3280905583, 3375300987, 3468978814, 3561938625, 3654179952, 3745702296, 3836505122, 3926587861, 4015949907,
  4104590615, 4192509301, 4279705238, 4366177654, 4451925733, 4536948609, 4621245365, 4704815030, 4787656576, 4869768913,
  4951150888, 5031801278, 5111718788, 5190902043, 5269349583, 5347059858, 5424031216, 5500261896, 5575750017, 5650493561,
  5724490360, 5797738069, 5870234133, 5941980676, 6012979865, 6083233748, 6152744211, 6221513188, 6289542574, 6356834948,
  6423391528, 6489214141, 6554304576, 6618664585, 6682295883, 6745200147, 6807379018, 6868834098, 6929566906, 6989578971,
  7048871783, 7107446794, 7165305419, 7222449035, 7278878933, 7334596413, 7389602739, 7443899134, 7497486784, 7550366786,
  7602540248, 7654008239, 7704771789, 7754831889, 7804189489, 7852845499, 7900800790, 7948056138, 7994612333, 8040470124,
  8085630218, 8130093281, 8173859937, 8216931442, 8259309570, 8300994686, 8341987225, 8382287463, 8421895633, 8460812040,
  8499036825, 8536570083, 8573412594, 8609564354, 8645025311, 8679795366, 8713874369, 8747262123, 8779958381, 8811962976,
  8843275556, 8873895719, 8903823008, 8933057052, 8961597284, 8989443082, 9016593911, 9043049034, 9068808097, 9093870388,
  9118234985, 9141900901, 9164867087, 9187132429, 9208695907, 9229556270, 9249712199, 9269162303, 9287905118, 9305939279,
  9323263170, 9339875095, 9355773279, 9370956126, 9385421830, 9399168094, 9412192952, 9424494248, 9436069559, 9446916679,
  9457032955, 9466416028, 9475062985, 9482971098, 9490137438, 9496558940, 9502232438, 9507154606, 9511321945, 9514730840,
  9517377521, 9519258058, 9520368369, 9520704156, 9520261122, 9519034577, 9517019623, 9514211141, 9510603777, 9506191924,
  9500969713, 9494930984, 9488069276, 9480377796, 9471849487, 9462476793, 9452251740, 9441165899, 9429210342, 9416375588,
  9402651550, 9388027458, 9372491815, 9356032203, 9338635216, 9320286303, 9300969567, 9280667522, 9259360727, 9237027338,
  9213642444, 9189176349, 9164234605, 9138825136, 9112934561, 9086543897, 9059661085, 9032283245, 9004501071, 8976140264,
  8947281109, 8917920595, 8888055668, 8857683234, 8826800154, 8795403247, 8763489286, 8731049096, 8698085265, 8664594425,
  8630573158, 8596017998, 8560925424, 8525285674, 8489101321, 8452368684, 8415084037, 8377243572, 8338836967, 8299866781,
  8260329050, 8220219718, 8179534677, 8138269752, 8096420699, 8053983203, 8010945949, 7967311410, 7923075048, 7878232245,
  7832778300, 7786708431, 7740105546, 7693038022, 7645324520, 7596974653, 7547968142, 7498299487, 7447978475, 7396984018,
  7345310322, 7293046504, 7240091372, 7186438745, 7132082347, 7077015741, 7021232371, 6964725559, 6907505603, 6849548341,
  6790846651, 6731393216, 6671198592, 6610237099, 6548500946, 6486000842, 6422709849, 6358677160, 6293855916, 6228217861,
  6161753990, 6094455026, 6026311472, 5957334438, 5887493012, 5816776914, 5745175602, 5672678197, 5599296009, 5524995025,
  5449763389, 5373588912, 5296493336, 5218447510, 5139386052, 5059349511, 4978311413, 4896234644, 4813145064, 4728982511,
  4643782411, 4557470367, 4470067581, 4381545261, 4291882584, 4201063641, 4109064158, 4015858657, 3921428242, 3825749278,
  3728797265, 3630548479, 3530970610, 3430059620, 3327760179, 3224040458, 3118866899, 3012203768, 2904012870, 2794254425,
  2682884879, 2569858806, 2455126867, 2338647615, 2220349188, 2100169786, 1978042381, 1853893452, 1727642309, 1599200526,
  1468469542, 1335343797, 1199692196, 1061373775, 920226430, 776060577, 628653694, 477734121, 322970079, 163941103,
  0]

private def c172_out : List Nat :=
[0, 96624459, 192657641, 288100498, 382953935, 477218866, 570896327, 663987140, 756492081, 848411934,
  939747523, 1030499597, 1120668885, 1210256099, 1299261930, 1387687053, 1475532153, 1562797895, 1649484897, 1735593756,
  1821125083, 1906079467, 1990457542, 2074259859, 2157486856, 2240139015, 2322216798, 2403721191, 2484652162, 2565010145,
  2644795554, 2724008784, 2802650208, 2880720181, 2958219034, 3035147080, 3111504577, 3187291794, 3262508981, 3337156366,
  3411234155, 3484742533, 3557681628, 3630051580, 3701852508, 3773084509, 3843747657, 3913841965, 3983367461, 4052324150,
  4120712013, 4188531007, 4255781067, 4322462101, 4388573993, 4454116563, 4519089646, 4583493051, 4647326562, 4710589936,
  4773282904, 4835405681, 4896958878, 4957942047, 5018354800, 5078196633, 5137467012, 5196165464, 5254291396, 5311844184,
  5368823726, 5425229333, 5481060283, 5536315822, 5590995163, 5645097486, 5698621936, 5751567723, 5803933921, 5855719568,
  5906923666, 5957545283, 6007583343, 6057036731, 6105904401, 6154185156, 6201878093, 6248982041, 6295495671, 6341417610,
  6386746438, 6431480689, 6475618970, 6519159716, 6562101311, 6604442087, 6646180324, 6687314375, 6727842407, 6767762527,
  6807072783, 6845771360, 6883856285, 6921325215, 6958176057, 6994406576, 7030014335, 7064997059, 7099352139, 7133077185,
  7166169389, 7198626082, 7230444444, 7261621550, 7292154398, 7322039863, 7351274690, 7379855532, 7407778925, 7435041282,
  7461638898, 7487567902, 7512824422, 7537404286, 7561303161, 7584516544, 7607039749, 7628867896, 7649995901, 7670418456,
  7690130018, 7709124791, 7727396769, 7744939563, 7761746461, 7777810399, 7793123926, 7807679164, 7821467763, 7834480850,
  7846708984, 7858142017, 7868769035, 7878578242, 7887556801, 7895690648, 7902964209, 7909360051, 7914858356, 7919435284,
  7923627847, 7927434341, 7930853034, 7933882186, 7936581636, 7938978630, 7940978746, 7942580182, 7943776850, 7944571174,
  7944961295, 7944945332, 7944521386, 7943683149, 7942433072, 7940769194, 7938689534, 7936192089, 7933270315, 7929917582,
  7926140932, 7921947492, 7917316651, 7912241550, 7906738736, 7900801318, 7894431835, 7887651976, 7880425966, 7872746661,
  7864616553, 7856043069, 7847014004, 7837526928, 7827579373, 7817168861, 7806292872, 7794953961, 7783149578, 7770871970,
  7758118481, 7744891699, 7731188935, 7717018110, 7702365841, 7687213142, 7671567951, 7655427385, 7638882136, 7621757901,
  7604134964, 7586010309, 7567380881, 7548243581, 7528595268, 7508432757, 7487752819, 7466546275, 7444815710, 7422557752,
  7399768980, 7376445923, 7352585059, 7328176621, 7303223179, 7277721047, 7251666495, 7225055712, 7197878372, 7170137029,
  7141827716, 7112946372, 7083488885, 7053451076, 7022828696, 6991617425, 6959805944, 6927396721, 6894385213, 6860766796,
  6826536765, 6791690333, 6756310401, 6720465342, 6683973811, 6646845416, 6609059871, 6570611670, 6531510594, 6491735549,
  6451280735, 6410235262, 6368497931, 6326062554, 6282922848, 6239072368, 6194504551, 6149212712, 6103207140, 6056463665,
  6008975156, 5960734289, 5911751610, 5862001430, 5811475949, 5760185866, 5708104232, 5655280231, 5601666993, 5547236251,
  5491978988, 5435885915, 5378947524, 5321174912, 5262537155, 5203023958, 5142624766, 5081328685, 5019147010, 4956045713,
  4892012921, 4827036428, 4761137959, 4694288345, 4626422185, 4557580007, 4487735318, 4416850981, 4344952833, 4271980690,
  4197969951, 4122846194, 4046630593, 3969294327, 3890816542, 3811181297, 3730364284, 3648339990, 3565089479, 3480589076,
  3394814239, 3307741196, 3219337587, 3129599323, 3038471016, 2945920777, 2851914980, 2756417821, 2659391026, 2560794731,
  2460585288, 2358717169, 2255140923, 2149814977, 2042667327, 1933636017, 1822653839, 1709647067, 1594534775, 1477228262,
  1357628641, 1235629961, 1111100651, 983899148, 853862582, 720800345, 584488483, 444653188, 300959099, 152978588,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 320 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 190 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 54901239 55326830 1000000 tailC_130_1024 190 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 108271803542 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    108271803542 * 425591 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 320, (runPrimalTours 320 130 1024 40 (gsInitList180 320)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 320) (b := 130) (epsP := 1024) (s_sub_b := 190) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 54901239) (bp := 55326830) (p := 425591) (q := 1000000)
    (D := 1000000000) (A := 108271803542) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 320 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 148) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 320 W14_D_FIN W14_EPS_172 (runCone 320 w14OuterCone c172_out) = 96624457 := by
  change gsClosingVal 320 172 44000 c172_out = 96624457
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 96624457 D24 (17807849 * 17807849) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 320 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 320 320 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 320 320 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 320, (gsSchedUQ24_180 320 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 320 w14OuterStages = (runPrimalTours 320 172 W14_EPS_172 11 (runPrimalTours 320 130 W14_EPS_PRE 40 (gsInitList180 320))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 320 w14OuterStages = (runPrimalTours 320 172 44000 11 (runPrimalTours 320 130 1024 40 (gsInitList180 320))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 320 →
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
        ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
  intro k hk hkn
  have hsched_k := gsSchedUQ24_180_mono_k hk hkn w14OuterStages_valid
  have hSk0 := gsSchedUQ24_180_getD_k hk w14OuterStages
  have ⟨hCone0_k, hConeMono_k⟩ :=
    runCone_mono_k hk hkn w14OuterCone_valid hSk0 (fun r hr => hsched_k r (by omega))
  have hmono_k :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) hk hkn (by decide) (by decide)
      w14OuterCone_endTop hCone0_k hConeMono_k
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 320) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 320) (le_refl 320)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 320) (le_refl 320)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 96624457 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 320 W14_D_FIN W14_EPS_172
            (runCone 320 w14OuterCone (gsSchedUQ24_180 320 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 320 W14_D_FIN W14_EPS_172 (runCone 320 w14OuterCone c172_out) := hmono_n
      _ = 96624457 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((96624457 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((17807849 * 17807849 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
