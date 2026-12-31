import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 507` Hermite Multiplier (`gamma = 912029 / 10000 = 91.202900`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x9 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `151434029` (`gamma_exact = 91.202814 <= 91.202900`).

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
def W14_GAMMA_NUM : Nat := 912029
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 172 24 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
  ]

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
[0, 1278099328, 2551146880, 3819142656, 5082086656, 6339978880, 7592819328, 8840608000, 10083344896, 11321030016,
  12553663360, 13781244928, 15003774720, 16221252736, 17433678976, 18641053440, 19843376128, 21040647040, 22232866176, 23420033536,
  24602149120, 25779212928, 26951224960, 28118185216, 29280093696, 30436950400, 31588755328, 32735508480, 33877209856, 35013859456,
  36145457280, 37272003328, 38393497600, 39509940096, 40621330816, 41727669760, 42828956928, 43925192320, 45016375936, 46102507776,
  47183587840, 48259616128, 49330592640, 50396517376, 51457390336, 52513211520, 53563980928, 54609698560, 55650364416, 56685978496,
  57716540800, 58742051328, 59762510080, 60777917056, 61788272256, 62793575680, 63793827328, 64789027200, 65779175296, 66764271616,
  67744316160, 68719308928, 69689249920, 70654139136, 71613976576, 72568762240, 73518496128, 74463178240, 75402808576, 76337387136,
  77266913920, 78191388928, 79110812160, 80025183616, 80934503296, 81838771200, 82737987328, 83632151680, 84521264256, 85405325056,
  86284334080, 87158291328, 88027196800, 88891050496, 89749852416, 90603602560, 91452300928, 92295947520, 93134542336, 93968085376,
  94796576640, 95620016128, 96438403840, 97251739776, 98060023936, 98863256320, 99661436928, 100454565760, 101242642816, 102025668096,
  102803641600, 103576563328, 104344433280, 105107251456, 105865017856, 106617732480, 107365395328, 108108006400, 108845565696, 109578073216,
  110305528960, 111027932928, 111745285120, 112457585536, 113164834176, 113867031040, 114564176128, 115256269440, 115943310976, 116625300736,
  117302238720, 117974124928, 118640959360, 119302742016, 119959472896, 120611152000, 121257779328, 121899354880, 122535878656, 123167350656,
  123793770880, 124415139328, 125031456000, 125642720896, 126248934016, 126850095360, 127446204928, 128037262720, 128623268736, 129204222976,
  129780125440, 130350976128, 130916775040, 131477522176, 132033217536, 132583861120, 133129452928, 133669992960, 134205481216, 134735917696,
  135261302400, 135781635328, 136296916480, 136807145856, 137312323456, 137812449280, 138307523328, 138797545600, 139282516096, 139762434816,
  140237301760, 140707116928, 141171880320, 141631591936, 142086251776, 142535859840, 142980416128, 143419920640, 143854373376, 144283774336,
  144708123520, 145127420928, 145541666560, 145950860416, 146355002496, 146754092800, 147148131328, 147537118080, 147921053056, 148299936256,
  148673767680, 149042547328, 149406275200, 149764951296, 150118575616, 150467148160, 150810668928, 151149137920, 151482555136, 151810920576,
  152134234240, 152452496128, 152765706240, 153073864576, 153376971136, 153675025920, 153968028928, 154255980160, 154538879616, 154816727296,
  155089523200, 155357267328, 155619959680, 155877600256, 156130189056, 156377726080, 156620211328, 156857644800, 157090026496, 157317356416,
  157539634560, 157756860928, 157969035520, 158176158336, 158378229376, 158575248640, 158767216128, 158954131840, 159135995776, 159312807936,
  159484568320, 159651276928, 159812933760, 159969538816, 160121092096, 160267593600, 160409043328, 160545441280, 160676787456, 160803081856,
  160924324480, 161040515328, 161151654400, 161257741696, 161358777216, 161454760960, 161545692928, 161631573120, 161712401536, 161788178176,
  161858903040, 161924576128, 161985197440, 162040766976, 162091284736, 162136750720, 162177164928, 162212527360, 162242838016, 162268096896,
  162288304000, 162303459328, 162313562880, 162318614656, 162318614656, 162313562880, 162303459328, 162288304000, 162268096896, 162242838016,
  162212527360, 162177164928, 162136750720, 162091284736, 162040766976, 161985197440, 161924576128, 161858903040, 161788178176, 161712401536,
  161631573120, 161545692928, 161454760960, 161358777216, 161257741696, 161151654400, 161040515328, 160924324480, 160803081856, 160676787456,
  160545441280, 160409043328, 160267593600, 160121092096, 159969538816, 159812933760, 159651276928, 159484568320, 159312807936, 159135995776,
  158954131840, 158767216128, 158575248640, 158378229376, 158176158336, 157969035520, 157756860928, 157539634560, 157317356416, 157090026496,
  156857644800, 156620211328, 156377726080, 156130189056, 155877600256, 155619959680, 155357267328, 155089523200, 154816727296, 154538879616,
  154255980160, 153968028928, 153675025920, 153376971136, 153073864576, 152765706240, 152452496128, 152134234240, 151810920576, 151482555136,
  151149137920, 150810668928, 150467148160, 150118575616, 149764951296, 149406275200, 149042547328, 148673767680, 148299936256, 147921053056,
  147537118080, 147148131328, 146754092800, 146355002496, 145950860416, 145541666560, 145127420928, 144708123520, 144283774336, 143854373376,
  143419920640, 142980416128, 142535859840, 142086251776, 141631591936, 141171880320, 140707116928, 140237301760, 139762434816, 139282516096,
  138797545600, 138307523328, 137812449280, 137312323456, 136807145856, 136296916480, 135781635328, 135261302400, 134735917696, 134205481216,
  133669992960, 133129452928, 132583861120, 132033217536, 131477522176, 130916775040, 130350976128, 129780125440, 129204222976, 128623268736,
  128037262720, 127446204928, 126850095360, 126248934016, 125642720896, 125031456000, 124415139328, 123793770880, 123167350656, 122535878656,
  121899354880, 121257779328, 120611152000, 119959472896, 119302742016, 118640959360, 117974124928, 117302238720, 116625300736, 115943310976,
  115256269440, 114564176128, 113867031040, 113164834176, 112457585536, 111745285120, 111027932928, 110305528960, 109578073216, 108845565696,
  108108006400, 107365395328, 106617732480, 105865017856, 105107251456, 104344433280, 103576563328, 102803641600, 102025668096, 101242642816,
  100454565760, 99661436928, 98863256320, 98060023936, 97251739776, 96438403840, 95620016128, 94796576640, 93968085376, 93134542336,
  92295947520, 91452300928, 90603602560, 89749852416, 88891050496, 88027196800, 87158291328, 86284334080, 85405325056, 84521264256,
  83632151680, 82737987328, 81838771200, 80934503296, 80025183616, 79110812160, 78191388928, 77266913920, 76337387136, 75402808576,
  74463178240, 73518496128, 72568762240, 71613976576, 70654139136, 69689249920, 68719308928, 67744316160, 66764271616, 65779175296,
  64789027200, 63793827328, 62793575680, 61788272256, 60777917056, 59762510080, 58742051328, 57716540800, 56685978496, 55650364416,
  54609698560, 53563980928, 52513211520, 51457390336, 50396517376, 49330592640, 48259616128, 47183587840, 46102507776, 45016375936,
  43925192320, 42828956928, 41727669760, 40621330816, 39509940096, 38393497600, 37272003328, 36145457280, 35013859456, 33877209856,
  32735508480, 31588755328, 30436950400, 29280093696, 28118185216, 26951224960, 25779212928, 24602149120, 23420033536, 22232866176,
  21040647040, 19843376128, 18641053440, 17433678976, 16221252736, 15003774720, 13781244928, 12553663360, 11321030016, 10083344896,
  8840608000, 7592819328, 6339978880, 5082086656, 3819142656, 2551146880, 1278099328, 0]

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

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 183165333, 365611118, 547337333, 728343955, 908630962, 1088198331, 1267046040, 1445174068, 1622582392,
  1799270992, 1975239847, 2150488937, 2325018243, 2498827746, 2671917428, 2844287273, 3015937264, 3186867387, 3357077627,
  3526567971, 3695338408, 3863388926, 4030719517, 4197330172, 4363220883, 4528391646, 4692842456, 4856573309, 5019584204,
  5181875141, 5343446121, 5504297146, 5664428221, 5823839351, 5982530543, 6140501806, 6297753150, 6454284587, 6610096130,
  6765187793, 6919559593, 7073211547, 7226143675, 7378355997, 7529848534, 7680621310, 7830674350, 7980007679, 8128621325,
  8276515316, 8423689681, 8570144451, 8715879657, 8860895332, 9005191510, 9148768225, 9291625512, 9433763407, 9575181948,
  9715881171, 9855861115, 9995121819, 10133663321, 10271485661, 10408588878, 10544973013, 10680638105, 10815584194, 10949811320,
  11083319523, 11216108841, 11348179314, 11479530981, 11610163879, 11740078045, 11869273515, 11997750325, 12125508508, 12252548098,
  12378869126, 12504471622, 12629355615, 12753521131, 12876968194, 12999696827, 13121707050, 13242998881, 13363572335, 13483427424,
  13602564157, 13720982540, 13838682576, 13955664264, 14071927599, 14187472571, 14302299168, 14416407372, 14529797160, 14642468504,
  14754421372, 14865655724, 14976171516, 15085968696, 15195047207, 15303406984, 15411047955, 15517970040, 15624173150, 15729657189,
  15834422050, 15938467618, 16041793766, 16144400356, 16246287240, 16347454257, 16447901232, 16547627976, 16646634285, 16744919939,
  16842484700, 16939328347, 17035450678, 17130851509, 17225530671, 17319488012, 17412723395, 17505236705, 17597027836, 17688096697,
  17778443212, 17868067318, 17956968968, 18045148126, 18132604769, 18219338888, 18305350485, 18390639574, 18475206179, 18559050337,
  18642172094, 18724571507, 18806248642, 18887203576, 18967436393, 19046947187, 19125736060, 19203803122, 19281148491, 19357772291,
  19433674654, 19508855718, 19583315628, 19657054534, 19730072593, 19802369965, 19873946816, 19944803316, 20014939639, 20084355963,
  20153052470, 20221029350, 20288286804, 20354825036, 20420644250, 20485744653, 20550126449, 20613789846, 20676735049, 20738962263,
  20800471698, 20861263562, 20921338061, 20980695399, 21039335776, 21097259390, 21154466435, 21210957103, 21266731581, 21321790053,
  21376132696, 21429759684, 21482671184, 21534867359, 21586348366, 21637114354, 21687165469, 21736501850, 21785123628, 21833030926,
  21880223857, 21926702526, 21972467027, 22017517446, 22061853857, 22105476322, 22148384894, 22190579612, 22232060504, 22272827584,
  22312880853, 22352220299, 22390845896, 22428757602, 22465955358, 22502439091, 22538208709, 22573264103, 22607605146, 22641231692,
  22674143575, 22706340610, 22737822589, 22768589283, 22798640440, 22827975785, 22856595018, 22884497813, 22911683818, 22938152654,
  22963903912, 22988937155, 23013251914, 23036847690, 23059723948, 23081880119, 23103315597, 23124029737, 23144021855, 23163291223,
  23181837071, 23199658581, 23216754888, 23233125076, 23248768173, 23263683150, 23277868919, 23291324326, 23304048148, 23316039089,
  23327295775, 23337816747, 23347600453, 23356645243, 23364949355, 23372510908, 23379327884, 23385398115, 23390719256, 23395288752,
  23399108726, 23402181346, 23404508661, 23406092556, 23406934964, 23407037781, 23406403586, 23405033598, 23402929642, 23400093509,
  23396526950, 23392231680, 23387209376, 23381461678, 23374990189, 23367796429, 23359881926, 23351248170, 23341896613, 23331828670,
  23321045718, 23309549048, 23297339960, 23284419717, 23270789544, 23256450626, 23241404060, 23225650954, 23209192377, 23192029359,
  23174162890, 23155593921, 23136323363, 23116352085, 23095680865, 23074310492, 23052241714, 23029475240, 23006011734, 22981851821,
  22956996758, 22931448318, 22905206865, 22878272836, 22850646506, 22822328108, 22793317947, 22763616164, 22733222854, 22702138797,
  22670363989, 22637898378, 22604741864, 22570894299, 22536355485, 22501125175, 22465203201, 22428589213, 22391282808, 22353283529,
  22314591004, 22275204667, 22235123897, 22194348158, 22152876713, 22110709208, 22067844931, 22024282959, 21980022307, 21935061925,
  21889400699, 21843037608, 21795971403, 21748200763, 21699724298, 21650540545, 21600648138, 21550045461, 21498730818, 21446702433,
  21393958712, 21340497847, 21286317543, 21231415832, 21175790560, 21119439303, 21062359855, 21004549563, 20946006068, 20886726457,
  20826708002, 20765947774, 20704442707, 20642189637, 20579185236, 20515426007, 20450908334, 20385628447, 20319582416, 20252766159,
  20185175378, 20116805775, 20047652662, 19977711140, 19906976090, 19835442158, 19763103737, 19689954958, 19615989661, 19541201384,
  19465583336, 19389128459, 19311829197, 19233677575, 19154665166, 19074783041, 18994021719, 18912371112, 18829820452, 18746358241,
  18661972061, 18576648505, 18490373024, 18403129720, 18314901107, 18225667744, 18135407787, 18044096325, 17951703662, 17858835350,
  17765499312, 17671682169, 17577364937, 17482555557, 17387251148, 17291542406, 17195255030, 17098469307, 17001182224, 16903390729,
  16805091727, 16706282079, 16606958603, 16507118074, 16406751316, 16305860917, 16204443509, 16102495674, 16000013945, 15896994803,
  15793428485, 15689317564, 15584658359, 15479447144, 15373680111, 15267346937, 15160450183, 15052985883, 14944949983, 14836338374,
  14727146881, 14617371260, 14507007196, 14396043374, 14284482267, 14172319337, 14059549965, 13946169451, 13832173014, 13717643560,
  13602649467, 13487009397, 13370732962, 13253799883, 13136204660, 13017957079, 12899036053, 12779435789, 12659245403, 12538363703,
  12416784508, 12294501542, 12171508367, 12047798428, 11923365048, 11798218524, 11672334693, 11545706434, 11418326431, 11290205239,
  11161317177, 11031654456, 10901227784, 10770010223, 10638050966, 10505303154, 10371738531, 10237348092, 10102122559, 9966052436,
  9829148833, 9691380839, 9552738172, 9413210292, 9272786318, 9131477562, 8989250010, 8846091805, 8701990759, 8556968614,
  8410996220, 8264008194, 8116045084, 7967080418, 7817077081, 7666060932, 7513971811, 7360845142, 7206606530, 7051277176,
  6894828288, 6737239043, 6578493531, 6418567479, 6257435410, 6095078427, 5931472895, 5766594314, 5600418960, 5432914522,
  5264076964, 5093850955, 4922204666, 4749104539, 4574514840, 4398397374, 4220712361, 4041416247, 3860463605, 3677805097,
  3493399277, 3307174281, 3119068311, 2929014338, 2736938841, 2542761129, 2346392778, 2147735226, 1946682913, 1743104744,
  1536859754, 1327785841, 1115693419, 900359967, 681513825, 458823215, 231867670, 0]

private def eVec130 : List Nat :=
[0, 9171245, 18310697, 27418089, 36493157, 45535639, 54545276, 63521810, 72464987, 81374553,
  90250259, 99091856, 107899098, 116671742, 125409548, 134112275, 142779687, 151411551, 160007635, 168567709,
  177091545, 185578921, 194029612, 202443399, 210820064, 219159392, 227461170, 235725188, 243951237, 252139111,
  260288607, 268399523, 276471662, 284504826, 292498821, 300453456, 308368541, 316243890, 324079317, 331874641,
  339629681, 347344259, 355018202, 362651334, 370243487, 377794491, 385304180, 392772392, 400198963, 407583737,
  414926554, 422227262, 429485708, 436701741, 443875215, 451005984, 458093904, 465138835, 472140638, 479099177,
  486014318, 492885929, 499713879, 506498041, 513238291, 519934504, 526586561, 533194341, 539757729, 546276610,
  552750872, 559180404, 565565099, 571904850, 578199553, 584449108, 590653414, 596812374, 602925892, 608993875,
  615016231, 620992871, 626923708, 632808657, 638647634, 644440558, 650187349, 655887932, 661542229, 667150168,
  672711677, 678226687, 683695130, 689116941, 694492056, 699820412, 705101951, 710336614, 715524344, 720665088,
  725758792, 730805406, 735804882, 740757171, 745662229, 750520012, 755330478, 760093588, 764809302, 769477585,
  774098402, 778671719, 783197505, 787675731, 792106367, 796489389, 800824771, 805112490, 809352524, 813544854,
  817689461, 821786331, 825835451, 829836812, 833790408, 837696235, 841554294, 845364587, 849127120, 852841899,
  856508937, 860128245, 863699842, 867223744, 870699973, 874128554, 877509511, 880842873, 884128672, 887366940,
  890557713, 893701029, 896796928, 899845452, 902846646, 905800555, 908707229, 911566717, 914379074, 917144353,
  919862611, 922533907, 925158300, 927735853, 930266631, 932750698, 935188123, 937578975, 939923325, 942221245,
  944472810, 946678095, 948837179, 950950140, 953017059, 955038017, 957013099, 958942389, 960825973, 962663940,
  964456378, 966203378, 967905031, 969561431, 971172671, 972738848, 974260057, 975736397, 977167966, 978554865,
  979897196, 981195059, 982448560, 983657801, 984822889, 985943930, 987021032, 988054303, 989043851, 989989789,
  990892225, 991751273, 992567046, 993339656, 994069219, 994755850, 995399664, 996000779, 996559312, 997075382,
  997549106, 997980606, 998370001, 998717412, 999022961, 999286770, 999508962, 999689660, 999828988, 999927071,
  999984033, 1000000000, 999975098, 999909455, 999803195, 999656448, 999469341, 999242003, 998974561, 998667146,
  998319886, 997932912, 997506354, 997040343, 996535008, 995990483, 995406898, 994784385, 994123076, 993423104,
  992684601, 991907700, 991092535, 990239239, 989347945, 988418787, 987451899, 986447415, 985405470, 984326198,
  983209734, 982056213, 980865768, 979638536, 978374652, 977074250, 975737467, 974364436, 972955295, 971510178,
  970029362, 968513122, 966961730, 965375457, 963754571, 962099338, 960410022, 958686886, 956930190, 955140191,
  953317147, 951461311, 949572935, 947652271, 945699565, 943715065, 941699016, 939651659, 937573236, 935463985,
  933324145, 931153950, 928953633, 926723427, 924463561, 922174263, 919855761, 917508277, 915132037, 912727259,
  910294165, 907832972, 905343896, 902827152, 900282952, 897711507, 895113028, 892487722, 889835796, 887157453,
  884452899, 881722333, 878965957, 876183968, 873376564, 870543940, 867686291, 864803808, 861896683, 858965106,
  856009264, 853029344, 850025531, 846998010, 843946961, 840872568, 837775008, 834654461, 831511103, 828345109,
  825156654, 821945910, 818713049, 815458241, 812181655, 808883459, 805563818, 802222897, 798860861, 795477871,
  792074089, 788649675, 785204788, 781739584, 778254221, 774748853, 771223635, 767678718, 764114255, 760530395,
  756927289, 753305083, 749663926, 746003962, 742325336, 738628193, 734912674, 731178921, 727427074, 723657272,
  719869653, 716064355, 712241513, 708401262, 704543737, 700669070, 696777393, 692868836, 688943531, 685001604,
  681043185, 677068401, 673077376, 669070237, 665047106, 661008108, 656953363, 652882994, 648797120, 644695861,
  640579335, 636447659, 632300950, 628139324, 623962895, 619771778, 615566084, 611345927, 607111418, 602862666,
  598599782, 594322875, 590032051, 585727419, 581409084, 577077152, 572731727, 568372914, 564000815, 559628716,
  555256617, 550884518, 546512419, 542140320, 537768221, 533396122, 529024023, 524651924, 520279825, 515907726,
  511535627, 507163528, 502791429, 498419330, 494047231, 489675132, 485303033, 480930934, 476558835, 472186736,
  467814637, 463442538, 459070439, 454698340, 450326241, 445954142, 441582043, 437209944, 432837845, 428465746,
  424093647, 419721548, 415349449, 410977350, 406605251, 402233152, 397861053, 393488954, 389116855, 384744756,
  380372657, 376000558, 371628459, 367256360, 362884261, 358512162, 354140063, 349767964, 345395865, 341023766,
  336651667, 332279568, 327907469, 323535370, 319163271, 314791172, 310419073, 306046974, 301674875, 297302776,
  292930677, 288558578, 284186479, 279814380, 275442281, 271070182, 266698083, 262325984, 257953885, 253581786,
  249209687, 244837588, 240465489, 236093390, 231721291, 227349192, 222977093, 218604994, 214232895, 209860796,
  205488697, 201116598, 196744499, 192372400, 188000300, 183628200, 179256100, 174884000, 170511900, 166139800,
  161767700, 157395600, 153023500, 148651400, 144279300, 139907200, 135535100, 131163000, 126790900, 122418800,
  118046700, 113674600, 109302500, 104930400, 100558300, 96186200, 91814100, 87442000, 83069900, 78697800,
  74325700, 69953600, 65581500, 61209400, 56837300, 52465200, 48093100, 43721000, 39348900, 34976800,
  30604700, 26232600, 21860500, 17488400, 13116300, 8744200, 4372100, 0]

private def u130 : List Nat :=
[0, 183165334, 365611119, 547337334, 728343956, 908630963, 1088198332, 1267046041, 1445174069, 1622582393,
  1799270993, 1975239848, 2150488938, 2325018244, 2498827747, 2671917429, 2844287274, 3015937265, 3186867388, 3357077628,
  3526567972, 3695338409, 3863388927, 4030719518, 4197330173, 4363220884, 4528391647, 4692842457, 4856573310, 5019584205,
  5181875142, 5343446122, 5504297147, 5664428222, 5823839352, 5982530544, 6140501807, 6297753151, 6454284588, 6610096131,
  6765187794, 6919559594, 7073211548, 7226143676, 7378355998, 7529848535, 7680621311, 7830674351, 7980007680, 8128621326,
  8276515317, 8423689682, 8570144452, 8715879658, 8860895333, 9005191511, 9148768226, 9291625513, 9433763408, 9575181949,
  9715881172, 9855861116, 9995121820, 10133663322, 10271485662, 10408588879, 10544973014, 10680638106, 10815584195, 10949811321,
  11083319524, 11216108842, 11348179315, 11479530982, 11610163880, 11740078046, 11869273516, 11997750326, 12125508509, 12252548099,
  12378869127, 12504471623, 12629355616, 12753521132, 12876968195, 12999696828, 13121707051, 13242998882, 13363572336, 13483427425,
  13602564158, 13720982541, 13838682577, 13955664265, 14071927600, 14187472572, 14302299169, 14416407373, 14529797161, 14642468505,
  14754421373, 14865655725, 14976171517, 15085968697, 15195047208, 15303406985, 15411047956, 15517970041, 15624173151, 15729657190,
  15834422051, 15938467619, 16041793767, 16144400357, 16246287241, 16347454258, 16447901233, 16547627977, 16646634286, 16744919940,
  16842484701, 16939328348, 17035450679, 17130851510, 17225530672, 17319488013, 17412723396, 17505236706, 17597027837, 17688096698,
  17778443213, 17868067319, 17956968969, 18045148127, 18132604770, 18219338889, 18305350486, 18390639575, 18475206180, 18559050338,
  18642172095, 18724571508, 18806248643, 18887203577, 18967436394, 19046947188, 19125736061, 19203803123, 19281148492, 19357772292,
  19433674655, 19508855719, 19583315629, 19657054535, 19730072594, 19802369966, 19873946817, 19944803317, 20014939640, 20084355964,
  20153052471, 20221029351, 20288286805, 20354825037, 20420644251, 20485744654, 20550126450, 20613789847, 20676735050, 20738962264,
  20800471699, 20861263563, 20921338062, 20980695400, 21039335777, 21097259391, 21154466436, 21210957104, 21266731582, 21321790054,
  21376132697, 21429759685, 21482671185, 21534867360, 21586348367, 21637114355, 21687165470, 21736501851, 21785123629, 21833030927,
  21880223858, 21926702527, 21972467028, 22017517447, 22061853858, 22105476323, 22148384895, 22190579613, 22232060505, 22272827585,
  22312880854, 22352220300, 22390845897, 22428757603, 22465955359, 22502439092, 22538208710, 22573264104, 22607605147, 22641231693,
  22674143576, 22706340611, 22737822590, 22768589284, 22798640441, 22827975786, 22856595019, 22884497814, 22911683819, 22938152655,
  22963903913, 22988937156, 23013251915, 23036847691, 23059723949, 23081880120, 23103315598, 23124029738, 23144021856, 23163291224,
  23181837072, 23199658582, 23216754889, 23233125077, 23248768174, 23263683151, 23277868920, 23291324327, 23304048149, 23316039090,
  23327295776, 23337816748, 23347600454, 23356645244, 23364949356, 23372510909, 23379327885, 23385398116, 23390719257, 23395288753,
  23399108727, 23402181347, 23404508662, 23406092557, 23406934965, 23407037782, 23406403587, 23405033599, 23402929643, 23400093510,
  23396526951, 23392231681, 23387209377, 23381461679, 23374990190, 23367796430, 23359881927, 23351248171, 23341896614, 23331828671,
  23321045719, 23309549049, 23297339961, 23284419718, 23270789545, 23256450627, 23241404061, 23225650955, 23209192378, 23192029360,
  23174162891, 23155593922, 23136323364, 23116352086, 23095680866, 23074310493, 23052241715, 23029475241, 23006011735, 22981851822,
  22956996759, 22931448319, 22905206866, 22878272837, 22850646507, 22822328109, 22793317948, 22763616165, 22733222855, 22702138798,
  22670363990, 22637898379, 22604741865, 22570894300, 22536355486, 22501125176, 22465203202, 22428589214, 22391282809, 22353283530,
  22314591005, 22275204668, 22235123898, 22194348159, 22152876714, 22110709209, 22067844932, 22024282960, 21980022308, 21935061926,
  21889400700, 21843037609, 21795971404, 21748200764, 21699724299, 21650540546, 21600648139, 21550045462, 21498730819, 21446702434,
  21393958713, 21340497848, 21286317544, 21231415833, 21175790561, 21119439304, 21062359856, 21004549564, 20946006069, 20886726458,
  20826708003, 20765947775, 20704442708, 20642189638, 20579185237, 20515426008, 20450908335, 20385628448, 20319582417, 20252766160,
  20185175379, 20116805776, 20047652663, 19977711141, 19906976091, 19835442159, 19763103738, 19689954959, 19615989662, 19541201385,
  19465583337, 19389128460, 19311829198, 19233677576, 19154665167, 19074783042, 18994021720, 18912371113, 18829820453, 18746358242,
  18661972062, 18576648506, 18490373025, 18403129721, 18314901108, 18225667745, 18135407788, 18044096326, 17951703663, 17858835351,
  17765499313, 17671682170, 17577364938, 17482555558, 17387251149, 17291542407, 17195255031, 17098469308, 17001182225, 16903390730,
  16805091728, 16706282080, 16606958604, 16507118075, 16406751317, 16305860918, 16204443510, 16102495675, 16000013946, 15896994804,
  15793428486, 15689317565, 15584658360, 15479447145, 15373680112, 15267346938, 15160450184, 15052985884, 14944949984, 14836338375,
  14727146882, 14617371261, 14507007197, 14396043375, 14284482268, 14172319338, 14059549966, 13946169452, 13832173015, 13717643561,
  13602649468, 13487009398, 13370732963, 13253799884, 13136204661, 13017957080, 12899036054, 12779435790, 12659245404, 12538363704,
  12416784509, 12294501543, 12171508368, 12047798429, 11923365049, 11798218525, 11672334694, 11545706435, 11418326432, 11290205240,
  11161317178, 11031654457, 10901227785, 10770010224, 10638050967, 10505303155, 10371738532, 10237348093, 10102122560, 9966052437,
  9829148834, 9691380840, 9552738173, 9413210293, 9272786319, 9131477563, 8989250011, 8846091806, 8701990760, 8556968615,
  8410996221, 8264008195, 8116045085, 7967080419, 7817077082, 7666060933, 7513971812, 7360845143, 7206606531, 7051277177,
  6894828289, 6737239044, 6578493532, 6418567480, 6257435411, 6095078428, 5931472896, 5766594315, 5600418961, 5432914523,
  5264076965, 5093850956, 4922204667, 4749104540, 4574514841, 4398397375, 4220712362, 4041416248, 3860463606, 3677805098,
  3493399278, 3307174282, 3119068312, 2929014339, 2736938842, 2542761130, 2346392779, 2147735227, 1946682914, 1743104745,
  1536859755, 1327785842, 1115693420, 900359968, 681513826, 458823216, 231867671, 0]

private def c170_out : List Nat :=
[0, 152925996, 305252654, 456979837, 608107422, 758635293, 908563342, 1057891471, 1206619588, 1354747610,
  1502275461, 1649203073, 1795530385, 1941257343, 2086383900, 2230910017, 2374835661, 2518160806, 2660885431, 2803009522,
  2944533072, 3085456080, 3225778549, 3365500489, 3504621915, 3643142848, 3781063316, 3918383350, 4055102988, 4191222272,
  4326741248, 4461659968, 4595978487, 4729696865, 4862815165, 4995333456, 5127251808, 5258570298, 5389289004, 5519408008,
  5648927396, 5777847258, 5906167685, 6033888773, 6161010620, 6287533326, 6413456994, 6538781732, 6663507647, 6787634850,
  6911163453, 7034093569, 7156425314, 7278158805, 7399294162, 7519831504, 7639770953, 7759112631, 7877856662, 7996003170,
  8113552280, 8230504118, 8346858810, 8462616482, 8577777260, 8692341271, 8806308641, 8919679496, 9032453962, 9144632164,
  9256214226, 9367200272, 9477590425, 9587384806, 9696583536, 9805186734, 9913194518, 10020607004, 10127424305, 10233646534,
  10339273801, 10444306217, 10548743896, 10652586950, 10755835486, 10858489610, 10960549423, 11062015022, 11162886502, 11263163953,
  11362847465, 11461937121, 11560433003, 11658335185, 11755643738, 11852358727, 11948480212, 12044008248, 12138942885, 12233284166,
  12327032129, 12420186806, 12512748223, 12604716399, 12696091347, 12786873073, 12877061577, 12966656854, 13055658889, 13144067661,
  13231883140, 13319105288, 13405734059, 13491769398, 13577211241, 13662059514, 13746314134, 13829975009, 13913042037, 13995515104,
  14077394087, 14158678853, 14239369257, 14319465142, 14398966339, 14477872668, 14556183934, 14633899932, 14711020441, 14787545228,
  14863474044, 14938806627, 15013542700, 15087681969, 15161224125, 15234168842, 15306515777, 15378264570, 15449414841, 15519966193,
  15589918207, 15659270446, 15728022452, 15796173744, 15863723820, 15930672152, 15997018190, 16062761357, 16127901049, 16192436634,
  16256367452, 16319692813, 16382411993, 16444524237, 16506028754, 16566924715, 16627211252, 16686887456, 16745952373, 16804405003,
  16862244295, 16919469145, 16976078389, 17032070802, 17087445089, 17142199879, 17196333716, 17249845050, 17302732223, 17354993444,
  17406630113, 17457643613, 17508035671, 17557808162, 17606962397, 17655499667, 17703421221, 17750728313, 17797422181, 17843504043,
  17888975099, 17933836505, 17978089424, 18021735002, 18064774366, 18107208624, 18149038839, 18190266030, 18230891250, 18270915588,
  18310340006, 18349165420, 18387392838, 18425023220, 18462057537, 18498496881, 18534342128, 18569594106, 18604253652, 18638321644,
  18671798882, 18704686146, 18736984198, 18768693781, 18799815618, 18830350444, 18860298973, 18889661871, 18918439783, 18946633366,
  18974243258, 19001270138, 19027714604, 19053577139, 19078858268, 19103558498, 19127678865, 19151219374, 19174180503, 19196562709,
  19218366427, 19239592073, 19260240042, 19280310707, 19299804420, 19318721478, 19337062189, 19354826842, 19372015703, 19388629017,
  19404667005, 19420129830, 19435017670, 19449330680, 19463068991, 19476232712, 19488821890, 19500836588, 19512276843, 19523142670,
  19533434059, 19543150975, 19552293358, 19560861125, 19568854124, 19576272221, 19583115254, 19589383036, 19595075353, 19600191965,
  19604733119, 19608699465, 19612090581, 19614906105, 19617145557, 19618808427, 19619894267, 19620402506, 19620332544, 19619684307,
  19618457127, 19616650303, 19614263102, 19611294757, 19607744467, 19603611396, 19598894774, 19593593693, 19587707208, 19581234337,
  19574174166, 19566525635, 19558287645, 19549459165, 19540039012, 19530026300, 19519419872, 19508218411, 19496420556, 19484024899,
  19471029983, 19457434427, 19443236674, 19428435117, 19413028096, 19397013897, 19380390883, 19363157225, 19345311035, 19326850366,
  19307773408, 19288078192, 19267762376, 19246823868, 19225260434, 19203069635, 19180249197, 19156796507, 19132709174, 19107984385,
  19082619466, 19056611591, 19029957827, 19002655165, 18974700470, 18946090476, 18916821825, 18886891039, 18856294516, 18825028536,
  18793089210, 18760472648, 18727174657, 18693190881, 18658516792, 18623147678, 18587078629, 18550304530, 18512820040, 18474619580,
  18435697314, 18396047196, 18355662791, 18314537339, 18272663722, 18230034433, 18186641531, 18142476600, 18097530694, 18051794294,
  18005257163, 17957908294, 17909735784, 17860726680, 17810866788, 17760140387, 17708529875, 17656015238, 17602572394, 17548741749,
  17494521563, 17439971675, 17385119331, 17329870110, 17274222209, 17218169539, 17161714525, 17104855308, 17047590008, 16989916724,
  16931829149, 16873329734, 16814416518, 16755087520, 16695340738, 16635169626, 16574567555, 16513541567, 16452098789, 16390218610,
  16327894171, 16265142019, 16201955263, 16138336442, 16074307246, 16009831899, 15944903256, 15879523810, 15813700988, 15747422585,
  15680686172, 15613489279, 15545829429, 15477704102, 15409115853, 15340062133, 15270535188, 15200532362, 15130056242, 15059104141,
  14987683978, 14915782372, 14843380335, 14770485807, 14697095903, 14623301317, 14548927745, 14474055470, 14398681478, 14322802712,
  14246416074, 14169518424, 14092106576, 14014177300, 13935721419, 13856741516, 13777234220, 13697196110, 13616623716, 13535513514,
  13453855739, 13371652959, 13288901489, 13205597600, 13121737479, 13037310801, 12952320121, 12866761470, 12780630789, 12693923965,
  12606636818, 12518765100, 12430304491, 12341243672, 12251585111, 12161324265, 12070456510, 11978977141, 11886881371, 11794252102,
  11701157705, 11607416837, 11513039104, 11418004222, 11322306684, 11225956271, 11128931889, 11031227738, 10932932928, 10833946259,
  10734261545, 10633872501, 10532772683, 10430955528, 10328414351, 10225159441, 10121166628, 10016428782, 9910938578, 9804706562,
  9697707044, 9589932225, 9481392804, 9372061833, 9261988494, 9151125918, 9039445838, 8926939238, 8813596828, 8699409099,
  8584387149, 8468500054, 8351737519, 8234088989, 8115543570, 7996112558, 7875761923, 7754479793, 7632253963, 7509106157,
  7385007206, 7259891709, 7133800194, 7006706167, 6878572493, 6749425007, 6619203526, 6487943449, 6355570354, 6222105415,
  6087519811, 5951792689, 5814908107, 5676841757, 5537568125, 5397068277, 5255318537, 5112294362, 4967971981, 4822319035,
  4675331434, 4526953790, 4377154213, 4225899079, 4073152582, 3918876450, 3763030818, 3605572038, 3446454582, 3285628998,
  3123053714, 2958656726, 2792376078, 2624144562, 2453888452, 2281526822, 2106970971, 1930122013, 1750873996, 1569095348,
  1384644508, 1197358605, 1007047031, 813485832, 616401199, 415457773, 210227925, 0]

private def c172_m0 : List Nat :=
[0, 151434592, 302275374, 452522270, 602175209, 751234129, 899698974, 1047569695, 1194846251, 1341528606,
  1487616732, 1633110606, 1778010212, 1922315540, 2066026585, 2209143349, 2351665838, 2493594065, 2634928048, 2775667809,
  2915813376, 3055364782, 3194322066, 3332685271, 3470454445, 3607629640, 3744210912, 3880198322, 4015591935, 4150391818,
  4284598043, 4418210686, 4551229825, 4683655542, 4815487923, 4946727056, 5077373033, 5207425948, 5336885898, 5465752983,
  5594027305, 5721708968, 5848798079, 5975294749, 6101199088, 6226511209, 6351231226, 6475359255, 6598895414, 6721839821,
  6844192596, 6965953860, 7087123734, 7207702342, 7327689807, 7447086253, 7565891804, 7684106586, 7801730723, 7918764341,
  8035207564, 8151060517, 8266323324, 8380996110, 8495078998, 8608572110, 8721475568, 8833789493, 8945514005, 9056649222,
  9167195261, 9277152238, 9386520266, 9495299458, 9603489924, 9711091771, 9818105106, 9924530035, 10030366668, 10135615110,
  10240275465, 10344347833, 10447832310, 10550728989, 10653037959, 10754759304, 10855893108, 10956439450, 11056398404, 11155770040,
  11254554422, 11352751610, 11450361659, 11547384617, 11643820528, 11739669430, 11834931355, 11929606328, 12023694370, 12117195493,
  12210109705, 12302437005, 12394177389, 12485330844, 12575897350, 12665876880, 12755269398, 12844074860, 12932293215, 13019924401,
  13106968349, 13193424980, 13279294206, 13364575929, 13449270041, 13533376424, 13616894950, 13699825480, 13782167864, 13863921941,
  13945087538, 14025664470, 14105652538, 14185051532, 14263861228, 14342081389, 14419711763, 14496752084, 14573202072, 14649061430,
  14724329847, 14799006994, 14873092527, 14946586083, 15019487281, 15091795721, 15163510986, 15234632636, 15305160213, 15375093237,
  15444431206, 15513173593, 15581319849, 15648869398, 15715821639, 15782175944, 15847931655, 15913088084, 15977644514, 16041600194,
  16104954337, 16167706122, 16229854688, 16291399133, 16352338512, 16412671835, 16472398061, 16531516097, 16590024793, 16647922937,
  16705209250, 16761882377, 16817940882, 16873383235, 16928207800, 16982412812, 17035999639, 17088969630, 17141324116, 17193064411,
  17244192170, 17294709195, 17344616729, 17393915998, 17442608186, 17490694482, 17538176059, 17585054072, 17631329658, 17677003911,
  17722077933, 17766552808, 17810429601, 17853709361, 17896393092, 17938481754, 17979976341, 18020877885, 18061187290, 18100905416,
  18140033214, 18178571590, 18216521458, 18253883854, 18290659599, 18326849469, 18362454250, 18397474765, 18431911762, 18465765971,
  18499038103, 18531728851, 18563838888, 18595368900, 18626319552, 18656691461, 18686485226, 18715701456, 18744340741, 18772403715,
  18799890929, 18826802821, 18853139872, 18878902545, 18904091826, 18928707683, 18952750550, 18976220842, 18999118952, 19021445255,
  19043200104, 19064383832, 19084996751, 19105039118, 19124511204, 19143413258, 19161745508, 19179508160, 19196701399, 19213325353,
  19229380162, 19244865946, 19259782800, 19274130799, 19287909956, 19301120300, 19313761835, 19325834542, 19337338379, 19348273279,
  19358639152, 19368435882, 19377663288, 19386321205, 19394409442, 19401927783, 19408875986, 19415253781, 19421061383, 19426299403,
  19430967394, 19435064967, 19438591618, 19441546814, 19443930081, 19445740826, 19446978426, 19447642778, 19447733193, 19447248950,
  19446189295, 19444553440, 19442340565, 19439549816, 19436180402, 19432231398, 19427701842, 19422590735, 19416897145, 19410619997,
  19403758175, 19396310634, 19388276177, 19379653900, 19370442632, 19360641045, 19350247765, 19339261373, 19327680403, 19315503461,
  19302728983, 19289355353, 19275380903, 19260803911, 19245622733, 19229835534, 19213440422, 19196435444, 19178818786, 19160588475,
  19141742168, 19122277771, 19102193050, 19081485567, 19060153048, 19038192884, 19015602684, 18992379641, 18968521087, 18944024200,
  18918886055, 18893103651, 18866673863, 18839593436, 18811859023, 18783467160, 18754414259, 18724696616, 18694310360, 18663251619,
  18631516221, 18599099833, 18565997951, 18532205890, 18497718770, 18462531507, 18426638792, 18390035084, 18352714585, 18314671290,
  18275898810, 18236390433, 18196139095, 18155137345, 18113377304, 18070850624, 18027548430, 17983461283, 17938579034, 17892890769,
  17846384691, 17799047964, 17750866524, 17701824798, 17651905352, 17601088368, 17549350005, 17497227278, 17444718481, 17391821883,
  17338535744, 17284919903, 17231001606, 17176686432, 17121972578, 17066853955, 17011332988, 16955407818, 16899076565, 16842337328,
  16785183800, 16727618432, 16669639263, 16611244312, 16552431577, 16493194512, 16433526488, 16373434547, 16312925816, 16251979684,
  16190589292, 16128771187, 16066518478, 16003833704, 15940738554, 15877197253, 15813202657, 15748757258, 15683868483, 15618524127,
  15552721760, 15486458914, 15419733111, 15352541831, 15284887629, 15216767955, 15148175056, 15079106276, 15009564203, 14939546149,
  14869060033, 14798092474, 14726624484, 14654664003, 14582208146, 14509347607, 14435908082, 14361969854, 14287529908, 14212585189,
  14137132598, 14061168994, 13984691192, 13907695963, 13830174128, 13752128272, 13673555023, 13594450960, 13514812613, 13434636458,
  13353912729, 13272643996, 13190826573, 13108456731, 13025530657, 12942038026, 12857981393, 12773356789, 12688160155, 12602387378,
  12516034278, 12429096607, 12341570045, 12253443273, 12164718759, 12075391960, 11985458252, 11894912930, 11803751207, 11712055984,
  11619895634, 11527088813, 11433645127, 11339544291, 11244780800, 11149364434, 11053274099, 10956503994, 10859143231, 10761090609,
  10662339941, 10562884944, 10462719173, 10361836065, 10260228935, 10157908072, 10054849306, 9951045507, 9846489350, 9741191380,
  9635125909, 9528285137, 9420679763, 9312282839, 9203143547, 9093215018, 8982468985, 8870896432, 8758488069, 8645234387,
  8531146484, 8416193436, 8300364948, 8183650465, 8066039093, 7947542128, 7828125540, 7707777457, 7586485673, 7464271913,
  7341107009, 7216925558, 7091768089, 6965608109, 6838408481, 6710195042, 6580907608, 6450581578, 6319142530, 6186611638,
  6052960081, 5918167006, 5782216471, 5645084168, 5506744583, 5367178782, 5226363089, 5084272961, 4940884627, 4796165728,
  4650112173, 4502668576, 4353803046, 4203481959, 4051669509, 3898327424, 3743415838, 3586891104, 3428707694, 3268816157,
  3107174920, 2943711979, 2778365378, 2611067909, 2441745846, 2270318263, 2096696459, 1920781547, 1742467577, 1561622976,
  1378106182, 1191754326, 1002376798, 809749646, 613599060, 413589680, 209293878, 0]

private def c172_out : List Nat :=
[0, 151434031, 302274254, 452520593, 602172978, 751231347, 899695643, 1047565819, 1194841832, 1341523647,
  1487611236, 1633104576, 1778003650, 1922308449, 2066018968, 2209135208, 2351657177, 2493584886, 2634918353, 2775657601,
  2915802658, 3055353557, 3194310337, 3332673041, 3470441717, 3607616417, 3744197197, 3880184118, 4015577244, 4150376643,
  4284582387, 4418194552, 4551213216, 4683638461, 4815470373, 4946709040, 5077354554, 5207407008, 5336866500, 5465733130,
  5594007000, 5721688215, 5848776880, 5975273107, 6101177007, 6226488692, 6351208276, 6475335875, 6598871606, 6721815588,
  6844167941, 6965928786, 7087098245, 7207676440, 7327663495, 7447059534, 7565864682, 7684079063, 7801702803, 7918736026,
  8035178857, 8151031421, 8266293843, 8380966246, 8495048754, 8608541489, 8721444574, 8833758129, 8945482273, 9056617126,
  9167162804, 9277119423, 9386487096, 9495265936, 9603456053, 9711057554, 9818070546, 9924495135, 10030331431, 10135579540,
  10240239565, 10344311606, 10447795759, 10550692116, 10653000767, 10754721796, 10855855287, 10956401319, 11056359966, 11155731298,
  11254515380, 11352712271, 11450322025, 11547344692, 11643780315, 11739628932, 11834890575, 11929565269, 12023653035, 12117153885,
  12210067827, 12302394860, 12394134980, 12485288174, 12575854422, 12665833697, 12755225963, 12844031176, 12932249285, 13019880228,
  13106923936, 13193380330, 13279249322, 13364530814, 13449224698, 13533330856, 13616849160, 13699779471, 13782121639, 13863875503,
  13945040890, 14025617615, 14105605479, 14185004272, 14263813770, 14342033735, 14419663916, 14496704048, 14573153849, 14649013024,
  14724281260, 14798958230, 14873043588, 14946536972, 15019438001, 15091746275, 15163461376, 15234582866, 15305110286, 15375043156,
  15444380973, 15513123211, 15581269321, 15648818727, 15715770828, 15782124995, 15847880571, 15913036869, 15977593170, 16041548724,
  16104902744, 16167654409, 16229802858, 16291347189, 16352286457, 16412619671, 16472345791, 16531463724, 16589972320, 16647870367,
  16705156585, 16761829620, 16817888036, 16873330302, 16928154783, 16982359714, 17035946462, 17088916377, 17141270790, 17193011015,
  17244138706, 17294655666, 17344563138, 17393862348, 17442554479, 17490640721, 17538122247, 17585000211, 17631275751, 17676949960,
  17722023941, 17766498777, 17810375534, 17853655260, 17896338959, 17938427592, 17979922153, 18020823673, 18061133056, 18100851163,
  18139978944, 18178517305, 18216467161, 18253829547, 18290605285, 18326795150, 18362399928, 18397420442, 18431857441, 18465711654,
  18498983792, 18531674548, 18563784596, 18595314621, 18626265288, 18656637215, 18686430999, 18715647250, 18744286559, 18772349559,
  18799836801, 18826748723, 18853085807, 18878848514, 18904037832, 18928653728, 18952696636, 18976166970, 18999065125, 19021391475,
  19043146373, 19064330152, 19084943124, 19104985546, 19124457688, 19143359800, 19161692110, 19179454824, 19196648128, 19213272148,
  19229327025, 19244812878, 19259729804, 19274077877, 19287857110, 19301067531, 19313709145, 19325781933, 19337285853, 19348220838,
  19358586797, 19368383615, 19377611111, 19386269120, 19394357451, 19401875888, 19408824188, 19415202082, 19421009785, 19426247907,
  19430916002, 19435013681, 19438540439, 19441495744, 19443879121, 19445689978, 19446927691, 19447592159, 19447682691, 19447198566,
  19446139031, 19444503298, 19442290546, 19439499921, 19436130634, 19432181758, 19427652331, 19422541355, 19416847897, 19410570882,
  19403709196, 19396261792, 19388227473, 19379605336, 19370394210, 19360592766, 19350199630, 19339213384, 19327632561, 19315455768,
  19302681440, 19289307961, 19275333663, 19260756825, 19245575802, 19229788759, 19213393805, 19196388987, 19178772490, 19160542341,
  19141696197, 19122231965, 19102147410, 19081440095, 19060107745, 19038147751, 19015557723, 18992334853, 18968476472, 18943979760,
  18918841792, 18893059566, 18866629957, 18839549710, 18811815478, 18783423797, 18754371080, 18724653622, 18694267552, 18663208998,
  18631473788, 18599057589, 18565955898, 18532164030, 18497677103, 18462490034, 18426597515, 18389994004, 18352673703, 18314630607,
  18275858327, 18236350151, 18196099016, 18155097470, 18113337634, 18070811160, 18027509173, 17983422234, 17938540193, 17892852138,
  17846346271, 17799009756, 17750828529, 17701787017, 17651867786, 17601051018, 17549312873, 17497190363, 17444681783, 17391785402,
  17338499480, 17284883856, 17230965776, 17176650819, 17121937182, 17066818776, 17011298026, 16955373073, 16899042037, 16842303017,
  16785149706, 16727584555, 16669605603, 16611210869, 16552398351, 16493161503, 16433493696, 16373401972, 16312893458, 16251947543,
  16190557368, 16128739480, 16066486988, 16003802431, 15940707499, 15877166415, 15813172036, 15748726854, 15683838296, 15618494157,
  15552692008, 15486429379, 15419703793, 15352512730, 15284858745, 15216739289, 15148146608, 15079078046, 15009536190, 14939518353,
  14869032454, 14798065112, 14726597339, 14654637075, 14582181435, 14509321113, 14435881805, 14361943794, 14287504066, 14212559564,
  14137107190, 14061143804, 13984666220, 13907671208, 13830149591, 13752103952, 13673530920, 13594427074, 13514788944, 13434613006,
  13353889495, 13272620979, 13190803773, 13108434148, 13025508291, 12942015877, 12857959461, 12773335074, 12688138657, 12602366097,
  12516013214, 12429075760, 12341549415, 12253422860, 12164698563, 12075371981, 11985438490, 11894893385, 11803731879, 11712036874,
  11619876741, 11527070137, 11433626668, 11339526050, 11244762776, 11149346627, 11053256509, 10956486622, 10859126076, 10761073671,
  10662323221, 10562868441, 10462702887, 10361819996, 10260213083, 10157892437, 10054833888, 9951030306, 9846474366, 9741176613,
  9635111359, 9528270804, 9420665647, 9312268940, 9203129865, 9093201553, 8982455737, 8870883401, 8758475255, 8645221790,
  8531134104, 8416181273, 8300353002, 8183638736, 8066027581, 7947530833, 7828114462, 7707766596, 7586475030, 7464261487,
  7341096800, 7216915567, 7091758316, 6965598553, 6838399142, 6710185920, 6580898703, 6450572890, 6319134059, 6186603384,
  6052952044, 5918159186, 5782208868, 5645076782, 5506737414, 5367171830, 5226356354, 5084266443, 4940878326, 4796159644,
  4650106307, 4502662927, 4353797614, 4203476744, 4051664511, 3898322643, 3743411275, 3586886759, 3428703567, 3268812247,
  3107171227, 2943708503, 2778362119, 2611064867, 2441743021, 2270315655, 2096694068, 1920779374, 1742465621, 1561621237,
  1378104661, 1191753022, 1002375712, 809748777, 613598408, 413589246, 209293661, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 507 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 377 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 92675535 93393950 1000000 tailC_130_1024 377 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 239297284601 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    239297284601 * 718415 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 507, (runPrimalTours 507 130 1024 80 (gsInitList180 507)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 507) (b := 130) (epsP := 1024) (s_sub_b := 377) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 92675535) (bp := 93393950) (p := 718415) (q := 1000000)
    (D := 1000000000) (A := 239297284601) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 507 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 337) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 507 172 44000 14 c170_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 335) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 507 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 335) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 507 172 44000 24 c170_out = c172_out := by
  have ha0 : runPrimalTours 507 172 44000 14 c170_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 507 172 44000 24 c170_out = c172_out :=
    (congrArg (fun t => runPrimalTours 507 172 44000 t c170_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 507 172 44000 14 10 c170_out).trans
        ((congrArg (runPrimalTours 507 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 507 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 507 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 151434029 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 507 W14_D_FIN W14_EPS_172 (runCone 507 w14OuterCone c172_out) = 151434029 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 151434029 D24 (912029 * 912029) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 507 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 507 507 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 507 507 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 507, (gsSchedUQ24_180 507 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 507 w14OuterStages = (runPrimalTours 507 172 W14_EPS_172 24 (runPrimalTours 507 170 W14_EPS_172 9 (runPrimalTours 507 130 W14_EPS_PRE 80 (gsInitList180 507)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 507 w14OuterStages = (runPrimalTours 507 172 44000 24 (runPrimalTours 507 170 44000 9 (runPrimalTours 507 130 1024 80 (gsInitList180 507)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 507, (runPrimalTours 507 170 44000 9 (runPrimalTours 507 130 1024 80 (gsInitList180 507))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 507 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 507) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 507) (le_refl 507)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 507) (le_refl 507)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 151434029 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 507 W14_D_FIN W14_EPS_172
            (runCone 507 w14OuterCone (gsSchedUQ24_180 507 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 507 W14_D_FIN W14_EPS_172 (runCone 507 w14OuterCone c172_out) := hmono_n
      _ = 151434029 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((151434029 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((912029 * 912029 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
