import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 489` Hermite Multiplier (`gamma = 778627 / 10000 = 77.862700`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x6 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `146127628` (`gamma_exact = 77.862362 <= 77.862700`).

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
def W14_GAMMA_NUM : Nat := 778627
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 6 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1232633344, 2460214912, 3682744704, 4900222720, 6112648960, 7320023424, 8522346112, 9719617024, 10911836160,
  12099003520, 13281119104, 14458182912, 15630194944, 16797155200, 17959063680, 19115920384, 20267725312, 21414478464, 22556179840,
  23692829440, 24824427264, 25950973312, 27072467584, 28188910080, 29300300800, 30406639744, 31507926912, 32604162304, 33695345920,
  34781477760, 35862557824, 36938586112, 38009562624, 39075487360, 40136360320, 41192181504, 42242950912, 43288668544, 44329334400,
  45364948480, 46395510784, 47421021312, 48441480064, 49456887040, 50467242240, 51472545664, 52472797312, 53467997184, 54458145280,
  55443241600, 56423286144, 57398278912, 58368219904, 59333109120, 60292946560, 61247732224, 62197466112, 63142148224, 64081778560,
  65016357120, 65945883904, 66870358912, 67789782144, 68704153600, 69613473280, 70517741184, 71416957312, 72311121664, 73200234240,
  74084295040, 74963304064, 75837261312, 76706166784, 77570020480, 78428822400, 79282572544, 80131270912, 80974917504, 81813512320,
  82647055360, 83475546624, 84298986112, 85117373824, 85930709760, 86738993920, 87542226304, 88340406912, 89133535744, 89921612800,
  90704638080, 91482611584, 92255533312, 93023403264, 93786221440, 94543987840, 95296702464, 96044365312, 96786976384, 97524535680,
  98257043200, 98984498944, 99706902912, 100424255104, 101136555520, 101843804160, 102546001024, 103243146112, 103935239424, 104622280960,
  105304270720, 105981208704, 106653094912, 107319929344, 107981712000, 108638442880, 109290121984, 109936749312, 110578324864, 111214848640,
  111846320640, 112472740864, 113094109312, 113710425984, 114321690880, 114927904000, 115529065344, 116125174912, 116716232704, 117302238720,
  117883192960, 118459095424, 119029946112, 119595745024, 120156492160, 120712187520, 121262831104, 121808422912, 122348962944, 122884451200,
  123414887680, 123940272384, 124460605312, 124975886464, 125486115840, 125991293440, 126491419264, 126986493312, 127476515584, 127961486080,
  128441404800, 128916271744, 129386086912, 129850850304, 130310561920, 130765221760, 131214829824, 131659386112, 132098890624, 132533343360,
  132962744320, 133387093504, 133806390912, 134220636544, 134629830400, 135033972480, 135433062784, 135827101312, 136216088064, 136600023040,
  136978906240, 137352737664, 137721517312, 138085245184, 138443921280, 138797545600, 139146118144, 139489638912, 139828107904, 140161525120,
  140489890560, 140813204224, 141131466112, 141444676224, 141752834560, 142055941120, 142353995904, 142646998912, 142934950144, 143217849600,
  143495697280, 143768493184, 144036237312, 144298929664, 144556570240, 144809159040, 145056696064, 145299181312, 145536614784, 145768996480,
  145996326400, 146218604544, 146435830912, 146648005504, 146855128320, 147057199360, 147254218624, 147446186112, 147633101824, 147814965760,
  147991777920, 148163538304, 148330246912, 148491903744, 148648508800, 148800062080, 148946563584, 149088013312, 149224411264, 149355757440,
  149482051840, 149603294464, 149719485312, 149830624384, 149936711680, 150037747200, 150133730944, 150224662912, 150310543104, 150391371520,
  150467148160, 150537873024, 150603546112, 150664167424, 150719736960, 150770254720, 150815720704, 150856134912, 150891497344, 150921808000,
  150947066880, 150967273984, 150982429312, 150992532864, 150997584640, 150997584640, 150992532864, 150982429312, 150967273984, 150947066880,
  150921808000, 150891497344, 150856134912, 150815720704, 150770254720, 150719736960, 150664167424, 150603546112, 150537873024, 150467148160,
  150391371520, 150310543104, 150224662912, 150133730944, 150037747200, 149936711680, 149830624384, 149719485312, 149603294464, 149482051840,
  149355757440, 149224411264, 149088013312, 148946563584, 148800062080, 148648508800, 148491903744, 148330246912, 148163538304, 147991777920,
  147814965760, 147633101824, 147446186112, 147254218624, 147057199360, 146855128320, 146648005504, 146435830912, 146218604544, 145996326400,
  145768996480, 145536614784, 145299181312, 145056696064, 144809159040, 144556570240, 144298929664, 144036237312, 143768493184, 143495697280,
  143217849600, 142934950144, 142646998912, 142353995904, 142055941120, 141752834560, 141444676224, 141131466112, 140813204224, 140489890560,
  140161525120, 139828107904, 139489638912, 139146118144, 138797545600, 138443921280, 138085245184, 137721517312, 137352737664, 136978906240,
  136600023040, 136216088064, 135827101312, 135433062784, 135033972480, 134629830400, 134220636544, 133806390912, 133387093504, 132962744320,
  132533343360, 132098890624, 131659386112, 131214829824, 130765221760, 130310561920, 129850850304, 129386086912, 128916271744, 128441404800,
  127961486080, 127476515584, 126986493312, 126491419264, 125991293440, 125486115840, 124975886464, 124460605312, 123940272384, 123414887680,
  122884451200, 122348962944, 121808422912, 121262831104, 120712187520, 120156492160, 119595745024, 119029946112, 118459095424, 117883192960,
  117302238720, 116716232704, 116125174912, 115529065344, 114927904000, 114321690880, 113710425984, 113094109312, 112472740864, 111846320640,
  111214848640, 110578324864, 109936749312, 109290121984, 108638442880, 107981712000, 107319929344, 106653094912, 105981208704, 105304270720,
  104622280960, 103935239424, 103243146112, 102546001024, 101843804160, 101136555520, 100424255104, 99706902912, 98984498944, 98257043200,
  97524535680, 96786976384, 96044365312, 95296702464, 94543987840, 93786221440, 93023403264, 92255533312, 91482611584, 90704638080,
  89921612800, 89133535744, 88340406912, 87542226304, 86738993920, 85930709760, 85117373824, 84298986112, 83475546624, 82647055360,
  81813512320, 80974917504, 80131270912, 79282572544, 78428822400, 77570020480, 76706166784, 75837261312, 74963304064, 74084295040,
  73200234240, 72311121664, 71416957312, 70517741184, 69613473280, 68704153600, 67789782144, 66870358912, 65945883904, 65016357120,
  64081778560, 63142148224, 62197466112, 61247732224, 60292946560, 59333109120, 58368219904, 57398278912, 56423286144, 55443241600,
  54458145280, 53467997184, 52472797312, 51472545664, 50467242240, 49456887040, 48441480064, 47421021312, 46395510784, 45364948480,
  44329334400, 43288668544, 42242950912, 41192181504, 40136360320, 39075487360, 38009562624, 36938586112, 35862557824, 34781477760,
  33695345920, 32604162304, 31507926912, 30406639744, 29300300800, 28188910080, 27072467584, 25950973312, 24824427264, 23692829440,
  22556179840, 21414478464, 20267725312, 19115920384, 17959063680, 16797155200, 15630194944, 14458182912, 13281119104, 12099003520,
  10911836160, 9719617024, 8522346112, 7320023424, 6112648960, 4900222720, 3682744704, 2460214912, 1232633344, 0]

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

private def tailC_171_44000 : List Nat :=
[50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983,
  49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834,
  48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652,
  47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646,
  46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553,
  45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610,
  44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092,
  42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552,
  41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523,
  39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290,
  37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725,
  35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760,
  33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114,
  30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643,
  26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115,
  21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384,
  14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 176727351, 352734806, 528022354, 702589984, 876437686, 1049565452, 1221973275, 1393661149, 1564629070,
  1734877035, 1904405042, 2073213090, 2241301181, 2408669318, 2575317504, 2741245745, 2906454048, 3070942422, 3234710877,
  3397759425, 3560088079, 3721696853, 3882585764, 4042754829, 4202204068, 4360933501, 4518943150, 4676233038, 4832803189,
  4988653630, 5143784387, 5298195489, 5451886965, 5604858846, 5757111163, 5908643949, 6059457238, 6209551064, 6358925462,
  6507580469, 6655516121, 6802732456, 6949229512, 7095007327, 7240065940, 7384405391, 7528025720, 7670926966, 7813109169,
  7954572369, 8095316606, 8235341920, 8374648350, 8513235935, 8651104713, 8788254722, 8924685999, 9060398580, 9195392501,
  9329667796, 9463224497, 9596062636, 9728182244, 9859583348, 9990265975, 10120230149, 10249475893, 10378003228, 10505812170,
  10632902735, 10759274935, 10884928779, 11009864273, 11134081420, 11257580219, 11380360665, 11502422749, 11623766457, 11744391772,
  11864298671, 11983487127, 12101957106, 12219708569, 12336741472, 12453055764, 12568651386, 12683528274, 12797686356, 12911125552,
  13023845774, 13135846924, 13247128897, 13357691576, 13467534835, 13576658537, 13685062533, 13792746661, 13899710747, 14005954602,
  14111478023, 14216280788, 14320362660, 14423723418, 14526362861, 14628280803, 14729477077, 14829951529, 14929704024, 15028734445,
  15127042687, 15224628659, 15321492285, 15417633502, 15513052263, 15607748532, 15701722286, 15794973516, 15887502224, 15979308424,
  16070392140, 16160753409, 16250392277, 16339308801, 16427503048, 16514975093, 16601725021, 16687752926, 16773058910, 16857643083,
  16941505563, 17024646474, 17107065948, 17188764123, 17269741144, 17349997161, 17429532331, 17508346814, 17586440776, 17663814387,
  17740467821, 17816401257, 17891614875, 17966108866, 18039883431, 18112938774, 18185275100, 18256892614, 18327791522, 18397972030,
  18467434344, 18536178670, 18604205217, 18671514193, 18738105803, 18803980252, 18869137740, 18933578465, 18997302621, 19060310400,
  19122601990, 19184177573, 19245037327, 19305181426, 19364610038, 19423323324, 19481321442, 19538604541, 19595172767, 19651026259,
  19706165149, 19760589558, 19814299601, 19867295381, 19919576993, 19971144523, 20021998045, 20072137622, 20121563305, 20170275134,
  20218273137, 20265557328, 20312127708, 20357984265, 20403126973, 20447555790, 20491270657, 20534271501, 20576558230, 20618130735,
  20658988889, 20699132546, 20738561541, 20777275687, 20815274777, 20852558582, 20889126850, 20924979306, 20960115650, 20994535557,
  21028238674, 21061224621, 21093492990, 21125043344, 21155875214, 21185988101, 21215381470, 21244054752, 21272007341, 21299238592,
  21325747821, 21351534301, 21376597260, 21400935881, 21424549300, 21447436599, 21469596807, 21491028896, 21511731776, 21531704294,
  21550945227, 21569453280, 21587227078, 21604265161, 21620565979, 21636127880, 21650949103, 21665027767, 21678361854, 21690949196,
  21702787448, 21713874055, 21724211141, 21733800873, 21742645299, 21750746305, 21758105824, 21764725753, 21770608670, 21775755793,
  21780168949, 21783849927, 21786800479, 21789022320, 21790517127, 21791286540, 21791332162, 21790655513, 21789258121, 21787141476,
  21784307030, 21780756198, 21776490357, 21771510798, 21765818821, 21759415690, 21752302628, 21744480821, 21735951366, 21726715371,
  21716773905, 21706127998, 21694778641, 21682726783, 21669973336, 21656519170, 21642365061, 21627511799, 21611960133, 21595710770,
  21578764376, 21561121574, 21542783622, 21523752293, 21504027951, 21483611033, 21462501814, 21440700527, 21418207477, 21395022805,
  21371146606, 21346579660, 21321321963, 21295373463, 21268734061, 21241403607, 21213381904, 21184668705, 21155263843, 21125166966,
  21094377672, 21062895504, 21030720090, 20997850865, 20964287206, 20930028578, 20895074244, 20859423850, 20823076684, 20786031823,
  20748288282, 20709845011, 20670700896, 20630854917, 20590305823, 20549052295, 20507092942, 20464426300, 20421051004, 20376965438,
  20332167906, 20286656633, 20240430023, 20193486269, 20145823076, 20097438477, 20048330316, 19998496170, 19947933833, 19896640652,
  19844614268, 19791851768, 19738350424, 19684107307, 19629119352, 19573383393, 19516896104, 19459653986, 19401653424, 19342890648,
  19283361728, 19223062582, 19161988912, 19100136421, 19037500419, 18974076008, 18909858069, 18844841248, 18779019938, 18712388270,
  18644940084, 18576668918, 18507567981, 18437630215, 18366848064, 18295213554, 18222718256, 18149353242, 18075109031, 17999975536,
  17923941987, 17846996887, 17769127818, 17690321374, 17610563004, 17529836811, 17448125309, 17365409057, 17281666211, 17196871860,
  17110996308, 17024645107, 16937826181, 16850526149, 16762726028, 16674433759, 16585646461, 16496454830, 16406684566, 16316415954,
  16225645983, 16134371599, 16042589708, 15950297171, 15857490807, 15764167389, 15670317742, 15575944454, 15481044157, 15385613433,
  15289648815, 15193146784, 15096097577, 14998503767, 14900361673, 14801667569, 14702417647, 14602601585, 14502221942, 14401274754,
  14299755965, 14197661467, 14094987085, 13991728575, 13887881622, 13783434911, 13678390915, 13572745096, 13466492835, 13359629433,
  13252150107, 13144137764, 13035660783, 12926537824, 12816778500, 12706362532, 12595284420, 12483553951, 12371150037, 12258066884,
  12144393609, 12030029020, 11914966936, 11799201081, 11682725018, 11565532191, 11447615922, 11328986509, 11209619790, 11089508643,
  10968645751, 10847041670, 10724670720, 10601525110, 10477615549, 10352915099, 10227472953, 10101242252, 9974194740, 9846321412,
  9717612991, 9588059980, 9457673489, 9326422606, 9194297051, 9061286282, 8927379420, 8792587775, 8656877334, 8520236241,
  8382652307, 8244147274, 8104691991, 7964221076, 7822775078, 7680327523, 7536841297, 7392342259, 7246770249, 7100160692,
  6952439191, 6803626948, 6653695171, 6502623037, 6350394637, 6196985697, 6042370739, 5886530867, 5729442446, 5571080976,
  5411422733, 5250435407, 5088114960, 4924406062, 4759276884, 4592693868, 4424621280, 4255020925, 4083853023, 3911074020,
  3736638489, 3560497093, 3382608384, 3202900500, 3021311641, 2837774779, 2652216393, 2464555793, 2274704553, 2082564112,
  1888028910, 1690967852, 1491239974, 1288683172, 1083107862, 874291522, 661962492, 445788993, 225350559, 0]

private def eVec130 : List Nat :=
[0, 9638155, 19240291, 28806117, 38335345, 47827689, 57282864, 66700592, 76080594, 85422596,
  94726326, 103991515, 113217897, 122405208, 131553187, 140661577, 149730123, 158758572, 167746676, 176694186,
  185600860, 194466457, 203290738, 212073468, 220814415, 229513348, 238170040, 246784267, 255355808, 263884444,
  272369959, 280812139, 289210775, 297565658, 305876583, 314143349, 322365755, 330543605, 338676705, 346764864,
  354807892, 362805603, 370757815, 378664347, 386525021, 394339660, 402108094, 409830151, 417505664, 425134468,
  432716402, 440251305, 447739021, 455179395, 462572275, 469917513, 477214960, 484464473, 491665911, 498819134,
  505924005, 512980391, 519988159, 526947181, 533857329, 540718479, 547530510, 554293301, 561006737, 567670702,
  574285084, 580849772, 587364661, 593829644, 600244618, 606609483, 612924141, 619188496, 625402455, 631565925,
  637678819, 643741048, 649752529, 655713179, 661622918, 667481668, 673289353, 679045899, 684751236, 690405293,
  696008005, 701559304, 707059129, 712507419, 717904115, 723249159, 728542498, 733784079, 738973851, 744111765,
  749197775, 754231836, 759213905, 764143943, 769021916, 773847791, 778621540, 783343139, 788012567, 792629805,
  797194839, 801707659, 806168257, 810576627, 814932769, 819236684, 823488377, 827687856, 831835131, 835930216,
  839973128, 843963886, 847902513, 851789032, 855623472, 859405863, 863136238, 866814632, 870441084, 874015633,
  877538323, 881009199, 884428308, 887795702, 891111432, 894375552, 897588120, 900749195, 903858837, 906917110,
  909924079, 912879812, 915784378, 918637848, 921440295, 924191795, 926892425, 929542263, 932141390, 934689889,
  937187843, 939635338, 942032463, 944379305, 946675956, 948922508, 951119056, 953265693, 955362518, 957409628,
  959407124, 961355107, 963253678, 965102943, 966903005, 968653973, 970355953, 972009055, 973613390, 975169067,
  976676201, 978134904, 979545293, 980907482, 982221589, 983487733, 984706031, 985876605, 986999576, 988075065,
  989103196, 990084093, 991017880, 991904684, 992744630, 993537847, 994284462, 994984605, 995638406, 996245994,
  996807501, 997323060, 997792803, 998216863, 998595374, 998928471, 999216290, 999458966, 999656635, 999809436,
  999917504, 999980980, 1000000000, 999974705, 999905234, 999791727, 999634325, 999433169, 999188400, 998900160,
  998568592, 998193838, 997776041, 997315345, 996811893, 996265829, 995677299, 995046445, 994373414, 993658351,
  992901401, 992102709, 991262423, 990380687, 989457649, 988493455, 987488252, 986442187, 985355407, 984228059,
  983060291, 981852250, 980604246, 979316587, 977989577, 976623520, 975218715, 973775461, 972294053, 970774785,
  969217948, 967623832, 965992722, 964324904, 962620660, 960880270, 959104012, 957292162, 955444994, 953562779,
  951645787, 949694286, 947708541, 945688815, 943635370, 941548466, 939428359, 937275305, 935089557, 932871367,
  930620985, 928338658, 926024632, 923679150, 921302456, 918894788, 916456384, 913987483, 911488317, 908959120,
  906400123, 903811556, 901193644, 898546615, 895870692, 893166098, 890433053, 887671775, 884882483, 882065392,
  879220714, 876348664, 873449450, 870523283, 867570369, 864590914, 861585123, 858553198, 855495339, 852411748,
  849302620, 846168154, 843008543, 839823981, 836614661, 833380772, 830122503, 826840043, 823533577, 820203289,
  816849364, 813471983, 810071326, 806647572, 803200900, 799731485, 796239502, 792725125, 789188526, 785629876,
  782049345, 778447101, 774823311, 771178141, 767511755, 763824317, 760115988, 756386929, 752637299, 748867258,
  745076961, 741266565, 737436224, 733586092, 729716320, 725827061, 721918463, 717990676, 714043847, 710078123,
  706093649, 702090570, 698069027, 694029165, 689971122, 685895040, 681801056, 677689310, 673559936, 669413072,
  665248851, 661067407, 656868872, 652653378, 648421056, 644172034, 639906442, 635624407, 631326054, 627011511,
  622680900, 618334347, 613971973, 609593900, 605200249, 600791140, 596366692, 591927023, 587472249, 583002487,
  578517853, 574033219, 569548585, 565063951, 560579317, 556094683, 551610049, 547125415, 542640781, 538156147,
  533671513, 529186879, 524702245, 520217611, 515732977, 511248343, 506763709, 502279075, 497794441, 493309807,
  488825173, 484340539, 479855905, 475371271, 470886637, 466402003, 461917369, 457432735, 452948101, 448463467,
  443978833, 439494199, 435009565, 430524931, 426040297, 421555663, 417071029, 412586395, 408101761, 403617127,
  399132493, 394647859, 390163225, 385678591, 381193957, 376709323, 372224689, 367740055, 363255421, 358770787,
  354286153, 349801519, 345316885, 340832251, 336347617, 331862983, 327378349, 322893715, 318409081, 313924447,
  309439813, 304955179, 300470545, 295985910, 291501275, 287016640, 282532005, 278047370, 273562735, 269078100,
  264593465, 260108830, 255624195, 251139560, 246654925, 242170290, 237685655, 233201020, 228716385, 224231750,
  219747115, 215262480, 210777845, 206293210, 201808575, 197323940, 192839305, 188354670, 183870035, 179385400,
  174900765, 170416130, 165931495, 161446860, 156962225, 152477590, 147992955, 143508320, 139023685, 134539050,
  130054415, 125569780, 121085145, 116600510, 112115875, 107631240, 103146605, 98661970, 94177335, 89692700,
  85208065, 80723430, 76238795, 71754160, 67269525, 62784890, 58300255, 53815620, 49330985, 44846350,
  40361715, 35877080, 31392445, 26907810, 22423175, 17938540, 13453905, 8969270, 4484635, 0]

private def u130 : List Nat :=
[0, 176727352, 352734807, 528022355, 702589985, 876437687, 1049565453, 1221973276, 1393661150, 1564629071,
  1734877036, 1904405043, 2073213091, 2241301182, 2408669319, 2575317505, 2741245746, 2906454049, 3070942423, 3234710878,
  3397759426, 3560088080, 3721696854, 3882585765, 4042754830, 4202204069, 4360933502, 4518943151, 4676233039, 4832803190,
  4988653631, 5143784388, 5298195490, 5451886966, 5604858847, 5757111164, 5908643950, 6059457239, 6209551065, 6358925463,
  6507580470, 6655516122, 6802732457, 6949229513, 7095007328, 7240065941, 7384405392, 7528025721, 7670926967, 7813109170,
  7954572370, 8095316607, 8235341921, 8374648351, 8513235936, 8651104714, 8788254723, 8924686000, 9060398581, 9195392502,
  9329667797, 9463224498, 9596062637, 9728182245, 9859583349, 9990265976, 10120230150, 10249475894, 10378003229, 10505812171,
  10632902736, 10759274936, 10884928780, 11009864274, 11134081421, 11257580220, 11380360666, 11502422750, 11623766458, 11744391773,
  11864298672, 11983487128, 12101957107, 12219708570, 12336741473, 12453055765, 12568651387, 12683528275, 12797686357, 12911125553,
  13023845775, 13135846925, 13247128898, 13357691577, 13467534836, 13576658538, 13685062534, 13792746662, 13899710748, 14005954603,
  14111478024, 14216280789, 14320362661, 14423723419, 14526362862, 14628280804, 14729477078, 14829951530, 14929704025, 15028734446,
  15127042688, 15224628660, 15321492286, 15417633503, 15513052264, 15607748533, 15701722287, 15794973517, 15887502225, 15979308425,
  16070392141, 16160753410, 16250392278, 16339308802, 16427503049, 16514975094, 16601725022, 16687752927, 16773058911, 16857643084,
  16941505564, 17024646475, 17107065949, 17188764124, 17269741145, 17349997162, 17429532332, 17508346815, 17586440777, 17663814388,
  17740467822, 17816401258, 17891614876, 17966108867, 18039883432, 18112938775, 18185275101, 18256892615, 18327791523, 18397972031,
  18467434345, 18536178671, 18604205218, 18671514194, 18738105804, 18803980253, 18869137741, 18933578466, 18997302622, 19060310401,
  19122601991, 19184177574, 19245037328, 19305181427, 19364610039, 19423323325, 19481321443, 19538604542, 19595172768, 19651026260,
  19706165150, 19760589559, 19814299602, 19867295382, 19919576994, 19971144524, 20021998046, 20072137623, 20121563306, 20170275135,
  20218273138, 20265557329, 20312127709, 20357984266, 20403126974, 20447555791, 20491270658, 20534271502, 20576558231, 20618130736,
  20658988890, 20699132547, 20738561542, 20777275688, 20815274778, 20852558583, 20889126851, 20924979307, 20960115651, 20994535558,
  21028238675, 21061224622, 21093492991, 21125043345, 21155875215, 21185988102, 21215381471, 21244054753, 21272007342, 21299238593,
  21325747822, 21351534302, 21376597261, 21400935882, 21424549301, 21447436600, 21469596808, 21491028897, 21511731777, 21531704295,
  21550945228, 21569453281, 21587227079, 21604265162, 21620565980, 21636127881, 21650949104, 21665027768, 21678361855, 21690949197,
  21702787449, 21713874056, 21724211142, 21733800874, 21742645300, 21750746306, 21758105825, 21764725754, 21770608671, 21775755794,
  21780168950, 21783849928, 21786800480, 21789022321, 21790517128, 21791286541, 21791332163, 21790655514, 21789258122, 21787141477,
  21784307031, 21780756199, 21776490358, 21771510799, 21765818822, 21759415691, 21752302629, 21744480822, 21735951367, 21726715372,
  21716773906, 21706127999, 21694778642, 21682726784, 21669973337, 21656519171, 21642365062, 21627511800, 21611960134, 21595710771,
  21578764377, 21561121575, 21542783623, 21523752294, 21504027952, 21483611034, 21462501815, 21440700528, 21418207478, 21395022806,
  21371146607, 21346579661, 21321321964, 21295373464, 21268734062, 21241403608, 21213381905, 21184668706, 21155263844, 21125166967,
  21094377673, 21062895505, 21030720091, 20997850866, 20964287207, 20930028579, 20895074245, 20859423851, 20823076685, 20786031824,
  20748288283, 20709845012, 20670700897, 20630854918, 20590305824, 20549052296, 20507092943, 20464426301, 20421051005, 20376965439,
  20332167907, 20286656634, 20240430024, 20193486270, 20145823077, 20097438478, 20048330317, 19998496171, 19947933834, 19896640653,
  19844614269, 19791851769, 19738350425, 19684107308, 19629119353, 19573383394, 19516896105, 19459653987, 19401653425, 19342890649,
  19283361729, 19223062583, 19161988913, 19100136422, 19037500420, 18974076009, 18909858070, 18844841249, 18779019939, 18712388271,
  18644940085, 18576668919, 18507567982, 18437630216, 18366848065, 18295213555, 18222718257, 18149353243, 18075109032, 17999975537,
  17923941988, 17846996888, 17769127819, 17690321375, 17610563005, 17529836812, 17448125310, 17365409058, 17281666212, 17196871861,
  17110996309, 17024645108, 16937826182, 16850526150, 16762726029, 16674433760, 16585646462, 16496454831, 16406684567, 16316415955,
  16225645984, 16134371600, 16042589709, 15950297172, 15857490808, 15764167390, 15670317743, 15575944455, 15481044158, 15385613434,
  15289648816, 15193146785, 15096097578, 14998503768, 14900361674, 14801667570, 14702417648, 14602601586, 14502221943, 14401274755,
  14299755966, 14197661468, 14094987086, 13991728576, 13887881623, 13783434912, 13678390916, 13572745097, 13466492836, 13359629434,
  13252150108, 13144137765, 13035660784, 12926537825, 12816778501, 12706362533, 12595284421, 12483553952, 12371150038, 12258066885,
  12144393610, 12030029021, 11914966937, 11799201082, 11682725019, 11565532192, 11447615923, 11328986510, 11209619791, 11089508644,
  10968645752, 10847041671, 10724670721, 10601525111, 10477615550, 10352915100, 10227472954, 10101242253, 9974194741, 9846321413,
  9717612992, 9588059981, 9457673490, 9326422607, 9194297052, 9061286283, 8927379421, 8792587776, 8656877335, 8520236242,
  8382652308, 8244147275, 8104691992, 7964221077, 7822775079, 7680327524, 7536841298, 7392342260, 7246770250, 7100160693,
  6952439192, 6803626949, 6653695172, 6502623038, 6350394638, 6196985698, 6042370740, 5886530868, 5729442447, 5571080977,
  5411422734, 5250435408, 5088114961, 4924406063, 4759276885, 4592693869, 4424621281, 4255020926, 4083853024, 3911074021,
  3736638490, 3560497094, 3382608385, 3202900501, 3021311642, 2837774780, 2652216394, 2464555794, 2274704554, 2082564113,
  1888028911, 1690967853, 1491239975, 1288683173, 1083107863, 874291523, 661962493, 445788994, 225350560, 0]

private def c171_out : List Nat :=
[0, 147837287, 295072210, 441704765, 587734953, 733162781, 877988263, 1022211417, 1165832268, 1308850843,
  1451267176, 1593081306, 1734293275, 1874903131, 2014910924, 2154316710, 2293120549, 2431322504, 2568922642, 2705921034,
  2842317753, 2978112878, 3113306490, 3247898673, 3381889514, 3515279103, 3648067532, 3780254899, 3911841302, 4042826840,
  4173211615, 4302995732, 4432179296, 4560762416, 4688745201, 4816127762, 4942910212, 5069092664, 5194675233, 5319658035,
  5444041187, 5567824807, 5691009012, 5813593920, 5935579651, 6056966323, 6177754056, 6297942968, 6417533178, 6536524804,
  6654917964, 6772712775, 6889909353, 7006507814, 7122508272, 7237910841, 7352715632, 7466922756, 7580532321, 7693544434,
  7805959200, 7917776726, 8028997120, 8139620489, 8249646937, 8359076564, 8467909467, 8576145740, 8683785474, 8790828754,
  8897275667, 9003126293, 9108380710, 9213038989, 9317101198, 9420567400, 9523437652, 9625712007, 9727390513, 9828473210,
  9928960135, 10028851318, 10128146783, 10226846548, 10324950625, 10422459018, 10519371728, 10615688747, 10711410062, 10806535650,
  10901065481, 10994999517, 11088337713, 11181080014, 11273226356, 11364776667, 11455730864, 11546088857, 11635850544, 11725015814,
  11813584546, 11901556608, 11988931857, 12075710139, 12161891287, 12247475124, 12332461459, 12416850089, 12500640796, 12583833351,
  12666427510, 12748423015, 12829819592, 12910616952, 12990814791, 13070412788, 13149410606, 13227807889, 13305604264, 13382799339,
  13459392703, 13535383925, 13610772553, 13685558113, 13759740111, 13833318027, 13906291319, 13978659417, 14050421727, 14121577627,
  14192126465, 14262067561, 14331400202, 14400123642, 14468237102, 14535739764, 14602630772, 14668909229, 14734574195, 14799624682,
  14864059654, 14927878021, 14991078635, 15053660286, 15115621696, 15176961511, 15237678295, 15297770517, 15357236539, 15416074593,
  15474286093, 15531872436, 15588834999, 15645175502, 15700895814, 15755997241, 15810481071, 15864348548, 15917600924, 15970239433,
  16022265289, 16073679689, 16124483786, 16174678741, 16224265697, 16273245777, 16321620087, 16369389688, 16416555596, 16463118863,
  16509080575, 16554441693, 16599203130, 16643365892, 16686930939, 16729899240, 16772271884, 16814049746, 16855233653, 16895824442,
  16935822989, 16975230093, 17014046534, 17052273074, 17089910455, 17126959400, 17163420643, 17199294900, 17234582835, 17269285094,
  17303402335, 17336935195, 17369884354, 17402250410, 17434033847, 17465235192, 17495854952, 17525894161, 17555352829, 17584231434,
  17612530435, 17640250269, 17667391352, 17693954082, 17719938833, 17745345959, 17770175759, 17794428544, 17818104605, 17841204210,
  17863727605, 17885675016, 17907046608, 17927842562, 17948063035, 17967708162, 17986778055, 18005272764, 18023192355, 18040536870,
  18057306327, 18073500719, 18089120015, 18104164161, 18118633075, 18132526612, 18145844641, 18158587005, 18170753522, 18182343982,
  18193358150, 18203796275, 18213659007, 18222945929, 18231656685, 18239790801, 18247347774, 18254327161, 18260728399, 18266550893,
  18271794573, 18276458779, 18280542817, 18284045961, 18286967451, 18289306494, 18291062263, 18292233994, 18292820787, 18292821706,
  18292235778, 18291062096, 18289299609, 18286947227, 18284003928, 18280468538, 18276340179, 18271617703, 18266299803, 18260385129,
  18253872282, 18246759817, 18239046362, 18230730372, 18221810252, 18212284353, 18202150972, 18191408484, 18180055072, 18168088862,
  18155507918, 18142310444, 18128494483, 18114057707, 18098998039, 18083313259, 18067000943, 18050058832, 18032484328, 18014275056,
  17995428219, 17975941160, 17955811070, 17935035034, 17913610060, 17891533033, 17868800705, 17845409738, 17821356674, 17796637932,
  17771249813, 17745188451, 17718449978, 17691030224, 17662924858, 17634129378, 17604639098, 17574449136, 17543554405, 17511949593,
  17479629153, 17446587280, 17412817962, 17378314799, 17343071067, 17307079688, 17270333195, 17232823691, 17194542806, 17155481641,
  17115630730, 17074979891, 17033518176, 16991233748, 16948113724, 16904143987, 16859308901, 16813590960, 16766970261, 16719422854,
  16671489377, 16623168099, 16574457280, 16525416759, 16476073782, 16426333928, 16376195394, 16325652091, 16274706444, 16223356594,
  16171600661, 16119436744, 16066858536, 16013868488, 15960464639, 15906645008, 15852407593, 15797745848, 15742653144, 15687136523,
  15631203112, 15574832300, 15518017228, 15460774443, 15403097054, 15344987600, 15286467771, 15227501790, 15168082514, 15108212435,
  15047898980, 14987129944, 14925902898, 14864215372, 14802064889, 14739448929, 14676370047, 14612825694, 14548808116, 14484314657,
  14419347904, 14353905170, 14287994374, 14221602135, 14154709465, 14087324304, 14019443767, 13951158548, 13882294343, 13812931435,
  13743066810, 13672697411, 13601820140, 13530431857, 13458529376, 13386109467, 13313162953, 13239692417, 13165694488, 13091165745,
  13016102718, 12940501883, 12864353475, 12787660062, 12710417959, 12632623437, 12554272683, 12475355372, 12395874059, 12315824775,
  12235203461, 12154006004, 12072228224, 11989865873, 11906914631, 11823363179, 11739213985, 11654462506, 11569104118, 11483134116,
  11396547713, 11309427811, 11221842781, 11133611280, 11044742914, 10955217399, 10865029228, 10774188182, 10682673167, 10590478383,
  10497692940, 10404215638, 10310040291, 10215160614, 10119570163, 10023262375, 9926230565, 9828485022, 9730001576, 9630773097,
  9530792260, 9430069610, 9328579459, 9226314007, 9123283953, 9019462349, 8914898377, 8809545168, 8703374455, 8596377222,
  8488544179, 8379865817, 8270353234, 8159975506, 8048722338, 7936583175, 7823547123, 7709625478, 7594784210, 7479011447,
  7362294984, 7244656544, 7126066960, 7006460830, 6885878682, 6764294022, 6641669714, 6518031595, 6393319481, 6267568771,
  6140705043, 6012749471, 5883673234, 5753455479, 5622080264, 5489523281, 5355759016, 5220768535, 5084528162, 4947013354,
  4808200340, 4668056761, 4526578527, 4383710250, 4239420040, 4093674273, 3946437143, 3797670378, 3647334113, 3495384700,
  3341776610, 3186460393, 3029394476, 2870506855, 2709735574, 2547013425, 2382266682, 2215414419, 2046367935, 1875028344,
  1701289694, 1525020413, 1346078940, 1164302404, 979500197, 791448365, 599873099, 404439040, 204718558, 0]

private def c172_m0 : List Nat :=
[0, 146127910, 291661628, 436601186, 580946623, 724697983, 867855313, 1010418666, 1152388098, 1293763669,
  1434545444, 1574733491, 1714327881, 1853328690, 1991735997, 2129549884, 2266770436, 2403397742, 2539431892, 2674872982,
  2809721108, 2943976371, 3077638872, 3210708716, 3343186009, 3475070862, 3606363386, 3737063694, 3867171899, 3996688118,
  4125612468, 4253945067, 4381686035, 4508835494, 4635393565, 4761360371, 4886736035, 5011520682, 5135714436, 5259317422,
  5382329765, 5504751589, 5626583020, 5747824183, 5868475202, 5988536201, 6108007303, 6226888631, 6345180306, 6462882449,
  6579995181, 6696518619, 6812452881, 6927798082, 7042554336, 7156721755, 7270300449, 7383290527, 7495692094, 7607505256,
  7718730123, 7829366801, 7939415394, 8048876001, 8157748719, 8266033640, 8373730853, 8480840442, 8587362492, 8693297081,
  8798644284, 8903404170, 9007576804, 9111162246, 9214160549, 9316571763, 9418395932, 9519633093, 9620283278, 9720346513,
  9819822818, 9918712206, 10017014684, 10114730252, 10211858905, 10308400630, 10404355408, 10499723211, 10594504004, 10688697743,
  10782304375, 10875323840, 10967756069, 11059600982, 11150858491, 11241528498, 11331610896, 11421105567, 11510012382, 11598331202,
  11686061878, 11773204248, 11859758140, 11945723367, 12031099732, 12115887025, 12200085021, 12283693483, 12366712160, 12449140785,
  12530979078, 12612226743, 12692883468, 12772948925, 12852422769, 12931304637, 13009594148, 13087290903, 13164394484, 13240904452,
  13316820348, 13392141693, 13466867983, 13540998693, 13614533273, 13687471148, 13759811716, 13831554349, 13902698389, 13973243149,
  14043187911, 14112531924, 14181274403, 14249414524, 14316951428, 14383884212, 14450211932, 14515933596, 14581048165, 14645554546,
  14709451588, 14772738079, 14835412740, 14897474217, 14958921073, 15019751778, 15079964696, 15139558063, 15198533246, 15256891594,
  15314634439, 15371763094, 15428279214, 15484184601, 15539480499, 15594168133, 15648248686, 15701723349, 15754593295, 15806859678,
  15858523635, 15909586260, 15960048655, 16009911904, 16059177072, 16107845208, 16155917317, 16203394357, 16250277324, 16296567249,
  16342265036, 16387371545, 16431887728, 16475814489, 16519152743, 16561903527, 16604067661, 16645645921, 16686639092, 16727047999,
  16766873389, 16806115992, 16844776519, 16882855663, 16920354097, 16957272507, 16993611558, 17029371868, 17064554034, 17099158666,
  17133186355, 17166637733, 17199513352, 17231813650, 17263539109, 17294690190, 17325267880, 17355272147, 17384703425, 17413562129,
  17441848652, 17469563369, 17496706633, 17523278777, 17549280113, 17574710898, 17599571402, 17623861875, 17647582545, 17670733618,
  17693315279, 17715327656, 17736770889, 17757645097, 17777950377, 17797686803, 17816854388, 17835453160, 17853483124, 17870944261,
  17887836529, 17904159861, 17919914166, 17935099329, 17949715169, 17963761521, 17977238194, 17990144972, 18002481612, 18014247845,
  18025443886, 18036070346, 18046126777, 18055612791, 18064527884, 18072871522, 18080643232, 18087842421, 18094468466, 18100521264,
  18106000126, 18110904330, 18115233122, 18118985716, 18122161291, 18124758992, 18126778029, 18128217476, 18129076372, 18129353718,
  18129048582, 18128159888, 18126686521, 18124627436, 18121981435, 18118747615, 18114924805, 18110511676, 18105506855, 18099908923,
  18093716413, 18086927932, 18079541916, 18071556748, 18062970761, 18053782233, 18043989519, 18033590785, 18022584138, 18010967626,
  17998739435, 17985897591, 17972439752, 17958363824, 17943667572, 17928348559, 17912404511, 17895832818, 17878631090, 17860796520,
  17842326438, 17823218025, 17803468354, 17783074425, 17762033112, 17740341160, 17717995223, 17694991836, 17671327412, 17646998247,
  17622000470, 17596330208, 17569983289, 17542955381, 17515241980, 17486838401, 17457739763, 17427940982, 17397436750, 17366221525,
  17334289510, 17301634700, 17268250705, 17234130814, 17199267962, 17163654699, 17127283145, 17090144953, 17052231247, 17013532588,
  16974038828, 16933739052, 16892621464, 16850673228, 16807880279, 16764227044, 16719696090, 16674267598, 16627917728, 16581183494,
  16534063190, 16486555085, 16438657439, 16390430091, 16341900287, 16292973606, 16243648244, 16193918114, 16143785640, 16093248963,
  16042306202, 15990955458, 15939190423, 15887013548, 15834422872, 15781416414, 15727992172, 15674143600, 15619864069, 15565160621,
  15510040383, 15454482744, 15398480845, 15342051233, 15285187017, 15227890736, 15170184079, 15112031271, 15053425168, 14994368262,
  14934867980, 14874912117, 14814498243, 14753623890, 14692286580, 14630483793, 14568218084, 14505486903, 14442282497, 14378602210,
  14314448630, 14249819068, 14184721445, 14119142378, 14053062881, 13986490892, 13919423528, 13851951482, 13783900450, 13715350715,
  13646299262, 13576743036, 13506678938, 13436103827, 13365014518, 13293407782, 13221274440, 13148617077, 13075432321, 13001716751,
  12927466896, 12852679234, 12777343998, 12701463758, 12625034828, 12548053479, 12470515898, 12392411760, 12313743620, 12234507509,
  12154699367, 12074315082, 11993350475, 11911801297, 11829663228, 11746924949, 11663588928, 11579650622, 11495105407, 11409948578,
  11324175348, 11237868618, 11151096761, 11063678433, 10975623240, 10886910897, 10797535898, 10707508025, 10616806182, 10525424570,
  10433452299, 10340788170, 10247425995, 10153359491, 10058582213, 9963087598, 9866868961, 9769936591, 9672266318, 9573851011,
  9474683346, 9374773869, 9274096891, 9172644612, 9070427731, 8967419299, 8863668500, 8759128464, 8653770924, 8547586863,
  8440566992, 8332701803, 8224002393, 8114437838, 8003997843, 7892671853, 7780448974, 7667340501, 7553312406, 7438352816,
  7322449525, 7205624258, 7087847846, 6969054888, 6849285912, 6728514425, 6606703290, 6483878344, 6359979403, 6235041866,
  6108991311, 5981848912, 5853585848, 5724181266, 5593619223, 5461875412, 5328924320, 5194747011, 5059319810, 4922618175,
  4784618334, 4645287927, 4504622865, 4362567761, 4219090724, 4074158130, 3927734173, 3779780580, 3630257487, 3479121246,
  3326326329, 3171823285, 3015570541, 2857496093, 2697537985, 2535629009, 2371695439, 2205656349, 2037423038, 1866896619,
  1693971142, 1518515034, 1340386733, 1159423369, 975434334, 788195675, 597433582, 402812695, 203905386, 0]

private def c172_out : List Nat :=
[0, 146127630, 291661068, 436600348, 580945509, 724696594, 867853651, 1010416732, 1152385893, 1293761195,
  1434542702, 1574730483, 1714324609, 1853325155, 1991732200, 2129545827, 2266766120, 2403393168, 2539427063, 2674867899,
  2809715773, 2943970785, 3077633037, 3210702633, 3343179680, 3475064289, 3606356570, 3737056636, 3867164601, 3996680581,
  4125604693, 4253937056, 4381677790, 4508827016, 4635384856, 4761351432, 4886726868, 5011511288, 5135704817, 5259307580,
  5382319701, 5504741305, 5626572518, 5747813464, 5868464267, 5988525052, 6107995941, 6226877058, 6345168524, 6462870460,
  6579982986, 6696506220, 6812440279, 6927785279, 7042541334, 7156708555, 7270287053, 7383276936, 7495678309, 7607491280,
  7718715957, 7829352447, 7939400853, 8048861275, 8157733809, 8266018548, 8373715580, 8480824991, 8587346863, 8693281276,
  8798628305, 8903388019, 9007560482, 9111145754, 9214143890, 9316554938, 9418378942, 9519615940, 9620265964, 9720329040,
  9819805187, 9918694419, 10016996742, 10114712157, 10211840658, 10308382233, 10404336862, 10499704518, 10594485165, 10688678760,
  10782285250, 10875304575, 10967736665, 11059581441, 11150838814, 11241508687, 11331590952, 11421085491, 11509992176, 11598310868,
  11686041418, 11773183663, 11859737431, 11945702537, 12031078782, 12115865956, 12200063835, 12283672182, 12366690745, 12449119258,
  12530957440, 12612204996, 12692861613, 12772926964, 12852400703, 12931282468, 13009571878, 13087268533, 13164372016, 13240881887,
  13316797688, 13392118939, 13466845137, 13540975757, 13614510248, 13687448035, 13759788517, 13831531065, 13902675022, 13973219701,
  14043164384, 14112508319, 14181250721, 14249390767, 14316927597, 14383860309, 14450187958, 14515909553, 14581024054, 14645530368,
  14709427345, 14772713773, 14835388372, 14897449788, 14958896585, 15019727233, 15079940096, 15139533408, 15198508538, 15256866834,
  15314609629, 15371738236, 15428254309, 15484159650, 15539455503, 15594143094, 15648223606, 15701698229, 15754568136, 15806834481,
  15858498402, 15909560993, 15960023355, 16009886572, 16059151710, 16107819817, 16155891898, 16203368912, 16250251854, 16296541755,
  16342239519, 16387346007, 16431862169, 16475788911, 16519127148, 16561877915, 16604042034, 16645620280, 16686613439, 16727022334,
  16766847714, 16806090308, 16844750827, 16882829964, 16920328393, 16957246799, 16993585847, 17029346155, 17064528320, 17099132953,
  17133160643, 17166612024, 17199487647, 17231787950, 17263513415, 17294664504, 17325242203, 17355246480, 17384677769, 17413536484,
  17441823020, 17469537751, 17496681030, 17523253190, 17549254543, 17574685346, 17599545869, 17623836362, 17647557053, 17670708149,
  17693289834, 17715302235, 17736745493, 17757619728, 17777925035, 17797661489, 17816829103, 17835427905, 17853457900, 17870919069,
  17887811370, 17904134736, 17919889076, 17935074275, 17949690152, 17963736542, 17977213254, 17990120072, 18002456753, 18014223028,
  18025419112, 18036045615, 18046102091, 18055588151, 18064503290, 18072846976, 18080618734, 18087817972, 18094444066, 18100496915,
  18105975828, 18110880084, 18115208930, 18118961578, 18122137207, 18124734963, 18126754057, 18128193562, 18129052516, 18129329921,
  18129024844, 18128136210, 18126662905, 18124603882, 18121957944, 18118724188, 18114901443, 18110488380, 18105483625, 18099885760,
  18093693318, 18086904906, 18079518959, 18071533861, 18062947944, 18053759487, 18043966845, 18033568183, 18022561610, 18010945173,
  17998717057, 17985875289, 17972417526, 17958341675, 17943645501, 17928326567, 17912382598, 17895810985, 17878609338, 17860774849,
  17842304849, 17823196518, 17803446931, 17783053086, 17762011858, 17740319992, 17717974141, 17694970841, 17671306505, 17646977428,
  17621979739, 17596309566, 17569962737, 17542934919, 17515221609, 17486818122, 17457719576, 17427920888, 17397416750, 17366201620,
  17334269700, 17301614985, 17268231086, 17234111291, 17199248537, 17163635372, 17127263917, 17090125824, 17052212218, 17013513660,
  16974020000, 16933720326, 16892602840, 16850654706, 16807861860, 16764208729, 16719677879, 16674249492, 16627899727, 16581165598,
  16534045399, 16486537399, 16438639858, 16390412615, 16341882916, 16292956340, 16243631084, 16193901059, 16143768690, 16093232118,
  16042289463, 15990938824, 15939173894, 15886997124, 15834406553, 15781400200, 15727976063, 15674127596, 15619848170, 15565144827,
  15510024694, 15454467160, 15398465366, 15342035859, 15285171748, 15227875572, 15170169021, 15112016318, 15053410320, 14994353519,
  14934853342, 14874897584, 14814483816, 14753609568, 14692272363, 14630469681, 14568204077, 14505473001, 14442268701, 14378588520,
  14314435045, 14249805589, 14184708071, 14119129110, 14053049718, 13986477835, 13919410576, 13851938635, 13783887708, 13715338078,
  13646286731, 13576730610, 13506666617, 13436091611, 13365002408, 13293395777, 13221262541, 13148605283, 13075420632, 13001705167,
  12927455418, 12852667861, 12777332731, 12701452596, 12625023771, 12548042527, 12470505051, 12392401018, 12313732983, 12234496977,
  12154688941, 12074304762, 11993340260, 11911791187, 11829653223, 11746915049, 11663579133, 11579640932, 11495095822, 11409939098,
  11324165973, 11237859349, 11151087597, 11063669374, 10975614286, 10886902049, 10797527156, 10707499388, 10616797651, 10525416145,
  10433443980, 10340779956, 10247417886, 10153351487, 10058574314, 9963079804, 9866861272, 9769929007, 9672258839, 9573843638,
  9474676079, 9374766707, 9274089834, 9172637660, 9070420884, 8967412558, 8863661864, 8759121933, 8653764498, 8547580543,
  8440560778, 8332695694, 8223996389, 8114431939, 8003992049, 7892666164, 7780443390, 7667335023, 7553307033, 7438347548,
  7322444363, 7205619201, 7087842895, 6969050043, 6849281173, 6728509791, 6606698761, 6483873920, 6359975084, 6235037652,
  6108987202, 5981844908, 5853581949, 5724177472, 5593615535, 5461871830, 5328920843, 5194743640, 5059316545, 4922615015,
  4784615279, 4645284978, 4504620022, 4362565023, 4219088091, 4074155602, 3927731750, 3779778263, 3630255276, 3479119141,
  3326324329, 3171821390, 3015568751, 2857494408, 2697536405, 2535627534, 2371694069, 2205655084, 2037421878, 1866895565,
  1693970193, 1518514190, 1340385995, 1159422737, 975433808, 788195254, 597433266, 402812484, 203905280, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 489 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 359 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 90351342 91051740 1000000 tailC_130_1024 359 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 224607528818 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    224607528818 * 700398 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 489, (runPrimalTours 489 130 1024 80 (gsInitList180 489)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 489) (b := 130) (epsP := 1024) (s_sub_b := 359) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 90351342) (bp := 91051740) (p := 700398) (q := 1000000)
    (D := 1000000000) (A := 224607528818) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 489 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 318) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 489 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 317) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 489 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 317) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 489 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 489 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 489 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 489 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 489 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 489 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 489 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 489 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 146127628 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 489 W14_D_FIN W14_EPS_172 (runCone 489 w14OuterCone c172_out) = 146127628 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 146127628 D24 (778627 * 778627) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 489 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 489 489 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 489 489 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 489, (gsSchedUQ24_180 489 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 489 w14OuterStages = (runPrimalTours 489 172 W14_EPS_172 22 (runPrimalTours 489 171 W14_EPS_172 6 (runPrimalTours 489 130 W14_EPS_PRE 80 (gsInitList180 489)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 489 w14OuterStages = (runPrimalTours 489 172 44000 22 (runPrimalTours 489 171 44000 6 (runPrimalTours 489 130 1024 80 (gsInitList180 489)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 489, (runPrimalTours 489 171 44000 6 (runPrimalTours 489 130 1024 80 (gsInitList180 489))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 489 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 489) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 489) (le_refl 489)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 489) (le_refl 489)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 146127628 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 489 W14_D_FIN W14_EPS_172
            (runCone 489 w14OuterCone (gsSchedUQ24_180 489 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 489 W14_D_FIN W14_EPS_172 (runCone 489 w14OuterCone c172_out) := hmono_n
      _ = 146127628 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((146127628 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((778627 * 778627 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
