import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 403` Hermite Multiplier (`gamma = 370249 / 10000 = 37.024900`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `121184868` (`gamma_exact = 37.024894 <= 37.024900`).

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
def W14_GAMMA_NUM : Nat := 370249
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 18 W14_EPS_172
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
[0, 1015406976, 2025762176, 3031065600, 4031317248, 5026517120, 6016665216, 7001761536, 7981806080, 8956798848,
  9926739840, 10891629056, 11851466496, 12806252160, 13755986048, 14700668160, 15640298496, 16574877056, 17504403840, 18428878848,
  19348302080, 20262673536, 21171993216, 22076261120, 22975477248, 23869641600, 24758754176, 25642814976, 26521824000, 27395781248,
  28264686720, 29128540416, 29987342336, 30841092480, 31689790848, 32533437440, 33372032256, 34205575296, 35034066560, 35857506048,
  36675893760, 37489229696, 38297513856, 39100746240, 39898926848, 40692055680, 41480132736, 42263158016, 43041131520, 43814053248,
  44581923200, 45344741376, 46102507776, 46855222400, 47602885248, 48345496320, 49083055616, 49815563136, 50543018880, 51265422848,
  51982775040, 52695075456, 53402324096, 54104520960, 54801666048, 55493759360, 56180800896, 56862790656, 57539728640, 58211614848,
  58878449280, 59540231936, 60196962816, 60848641920, 61495269248, 62136844800, 62773368576, 63404840576, 64031260800, 64652629248,
  65268945920, 65880210816, 66486423936, 67087585280, 67683694848, 68274752640, 68860758656, 69441712896, 70017615360, 70588466048,
  71154264960, 71715012096, 72270707456, 72821351040, 73366942848, 73907482880, 74442971136, 74973407616, 75498792320, 76019125248,
  76534406400, 77044635776, 77549813376, 78049939200, 78545013248, 79035035520, 79520006016, 79999924736, 80474791680, 80944606848,
  81409370240, 81869081856, 82323741696, 82773349760, 83217906048, 83657410560, 84091863296, 84521264256, 84945613440, 85364910848,
  85779156480, 86188350336, 86592492416, 86991582720, 87385621248, 87774608000, 88158542976, 88537426176, 88911257600, 89280037248,
  89643765120, 90002441216, 90356065536, 90704638080, 91048158848, 91386627840, 91720045056, 92048410496, 92371724160, 92689986048,
  93003196160, 93311354496, 93614461056, 93912515840, 94205518848, 94493470080, 94776369536, 95054217216, 95327013120, 95594757248,
  95857449600, 96115090176, 96367678976, 96615216000, 96857701248, 97095134720, 97327516416, 97554846336, 97777124480, 97994350848,
  98206525440, 98413648256, 98615719296, 98812738560, 99004706048, 99191621760, 99373485696, 99550297856, 99722058240, 99888766848,
  100050423680, 100207028736, 100358582016, 100505083520, 100646533248, 100782931200, 100914277376, 101040571776, 101161814400, 101278005248,
  101389144320, 101495231616, 101596267136, 101692250880, 101783182848, 101869063040, 101949891456, 102025668096, 102096392960, 102162066048,
  102222687360, 102278256896, 102328774656, 102374240640, 102414654848, 102450017280, 102480327936, 102505586816, 102525793920, 102540949248,
  102551052800, 102556104576, 102556104576, 102551052800, 102540949248, 102525793920, 102505586816, 102480327936, 102450017280, 102414654848,
  102374240640, 102328774656, 102278256896, 102222687360, 102162066048, 102096392960, 102025668096, 101949891456, 101869063040, 101783182848,
  101692250880, 101596267136, 101495231616, 101389144320, 101278005248, 101161814400, 101040571776, 100914277376, 100782931200, 100646533248,
  100505083520, 100358582016, 100207028736, 100050423680, 99888766848, 99722058240, 99550297856, 99373485696, 99191621760, 99004706048,
  98812738560, 98615719296, 98413648256, 98206525440, 97994350848, 97777124480, 97554846336, 97327516416, 97095134720, 96857701248,
  96615216000, 96367678976, 96115090176, 95857449600, 95594757248, 95327013120, 95054217216, 94776369536, 94493470080, 94205518848,
  93912515840, 93614461056, 93311354496, 93003196160, 92689986048, 92371724160, 92048410496, 91720045056, 91386627840, 91048158848,
  90704638080, 90356065536, 90002441216, 89643765120, 89280037248, 88911257600, 88537426176, 88158542976, 87774608000, 87385621248,
  86991582720, 86592492416, 86188350336, 85779156480, 85364910848, 84945613440, 84521264256, 84091863296, 83657410560, 83217906048,
  82773349760, 82323741696, 81869081856, 81409370240, 80944606848, 80474791680, 79999924736, 79520006016, 79035035520, 78545013248,
  78049939200, 77549813376, 77044635776, 76534406400, 76019125248, 75498792320, 74973407616, 74442971136, 73907482880, 73366942848,
  72821351040, 72270707456, 71715012096, 71154264960, 70588466048, 70017615360, 69441712896, 68860758656, 68274752640, 67683694848,
  67087585280, 66486423936, 65880210816, 65268945920, 64652629248, 64031260800, 63404840576, 62773368576, 62136844800, 61495269248,
  60848641920, 60196962816, 59540231936, 58878449280, 58211614848, 57539728640, 56862790656, 56180800896, 55493759360, 54801666048,
  54104520960, 53402324096, 52695075456, 51982775040, 51265422848, 50543018880, 49815563136, 49083055616, 48345496320, 47602885248,
  46855222400, 46102507776, 45344741376, 44581923200, 43814053248, 43041131520, 42263158016, 41480132736, 40692055680, 39898926848,
  39100746240, 38297513856, 37489229696, 36675893760, 35857506048, 35034066560, 34205575296, 33372032256, 32533437440, 31689790848,
  30841092480, 29987342336, 29128540416, 28264686720, 27395781248, 26521824000, 25642814976, 24758754176, 23869641600, 22975477248,
  22076261120, 21171993216, 20262673536, 19348302080, 18428878848, 17504403840, 16574877056, 15640298496, 14700668160, 13755986048,
  12806252160, 11851466496, 10891629056, 9926739840, 8956798848, 7981806080, 7001761536, 6016665216, 5026517120, 4031317248,
  3031065600, 2025762176, 1015406976, 0]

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
[0, 146064609, 291410412, 436037329, 579945271, 723134142, 865603835, 1007354234, 1148385213, 1288696635,
  1428288351, 1567160200, 1705312006, 1842743582, 1979454723, 2115445209, 2250714801, 2385263280, 2519090443, 2652196106,
  2784580100, 2916242273, 3047182488, 3177400629, 3306896591, 3435670283, 3563721629, 3691050567, 3817657048, 3943541037,
  4068702512, 4193141463, 4316857892, 4439851812, 4562123249, 4683672238, 4804498827, 4924603072, 5043985039, 5162644804,
  5280582453, 5397798079, 5514291784, 5630063678, 5745113878, 5859442509, 5973049703, 6085935599, 6198100341, 6309544079,
  6420266969, 6530269173, 6639550855, 6748112187, 6855953342, 6963074498, 7069475837, 7175157548, 7280119834, 7384362898,
  7487886944, 7590692178, 7692778806, 7794147034, 7894797069, 7994729115, 8093943382, 8192440078, 8290219409, 8387281578,
  8483626786, 8579255231, 8674167108, 8768362608, 8861841918, 8954605221, 9046652695, 9137984514, 9228600846, 9318501853,
  9407687691, 9496158511, 9583914458, 9670955671, 9757282281, 9842894411, 9927792174, 10011975674, 10095445007, 10178200258,
  10260241500, 10341568797, 10422182200, 10502081750, 10581267473, 10659739385, 10737497485, 10814541762, 10890872191, 10966488728,
  11041391316, 11115579881, 11189054330, 11261814556, 11333860430, 11405191808, 11475808523, 11545710389, 11614897200, 11683368726,
  11751124715, 11818164892, 11884488957, 11950096584, 12014987421, 12079161089, 12142617179, 12205355253, 12267374844, 12328675451,
  12389256541, 12449117544, 12508257854, 12566676826, 12624373775, 12681347975, 12737598655, 12793124997, 12847926136, 12902001155,
  12955349084, 13007968893, 13059859494, 13111019733, 13161448387, 13211144160, 13260105678, 13308331482, 13355820020, 13402569641,
  13448578585, 13493844969, 13538366777, 13582141839, 13625167811, 13667442139, 13708966945, 13749744397, 13789776543, 13829065270,
  13867612510, 13905420159, 13942490796, 13978825640, 14014426516, 14049295214, 14083433487, 14116843048, 14149525576, 14181482710,
  14212716053, 14243227125, 14273017453, 14302088528, 14330441803, 14358078692, 14385000572, 14411208733, 14436704477, 14461489066,
  14485563725, 14508929639, 14531587905, 14553539631, 14574785886, 14595327700, 14615166063, 14634301926, 14652736199, 14670469753,
  14687503365, 14703837824, 14719473878, 14734412235, 14748653561, 14762198480, 14775048249, 14787204641, 14798668020, 14809438822,
  14819517324, 14828903758, 14837598429, 14845601478, 14852913000, 14859533775, 14865463799, 14870703020, 14875251338, 14879108605,
  14882274623, 14884749144, 14886532002, 14887622846, 14888021272, 14887726825, 14886739132, 14885057627, 14882681689, 14879610782,
  14875844169, 14871381496, 14866222051, 14860364911, 14853809091, 14846553541, 14838597147, 14829938888, 14820577514, 14810511706,
  14799740073, 14788261152, 14776073577, 14763175731, 14749565920, 14735242367, 14720203478, 14704447445, 14687971972, 14670775093,
  14652854653, 14634208228, 14614833611, 14594728151, 14573889488, 14552314709, 14530001085, 14506945689, 14483145454, 14458597216,
  14433297647, 14407243250, 14380430409, 14352855353, 14324514154, 14295402729, 14265516780, 14234852009, 14203403727, 14171167036,
  14138136818, 14104307718, 14069674129, 14034230182, 13997969717, 13960886272, 13922973056, 13884223011, 13844628581, 13804181791,
  13762874214, 13720696921, 13677640431, 13633694656, 13588848828, 13543091449, 13496410101, 13448791377, 13400220727, 13350682255,
  13300158474, 13248629943, 13196074817, 13142468187, 13087780355, 13032616875, 12976985669, 12920873358, 12864260958, 12807156410,
  12749556833, 12691552923, 12632970379, 12573889488, 12514307237, 12454220574, 12393626403, 12332521587, 12270902943, 12208767246,
  12146105320, 12082919753, 12019207176, 11954964173, 11890187276, 11824872966, 11759011480, 11692605391, 11625651017, 11558144634,
  11490082432, 11421454090, 11352262167, 11282502699, 11212171630, 11141264853, 11069778191, 10997707402, 10925048169, 10851789178,
  10777932903, 10703474805, 10628410265, 10552734583, 10476442978, 10399618356, 10322329095, 10244393857, 10165822254, 10086594007,
  10006703615, 9926160866, 9844944672, 9763049240, 9680563686, 9597386818, 9513512455, 9428934321, 9343645978, 9257640871,
  9170912322, 9083470630, 8995291631, 8906368204, 8816693033, 8726276673, 8635093443, 8543135554, 8450413714, 8356900985,
  8262646560, 8167603579, 8071743788, 7975058181, 7877537480, 7779172189, 7679973418, 7579910256, 7478972421, 7377149373,
  7274430231, 7170826307, 7066303587, 6960850214, 6854454000, 6747136687, 6638869125, 6529585931, 6419327653, 6308067819,
  6195769314, 6082457997, 5968073708, 5852651871, 5736118091, 5618493568, 5499749512, 5379865099, 5258824419, 5136603199,
  5013175962, 4888523810, 4762623109, 4635449360, 4506978838, 4377179232, 4246046506, 4113525329, 3979583872, 3844188577,
  3707303709, 3568891075, 3428910894, 3287319611, 3144071801, 2999118125, 2852417137, 2703896973, 2553495835, 2401146694,
  2246776028, 2090303148, 1931639628, 1770686908, 1607339427, 1441466090, 1272925932, 1101556851, 927169261, 749540641,
  568399331, 383413552, 194162839, 0]

private def eVec130 : List Nat :=
[0, 12687668, 25304675, 37850548, 50324820, 62727031, 75056727, 87313458, 99496784, 111606267,
  123641478, 135601994, 147487396, 159297273, 171031218, 182688833, 194269722, 205773503, 217199803, 228548259,
  239818518, 251010238, 262123087, 273156741, 284110888, 294985224, 305779454, 316493294, 327126467, 337678707,
  348149756, 358539364, 368847290, 379073304, 389217180, 399278704, 409257668, 419153873, 428967128, 438697250,
  448344062, 457907397, 467387094, 476783001, 486094970, 495322865, 504466552, 513525908, 522500815, 531391162,
  540196846, 548917767, 557553837, 566104969, 574571086, 582952116, 591247993, 599458656, 607584053, 615624134,
  623578859, 631448190, 639232096, 646930551, 654543537, 662071039, 669513046, 676869556, 684140568, 691326090,
  698426132, 705440710, 712369844, 719213561, 725971890, 732644867, 739232529, 745734922, 752152093, 758484094,
  764730983, 770892819, 776969668, 782961598, 788868684, 794691000, 800428629, 806081654, 811650163, 817134248,
  822534005, 827849533, 833080933, 838228312, 843291779, 848271445, 853167428, 857979845, 862708818, 867354473,
  871916937, 876396342, 880792822, 885106512, 889337553, 893486087, 897552259, 901536217, 905438111, 909258093,
  912996319, 916652947, 920228138, 923722052, 927134856, 930466717, 933717804, 936888288, 939978343, 942988145,
  945917872, 948767703, 951537821, 954228409, 956839653, 959371740, 961824860, 964199204, 966494964, 968712335,
  970851514, 972912697, 974896085, 976801878, 978630279, 980381491, 982055721, 983653174, 985174059, 986618585,
  987986963, 989279405, 990496125, 991637337, 992703256, 993694100, 994610446, 995452867, 996221932, 996918204,
  997542245, 998094609, 998575848, 998986509, 999327135, 999598264, 999800432, 999934168, 1000000000, 999998449,
  999930034, 999795269, 999594664, 999328727, 998997959, 998602859, 998143922, 997621640, 997036498, 996388982,
  995679571, 994908740, 994076963, 993184708, 992232440, 991220621, 990149709, 989020159, 987832422, 986586945,
  985284172, 983924545, 982508500, 981036471, 979508890, 977926183, 976288775, 974597086, 972851534, 971052533,
  969200494, 967295826, 965338933, 963330216, 961270076, 959158906, 956997100, 954785047, 952523134, 950211743,
  947851257, 945442052, 942984504, 940478983, 937925859, 935325499, 932678266, 929984519, 927244618, 924458916,
  921627767, 918751520, 915830522, 912865116, 909855646, 906802449, 903705862, 900566218, 897383850, 894159085,
  890892251, 887583669, 884233662, 880842548, 877410643, 873938262, 870425715, 866873311, 863281358, 859650158,
  855980015, 852271228, 848524093, 844738907, 840915961, 837055547, 833157951, 829223461, 825252361, 821244931,
  817201451, 813122199, 809007449, 804857475, 800672548, 796452937, 792198908, 787910726, 783588654, 779232953,
  774843881, 770421695, 765966649, 761478997, 756958989, 752406874, 747822900, 743207311, 738560350, 733882258,
  729173276, 724433641, 719663588, 714863352, 710033165, 705173256, 700283856, 695365190, 690417484, 685440961,
  680435843, 675402349, 670340699, 665251108, 660133792, 655016476, 649899160, 644781844, 639664528, 634547212,
  629429896, 624312580, 619195264, 614077948, 608960632, 603843316, 598726000, 593608684, 588491368, 583374052,
  578256736, 573139420, 568022104, 562904788, 557787472, 552670156, 547552840, 542435524, 537318208, 532200892,
  527083576, 521966260, 516848944, 511731628, 506614312, 501496996, 496379680, 491262364, 486145048, 481027732,
  475910416, 470793100, 465675784, 460558468, 455441152, 450323836, 445206520, 440089204, 434971888, 429854572,
  424737256, 419619940, 414502624, 409385308, 404267992, 399150676, 394033360, 388916044, 383798728, 378681412,
  373564096, 368446780, 363329464, 358212148, 353094832, 347977516, 342860200, 337742884, 332625568, 327508252,
  322390936, 317273620, 312156304, 307038988, 301921672, 296804356, 291687040, 286569724, 281452408, 276335092,
  271217776, 266100460, 260983144, 255865828, 250748512, 245631196, 240513880, 235396564, 230279248, 225161932,
  220044616, 214927300, 209809984, 204692668, 199575352, 194458036, 189340720, 184223404, 179106088, 173988772,
  168871456, 163754140, 158636824, 153519508, 148402192, 143284876, 138167559, 133050242, 127932925, 122815608,
  117698291, 112580974, 107463657, 102346340, 97229023, 92111706, 86994389, 81877072, 76759755, 71642438,
  66525121, 61407804, 56290487, 51173170, 46055853, 40938536, 35821219, 30703902, 25586585, 20469268,
  15351951, 10234634, 5117317, 0]

private def u130 : List Nat :=
[0, 146064610, 291410413, 436037330, 579945272, 723134143, 865603836, 1007354235, 1148385214, 1288696636,
  1428288352, 1567160201, 1705312007, 1842743583, 1979454724, 2115445210, 2250714802, 2385263281, 2519090444, 2652196107,
  2784580101, 2916242274, 3047182489, 3177400630, 3306896592, 3435670284, 3563721630, 3691050568, 3817657049, 3943541038,
  4068702513, 4193141464, 4316857893, 4439851813, 4562123250, 4683672239, 4804498828, 4924603073, 5043985040, 5162644805,
  5280582454, 5397798080, 5514291785, 5630063679, 5745113879, 5859442510, 5973049704, 6085935600, 6198100342, 6309544080,
  6420266970, 6530269174, 6639550856, 6748112188, 6855953343, 6963074499, 7069475838, 7175157549, 7280119835, 7384362899,
  7487886945, 7590692179, 7692778807, 7794147035, 7894797070, 7994729116, 8093943383, 8192440079, 8290219410, 8387281579,
  8483626787, 8579255232, 8674167109, 8768362609, 8861841919, 8954605222, 9046652696, 9137984515, 9228600847, 9318501854,
  9407687692, 9496158512, 9583914459, 9670955672, 9757282282, 9842894412, 9927792175, 10011975675, 10095445008, 10178200259,
  10260241501, 10341568798, 10422182201, 10502081751, 10581267474, 10659739386, 10737497486, 10814541763, 10890872192, 10966488729,
  11041391317, 11115579882, 11189054331, 11261814557, 11333860431, 11405191809, 11475808524, 11545710390, 11614897201, 11683368727,
  11751124716, 11818164893, 11884488958, 11950096585, 12014987422, 12079161090, 12142617180, 12205355254, 12267374845, 12328675452,
  12389256542, 12449117545, 12508257855, 12566676827, 12624373776, 12681347976, 12737598656, 12793124998, 12847926137, 12902001156,
  12955349085, 13007968894, 13059859495, 13111019734, 13161448388, 13211144161, 13260105679, 13308331483, 13355820021, 13402569642,
  13448578586, 13493844970, 13538366778, 13582141840, 13625167812, 13667442140, 13708966946, 13749744398, 13789776544, 13829065271,
  13867612511, 13905420160, 13942490797, 13978825641, 14014426517, 14049295215, 14083433488, 14116843049, 14149525577, 14181482711,
  14212716054, 14243227126, 14273017454, 14302088529, 14330441804, 14358078693, 14385000573, 14411208734, 14436704478, 14461489067,
  14485563726, 14508929640, 14531587906, 14553539632, 14574785887, 14595327701, 14615166064, 14634301927, 14652736200, 14670469754,
  14687503366, 14703837825, 14719473879, 14734412236, 14748653562, 14762198481, 14775048250, 14787204642, 14798668021, 14809438823,
  14819517325, 14828903759, 14837598430, 14845601479, 14852913001, 14859533776, 14865463800, 14870703021, 14875251339, 14879108606,
  14882274624, 14884749145, 14886532003, 14887622847, 14888021273, 14887726826, 14886739133, 14885057628, 14882681690, 14879610783,
  14875844170, 14871381497, 14866222052, 14860364912, 14853809092, 14846553542, 14838597148, 14829938889, 14820577515, 14810511707,
  14799740074, 14788261153, 14776073578, 14763175732, 14749565921, 14735242368, 14720203479, 14704447446, 14687971973, 14670775094,
  14652854654, 14634208229, 14614833612, 14594728152, 14573889489, 14552314710, 14530001086, 14506945690, 14483145455, 14458597217,
  14433297648, 14407243251, 14380430410, 14352855354, 14324514155, 14295402730, 14265516781, 14234852010, 14203403728, 14171167037,
  14138136819, 14104307719, 14069674130, 14034230183, 13997969718, 13960886273, 13922973057, 13884223012, 13844628582, 13804181792,
  13762874215, 13720696922, 13677640432, 13633694657, 13588848829, 13543091450, 13496410102, 13448791378, 13400220728, 13350682256,
  13300158475, 13248629944, 13196074818, 13142468188, 13087780356, 13032616876, 12976985670, 12920873359, 12864260959, 12807156411,
  12749556834, 12691552924, 12632970380, 12573889489, 12514307238, 12454220575, 12393626404, 12332521588, 12270902944, 12208767247,
  12146105321, 12082919754, 12019207177, 11954964174, 11890187277, 11824872967, 11759011481, 11692605392, 11625651018, 11558144635,
  11490082433, 11421454091, 11352262168, 11282502700, 11212171631, 11141264854, 11069778192, 10997707403, 10925048170, 10851789179,
  10777932904, 10703474806, 10628410266, 10552734584, 10476442979, 10399618357, 10322329096, 10244393858, 10165822255, 10086594008,
  10006703616, 9926160867, 9844944673, 9763049241, 9680563687, 9597386819, 9513512456, 9428934322, 9343645979, 9257640872,
  9170912323, 9083470631, 8995291632, 8906368205, 8816693034, 8726276674, 8635093444, 8543135555, 8450413715, 8356900986,
  8262646561, 8167603580, 8071743789, 7975058182, 7877537481, 7779172190, 7679973419, 7579910257, 7478972422, 7377149374,
  7274430232, 7170826308, 7066303588, 6960850215, 6854454001, 6747136688, 6638869126, 6529585932, 6419327654, 6308067820,
  6195769315, 6082457998, 5968073709, 5852651872, 5736118092, 5618493569, 5499749513, 5379865100, 5258824420, 5136603200,
  5013175963, 4888523811, 4762623110, 4635449361, 4506978839, 4377179233, 4246046507, 4113525330, 3979583873, 3844188578,
  3707303710, 3568891076, 3428910895, 3287319612, 3144071802, 2999118126, 2852417138, 2703896974, 2553495836, 2401146695,
  2246776029, 2090303149, 1931639629, 1770686909, 1607339428, 1441466091, 1272925933, 1101556852, 927169262, 749540642,
  568399332, 383413553, 194162840, 0]

private def c172_m0 : List Nat :=
[0, 121184949, 241782888, 361793774, 481217555, 600054170, 718303549, 835965614, 953040275, 1069527436,
  1185426988, 1300738814, 1415462785, 1529598762, 1643146596, 1756106126, 1868477178, 1980259567, 2091453094, 2202057550,
  2312072710, 2421498337, 2530334180, 2638579972, 2746235433, 2853300267, 2959774162, 3065656790, 3170947805, 3275646845,
  3379753530, 3483267460, 3586188216, 3688515360, 3790248434, 3891386957, 3991930426, 4091878316, 4191230077, 4289985134,
  4388142885, 4485702702, 4582663927, 4679025873, 4774787822, 4869949022, 4964508689, 5058465999, 5151820092, 5244570067,
  5336714978, 5428253835, 5519185597, 5609509172, 5699223409, 5788327096, 5876818954, 5964697628, 6051961682, 6138609586,
  6224639705, 6310050273, 6394842658, 6479018209, 6562578257, 6645524117, 6727857442, 6809580035, 6890693140, 6971197982,
  7051095744, 7130387617, 7209074773, 7287158367, 7364639536, 7441519374, 7517798982, 7593479445, 7668561828, 7743047180,
  7816936505, 7890230762, 7962930947, 8035038090, 8106553097, 8177476827, 8247810230, 8317554213, 8386709690, 8455277697,
  8523259055, 8590654540, 8657464937, 8723691070, 8789333687, 8854393517, 8918871272, 8982767645, 9046083309, 9108818949,
  9170975231, 9232552772, 9293552170, 9353974035, 9413818957, 9473087569, 9531780423, 9589897957, 9647440652, 9704408970,
  9760803898, 9816625403, 9871873920, 9926549863, 9980653626, 10034185583, 10087146088, 10139535473, 10191354051, 10242602079,
  10293279827, 10343387544, 10392925459, 10441893778, 10490292685, 10538122308, 10585382788, 10632074244, 10678196772, 10723750447,
  10768735281, 10813151303, 10856998517, 10900276905, 10942986424, 10985127008, 11026698566, 11067700982, 11108134076, 11147997682,
  11187291610, 11226015643, 11264169539, 11301753029, 11338766327, 11375210044, 11411083733, 11446387006, 11481119358, 11515280256,
  11548869227, 11581885677, 11614328983, 11646199043, 11677495167, 11708216634, 11738362690, 11767932548, 11796925387, 11825340353,
  11853176655, 11880433368, 11907109530, 11933204142, 11958716273, 11983644846, 12007988747, 12031746930, 12054918198, 12077501648,
  12099496108, 12120900250, 12141712700, 12161932039, 12181556801, 12200585593, 12219016849, 12236848954, 12254080240, 12270708986,
  12286733546, 12302152086, 12316962714, 12331163478, 12344752563, 12357727995, 12370087432, 12381828781, 12392949807, 12403448072,
  12413321302, 12422566887, 12431182438, 12439165147, 12446512345, 12453221212, 12459288822, 12464712174, 12469488143, 12473613473,
  12477084818, 12479898714, 12482051574, 12483539693, 12484359200, 12484506222, 12483976588, 12482765965, 12480869849, 12478283555,
  12475002203, 12471020709, 12466333764, 12460935826, 12454821099, 12447983576, 12440416869, 12432114266, 12423068703, 12413272729,
  12402718465, 12391397563, 12379301147, 12366419779, 12352743309, 12338260824, 12322960528, 12306829583, 12289853926, 12272017984,
  12253304322, 12233693123, 12213160547, 12192243606, 12170940595, 12149249784, 12127169431, 12104759376, 12082046865, 12058937477,
  12035429409, 12011516572, 11987201391, 11962482007, 11937356540, 11911823089, 11885875347, 11859515765, 11832742383, 11805553218,
  11777946269, 11749914991, 11721452753, 11692566599, 11663263655, 11633523309, 11603338703, 11572726385, 11541679462, 11510200474,
  11478311111, 11445975597, 11413186788, 11379947175, 11346264187, 11312125618, 11277529038, 11242471978, 11206951961, 11170966468,
  11134518052, 11097604165, 11060217053, 11022354060, 10984017774, 10945205506, 10905925176, 10866163403, 10825901199, 10785146504,
  10743896434, 10702241681, 10660007942, 10617275500, 10574041341, 10530302408, 10486055604, 10441297787, 10396025772, 10350236329,
  10303920281, 10257080211, 10209712748, 10161814471, 10113381910, 10064411541, 10014893599, 9964830652, 9914219015, 9863054959,
  9811334672, 9759047827, 9706196980, 9652778162, 9598787314, 9544220323, 9489073009, 9433341125, 9377020349, 9320099363,
  9262580635, 9204459622, 9145731700, 9086392164, 9026436228, 8965946792, 8904992228, 8843391193, 8781153293, 8718258244,
  8654700539, 8590489959, 8525605410, 8460041092, 8393886115, 8327039280, 8259494399, 8191245188, 8122285204, 8052607882,
  7982206538, 7911091461, 7839238481, 7766640468, 7693290097, 7619197914, 7544338229, 7468703243, 7392303655, 7315112517,
  7237179011, 7158456268, 7078916021, 6998549254, 6917346677, 6835298781, 6752416665, 6668669403, 6584046701, 6498538004,
  6412132418, 6324841239, 6236630437, 6147488140, 6057402143, 5966394170, 5874435052, 5781459388, 5687507706, 5592553512,
  5496559671, 5399552018, 5301470370, 5202350126, 5102116864, 5000791758, 4898345987, 4794758698, 4690013949, 4584087432,
  4476953634, 4368593619, 4258983712, 4148099370, 4035916822, 3922403709, 3807555941, 3691318130, 3573658386, 3454543085,
  3333936421, 3211800122, 3088094323, 2962775376, 2835797753, 2707112002, 2576676551, 2444419397, 2310278582, 2174186899,
  2036070622, 1895848825, 1753432807, 1608723682, 1461615498, 1311976683, 1159665676, 1004519606, 846347865, 684926499,
  519981700, 351178107, 178088092, 0]

private def c172_out : List Nat :=
[0, 121184870, 241782731, 361793539, 481217243, 600053781, 718303084, 835965073, 953039660, 1069526747,
  1185426226, 1300737979, 1415461877, 1529597782, 1643145545, 1756105004, 1868475986, 1980258305, 2091451764, 2202056152,
  2312071244, 2421496804, 2530332580, 2638578306, 2746233702, 2853298471, 2959772302, 3065654866, 3170945819, 3275644797,
  3379751420, 3483265289, 3586185985, 3688513070, 3790246085, 3891384549, 3991927961, 4091875794, 4191227499, 4289982500,
  4388140196, 4485699958, 4582661129, 4679023021, 4774784917, 4869946065, 4964505680, 5058462940, 5151816983, 5244566908,
  5336711770, 5428250579, 5519182294, 5609505822, 5699220013, 5788323654, 5876815466, 5964694096, 6051958106, 6138605967,
  6224636043, 6310046569, 6394838912, 6479014422, 6562574430, 6645520250, 6727853536, 6809576091, 6890689158, 6971193962,
  7051091687, 7130383523, 7209070643, 7287154202, 7364635336, 7441515140, 7517794715, 7593475145, 7668557496, 7743042817,
  7816932111, 7890226338, 7962926493, 8035033607, 8106548585, 8177472286, 8247805662, 8317549618, 8386705068, 8455273048,
  8523254380, 8590649840, 8657460212, 8723686321, 8789328914, 8854388721, 8918866454, 8982762805, 9046078447, 9108814066,
  9170970327, 9232547848, 9293547227, 9353969073, 9413813976, 9473082570, 9531775406, 9589892922, 9647435600, 9704403902,
  9760798814, 9816620304, 9871868806, 9926544734, 9980648483, 10034180427, 10087140919, 10139530292, 10191348858, 10242596874,
  10293274610, 10343382316, 10392920220, 10441888529, 10490287427, 10538117041, 10585377512, 10632068960, 10678191480, 10723745147,
  10768729974, 10813145989, 10856993197, 10900271579, 10942981093, 10985121672, 11026693225, 11067695637, 11108128727, 11147992330,
  11187286255, 11226010286, 11264164180, 11301747668, 11338760965, 11375204681, 11411078370, 11446381643, 11481113995, 11515274894,
  11548863866, 11581880317, 11614323624, 11646193686, 11677489812, 11708211281, 11738357340, 11767927201, 11796920044, 11825335013,
  11853171320, 11880428038, 11907104205, 11933198823, 11958710959, 11983639538, 12007983446, 12031741636, 12054912911, 12077496368,
  12099490836, 12120894986, 12141707444, 12161926792, 12181551563, 12200580364, 12219011630, 12236843745, 12254075041, 12270703797,
  12286728368, 12302146919, 12316957559, 12331158335, 12344747432, 12357722877, 12370082327, 12381823689, 12392944728, 12403443007,
  12413316251, 12422561851, 12431177417, 12439160141, 12446507354, 12453216236, 12459283862, 12464707230, 12469483215, 12473608562,
  12477079924, 12479893837, 12482046714, 12483534850, 12484354374, 12484501414, 12483971798, 12482761193, 12480865096, 12478278821,
  12474997488, 12471016013, 12466329088, 12460931171, 12454816464, 12447978962, 12440412276, 12432109694, 12423064153, 12413268200,
  12402713958, 12391393078, 12379296685, 12366415340, 12352738893, 12338256431, 12322956158, 12306825237, 12289849604, 12272013686,
  12253300049, 12233688875, 12213156323, 12192239407, 12170936421, 12149245634, 12127165306, 12104755276, 12082042790, 12058933427,
  12035425384, 12011512572, 11987197416, 11962478057, 11937352615, 11911819189, 11885871472, 11859511915, 11832738557, 11805549417,
  11777942493, 11749911239, 11721449026, 11692562896, 11663259976, 11633519655, 11603335074, 11572722780, 11541675882, 11510196919,
  11478307580, 11445972090, 11413183305, 11379943717, 11346260753, 11312122208, 11277525652, 11242468617, 11206948625, 11170963156,
  11134514765, 11097600902, 11060213814, 11022350845, 10984014583, 10945202340, 10905922035, 10866160287, 10825898108, 10785143438,
  10743893392, 10702238664, 10660004950, 10617272533, 10574038398, 10530299490, 10486052710, 10441294917, 10396022926, 10350233508,
  10303917484, 10257077439, 10209710001, 10161811749, 10113379213, 10064408869, 10014890951, 9964828029, 9914216417, 9863052386,
  9811332123, 9759045303, 9706194481, 9652775688, 9598784865, 9544217899, 9489070610, 9433338750, 9377017999, 9320097038,
  9262578335, 9204457347, 9145729450, 9086389939, 9026434027, 8965944615, 8904990076, 8843389066, 8781151191, 8718256166,
  8654698486, 8590487931, 8525603407, 8460039113, 8393884161, 8327037350, 8259492493, 8191243307, 8122283347, 8052606050,
  7982204731, 7911089679, 7839236724, 7766638736, 7693288390, 7619196231, 7544336571, 7468701610, 7392302047, 7315110934,
  7237177453, 7158454735, 7078914513, 6998547771, 6917345219, 6835297348, 6752415256, 6668668019, 6584045342, 6498536670,
  6412131109, 6324839955, 6236629178, 6147486906, 6057400933, 5966392984, 5874433891, 5781458251, 5687506593, 5592552424,
  5496558607, 5399550979, 5301469356, 5202349137, 5102115900, 5000790819, 4898345073, 4794757809, 4690013085, 4584086593,
  4476952819, 4368592829, 4258982947, 4148098630, 4035916107, 3922403019, 3807555275, 3691317489, 3573657770, 3454542494,
  3333935855, 3211799581, 3088093806, 2962774883, 2835797284, 2707111558, 2576676132, 2444419002, 2310278212, 2174186554,
  2036070302, 1895848530, 1753432537, 1608723437, 1461615278, 1311976488, 1159665505, 1004519460, 846347743, 684926402,
  519981627, 351178058, 178088067, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 403 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 273 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 75934044 76522680 1000000 tailC_130_1024 273 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 160483342541 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    160483342541 * 588636 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 403, (runPrimalTours 403 130 1024 60 (gsInitList180 403)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 403) (b := 130) (epsP := 1024) (s_sub_b := 273) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 75934044) (bp := 76522680) (p := 588636) (q := 1000000)
    (D := 1000000000) (A := 160483342541) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 403 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 231) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 403 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 231) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 403 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 403 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 403 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 403 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 403 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 403 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 403 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 403 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 121184868 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 403 W14_D_FIN W14_EPS_172 (runCone 403 w14OuterCone c172_out) = 121184868 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 121184868 D24 (370249 * 370249) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 403 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 403 403 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 403 403 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 403, (gsSchedUQ24_180 403 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 403 w14OuterStages = (runPrimalTours 403 172 W14_EPS_172 18 (runPrimalTours 403 130 W14_EPS_PRE 60 (gsInitList180 403))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 403 w14OuterStages = (runPrimalTours 403 172 44000 18 (runPrimalTours 403 130 1024 60 (gsInitList180 403))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 403 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 403) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 403) (le_refl 403)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 403) (le_refl 403)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 121184868 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 403 W14_D_FIN W14_EPS_172
            (runCone 403 w14OuterCone (gsSchedUQ24_180 403 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 403 W14_D_FIN W14_EPS_172 (runCone 403 w14OuterCone c172_out) := hmono_n
      _ = 121184868 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((121184868 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((370249 * 370249 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
