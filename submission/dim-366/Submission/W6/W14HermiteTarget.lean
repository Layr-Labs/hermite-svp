import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 366` Hermite Multiplier (`gamma = 26953209 / 1000000 = 26.953209`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `110531692` (`gamma_exact = 26.953175 <= 26.953209`).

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
def W14_GAMMA_NUM : Nat := 26953209
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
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
[0, 921949120, 1838846464, 2750692032, 3657485824, 4559227840, 5455918080, 6347556544, 7234143232, 8115678144,
  8992161280, 9863592640, 10729972224, 11591300032, 12447576064, 13298800320, 14144972800, 14986093504, 15822162432, 16653179584,
  17479144960, 18300058560, 19115920384, 19926730432, 20732488704, 21533195200, 22328849920, 23119452864, 23905004032, 24685503424,
  25460951040, 26231346880, 26996690944, 27756983232, 28512223744, 29262412480, 30007549440, 30747634624, 31482668032, 32212649664,
  32937579520, 33657457600, 34372283904, 35082058432, 35786781184, 36486452160, 37181071360, 37870638784, 38555154432, 39234618304,
  39909030400, 40578390720, 41242699264, 41901956032, 42556161024, 43205314240, 43849415680, 44488465344, 45122463232, 45751409344,
  46375303680, 46994146240, 47607937024, 48216676032, 48820363264, 49418998720, 50012582400, 50601114304, 51184594432, 51763022784,
  52336399360, 52904724160, 53467997184, 54026218432, 54579387904, 55127505600, 55670571520, 56208585664, 56741548032, 57269458624,
  57792317440, 58310124480, 58822879744, 59330583232, 59833234944, 60330834880, 60823383040, 61310879424, 61793324032, 62270716864,
  62743057920, 63210347200, 63672584704, 64129770432, 64581904384, 65028986560, 65471016960, 65907995584, 66339922432, 66766797504,
  67188620800, 67605392320, 68017112064, 68423780032, 68825396224, 69221960640, 69613473280, 69999934144, 70381343232, 70757700544,
  71129006080, 71495259840, 71856461824, 72212612032, 72563710464, 72909757120, 73250752000, 73586695104, 73917586432, 74243425984,
  74564213760, 74879949760, 75190633984, 75496266432, 75796847104, 76092376000, 76382853120, 76668278464, 76948652032, 77223973824,
  77494243840, 77759462080, 78019628544, 78274743232, 78524806144, 78769817280, 79009776640, 79244684224, 79474540032, 79699344064,
  79919096320, 80133796800, 80343445504, 80548042432, 80747587584, 80942080960, 81131522560, 81315912384, 81495250432, 81669536704,
  81838771200, 82002953920, 82162084864, 82316164032, 82465191424, 82609167040, 82748090880, 82881962944, 83010783232, 83134551744,
  83253268480, 83366933440, 83475546624, 83579108032, 83677617664, 83771075520, 83859481600, 83942835904, 84021138432, 84094389184,
  84162588160, 84225735360, 84283830784, 84336874432, 84384866304, 84427806400, 84465694720, 84498531264, 84526316032, 84549049024,
  84566730240, 84579359680, 84586937344, 84589463232, 84586937344, 84579359680, 84566730240, 84549049024, 84526316032, 84498531264,
  84465694720, 84427806400, 84384866304, 84336874432, 84283830784, 84225735360, 84162588160, 84094389184, 84021138432, 83942835904,
  83859481600, 83771075520, 83677617664, 83579108032, 83475546624, 83366933440, 83253268480, 83134551744, 83010783232, 82881962944,
  82748090880, 82609167040, 82465191424, 82316164032, 82162084864, 82002953920, 81838771200, 81669536704, 81495250432, 81315912384,
  81131522560, 80942080960, 80747587584, 80548042432, 80343445504, 80133796800, 79919096320, 79699344064, 79474540032, 79244684224,
  79009776640, 78769817280, 78524806144, 78274743232, 78019628544, 77759462080, 77494243840, 77223973824, 76948652032, 76668278464,
  76382853120, 76092376000, 75796847104, 75496266432, 75190633984, 74879949760, 74564213760, 74243425984, 73917586432, 73586695104,
  73250752000, 72909757120, 72563710464, 72212612032, 71856461824, 71495259840, 71129006080, 70757700544, 70381343232, 69999934144,
  69613473280, 69221960640, 68825396224, 68423780032, 68017112064, 67605392320, 67188620800, 66766797504, 66339922432, 65907995584,
  65471016960, 65028986560, 64581904384, 64129770432, 63672584704, 63210347200, 62743057920, 62270716864, 61793324032, 61310879424,
  60823383040, 60330834880, 59833234944, 59330583232, 58822879744, 58310124480, 57792317440, 57269458624, 56741548032, 56208585664,
  55670571520, 55127505600, 54579387904, 54026218432, 53467997184, 52904724160, 52336399360, 51763022784, 51184594432, 50601114304,
  50012582400, 49418998720, 48820363264, 48216676032, 47607937024, 46994146240, 46375303680, 45751409344, 45122463232, 44488465344,
  43849415680, 43205314240, 42556161024, 41901956032, 41242699264, 40578390720, 39909030400, 39234618304, 38555154432, 37870638784,
  37181071360, 36486452160, 35786781184, 35082058432, 34372283904, 33657457600, 32937579520, 32212649664, 31482668032, 30747634624,
  30007549440, 29262412480, 28512223744, 27756983232, 26996690944, 26231346880, 25460951040, 24685503424, 23905004032, 23119452864,
  22328849920, 21533195200, 20732488704, 19926730432, 19115920384, 18300058560, 17479144960, 16653179584, 15822162432, 14986093504,
  14144972800, 13298800320, 12447576064, 11591300032, 10729972224, 9863592640, 8992161280, 8115678144, 7234143232, 6347556544,
  5455918080, 4559227840, 3657485824, 2750692032, 1838846464, 921949120, 0]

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
[0, 132837167, 264952132, 396344980, 527015805, 656964710, 786191803, 914697203, 1042481034, 1169543428,
  1295884523, 1421504464, 1546403402, 1670581492, 1794038895, 1916775777, 2038792308, 2160088662, 2280665018, 2400521557,
  2519658468, 2638075954, 2755774217, 2872753463, 2989013897, 3104555725, 3219379153, 3333484387, 3446871633, 3559541100,
  3671492996, 3782727527, 3893244896, 4003045304, 4112128949, 4220496025, 4328146724, 4435081234, 4541299737, 4646802411,
  4751589430, 4855660962, 4959017169, 5061658207, 5163584226, 5264795372, 5365291784, 5465073594, 5564140924, 5662493887,
  5760132587, 5857057120, 5953267570, 6048764012, 6143546509, 6237615112, 6330969861, 6423610784, 6515537895, 6606751195,
  6697250672, 6787036301, 6876108038, 6964465826, 7052109590, 7139039239, 7225254664, 7310755738, 7395542316, 7479614231,
  7562971297, 7645613307, 7727540032, 7808751221, 7889246598, 7969025862, 8048088689, 8126434726, 8204063593, 8280974883,
  8357168157, 8432642948, 8507398755, 8581435044, 8654751246, 8727346755, 8799220927, 8870373076, 8940802476, 9010508355,
  9079489897, 9147746236, 9215276455, 9282079583, 9348154592, 9413500392, 9478115830, 9541999683, 9605150656, 9667567374,
  9729248377, 9790192115, 9850396936, 9909861079, 9968582663, 10026559671, 10083789933, 10140271105, 10196000632, 10250980638,
  10305213290, 10358700636, 10411444562, 10463447002, 10514709851, 10565235688, 10615025731, 10664081807, 10712405705, 10759999177,
  10806863938, 10853001665, 10898413999, 10943102542, 10987068813, 11030314341, 11072840616, 11114649090, 11155741178, 11196118257,
  11235781618, 11274732562, 11312972351, 11350502209, 11387323322, 11423436787, 11458843712, 11493545167, 11527542181, 11560835744,
  11593426807, 11625316280, 11656505034, 11686993845, 11716783503, 11745874757, 11774268314, 11801964840, 11828964959, 11855269927,
  11880881518, 11905800097, 11930026099, 11953559801, 11976401434, 11998551304, 12020009552, 12040776273, 12060852248, 12080237472,
  12098931893, 12116935411, 12134247878, 12150869096, 12166798817, 12182036875, 12196582918, 12210436544, 12223597296, 12236064803,
  12247838498, 12258917759, 12269302052, 12278990638, 12287983164, 12296278919, 12303876979, 12310776358, 12316976007, 12322474812,
  12327271753, 12331365579, 12334754971, 12337438538, 12339414816, 12340682440, 12341239794, 12341085183, 12340216830, 12338633140,
  12336332307, 12333312034, 12329570355, 12325105115, 12319913890, 12313994473, 12307344212, 12299960749, 12291841169, 12282982745,
  12273382548, 12263037513, 12251944474, 12240100105, 12227500908, 12214143266, 12200023410, 12185137410, 12169481185, 12153050435,
  12135840864, 12117847782, 12099066291, 12079491272, 12059117371, 12037938982, 12015950234, 11993144968, 11969516723, 11945058707,
  11919763862, 11893624631, 11866633041, 11838780664, 11810058570, 11780457280, 11749966705, 11718576076, 11686273896, 11653047747,
  11618884223, 11583768773, 11547685500, 11510616919, 11472543587, 11433443661, 11393292231, 11352059599, 11310351318, 11268175312,
  11225518201, 11182361000, 11138711651, 11094567274, 11050018564, 11004891220, 10959265528, 10913138477, 10866507013, 10819368042,
  10771718425, 10723554981, 10674874483, 10625667757, 10575937389, 10525680012, 10474892208, 10423570511, 10371711400, 10319305114,
  10266354225, 10212855051, 10158803867, 10104196865, 10049023723, 9993287000, 9936982732, 9880106863, 9822655285, 9764623823,
  9706008234, 9646804201, 9587000410, 9526599334, 9465596436, 9403987096, 9341766614, 9278930209, 9215560787, 9151726726,
  9087246687, 9022130283, 8956357235, 8889922043, 8822834494, 8755073500, 8686633267, 8617602913, 8547881244, 8477462080,
  8406339145, 8334506002, 8261956095, 8188682746, 8114696253, 8039972454, 7964504227, 7888284256, 7811323095, 7733595065,
  7655092375, 7575825734, 7495768204, 7414968978, 7333381197, 7250976606, 7167746199, 7083680698, 6998770607, 6913027036,
  6826419073, 6738936438, 6650568589, 6561304647, 6471155923, 6380088402, 6288090229, 6195149215, 6101287102, 6006474740,
  5910646746, 5813843668, 5716039034, 5617195728, 5517339611, 5416410522, 5314443885, 5211365304, 5107195981, 5001907124,
  4895477910, 4787892430, 4679126410, 4569154372, 4457957420, 4345511919, 4231793370, 4116778047, 4000433641, 3882756114,
  3763690136, 3643203879, 3521263783, 3397834115, 3272876680, 3146351699, 3018215616, 2888423006, 2756924530, 2623678742,
  2488613778, 2351667839, 2212773897, 2071858431, 1928840751, 1783632431, 1636134911, 1486242629, 1333824491, 1178739533,
  1020825651, 859893261, 695719841, 528033731, 356503152, 180707639, 0]

private def eVec130 : List Nat :=
[0, 14620561, 29140841, 43560340, 57878574, 72095071, 86209375, 100221039, 114129632, 127934735,
  141635940, 155232854, 168725093, 182112289, 195394082, 208570127, 221640088, 234603642, 247460476, 260210290,
  272852792, 285387705, 297814758, 310133694, 322344265, 334446232, 346439369, 358323458, 370098290, 381763667,
  393319402, 404765313, 416101232, 427326997, 438442456, 449447465, 460341892, 471125609, 481798499, 492360454,
  502811372, 513151161, 523379736, 533497021, 543502946, 553397450, 563180479, 572851987, 582411935, 591860290,
  601197029, 610422132, 619535590, 628537398, 637427558, 646206080, 654872978, 663428276, 671872001, 680204188,
  688424876, 696534113, 704531950, 712418446, 720193664, 727857674, 735410551, 742852374, 750183230, 757403210,
  764512409, 771510929, 778398875, 785176360, 791843499, 798400412, 804847225, 811184067, 817411074, 823528384,
  829536140, 835434491, 841223586, 846903584, 852474643, 857936927, 863290604, 868535846, 873672829, 878701732,
  883622737, 888436031, 893141804, 897740250, 902231564, 906615948, 910893605, 915064741, 919129566, 923088293,
  926941138, 930688319, 934330059, 937866580, 941298112, 944624884, 947847128, 950965081, 953978979, 956889624,
  959697809, 962404322, 965009947, 967515458, 969921627, 972229216, 974438985, 976551686, 978568066, 980488865,
  982314818, 984046656, 985685103, 987230876, 988684688, 990047248, 991319256, 992501410, 993594401, 994598913,
  995515630, 996345224, 997088367, 997745724, 998317954, 998805713, 999209650, 999530410, 999768632, 999924952,
  1000000000, 999994401, 999908774, 999743737, 999499899, 999177867, 998778243, 998301622, 997748598, 997119758,
  996415685, 995636959, 994784153, 993857837, 992858576, 991786933, 990643462, 989428718, 988143249, 986787597,
  985362304, 983867905, 982304931, 980673910, 978975366, 977209817, 975377780, 973479765, 971516281, 969487831,
  967394914, 965238026, 963017661, 960734305, 958388443, 955980557, 953511123, 950980614, 948389502, 945738251,
  943027324, 940257181, 937428277, 934541063, 931595990, 928593500, 925534037, 922418038, 919245939, 916018171,
  912735161, 909397336, 906005116, 902558921, 899059165, 895506260, 891900615, 888242636, 884532726, 880771283,
  876958705, 873095385, 869181712, 865218075, 861204857, 857142440, 853031203, 848871521, 844663767, 840408310,
  836105517, 831755753, 827359379, 822916753, 818428231, 813894167, 809314910, 804690808, 800022206, 795309447,
  790552870, 785752812, 780909608, 776023589, 771095086, 766124423, 761111927, 756057919, 750962718, 745826640,
  740650002, 735433113, 730176285, 724879824, 719544035, 714169220, 708755681, 703303715, 697851749, 692399783,
  686947817, 681495851, 676043885, 670591919, 665139953, 659687987, 654236021, 648784055, 643332089, 637880123,
  632428157, 626976191, 621524225, 616072259, 610620293, 605168327, 599716361, 594264395, 588812429, 583360463,
  577908497, 572456531, 567004565, 561552599, 556100633, 550648667, 545196700, 539744733, 534292766, 528840799,
  523388832, 517936865, 512484898, 507032931, 501580964, 496128997, 490677030, 485225063, 479773096, 474321129,
  468869162, 463417195, 457965228, 452513261, 447061294, 441609327, 436157360, 430705393, 425253426, 419801459,
  414349492, 408897525, 403445558, 397993591, 392541624, 387089657, 381637690, 376185723, 370733756, 365281789,
  359829822, 354377855, 348925888, 343473921, 338021954, 332569987, 327118020, 321666053, 316214086, 310762119,
  305310152, 299858185, 294406218, 288954251, 283502284, 278050317, 272598350, 267146383, 261694416, 256242449,
  250790482, 245338515, 239886548, 234434581, 228982614, 223530647, 218078680, 212626713, 207174746, 201722779,
  196270812, 190818845, 185366878, 179914911, 174462944, 169010977, 163559010, 158107043, 152655076, 147203109,
  141751142, 136299175, 130847208, 125395241, 119943274, 114491307, 109039340, 103587373, 98135406, 92683439,
  87231472, 81779505, 76327538, 70875571, 65423604, 59971637, 54519670, 49067703, 43615736, 38163769,
  32711802, 27259835, 21807868, 16355901, 10903934, 5451967, 0]

private def u130 : List Nat :=
[0, 132837168, 264952133, 396344981, 527015806, 656964711, 786191804, 914697204, 1042481035, 1169543429,
  1295884524, 1421504465, 1546403403, 1670581493, 1794038896, 1916775778, 2038792309, 2160088663, 2280665019, 2400521558,
  2519658469, 2638075955, 2755774218, 2872753464, 2989013898, 3104555726, 3219379154, 3333484388, 3446871634, 3559541101,
  3671492997, 3782727528, 3893244897, 4003045305, 4112128950, 4220496026, 4328146725, 4435081235, 4541299738, 4646802412,
  4751589431, 4855660963, 4959017170, 5061658208, 5163584227, 5264795373, 5365291785, 5465073595, 5564140925, 5662493888,
  5760132588, 5857057121, 5953267571, 6048764013, 6143546510, 6237615113, 6330969862, 6423610785, 6515537896, 6606751196,
  6697250673, 6787036302, 6876108039, 6964465827, 7052109591, 7139039240, 7225254665, 7310755739, 7395542317, 7479614232,
  7562971298, 7645613308, 7727540033, 7808751222, 7889246599, 7969025863, 8048088690, 8126434727, 8204063594, 8280974884,
  8357168158, 8432642949, 8507398756, 8581435045, 8654751247, 8727346756, 8799220928, 8870373077, 8940802477, 9010508356,
  9079489898, 9147746237, 9215276456, 9282079584, 9348154593, 9413500393, 9478115831, 9541999684, 9605150657, 9667567375,
  9729248378, 9790192116, 9850396937, 9909861080, 9968582664, 10026559672, 10083789934, 10140271106, 10196000633, 10250980639,
  10305213291, 10358700637, 10411444563, 10463447003, 10514709852, 10565235689, 10615025732, 10664081808, 10712405706, 10759999178,
  10806863939, 10853001666, 10898414000, 10943102543, 10987068814, 11030314342, 11072840617, 11114649091, 11155741179, 11196118258,
  11235781619, 11274732563, 11312972352, 11350502210, 11387323323, 11423436788, 11458843713, 11493545168, 11527542182, 11560835745,
  11593426808, 11625316281, 11656505035, 11686993846, 11716783504, 11745874758, 11774268315, 11801964841, 11828964960, 11855269928,
  11880881519, 11905800098, 11930026100, 11953559802, 11976401435, 11998551305, 12020009553, 12040776274, 12060852249, 12080237473,
  12098931894, 12116935412, 12134247879, 12150869097, 12166798818, 12182036876, 12196582919, 12210436545, 12223597297, 12236064804,
  12247838499, 12258917760, 12269302053, 12278990639, 12287983165, 12296278920, 12303876980, 12310776359, 12316976008, 12322474813,
  12327271754, 12331365580, 12334754972, 12337438539, 12339414817, 12340682441, 12341239795, 12341085184, 12340216831, 12338633141,
  12336332308, 12333312035, 12329570356, 12325105116, 12319913891, 12313994474, 12307344213, 12299960750, 12291841170, 12282982746,
  12273382549, 12263037514, 12251944475, 12240100106, 12227500909, 12214143267, 12200023411, 12185137411, 12169481186, 12153050436,
  12135840865, 12117847783, 12099066292, 12079491273, 12059117372, 12037938983, 12015950235, 11993144969, 11969516724, 11945058708,
  11919763863, 11893624632, 11866633042, 11838780665, 11810058571, 11780457281, 11749966706, 11718576077, 11686273897, 11653047748,
  11618884224, 11583768774, 11547685501, 11510616920, 11472543588, 11433443662, 11393292232, 11352059600, 11310351319, 11268175313,
  11225518202, 11182361001, 11138711652, 11094567275, 11050018565, 11004891221, 10959265529, 10913138478, 10866507014, 10819368043,
  10771718426, 10723554982, 10674874484, 10625667758, 10575937390, 10525680013, 10474892209, 10423570512, 10371711401, 10319305115,
  10266354226, 10212855052, 10158803868, 10104196866, 10049023724, 9993287001, 9936982733, 9880106864, 9822655286, 9764623824,
  9706008235, 9646804202, 9587000411, 9526599335, 9465596437, 9403987097, 9341766615, 9278930210, 9215560788, 9151726727,
  9087246688, 9022130284, 8956357236, 8889922044, 8822834495, 8755073501, 8686633268, 8617602914, 8547881245, 8477462081,
  8406339146, 8334506003, 8261956096, 8188682747, 8114696254, 8039972455, 7964504228, 7888284257, 7811323096, 7733595066,
  7655092376, 7575825735, 7495768205, 7414968979, 7333381198, 7250976607, 7167746200, 7083680699, 6998770608, 6913027037,
  6826419074, 6738936439, 6650568590, 6561304648, 6471155924, 6380088403, 6288090230, 6195149216, 6101287103, 6006474741,
  5910646747, 5813843669, 5716039035, 5617195729, 5517339612, 5416410523, 5314443886, 5211365305, 5107195982, 5001907125,
  4895477911, 4787892431, 4679126411, 4569154373, 4457957421, 4345511920, 4231793371, 4116778048, 4000433642, 3882756115,
  3763690137, 3643203880, 3521263784, 3397834116, 3272876681, 3146351700, 3018215617, 2888423007, 2756924531, 2623678743,
  2488613779, 2351667840, 2212773898, 2071858432, 1928840752, 1783632432, 1636134912, 1486242630, 1333824492, 1178739534,
  1020825652, 859893262, 695719842, 528033732, 356503153, 180707640, 0]

private def c172_out : List Nat :=
[0, 110531696, 220466688, 329804375, 438544128, 546685290, 654227173, 761169060, 867510199, 973249805,
  1078387055, 1182921089, 1286851005, 1390175858, 1492894657, 1595006362, 1696509880, 1797404061, 1897687693, 1997359496,
  2096418116, 2194862117, 2292689969, 2389900036, 2486490552, 2582462886, 2677818386, 2772558384, 2866684194, 2960197470,
  3053100015, 3145393072, 3237077867, 3328155583, 3418627410, 3508494521, 3597758070, 3686419195, 3774478989, 3861938554,
  3948798974, 4035061315, 4120726626, 4205795910, 4290270127, 4374150272, 4457437376, 4540132344, 4622236035, 4703749401,
  4784673346, 4865008786, 4944756756, 5023918078, 5102493527, 5180483889, 5257889987, 5334712570, 5410952367, 5486610089,
  5561686429, 5636182061, 5710097670, 5783433921, 5856191432, 5928370800, 5999972635, 6070997528, 6141446112, 6211318938,
  6280616444, 6349339112, 6417487403, 6485062305, 6552063784, 6618492275, 6684348193, 6749631932, 6814343865, 6878484346,
  6942053708, 7005052263, 7067480268, 7129337994, 7190625690, 7251343584, 7311491882, 7371070769, 7430080372, 7488520833,
  7546392270, 7603694780, 7660428436, 7716593252, 7772189256, 7827216453, 7881674824, 7935564327, 7988884895, 8041636437,
  8093818838, 8145431917, 8196475509, 8246949423, 8296853443, 8346187326, 8394950803, 8443144089, 8490767794, 8537821472,
  8584304733, 8630217074, 8675557961, 8720326921, 8764523361, 8808146657, 8851196707, 8893672822, 8935574280, 8976900327,
  9017650177, 9057823008, 9097417966, 9136434261, 9174870967, 9212727123, 9250001729, 9286693854, 9322802422, 9358326318,
  9393264496, 9427615760, 9461379205, 9494553661, 9527137799, 9559130246, 9590529582, 9621334341, 9651543130, 9681154384,
  9710166487, 9738577772, 9766386517, 9793591076, 9820189616, 9846180244, 9871561008, 9896330093, 9920485526, 9944024964,
  9966946315, 9989247343, 10010925610, 10031978842, 10052404430, 10072199984, 10091362696, 10109889898, 10127778768, 10145026382,
  10161629738, 10177585711, 10192891046, 10207542396, 10221536297, 10234869162, 10247537286, 10259536798, 10270863826, 10281514198,
  10291483581, 10300767472, 10309361185, 10317259840, 10324458353, 10330951416, 10336733487, 10341798768, 10346141254, 10349754556,
  10352631962, 10354766408, 10356150443, 10356776189, 10356635297, 10355718892, 10354017535, 10351521076, 10348218602, 10344098317,
  10339147384, 10333351739, 10326695808, 10319162158, 10310730971, 10301378407, 10291641479, 10281518481, 10271007682, 10260107342,
  10248877300, 10237344802, 10225415427, 10213087371, 10200354547, 10187219379, 10173680008, 10159734553, 10145381115, 10130613386,
  10115433817, 10099840447, 10083831295, 10067404359, 10050553093, 10033270868, 10015564726, 9997441794, 9978881461, 9959876868,
  9940444562, 9920577652, 9900278677, 9879569326, 9858413824, 9836805027, 9814745427, 9792242451, 9769283894, 9745867326,
  9721990279, 9697650275, 9672844794, 9647576391, 9621842516, 9595635416, 9568952435, 9541796161, 9514163905, 9486063588,
  9457481827, 9428399636, 9398824953, 9368754895, 9338280155, 9307226429, 9275674000, 9243619853, 9211060933, 9177994141,
  9144416336, 9110324333, 9075714903, 9040578867, 9004918810, 8968731360, 8932013096, 8894760547, 8856970191, 8818632261,
  8779749327, 8740317703, 8700333660, 8659793385, 8618686553, 8577015719, 8534776914, 8491966078, 8448579099, 8404611798,
  8360059926, 8314919163, 8269178190, 8222839475, 8175898475, 8128350566, 8080191043, 8031415119, 7982105695, 7932331144,
  7881910121, 7830852234, 7779137197, 7726759504, 7673728936, 7620024399, 7565640093, 7510665128, 7454998305, 7398633436,
  7341564238, 7283784266, 7225286957, 7166065626, 7106130562, 7045457595, 6984039594, 6921869235, 6858957064, 6795277392,
  6730822419, 6665602844, 6599591718, 6532838225, 6465295495, 6396935261, 6327748506, 6257725941, 6186858058, 6115155954,
  6042588705, 5969146016, 5894817332, 5819591759, 5743480592, 5666449803, 5588487519, 5509581534, 5429753573, 5348974467,
  5267178815, 5184407145, 5100632964, 5015819135, 4929991495, 4843089860, 4755149629, 4666096380, 4575951287, 4484685529,
  4392278252, 4298713515, 4203967010, 4108013224, 4010833221, 3912403326, 3812698997, 3711696462, 3609363361, 3505695605,
  3400637807, 3294158076, 3186222787, 3076796136, 2965839849, 2853314062, 2739175127, 2623377516, 2505871778, 2386616340,
  2265539198, 2142578396, 2017666726, 1890730462, 1761688678, 1630452673, 1496923560, 1360995388, 1222536586, 1081405591,
  937439533, 790447804, 640206451, 486441664, 328818083, 166908080, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 366 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 236 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 67569684 68093480 1000000 tailC_130_1024 236 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 135958541386 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    135958541386 * 523796 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 366, (runPrimalTours 366 130 1024 40 (gsInitList180 366)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 366) (b := 130) (epsP := 1024) (s_sub_b := 236) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 67569684) (bp := 68093480) (p := 523796) (q := 1000000)
    (D := 1000000000) (A := 135958541386) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 366 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 194) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 366 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 366 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 110531692 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 366 W14_D_FIN W14_EPS_172 (runCone 366 w14OuterCone c172_out) = 110531692 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 110531692 D24 (26953209 * 26953209) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 366 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 366 366 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 366 366 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 366, (gsSchedUQ24_180 366 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 366 w14OuterStages = (runPrimalTours 366 172 W14_EPS_172 14 (runPrimalTours 366 130 W14_EPS_PRE 40 (gsInitList180 366))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 366 w14OuterStages = (runPrimalTours 366 172 44000 14 (runPrimalTours 366 130 1024 40 (gsInitList180 366))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 366 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 366) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 366) (le_refl 366)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 366) (le_refl 366)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 110531692 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 366 W14_D_FIN W14_EPS_172
            (runCone 366 w14OuterCone (gsSchedUQ24_180 366 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 366 W14_D_FIN W14_EPS_172 (runCone 366 w14OuterCone c172_out) := hmono_n
      _ = 110531692 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((110531692 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((26953209 * 26953209 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
