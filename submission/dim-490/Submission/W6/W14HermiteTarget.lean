import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 490` Hermite Multiplier (`gamma = 785498 / 10000 = 78.549800`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `146422415` (`gamma_exact = 78.549423 <= 78.549800`).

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
def W14_GAMMA_NUM : Nat := 785498
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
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
[0, 1235159232, 2465266688, 3690322368, 4910326272, 6125278400, 7335178752, 8540027328, 9739824128, 10934569152,
  12124262400, 13308903872, 14488493568, 15663031488, 16832517632, 17996952000, 19156334592, 20310665408, 21459944448, 22604171712,
  23743347200, 24877470912, 26006542848, 27130563008, 28249531392, 29363448000, 30472312832, 31576125888, 32674887168, 33768596672,
  34857254400, 35940860352, 37019414528, 38092916928, 39161367552, 40224766400, 41283113472, 42336408768, 43384652288, 44427844032,
  45465984000, 46499072192, 47527108608, 48550093248, 49568026112, 50580907200, 51588736512, 52591514048, 53589239808, 54581913792,
  55569536000, 56552106432, 57529625088, 58502091968, 59469507072, 60431870400, 61389181952, 62341441728, 63288649728, 64230805952,
  65167910400, 66099963072, 67026963968, 67948913088, 68865810432, 69777656000, 70684449792, 71586191808, 72482882048, 73374520512,
  74261107200, 75142642112, 76019125248, 76890556608, 77756936192, 78618264000, 79474540032, 80325764288, 81171936768, 82013057472,
  82849126400, 83680143552, 84506108928, 85327022528, 86142884352, 86953694400, 87759452672, 88560159168, 89355813888, 90146416832,
  90931968000, 91712467392, 92487915008, 93258310848, 94023654912, 94783947200, 95539187712, 96289376448, 97034513408, 97774598592,
  98509632000, 99239613632, 99964543488, 100684421568, 101399247872, 102109022400, 102813745152, 103513416128, 104208035328, 104897602752,
  105582118400, 106261582272, 106935994368, 107605354688, 108269663232, 108928920000, 109583124992, 110232278208, 110876379648, 111515429312,
  112149427200, 112778373312, 113402267648, 114021110208, 114634900992, 115243640000, 115847327232, 116445962688, 117039546368, 117628078272,
  118211558400, 118789986752, 119363363328, 119931688128, 120494961152, 121053182400, 121606351872, 122154469568, 122697535488, 123235549632,
  123768512000, 124296422592, 124819281408, 125337088448, 125849843712, 126357547200, 126860198912, 127357798848, 127850347008, 128337843392,
  128820288000, 129297680832, 129770021888, 130237311168, 130699548672, 131156734400, 131608868352, 132055950528, 132497980928, 132934959552,
  133366886400, 133793761472, 134215584768, 134632356288, 135044076032, 135450744000, 135852360192, 136248924608, 136640437248, 137026898112,
  137408307200, 137784664512, 138155970048, 138522223808, 138883425792, 139239576000, 139590674432, 139936721088, 140277715968, 140613659072,
  140944550400, 141270389952, 141591177728, 141906913728, 142217597952, 142523230400, 142823811072, 143119339968, 143409817088, 143695242432,
  143975616000, 144250937792, 144521207808, 144786426048, 145046592512, 145301707200, 145551770112, 145796781248, 146036740608, 146271648192,
  146501504000, 146726308032, 146946060288, 147160760768, 147370409472, 147575006400, 147774551552, 147969044928, 148158486528, 148342876352,
  148522214400, 148696500672, 148865735168, 149029917888, 149189048832, 149343128000, 149492155392, 149636131008, 149775054848, 149908926912,
  150037747200, 150161515712, 150280232448, 150393897408, 150502510592, 150606072000, 150704581632, 150798039488, 150886445568, 150969799872,
  151048102400, 151121353152, 151189552128, 151252699328, 151310794752, 151363838400, 151411830272, 151454770368, 151492658688, 151525495232,
  151553280000, 151576012992, 151593694208, 151606323648, 151613901312, 151616427200, 151613901312, 151606323648, 151593694208, 151576012992,
  151553280000, 151525495232, 151492658688, 151454770368, 151411830272, 151363838400, 151310794752, 151252699328, 151189552128, 151121353152,
  151048102400, 150969799872, 150886445568, 150798039488, 150704581632, 150606072000, 150502510592, 150393897408, 150280232448, 150161515712,
  150037747200, 149908926912, 149775054848, 149636131008, 149492155392, 149343128000, 149189048832, 149029917888, 148865735168, 148696500672,
  148522214400, 148342876352, 148158486528, 147969044928, 147774551552, 147575006400, 147370409472, 147160760768, 146946060288, 146726308032,
  146501504000, 146271648192, 146036740608, 145796781248, 145551770112, 145301707200, 145046592512, 144786426048, 144521207808, 144250937792,
  143975616000, 143695242432, 143409817088, 143119339968, 142823811072, 142523230400, 142217597952, 141906913728, 141591177728, 141270389952,
  140944550400, 140613659072, 140277715968, 139936721088, 139590674432, 139239576000, 138883425792, 138522223808, 138155970048, 137784664512,
  137408307200, 137026898112, 136640437248, 136248924608, 135852360192, 135450744000, 135044076032, 134632356288, 134215584768, 133793761472,
  133366886400, 132934959552, 132497980928, 132055950528, 131608868352, 131156734400, 130699548672, 130237311168, 129770021888, 129297680832,
  128820288000, 128337843392, 127850347008, 127357798848, 126860198912, 126357547200, 125849843712, 125337088448, 124819281408, 124296422592,
  123768512000, 123235549632, 122697535488, 122154469568, 121606351872, 121053182400, 120494961152, 119931688128, 119363363328, 118789986752,
  118211558400, 117628078272, 117039546368, 116445962688, 115847327232, 115243640000, 114634900992, 114021110208, 113402267648, 112778373312,
  112149427200, 111515429312, 110876379648, 110232278208, 109583124992, 108928920000, 108269663232, 107605354688, 106935994368, 106261582272,
  105582118400, 104897602752, 104208035328, 103513416128, 102813745152, 102109022400, 101399247872, 100684421568, 99964543488, 99239613632,
  98509632000, 97774598592, 97034513408, 96289376448, 95539187712, 94783947200, 94023654912, 93258310848, 92487915008, 91712467392,
  90931968000, 90146416832, 89355813888, 88560159168, 87759452672, 86953694400, 86142884352, 85327022528, 84506108928, 83680143552,
  82849126400, 82013057472, 81171936768, 80325764288, 79474540032, 78618264000, 77756936192, 76890556608, 76019125248, 75142642112,
  74261107200, 73374520512, 72482882048, 71586191808, 70684449792, 69777656000, 68865810432, 67948913088, 67026963968, 66099963072,
  65167910400, 64230805952, 63288649728, 62341441728, 61389181952, 60431870400, 59469507072, 58502091968, 57529625088, 56552106432,
  55569536000, 54581913792, 53589239808, 52591514048, 51588736512, 50580907200, 49568026112, 48550093248, 47527108608, 46499072192,
  45465984000, 44427844032, 43384652288, 42336408768, 41283113472, 40224766400, 39161367552, 38092916928, 37019414528, 35940860352,
  34857254400, 33768596672, 32674887168, 31576125888, 30472312832, 29363448000, 28249531392, 27130563008, 26006542848, 24877470912,
  23743347200, 22604171712, 21459944448, 20310665408, 19156334592, 17996952000, 16832517632, 15663031488, 14488493568, 13308903872,
  12124262400, 10934569152, 9739824128, 8540027328, 7335178752, 6125278400, 4910326272, 3690322368, 2465266688, 1235159232,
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
[0, 177085097, 353450311, 529095629, 704021040, 878226532, 1051712097, 1224477726, 1396523412, 1567849149,
  1738454933, 1908340760, 2077506629, 2245952540, 2413678494, 2580684493, 2746970542, 2912536646, 3077382812, 3241509049,
  3404915367, 3567601778, 3729568295, 3890814932, 4051341706, 4211148634, 4370235736, 4528603032, 4686250543, 4843178293,
  4999386307, 5154874610, 5309643230, 5463692195, 5617021534, 5769631278, 5921521458, 6072692107, 6223143259, 6372874948,
  6521887209, 6670180078, 6817753593, 6964607790, 7110742708, 7256158386, 7400854862, 7544832176, 7688090367, 7830629476,
  7972449542, 8113550605, 8253932705, 8393595882, 8532540175, 8670765622, 8808272263, 8945060135, 9081129275, 9216479719,
  9351111503, 9485024660, 9618219224, 9750695226, 9882452696, 10013491663, 10143812153, 10273414190, 10402297797, 10530462994,
  10657909799, 10784638227, 10910648290, 11035939997, 11160513354, 11284368364, 11407505026, 11529923335, 11651623281, 11772604852,
  11892868030, 12012412792, 12131239110, 12249346952, 12366736278, 12483407044, 12599359198, 12714592683, 12829107434, 12942903379,
  13055980438, 13168338522, 13279977535, 13390897370, 13501097912, 13610579034, 13719340598, 13827382456, 13934704447, 14041306396,
  14147188114, 14252349397, 14356790025, 14460509760, 14563508381, 14665785686, 14767341491, 14868175627, 14968287942, 15067678299,
  15166346583, 15264292688, 15361516523, 15458018012, 15553797092, 15648853716, 15743187848, 15836799465, 15929688558, 16021855129,
  16113299192, 16204020771, 16294019903, 16383296634, 16471851021, 16559683131, 16646793039, 16733180830, 16818846598, 16903790445,
  16988012481, 17071512824, 17154291598, 17236348935, 17317684973, 17398299857, 17478193737, 17557366770, 17635819116, 17713550941,
  17790562415, 17866853712, 17942425010, 18017276491, 18091408345, 18164820773, 18237513979, 18309488167, 18380743544, 18451280314,
  18521098685, 18590198862, 18658581050, 18726245459, 18793192297, 18859421770, 18924934082, 18989729433, 19053808021, 19117170040,
  19179815682, 19241745134, 19302958580, 19363456197, 19423238159, 19482304633, 19540655782, 19598291763, 19655212725, 19711418814,
  19766910169, 19821686921, 19875749193, 19929097098, 19981730741, 20033650216, 20084855609, 20135346994, 20185124434, 20234187980,
  20282537672, 20330173538, 20377095592, 20423303835, 20468798255, 20513578826, 20557645506, 20600998236, 20643636943, 20685561535,
  20726771903, 20767267920, 20807049440, 20846116297, 20884468306, 20922105259, 20959026927, 20995233058, 21030723377, 21065497584,
  21099555353, 21132896332, 21165520142, 21197426374, 21228614591, 21259084324, 21288835074, 21317866306, 21346177451, 21373767903,
  21400637017, 21426784109, 21452208451, 21476909273, 21500885757, 21524137038, 21546662200, 21568460271, 21589530222, 21609870965,
  21629481346, 21648360142, 21666506057, 21683917717, 21700593663, 21716532343, 21731732107, 21746191193, 21759907720, 21772879670,
  21785104875, 21796580990, 21807305460, 21817280408, 21826508002, 21834990291, 21842729160, 21849726542, 21855984333, 21861505112,
  21866290098, 21870341116, 21873659957, 21876248372, 21878108076, 21879240746, 21879648022, 21879331507, 21878292721, 21876533192,
  21874054410, 21870857827, 21866944858, 21862316880, 21856975184, 21850921070, 21844155801, 21836680602, 21828496658, 21819605066,
  21810006934, 21799703331, 21788695287, 21776983792, 21764569797, 21751454213, 21737637909, 21723121663, 21707906264, 21691992460,
  21675380960, 21658072428, 21640067489, 21621367400, 21601973934, 21581887455, 21561108400, 21539637044, 21517473620, 21494618433,
  21471071624, 21446833288, 21421904205, 21396284371, 21369973734, 21342972194, 21315279603, 21286895763, 21257820427, 21228053427,
  21197594413, 21166442982, 21134598677, 21102061126, 21068829763, 21034903967, 21000283202, 20964966731, 20928954200, 20892244897,
  20854837899, 20816732221, 20777926813, 20738420561, 20698212444, 20657301213, 20615685547, 20573364056, 20530335277, 20486597844,
  20442150141, 20396990472, 20351117061, 20304528314, 20257222423, 20209197093, 20160450356, 20110980058, 20060783775, 20009859301,
  19958203983, 19905815462, 19852690825, 19798827344, 19744222090, 19688871997, 19632773901, 19575924474, 19518320219, 19459957520,
  19400832607, 19340941550, 19280280267, 19218844460, 19156629831, 19093631692, 19029845144, 18965265068, 18899886110, 18833702663,
  18766708858, 18698898535, 18630265232, 18560802158, 18490502255, 18419357967, 18347361319, 18274503884, 18200776733, 18126170385,
  18050674752, 17974279066, 17896971829, 17818740623, 17739572041, 17659451534, 17578363204, 17496289565, 17413211176, 17329106193,
  17243949705, 17157712016, 17070998678, 16983817614, 16896155445, 16807993187, 16719338781, 16630189346, 16540635578, 16450503176,
  16359872427, 16268740318, 16177103797, 16084959769, 15992305095, 15899136593, 15805451038, 15711239254, 15616503829, 15521241395,
  15425448534, 15329121779, 15232257611, 15134846267, 15036890320, 14938386089, 14839329848, 14739717789, 14639539589, 14538797809,
  14437488483, 14335607557, 14233150922, 14130114403, 14026493756, 13922284666, 13817475818, 13712069685, 13606061729, 13499447331,
  13392221791, 13284380328, 13176005848, 13067166729, 12957681633, 12847560172, 12736782067, 12625341818, 12513249211, 12400483159,
  12287037869, 12173002457, 12058275731, 11942851510, 11826723518, 11709885317, 11592330352, 11474051946, 11355060396, 11235331539,
  11114858254, 10993633225, 10871667007, 10748933919, 10625426172, 10501154474, 10376091887, 10250287604, 10123694766, 9996285117,
  9868049652, 9738979093, 9609063944, 9478315315, 9346702295, 9214214602, 9080841696, 8946572696, 8811418914, 8675346336,
  8538343105, 8400397033, 8261529862, 8121712442, 7980879390, 7839071254, 7696261562, 7552413199, 7407552024, 7261617877,
  7114646182, 6966562544, 6817388164, 6667094250, 6515659979, 6363069441, 6209298363, 6054321268, 5898119259, 5740668701,
  5581945094, 5421924714, 5260575250, 5097892666, 4933821631, 4768330316, 4601385163, 4432950438, 4262987946, 4091457907,
  3918316767, 3743519099, 3567015565, 3388764719, 3208694697, 3026743701, 2842844702, 2656924179, 2468901441, 2278688064,
  2086185486, 1891288147, 1693864952, 1493774936, 1290855997, 1084918549, 875740071, 663048903, 446513267, 225712696,
  0]

private def eVec130 : List Nat :=
[0, 9611084, 19186402, 28725665, 38228585, 47694876, 57124259, 66516453, 75871183, 85188174,
  94467157, 103707864, 112910028, 122073389, 131197686, 140282663, 149328065, 158333642, 167299145, 176224329,
  185108950, 193952769, 202755548, 211517053, 220237051, 228915314, 237551616, 246145733, 254697445, 263206533,
  271672781, 280095979, 288475915, 296812383, 305105178, 313354098, 321558945, 329719523, 337835638, 345907098,
  353933716, 361915307, 369851687, 377742676, 385588097, 393387774, 401141536, 408849212, 416510636, 424125643,
  431694071, 439215761, 446690556, 454118302, 461498848, 468832044, 476117743, 483355803, 490546080, 497688437,
  504782736, 511828844, 518826629, 525775962, 532676716, 539528767, 546331993, 553086274, 559791495, 566447539,
  573054295, 579611653, 586119506, 592577747, 598986274, 605344988, 611653788, 617912580, 624121269, 630279765,
  636387977, 642445820, 648453207, 654410057, 660316290, 666171827, 671976592, 677730511, 683433513, 689085528,
  694686488, 700236329, 705734988, 711182402, 716578512, 721923263, 727216598, 732458465, 737648813, 742787593,
  747874758, 752910262, 757894063, 762826120, 767706395, 772534854, 777311467, 782036208, 786709053, 791329982,
  795898979, 800416032, 804881129, 809294265, 813655437, 817964643, 822221887, 826427174, 830580514, 834681917,
  838731400, 842728978, 846674674, 850568508, 854410509, 858200703, 861939121, 865625799, 869260771, 872844076,
  876375756, 879855855, 883284417, 886661492, 889987131, 893261385, 896484311, 899655965, 902776407, 905845698,
  908863903, 911831087, 914747318, 917612665, 920427200, 923190997, 925904132, 928566680, 931178722, 933740339,
  936251612, 938712627, 941123469, 943484226, 945794987, 948055843, 950266887, 952428213, 954539915, 956602091,
  958614840, 960578261, 962492455, 964357524, 966173574, 967940708, 969659034, 971328659, 972949692, 974522243,
  976046424, 977522346, 978950125, 980329874, 981661709, 982945748, 984182107, 985370906, 986512266, 987606306,
  988653149, 989652918, 990605735, 991511726, 992371017, 993183732, 993950000, 994669949, 995343706, 995971402,
  996553167, 997089131, 997579425, 998024184, 998423538, 998777623, 999086571, 999350519, 999569600, 999743953,
  999873712, 999959015, 1000000000, 999996805, 999949568, 999858429, 999723528, 999545004, 999322998, 999057650,
  998749103, 998397497, 998002975, 997565680, 997085753, 996563339, 995998581, 995391622, 994742607, 994051679,
  993318984, 992544666, 991728871, 990871743, 989973429, 989034073, 988053823, 987032823, 985971221, 984869163,
  983726795, 982544265, 981321719, 980059464, 978757807, 977417050, 976037495, 974619439, 973163179, 971669009,
  970137220, 968568101, 966961941, 965319023, 963639631, 961924045, 960172544, 958385403, 956562897, 954705298,
  952812877, 950885899, 948924633, 946929341, 944900285, 942837725, 940741918, 938613121, 936451586, 934257567,
  932031312, 929773071, 927483088, 925161607, 922808873, 920425123, 918010598, 915565534, 913090166, 910584727,
  908049448, 905484559, 902890288, 900266860, 897614500, 894933431, 892223873, 889486046, 886720166, 883926450,
  881105112, 878256364, 875380417, 872477481, 869547763, 866591468, 863608803, 860599968, 857565166, 854504596,
  851418457, 848306945, 845170256, 842008582, 838822117, 835611051, 832375573, 829115871, 825832131, 822524539,
  819193277, 815838528, 812460473, 809059290, 805635158, 802188253, 798718751, 795226825, 791712647, 788176389,
  784618221, 781038311, 777436827, 773813934, 770169797, 766504579, 762818444, 759111551, 755384060, 751636130,
  747867918, 744079579, 740271270, 736443143, 732595351, 728728044, 724841375, 720935490, 717010538, 713066666,
  709104019, 705122741, 701122977, 697104868, 693068555, 689014178, 684941876, 680851788, 676744049, 672618796,
  668476164, 664316285, 660139294, 655945320, 651734496, 647506951, 643262813, 639002209, 634725267, 630432113,
  626122870, 621797664, 617456615, 613099847, 608727481, 604339636, 599936431, 595517984, 591084414, 586635835,
  582172364, 577694116, 573215868, 568737620, 564259372, 559781124, 555302876, 550824627, 546346378, 541868129,
  537389880, 532911631, 528433382, 523955133, 519476884, 514998635, 510520386, 506042137, 501563888, 497085639,
  492607390, 488129141, 483650892, 479172643, 474694394, 470216145, 465737896, 461259647, 456781398, 452303149,
  447824900, 443346651, 438868402, 434390153, 429911904, 425433655, 420955406, 416477157, 411998908, 407520659,
  403042410, 398564161, 394085912, 389607663, 385129414, 380651165, 376172916, 371694667, 367216418, 362738169,
  358259920, 353781671, 349303422, 344825173, 340346924, 335868675, 331390426, 326912177, 322433928, 317955679,
  313477430, 308999181, 304520932, 300042683, 295564434, 291086185, 286607936, 282129687, 277651438, 273173189,
  268694940, 264216691, 259738442, 255260193, 250781944, 246303695, 241825446, 237347197, 232868948, 228390699,
  223912450, 219434201, 214955952, 210477703, 205999454, 201521205, 197042956, 192564707, 188086458, 183608209,
  179129960, 174651711, 170173462, 165695213, 161216964, 156738715, 152260466, 147782217, 143303968, 138825719,
  134347470, 129869221, 125390972, 120912723, 116434474, 111956225, 107477976, 102999727, 98521478, 94043229,
  89564980, 85086731, 80608482, 76130233, 71651984, 67173735, 62695486, 58217237, 53738988, 49260739,
  44782490, 40304241, 35825992, 31347743, 26869494, 22391245, 17912996, 13434747, 8956498, 4478249,
  0]

private def u130 : List Nat :=
[0, 177085098, 353450312, 529095630, 704021041, 878226533, 1051712098, 1224477727, 1396523413, 1567849150,
  1738454934, 1908340761, 2077506630, 2245952541, 2413678495, 2580684494, 2746970543, 2912536647, 3077382813, 3241509050,
  3404915368, 3567601779, 3729568296, 3890814933, 4051341707, 4211148635, 4370235737, 4528603033, 4686250544, 4843178294,
  4999386308, 5154874611, 5309643231, 5463692196, 5617021535, 5769631279, 5921521459, 6072692108, 6223143260, 6372874949,
  6521887210, 6670180079, 6817753594, 6964607791, 7110742709, 7256158387, 7400854863, 7544832177, 7688090368, 7830629477,
  7972449543, 8113550606, 8253932706, 8393595883, 8532540176, 8670765623, 8808272264, 8945060136, 9081129276, 9216479720,
  9351111504, 9485024661, 9618219225, 9750695227, 9882452697, 10013491664, 10143812154, 10273414191, 10402297798, 10530462995,
  10657909800, 10784638228, 10910648291, 11035939998, 11160513355, 11284368365, 11407505027, 11529923336, 11651623282, 11772604853,
  11892868031, 12012412793, 12131239111, 12249346953, 12366736279, 12483407045, 12599359199, 12714592684, 12829107435, 12942903380,
  13055980439, 13168338523, 13279977536, 13390897371, 13501097913, 13610579035, 13719340599, 13827382457, 13934704448, 14041306397,
  14147188115, 14252349398, 14356790026, 14460509761, 14563508382, 14665785687, 14767341492, 14868175628, 14968287943, 15067678300,
  15166346584, 15264292689, 15361516524, 15458018013, 15553797093, 15648853717, 15743187849, 15836799466, 15929688559, 16021855130,
  16113299193, 16204020772, 16294019904, 16383296635, 16471851022, 16559683132, 16646793040, 16733180831, 16818846599, 16903790446,
  16988012482, 17071512825, 17154291599, 17236348936, 17317684974, 17398299858, 17478193738, 17557366771, 17635819117, 17713550942,
  17790562416, 17866853713, 17942425011, 18017276492, 18091408346, 18164820774, 18237513980, 18309488168, 18380743545, 18451280315,
  18521098686, 18590198863, 18658581051, 18726245460, 18793192298, 18859421771, 18924934083, 18989729434, 19053808022, 19117170041,
  19179815683, 19241745135, 19302958581, 19363456198, 19423238160, 19482304634, 19540655783, 19598291764, 19655212726, 19711418815,
  19766910170, 19821686922, 19875749194, 19929097099, 19981730742, 20033650217, 20084855610, 20135346995, 20185124435, 20234187981,
  20282537673, 20330173539, 20377095593, 20423303836, 20468798256, 20513578827, 20557645507, 20600998237, 20643636944, 20685561536,
  20726771904, 20767267921, 20807049441, 20846116298, 20884468307, 20922105260, 20959026928, 20995233059, 21030723378, 21065497585,
  21099555354, 21132896333, 21165520143, 21197426375, 21228614592, 21259084325, 21288835075, 21317866307, 21346177452, 21373767904,
  21400637018, 21426784110, 21452208452, 21476909274, 21500885758, 21524137039, 21546662201, 21568460272, 21589530223, 21609870966,
  21629481347, 21648360143, 21666506058, 21683917718, 21700593664, 21716532344, 21731732108, 21746191194, 21759907721, 21772879671,
  21785104876, 21796580991, 21807305461, 21817280409, 21826508003, 21834990292, 21842729161, 21849726543, 21855984334, 21861505113,
  21866290099, 21870341117, 21873659958, 21876248373, 21878108077, 21879240747, 21879648023, 21879331508, 21878292722, 21876533193,
  21874054411, 21870857828, 21866944859, 21862316881, 21856975185, 21850921071, 21844155802, 21836680603, 21828496659, 21819605067,
  21810006935, 21799703332, 21788695288, 21776983793, 21764569798, 21751454214, 21737637910, 21723121664, 21707906265, 21691992461,
  21675380961, 21658072429, 21640067490, 21621367401, 21601973935, 21581887456, 21561108401, 21539637045, 21517473621, 21494618434,
  21471071625, 21446833289, 21421904206, 21396284372, 21369973735, 21342972195, 21315279604, 21286895764, 21257820428, 21228053428,
  21197594414, 21166442983, 21134598678, 21102061127, 21068829764, 21034903968, 21000283203, 20964966732, 20928954201, 20892244898,
  20854837900, 20816732222, 20777926814, 20738420562, 20698212445, 20657301214, 20615685548, 20573364057, 20530335278, 20486597845,
  20442150142, 20396990473, 20351117062, 20304528315, 20257222424, 20209197094, 20160450357, 20110980059, 20060783776, 20009859302,
  19958203984, 19905815463, 19852690826, 19798827345, 19744222091, 19688871998, 19632773902, 19575924475, 19518320220, 19459957521,
  19400832608, 19340941551, 19280280268, 19218844461, 19156629832, 19093631693, 19029845145, 18965265069, 18899886111, 18833702664,
  18766708859, 18698898536, 18630265233, 18560802159, 18490502256, 18419357968, 18347361320, 18274503885, 18200776734, 18126170386,
  18050674753, 17974279067, 17896971830, 17818740624, 17739572042, 17659451535, 17578363205, 17496289566, 17413211177, 17329106194,
  17243949706, 17157712017, 17070998679, 16983817615, 16896155446, 16807993188, 16719338782, 16630189347, 16540635579, 16450503177,
  16359872428, 16268740319, 16177103798, 16084959770, 15992305096, 15899136594, 15805451039, 15711239255, 15616503830, 15521241396,
  15425448535, 15329121780, 15232257612, 15134846268, 15036890321, 14938386090, 14839329849, 14739717790, 14639539590, 14538797810,
  14437488484, 14335607558, 14233150923, 14130114404, 14026493757, 13922284667, 13817475819, 13712069686, 13606061730, 13499447332,
  13392221792, 13284380329, 13176005849, 13067166730, 12957681634, 12847560173, 12736782068, 12625341819, 12513249212, 12400483160,
  12287037870, 12173002458, 12058275732, 11942851511, 11826723519, 11709885318, 11592330353, 11474051947, 11355060397, 11235331540,
  11114858255, 10993633226, 10871667008, 10748933920, 10625426173, 10501154475, 10376091888, 10250287605, 10123694767, 9996285118,
  9868049653, 9738979094, 9609063945, 9478315316, 9346702296, 9214214603, 9080841697, 8946572697, 8811418915, 8675346337,
  8538343106, 8400397034, 8261529863, 8121712443, 7980879391, 7839071255, 7696261563, 7552413200, 7407552025, 7261617878,
  7114646183, 6966562545, 6817388165, 6667094251, 6515659980, 6363069442, 6209298364, 6054321269, 5898119260, 5740668702,
  5581945095, 5421924715, 5260575251, 5097892667, 4933821632, 4768330317, 4601385164, 4432950439, 4262987947, 4091457908,
  3918316768, 3743519100, 3567015566, 3388764720, 3208694698, 3026743702, 2842844703, 2656924180, 2468901442, 2278688065,
  2086185487, 1891288148, 1693864953, 1493774937, 1290855998, 1084918550, 875740072, 663048904, 446513268, 225712697,
  0]

private def c171_out : List Nat :=
[0, 149141301, 297675187, 445601627, 592920597, 739632079, 885736060, 1031232536, 1176121506, 1320402977,
  1464076959, 1607143469, 1749602529, 1891454164, 2032698406, 2173335290, 2313364857, 2452787151, 2591602220, 2729810118,
  2867410902, 3004404632, 3140791372, 3276571191, 3411744161, 3546310357, 3680269856, 3813622739, 3946369093, 4078509004,
  4210042561, 4340969856, 4471290984, 4601006041, 4730115125, 4858618337, 4986515779, 5113807556, 5240493772, 5366574535,
  5492049953, 5616920136, 5741185193, 5864845236, 5987900377, 6110350729, 6232196404, 6353437515, 6474074176, 6594106501,
  6713534602, 6832358593, 6950578586, 7068194694, 7185207028, 7301615699, 7417420816, 7532622488, 7647220822, 7761215924,
  7874607899, 7987396849, 8099582878, 8211166093, 8322146599, 8432524499, 8542299891, 8651472872, 8760043534, 8868011968,
  8975378259, 9082142492, 9188304749, 9293865107, 9398823638, 9503180410, 9606935487, 9710088927, 9812640784, 9914591106,
  10015939936, 10116687312, 10216833266, 10316377825, 10415321008, 10513662829, 10611403295, 10708542409, 10805080167, 10901016558,
  10996351563, 11091085155, 11185217299, 11278747953, 11371677067, 11464004581, 11555730426, 11646854524, 11737376789, 11827297124,
  11916615422, 12005331566, 12093445430, 12180956876, 12267865755, 12354171906, 12439875156, 12524975320, 12609472201, 12693365587,
  12776655255, 12859340967, 12941422470, 13022899497, 13103771766, 13184038979, 13263700822, 13342756964, 13421207056, 13499050733,
  13576287609, 13652917280, 13728939322, 13804353291, 13879158722, 13953355126, 14026941993, 14099918786, 14172284946, 14244039885,
  14315182989, 14385713615, 14455631090, 14524934711, 14593623740, 14661697405, 14729154898, 14795995372, 14862217938, 14927821665,
  14992805574, 15057168638, 15120909775, 15184027847, 15246521654, 15308389926, 15369631320, 15430244408, 15490227669, 15549579474,
  15608298065, 15666384887, 15723841367, 15780668913, 15836869275, 15892444351, 15947395478, 16001723973, 16055431110, 16108518170,
  16160986415, 16212837089, 16264071418, 16314690583, 16364695774, 16414088161, 16462868896, 16511039113, 16558599901, 16605552304,
  16651897400, 16697636303, 16742770001, 16787299435, 16831225637, 16874549593, 16917272299, 16959394870, 17000918208, 17041843165,
  17082170605, 17121901429, 17161036462, 17199576510, 17237522359, 17274874776, 17311634510, 17347802320, 17383378945, 17418365076,
  17452761382, 17486568545, 17519787226, 17552418130, 17584461879, 17615918980, 17646789983, 17677075419, 17706776346, 17735892796,
  17764425270, 17792374250, 17819740196, 17846523548, 17872724724, 17898344122, 17923382118, 17947839032, 17971715199, 17995010930,
  18017726515, 18039862223, 18061418299, 18082394932, 18102792322, 18122610648, 18141850066, 18160510709, 18178592648, 18196095969,
  18213020734, 18229366981, 18245134725, 18260323955, 18274934635, 18288966705, 18302420038, 18315294523, 18327590024, 18339306377,
  18350443392, 18361000852, 18370979027, 18380378584, 18389199127, 18397440317, 18405101699, 18412182789, 18418683162, 18424602273,
  18429939546, 18434694929, 18438867779, 18442457421, 18445463146, 18447884213, 18449719846, 18450969234, 18451631631, 18451706155,
  18451191887, 18450087871, 18448393217, 18446106891, 18443227819, 18439754996, 18435687266, 18431023766, 18425763364, 18419904771,
  18413446651, 18406387623, 18398726257, 18390461197, 18381590914, 18372113828, 18362028307, 18351332663, 18340025286, 18328104375,
  18315568070, 18302414452, 18288641739, 18274247989, 18259230889, 18243588377, 18227318248, 18210418092, 18192885665, 18174718383,
  18155913886, 18136469391, 18116382255, 18095649684, 18074268776, 18052236554, 18029549915, 18006205627, 17982200364, 17957530683,
  17932193016, 17906183678, 17879498816, 17852134575, 17824086799, 17795351170, 17765923199, 17735798213, 17704971342, 17673437513,
  17641191427, 17608227549, 17574540088, 17540123043, 17504970027, 17469074328, 17432428882, 17395026233, 17356858496, 17317917313,
  17278193798, 17237678496, 17196361238, 17154231088, 17111276220, 17067483762, 17022839610, 16977328139, 16930931855, 16883630865,
  16835401232, 16786785530, 16737782027, 16688388983, 16638666237, 16588641034, 16538218954, 16487398194, 16436172665, 16384544793,
  16332512718, 16280074559, 16227228416, 16173967982, 16120295708, 16066209634, 16011707777, 15956788136, 15901444166, 15845669236,
  15789470390, 15732854754, 15675801716, 15618304418, 15560379408, 15502019793, 15443228113, 15384026058, 15324377852, 15264276351,
  15203724046, 15142728366, 15081277105, 15019367833, 14956998081, 14894165372, 14830867187, 14767106079, 14702879500, 14638179696,
  14573004011, 14507355033, 14441230073, 14374637052, 14307562587, 14239987691, 14171920304, 14103357542, 14034390097, 13964843666,
  13894798532, 13824251681, 13753200056, 13681640560, 13609570051, 13536985344, 13463883209, 13390254469, 13316101707, 13241421552,
  13166210583, 13090465330, 13014182269, 12937351635, 12859975996, 12782051667, 12703574919, 12624541940, 12544942403, 12464778864,
  12384047354, 12302743814, 12220864131, 12138404125, 12055359549, 11971726082, 11887492404, 11802660984, 11717227279, 11631186665,
  11544534437, 11457265809, 11369463681, 11281196426, 11192282699, 11102732107, 11012524366, 10921653969, 10830130697, 10737933456,
  10645056446, 10551588777, 10457429250, 10362571677, 10267009775, 10170737099, 10073747086, 9976033050, 9877605282, 9778439610,
  9678528905, 9577865842, 9476460967, 9374288590, 9271340912, 9167628632, 9063124802, 8957878604, 8851843169, 8744990230,
  8637310771, 8528795502, 8419434915, 8309240107, 8198180153, 8086244759, 7973423371, 7859705093, 7745101222, 7629577728,
  7513122739, 7395724050, 7277403385, 7158131575, 7037843219, 6916578845, 6794311959, 6671005426, 6546685081, 6421290741,
  6294857805, 6167311851, 6038674053, 5908915590, 5778015609, 5645958168, 5512718959, 5378272469, 5242599762, 5105677163,
  4967480129, 4827984890, 4687159085, 4544998625, 4401448122, 4256475686, 4110047693, 3962128337, 3812679346, 3661660855,
  3509029216, 3354738901, 3198740458, 3040992315, 2881422469, 2719968962, 2556564587, 2391135618, 2223601129, 2053872419,
  1881850602, 1707429726, 1530478219, 1350854520, 1168395758, 982911325, 794177267, 601919776, 405803491, 205400784,
  0]

private def c172_m0 : List Nat :=
[0, 146422853, 292251484, 437485922, 582126200, 726172356, 869624434, 1012482482, 1154746551, 1296416698,
  1437492984, 1577975473, 1717864233, 1857159335, 1995860856, 2133968873, 2271483470, 2408404731, 2544732745, 2680467603,
  2815609399, 2950158231, 3084114199, 3217477404, 3350247951, 3482425946, 3614011501, 3745004726, 3875405734, 4005214638,
  4134431555, 4263056602, 4391089897, 4518531561, 4645381714, 4771640479, 4897307978, 5022384335, 5146869673, 5270764117,
  5394067792, 5516780823, 5638903335, 5760435453, 5881377302, 6001729006, 6121490689, 6240662474, 6359244484, 6477236841,
  6594639665, 6711453077, 6827677194, 6943312134, 7058358013, 7172814944, 7286683039, 7399962408, 7512653159, 7624755399,
  7736269233, 7847194771, 7957532120, 8067281382, 8176442658, 8285016043, 8393001631, 8500399510, 8607209765, 8713432479,
  8819067731, 8924115596, 9028576144, 9132449439, 9235735541, 9338434503, 9440546375, 9542071201, 9643009018, 9743359859,
  9843123749, 9942300708, 10040890749, 10138893879, 10236310098, 10333139401, 10429381776, 10525037202, 10620105653, 10714587093,
  10808481477, 10901788754, 10994508863, 11086641735, 11178187290, 11269145440, 11359516088, 11449299126, 11538494435, 11627101887,
  11715121344, 11802552656, 11889395662, 11975650188, 12061316049, 12146393047, 12230880971, 12314779598, 12398088690, 12480807996,
  12562937250, 12644476171, 12725424463, 12805781814, 12885547896, 12964722364, 13043304855, 13121294989, 13198692366, 13275496568,
  13351707156, 13427323671, 13502345634, 13576772542, 13650603869, 13723839065, 13796477555, 13868518737, 13939961983, 14010806636,
  14081052008, 14150697381, 14219742004, 14288185091, 14356025821, 14423263332, 14489896723, 14555925048, 14621347317, 14686162490,
  14750369474, 14813967118, 14876954211, 14939329473, 15001091549, 15062239004, 15122770307, 15182683823, 15241977786, 15300653564,
  15358712507, 15416155946, 15472985195, 15529201907, 15584807886, 15639804375, 15694192599, 15747973742, 15801148994, 15853719528,
  15905686498, 15957051042, 16007814253, 16057977233, 16107541066, 16156506818, 16204875537, 16252648228, 16299825850, 16346409398,
  16392399903, 16437798269, 16482605357, 16526822117, 16570449455, 16613488286, 16655939645, 16697804354, 16739083188, 16779776933,
  16819886413, 16859412375, 16898355550, 16936716648, 16974496362, 17011695366, 17048314345, 17084353964, 17119814841, 17154697574,
  17189002772, 17222731026, 17255882969, 17288459153, 17320460015, 17351886037, 17382737681, 17413015933, 17442720761, 17471852600,
  17500411864, 17528398947, 17555814223, 17582658045, 17608930746, 17634632639, 17659763980, 17684325040, 17708316069, 17731737294,
  17754588922, 17776871137, 17798584067, 17819727853, 17840302613, 17860308445, 17879745422, 17898613557, 17916912879, 17934643392,
  17951805078, 17968397894, 17984421774, 17999876626, 18014762336, 18029078722, 18042825620, 18056002838, 18068610160, 18080647344,
  18092114121, 18103010705, 18113337707, 18123094680, 18132281236, 18140896870, 18148941049, 18156413300, 18163313029, 18169639613,
  18175392950, 18180572350, 18185177092, 18189206422, 18192659553, 18195535664, 18197833901, 18199553474, 18200693457, 18201252888,
  18201230768, 18200626165, 18199438004, 18197665170, 18195306617, 18192361148, 18188827860, 18184705581, 18179992983, 18174688693,
  18168791291, 18162299311, 18155211360, 18147525872, 18139241232, 18130355773, 18120867773, 18110775586, 18100077378, 18088771257,
  18076855271, 18064327605, 18051186286, 18037428971, 18023053567, 18008057839, 17992439350, 17976195825, 17959324654, 17941823449,
  17923689401, 17904919841, 17885511949, 17865462799, 17844769390, 17823428597, 17801437165, 17778791748, 17755488880, 17731524975,
  17706896329, 17681599070, 17655629326, 17628982925, 17601655534, 17573642649, 17544939586, 17515541464, 17485443199, 17454639483,
  17423124773, 17390893273, 17357938977, 17324255496, 17289836118, 17254673780, 17218761030, 17182089989, 17144652309, 17106439115,
  17067440968, 17027647719, 16987048454, 16945631377, 16903383651, 16860291212, 16816338487, 16771508042, 16725780059, 16679130698,
  16632096972, 16584677177, 16536869581, 16488672444, 16440145605, 16391316310, 16342090138, 16292465285, 16242435664, 16192003699,
  16141167531, 16089925279, 16038275044, 15986210518, 15933734152, 15880843985, 15827538036, 15773814302, 15719666239, 15665087217,
  15610084278, 15554664549, 15498807419, 15442506029, 15385776926, 15328613219, 15271017447, 15213011299, 15154559000, 15095653406,
  15036297009, 14976497236, 14916241882, 14855528517, 14794354673, 14732717872, 14670615594, 14608050394, 14545019722, 14481515825,
  14417536047, 14353082976, 14288153923, 14222756809, 14156878251, 14090499263, 14023627783, 13956260928, 13888489390, 13820138867,
  13751289641, 13681938697, 13612082980, 13541719391, 13470844789, 13399455989, 13327549762, 13255116929, 13182160075, 13108675828,
  13034660767, 12960111421, 12885024268, 12809389541, 12733209810, 12656481389, 12579200549, 12501363477, 12422959848, 12343992216,
  12264456614, 12184348981, 12103665205, 12022401107, 11940552438, 11858114878, 11775077108, 11691441596, 11607203799, 11522359093,
  11436902773, 11350830052, 11264223831, 11177152483, 11089434663, 11001079979, 10912068145, 10822393655, 10732066290, 10641064956,
  10549383853, 10457112091, 10364148471, 10270486805, 10176120810, 10081044041, 9985249935, 9888731807, 9791499946, 9693530182,
  9594815384, 9495348228, 9395139260, 9294162791, 9192411021, 9089894649, 8986586726, 8882536436, 8777696909, 8672039878,
  8565556326, 8458236964, 8350072284, 8241073383, 8131209337, 8020469851, 7908844370, 7796322000, 7682914036, 7568586450,
  7453327369, 7337124587, 7219999829, 7101923926, 6982831477, 6862763010, 6741692032, 6619581406, 6496456969, 6372258537,
  6247021509, 6120671463, 5993229573, 5864667018, 5734962944, 5604101410, 5472058108, 5338807525, 5204330725, 5068604033,
  4931602907, 4793303575, 4653673677, 4512709124, 4370354529, 4226578001, 4081345915, 3934622467, 3786369383, 3636546799,
  3485111067, 3332016659, 3177214124, 3020661889, 2862287950, 2702030351, 2539821884, 2375588823, 2209250242, 2040717440,
  1869891530, 1696666561, 1520910962, 1342483170, 1161220315, 976931789, 789393639, 598332055, 403411677, 204204877,
  0]

private def c172_out : List Nat :=
[0, 146422417, 292250615, 437484622, 582124471, 726170201, 869621855, 1012479481, 1154743131, 1296412861,
  1437488732, 1577970808, 1717859157, 1857153851, 1995854966, 2133962580, 2271476775, 2408397637, 2544725254, 2680459717,
  2815601121, 2950149563, 3084105143, 3217467963, 3350238128, 3482415743, 3614000920, 3744993770, 3875394404, 4005202938,
  4134419487, 4263044168, 4391077100, 4518518403, 4645368198, 4771626606, 4897293751, 5022369756, 5146854745, 5270748843,
  5394052174, 5516764863, 5638887036, 5760418817, 5881360331, 6001711703, 6121473056, 6240644514, 6359226199, 6477218233,
  6594620737, 6711433831, 6827657633, 6943292261, 7058337829, 7172794452, 7286662242, 7399941308, 7512631759, 7624733701,
  7736247240, 7847172485, 7957509543, 8067258517, 8176419507, 8284992609, 8392977916, 8500375517, 8607185496, 8713407937,
  8819042919, 8924090516, 9028550798, 9132423830, 9235709671, 9338408375, 9440519991, 9542044564, 9642982130, 9743332722,
  9843096366, 9942273081, 10040862881, 10138865772, 10236281755, 10333110824, 10429352967, 10525008165, 10620076389, 10714557605,
  10808451768, 10901758826, 10994478719, 11086611377, 11178156721, 11269114662, 11359485103, 11449267936, 11538463044, 11627070297,
  11715089557, 11802520675, 11889363489, 11975617825, 12061283499, 12146360312, 12230848054, 12314746501, 12398055416, 12480774547,
  12562903628, 12644442378, 12725390502, 12805747687, 12885513606, 12964687913, 13043270246, 13121260224, 13198657447, 13275461498,
  13351671937, 13427288306, 13502310125, 13576736891, 13650568079, 13723803138, 13796441493, 13868482543, 13939925659, 14010770184,
  14081015431, 14150660681, 14219705184, 14288148154, 14355988768, 14423226166, 14489859446, 14555887663, 14621309826, 14686124895,
  14750331777, 14813929322, 14876916318, 14939291485, 15001053469, 15062200834, 15122732049, 15182645479, 15241939359, 15300615056,
  15358673920, 15416117282, 15472946456, 15529163096, 15584769005, 15639765426, 15694153585, 15747934665, 15801109856, 15853680331,
  15905647244, 15957011733, 16007774891, 16057937821, 16107501606, 16156467312, 16204835987, 16252608635, 16299786216, 16346369726,
  16392360194, 16437758526, 16482565582, 16526782312, 16570409622, 16613448427, 16655899762, 16697764449, 16739043263, 16779736990,
  16819846453, 16859372401, 16898315563, 16936676650, 16974456355, 17011655352, 17048274325, 17084313941, 17119774816, 17154657549,
  17188962749, 17222691007, 17255842955, 17288419146, 17320420017, 17351846050, 17382697706, 17412975972, 17442680816, 17471812672,
  17500371955, 17528359059, 17555774357, 17582618203, 17608890930, 17634592850, 17659724220, 17684285311, 17708276372, 17731697631,
  17754549294, 17776831546, 17798544515, 17819688341, 17840263143, 17860269018, 17879706040, 17898574221, 17916873591, 17934604154,
  17951765891, 17968358759, 17984382693, 17999837601, 18014723367, 18029039811, 18042786768, 18055964047, 18068571432, 18080608680,
  18092075522, 18102972173, 18113299244, 18123056287, 18132242914, 18140858621, 18148902874, 18156375200, 18163275006, 18169601668,
  18175355084, 18180534565, 18185139389, 18189168802, 18192622017, 18195498214, 18197796538, 18199516199, 18200656271, 18201215793,
  18201193765, 18200589256, 18199401190, 18197628452, 18195269996, 18192324626, 18188791437, 18184669259, 18179956763, 18174652576,
  18168755278, 18162263403, 18155175558, 18147490178, 18139205647, 18130320298, 18120832409, 18110740334, 18100042240, 18088736234,
  18076820364, 18064292815, 18051151614, 18037394419, 18023019136, 18008023530, 17992405163, 17976161762, 17959290716, 17941789636,
  17923655714, 17904886282, 17885478519, 17865429499, 17844736221, 17823395560, 17801404261, 17778758978, 17755456245, 17731492476,
  17706863967, 17681566846, 17655597241, 17628950980, 17601623730, 17573610987, 17544908067, 17515510089, 17485411969, 17454608398,
  17423093835, 17390862482, 17357908335, 17324225004, 17289805777, 17254643590, 17218730992, 17182060104, 17144622578, 17106409539,
  17067411548, 17027618456, 16987019349, 16945602430, 16903354863, 16860262585, 16816310021, 16771479738, 16725751918, 16679102721,
  16632069159, 16584649528, 16536842096, 16488645123, 16440118448, 16391289316, 16342063307, 16292438618, 16242409160, 16191977359,
  16141141355, 16089899267, 16038249195, 15986184832, 15933708629, 15880818626, 15827512840, 15773789270, 15719641371, 15665062512,
  15610059737, 15554640172, 15498783205, 15442481978, 15385753039, 15328589495, 15270993886, 15212987902, 15154535767, 15095630337,
  15036274103, 14976474494, 14916219304, 14855506103, 14794332422, 14732695784, 14670593670, 14608028633, 14544998125, 14481494392,
  14417514778, 14353061871, 14288132982, 14222736032, 14156857638, 14090478813, 14023607497, 13956240806, 13888469432, 13820119072,
  13751270009, 13681919229, 13612063675, 13541700250, 13470825812, 13399437176, 13327531112, 13255098443, 13182141752, 13108657668,
  13034642770, 12960093588, 12885006598, 12809372035, 12733192467, 12656464209, 12579183532, 12501346624, 12422943158, 12343975690,
  12264440251, 12184332782, 12103649170, 12022385235, 11940536730, 11858099334, 11775061727, 11691426378, 11607188744, 11522344201,
  11436888044, 11350815487, 11264209430, 11177138246, 11089420590, 11001066069, 10912054399, 10822380073, 10732052872, 10641051702,
  10549370763, 10457099165, 10364135709, 10270474207, 10176108376, 10081031771, 9985237829, 9888719864, 9791488167, 9693518566,
  9594803932, 9495336940, 9395128136, 9294151830, 9192400223, 9089884014, 8986576255, 8882526129, 8777686765, 8672029898,
  8565546510, 8458227312, 8350062796, 8241064059, 8131200176, 8020460853, 7908835536, 7796313329, 7682905529, 7568578106,
  7453319188, 7337116570, 7219991976, 7101916237, 6982823952, 6862755649, 6741684834, 6619574372, 6496450098, 6372251829,
  6247014964, 6120665081, 5993223354, 5864660962, 5734957052, 5604095682, 5472052544, 5338802125, 5204325489, 5068598961,
  4931597998, 4793298830, 4653669096, 4512704707, 4370350275, 4226573910, 4081341988, 3934618703, 3786365783, 3636543363,
  3485107795, 3332013551, 3177211179, 3020659107, 2862285332, 2702027896, 2539819592, 2375586694, 2209248276, 2040715637,
  1869889891, 1696665086, 1520909651, 1342482023, 1161219332, 976930970, 789392983, 598331563, 403411349, 204204713,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 490 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 360 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 90485760 91187200 1000000 tailC_130_1024 360 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 225410988983 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    225410988983 * 701440 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 490, (runPrimalTours 490 130 1024 80 (gsInitList180 490)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 490) (b := 130) (epsP := 1024) (s_sub_b := 360) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 90485760) (bp := 91187200) (p := 701440) (q := 1000000)
    (D := 1000000000) (A := 225410988983) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 490 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 319) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 490 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 318) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 490 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 318) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 490 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 490 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 490 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 490 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 490 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 490 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 490 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 490 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 146422415 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 490 W14_D_FIN W14_EPS_172 (runCone 490 w14OuterCone c172_out) = 146422415 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 146422415 D24 (785498 * 785498) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 490 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 490 490 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 490 490 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 490, (gsSchedUQ24_180 490 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 490 w14OuterStages = (runPrimalTours 490 172 W14_EPS_172 22 (runPrimalTours 490 171 W14_EPS_172 5 (runPrimalTours 490 130 W14_EPS_PRE 80 (gsInitList180 490)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 490 w14OuterStages = (runPrimalTours 490 172 44000 22 (runPrimalTours 490 171 44000 5 (runPrimalTours 490 130 1024 80 (gsInitList180 490)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 490, (runPrimalTours 490 171 44000 5 (runPrimalTours 490 130 1024 80 (gsInitList180 490))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 490 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 490) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 490) (le_refl 490)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 490) (le_refl 490)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 146422415 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 490 W14_D_FIN W14_EPS_172
            (runCone 490 w14OuterCone (gsSchedUQ24_180 490 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 490 W14_D_FIN W14_EPS_172 (runCone 490 w14OuterCone c172_out) := hmono_n
      _ = 146422415 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((146422415 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((785498 * 785498 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
