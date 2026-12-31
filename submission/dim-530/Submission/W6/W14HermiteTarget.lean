import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 530` Hermite Multiplier (`gamma = 1115092 / 10000 = 111.509200`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x7 -> 171x1 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `158179177` (`gamma_exact = 111.509170 <= 111.509200`).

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
def W14_GAMMA_NUM : Nat := 1115092
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 24 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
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
[0, 1336194752, 2667337728, 3993428928, 5314468352, 6630456000, 7941391872, 9247275968, 10548108288, 11843888832,
  13134617600, 14420294592, 15700919808, 16976493248, 18247014912, 19512484800, 20772902912, 22028269248, 23278583808, 24523846592,
  25764057600, 26999216832, 28229324288, 29454379968, 30674383872, 31889336000, 33099236352, 34304084928, 35503881728, 36698626752,
  37888320000, 39072961472, 40252551168, 41427089088, 42596575232, 43761009600, 44920392192, 46074723008, 47224002048, 48368229312,
  49507404800, 50641528512, 51770600448, 52894620608, 54013588992, 55127505600, 56236370432, 57340183488, 58438944768, 59532654272,
  60621312000, 61704917952, 62783472128, 63856974528, 64925425152, 65988824000, 67047171072, 68100466368, 69148709888, 70191901632,
  71230041600, 72263129792, 73291166208, 74314150848, 75332083712, 76344964800, 77352794112, 78355571648, 79353297408, 80345971392,
  81333593600, 82316164032, 83293682688, 84266149568, 85233564672, 86195928000, 87153239552, 88105499328, 89052707328, 89994863552,
  90931968000, 91864020672, 92791021568, 93712970688, 94629868032, 95541713600, 96448507392, 97350249408, 98246939648, 99138578112,
  100025164800, 100906699712, 101783182848, 102654614208, 103520993792, 104382321600, 105238597632, 106089821888, 106935994368, 107777115072,
  108613184000, 109444201152, 110270166528, 111091080128, 111906941952, 112717752000, 113523510272, 114324216768, 115119871488, 115910474432,
  116696025600, 117476524992, 118251972608, 119022368448, 119787712512, 120548004800, 121303245312, 122053434048, 122798571008, 123538656192,
  124273689600, 125003671232, 125728601088, 126448479168, 127163305472, 127873080000, 128577802752, 129277473728, 129972092928, 130661660352,
  131346176000, 132025639872, 132700051968, 133369412288, 134033720832, 134692977600, 135347182592, 135996335808, 136640437248, 137279486912,
  137913484800, 138542430912, 139166325248, 139785167808, 140398958592, 141007697600, 141611384832, 142210020288, 142803603968, 143392135872,
  143975616000, 144554044352, 145127420928, 145695745728, 146259018752, 146817240000, 147370409472, 147918527168, 148461593088, 148999607232,
  149532569600, 150060480192, 150583339008, 151101146048, 151613901312, 152121604800, 152624256512, 153121856448, 153614404608, 154101900992,
  154584345600, 155061738432, 155534079488, 156001368768, 156463606272, 156920792000, 157372925952, 157820008128, 158262038528, 158699017152,
  159130944000, 159557819072, 159979642368, 160396413888, 160808133632, 161214801600, 161616417792, 162012982208, 162404494848, 162790955712,
  163172364800, 163548722112, 163920027648, 164286281408, 164647483392, 165003633600, 165354732032, 165700778688, 166041773568, 166377716672,
  166708608000, 167034447552, 167355235328, 167670971328, 167981655552, 168287288000, 168587868672, 168883397568, 169173874688, 169459300032,
  169739673600, 170014995392, 170285265408, 170550483648, 170810650112, 171065764800, 171315827712, 171560838848, 171800798208, 172035705792,
  172265561600, 172490365632, 172710117888, 172924818368, 173134467072, 173339064000, 173538609152, 173733102528, 173922544128, 174106933952,
  174286272000, 174460558272, 174629792768, 174793975488, 174953106432, 175107185600, 175256212992, 175400188608, 175539112448, 175672984512,
  175801804800, 175925573312, 176044290048, 176157955008, 176266568192, 176370129600, 176468639232, 176562097088, 176650503168, 176733857472,
  176812160000, 176885410752, 176953609728, 177016756928, 177074852352, 177127896000, 177175887872, 177218827968, 177256716288, 177289552832,
  177317337600, 177340070592, 177357751808, 177370381248, 177377958912, 177380484800, 177377958912, 177370381248, 177357751808, 177340070592,
  177317337600, 177289552832, 177256716288, 177218827968, 177175887872, 177127896000, 177074852352, 177016756928, 176953609728, 176885410752,
  176812160000, 176733857472, 176650503168, 176562097088, 176468639232, 176370129600, 176266568192, 176157955008, 176044290048, 175925573312,
  175801804800, 175672984512, 175539112448, 175400188608, 175256212992, 175107185600, 174953106432, 174793975488, 174629792768, 174460558272,
  174286272000, 174106933952, 173922544128, 173733102528, 173538609152, 173339064000, 173134467072, 172924818368, 172710117888, 172490365632,
  172265561600, 172035705792, 171800798208, 171560838848, 171315827712, 171065764800, 170810650112, 170550483648, 170285265408, 170014995392,
  169739673600, 169459300032, 169173874688, 168883397568, 168587868672, 168287288000, 167981655552, 167670971328, 167355235328, 167034447552,
  166708608000, 166377716672, 166041773568, 165700778688, 165354732032, 165003633600, 164647483392, 164286281408, 163920027648, 163548722112,
  163172364800, 162790955712, 162404494848, 162012982208, 161616417792, 161214801600, 160808133632, 160396413888, 159979642368, 159557819072,
  159130944000, 158699017152, 158262038528, 157820008128, 157372925952, 156920792000, 156463606272, 156001368768, 155534079488, 155061738432,
  154584345600, 154101900992, 153614404608, 153121856448, 152624256512, 152121604800, 151613901312, 151101146048, 150583339008, 150060480192,
  149532569600, 148999607232, 148461593088, 147918527168, 147370409472, 146817240000, 146259018752, 145695745728, 145127420928, 144554044352,
  143975616000, 143392135872, 142803603968, 142210020288, 141611384832, 141007697600, 140398958592, 139785167808, 139166325248, 138542430912,
  137913484800, 137279486912, 136640437248, 135996335808, 135347182592, 134692977600, 134033720832, 133369412288, 132700051968, 132025639872,
  131346176000, 130661660352, 129972092928, 129277473728, 128577802752, 127873080000, 127163305472, 126448479168, 125728601088, 125003671232,
  124273689600, 123538656192, 122798571008, 122053434048, 121303245312, 120548004800, 119787712512, 119022368448, 118251972608, 117476524992,
  116696025600, 115910474432, 115119871488, 114324216768, 113523510272, 112717752000, 111906941952, 111091080128, 110270166528, 109444201152,
  108613184000, 107777115072, 106935994368, 106089821888, 105238597632, 104382321600, 103520993792, 102654614208, 101783182848, 100906699712,
  100025164800, 99138578112, 98246939648, 97350249408, 96448507392, 95541713600, 94629868032, 93712970688, 92791021568, 91864020672,
  90931968000, 89994863552, 89052707328, 88105499328, 87153239552, 86195928000, 85233564672, 84266149568, 83293682688, 82316164032,
  81333593600, 80345971392, 79353297408, 78355571648, 77352794112, 76344964800, 75332083712, 74314150848, 73291166208, 72263129792,
  71230041600, 70191901632, 69148709888, 68100466368, 67047171072, 65988824000, 64925425152, 63856974528, 62783472128, 61704917952,
  60621312000, 59532654272, 58438944768, 57340183488, 56236370432, 55127505600, 54013588992, 52894620608, 51770600448, 50641528512,
  49507404800, 48368229312, 47224002048, 46074723008, 44920392192, 43761009600, 42596575232, 41427089088, 40252551168, 39072961472,
  37888320000, 36698626752, 35503881728, 34304084928, 33099236352, 31889336000, 30674383872, 29454379968, 28229324288, 26999216832,
  25764057600, 24523846592, 23278583808, 22028269248, 20772902912, 19512484800, 18247014912, 16976493248, 15700919808, 14420294592,
  13134617600, 11843888832, 10548108288, 9247275968, 7941391872, 6630456000, 5314468352, 3993428928, 2667337728, 1336194752,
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
[0, 191387277, 382055266, 572003968, 761233384, 949743514, 1137534357, 1324605912, 1510958174, 1696591140,
  1881504803, 2065699157, 2249174193, 2431929900, 2613966267, 2795283280, 2975880923, 3155759181, 3334918036, 3513357469,
  3691077461, 3868077991, 4044359039, 4219920583, 4394762601, 4568885071, 4742287971, 4914971278, 5086934970, 5258179024,
  5428703419, 5598508132, 5767593142, 5935958427, 6103603967, 6270529742, 6436735733, 6602221921, 6766988289, 6931034819,
  7094361495, 7256968303, 7418855228, 7580022257, 7740469379, 7900196583, 8059203859, 8217491199, 8375058596, 8531906044,
  8688033539, 8843441078, 8998128659, 9152096281, 9305343946, 9457871657, 9609679417, 9760767232, 9911135109, 10060783057,
  10209711086, 10357919208, 10505407436, 10652175784, 10798224269, 10943552908, 11088161721, 11232050728, 11375219951, 11517669413,
  11659399138, 11800409153, 11940699484, 12080270160, 12219121210, 12357252665, 12494664556, 12631356916, 12767329779, 12902583179,
  13037117151, 13170931732, 13304026958, 13436402867, 13568059497, 13698996886, 13829215073, 13958714098, 14087494001, 14215554821,
  14342896598, 14469519372, 14595423183, 14720608071, 14845074075, 14968821234, 15091849586, 15214159169, 15335750020, 15456622175,
  15576775670, 15696210539, 15814926814, 15932924527, 16050203709, 16166764387, 16282606588, 16397730336, 16512135654, 16625822563,
  16738791079, 16851041218, 16962572992, 17073386410, 17183481479, 17292858200, 17401516573, 17509456593, 17616678251, 17723181533,
  17828966422, 17934032895, 18038380925, 18142010478, 18244921515, 18347113992, 18448587858, 18549343054, 18649379516, 18748697172,
  18847295942, 18945175738, 19042336462, 19138778009, 19234500262, 19329503095, 19423786371, 19517349941, 19610193643, 19702317303,
  19793720732, 19884403727, 19974366066, 20063607512, 20152127844, 20239926861, 20327004377, 20413360225, 20498994251, 20583906320,
  20668096315, 20751564131, 20834309677, 20916332877, 20997633668, 21078212003, 21158067846, 21237201175, 21315611979, 21393300261,
  21470266035, 21546509325, 21622030168, 21696828610, 21770904708, 21844258529, 21916890148, 21988799650, 22059987129, 22130452687,
  22200196434, 22269218488, 22337518973, 22405098021, 22471955770, 22538092365, 22603507956, 22668202700, 22732176757, 22795430293,
  22857963478, 22919776486, 22980869496, 23041242688, 23100896253, 23159830392, 23218045309, 23275541209, 23332318297, 23388376779,
  23443716861, 23498338749, 23552242649, 23605428770, 23657897320, 23709648504, 23760682527, 23810999589, 23860599888, 23909483618,
  23957650971, 24005102135, 24051837292, 24097856620, 24143160293, 24187748479, 24231621340, 24274779032, 24317221705, 24358949505,
  24399962571, 24440261035, 24479845018, 24518714635, 24556869989, 24594311175, 24631038279, 24667051375, 24702350526, 24736935783,
  24770807186, 24803964763, 24836408528, 24868138482, 24899154613, 24929456895, 24959045286, 24987919727, 25016080145, 25043526448,
  25070258527, 25096276255, 25121579486, 25146168055, 25170041775, 25193200439, 25215643818, 25237371660, 25258383690, 25278679608,
  25298259089, 25317121780, 25335267301, 25352695245, 25369405173, 25385396617, 25400669078, 25415222021, 25429054877, 25442167040,
  25454557865, 25466226668, 25477172722, 25487395255, 25496893451, 25505666444, 25513713317, 25521033099, 25527624762, 25533487216,
  25538619308, 25543019815, 25546687442, 25549620814, 25551818471, 25553278863, 25554000338, 25553981135, 25553219373, 25551713034,
  25549459950, 25546457776, 25542703957, 25538200617, 25532949923, 25526953923, 25520214503, 25512733596, 25504513099, 25495555590,
  25485862287, 25475435017, 25464275569, 25452385695, 25439767110, 25426421491, 25412350479, 25397555676, 25382038601, 25365800783,
  25348843712, 25331168840, 25312777582, 25293671315, 25273851330, 25253318927, 25232075370, 25210121882, 25187459649, 25164089768,
  25140013347, 25115231455, 25089745122, 25063555339, 25036663055, 25009069182, 24980774590, 24951780055, 24922086367, 24891694275,
  24860604486, 24828817666, 24796334439, 24763156061, 24729284306, 24694719539, 24659462195, 24623512550, 24586870837, 24549537361,
  24511512263, 24472795638, 24433388266, 24393290143, 24352501217, 24311021389, 24268850509, 24225988380, 24182434755, 24138189467,
  24093252164, 24047622444, 24001299850, 23954284010, 23906574359, 23858170274, 23809071220, 23759276460, 23708785640, 23657598048,
  23605712761, 23553128794, 23499845097, 23445860556, 23391174151, 23335784631, 23279690677, 23222890898, 23165383830, 23107168108,
  23048242116, 22988604158, 22928252459, 22867185423, 22805401243, 22742897624, 22679672599, 22615724012, 22551049440, 22485646677,
  22419513070, 22352646260, 22285043334, 22216701564, 22147618021, 22077789640, 22007213255, 21935885540, 21863802996, 21790962008,
  21717358806, 21642989460, 21567849888, 21491935792, 21415242875, 21337766447, 21259501610, 21180443245, 21100585998, 21019924262,
  20938452168, 20856163556, 20773051964, 20689110601, 20604332409, 20518709832, 20432234896, 20344899172, 20256693732, 20167609095,
  20077635174, 19986761199, 19894975673, 19802266178, 19708619308, 19614020512, 19518453893, 19421901965, 19324345287, 19225762015,
  19126127238, 19025411260, 18924219633, 18822560281, 18720419823, 18617779276, 18514646581, 18411018858, 18306986801, 18202376111,
  18097267073, 17991656676, 17885541866, 17778919549, 17671786586, 17564139796, 17455975952, 17347285879, 17238072165, 17128331442,
  17018060292, 16907255248, 16795912791, 16684023158, 16571588922, 16458606402, 16345071872, 16230981524, 16116325036, 16001104967,
  15885317353, 15768958138, 15652023214, 15534508406, 15416409470, 15297722091, 15178434954, 15058550532, 14938064287, 14816971600,
  14695267772, 14572948020, 14450095251, 14326777844, 14202814459, 14078214709, 13952958315, 13827039777, 13700468882, 13573224542,
  13445300963, 13316787262, 13187582247, 13057679737, 12927073456, 12795756967, 12663723714, 12530967019, 12397497180, 12263290035,
  12128338462, 11992635144, 11856190637, 11718979261, 11580993225, 11442243238, 11302702362, 11162419790, 11021348663, 10879460725,
  10736746971, 10593198124, 10448804687, 10303577770, 10157486461, 10010520480, 9862669285, 9713921997, 9564289926, 9413739059,
  9262257540, 9109833180, 8956487721, 8802192012, 8646880671, 8490594247, 8333306266, 8174979614, 8015640150, 7855227714,
  7693777731, 7531215804, 7367563135, 7202790932, 7036878372, 6869809546, 6701560180, 6532104796, 6361424498, 6189495651,
  6016293755, 5841795086, 5665967334, 5488806461, 5310257137, 5130287533, 4948864091, 4765951077, 4581510296, 4395501968,
  4207882539, 4018606582, 3827624760, 3634895625, 3440347315, 3243918030, 3045540742, 2845141930, 2642640904, 2437949238,
  2230968371, 2021592743, 1809691259, 1595122955, 1377725727, 1157309991, 933653225, 706483769, 475469844, 240190985,
  0]

private def eVec130 : List Nat :=
[0, 8633371, 17239441, 25817976, 34368742, 42891507, 51386041, 59852116, 68289505, 76697983,
  85077327, 93427316, 101747729, 110038348, 118298958, 126529343, 134729291, 142898590, 151037031, 159144406,
  167220510, 175265138, 183278088, 191259160, 199208154, 207124875, 215009127, 222860716, 230679453, 238465146,
  246217609, 253936655, 261622102, 269273766, 276891468, 284475030, 292024275, 299539028, 307019118, 314464373,
  321874625, 329249706, 336589453, 343893701, 351162290, 358395060, 365591855, 372752518, 379876896, 386964838,
  394016193, 401030815, 408008556, 414949274, 421852825, 428719071, 435547872, 442339093, 449092598, 455808255,
  462485934, 469125505, 475726843, 482289820, 488814316, 495300208, 501747376, 508155704, 514525076, 520855377,
  527146496, 533398323, 539610749, 545783669, 551916976, 558010569, 564064347, 570078210, 576052062, 581985806,
  587879349, 593732599, 599545465, 605317860, 611049697, 616740891, 622391359, 628001019, 633569792, 639097601,
  644584368, 650030020, 655434483, 660797688, 666119565, 671400045, 676639063, 681836556, 686992460, 692106714,
  697179259, 702210038, 707198995, 712146074, 717051225, 721914394, 726735534, 731514595, 736251532, 740946300,
  745598855, 750209156, 754777163, 759302837, 763786141, 768227039, 772625498, 776981485, 781294969, 785565921,
  789794311, 793980115, 798123306, 802223860, 806281757, 810296974, 814269492, 818199293, 822086361, 825930680,
  829732236, 833491017, 837207012, 840880211, 844510606, 848098188, 851642953, 855144896, 858604014, 862020304,
  865393767, 868724402, 872012212, 875257200, 878459372, 881618735, 884735300, 887809080, 890840090, 893828347,
  896773872, 899676686, 902536813, 905354281, 908129116, 910861350, 913551016, 916198147, 918802781, 921364956,
  923884712, 926362093, 928797141, 931189904, 933540428, 935848764, 938114963, 940339078, 942521164, 944661276,
  946759474, 948815816, 950830364, 952803180, 954734329, 956623876, 958471889, 960278436, 962043586, 963767412,
  965449986, 967091382, 968691675, 970250942, 971769260, 973246710, 974683370, 976079323, 977434652, 978749439,
  980023770, 981257731, 982451409, 983604891, 984718268, 985791629, 986825065, 987818669, 988772533, 989686752,
  990561419, 991396632, 992192487, 992949080, 993666511, 994344878, 994984282, 995584822, 996146601, 996669721,
  997154284, 997600395, 998008156, 998377674, 998709054, 999002403, 999257826, 999475431, 999655328, 999797623,
  999902427, 999969849, 1000000000, 999992990, 999948930, 999867933, 999750110, 999595574, 999404439, 999176818,
  998912825, 998612574, 998276180, 997903759, 997495426, 997051296, 996571487, 996056114, 995505294, 994919146,
  994297785, 993641331, 992949901, 992223613, 991462585, 990666938, 989836789, 988972258, 988073465, 987140528,
  986173569, 985172706, 984138060, 983069752, 981967902, 980832630, 979664057, 978462304, 977227492, 975959743,
  974659176, 973325915, 971960079, 970561790, 969131170, 967668341, 966173423, 964646539, 963087809, 961497357,
  959875302, 958221768, 956536875, 954820865, 953073978, 951296450, 949488517, 947650414, 945782372, 943884622,
  941957392, 940000909, 938015398, 936001083, 933958184, 931886922, 929787515, 927660180, 925505130, 923322580,
  921112741, 918875823, 916612034, 914321582, 912004670, 909661502, 907292281, 904897207, 902476479, 900030294,
  897558848, 895062335, 892540949, 889994879, 887424317, 884829451, 882210467, 879567552, 876900888, 874210660,
  871497048, 868760232, 866000390, 863217701, 860412338, 857584478, 854734292, 851861953, 848967631, 846051496,
  843113714, 840154453, 837173877, 834172151, 831149437, 828105898, 825041692, 821956979, 818851917, 815726662,
  812581369, 809416193, 806231287, 803026803, 799802890, 796559699, 793297377, 790016073, 786715931, 783397098,
  780059716, 776703928, 773329876, 769937701, 766527541, 763099535, 759653821, 756190535, 752709811, 749211784,
  745696588, 742164353, 738615212, 735049293, 731466728, 727867642, 724252164, 720620419, 716972533, 713308630,
  709628833, 705933264, 702222044, 698495295, 694753135, 690995683, 687223057, 683435373, 679632747, 675815294,
  671983129, 668136364, 664275111, 660399483, 656509589, 652605540, 648687443, 644755409, 640809542, 636849951,
  632876740, 628890015, 624889879, 620876435, 616849786, 612810034, 608757278, 604691620, 600613158, 596521991,
  592418217, 588301932, 584173234, 580032216, 575878975, 571713604, 567536196, 563346845, 559145641, 554932676,
  550708041, 546471826, 542235611, 537999396, 533763181, 529526966, 525290751, 521054536, 516818321, 512582106,
  508345891, 504109676, 499873461, 495637246, 491401031, 487164816, 482928601, 478692386, 474456171, 470219956,
  465983741, 461747526, 457511311, 453275096, 449038881, 444802666, 440566451, 436330236, 432094021, 427857806,
  423621591, 419385376, 415149161, 410912946, 406676731, 402440516, 398204301, 393968086, 389731871, 385495656,
  381259440, 377023224, 372787008, 368550792, 364314576, 360078360, 355842144, 351605928, 347369712, 343133496,
  338897280, 334661064, 330424848, 326188632, 321952416, 317716200, 313479984, 309243768, 305007552, 300771336,
  296535120, 292298904, 288062688, 283826472, 279590256, 275354040, 271117824, 266881608, 262645392, 258409176,
  254172960, 249936744, 245700528, 241464312, 237228096, 232991880, 228755664, 224519448, 220283232, 216047016,
  211810800, 207574584, 203338368, 199102152, 194865936, 190629720, 186393504, 182157288, 177921072, 173684856,
  169448640, 165212424, 160976208, 156739992, 152503776, 148267560, 144031344, 139795128, 135558912, 131322696,
  127086480, 122850264, 118614048, 114377832, 110141616, 105905400, 101669184, 97432968, 93196752, 88960536,
  84724320, 80488104, 76251888, 72015672, 67779456, 63543240, 59307024, 55070808, 50834592, 46598376,
  42362160, 38125944, 33889728, 29653512, 25417296, 21181080, 16944864, 12708648, 8472432, 4236216,
  0]

private def u130 : List Nat :=
[0, 191387278, 382055267, 572003969, 761233385, 949743515, 1137534358, 1324605913, 1510958175, 1696591141,
  1881504804, 2065699158, 2249174194, 2431929901, 2613966269, 2795283282, 2975880925, 3155759183, 3334918038, 3513357471,
  3691077463, 3868077993, 4044359041, 4219920585, 4394762603, 4568885073, 4742287973, 4914971281, 5086934973, 5258179027,
  5428703422, 5598508135, 5767593145, 5935958430, 6103603970, 6270529745, 6436735736, 6602221924, 6766988292, 6931034822,
  7094361498, 7256968306, 7418855232, 7580022261, 7740469383, 7900196587, 8059203863, 8217491203, 8375058600, 8531906048,
  8688033543, 8843441082, 8998128663, 9152096285, 9305343950, 9457871661, 9609679421, 9760767236, 9911135114, 10060783062,
  10209711091, 10357919213, 10505407441, 10652175789, 10798224274, 10943552913, 11088161726, 11232050733, 11375219956, 11517669418,
  11659399143, 11800409158, 11940699489, 12080270165, 12219121215, 12357252671, 12494664562, 12631356922, 12767329785, 12902583185,
  13037117157, 13170931738, 13304026964, 13436402873, 13568059503, 13698996892, 13829215079, 13958714104, 14087494007, 14215554827,
  14342896604, 14469519378, 14595423189, 14720608077, 14845074081, 14968821241, 15091849593, 15214159176, 15335750027, 15456622182,
  15576775677, 15696210546, 15814926821, 15932924534, 16050203716, 16166764394, 16282606595, 16397730343, 16512135661, 16625822570,
  16738791086, 16851041225, 16962572999, 17073386417, 17183481486, 17292858207, 17401516580, 17509456600, 17616678259, 17723181541,
  17828966430, 17934032903, 18038380933, 18142010486, 18244921523, 18347114000, 18448587866, 18549343062, 18649379524, 18748697180,
  18847295950, 18945175746, 19042336470, 19138778017, 19234500270, 19329503103, 19423786379, 19517349949, 19610193651, 19702317311,
  19793720740, 19884403735, 19974366074, 20063607520, 20152127852, 20239926869, 20327004385, 20413360233, 20498994260, 20583906329,
  20668096324, 20751564140, 20834309686, 20916332886, 20997633677, 21078212012, 21158067855, 21237201184, 21315611988, 21393300270,
  21470266044, 21546509334, 21622030177, 21696828619, 21770904717, 21844258538, 21916890157, 21988799659, 22059987138, 22130452696,
  22200196443, 22269218497, 22337518982, 22405098030, 22471955779, 22538092374, 22603507965, 22668202709, 22732176766, 22795430302,
  22857963487, 22919776495, 22980869505, 23041242697, 23100896262, 23159830401, 23218045318, 23275541218, 23332318306, 23388376788,
  23443716870, 23498338758, 23552242658, 23605428779, 23657897329, 23709648513, 23760682536, 23810999598, 23860599897, 23909483627,
  23957650980, 24005102144, 24051837301, 24097856629, 24143160302, 24187748488, 24231621349, 24274779041, 24317221714, 24358949514,
  24399962580, 24440261044, 24479845027, 24518714644, 24556869998, 24594311184, 24631038288, 24667051384, 24702350535, 24736935792,
  24770807195, 24803964772, 24836408537, 24868138491, 24899154622, 24929456904, 24959045295, 24987919736, 25016080154, 25043526457,
  25070258536, 25096276264, 25121579495, 25146168064, 25170041784, 25193200448, 25215643827, 25237371669, 25258383699, 25278679617,
  25298259098, 25317121789, 25335267310, 25352695254, 25369405182, 25385396626, 25400669087, 25415222030, 25429054886, 25442167049,
  25454557874, 25466226677, 25477172731, 25487395264, 25496893460, 25505666453, 25513713326, 25521033108, 25527624771, 25533487225,
  25538619317, 25543019824, 25546687451, 25549620823, 25551818480, 25553278872, 25554000347, 25553981144, 25553219382, 25551713043,
  25549459959, 25546457785, 25542703966, 25538200626, 25532949932, 25526953932, 25520214512, 25512733605, 25504513108, 25495555599,
  25485862296, 25475435026, 25464275578, 25452385704, 25439767119, 25426421500, 25412350488, 25397555685, 25382038610, 25365800792,
  25348843721, 25331168849, 25312777591, 25293671324, 25273851339, 25253318936, 25232075379, 25210121891, 25187459658, 25164089777,
  25140013356, 25115231464, 25089745131, 25063555348, 25036663063, 25009069190, 24980774598, 24951780063, 24922086375, 24891694283,
  24860604494, 24828817674, 24796334447, 24763156069, 24729284314, 24694719547, 24659462203, 24623512558, 24586870845, 24549537369,
  24511512271, 24472795646, 24433388274, 24393290151, 24352501225, 24311021397, 24268850517, 24225988388, 24182434763, 24138189475,
  24093252172, 24047622452, 24001299858, 23954284018, 23906574367, 23858170282, 23809071228, 23759276468, 23708785648, 23657598056,
  23605712769, 23553128801, 23499845104, 23445860563, 23391174158, 23335784638, 23279690684, 23222890905, 23165383837, 23107168115,
  23048242123, 22988604165, 22928252466, 22867185430, 22805401250, 22742897631, 22679672606, 22615724019, 22551049447, 22485646684,
  22419513077, 22352646267, 22285043341, 22216701571, 22147618028, 22077789647, 22007213262, 21935885547, 21863803003, 21790962015,
  21717358813, 21642989467, 21567849894, 21491935798, 21415242881, 21337766453, 21259501616, 21180443251, 21100586004, 21019924268,
  20938452174, 20856163562, 20773051970, 20689110607, 20604332415, 20518709838, 20432234902, 20344899178, 20256693738, 20167609101,
  20077635180, 19986761205, 19894975679, 19802266184, 19708619314, 19614020518, 19518453899, 19421901971, 19324345293, 19225762020,
  19126127243, 19025411265, 18924219638, 18822560286, 18720419828, 18617779281, 18514646586, 18411018863, 18306986806, 18202376116,
  18097267078, 17991656681, 17885541871, 17778919554, 17671786591, 17564139801, 17455975957, 17347285884, 17238072170, 17128331447,
  17018060297, 16907255253, 16795912796, 16684023163, 16571588927, 16458606407, 16345071876, 16230981528, 16116325040, 16001104971,
  15885317357, 15768958142, 15652023218, 15534508410, 15416409474, 15297722095, 15178434958, 15058550536, 14938064291, 14816971604,
  14695267776, 14572948024, 14450095255, 14326777848, 14202814463, 14078214713, 13952958319, 13827039781, 13700468886, 13573224546,
  13445300967, 13316787266, 13187582250, 13057679740, 12927073459, 12795756970, 12663723717, 12530967022, 12397497183, 12263290038,
  12128338465, 11992635147, 11856190640, 11718979264, 11580993228, 11442243241, 11302702365, 11162419793, 11021348666, 10879460728,
  10736746974, 10593198127, 10448804690, 10303577773, 10157486464, 10010520483, 9862669288, 9713922000, 9564289928, 9413739061,
  9262257542, 9109833182, 8956487723, 8802192014, 8646880673, 8490594249, 8333306268, 8174979616, 8015640152, 7855227716,
  7693777733, 7531215806, 7367563137, 7202790934, 7036878374, 6869809548, 6701560182, 6532104798, 6361424500, 6189495653,
  6016293757, 5841795088, 5665967336, 5488806463, 5310257138, 5130287534, 4948864092, 4765951078, 4581510297, 4395501969,
  4207882540, 4018606583, 3827624761, 3634895626, 3440347316, 3243918031, 3045540743, 2845141931, 2642640905, 2437949239,
  2230968372, 2021592744, 1809691260, 1595122956, 1377725728, 1157309992, 933653226, 706483770, 475469845, 240190986,
  0]

private def c170_out : List Nat :=
[0, 160674876, 320748681, 480221347, 639092804, 797362979, 955031793, 1112099166, 1268565011, 1424429239,
  1579691756, 1734352462, 1888411254, 2041868022, 2194722652, 2346975024, 2498625011, 2649672481, 2800117294, 2949959304,
  3099198356, 3247834289, 3395866931, 3543296103, 3690121633, 3836343360, 3981961134, 4126974817, 4271384281, 4415189404,
  4558390075, 4700986190, 4842977654, 4984364379, 5125146285, 5265323300, 5404895359, 5543862405, 5682224387, 5819981263,
  5957132996, 6093679557, 6229620922, 6364957075, 6499688005, 6633813708, 6767334185, 6900249444, 7032559497, 7164264365,
  7295364072, 7425858649, 7555748131, 7685032558, 7813711975, 7941786431, 8069255981, 8196120682, 8322380597, 8448035793,
  8573086340, 8697532312, 8821373787, 8944610847, 9067243576, 9189272064, 9310696402, 9431516684, 9551733008, 9671345474,
  9790354187, 9908759252, 10026560777, 10143758871, 10260353646, 10376345217, 10491733699, 10606519209, 10720701866, 10834281791,
  10947259106, 11059633933, 11171406396, 11282576620, 11393144730, 11503110852, 11612475112, 11721237638, 11829398556, 11936957993,
  12043916076, 12150272932, 12256028687, 12361183467, 12465737397, 12569690601, 12673043203, 12775795325, 12877947088, 12979498612,
  13080450015, 13180801414, 13280552923, 13379704656, 13478256726, 13576209251, 13673562345, 13770316119, 13866470682, 13962026138,
  14056982589, 14151340133, 14245098864, 14338258875, 14430820255, 14522783089, 14614147456, 14704913431, 14795081084, 14884650479,
  14973621677, 15061994732, 15149769692, 15236946601, 15323525495, 15409506406, 15494889358, 15579674370, 15663861454, 15747450615,
  15830441854, 15912835162, 15994630524, 16075827916, 16156427306, 16236428655, 16315831913, 16394637023, 16472843919, 16550452523,
  16627462751, 16703874506, 16779687683, 16854902165, 16929517825, 17003534526, 17076952118, 17149770440, 17221989318, 17293608566,
  17364627985, 17435047362, 17504866471, 17574085072, 17642702911, 17710719717, 17778135205, 17844949074, 17911161006, 17976770666,
  18041777702, 18106181742, 18169982397, 18233179257, 18295771893, 18357759855, 18419142672, 18479919849, 18540090867, 18599655185,
  18658612234, 18716961419, 18774702117, 18831833677, 18888355417, 18944266623, 18999566549, 19054254411, 19108329391, 19161790630,
  19214637227, 19266868239, 19318482674, 19369479490, 19419857593, 19469615829, 19518752981, 19567267763, 19615158814, 19662424689,
  19709063846, 19755074637, 19800455280, 19845207201, 19889331807, 19932830848, 19975706225, 20017959272, 20059591305, 20100603596,
  20140997424, 20180774048, 20219934711, 20258480636, 20296413003, 20333732998, 20370441789, 20406540525, 20442030338, 20476912313,
  20511187491, 20544856947, 20577921793, 20610383013, 20642241544, 20673498415, 20704154609, 20734211118, 20763669055, 20792529317,
  20820792753, 20848460222, 20875532622, 20902010773, 20927895477, 20953187516, 20977887653, 21001996631, 21025515205, 21048444110,
  21070784031, 21092535633, 21113699592, 21134276566, 21154267254, 21173672273, 21192492124, 21210727352, 21228378482, 21245446570,
  21261931640, 21277834187, 21293154687, 21307893594, 21322051342, 21335628344, 21348624991, 21361041653, 21372878645, 21384136293,
  21394814904, 21404914760, 21414436124, 21423379235, 21431744273, 21439531433, 21446740886, 21453372781, 21459427244, 21464904339,
  21469804144, 21474126714, 21477872080, 21481040248, 21483631199, 21485644891, 21487081255, 21487940156, 21488221475, 21487925067,
  21487050760, 21485598355, 21483567628, 21480958842, 21477772661, 21474008679, 21469666549, 21464745806, 21459245955, 21453166563,
  21446507074, 21439266902, 21431445988, 21423043678, 21414059287, 21404492095, 21394341349, 21383606263, 21372286015, 21360379848,
  21347886869, 21334806147, 21321136713, 21306877667, 21292027962, 21276586513, 21260552302, 21243924160, 21226701214, 21208882321,
  21190466177, 21171451433, 21151836694, 21131620517, 21110801533, 21089378198, 21067348918, 21044712046, 21021465879, 20997608793,
  20973138971, 20948054539, 20922353561, 20896034240, 20869094618, 20841532364, 20813345400, 20784531504, 20755088247, 20725013368,
  20694304265, 20662958560, 20630973450, 20598346273, 20565074214, 20531154352, 20496583689, 20461359102, 20425477335, 20388935041,
  20351728754, 20313854882, 20275309716, 20236089378, 20196189988, 20155607365, 20114337163, 20072374864, 20029715767, 19986354973,
  19942287377, 19897507648, 19852010218, 19805789260, 19758838739, 19711152230, 19662722982, 19613543888, 19563607450, 19512905738,
  19461430346, 19409172336, 19356122199, 19302269710, 19247603869, 19192112783, 19135783509, 19078601862, 19020552130, 18961616721,
  18901775630, 18841004784, 18779846137, 18718297949, 18656420059, 18594239713, 18531662490, 18468686586, 18405305914, 18341522898,
  18277335679, 18212742377, 18147741091, 18082325514, 18016498097, 17950256879, 17883599879, 17816525095, 17749025981, 17681095908,
  17612741918, 17543971138, 17474762957, 17405110516, 17335030362, 17264515604, 17193568781, 17122211582, 17050408232, 16978151587,
  16905444139, 16832293315, 16758686910, 16684622494, 16610097599, 16535109747, 16459656418, 16383740167, 16307358444, 16230503496,
  16153172667, 16075368545, 15997088441, 15918340276, 15839110667, 15759380628, 15679158097, 15598440191, 15517317603, 15435616029,
  15353415752, 15270713757, 15187506989, 15103792349, 15019566696, 14934826845, 14849569567, 14763785683, 14677477778, 14590642480,
  14503276368, 14415375972, 14326937768, 14237951990, 14148421208, 14058341736, 13967709845, 13876521722, 13784767042, 13692448360,
  13599561707, 13506103023, 13412068196, 13317453047, 13222253327, 13126464716, 13030075895, 12933089332, 12835500484, 12737304727,
  12638497356, 12539073584, 12439116312, 12338693913, 12237625043, 12135919308, 12033556423, 11930530882, 11826852467, 11722500082,
  11617467928, 11511845115, 11405530444, 11298517727, 11190800681, 11082372861, 10973227704, 10863358525, 10752775613, 10641454798,
  10529388949, 10416570742, 10303010723, 10188683203, 10073580382, 9957712959, 9841053986, 9723652645, 9605462067, 9486453985,
  9366619382, 9245948969, 9124433238, 9002083286, 8878868189, 8754777652, 8629801120, 8503927699, 8377168684, 8249490047,
  8120879915, 7991326082, 7860850273, 7729423319, 7596979819, 7463560301, 7329138272, 7193676595, 7057201107, 6919651624,
  6781063545, 6641362448, 6500569507, 6358655901, 6215600777, 6071388192, 5925993839, 5779392205, 5631564354, 5482486611,
  5332134434, 5180484051, 5027503102, 4873187498, 4717481852, 4560354273, 4401771137, 4241696638, 4080092504, 3916918869,
  3752132086, 3585686627, 3417533041, 3247629755, 3075904765, 2902296115, 2726736597, 2549152485, 2369462853, 2187579000,
  2003402039, 1816826020, 1627719370, 1435940527, 1241326621, 1043687044, 842797843, 638385208, 430113779, 217555928,
  0]

private def c171_out : List Nat :=
[0, 159960965, 319324151, 478089491, 636256915, 793826350, 950797717, 1107170935, 1262945918, 1418122575,
  1572700811, 1726680525, 1880061611, 2032843959, 2185027452, 2336611967, 2487597374, 2637983538, 2787770315, 2936957555,
  3085545098, 3233532777, 3380920415, 3527707844, 3673894906, 3819481453, 3964467350, 4108852470, 4252636695, 4395819915,
  4538402027, 4680382937, 4821762559, 4962540815, 5102717633, 5242292949, 5381266706, 5519638855, 5657409353, 5794578163,
  5931145256, 6067110609, 6202474204, 6337236031, 6471396084, 6604954365, 6737910879, 6870265638, 7002018662, 7133169974,
  7263719602, 7393667580, 7523013947, 7651758745, 7779902022, 7907443830, 8034384224, 8160723265, 8286461017, 8411597548,
  8536132929, 8660067235, 8783400545, 8906132941, 9028264508, 9149795335, 9270725513, 9391055136, 9510784300, 9629913106,
  9748441657, 9866370056, 9983698408, 10100426822, 10216555408, 10332084277, 10447013542, 10561343318, 10675073721, 10788204868,
  10900736878, 11012669869, 11124003962, 11234739277, 11344875936, 11454414060, 11563353770, 11671695189, 11779438439, 11886583641,
  11993130917, 12099080387, 12204432173, 12309186394, 12413343169, 12516902616, 12619864852, 12722229992, 12823998151, 12925169441,
  13025743973, 13125721856, 13225103198, 13323888106, 13422076692, 13519669064, 13616665328, 13713065586, 13808869937, 13904078477,
  13998691297, 14092708486, 14186130130, 14278956312, 14371187111, 14462822600, 14553862848, 14644307918, 14734157870, 14823412757,
  14912072627, 15000137523, 15087607481, 15174482533, 15260762703, 15346448010, 15431538466, 15516034076, 15599934841, 15683240754,
  15765951801, 15848067960, 15929589202, 16010515488, 16090846773, 16170583001, 16249724109, 16328270025, 16406220665, 16483575938,
  16560335743, 16636499968, 16712068490, 16787041176, 16861417884, 16935198458, 17008382730, 17080970522, 17152961641, 17224355883,
  17295153029, 17365352849, 17434955096, 17503959510, 17572365816, 17640173723, 17707382925, 17773993099, 17840003905, 17905414986,
  17970225965, 18034436448, 18098046021, 18161054249, 18223460678, 18285264832, 18346466212, 18407064296, 18467058536, 18526448361,
  18585233172, 18643412342, 18700985216, 18757951109, 18814309304, 18870059050, 18925199562, 18979730018, 19033649556, 19086957274,
  19139652226, 19191733417, 19243199805, 19294050294, 19344283728, 19393898890, 19442894494, 19491269178, 19539021497, 19586149911,
  19632652773, 19678528303, 19723777902, 19768402953, 19812405180, 19855786456, 19898548091, 19940691378, 19982217566, 20023127911,
  20063423650, 20103106003, 20142176171, 20180635311, 20218484588, 20255725149, 20292358122, 20328384617, 20363805699, 20398622388,
  20432835740, 20466446845, 20499456668, 20531866127, 20563676232, 20594887945, 20625502240, 20655520211, 20684942735, 20713770644,
  20742004779, 20769646020, 20796695169, 20823153011, 20849020311, 20874297814, 20898986248, 20923086351, 20946598841, 20969524387,
  20991863638, 21013617255, 21034785880, 21055370196, 21075370805, 21094788194, 21113622893, 21131875413, 21149546792, 21166637043,
  21183146647, 21199076067, 21214425743, 21229196095, 21243387523, 21257000406, 21270035101, 21282491909, 21294371146, 21305673105,
  21316398058, 21326546254, 21336117922, 21345113230, 21353532362, 21361375479, 21368642719, 21375334196, 21381449965, 21386990094,
  21391954628, 21396343587, 21400156969, 21403394745, 21406056863, 21408143246, 21409653751, 21410588249, 21410946587, 21410728586,
  21409934039, 21408562713, 21406614861, 21404091134, 21400991120, 21397314464, 21393060696, 21388229315, 21382819881, 21376831833,
  21370264580, 21363118055, 21355391599, 21347084522, 21338196100, 21328725576, 21318672159, 21308035025, 21296813412, 21285006424,
  21272613127, 21259632550, 21246063789, 21231905795, 21217157481, 21201817827, 21185885662, 21169360110, 21152240026, 21134524105,
  21116210999, 21097299312, 21077787602, 21057674499, 21036958460, 21015637892, 20993711149, 20971176530, 20948032412, 20924276981,
  20899908364, 20874924629, 20849323982, 20823104467, 20796263759, 20768799783, 20740710322, 20711992953, 20682645420, 20652665127,
  20622049700, 20590796346, 20558902409, 20526365082, 20493181452, 20459348530, 20424863202, 20389722223, 20353922257, 20317459848,
  20280331417, 20242533267, 20204061533, 20164912349, 20125081549, 20084564803, 20043357610, 20001455286, 19958852952, 19915545522,
  19871527687, 19826793901, 19781338362, 19735155058, 19688237592, 19640579242, 19592172932, 19543011196, 19493086139, 19442389393,
  19390912061, 19338644679, 19285577067, 19231698278, 19176996477, 19121458782, 19065071078, 19007817732, 18949681239, 18890641697,
  18830675159, 18770322551, 18709582142, 18648452192, 18586992540, 18525230432, 18463071447, 18400513782, 18337551348, 18274186570,
  18210417589, 18146242525, 18081659477, 18016662138, 17951252959, 17885429979, 17819191217, 17752534671, 17685453795, 17617941960,
  17550006208, 17481653666, 17412863723, 17343629520, 17273967604, 17203871084, 17133342499, 17062403538, 16991018426, 16919180019,
  16846890809, 16774158223, 16700970056, 16627323878, 16553217221, 16478647607, 16403612516, 16328114503, 16252151018, 16175714308,
  16098801717, 16021415833, 15943553968, 15865224041, 15786412671, 15707100870, 15627296578, 15546996910, 15466292560, 15385009224,
  15303227185, 15220943428, 15138154898, 15054858496, 14971051081, 14886729468, 14801890428, 14716524782, 14630635115, 14544218055,
  14457270181, 14369788023, 14281768057, 14193200517, 14104087973, 14014426739, 13924213086, 13833443201, 13742106759, 13650206315,
  13557737900, 13464697454, 13371080866, 13276883955, 13182102473, 13086732100, 12990761517, 12894193192, 12797022582, 12699245063,
  12600855930, 12501850396, 12402311362, 12302307201, 12201656569, 12100369072, 11998424425, 11895817122, 11792556945, 11688622798,
  11584008882, 11478804307, 11372907874, 11266313395, 11159014587, 11051005005, 10942278086, 10832827145, 10722662471, 10611759894,
  10500112284, 10387712315, 10274570534, 10160661252, 10045976669, 9930527484, 9814286749, 9697303646, 9579531306, 9460941462,
  9341525097, 9221272923, 9100175430, 8978243716, 8855446857, 8731774558, 8607216264, 8481761081, 8355420305, 8228159906,
  8099968012, 7970832417, 7840774846, 7709766131, 7577740869, 7444739589, 7310735798, 7175692359, 7039635109, 6902503864,
  6764334023, 6625051164, 6484676461, 6343181093, 6200544207, 6056749860, 5911773745, 5765590349, 5618180736, 5469521231,
  5319587292, 5168355147, 5015792436, 4861895070, 4706607662, 4549898321, 4391733423, 4232077162, 4070891266, 3908135869,
  3743767324, 3577740103, 3410004755, 3240519707, 3069212955, 2896022543, 2720881263, 2543715389, 2364443995, 2182978380,
  1999219657, 1813061876, 1624373464, 1433012859, 1238817192, 1041595853, 841124890, 637130493, 429277302, 217137689,
  0]

private def c172_m0 : List Nat :=
[0, 158180386, 315769455, 472767144, 629173383, 784988099, 940211213, 1094842641, 1248882293, 1402330074,
  1555185882, 1707449609, 1859121140, 2010200353, 2160687119, 2310581299, 2459882747, 2608591307, 2756706832, 2904229184,
  3051158233, 3197493857, 3343235945, 3488384397, 3632939120, 3776900031, 3920267052, 4063040113, 4205219152, 4346804113,
  4487794947, 4628191613, 4767994075, 4907202305, 5045816280, 5183835984, 5321261407, 5458092544, 5594329396, 5729971971,
  5865020280, 5999474342, 6133334179, 6266599818, 6399271293, 6531348643, 6662831911, 6793721145, 6924016397, 7053717723,
  7182825184, 7311338844, 7439258772, 7566585039, 7693317720, 7819456894, 7945002643, 8069955053, 8194314212, 8318080211,
  8441253145, 8563833111, 8685820209, 8807214541, 8928016211, 9048225325, 9167841995, 9286866331, 9405298446, 9523138454,
  9640386471, 9757042614, 9873107002, 9988579755, 10103460993, 10217750839, 10331449415, 10444556845, 10557073253, 10668998763,
  10780333501, 10891077591, 11001231158, 11110794327, 11219767223, 11328149970, 11435942693, 11543145514, 11649758556, 11755781941,
  11861215790, 11966060223, 12070315358, 12173981312, 12277058201, 12379546138, 12481445235, 12582755603, 12683477349, 12783610580,
  12883155402, 12982111924, 13080480253, 13178260492, 13275452741, 13372057095, 13468073648, 13563502489, 13658343702, 13752597370,
  13846263573, 13939342385, 14031833876, 14123738111, 14215055149, 14305785044, 14395927845, 14485483596, 14574452335, 14662834094,
  14750628898, 14837836768, 14924457716, 15010491750, 15095938869, 15180799068, 15265072335, 15348758651, 15431857987, 15514370309,
  15596295572, 15677633724, 15758384705, 15838548445, 15918124865, 15997113876, 16075515381, 16153329272, 16230555432, 16307193731,
  16383244031, 16458706183, 16533580025, 16607865384, 16681562074, 16754669898, 16827188645, 16899118091, 16970457998, 17041208116,
  17111368178, 17180937904, 17249916997, 17318305146, 17386102023, 17453307282, 17519920561, 17585941479, 17651369637, 17716204616,
  17780445978, 17844093264, 17907145994, 17969603666, 18031465754, 18092731707, 18153400951, 18213472884, 18272946878, 18331822275,
  18390098388, 18447774499, 18504849856, 18561323675, 18617195132, 18672463367, 18727127479, 18781186522, 18834639506, 18887485391,
  18939723083, 18991351432, 19042369227, 19092775187, 19142567959, 19191746106, 19240308098, 19288252300, 19335576946, 19382283404,
  19428373023, 19473847135, 19518707054, 19562954434, 19606591077, 19649618227, 19692037109, 19733848907, 19775054811, 19815655994,
  19855653610, 19895048797, 19933842648, 19972036265, 20009630732, 20046627116, 20083026464, 20118829780, 20154038025, 20188652193,
  20222673315, 20256102296, 20288939996, 20321187366, 20352845311, 20383914746, 20414396706, 20444292014, 20473601444, 20502325782,
  20530465852, 20558022402, 20584996162, 20611387843, 20637198137, 20662427719, 20687077273, 20711147465, 20734638912, 20757552213,
  20779887977, 20801646794, 20822829297, 20843436038, 20863467455, 20882924030, 20901806224, 20920115025, 20937850399, 20955012781,
  20971602586, 20987620208, 21003066020, 21017940376, 21032243609, 21045976031, 21059137900, 21071729485, 21083751036, 21095202781,
  21106084927, 21116397658, 21126141102, 21135315399, 21143920669, 21151957008, 21159424490, 21166323128, 21172652951, 21178413963,
  21183606146, 21188229457, 21192283830, 21195769173, 21198685371, 21201032244, 21202809626, 21204017327, 21204655130, 21204722793,
  21204220047, 21203147106, 21201504581, 21199292025, 21196509050, 21193155151, 21189229796, 21184732510, 21179662701, 21174019745,
  21167803540, 21161013396, 21153648592, 21145708374, 21137191955, 21128098515, 21118427199, 21108177217, 21097347643, 21085937515,
  21073945835, 21061371671, 21048213947, 21034471548, 21020143428, 21005228391, 20989725532, 20973633681, 20956951509, 20939677643,
  20921810664, 20903349105, 20884291573, 20864636503, 20844382280, 20823527235, 20802069648, 20780007872, 20757340074, 20734064362,
  20710178783, 20685681523, 20660570608, 20634843696, 20608498693, 20581533365, 20553945273, 20525732144, 20496891368, 20467420556,
  20437316899, 20406577729, 20375200226, 20343181464, 20310518441, 20277208033, 20243246984, 20208631948, 20173359461, 20137425935,
  20100827666, 20063560783, 20025621414, 19987005386, 19947708367, 19907725853, 19867053159, 19825685405, 19783617507, 19740844156,
  19697359811, 19653158674, 19608234740, 19562581620, 19516192601, 19469060620, 19421178226, 19372537540, 19323130214, 19272947373,
  19221979578, 19170216679, 19117647763, 19064261034, 19010043655, 18954981562, 18899059181, 18842259079, 18784561438, 18725942418,
  18666939033, 18607549579, 18547772324, 18487605528, 18427109030, 18366310076, 18305114244, 18243519732, 18181520452, 18119118828,
  18056313001, 17993101090, 17929481196, 17865447010, 17801000984, 17736141158, 17670865549, 17605172156, 17539054434, 17472505752,
  17405533154, 17338143766, 17270316977, 17202045928, 17133347166, 17064213800, 16994648368, 16924672561, 16854250603, 16783375350,
  16712049294, 16640279862, 16568054849, 16495371825, 16422228322, 16348621862, 16274549925, 16200015065, 16125014734, 16049541178,
  15973591741, 15897169011, 15820270299, 15742903526, 15665055309, 15586706662, 15507865523, 15428529009, 15348787812, 15268467629,
  15187648744, 15106328141, 15024502765, 14942169517, 14859325256, 14775966797, 14692090911, 14607688419, 14522761906, 14437307999,
  14351323279, 14264804274, 14177747462, 14090143076, 14001993685, 13913295604, 13824045104, 13734238373, 13643865084, 13552927793,
  13461422532, 13369345240, 13276691805, 13183458048, 13089639720, 12995232501, 12900225071, 12804619900, 12708412444, 12611598079,
  12514172100, 12416129720, 12317553840, 12218512833, 12118825354, 12018501011, 11917519518, 11815875369, 11713578345, 11610607352,
  11506956590, 11402715169, 11297781890, 11192150565, 11085814911, 10978768483, 10871004718, 10762516930, 10653315410, 10543375986,
  10432691529, 10321254714, 10209076087, 10096129959, 9982408530, 9867922498, 9752644916, 9636624967, 9519815780, 9402189090,
  9283735879, 9164446858, 9044312519, 8923343959, 8801510253, 8678801108, 8555205968, 8430713938, 8305336315, 8179039069,
  8051810328, 7923637887, 7794543470, 7664497908, 7533435800, 7401397674, 7268357037, 7134276752, 6999182656, 6863014564,
  6725807876, 6587488171, 6448076621, 6307544407, 6165870674, 6023039481, 5879026520, 5733806278, 5587359819, 5439663468,
  5290692682, 5140423691, 4988824134, 4835889922, 4681565667, 4525819480, 4368617735, 4209924628, 4049701885, 3887909642,
  3724504251, 3559440184, 3392667989, 3224146095, 3053802497, 2881575238, 2707397112, 2531194391, 2352886151, 2172383690,
  1989588121, 1804393493, 1616668235, 1426270784, 1233038270, 1036780085, 837272275, 634241032, 427350995, 216174536,
  0]

private def c172_out : List Nat :=
[0, 158179182, 315767053, 472763548, 629168599, 784982132, 940204068, 1094834323, 1248872807, 1402319425,
  1555174076, 1707436651, 1859107036, 2010185109, 2160670739, 2310563790, 2459864114, 2608571556, 2756685968, 2904207212,
  3051135158, 3197469685, 3343210682, 3488358048, 3632911692, 3776871529, 3920237481, 4063009479, 4205187461, 4346771370,
  4487761159, 4628156785, 4767958213, 4907165415, 5045778368, 5183797055, 5321221467, 5458051599, 5594287452, 5729929033,
  5864976355, 5999429435, 6133288296, 6266552966, 6399223478, 6531299870, 6662782187, 6793670475, 6923964787, 7053665179,
  7182771712, 7311284450, 7439203462, 7566528819, 7693260596, 7819398872, 7944943730, 8069895254, 8194253534, 8318018660,
  8441190727, 8563769832, 8685756075, 8807149558, 8927950385, 9048158662, 9167774501, 9286798013, 9405229310, 9523068506,
  9640315717, 9756971060, 9873034654, 9988506619, 10103387076, 10217676147, 10331373954, 10444480621, 10556996272, 10668921032,
  10780255025, 10890998376, 11001151211, 11110713654, 11219685830, 11328067864, 11435859879, 11543061999, 11649674346, 11755697042,
  11861130208, 11965973964, 12070228428, 12173893718, 12276969948, 12379457233, 12481355685, 12582665413, 12683386526, 12783519130,
  12883063331, 12982019238, 13080386958, 13178166594, 13275358246, 13371962010, 13467977979, 13563406241, 13658246882, 13752499984,
  13846165627, 13939243886, 14031734830, 14123638523, 14214955025, 14305684391, 14395826669, 14485381903, 14574350131, 14662731385,
  14750525690, 14837733067, 14924353528, 15010387081, 15095833726, 15180693457, 15264966262, 15348652121, 15431751007, 15514262884,
  15596187708, 15677525428, 15758275982, 15838439301, 15918015306, 15997003909, 16075405012, 16153218507, 16230444276, 16307082190,
  16383132111, 16458593890, 16533467365, 16607752363, 16681448698, 16754556172, 16827074575, 16899003683, 16970343259, 17041093051,
  17111252793, 17180822205, 17249800990, 17318188837, 17385985417, 17453190385, 17519803379, 17585824018, 17651251903, 17716086615,
  17780327715, 17843974745, 17907027225, 17969484652, 18031346501, 18092612221, 18153281238, 18213352949, 18272826727, 18331701913,
  18389977821, 18447653733, 18504728897, 18561202528, 18617073803, 18672341862, 18727005803, 18781064681, 18834517505, 18887363235,
  18939600778, 18991228984, 19042246641, 19092652469, 19142445114, 19191623140, 19240185016, 19288129107, 19335453648, 19382160006,
  19428249531, 19473723554, 19518583389, 19562830690, 19606467260, 19649494342, 19691913162, 19733724903, 19774930755, 19815531890,
  19855529464, 19894924614, 19933718433, 19971912023, 20009506468, 20046502834, 20082902170, 20118705479, 20153913721, 20188527891,
  20222549020, 20255978013, 20288815729, 20321063120, 20352721091, 20383790556, 20414272552, 20444167899, 20473477374, 20502201761,
  20530341885, 20557898493, 20584872315, 20611264063, 20637074429, 20662304086, 20686953720, 20711023996, 20734515532, 20757428926,
  20779764787, 20801523705, 20822706314, 20843313165, 20863344696, 20882801389, 20901683706, 20919992633, 20937728138, 20954890655,
  20971480598, 20987498362, 21002944321, 21017818828, 21032122216, 21045854797, 21059016828, 21071608579, 21083630300, 21095082219,
  21105964542, 21116277455, 21126021084, 21135195570, 21143801032, 21151837567, 21159305249, 21166204091, 21172534121, 21178295344,
  21183487741, 21188111270, 21192165864, 21195651432, 21198567859, 21200914964, 21202692581, 21203900521, 21204538566, 21204606474,
  21204103977, 21203031288, 21201389019, 21199176722, 21196394009, 21193040376, 21189115289, 21184618275, 21179548741, 21173906063,
  21167690139, 21160900280, 21153535764, 21145595837, 21137079712, 21127986569, 21118315553, 21108065874, 21097236606, 21085826788,
  21073835420, 21061261571, 21048104165, 21034362087, 21020034291, 21005119581, 20989617052, 20973525534, 20956843698, 20939570171,
  20921703533, 20903242318, 20884185133, 20864530413, 20844276542, 20823421853, 20801964624, 20779903209, 20757235775, 20733960429,
  20710075219, 20685578330, 20660467789, 20634741253, 20608396630, 20581431684, 20553843977, 20525631236, 20496790850, 20467320430,
  20437217168, 20406478396, 20375101293, 20343082933, 20310420315, 20277110314, 20243149675, 20208535051, 20173262978, 20137329869,
  20100732019, 20063465558, 20025526613, 19986911012, 19947614422, 19907632339, 19866960079, 19825592761, 19783525300, 19740752389,
  19697268486, 19653067793, 19608144305, 19562491633, 19516103065, 19468971538, 19421089600, 19372449372, 19323042506, 19272860127,
  19221892796, 19170130363, 19117561916, 19064175657, 19009958750, 18954897131, 18898975227, 18842175604, 18784478444, 18725859907,
  18666857005, 18607468033, 18547691260, 18487524946, 18427028930, 18366230458, 18305035109, 18243441080, 18181442282, 18119041140,
  18056235795, 17993024367, 17929404955, 17865371252, 17800925709, 17736066365, 17670791239, 17605098329, 17538981089, 17472432890,
  17405460774, 17338071868, 17270245561, 17201974994, 17133276714, 17064143830, 16994578881, 16924603557, 16854182081, 16783307310,
  16711981736, 16640212786, 16567988255, 16495305714, 16422162693, 16348556715, 16274485260, 16199950883, 16124951035, 16049477962,
  15973529008, 15897106760, 15820208531, 15742842240, 15664994506, 15586646341, 15507805685, 15428469653, 15348728939, 15268409239,
  15187590836, 15106270716, 15024445822, 14942113056, 14859269277, 14775911301, 14692035897, 14607633888, 14522707857, 14437254433,
  14351270195, 14264751673, 14177695343, 14090091440, 14001942532, 13913244934, 13823994917, 13734188668, 13643815862, 13552879054,
  13461374275, 13369297466, 13276644514, 13183411239, 13089593393, 12995186656, 12900179709, 12804575020, 12708368046, 12611554163,
  12514128666, 12416086768, 12317511371, 12218470846, 12118783850, 12018459989, 11917478979, 11815835313, 11713538772, 11610568262,
  11506917983, 11402677045, 11297744248, 11192113406, 11085778234, 10978732288, 10870969005, 10762481700, 10653280662, 10543341721,
  10432657747, 10321221415, 10209043270, 10096097624, 9982376677, 9867891128, 9752614029, 9636594562, 9519785858, 9402159650,
  9283706922, 9164418384, 9044284527, 8923316449, 8801483226, 8678774563, 8555179905, 8430688358, 8305311218, 8179014455,
  8051786197, 7923614239, 7794520304, 7664475225, 7533413600, 7401375957, 7268335802, 7134255999, 6999162385, 6862994776,
  6725788571, 6587469348, 6448058281, 6307526549, 6165853299, 6023022589, 5879010111, 5733790351, 5587344375, 5439648507,
  5290678204, 5140409695, 4988810621, 4835876892, 4681553120, 4525807415, 4368606153, 4209913528, 4049691268, 3887899508,
  3724494600, 3559431015, 3392659303, 3224137891, 3053794775, 2881567999, 2707390355, 2531188117, 2352880359, 2172378380,
  1989583294, 1804389149, 1616664373, 1426267405, 1233035374, 1036777672, 837270345, 634239584, 427350030, 216174053,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 530 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 400 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 95371506 96110820 1000000 tailC_130_1024 400 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 258722351977 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    258722351977 * 739314 ^ 80 ≤ 9 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 9 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 530, (runPrimalTours 530 130 1024 80 (gsInitList180 530)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 530) (b := 130) (epsP := 1024) (s_sub_b := 400) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 95371506) (bp := 96110820) (p := 739314) (q := 1000000)
    (D := 1000000000) (A := 258722351977) (B := 9) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 530 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 360) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 530 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 359) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 530 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 358) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 530 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 358) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 530 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 530 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 530 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 530 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 530 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 530 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 530 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 530 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 158179177 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 530 W14_D_FIN W14_EPS_172 (runCone 530 w14OuterCone c172_out) = 158179177 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 158179177 D24 (1115092 * 1115092) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 530 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 530 530 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 530 530 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 530, (gsSchedUQ24_180 530 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 530 w14OuterStages = (runPrimalTours 530 172 W14_EPS_172 24 (runPrimalTours 530 171 W14_EPS_172 1 (runPrimalTours 530 170 W14_EPS_172 7 (runPrimalTours 530 130 W14_EPS_PRE 80 (gsInitList180 530))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 530 w14OuterStages = (runPrimalTours 530 172 44000 24 (runPrimalTours 530 171 44000 1 (runPrimalTours 530 170 44000 7 (runPrimalTours 530 130 1024 80 (gsInitList180 530))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 530, (runPrimalTours 530 170 44000 7 (runPrimalTours 530 130 1024 80 (gsInitList180 530))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 530, (runPrimalTours 530 171 44000 1 (runPrimalTours 530 170 44000 7 (runPrimalTours 530 130 1024 80 (gsInitList180 530)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 530 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 530) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 530) (le_refl 530)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 530) (le_refl 530)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 158179177 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 530 W14_D_FIN W14_EPS_172
            (runCone 530 w14OuterCone (gsSchedUQ24_180 530 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 530 W14_D_FIN W14_EPS_172 (runCone 530 w14OuterCone c172_out) := hmono_n
      _ = 158179177 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((158179177 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1115092 * 1115092 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
