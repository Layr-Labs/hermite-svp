import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 458` Hermite Multiplier (`gamma = 593693 / 10000 = 59.369300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `137028805` (`gamma_exact = 59.369262 <= 59.369300`).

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
def W14_GAMMA_NUM : Nat := 593693
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 23 W14_EPS_172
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
[0, 1154330816, 2303609856, 3447837120, 4587012608, 5721136320, 6850208256, 7974228416, 9093196800, 10207113408,
  11315978240, 12419791296, 13518552576, 14612262080, 15700919808, 16784525760, 17863079936, 18936582336, 20005032960, 21068431808,
  22126778880, 23180074176, 24228317696, 25271509440, 26309649408, 27342737600, 28370774016, 29393758656, 30411691520, 31424572608,
  32432401920, 33435179456, 34432905216, 35425579200, 36413201408, 37395771840, 38373290496, 39345757376, 40313172480, 41275535808,
  42232847360, 43185107136, 44132315136, 45074471360, 46011575808, 46943628480, 47870629376, 48792578496, 49709475840, 50621321408,
  51528115200, 52429857216, 53326547456, 54218185920, 55104772608, 55986307520, 56862790656, 57734222016, 58600601600, 59461929408,
  60318205440, 61169429696, 62015602176, 62856722880, 63692791808, 64523808960, 65349774336, 66170687936, 66986549760, 67797359808,
  68603118080, 69403824576, 70199479296, 70990082240, 71775633408, 72556132800, 73331580416, 74101976256, 74867320320, 75627612608,
  76382853120, 77133041856, 77878178816, 78618264000, 79353297408, 80083279040, 80808208896, 81528086976, 82242913280, 82952687808,
  83657410560, 84357081536, 85051700736, 85741268160, 86425783808, 87105247680, 87779659776, 88449020096, 89113328640, 89772585408,
  90426790400, 91075943616, 91720045056, 92359094720, 92993092608, 93622038720, 94245933056, 94864775616, 95478566400, 96087305408,
  96690992640, 97289628096, 97883211776, 98471743680, 99055223808, 99633652160, 100207028736, 100775353536, 101338626560, 101896847808,
  102450017280, 102998134976, 103541200896, 104079215040, 104612177408, 105140088000, 105662946816, 106180753856, 106693509120, 107201212608,
  107703864320, 108201464256, 108694012416, 109181508800, 109663953408, 110141346240, 110613687296, 111080976576, 111543214080, 112000399808,
  112452533760, 112899615936, 113341646336, 113778624960, 114210551808, 114637426880, 115059250176, 115476021696, 115887741440, 116294409408,
  116696025600, 117092590016, 117484102656, 117870563520, 118251972608, 118628329920, 118999635456, 119365889216, 119727091200, 120083241408,
  120434339840, 120780386496, 121121381376, 121457324480, 121788215808, 122114055360, 122434843136, 122750579136, 123061263360, 123366895808,
  123667476480, 123963005376, 124253482496, 124538907840, 124819281408, 125094603200, 125364873216, 125630091456, 125890257920, 126145372608,
  126395435520, 126640446656, 126880406016, 127115313600, 127345169408, 127569973440, 127789725696, 128004426176, 128214074880, 128418671808,
  128618216960, 128812710336, 129002151936, 129186541760, 129365879808, 129540166080, 129709400576, 129873583296, 130032714240, 130186793408,
  130335820800, 130479796416, 130618720256, 130752592320, 130881412608, 131005181120, 131123897856, 131237562816, 131346176000, 131449737408,
  131548247040, 131641704896, 131730110976, 131813465280, 131891767808, 131965018560, 132033217536, 132096364736, 132154460160, 132207503808,
  132255495680, 132298435776, 132336324096, 132369160640, 132396945408, 132419678400, 132437359616, 132449989056, 132457566720, 132460092608,
  132457566720, 132449989056, 132437359616, 132419678400, 132396945408, 132369160640, 132336324096, 132298435776, 132255495680, 132207503808,
  132154460160, 132096364736, 132033217536, 131965018560, 131891767808, 131813465280, 131730110976, 131641704896, 131548247040, 131449737408,
  131346176000, 131237562816, 131123897856, 131005181120, 130881412608, 130752592320, 130618720256, 130479796416, 130335820800, 130186793408,
  130032714240, 129873583296, 129709400576, 129540166080, 129365879808, 129186541760, 129002151936, 128812710336, 128618216960, 128418671808,
  128214074880, 128004426176, 127789725696, 127569973440, 127345169408, 127115313600, 126880406016, 126640446656, 126395435520, 126145372608,
  125890257920, 125630091456, 125364873216, 125094603200, 124819281408, 124538907840, 124253482496, 123963005376, 123667476480, 123366895808,
  123061263360, 122750579136, 122434843136, 122114055360, 121788215808, 121457324480, 121121381376, 120780386496, 120434339840, 120083241408,
  119727091200, 119365889216, 118999635456, 118628329920, 118251972608, 117870563520, 117484102656, 117092590016, 116696025600, 116294409408,
  115887741440, 115476021696, 115059250176, 114637426880, 114210551808, 113778624960, 113341646336, 112899615936, 112452533760, 112000399808,
  111543214080, 111080976576, 110613687296, 110141346240, 109663953408, 109181508800, 108694012416, 108201464256, 107703864320, 107201212608,
  106693509120, 106180753856, 105662946816, 105140088000, 104612177408, 104079215040, 103541200896, 102998134976, 102450017280, 101896847808,
  101338626560, 100775353536, 100207028736, 99633652160, 99055223808, 98471743680, 97883211776, 97289628096, 96690992640, 96087305408,
  95478566400, 94864775616, 94245933056, 93622038720, 92993092608, 92359094720, 91720045056, 91075943616, 90426790400, 89772585408,
  89113328640, 88449020096, 87779659776, 87105247680, 86425783808, 85741268160, 85051700736, 84357081536, 83657410560, 82952687808,
  82242913280, 81528086976, 80808208896, 80083279040, 79353297408, 78618264000, 77878178816, 77133041856, 76382853120, 75627612608,
  74867320320, 74101976256, 73331580416, 72556132800, 71775633408, 70990082240, 70199479296, 69403824576, 68603118080, 67797359808,
  66986549760, 66170687936, 65349774336, 64523808960, 63692791808, 62856722880, 62015602176, 61169429696, 60318205440, 59461929408,
  58600601600, 57734222016, 56862790656, 55986307520, 55104772608, 54218185920, 53326547456, 52429857216, 51528115200, 50621321408,
  49709475840, 48792578496, 47870629376, 46943628480, 46011575808, 45074471360, 44132315136, 43185107136, 42232847360, 41275535808,
  40313172480, 39345757376, 38373290496, 37395771840, 36413201408, 35425579200, 34432905216, 33435179456, 32432401920, 31424572608,
  30411691520, 29393758656, 28370774016, 27342737600, 26309649408, 25271509440, 24228317696, 23180074176, 22126778880, 21068431808,
  20005032960, 18936582336, 17863079936, 16784525760, 15700919808, 14612262080, 13518552576, 12419791296, 11315978240, 10207113408,
  9093196800, 7974228416, 6850208256, 5721136320, 4587012608, 3447837120, 2303609856, 1154330816, 0]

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
[0, 165642072, 330564519, 494767370, 658250658, 821014415, 983058674, 1144383470, 1304988839, 1464874816,
  1624041438, 1782488743, 1940216769, 2097225554, 2253515138, 2409085559, 2563936858, 2718069074, 2871482247, 3024176418,
  3176151625, 3327407909, 3477945309, 3627763864, 3776863612, 3925244591, 4072906838, 4219850390, 4366075281, 4511581546,
  4656369218, 4800438328, 4943788906, 5086420980, 5228334577, 5369529722, 5510006437, 5649764742, 5788804655, 5927126190,
  6064729360, 6201614175, 6337780640, 6473228758, 6607958527, 6741969943, 6875262997, 7007837676, 7139693961, 7270831830,
  7401251256, 7530952205, 7659934639, 7788198512, 7915743774, 8042570367, 8168678226, 8294067279, 8418737445, 8542688637,
  8665920757, 8788433700, 8910227349, 9031301578, 9151656250, 9271291216, 9390206314, 9508401370, 9625876195, 9742630586,
  9858664322, 9973977164, 10088568892, 10202439305, 10315588218, 10428015462, 10539720885, 10650704350, 10760965741, 10870504953,
  10979321895, 11087416491, 11194788679, 11301438410, 11407365649, 11512570374, 11617052575, 11720812253, 11823849423, 11926164110,
  12027756349, 12128626187, 12228773681, 12328198898, 12426901913, 12524882811, 12622141686, 12718678641, 12814493785, 12909587235,
  13003959116, 13097609560, 13190538705, 13282746696, 13374233684, 13464999824, 13555045277, 13644370209, 13732974790, 13820859195,
  13908023601, 13994468190, 14080193151, 14165198687, 14249485000, 14333052296, 14415900780, 14498030658, 14579442136, 14660135420,
  14740110716, 14819368233, 14897908179, 14975730760, 15052836179, 15129224637, 15204896332, 15279851459, 15354090208, 15427612768,
  15500419321, 15572510045, 15643885114, 15714544696, 15784488953, 15853718041, 15922232110, 15990031306, 16057115769, 16123485629,
  16189141009, 16254082022, 16318308772, 16381821355, 16444619855, 16506704347, 16568074894, 16628731547, 16688674346, 16747903319,
  16806418480, 16864219830, 16921307357, 16977681036, 17033340823, 17088286661, 17142518475, 17196036174, 17248839650, 17300928774,
  17352303402, 17402963367, 17452908483, 17502138543, 17550653318, 17598452557, 17645535984, 17691903299, 17737554176, 17782488263,
  17826705180, 17870204520, 17912985844, 17955048685, 17996392542, 18037016881, 18076921133, 18116104692, 18154566914, 18192307113,
  18229324563, 18265618492, 18301188084, 18336032473, 18370150742, 18403541920, 18436204979, 18468138829, 18499342317, 18529814221,
  18559553244, 18588558012, 18616827065, 18644358853, 18671151724, 18697203917, 18722513551, 18747078609, 18770896921, 18793966143,
  18816283720, 18837851776, 18858672478, 18878747874, 18898079851, 18916670341, 18934521240, 18951635127, 18968013220, 18983657346,
  18998569294, 19012750816, 19026203627, 19038929404, 19050929788, 19062206381, 19072760703, 19082594281, 19091708606, 19100105130,
  19107785268, 19114750397, 19121001808, 19126540802, 19131368641, 19135486549, 19138895712, 19141597227, 19143592202, 19144881707,
  19145466771, 19145348384, 19144527497, 19143005020, 19140781824, 19137858685, 19134236393, 19129915697, 19124897304, 19119181880,
  19112770049, 19105663068, 19097862709, 19089369338, 19080183390, 19070305142, 19059734825, 19048472745, 19036519043, 19023873814,
  19010537839, 18996511113, 18981793584, 18966385152, 18950285669, 18933494937, 18916012708, 18897838816, 18878972910, 18859414586,
  18839163388, 18818218945, 18796580690, 18774248001, 18751220344, 18727496980, 18703077556, 18677961361, 18652147471, 18625634900,
  18598422599, 18570509454, 18541894445, 18512576321, 18482553763, 18451825380, 18420389708, 18388245383, 18355390787, 18321824226,
  18287543923, 18252548283, 18216835500, 18180403277, 18143249648, 18105372458, 18066769283, 18027437916, 17987375705, 17946580292,
  17905048762, 17862778388, 17819766242, 17776009257, 17731504268, 17686247949, 17640236802, 17593467210, 17545935404, 17497637454,
  17448569279, 17398726579, 17348105058, 17296700026, 17244506585, 17191519616, 17137733765, 17083143426, 17027742728, 16971525512,
  16914485317, 16856615351, 16797908556, 16738357375, 16677953835, 16616689508, 16554555465, 16491542225, 16427639700, 16362837121,
  16297122991, 16230484892, 16162909418, 16094382018, 16024886795, 15954406264, 15882920982, 15810409106, 15736845726, 15662201144,
  15587080914, 15511492958, 15435423897, 15358854746, 15281793448, 15204237121, 15126276461, 15047737167, 14968699525, 14889160524,
  14809117110, 14728566189, 14647504622, 14565929228, 14483836780, 14401218104, 14318075786, 14234406459, 14150206705, 14065473058,
  13980201997, 13894383761, 13808020922, 13721109798, 13633646664, 13545627712, 13457042620, 13367893947, 13278177729, 13187889910,
  13097026382, 13005582970, 12913555431, 12820939448, 12727723707, 12633910681, 12539495833, 12444474543, 12348842111, 12252593756,
  12155812384, 12058566373, 11960674384, 11862146030, 11762961032, 11663113890, 11562614391, 11461441447, 11359589264, 11257146960,
  11154013341, 11050182227, 10945647342, 10840402249, 10734440392, 10627755093, 10520356650, 10412220901, 10303340724, 10193708803,
  10083335692, 9972195712, 9860281073, 9747602482, 9634133002, 9519921826, 9404922095, 9289105554, 9172463197, 9054985746,
  8936663705, 8817508184, 8697488271, 8576593686, 8454813887, 8332137995, 8208577321, 8084097850, 7958687727, 7832334763,
  7705060700, 7576836388, 7447596444, 7317381416, 7186164832, 7053909576, 6920641509, 6786300470, 6650921883, 6514431352,
  6376850079, 6238149272, 6098308108, 5957310678, 5815132708, 5671748721, 5527139819, 5381282368, 5234151869, 5085724596,
  4935968240, 4784878763, 4632400835, 4478502628, 4323150582, 4166308964, 4007939579, 3848002648, 3686454615, 3523250055,
  3358339629, 3191681891, 3023204977, 2852847088, 2680541197, 2506213781, 2329784151, 2151163881, 1970254411, 1786950179,
  1601120091, 1412623183, 1221297351, 1026953011, 829367641, 628269581, 423327052, 214119589, 0]

private def eVec130 : List Nat :=
[0, 10557269, 21069418, 31536105, 41956996, 52331757, 62660061, 72941583, 83176000, 93362998,
  103502261, 113593481, 123636351, 133630569, 143575837, 153471860, 163318346, 173115009, 182861564, 192557731,
  202203234, 211797801, 221341161, 230833050, 240273205, 249661369, 258997285, 268280704, 277511376, 286689059,
  295813512, 304884496, 313901780, 322865132, 331774326, 340629139, 349429351, 358174745, 366865109, 375500233,
  384079910, 392603939, 401072119, 409484254, 417840152, 426139623, 434382480, 442568541, 450697626, 458769558,
  466784163, 474741273, 482640719, 490482339, 498265971, 505991458, 513658645, 521267381, 528817518, 536308911,
  543741418, 551114899, 558429218, 565684243, 572879842, 580015890, 587092260, 594108834, 601065490, 607962115,
  614798596, 621574821, 628290688, 634946096, 641540952, 648075165, 654548651, 660961331, 667313130, 673603979,
  679833812, 686002568, 692110191, 698156630, 704141838, 710065771, 715928391, 721729664, 727469560, 733148051,
  738765118, 744320740, 749814905, 755247601, 760618822, 765928566, 771176833, 776363628, 781488958, 786552836,
  791555277, 796496298, 801375923, 806194175, 810951083, 815646679, 820280997, 824854076, 829365956, 833816680,
  838206296, 842534854, 846802405, 851009006, 855154713, 859239589, 863263696, 867227101, 871129872, 874972081,
  878753800, 882475107, 886136080, 889736800, 893277349, 896757815, 900178283, 903538845, 906839592, 910080619,
  913262022, 916383900, 919446352, 922449482, 925393393, 928278193, 931103988, 933870889, 936579008, 939228459,
  941819355, 944351816, 946825958, 949241903, 951599771, 953899688, 956141777, 958326165, 960452979, 962522351,
  964534409, 966489286, 968387117, 970228035, 972012177, 973739680, 975410683, 977025327, 978583751, 980086099,
  981532513, 982923138, 984258121, 985537606, 986761743, 987930680, 989044567, 990103553, 991107792, 992057434,
  992952635, 993793548, 994580327, 995313130, 995992113, 996617433, 997189249, 997707720, 998173005, 998585265,
  998944661, 999251355, 999505509, 999707287, 999856852, 999954368, 1000000000, 999993914, 999936274, 999827249,
  999667004, 999455706, 999193525, 998880627, 998517182, 998103359, 997639326, 997125255, 996561314, 995947675,
  995284509, 994572196, 993811115, 993001640, 992144144, 991238997, 990286564, 989287210, 988241295, 987149178,
  986011214, 984827756, 983599154, 982325754, 981007902, 979645940, 978240206, 976791038, 975298770, 973763732,
  972186255, 970566665, 968905285, 967202437, 965458440, 963673610, 961848262, 959982708, 958077256, 956132214,
  954147885, 952124573, 950062577, 947962195, 945823721, 943647450, 941433671, 939182674, 936894744, 934570166,
  932209221, 929812189, 927379349, 924910975, 922407340, 919868716, 917295373, 914687576, 912045592, 909369683,
  906660110, 903917132, 901141005, 898331986, 895490327, 892616279, 889710092, 886772011, 883802284, 880801153,
  877768859, 874705643, 871611743, 868487393, 865332830, 862148284, 858933988, 855690168, 852417054, 849114869,
  845783838, 842424182, 839036122, 835619877, 832175662, 828703693, 825204184, 821677347, 818123391, 814542525,
  810934957, 807300892, 803640533, 799954082, 796241742, 792503709, 788740184, 784951360, 781137434, 777298597,
  773435042, 769546960, 765634537, 761697962, 757737421, 753753098, 749745175, 745713835, 741659258, 737581621,
  733481103, 729357880, 725212126, 721044015, 716853718, 712641407, 708407250, 704151415, 699874070, 695575380,
  691255509, 686914620, 682552874, 678170433, 673767455, 669344098, 664900519, 660436873, 655953316, 651449999,
  646927076, 642384696, 637823010, 633242166, 628642312, 624023593, 619386155, 614730142, 610055696, 605362960,
  600670224, 595977488, 591284752, 586592016, 581899280, 577206544, 572513808, 567821072, 563128336, 558435600,
  553742864, 549050128, 544357392, 539664656, 534971920, 530279184, 525586448, 520893712, 516200976, 511508240,
  506815504, 502122768, 497430032, 492737296, 488044560, 483351824, 478659088, 473966352, 469273616, 464580880,
  459888144, 455195408, 450502672, 445809936, 441117200, 436424464, 431731728, 427038992, 422346256, 417653520,
  412960784, 408268048, 403575312, 398882576, 394189840, 389497104, 384804368, 380111632, 375418896, 370726160,
  366033424, 361340688, 356647952, 351955216, 347262480, 342569744, 337877008, 333184272, 328491536, 323798800,
  319106064, 314413328, 309720592, 305027856, 300335120, 295642384, 290949648, 286256912, 281564176, 276871440,
  272178704, 267485968, 262793232, 258100496, 253407760, 248715024, 244022288, 239329552, 234636816, 229944080,
  225251344, 220558608, 215865872, 211173136, 206480400, 201787664, 197094928, 192402192, 187709456, 183016720,
  178323984, 173631248, 168938512, 164245776, 159553040, 154860304, 150167568, 145474832, 140782096, 136089360,
  131396624, 126703888, 122011152, 117318416, 112625680, 107932944, 103240208, 98547472, 93854736, 89162000,
  84469264, 79776528, 75083792, 70391055, 65698318, 61005581, 56312844, 51620107, 46927370, 42234633,
  37541896, 32849159, 28156422, 23463685, 18770948, 14078211, 9385474, 4692737, 0]

private def u130 : List Nat :=
[0, 165642073, 330564520, 494767371, 658250659, 821014416, 983058675, 1144383471, 1304988840, 1464874817,
  1624041439, 1782488744, 1940216770, 2097225555, 2253515139, 2409085560, 2563936859, 2718069075, 2871482248, 3024176419,
  3176151627, 3327407911, 3477945311, 3627763866, 3776863614, 3925244593, 4072906840, 4219850392, 4366075283, 4511581548,
  4656369220, 4800438330, 4943788908, 5086420982, 5228334579, 5369529724, 5510006439, 5649764744, 5788804657, 5927126192,
  6064729362, 6201614177, 6337780643, 6473228761, 6607958530, 6741969946, 6875263000, 7007837679, 7139693964, 7270831833,
  7401251259, 7530952208, 7659934642, 7788198515, 7915743777, 8042570370, 8168678229, 8294067282, 8418737448, 8542688640,
  8665920760, 8788433703, 8910227352, 9031301581, 9151656253, 9271291219, 9390206317, 9508401373, 9625876199, 9742630590,
  9858664326, 9973977168, 10088568896, 10202439309, 10315588222, 10428015466, 10539720889, 10650704354, 10760965745, 10870504957,
  10979321899, 11087416495, 11194788683, 11301438414, 11407365653, 11512570378, 11617052579, 11720812257, 11823849427, 11926164114,
  12027756353, 12128626191, 12228773685, 12328198902, 12426901917, 12524882815, 12622141690, 12718678645, 12814493789, 12909587239,
  13003959120, 13097609564, 13190538710, 13282746701, 13374233689, 13464999829, 13555045282, 13644370214, 13732974795, 13820859200,
  13908023606, 13994468195, 14080193156, 14165198692, 14249485005, 14333052301, 14415900785, 14498030663, 14579442141, 14660135425,
  14740110721, 14819368238, 14897908184, 14975730765, 15052836184, 15129224642, 15204896337, 15279851464, 15354090213, 15427612773,
  15500419326, 15572510050, 15643885119, 15714544701, 15784488958, 15853718046, 15922232115, 15990031311, 16057115774, 16123485634,
  16189141014, 16254082027, 16318308777, 16381821360, 16444619860, 16506704352, 16568074899, 16628731552, 16688674351, 16747903324,
  16806418485, 16864219835, 16921307362, 16977681041, 17033340828, 17088286666, 17142518480, 17196036179, 17248839655, 17300928779,
  17352303407, 17402963372, 17452908488, 17502138548, 17550653323, 17598452562, 17645535989, 17691903304, 17737554181, 17782488268,
  17826705185, 17870204525, 17912985849, 17955048690, 17996392547, 18037016886, 18076921138, 18116104697, 18154566919, 18192307118,
  18229324568, 18265618497, 18301188089, 18336032478, 18370150747, 18403541925, 18436204984, 18468138834, 18499342322, 18529814226,
  18559553249, 18588558017, 18616827070, 18644358858, 18671151729, 18697203922, 18722513556, 18747078614, 18770896926, 18793966148,
  18816283725, 18837851781, 18858672483, 18878747879, 18898079856, 18916670346, 18934521245, 18951635132, 18968013225, 18983657351,
  18998569299, 19012750821, 19026203632, 19038929409, 19050929793, 19062206386, 19072760708, 19082594286, 19091708611, 19100105135,
  19107785273, 19114750402, 19121001813, 19126540807, 19131368646, 19135486554, 19138895717, 19141597232, 19143592207, 19144881712,
  19145466776, 19145348389, 19144527502, 19143005025, 19140781829, 19137858690, 19134236398, 19129915702, 19124897309, 19119181885,
  19112770054, 19105663073, 19097862714, 19089369343, 19080183395, 19070305147, 19059734830, 19048472750, 19036519048, 19023873819,
  19010537844, 18996511118, 18981793589, 18966385157, 18950285674, 18933494942, 18916012713, 18897838821, 18878972915, 18859414591,
  18839163393, 18818218950, 18796580695, 18774248006, 18751220349, 18727496985, 18703077561, 18677961366, 18652147476, 18625634905,
  18598422604, 18570509459, 18541894450, 18512576326, 18482553768, 18451825385, 18420389713, 18388245388, 18355390792, 18321824231,
  18287543928, 18252548288, 18216835505, 18180403281, 18143249652, 18105372462, 18066769287, 18027437920, 17987375709, 17946580296,
  17905048766, 17862778392, 17819766246, 17776009261, 17731504272, 17686247953, 17640236806, 17593467214, 17545935408, 17497637458,
  17448569283, 17398726583, 17348105062, 17296700030, 17244506589, 17191519620, 17137733769, 17083143430, 17027742732, 16971525516,
  16914485321, 16856615355, 16797908560, 16738357379, 16677953839, 16616689512, 16554555469, 16491542229, 16427639704, 16362837125,
  16297122995, 16230484896, 16162909422, 16094382022, 16024886799, 15954406268, 15882920986, 15810409110, 15736845730, 15662201148,
  15587080918, 15511492961, 15435423900, 15358854749, 15281793451, 15204237124, 15126276464, 15047737170, 14968699528, 14889160527,
  14809117113, 14728566192, 14647504625, 14565929231, 14483836783, 14401218107, 14318075789, 14234406462, 14150206708, 14065473061,
  13980202000, 13894383764, 13808020925, 13721109801, 13633646667, 13545627715, 13457042623, 13367893950, 13278177732, 13187889913,
  13097026385, 13005582973, 12913555434, 12820939451, 12727723710, 12633910684, 12539495836, 12444474546, 12348842114, 12252593759,
  12155812387, 12058566376, 11960674387, 11862146032, 11762961034, 11663113892, 11562614393, 11461441449, 11359589266, 11257146962,
  11154013343, 11050182229, 10945647344, 10840402251, 10734440394, 10627755095, 10520356652, 10412220903, 10303340726, 10193708805,
  10083335694, 9972195714, 9860281075, 9747602484, 9634133004, 9519921828, 9404922097, 9289105556, 9172463199, 9054985748,
  8936663707, 8817508186, 8697488273, 8576593688, 8454813889, 8332137997, 8208577323, 8084097852, 7958687729, 7832334765,
  7705060702, 7576836390, 7447596446, 7317381418, 7186164834, 7053909578, 6920641510, 6786300471, 6650921884, 6514431353,
  6376850080, 6238149273, 6098308109, 5957310679, 5815132709, 5671748722, 5527139820, 5381282369, 5234151870, 5085724597,
  4935968241, 4784878764, 4632400836, 4478502629, 4323150583, 4166308965, 4007939580, 3848002649, 3686454616, 3523250056,
  3358339630, 3191681892, 3023204978, 2852847089, 2680541198, 2506213782, 2329784152, 2151163882, 1970254412, 1786950180,
  1601120092, 1412623184, 1221297352, 1026953012, 829367642, 628269582, 423327053, 214119590, 0]

private def c172_m0 : List Nat :=
[0, 137030645, 273469772, 409317502, 544573958, 679239263, 813313541, 946796917, 1079689516, 1211991462,
  1343702881, 1474823897, 1605354635, 1735295220, 1864645775, 1993406424, 2121577290, 2249158494, 2376150157, 2502552398,
  2628365336, 2753589089, 2878223771, 3002269497, 3125726378, 3248594525, 3370874045, 3492565045, 3613667630, 3734181911,
  3854107993, 3973445980, 4092195972, 4210358064, 4327932350, 4444918918, 4561317853, 4677129238, 4792353153, 4906989672,
  5021038864, 5134500795, 5247375523, 5359663103, 5471363584, 5582477010, 5693003418, 5802942840, 5912295303, 6021060826,
  6129239422, 6236831098, 6343835854, 6450253685, 6556084578, 6661328514, 6765985465, 6870055396, 6973538263, 7076434013,
  7178742587, 7280463914, 7381597916, 7482144504, 7582103580, 7681475037, 7780258756, 7878454609, 7976062458, 8073082153,
  8169513532, 8265356423, 8360610640, 8455275984, 8549352246, 8642839201, 8735736613, 8828044229, 8919761784, 9010888997,
  9101425572, 9191371197, 9280725544, 9369488268, 9457659006, 9545237378, 9632222984, 9718615406, 9804414205, 9889618922,
  9974229078, 10058244170, 10141663672, 10224487034, 10306713681, 10388343011, 10469374396, 10549807179, 10629640672, 10708874157,
  10787506884, 10865538066, 10942966881, 11019792469, 11096013927, 11171630311, 11246640630, 11321043844, 11394838860, 11468024528,
  11540599635, 11612562902, 11683912975, 11754648418, 11824767701, 11894269188, 11963151113, 12031414845, 12099061732, 12166093107,
  12232510283, 12298314914, 12363508803, 12428093194, 12492069312, 12555438340, 12618201469, 12680359871, 12741914702, 12802867098,
  12863218153, 12922968969, 12982120630, 13040674202, 13098630734, 13155991229, 13212756648, 13268927985, 13324506271, 13379492411,
  13433887265, 13487691784, 13540906873, 13593533447, 13645572542, 13697024980, 13747891536, 13798172995, 13847870181, 13896983843,
  13945514710, 13993463493, 14040830885, 14087617560, 14133824203, 14179451480, 14224500007, 14268970383, 14312863218, 14356179102,
  14398918668, 14441082468, 14482670939, 14523684564, 14564123804, 14603989646, 14643282057, 14682001472, 14720148306, 14757722952,
  14794725785, 14831157158, 14867017404, 14902306835, 14937025708, 14971174294, 15004752842, 15037761580, 15070200715, 15102070431,
  15133370856, 15164102131, 15194264375, 15223857684, 15252882132, 15281337733, 15309224514, 15336542481, 15363291615, 15389471873,
  15415083189, 15440125472, 15464598607, 15488502413, 15511836725, 15534601352, 15556796078, 15578420660, 15599474829, 15619958800,
  15639873184, 15659217534, 15677991461, 15696194461, 15713826001, 15730885607, 15747372686, 15763286615, 15778627292, 15793394027,
  15807586099, 15821202753, 15834243203, 15846706629, 15858592175, 15869899052, 15880626334, 15890773060, 15900338230, 15909320913,
  15917720033, 15925534475, 15932763193, 15939404991, 15945458964, 15950923942, 15955798596, 15960081553, 15963771394, 15966866652,
  15969365935, 15971267677, 15972570262, 15973272023, 15973371239, 15972866264, 15971755264, 15970036347, 15967707560, 15964767089,
  15961212960, 15957042831, 15952254609, 15946846059, 15940814743, 15934158388, 15926874383, 15918960339, 15910413448, 15901231041,
  15891410298, 15880948293, 15869842025, 15858088370, 15845684072, 15832625784, 15818910042, 15804533259, 15789491730, 15773781585,
  15757398951, 15740339656, 15722599368, 15704173583, 15685057615, 15665246585, 15644735408, 15623518776, 15601591147, 15578946724,
  15555579502, 15531483091, 15506650780, 15481075505, 15454749814, 15427665829, 15399815202, 15371189058, 15341777957, 15311571750,
  15280559524, 15248729483, 15216068789, 15182563380, 15148197681, 15112954259, 15076813296, 15039750951, 15002304242, 14964471463,
  14926250883, 14887640762, 14848700939, 14809458660, 14769819504, 14729781667, 14689339062, 14648494113, 14607244961, 14565589725,
  14523526506, 14481048996, 14438159646, 14394856495, 14351137562, 14307000845, 14262439798, 14217447792, 14172031869, 14126199156,
  14079929042, 14033214668, 13986072581, 13938495890, 13890487134, 13842068002, 13793202719, 13743884141, 13694114760, 13643902003,
  13593233665, 13542107316, 13490520488, 13438470703, 13385955441, 13332977257, 13279533601, 13225616720, 13171223958, 13116357903,
  13061015866, 13005205768, 12948914226, 12892122254, 12834837790, 12777057951, 12718873430, 12660109923, 12600847713, 12541083785,
  12480815084, 12420038511, 12358750925, 12296949141, 12234629930, 12171784113, 12108414275, 12044517044, 11980088999, 11915126670,
  11849626533, 11783578822, 11716986107, 11649844702, 11582150878, 11513900822, 11445084209, 11375703594, 11305755008, 11235234391,
  11164137631, 11092460549, 11020198896, 10947348352, 10873897598, 10799849102, 10725198321, 10649940631, 10574071327, 10497585622,
  10420566417, 10343082085, 10264951282, 10186183614, 10106758796, 10026671322, 9945930974, 9864516656, 9782422569, 9699737823,
  9616361219, 9532286569, 9447507590, 9362017837, 9275810747, 9188879635, 9101234790, 9012852042, 8923724260, 8833844120,
  8743222168, 8651832715, 8559667961, 8466738605, 8373017698, 8278554424, 8183301913, 8087231898, 7990335362, 7892603016,
  7794025352, 7694613467, 7594336437, 7493183967, 7391145502, 7288210148, 7184389200, 7079648630, 6973976565, 6867360799,
  6759823057, 6651334170, 6541828737, 6431347286, 6319863324, 6207339714, 6093802293, 5979190877, 5863540865, 5746777835,
  5628922961, 5509947422, 5389830365, 5268555847, 5146099561, 5022435994, 4897546210, 4771406534, 4643992424, 4515280108,
  4385237226, 4253859689, 4121092110, 3986902598, 3851257529, 3714121097, 3575455030, 3435219462, 3293370746, 3149863354,
  3004647835, 2857682616, 2708895693, 2558225110, 2405603659, 2250957614, 2094206049, 1935260263, 1774021369, 1610383417,
  1444214834, 1275374058, 1103698219, 928996709, 751045575, 569571007, 384237645, 194617861, 0]

private def c172_out : List Nat :=
[0, 137028807, 273466106, 409312019, 544566669, 679230179, 813302673, 946784275, 1079675111, 1211975305,
  1343684982, 1474804268, 1605333287, 1735272163, 1864621021, 1993379984, 2121549174, 2249128713, 2376118722, 2502519321,
  2628330628, 2753552760, 2878185833, 3002229961, 3125685255, 3248551826, 3370829782, 3492519229, 3613620273, 3734133023,
  3854057586, 3973394065, 4092142560, 4210303167, 4327875979, 4444861084, 4561258568, 4677068513, 4792290999, 4906926101,
  5020973888, 5134434424, 5247307769, 5359593978, 5471293099, 5582405176, 5692930247, 5802868344, 5912219493, 6020983713,
  6129161018, 6236751414, 6343754902, 6450171476, 6556001124, 6661243826, 6765899555, 6869968275, 6973449943, 7076344506,
  7178651903, 7280372065, 7381504913, 7482050359, 7582008305, 7681378643, 7780161255, 7878356013, 7975962778, 8072981400,
  8169411718, 8265253559, 8360506738, 8455171056, 8549246303, 8642732255, 8735628674, 8827935309, 8919651895, 9010778150,
  9101313779, 9191258469, 9280611893, 9369373705, 9457543543, 9545121026, 9632105754, 9718497309, 9804295253, 9889499127,
  9974108451, 10058122722, 10141541414, 10224363978, 10306589838, 10388218393, 10469249014, 10549681044, 10629513796, 10708746551,
  10787378559, 10865409033, 10942837152, 11019662054, 11095882838, 11171498560, 11246508228, 11320910802, 11394705189, 11467890239,
  11540464739, 11612427411, 11683776900, 11754511769, 11824630489, 11894131424, 11963012809, 12031276011, 12098922380, 12165953247,
  12232369926, 12298174071, 12363367485, 12427951411, 12491927075, 12555295659, 12618058355, 12680216334, 12741770752, 12802722746,
  12863073409, 12922823843, 12981975132, 13040528342, 13098484522, 13155844675, 13212609761, 13268780775, 13324358748, 13379344585,
  13433739145, 13487543380, 13540758195, 13593384504, 13645423344, 13696875535, 13747741854, 13798023085, 13847720053, 13896833505,
  13945364171, 13993312763, 14040679973, 14087466474, 14133672952, 14179300072, 14224348452, 14268818690, 14312711395, 14356027157,
  14398766610, 14440930305, 14482518680, 14523532217, 14563971378, 14603837149, 14643129498, 14681848859, 14719995647, 14757570255,
  14794573058, 14831004409, 14866864641, 14902154066, 14936872941, 14971021536, 15004600101, 15037608864, 15070048032, 15101917789,
  15133218262, 15163949592, 15194111899, 15223705278, 15252729804, 15281185490, 15309072364, 15336390431, 15363139672, 15389320045,
  15414931483, 15439973895, 15464447166, 15488351115, 15511685577, 15534450361, 15556645251, 15578270004, 15599324351, 15619808507,
  15639723082, 15659067630, 15677841762, 15696044973, 15713676731, 15730736562, 15747223872, 15763138038, 15778478959, 15793245944,
  15807438272, 15821055190, 15834095910, 15846559611, 15858445439, 15869752605, 15880480182, 15890627208, 15900192685, 15909175680,
  15917575118, 15925389885, 15932618934, 15939261068, 15945315384, 15950780711, 15955655720, 15959939037, 15963629244, 15966724874,
  15969224534, 15971126659, 15972429633, 15973131788, 15973231403, 15972726833, 15971616243, 15969897742, 15967569377, 15964629333,
  15961075637, 15956905946, 15952118167, 15946710065, 15940679203, 15934023306, 15926739765, 15918826190, 15910279773, 15901097845,
  15891277586, 15880816071, 15869710298, 15857957142, 15845553348, 15832495569, 15818780341, 15804404077, 15789363072, 15773653455,
  15757271354, 15740212597, 15722472851, 15704047613, 15684932197, 15665121723, 15644611107, 15623395041, 15601467983, 15578824135,
  15555457492, 15531361665, 15506529942, 15480955259, 15454630165, 15427546782, 15399696761, 15371071227, 15341660741, 15311455153,
  15280443550, 15248614136, 15215954074, 15182449300, 15148084240, 15112841462, 15076701147, 15039639454, 15002193397, 14964361270,
  14926141342, 14887531873, 14848592702, 14809351075, 14769712571, 14729675387, 14689233434, 14648389137, 14607140637, 14565486054,
  14523423487, 14480946629, 14438057931, 14394755432, 14351037151, 14306901086, 14262340691, 14217349337, 14171934066, 14126102005,
  14079832543, 14033118821, 13985977386, 13938401347, 13890393243, 13841974763, 13793110132, 13743792206, 13694023477, 13643811372,
  13593143686, 13542017989, 13490431813, 13438382680, 13385868070, 13332890538, 13279447534, 13225531305, 13171139195, 13116273792,
  13060932407, 13005122961, 12948832071, 12892040751, 12834756939, 12776977752, 12718793883, 12660031028, 12600769470, 12541006194,
  12480738145, 12419962224, 12358675290, 12296874158, 12234555599, 12171710434, 12108341248, 12044444669, 11980017276, 11915055599,
  11849556114, 11783509055, 11716916992, 11649776239, 11582083067, 11513833663, 11445017702, 11375637739, 11305689805, 11235169840,
  11164073732, 11092397302, 11020136301, 10947286409, 10873836307, 10799788463, 10725138334, 10649881296, 10574012644, 10497527591,
  10420509038, 10343025358, 10264895207, 10186128191, 10106704025, 10026617203, 9945877507, 9864463841, 9782370406, 9699686312,
  9616310360, 9532236362, 9447458035, 9361968934, 9275762496, 9188832036, 9101187843, 9012805747, 8923678617, 8833799129,
  8743177829, 8651789028, 8559624926, 8466696222, 8372975968, 8278513346, 8183261487, 8087192124, 7990296240, 7892564546,
  7793987534, 7694576301, 7594299923, 7493148105, 7391110292, 7288175590, 7184355295, 7079615377, 6973943964, 6867328850,
  6759791760, 6651303525, 6541798744, 6431317945, 6319834635, 6207311677, 6093774908, 5979164144, 5863514784, 5746752406,
  5628898184, 5509923297, 5389806892, 5268533026, 5146077392, 5022414477, 4897525345, 4771386321, 4643972863, 4515261199,
  4385218969, 4253842084, 4121075157, 3986886297, 3851241880, 3714106100, 3575440685, 3435205769, 3293357705, 3149850965,
  3004636098, 2857671531, 2708885260, 2558215329, 2405594530, 2250949137, 2094198224, 1935253090, 1774014848, 1610377548,
  1444209617, 1275369493, 1103694307, 928993449, 751042967, 569569051, 384236341, 194617209, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 458 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 328 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 85843437 86508890 1000000 tailC_130_1024 328 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 200354553644 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    200354553644 * 665453 ^ 60 ≤ 5 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 458, (runPrimalTours 458 130 1024 60 (gsInitList180 458)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 458) (b := 130) (epsP := 1024) (s_sub_b := 328) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 85843437) (bp := 86508890) (p := 665453) (q := 1000000)
    (D := 1000000000) (A := 200354553644) (B := 5) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 458 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 286) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 458 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 286) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 458 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 458 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 458 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 458 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 458 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 458 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 458 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 458 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 137028805 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 458 W14_D_FIN W14_EPS_172 (runCone 458 w14OuterCone c172_out) = 137028805 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 137028805 D24 (593693 * 593693) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 458 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 458 458 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 458 458 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 458, (gsSchedUQ24_180 458 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 458 w14OuterStages = (runPrimalTours 458 172 W14_EPS_172 23 (runPrimalTours 458 130 W14_EPS_PRE 60 (gsInitList180 458))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 458 w14OuterStages = (runPrimalTours 458 172 44000 23 (runPrimalTours 458 130 1024 60 (gsInitList180 458))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 458 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 458) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 458) (le_refl 458)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 458) (le_refl 458)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 137028805 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 458 W14_D_FIN W14_EPS_172
            (runCone 458 w14OuterCone (gsSchedUQ24_180 458 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 458 W14_D_FIN W14_EPS_172 (runCone 458 w14OuterCone c172_out) := hmono_n
      _ = 137028805 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((137028805 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((593693 * 593693 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
