import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 487` Hermite Multiplier (`gamma = 765068 / 10000 = 76.506800`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x6 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `145538172` (`gamma_exact = 76.506486 <= 76.506800`).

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
def W14_GAMMA_NUM : Nat := 765068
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
[0, 1227581568, 2450111360, 3667589376, 4880015616, 6087390080, 7289712768, 8486983680, 9679202816, 10866370176,
  12048485760, 13225549568, 14397561600, 15564521856, 16726430336, 17883287040, 19035091968, 20181845120, 21323546496, 22460196096,
  23591793920, 24718339968, 25839834240, 26956276736, 28067667456, 29174006400, 30275293568, 31371528960, 32462712576, 33548844416,
  34629924480, 35705952768, 36776929280, 37842854016, 38903726976, 39959548160, 41010317568, 42056035200, 43096701056, 44132315136,
  45162877440, 46188387968, 47208846720, 48224253696, 49234608896, 50239912320, 51240163968, 52235363840, 53225511936, 54210608256,
  55190652800, 56165645568, 57135586560, 58100475776, 59060313216, 60015098880, 60964832768, 61909514880, 62849145216, 63783723776,
  64713250560, 65637725568, 66557148800, 67471520256, 68380839936, 69285107840, 70184323968, 71078488320, 71967600896, 72851661696,
  73730670720, 74604627968, 75473533440, 76337387136, 77196189056, 78049939200, 78898637568, 79742284160, 80580878976, 81414422016,
  82242913280, 83066352768, 83884740480, 84698076416, 85506360576, 86309592960, 87107773568, 87900902400, 88688979456, 89472004736,
  90249978240, 91022899968, 91790769920, 92553588096, 93311354496, 94064069120, 94811731968, 95554343040, 96291902336, 97024409856,
  97751865600, 98474269568, 99191621760, 99903922176, 100611170816, 101313367680, 102010512768, 102702606080, 103389647616, 104071637376,
  104748575360, 105420461568, 106087296000, 106749078656, 107405809536, 108057488640, 108704115968, 109345691520, 109982215296, 110613687296,
  111240107520, 111861475968, 112477792640, 113089057536, 113695270656, 114296432000, 114892541568, 115483599360, 116069605376, 116650559616,
  117226462080, 117797312768, 118363111680, 118923858816, 119479554176, 120030197760, 120575789568, 121116329600, 121651817856, 122182254336,
  122707639040, 123227971968, 123743253120, 124253482496, 124758660096, 125258785920, 125753859968, 126243882240, 126728852736, 127208771456,
  127683638400, 128153453568, 128618216960, 129077928576, 129532588416, 129982196480, 130426752768, 130866257280, 131300710016, 131730110976,
  132154460160, 132573757568, 132988003200, 133397197056, 133801339136, 134200429440, 134594467968, 134983454720, 135367389696, 135746272896,
  136120104320, 136488883968, 136852611840, 137211287936, 137564912256, 137913484800, 138257005568, 138595474560, 138928891776, 139257257216,
  139580570880, 139898832768, 140212042880, 140520201216, 140823307776, 141121362560, 141414365568, 141702316800, 141985216256, 142263063936,
  142535859840, 142803603968, 143066296320, 143323936896, 143576525696, 143824062720, 144066547968, 144303981440, 144536363136, 144763693056,
  144985971200, 145203197568, 145415372160, 145622494976, 145824566016, 146021585280, 146213552768, 146400468480, 146582332416, 146759144576,
  146930904960, 147097613568, 147259270400, 147415875456, 147567428736, 147713930240, 147855379968, 147991777920, 148123124096, 148249418496,
  148370661120, 148486851968, 148597991040, 148704078336, 148805113856, 148901097600, 148992029568, 149077909760, 149158738176, 149234514816,
  149305239680, 149370912768, 149431534080, 149487103616, 149537621376, 149583087360, 149623501568, 149658864000, 149689174656, 149714433536,
  149734640640, 149749795968, 149759899520, 149764951296, 149764951296, 149759899520, 149749795968, 149734640640, 149714433536, 149689174656,
  149658864000, 149623501568, 149583087360, 149537621376, 149487103616, 149431534080, 149370912768, 149305239680, 149234514816, 149158738176,
  149077909760, 148992029568, 148901097600, 148805113856, 148704078336, 148597991040, 148486851968, 148370661120, 148249418496, 148123124096,
  147991777920, 147855379968, 147713930240, 147567428736, 147415875456, 147259270400, 147097613568, 146930904960, 146759144576, 146582332416,
  146400468480, 146213552768, 146021585280, 145824566016, 145622494976, 145415372160, 145203197568, 144985971200, 144763693056, 144536363136,
  144303981440, 144066547968, 143824062720, 143576525696, 143323936896, 143066296320, 142803603968, 142535859840, 142263063936, 141985216256,
  141702316800, 141414365568, 141121362560, 140823307776, 140520201216, 140212042880, 139898832768, 139580570880, 139257257216, 138928891776,
  138595474560, 138257005568, 137913484800, 137564912256, 137211287936, 136852611840, 136488883968, 136120104320, 135746272896, 135367389696,
  134983454720, 134594467968, 134200429440, 133801339136, 133397197056, 132988003200, 132573757568, 132154460160, 131730110976, 131300710016,
  130866257280, 130426752768, 129982196480, 129532588416, 129077928576, 128618216960, 128153453568, 127683638400, 127208771456, 126728852736,
  126243882240, 125753859968, 125258785920, 124758660096, 124253482496, 123743253120, 123227971968, 122707639040, 122182254336, 121651817856,
  121116329600, 120575789568, 120030197760, 119479554176, 118923858816, 118363111680, 117797312768, 117226462080, 116650559616, 116069605376,
  115483599360, 114892541568, 114296432000, 113695270656, 113089057536, 112477792640, 111861475968, 111240107520, 110613687296, 109982215296,
  109345691520, 108704115968, 108057488640, 107405809536, 106749078656, 106087296000, 105420461568, 104748575360, 104071637376, 103389647616,
  102702606080, 102010512768, 101313367680, 100611170816, 99903922176, 99191621760, 98474269568, 97751865600, 97024409856, 96291902336,
  95554343040, 94811731968, 94064069120, 93311354496, 92553588096, 91790769920, 91022899968, 90249978240, 89472004736, 88688979456,
  87900902400, 87107773568, 86309592960, 85506360576, 84698076416, 83884740480, 83066352768, 82242913280, 81414422016, 80580878976,
  79742284160, 78898637568, 78049939200, 77196189056, 76337387136, 75473533440, 74604627968, 73730670720, 72851661696, 71967600896,
  71078488320, 70184323968, 69285107840, 68380839936, 67471520256, 66557148800, 65637725568, 64713250560, 63783723776, 62849145216,
  61909514880, 60964832768, 60015098880, 59060313216, 58100475776, 57135586560, 56165645568, 55190652800, 54210608256, 53225511936,
  52235363840, 51240163968, 50239912320, 49234608896, 48224253696, 47208846720, 46188387968, 45162877440, 44132315136, 43096701056,
  42056035200, 41010317568, 39959548160, 38903726976, 37842854016, 36776929280, 35705952768, 34629924480, 33548844416, 32462712576,
  31371528960, 30275293568, 29174006400, 28067667456, 26956276736, 25839834240, 24718339968, 23591793920, 22460196096, 21323546496,
  20181845120, 19035091968, 17883287040, 16726430336, 15564521856, 14397561600, 13225549568, 12048485760, 10866370176, 9679202816,
  8486983680, 7289712768, 6087390080, 4880015616, 3667589376, 2450111360, 1227581568, 0]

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
[0, 176011849, 351303780, 525875783, 699727850, 872859974, 1045272149, 1216964371, 1387936637, 1558188945,
  1727721295, 1896533688, 2064626126, 2231998613, 2398651156, 2564583761, 2729796437, 2894289194, 3058062043, 3221114998,
  3383448074, 3545061286, 3705954653, 3866128193, 4025581927, 4184315877, 4342330066, 4499624519, 4656199261, 4812054320,
  4967189723, 5121605501, 5275301683, 5428278302, 5580535390, 5732072980, 5882891107, 6032989807, 6182369115, 6331029068,
  6478969704, 6626191061, 6772693177, 6918476092, 7063539845, 7207884475, 7351510022, 7494416527, 7636604029, 7778072568,
  7918822183, 8058852914, 8198164800, 8336757879, 8474632189, 8611787767, 8748224650, 8883942872, 9018942468, 9153223471,
  9286785912, 9419629821, 9551755226, 9683162154, 9813850630, 9943820676, 10073072312, 10201605556, 10329420422, 10456516923,
  10582895069, 10708554865, 10833496314, 10957719414, 11081224161, 11204010546, 11326078556, 11447428172, 11568059373, 11687972130,
  11807166410, 11925642175, 12043399379, 12160437972, 12276757896, 12392359086, 12507241470, 12621404967, 12734849490, 12847574942,
  12959581216, 13070868196, 13181435756, 13291283759, 13400412056, 13508820485, 13616508872, 13723477029, 13829724751, 13935251818,
  14040057991, 14144143050, 14247506794, 14350149038, 14452069613, 14553268367, 14653745163, 14753499885, 14852532428, 14950842701,
  15048430628, 15145296147, 15241439209, 15336859779, 15431557835, 15525533367, 15618786377, 15711316878, 15803124896, 15894210466,
  15984573636, 16074214462, 16163133010, 16251329356, 16338803586, 16425555793, 16511586079, 16596894554, 16681481335, 16765346547,
  16848490322, 16930912799, 17012614121, 17093594440, 17173853911, 17253392695, 17332210958, 17410308870, 17487686606, 17564344343,
  17640282263, 17715500555, 17789999422, 17863779066, 17936839693, 18009181508, 18080804717, 18151709526, 18221896142, 18291364769,
  18360115617, 18428148894, 18495464806, 18562063556, 18627945345, 18693110371, 18757558829, 18821290910, 18884306801, 18946606685,
  19008190740, 19069059140, 19129212053, 19188649641, 19247372060, 19305379461, 19362671988, 19419249782, 19475112973, 19530261684,
  19584696028, 19638416109, 19691422023, 19743713854, 19795291677, 19846155555, 19896305539, 19945741669, 19994463973, 20042472466,
  20089767147, 20136348005, 20182215015, 20227368133, 20271807302, 20315532448, 20358543478, 20400840285, 20442422740, 20483290699,
  20523443995, 20562882442, 20601605833, 20639613939, 20676906509, 20713483267, 20749343913, 20784488121, 20818915539, 20852625788,
  20885618459, 20917893114, 20949449286, 20980286474, 21010404145, 21039801729, 21068478619, 21096434172, 21123667702, 21150178483,
  21175965744, 21201028667, 21225366387, 21248977987, 21271862496, 21294018886, 21315446068, 21336142887, 21356108122, 21375340476,
  21393838575, 21411600960, 21428626079, 21444912281, 21460457806, 21475260771, 21489319160, 21502630803, 21515193356, 21527004265,
  21538065652, 21548379685, 21557948412, 21566773720, 21574857541, 21582201771, 21588808989, 21594680413, 21599817870, 21604223149,
  21607898002, 21610844144, 21613063253, 21614556968, 21615326892, 21615374545, 21614701454, 21613309110, 21611198966, 21608372436,
  21604830897, 21600575639, 21595607964, 21589929134, 21583540374, 21576442869, 21568637715, 21560126022, 21550908858, 21540987253,
  21530362197, 21519034641, 21507005495, 21494275630, 21480845822, 21466716861, 21451889496, 21436364434, 21420142341, 21403223841,
  21385610191, 21367303164, 21348303124, 21328610507, 21308225590, 21287148604, 21265379856, 21242919486, 21219767589, 21195924945,
  21171391550, 21146167352, 21120252251, 21093646099, 21066348698, 21038359800, 21009679239, 20980306664, 20950241671, 20919483804,
  20888032692, 20855887768, 20823048410, 20789514084, 20755284052, 20720357960, 20684735096, 20648414537, 20611395297, 20573676328,
  20535256514, 20496134836, 20456310043, 20415780816, 20374545764, 20332603424, 20289952430, 20246591165, 20202517935, 20157730963,
  20112228655, 20066009203, 20019070311, 19971410013, 19923026154, 19873916310, 19824078274, 19773509395, 19722207313, 19670169115,
  19617392072, 19563873257, 19509609603, 19454597946, 19398834958, 19342317142, 19285040882, 19227002407, 19168197789, 19108622945,
  19048273577, 18987145387, 18925233686, 18862533576, 18799039939, 18734747420, 18669650412, 18603743046, 18537019162, 18469472298,
  18401095663, 18331882199, 18261824349, 18190914140, 18119143144, 18046502432, 17972982523, 17898573329, 17823264082, 17747043283,
  17669898516, 17591816373, 17512782304, 17432780413, 17351793213, 17269801263, 17186782718, 17102712669, 17017561418, 16931934519,
  16845839894, 16759264164, 16672188344, 16584620377, 16496557381, 16408090052, 16319044089, 16229499779, 16139454109, 16048904027,
  15957846437, 15866278202, 15774196139, 15681597023, 15588471678, 15494822692, 15400646696, 15305940274, 15210699958, 15114922228,
  15018597323, 14921727815, 14824310022, 14726340220, 14627814599, 14528722838, 14429067496, 14328844609, 14228050121, 14126679924,
  14024729843, 13922195635, 13819072983, 13715350573, 13611030879, 13506109362, 13400581403, 13294442302, 13187687278, 13080399237,
  12972646557, 12864247900, 12755212878, 12645521212, 12535167401, 12424161233, 12312481620, 12200122769, 12087173796, 11973533509,
  11859195727, 11744154174, 11628402412, 11511933886, 11394741918, 11276836806, 11158194388, 11038807542, 10918668952, 10797789172,
  10676142523, 10553721215, 10430535956, 10306559808, 10181841963, 10056335563, 9930012353, 9802863327, 9674879207, 9546050497,
  9416388307, 9285861726, 9154460472, 9022174005, 8888991444, 8754924101, 8619937961, 8484021169, 8347161536, 8209380804,
  8070649823, 7930903210, 7790181513, 7648458260, 7505696336, 7361921600, 7217073892, 7071188636, 6924191437, 6776103495,
  6626896019, 6476548187, 6325044088, 6172359449, 6018468793, 5863353222, 5706989102, 5549351934, 5390417993, 5230154968,
  5068558823, 4905574227, 4741169351, 4575310636, 4407962349, 4239086296, 4068642696, 3896587994, 3722876765, 3547459670,
  3370295263, 3191311680, 3010447122, 2827634562, 2642800477, 2455864178, 2266737239, 2075321100, 1881510199, 1685173443,
  1486169866, 1284337365, 1079486356, 871394317, 659789588, 444340390, 224626258, 0]

private def eVec130 : List Nat :=
[0, 9692807, 19349083, 28968534, 38550868, 48095796, 57603033, 67072296, 76503305, 85895782,
  95249453, 104564046, 113839294, 123074930, 132270691, 141426318, 150541553, 159616141, 168649833, 177642378,
  186593531, 195503050, 204370693, 213196225, 221979411, 230720019, 239417820, 248072589, 256684103, 265252141,
  273776486, 282256923, 290693241, 299085230, 307432685, 315735401, 323993179, 332205819, 340373128, 348494912,
  356570982, 364601151, 372585235, 380523051, 388414422, 396259171, 404057124, 411808112, 419511965, 427168518,
  434777608, 442339076, 449852764, 457318516, 464736180, 472105607, 479426650, 486699163, 493923005, 501098037,
  508224121, 515301122, 522328910, 529307354, 536236328, 543115706, 549945368, 556725194, 563455066, 570134870,
  576764494, 583343827, 589872763, 596351196, 602779023, 609156144, 615482462, 621757879, 627982304, 634155645,
  640277812, 646348720, 652368285, 658336423, 664253056, 670118106, 675931497, 681693156, 687403013, 693060997,
  698667044, 704221087, 709723066, 715172918, 720570587, 725916015, 731209149, 736449937, 741638329, 746774276,
  751857734, 756888658, 761867013, 766792761, 771665873, 776486321, 781254081, 785969133, 790631459, 795241046,
  799797884, 804301965, 808753286, 813151847, 817497649, 821790698, 826031003, 830218576, 834353431, 838435585,
  842465060, 846441877, 850366063, 854237647, 858056659, 861823134, 865537108, 869198621, 872807712, 876364428,
  879868814, 883320919, 886720793, 890068492, 893364070, 896607585, 899799097, 902938669, 906026366, 909062253,
  912046400, 914978876, 917859755, 920689110, 923467019, 926193559, 928868811, 931492857, 934065780, 936587666,
  939058601, 941478675, 943847979, 946166603, 948434643, 950652192, 952819349, 954936210, 957002877, 959019449,
  960986031, 962902725, 964769636, 966586873, 968354542, 970072753, 971741616, 973361244, 974931748, 976453244,
  977925845, 979349670, 980724835, 982051458, 983329660, 984559561, 985741283, 986874948, 987960680, 988998603,
  989988843, 990931527, 991826781, 992674734, 993475515, 994229253, 994936079, 995596124, 996209521, 996776401,
  997296899, 997771150, 998199287, 998581446, 998917764, 999208378, 999453424, 999653041, 999807368, 999916544,
  999980707, 1000000000, 999974562, 999904534, 999790059, 999631278, 999428334, 999181371, 998890530, 998555957,
  998177796, 997756191, 997291286, 996783228, 996232162, 995638234, 995001591, 994322377, 993600741, 992836830,
  992030790, 991182770, 990292916, 989361378, 988388303, 987373839, 986318135, 985221340, 984083603, 982905072,
  981686061, 980426882, 979127844, 977789253, 976411414, 974994628, 973539195, 972045413, 970513576, 968943977,
  967336906, 965692653, 964011502, 962293737, 960539641, 958749493, 956923570, 955062147, 953165498, 951233892,
  949267600, 947266888, 945232021, 943163261, 941060870, 938925106, 936756225, 934554482, 932320131, 930053422,
  927754604, 925423923, 923061626, 920667955, 918243151, 915787455, 913301103, 910784332, 908237375, 905660465,
  903053831, 900417704, 897752309, 895057872, 892334617, 889582764, 886802533, 883994144, 881157813, 878293754,
  875402181, 872483306, 869537338, 866564486, 863564958, 860538957, 857486687, 854408352, 851304150, 848174282,
  845018945, 841838334, 838632644, 835402067, 832146796, 828867021, 825562929, 822234708, 818882543, 815506619,
  812107118, 808684222, 805238111, 801768962, 798276955, 794762263, 791225063, 787665526, 784083825, 780480131,
  776854612, 773207436, 769538770, 765848779, 762137627, 758405478, 754652492, 750878830, 747084651, 743270112,
  739435371, 735580582, 731705901, 727811479, 723897469, 719964022, 716011287, 712039412, 708048544, 704038830,
  700010415, 695963443, 691898055, 687814395, 683712602, 679592816, 675455176, 671299818, 667126879, 662936494,
  658728798, 654503923, 650262003, 646003167, 641727546, 637435269, 633126464, 628801259, 624459779, 620102150,
  615728496, 611338940, 606933604, 602512611, 598076079, 593624130, 589156881, 584674450, 580176955, 575679460,
  571181965, 566684470, 562186975, 557689480, 553191985, 548694490, 544196995, 539699500, 535202005, 530704510,
  526207015, 521709520, 517212025, 512714530, 508217035, 503719540, 499222045, 494724550, 490227055, 485729560,
  481232065, 476734570, 472237075, 467739580, 463242085, 458744590, 454247095, 449749600, 445252104, 440754608,
  436257112, 431759616, 427262120, 422764624, 418267128, 413769632, 409272136, 404774640, 400277144, 395779648,
  391282152, 386784656, 382287160, 377789664, 373292168, 368794672, 364297176, 359799680, 355302184, 350804688,
  346307192, 341809696, 337312200, 332814704, 328317208, 323819712, 319322216, 314824720, 310327224, 305829728,
  301332232, 296834736, 292337240, 287839744, 283342248, 278844752, 274347256, 269849760, 265352264, 260854768,
  256357272, 251859776, 247362280, 242864784, 238367288, 233869792, 229372296, 224874800, 220377304, 215879808,
  211382312, 206884816, 202387320, 197889824, 193392328, 188894832, 184397336, 179899840, 175402344, 170904848,
  166407352, 161909856, 157412360, 152914864, 148417368, 143919872, 139422376, 134924880, 130427384, 125929888,
  121432392, 116934896, 112437400, 107939904, 103442408, 98944912, 94447416, 89949920, 85452424, 80954928,
  76457432, 71959936, 67462440, 62964944, 58467448, 53969952, 49472456, 44974960, 40477464, 35979968,
  31482472, 26984976, 22487480, 17989984, 13492488, 8994992, 4497496, 0]

private def u130 : List Nat :=
[0, 176011850, 351303781, 525875784, 699727851, 872859975, 1045272150, 1216964372, 1387936638, 1558188946,
  1727721296, 1896533689, 2064626127, 2231998614, 2398651157, 2564583762, 2729796438, 2894289195, 3058062044, 3221114999,
  3383448075, 3545061287, 3705954654, 3866128194, 4025581928, 4184315878, 4342330067, 4499624520, 4656199262, 4812054321,
  4967189724, 5121605502, 5275301684, 5428278303, 5580535391, 5732072981, 5882891108, 6032989808, 6182369116, 6331029069,
  6478969705, 6626191062, 6772693178, 6918476093, 7063539846, 7207884476, 7351510023, 7494416528, 7636604030, 7778072569,
  7918822184, 8058852915, 8198164801, 8336757880, 8474632190, 8611787768, 8748224651, 8883942873, 9018942469, 9153223472,
  9286785913, 9419629822, 9551755227, 9683162155, 9813850631, 9943820677, 10073072313, 10201605557, 10329420423, 10456516924,
  10582895070, 10708554866, 10833496315, 10957719415, 11081224162, 11204010547, 11326078557, 11447428173, 11568059374, 11687972131,
  11807166411, 11925642176, 12043399380, 12160437973, 12276757897, 12392359087, 12507241471, 12621404968, 12734849491, 12847574943,
  12959581217, 13070868197, 13181435757, 13291283760, 13400412057, 13508820486, 13616508873, 13723477030, 13829724752, 13935251819,
  14040057992, 14144143051, 14247506795, 14350149039, 14452069614, 14553268368, 14653745164, 14753499886, 14852532429, 14950842702,
  15048430629, 15145296148, 15241439210, 15336859780, 15431557836, 15525533368, 15618786378, 15711316879, 15803124897, 15894210467,
  15984573637, 16074214463, 16163133011, 16251329357, 16338803587, 16425555794, 16511586080, 16596894555, 16681481336, 16765346548,
  16848490323, 16930912800, 17012614122, 17093594441, 17173853912, 17253392696, 17332210959, 17410308871, 17487686607, 17564344344,
  17640282264, 17715500556, 17789999423, 17863779067, 17936839694, 18009181509, 18080804718, 18151709527, 18221896143, 18291364770,
  18360115618, 18428148895, 18495464807, 18562063557, 18627945346, 18693110372, 18757558830, 18821290911, 18884306802, 18946606686,
  19008190741, 19069059141, 19129212054, 19188649642, 19247372061, 19305379462, 19362671989, 19419249783, 19475112974, 19530261685,
  19584696029, 19638416110, 19691422024, 19743713855, 19795291678, 19846155556, 19896305540, 19945741670, 19994463974, 20042472467,
  20089767148, 20136348006, 20182215016, 20227368134, 20271807303, 20315532449, 20358543479, 20400840286, 20442422741, 20483290700,
  20523443996, 20562882443, 20601605834, 20639613940, 20676906510, 20713483268, 20749343914, 20784488122, 20818915540, 20852625789,
  20885618460, 20917893115, 20949449287, 20980286475, 21010404146, 21039801730, 21068478620, 21096434173, 21123667703, 21150178484,
  21175965745, 21201028668, 21225366388, 21248977988, 21271862497, 21294018887, 21315446069, 21336142888, 21356108123, 21375340477,
  21393838576, 21411600961, 21428626080, 21444912282, 21460457807, 21475260772, 21489319161, 21502630804, 21515193357, 21527004266,
  21538065653, 21548379686, 21557948413, 21566773721, 21574857542, 21582201772, 21588808990, 21594680414, 21599817871, 21604223150,
  21607898003, 21610844145, 21613063254, 21614556969, 21615326893, 21615374546, 21614701455, 21613309111, 21611198967, 21608372437,
  21604830898, 21600575640, 21595607965, 21589929135, 21583540375, 21576442870, 21568637716, 21560126023, 21550908859, 21540987254,
  21530362198, 21519034642, 21507005496, 21494275631, 21480845823, 21466716862, 21451889497, 21436364435, 21420142342, 21403223842,
  21385610192, 21367303165, 21348303125, 21328610508, 21308225591, 21287148605, 21265379857, 21242919487, 21219767590, 21195924946,
  21171391551, 21146167353, 21120252252, 21093646100, 21066348699, 21038359801, 21009679240, 20980306665, 20950241672, 20919483805,
  20888032693, 20855887769, 20823048411, 20789514085, 20755284053, 20720357961, 20684735097, 20648414538, 20611395298, 20573676329,
  20535256515, 20496134837, 20456310044, 20415780817, 20374545765, 20332603425, 20289952431, 20246591166, 20202517936, 20157730964,
  20112228656, 20066009204, 20019070312, 19971410014, 19923026155, 19873916311, 19824078275, 19773509396, 19722207314, 19670169116,
  19617392073, 19563873258, 19509609604, 19454597947, 19398834959, 19342317143, 19285040883, 19227002408, 19168197790, 19108622946,
  19048273578, 18987145388, 18925233687, 18862533577, 18799039940, 18734747421, 18669650413, 18603743047, 18537019163, 18469472299,
  18401095664, 18331882200, 18261824350, 18190914141, 18119143145, 18046502433, 17972982524, 17898573330, 17823264083, 17747043284,
  17669898517, 17591816374, 17512782305, 17432780414, 17351793214, 17269801264, 17186782719, 17102712670, 17017561419, 16931934520,
  16845839895, 16759264165, 16672188345, 16584620378, 16496557382, 16408090053, 16319044090, 16229499780, 16139454110, 16048904028,
  15957846438, 15866278203, 15774196140, 15681597024, 15588471679, 15494822693, 15400646697, 15305940275, 15210699959, 15114922229,
  15018597324, 14921727816, 14824310023, 14726340221, 14627814600, 14528722839, 14429067497, 14328844610, 14228050122, 14126679925,
  14024729844, 13922195636, 13819072984, 13715350574, 13611030880, 13506109363, 13400581404, 13294442303, 13187687279, 13080399238,
  12972646558, 12864247901, 12755212879, 12645521213, 12535167402, 12424161234, 12312481621, 12200122770, 12087173797, 11973533510,
  11859195728, 11744154175, 11628402413, 11511933887, 11394741919, 11276836807, 11158194389, 11038807543, 10918668953, 10797789173,
  10676142524, 10553721216, 10430535957, 10306559809, 10181841964, 10056335564, 9930012354, 9802863328, 9674879208, 9546050498,
  9416388308, 9285861727, 9154460473, 9022174006, 8888991445, 8754924102, 8619937962, 8484021170, 8347161537, 8209380805,
  8070649824, 7930903211, 7790181514, 7648458261, 7505696337, 7361921601, 7217073893, 7071188637, 6924191438, 6776103496,
  6626896020, 6476548188, 6325044089, 6172359450, 6018468794, 5863353223, 5706989103, 5549351935, 5390417994, 5230154969,
  5068558824, 4905574228, 4741169352, 4575310637, 4407962350, 4239086297, 4068642697, 3896587995, 3722876766, 3547459671,
  3370295264, 3191311681, 3010447123, 2827634563, 2642800478, 2455864179, 2266737240, 2075321101, 1881510200, 1685173444,
  1486169867, 1284337366, 1079486357, 871394318, 659789589, 444340391, 224626259, 0]

private def c171_out : List Nat :=
[0, 147208423, 293814664, 439818730, 585220634, 730020396, 874218038, 1017813590, 1160807085, 1303198561,
  1444988061, 1586175632, 1726761325, 1866745196, 2006127304, 2144907712, 2283086488, 2420663702, 2557639428, 2694013744,
  2829786730, 2964958472, 3099529056, 3233498572, 3366867111, 3499634772, 3631801652, 3763367850, 3894333469, 4024698612,
  4154463386, 4283627898, 4412192258, 4540156576, 4667520965, 4794285539, 4920450412, 5046015700, 5170981520, 5295347989,
  5419115224, 5542283344, 5664852467, 5786822713, 5908194200, 6028967046, 6149141370, 6268717290, 6387694924, 6506074388,
  6623855799, 6741039272, 6857624921, 6973612859, 7089003198, 7203796048, 7317991517, 7431589712, 7544590737, 7656994699,
  7768801706, 7880011865, 7990625279, 8100642048, 8210062269, 8318886036, 8427113439, 8534744563, 8641779495, 8748218315,
  8854061099, 8959307920, 9063958845, 9168013936, 9271473250, 9374336840, 9476604753, 9578277030, 9679353706, 9779834812,
  9879720371, 9979010401, 10077704913, 10175803912, 10273307398, 10370215363, 10466527793, 10562244665, 10657365949, 10751891607,
  10845821592, 10939155850, 11031894317, 11124036919, 11215583575, 11306534193, 11396888671, 11486646898, 11575808752, 11664374101,
  11752342802, 11839714700, 11926489629, 12012667410, 12098247852, 12183230752, 12267615892, 12351403043, 12434591959, 12517182382,
  12599174039, 12680566640, 12761359880, 12841553439, 12921146978, 13000140142, 13078532557, 13156323830, 13233513550, 13310101286,
  13386086585, 13461468974, 13536247957, 13610423015, 13683993604, 13756959156, 13829319075, 13901072738, 13972219494, 14042758662,
  14112689529, 14182011349, 14250723341, 14318824688, 14386314533, 14453191979, 14519456085, 14585105864, 14650140278, 14714558237,
  14778358593, 14841540136, 14904101586, 14966041591, 15027358713, 15088051421, 15148118076, 15207556910, 15266369337, 15324556752,
  15382120532, 15439062395, 15495384210, 15551087282, 15606172898, 15660642302, 15714496745, 15767737459, 15820365658, 15872382538,
  15923789252, 15974586959, 16024776801, 16074359902, 16123337366, 16171710253, 16219479579, 16266646395, 16313211786, 16359176712,
  16404542086, 16449308913, 16493478152, 16537050771, 16580027859, 16622410289, 16664198888, 16705394493, 16745997978, 16786010142,
  16825431765, 16864263607, 16902506410, 16940160897, 16977227800, 17013707834, 17049601664, 17084909934, 17119633301, 17153772403,
  17187327918, 17220300444, 17252690464, 17284498504, 17315725071, 17346371198, 17376436894, 17405922637, 17434828885, 17463156074,
  17490904621, 17518074921, 17544667349, 17570682258, 17596119946, 17620980724, 17645264882, 17668972688, 17692104387, 17714660204,
  17736640304, 17758044867, 17778874049, 17799127985, 17818806786, 17837910503, 17856439200, 17874392918, 17891771675, 17908575464,
  17924804253, 17940457986, 17955536583, 17970039897, 17983967796, 17997320124, 18010096697, 18022297305, 18033921712, 18044970168,
  18055443321, 18065340754, 18074662110, 18083406915, 18091574665, 18099164917, 18106177107, 18112610640, 18118465446, 18123740863,
  18128436198, 18132550724, 18136083680, 18139034273, 18141401674, 18143185120, 18144383711, 18144996510, 18145022543, 18144460903,
  18143310539, 18141570359, 18139239342, 18136316313, 18132800393, 18128690435, 18123985131, 18118683129, 18112783031, 18106283392,
  18099182838, 18091479825, 18083172756, 18074259983, 18064739803, 18054610589, 18043870524, 18032517734, 18020550283, 18007966373,
  17994764048, 17980940979, 17966495089, 17951424157, 17935725759, 17919397635, 17902437188, 17884842041, 17866609397, 17847736599,
  17828220838, 17808059197, 17787248685, 17765786186, 17743668452, 17720892145, 17697453806, 17673349854, 17648576589, 17623130145,
  17597006653, 17570201944, 17542711686, 17514531376, 17485656328, 17456081660, 17425802284, 17394812889, 17363107926, 17330681591,
  17297527870, 17263640364, 17229012348, 17193636745, 17157506086, 17120612474, 17082947539, 17044502382, 17005267535, 16965232818,
  16924387282, 16882719089, 16840215356, 16796861965, 16752643280, 16707541795, 16661537606, 16614606764, 16567289853, 16519585141,
  16471490888, 16423066933, 16374340521, 16325217232, 16275695263, 16225768525, 16175439444, 16124706160, 16073566792, 16022019440,
  15970057797, 15917684314, 15864897031, 15811693965, 15758073115, 15704027936, 15649551797, 15594651742, 15539334897, 15483580650,
  15427382143, 15370755924, 15313695100, 15256202211, 15198298947, 15139949532, 15081146822, 15021893308, 14962196419, 14902043949,
  14841433468, 14780362507, 14718828589, 14656829195, 14594366878, 14531439090, 14468038077, 14404161183, 14339810996, 14274984827,
  14209690597, 14143914923, 14077638818, 14010870222, 13943606251, 13875937597, 13807689957, 13738943614, 13669695554, 13599942720,
  13529682015, 13458910297, 13387624381, 13315821037, 13243491088, 13170637117, 13097255753, 13023343575, 12948897113, 12873912843,
  12798381000, 12722304152, 12645678614, 12568500657, 12490766469, 12412465723, 12333600975, 12254168256, 12174163507, 12093582615,
  12012421400, 11930675615, 11848340939, 11765406052, 11681873423, 11597738509, 11512996686, 11427643249, 11341673412, 11255170075,
  11168201611, 11080586675, 10992334874, 10903425924, 10813854318, 10723629837, 10632731387, 10541153168, 10448984290, 10356123554,
  10262564772, 10168301661, 10073327776, 9977636553, 9881221308, 9784092330, 9686225449, 9587613535, 9488249263, 9388143179,
  9287269593, 9185620706, 9083207217, 8980002178, 8876054771, 8771318127, 8665763979, 8559383311, 8452166833, 8344105037,
  8235209020, 8125447857, 8014811254, 7903288657, 7790869170, 7677564090, 7563339387, 7448183189, 7332083291, 7215061417,
  7097088398, 6978098833, 6858133250, 6737165155, 6615157413, 6492135859, 6368040310, 6242906165, 6116659002, 5989319995,
  5860860323, 5731259133, 5600500483, 5468560065, 5335412366, 5201038450, 5065414642, 4928516399, 4790319951, 4650792937,
  4509931268, 4367679556, 4224005911, 4078876709, 3932256144, 3784105944, 3634386244, 3483053396, 3330061872, 3175362220,
  3018912868, 2860641813, 2700487097, 2538381513, 2374251335, 2208015637, 2039585718, 1868862692, 1695740607, 1520087891,
  1341762983, 1160603012, 976417370, 788982103, 598023403, 403205909, 204101993, 0]

private def c172_m0 : List Nat :=
[0, 145538429, 290482737, 434832968, 578589170, 721751394, 864319697, 1006294140, 1147674786, 1288461704,
  1428654966, 1568254647, 1707260826, 1845673585, 1983493009, 2120719187, 2257352210, 2393392172, 2528839171, 2663693307,
  2797954682, 2931623399, 3064699566, 3197183293, 3329074691, 3460373873, 3591080952, 3721196045, 3850719269, 3979650742,
  4107990585, 4235738918, 4362895864, 4489461545, 4615436085, 4740819607, 4865612236, 4989814097, 5113425315, 5236446015,
  5358876322, 5480716361, 5601966256, 5722626131, 5842696109, 5962176313, 6081066865, 6199367885, 6317079494, 6434201809,
  6550734948, 6666679027, 6782034159, 6896800456, 7010978028, 7124566984, 7237567429, 7349979470, 7461803216, 7573038773,
  7683686245, 7793745731, 7903217328, 8012101128, 8120397220, 8228105689, 8335226618, 8441760087, 8547706170, 8653064936,
  8757836450, 8862020772, 8965617956, 9068628051, 9171051101, 9272887143, 9374136209, 9474798325, 9574873511, 9674361781,
  9773263141, 9871577591, 9969305125, 10066445732, 10162999392, 10258966077, 10354345752, 10449138373, 10543343888, 10636962236,
  10729993347, 10822437143, 10914293535, 11005562426, 11096243707, 11186337261, 11275842959, 11364760663, 11453090223, 11540831477,
  11627984253, 11714548365, 11800523615, 11885909792, 11970706672, 12054914019, 12138531581, 12221559091, 12303996269, 12385842819,
  12467098430, 12547762773, 12627835502, 12707316256, 12786204653, 12864500294, 12942202761, 13019311615, 13095826398, 13171746629,
  13247071806, 13321801403, 13395934870, 13469471632, 13542411088, 13614752608, 13686495536, 13757639184, 13828182834, 13898125735,
  13967467102, 14036206112, 14104341904, 14171873577, 14238800185, 14305120738, 14370834196, 14435939466, 14500435397, 14564320777,
  14627594327, 14690254693, 14752300438, 14813730033, 14874541841, 14934734098, 14994308171, 15053265409, 15111607144, 15169334690,
  15226449700, 15282953978, 15338848766, 15394135291, 15448814735, 15502888289, 15556357126, 15609222400, 15661485249, 15713146766,
  15764208053, 15814670193, 15864534253, 15913801281, 15962472282, 16010548215, 16058030075, 16104918892, 16151215572, 16196920974,
  16242036049, 16286561703, 16330498850, 16373848527, 16416611554, 16458788707, 16500380772, 16541388572, 16581812856, 16621654353,
  16660913774, 16699591812, 16737689140, 16775206444, 16812144389, 16848503593, 16884284653, 16919488180, 16954114763, 16988165036,
  17021639550, 17054538743, 17086863097, 17118613073, 17149789659, 17180392821, 17210422994, 17239880593, 17268766012, 17297079624,
  17324821783, 17351992822, 17378593053, 17404622734, 17430082134, 17454971503, 17479291069, 17503041039, 17526221597, 17548832870,
  17570874999, 17592348104, 17613252281, 17633587603, 17653354084, 17672551753, 17691180614, 17709240648, 17726731813, 17743654042,
  17760007244, 17775791304, 17791006041, 17805651290, 17819726861, 17833232536, 17846168074, 17858533205, 17870328144, 17881553502,
  17892208831, 17902293743, 17911807734, 17920750271, 17929120880, 17936918968, 17944143911, 17950795608, 17956873369, 17962376472,
  17967304163, 17971655656, 17975430130, 17978626730, 17981244666, 17983283013, 17984740808, 17985617053, 17985910816, 17985621021,
  17984746554, 17983286368, 17981239267, 17978604347, 17975380437, 17971566208, 17967160287, 17962161255, 17956567645, 17950378065,
  17943590949, 17936204681, 17928217594, 17919627967, 17910434153, 17900634319, 17890226573, 17879208962, 17867579672, 17855336729,
  17842477790, 17829000763, 17814903412, 17800183300, 17784838153, 17768865361, 17752262534, 17735026865, 17717155685, 17698646173,
  17679495404, 17659700376, 17639257965, 17618164915, 17596417880, 17574013395, 17550947873, 17527217610, 17502818735, 17477747375,
  17451999358, 17425570352, 17398455853, 17370651176, 17342151440, 17312951561, 17283046232, 17252429910, 17221096798, 17189040890,
  17156255798, 17122734809, 17088470860, 17053456499, 17017683848, 16981144558, 16943829755, 16905729999, 16866835141, 16827134268,
  16786615583, 16745266250, 16703072204, 16660017872, 16616085821, 16571256232, 16525505266, 16479369935, 16432848534, 16385939332,
  16338640589, 16291012144, 16243081243, 16194753465, 16146027007, 16096895780, 16047362209, 15997424435, 15947080578, 15896328737,
  15845162605, 15793584633, 15741592860, 15689185305, 15636359966, 15583110297, 15529429669, 15475325124, 15420803789, 15365845053,
  15310442057, 15254611348, 15198346035, 15141648657, 15084540904, 15026986999, 14968979799, 14910521796, 14851620417, 14792263457,
  14732448487, 14672173037, 14611434630, 14550230746, 14488563940, 14426431663, 14363826161, 14300744778, 14237190101, 14173159443,
  14108660723, 14043680560, 13978199966, 13912226881, 13845758420, 13778885277, 13711433148, 13643482316, 13575029767, 13506072444,
  13436607249, 13366631041, 13296140636, 13225132803, 13153598365, 13081539905, 13008954052, 12935837385, 12862186434, 12787997675,
  12713261343, 12637980006, 12562149979, 12485767533, 12408828855, 12331323620, 12253254383, 12174617175, 12095407937, 12015622556,
  11935256852, 11854306577, 11772767411, 11690628035, 11607890917, 11524551514, 11440605202, 11356047276, 11270872949, 11185165123,
  11098992169, 11012172744, 10924716454, 10836603015, 10747826920, 10658397950, 10568295011, 10477512303, 10386138936, 10294073710,
  10201310439, 10107842838, 10013664463, 9918768751, 9823149017, 9726815550, 9629744180, 9531927777, 9433359016, 9334048442,
  9233970367, 9133116991, 9031499013, 8929089485, 8825937589, 8721996456, 8617237819, 8511652662, 8405231695, 8297965409,
  8189864902, 8080899250, 7971058158, 7860331071, 7748707095, 7636197526, 7522768334, 7408407647, 7293103260, 7176876896,
  7059699388, 6941505334, 6822335262, 6702162678, 6580950446, 6458724403, 6335424365, 6211085731, 6085634079, 5959090583,
  5831426422, 5702620743, 5572657604, 5441512697, 5309160508, 5175582103, 5040753806, 4904651074, 4767250136, 4628518633,
  4488452475, 4346996274, 4204118140, 4059784449, 3913959395, 3766604706, 3617680517, 3467143180, 3314947166, 3161043025,
  3005389184, 2847913639, 2688554434, 2527244361, 2363909694, 2198469507, 2030835099, 1860907584, 1688581010, 1513723805,
  1336194408, 1155829948, 972439817, 785800061, 595636871, 401614888, 203306482, 0]

private def c172_out : List Nat :=
[0, 145538173, 290482227, 434832205, 578588155, 721750129, 864318183, 1006292378, 1147672778, 1288459452,
  1428652471, 1568251910, 1707257848, 1845670368, 1983489555, 2120715497, 2257348285, 2393388014, 2528834781, 2663688686,
  2797949831, 2931618320, 3064694260, 3197177762, 3329068936, 3460367895, 3591074753, 3721189626, 3850712631, 3979643887,
  4107983514, 4235731633, 4362888366, 4489453836, 4615428166, 4740811480, 4865603902, 4989805558, 5113416572, 5236437069,
  5358867175, 5480707014, 5601956710, 5722616388, 5842686171, 5962166181, 6081056540, 6199357369, 6317068788, 6434190915,
  6550723867, 6666667760, 6782022708, 6896788822, 7010966213, 7124554989, 7237555256, 7349967120, 7461790690, 7573026073,
  7683673372, 7793732687, 7903204114, 8012087746, 8120383672, 8228091976, 8335212742, 8441746049, 8547691971, 8653050578,
  8757821935, 8862006101, 8965603130, 9068613071, 9171035969, 9272871860, 9374120777, 9474782746, 9574857786, 9674345911,
  9773247127, 9871561435, 9969288829, 10066429297, 10162982820, 10258949370, 10354328911, 10449121399, 10543326782, 10636945000,
  10729975983, 10822419652, 10914275918, 11005544684, 11096225842, 11186319275, 11275824853, 11364742438, 11453071881, 11540813020,
  11627965681, 11714529680, 11800504818, 11885890885, 11970687657, 12054894897, 12138512353, 12221539759, 12303976835, 12385823284,
  12467078795, 12547743039, 12627815671, 12707296329, 12786184632, 12864480181, 12942182557, 13019291321, 13095806015, 13171726159,
  13247051250, 13321780763, 13395914147, 13469450828, 13542390204, 13614731646, 13686474497, 13757618069, 13828161645, 13898104473,
  13967445768, 14036184707, 14104320430, 14171852035, 14238778577, 14305099065, 14370812460, 14435917668, 14500413538, 14564298859,
  14627572351, 14690232661, 14752278351, 14813707892, 14874519648, 14934711854, 14994285877, 15053243067, 15111584755, 15169312255,
  15226427221, 15282931456, 15338826203, 15394112687, 15448792092, 15502865608, 15556334408, 15609199647, 15661462461, 15713123945,
  15764185200, 15814647310, 15864511341, 15913778342, 15962449316, 16010525223, 16058007058, 16104895852, 16151192510, 16196897891,
  16242012947, 16286538583, 16330475713, 16373825374, 16416588386, 16458765526, 16500357578, 16541365367, 16581789640, 16621631127,
  16660890540, 16699568571, 16737665893, 16775183192, 16812121133, 16848480334, 16884261393, 16919464919, 16954091503, 16988141777,
  17021616293, 17054515490, 17086839848, 17118589830, 17149766422, 17180369592, 17210399774, 17239857383, 17268742812, 17297056436,
  17324798608, 17351969661, 17378569907, 17404599603, 17430059020, 17454948407, 17479267991, 17503017980, 17526198558, 17548809852,
  17570852004, 17592325132, 17613229333, 17633564680, 17653331187, 17672528882, 17691157770, 17709217833, 17726709027, 17743631286,
  17759984520, 17775768612, 17790983382, 17805628665, 17819704270, 17833209981, 17846145555, 17858510723, 17870305700, 17881531097,
  17892186466, 17902271419, 17911785452, 17920728031, 17929098683, 17936896815, 17944121803, 17950773545, 17956851352, 17962354502,
  17967282241, 17971633782, 17975408305, 17978604955, 17981222942, 17983261340, 17984719188, 17985595486, 17985889303, 17985599563,
  17984725151, 17983265021, 17981217977, 17978583114, 17975359262, 17971545092, 17967139231, 17962140259, 17956546710, 17950357191,
  17943570137, 17936183932, 17928196909, 17919607346, 17910413597, 17900613829, 17890206149, 17879188605, 17867559383, 17855316508,
  17842457639, 17828980682, 17814883402, 17800163361, 17784818286, 17768845566, 17752242812, 17735007216, 17717136110, 17698626673,
  17679475979, 17659681027, 17639238692, 17618145719, 17596398762, 17573994356, 17550928913, 17527198730, 17502799935, 17477728656,
  17451980721, 17425551797, 17398437381, 17370632787, 17342133135, 17312933341, 17283028096, 17252411859, 17221078833, 17189023012,
  17156238007, 17122717106, 17088453245, 17053438973, 17017666411, 16981127211, 16943812498, 16905712833, 16866818067, 16827117286,
  16786598694, 16745249454, 16703055502, 16660001264, 16616069307, 16571239813, 16525488942, 16479353706, 16432832401, 16385923295,
  16338624648, 16290996299, 16243065494, 16194737811, 16146011448, 16096880317, 16047346842, 15997409164, 15947065402, 15896313657,
  15845147620, 15793569743, 15741578066, 15689170606, 15636345362, 15583095789, 15529415256, 15475310807, 15420789568, 15365830927,
  15310428027, 15254597414, 15198332197, 15141634914, 15084527256, 15026973447, 14968966343, 14910508436, 14851607153, 14792250289,
  14732435414, 14672160060, 14611421749, 14550217961, 14488551250, 14426419068, 14363813661, 14300732373, 14237177792, 14173147229,
  14108648605, 14043668537, 13978188039, 13912215049, 13845746684, 13778873636, 13711421602, 13643470866, 13575018412, 13506061185,
  13436596086, 13366619974, 13296129664, 13225121927, 13153587584, 13081529220, 13008943462, 12935826891, 12862176035, 12787987371,
  12713251134, 12637969892, 12562139960, 12485757609, 12408819027, 12331313887, 12253244745, 12174607633, 12095398490, 12015613204,
  11935247595, 11854297416, 11772758346, 11690619065, 11607882043, 11524542736, 11440596520, 11356038690, 11270864459, 11185156728,
  11098983870, 11012164540, 10924708346, 10836595002, 10747819002, 10658390127, 10568287283, 10477504670, 10386131398, 10294066268,
  10201303092, 10107835587, 10013657308, 9918761692, 9823142053, 9726808682, 9629737407, 9531921099, 9433352433, 9334041955,
  9233963976, 9133110696, 9031492813, 8929083380, 8825931580, 8721990542, 8617232001, 8511646939, 8405226067, 8297959877,
  8189859466, 8080893909, 7971052913, 7860325922, 7748702041, 7636192567, 7522763470, 7408402878, 7293098586, 7176872318,
  7059694905, 6941500946, 6822330969, 6702158481, 6580946345, 6458720398, 6335420455, 6211081916, 6085630360, 5959086959,
  5831422894, 5702617310, 5572654266, 5441509454, 5309157361, 5175579051, 5040750849, 4904648212, 4767247370, 4628515962,
  4488449899, 4346993793, 4204115755, 4059782159, 3913957201, 3766602607, 3617678513, 3467141271, 3314945353, 3161041307,
  3005387562, 2847912113, 2688553003, 2527243026, 2363908454, 2198468363, 2030834051, 1860906631, 1688580152, 1513723043,
  1336193741, 1155829376, 972439340, 785799679, 595636585, 401614697, 203306387, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 487 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 357 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 90080442 90778740 1000000 tailC_130_1024 357 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 223003046585 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    223003046585 * 698298 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 487, (runPrimalTours 487 130 1024 80 (gsInitList180 487)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 487) (b := 130) (epsP := 1024) (s_sub_b := 357) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 90080442) (bp := 90778740) (p := 698298) (q := 1000000)
    (D := 1000000000) (A := 223003046585) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 487 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 316) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 487 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 315) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 487 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 315) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 487 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 487 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 487 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 487 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 487 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 487 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 487 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 487 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 145538172 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 487 W14_D_FIN W14_EPS_172 (runCone 487 w14OuterCone c172_out) = 145538172 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 145538172 D24 (765068 * 765068) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 487 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 487 487 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 487 487 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 487, (gsSchedUQ24_180 487 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 487 w14OuterStages = (runPrimalTours 487 172 W14_EPS_172 22 (runPrimalTours 487 171 W14_EPS_172 6 (runPrimalTours 487 130 W14_EPS_PRE 80 (gsInitList180 487)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 487 w14OuterStages = (runPrimalTours 487 172 44000 22 (runPrimalTours 487 171 44000 6 (runPrimalTours 487 130 1024 80 (gsInitList180 487)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 487, (runPrimalTours 487 171 44000 6 (runPrimalTours 487 130 1024 80 (gsInitList180 487))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 487 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 487) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 487) (le_refl 487)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 487) (le_refl 487)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 145538172 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 487 W14_D_FIN W14_EPS_172
            (runCone 487 w14OuterCone (gsSchedUQ24_180 487 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 487 W14_D_FIN W14_EPS_172 (runCone 487 w14OuterCone c172_out) := hmono_n
      _ = 145538172 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((145538172 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((765068 * 765068 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
