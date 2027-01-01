import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 314` Hermite Multiplier (`gamma = 16920226 / 1000000 = 16.920226`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `94908953` (`gamma_exact = 16.920184 <= 16.920226`).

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
def W14_GAMMA_NUM : Nat := 16920226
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
[0, 790602944, 1576154112, 2356653504, 3132101120, 3902496960, 4667841024, 5428133312, 6183373824, 6933562560,
  7678699520, 8418784704, 9153818112, 9883799744, 10608729600, 11328607680, 12043433984, 12753208512, 13457931264, 14157602240,
  14852221440, 15541788864, 16226304512, 16905768384, 17580180480, 18249540800, 18913849344, 19573106112, 20227311104, 20876464320,
  21520565760, 22159615424, 22793613312, 23422559424, 24046453760, 24665296320, 25279087104, 25887826112, 26491513344, 27090148800,
  27683732480, 28272264384, 28855744512, 29434172864, 30007549440, 30575874240, 31139147264, 31697368512, 32250537984, 32798655680,
  33341721600, 33879735744, 34412698112, 34940608704, 35463467520, 35981274560, 36494029824, 37001733312, 37504385024, 38001984960,
  38494533120, 38982029504, 39464474112, 39941866944, 40414208000, 40881497280, 41343734784, 41800920512, 42253054464, 42700136640,
  43142167040, 43579145664, 44011072512, 44437947584, 44859770880, 45276542400, 45688262144, 46094930112, 46496546304, 46893110720,
  47284623360, 47671084224, 48052493312, 48428850624, 48800156160, 49166409920, 49527611904, 49883762112, 50234860544, 50580907200,
  50921902080, 51257845184, 51588736512, 51914576064, 52235363840, 52551099840, 52861784064, 53167416512, 53467997184, 53763526080,
  54054003200, 54339428544, 54619802112, 54895123904, 55165393920, 55430612160, 55690778624, 55945893312, 56195956224, 56440967360,
  56680926720, 56915834304, 57145690112, 57370494144, 57590246400, 57804946880, 58014595584, 58219192512, 58418737664, 58613231040,
  58802672640, 58987062464, 59166400512, 59340686784, 59509921280, 59674104000, 59833234944, 59987314112, 60136341504, 60280317120,
  60419240960, 60553113024, 60681933312, 60805701824, 60924418560, 61038083520, 61146696704, 61250258112, 61348767744, 61442225600,
  61530631680, 61613985984, 61692288512, 61765539264, 61833738240, 61896885440, 61954980864, 62008024512, 62056016384, 62098956480,
  62136844800, 62169681344, 62197466112, 62220199104, 62237880320, 62250509760, 62258087424, 62260613312, 62258087424, 62250509760,
  62237880320, 62220199104, 62197466112, 62169681344, 62136844800, 62098956480, 62056016384, 62008024512, 61954980864, 61896885440,
  61833738240, 61765539264, 61692288512, 61613985984, 61530631680, 61442225600, 61348767744, 61250258112, 61146696704, 61038083520,
  60924418560, 60805701824, 60681933312, 60553113024, 60419240960, 60280317120, 60136341504, 59987314112, 59833234944, 59674104000,
  59509921280, 59340686784, 59166400512, 58987062464, 58802672640, 58613231040, 58418737664, 58219192512, 58014595584, 57804946880,
  57590246400, 57370494144, 57145690112, 56915834304, 56680926720, 56440967360, 56195956224, 55945893312, 55690778624, 55430612160,
  55165393920, 54895123904, 54619802112, 54339428544, 54054003200, 53763526080, 53467997184, 53167416512, 52861784064, 52551099840,
  52235363840, 51914576064, 51588736512, 51257845184, 50921902080, 50580907200, 50234860544, 49883762112, 49527611904, 49166409920,
  48800156160, 48428850624, 48052493312, 47671084224, 47284623360, 46893110720, 46496546304, 46094930112, 45688262144, 45276542400,
  44859770880, 44437947584, 44011072512, 43579145664, 43142167040, 42700136640, 42253054464, 41800920512, 41343734784, 40881497280,
  40414208000, 39941866944, 39464474112, 38982029504, 38494533120, 38001984960, 37504385024, 37001733312, 36494029824, 35981274560,
  35463467520, 34940608704, 34412698112, 33879735744, 33341721600, 32798655680, 32250537984, 31697368512, 31139147264, 30575874240,
  30007549440, 29434172864, 28855744512, 28272264384, 27683732480, 27090148800, 26491513344, 25887826112, 25279087104, 24665296320,
  24046453760, 23422559424, 22793613312, 22159615424, 21520565760, 20876464320, 20227311104, 19573106112, 18913849344, 18249540800,
  17580180480, 16905768384, 16226304512, 15541788864, 14852221440, 14157602240, 13457931264, 12753208512, 12043433984, 11328607680,
  10608729600, 9883799744, 9153818112, 8418784704, 7678699520, 6933562560, 6183373824, 5428133312, 4667841024, 3902496960,
  3132101120, 2356653504, 1576154112, 790602944, 0]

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
[0, 114455893, 228197841, 341225895, 453540095, 565140469, 676027031, 786199782, 895658710, 1004403789,
  1112434977, 1219752216, 1326355431, 1432244531, 1537419407, 1641879932, 1745625960, 1848657326, 1950973843, 2052575304,
  2153461480, 2253632119, 2353086946, 2451825661, 2549847939, 2647153427, 2743741745, 2839612486, 2934765211, 3029199453,
  3122914711, 3215910451, 3308186104, 3399741064, 3490574686, 3580686286, 3670075137, 3758740467, 3846681460, 3933897250,
  4020386920, 4106149499, 4191183959, 4275489210, 4359064099, 4441907403, 4524017827, 4605393996, 4686034450, 4765937639,
  4845101911, 4923525505, 5001206540, 5078142999, 5154332712, 5229773335, 5304462313, 5378401770, 5451593873, 5524040670,
  5595744047, 5666705938, 5736928238, 5806413526, 5875163020, 5943178547, 6010461896, 6077014819, 6142839031, 6207936209,
  6272307994, 6335955988, 6398881710, 6461086689, 6522572415, 6583340340, 6643391879, 6702728409, 6761351221, 6819261616,
  6876460856, 6932950165, 6988730729, 7043803645, 7098170021, 7151830926, 7204787390, 7257040404, 7308590918, 7359439842,
  7409588047, 7459036309, 7507785418, 7555836123, 7603189131, 7649845108, 7695804678, 7741069097, 7785640139, 7829518169,
  7872703622, 7915196774, 7956997858, 7998107179, 8038524878, 8078251050, 8117286476, 8155631150, 8193285021, 8230247990,
  8266519907, 8302100575, 8336989747, 8371187256, 8404692750, 8437505827, 8469626030, 8501052988, 8531786134, 8561824846,
  8591168590, 8619816627, 8647768604, 8675023810, 8701581321, 8727440151, 8752599251, 8777057507, 8800813899, 8823867176,
  8846216019, 8867859037, 8888794766, 8909021841, 8928538646, 8947343485, 8965434583, 8982810344, 8999468962, 9015408140,
  9030625912, 9045120122, 9058888347, 9071928381, 9084237571, 9095813558, 9106653429, 9116754456, 9126113710, 9134728126,
  9142594538, 9149709620, 9156069873, 9161671682, 9166511277, 9170584728, 9173887954, 9176416655, 9178166535, 9179132904,
  9179310864, 9178695296, 9177280846, 9175061907, 9172032610, 9168186795, 9163518001, 9158019436, 9151684041, 9144504261,
  9136472122, 9127579195, 9117816552, 9107174712, 9095643588, 9083212410, 9069869681, 9055602983, 9040398910, 9024242911,
  9007119089, 8989009958, 8969896077, 8949755602, 8928563622, 8906290441, 8883541611, 8860325056, 8836627395, 8812429645,
  8787739747, 8762554821, 8736965561, 8710797668, 8684131427, 8656963827, 8629291814, 8601112294, 8572422128, 8543218135,
  8513497088, 8483249812, 8452478895, 8421180969, 8389352616, 8356990370, 8324090710, 8290643875, 8256652436, 8222112713,
  8187020980, 8151373429, 8115159738, 8078382466, 8041037649, 8003121231, 7964629104, 7925557093, 7885900954, 7845656372,
  7804812032, 7763370407, 7721326959, 7678677070, 7635416039, 7591539084, 7547129113, 7502254503, 7456733915, 7410576962,
  7363763365, 7316287624, 7268159526, 7219357983, 7169877201, 7119806297, 7069044079, 7017584366, 6965420882, 6912547190,
  6858956734, 6804642836, 6749615794, 6693851446, 6637342670, 6580082149, 6522080439, 6463311860, 6403768621, 6343461431,
  6282363352, 6220523577, 6157895247, 6094450106, 6030179149, 5965073099, 5899122459, 5832338339, 5764689827, 5696166643,
  5626758245, 5556453754, 5485264480, 5413156410, 5340117688, 5266136125, 5191233463, 5115380551, 5038512007, 4960668380,
  4881823196, 4801939341, 4721042675, 4639073036, 4556065850, 4471946720, 4386736848, 4300407442, 4212937679, 4124311650,
  4034505081, 3943492494, 3851254993, 3757768943, 3663009844, 3566953972, 3469569017, 3370850941, 3270744414, 3169217607,
  3066236962, 2961766745, 2855768761, 2748203230, 2639026598, 2528193439, 2415654414, 2301368076, 2185262563, 2067276075,
  1947341584, 1825385569, 1701327340, 1575078471, 1446540401, 1315607570, 1182148883, 1046023376, 907068945, 765096006,
  619882037, 471155378, 318584250, 161748188, 0]

private def eVec130 : List Nat :=
[0, 18504963, 36838516, 55000105, 72989191, 90805256, 108447800, 125916341, 143210413, 160329569,
  177273379, 194041430, 210633326, 227048687, 243287148, 259348362, 275231999, 290937740, 306465286, 321814350,
  336984663, 351975968, 366788023, 381420601, 395873490, 410146490, 424239415, 438152094, 451884367, 465436090,
  478807129, 491997365, 505006690, 517835010, 530482240, 542948311, 555233163, 567336749, 579259032, 590999989,
  602559604, 613937877, 625134814, 636150435, 646984768, 657637853, 668109739, 678400487, 688510164, 698438851,
  708186636, 717753616, 727139898, 736345599, 745370843, 754215765, 762880506, 771366452, 779674980, 787807453,
  795765226, 803549642, 811162036, 818603730, 825876038, 832980262, 839917696, 846689623, 853297315, 859742035,
  866025039, 872147569, 878110860, 883916137, 889564615, 895057501, 900395991, 905581274, 910614526, 915496919,
  920229613, 924813758, 929250498, 933540967, 937686289, 941687582, 945545953, 949262501, 952838318, 956274486,
  959572079, 962732164, 965755798, 968644030, 971397902, 974018449, 976506694, 978863656, 981090346, 983187764,
  985156906, 986998758, 988714299, 990304501, 991770328, 993112737, 994332677, 995431090, 996408911, 997267068,
  998006481, 998628063, 999132722, 999521356, 999794857, 999954112, 1000000000, 999933392, 999755154, 999466144,
  999067214, 998559211, 997942973, 997219332, 996389115, 995453142, 994412226, 993267174, 992018788, 990667862,
  989215186, 987661541, 986007704, 984254447, 982402533, 980452723, 978405768, 976262417, 974023410, 971689484,
  969261368, 966739788, 964125462, 961419103, 958621419, 955733114, 952754884, 949687421, 946531411, 943287535,
  939956469, 936538885, 933035447, 929446815, 925773646, 922016590, 918176291, 914253391, 910248524, 906162320,
  901995407, 897748404, 893421928, 889016590, 884532996, 879971749, 875333446, 870618679, 865828037, 860962104,
  856021458, 851006675, 845918324, 840756971, 835523179, 830217504, 824840499, 819392714, 813874691, 808286973,
  802630094, 796904587, 791110979, 785249795, 779321555, 773326774, 767331993, 761337212, 755342431, 749347650,
  743352869, 737358088, 731363307, 725368526, 719373745, 713378964, 707384183, 701389402, 695394621, 689399840,
  683405059, 677410278, 671415497, 665420716, 659425935, 653431154, 647436373, 641441592, 635446811, 629452030,
  623457249, 617462468, 611467687, 605472906, 599478125, 593483344, 587488563, 581493782, 575499001, 569504220,
  563509439, 557514658, 551519877, 545525096, 539530315, 533535534, 527540753, 521545972, 515551191, 509556410,
  503561629, 497566848, 491572067, 485577286, 479582505, 473587724, 467592943, 461598162, 455603381, 449608600,
  443613819, 437619038, 431624257, 425629476, 419634695, 413639914, 407645133, 401650352, 395655571, 389660790,
  383666009, 377671228, 371676447, 365681666, 359686885, 353692104, 347697323, 341702542, 335707761, 329712980,
  323718199, 317723418, 311728637, 305733856, 299739075, 293744294, 287749513, 281754732, 275759951, 269765170,
  263770389, 257775608, 251780827, 245786046, 239791265, 233796484, 227801703, 221806922, 215812141, 209817360,
  203822579, 197827798, 191833017, 185838236, 179843455, 173848674, 167853893, 161859112, 155864331, 149869550,
  143874768, 137879986, 131885204, 125890422, 119895640, 113900858, 107906076, 101911294, 95916512, 89921730,
  83926948, 77932166, 71937384, 65942602, 59947820, 53953038, 47958256, 41963474, 35968692, 29973910,
  23979128, 17984346, 11989564, 5994782, 0]

private def u130 : List Nat :=
[0, 114455894, 228197842, 341225896, 453540096, 565140470, 676027032, 786199783, 895658711, 1004403790,
  1112434978, 1219752217, 1326355432, 1432244532, 1537419408, 1641879933, 1745625961, 1848657327, 1950973844, 2052575305,
  2153461481, 2253632120, 2353086947, 2451825662, 2549847940, 2647153428, 2743741746, 2839612487, 2934765212, 3029199454,
  3122914712, 3215910452, 3308186105, 3399741065, 3490574687, 3580686287, 3670075138, 3758740468, 3846681461, 3933897251,
  4020386921, 4106149500, 4191183960, 4275489211, 4359064100, 4441907404, 4524017828, 4605393997, 4686034451, 4765937640,
  4845101912, 4923525506, 5001206541, 5078143000, 5154332713, 5229773336, 5304462314, 5378401771, 5451593874, 5524040671,
  5595744048, 5666705939, 5736928239, 5806413527, 5875163021, 5943178548, 6010461897, 6077014820, 6142839032, 6207936210,
  6272307995, 6335955989, 6398881711, 6461086690, 6522572416, 6583340341, 6643391880, 6702728410, 6761351222, 6819261617,
  6876460857, 6932950166, 6988730730, 7043803646, 7098170022, 7151830927, 7204787391, 7257040405, 7308590919, 7359439843,
  7409588048, 7459036310, 7507785419, 7555836124, 7603189132, 7649845109, 7695804679, 7741069098, 7785640140, 7829518170,
  7872703623, 7915196775, 7956997859, 7998107180, 8038524879, 8078251051, 8117286477, 8155631151, 8193285022, 8230247991,
  8266519908, 8302100576, 8336989748, 8371187257, 8404692751, 8437505828, 8469626031, 8501052989, 8531786135, 8561824847,
  8591168591, 8619816628, 8647768605, 8675023811, 8701581322, 8727440152, 8752599252, 8777057508, 8800813900, 8823867177,
  8846216020, 8867859038, 8888794767, 8909021842, 8928538647, 8947343486, 8965434584, 8982810345, 8999468963, 9015408141,
  9030625913, 9045120123, 9058888348, 9071928382, 9084237572, 9095813559, 9106653430, 9116754457, 9126113711, 9134728127,
  9142594539, 9149709621, 9156069874, 9161671683, 9166511278, 9170584729, 9173887955, 9176416656, 9178166536, 9179132905,
  9179310865, 9178695297, 9177280847, 9175061908, 9172032611, 9168186796, 9163518002, 9158019437, 9151684042, 9144504262,
  9136472123, 9127579196, 9117816553, 9107174713, 9095643589, 9083212411, 9069869682, 9055602984, 9040398911, 9024242912,
  9007119090, 8989009959, 8969896078, 8949755603, 8928563623, 8906290442, 8883541612, 8860325057, 8836627396, 8812429646,
  8787739748, 8762554822, 8736965562, 8710797669, 8684131428, 8656963828, 8629291815, 8601112295, 8572422129, 8543218136,
  8513497089, 8483249813, 8452478896, 8421180970, 8389352617, 8356990371, 8324090711, 8290643876, 8256652437, 8222112714,
  8187020981, 8151373430, 8115159739, 8078382467, 8041037650, 8003121232, 7964629105, 7925557094, 7885900955, 7845656373,
  7804812033, 7763370408, 7721326960, 7678677071, 7635416040, 7591539085, 7547129114, 7502254504, 7456733916, 7410576963,
  7363763366, 7316287625, 7268159527, 7219357984, 7169877202, 7119806298, 7069044080, 7017584367, 6965420883, 6912547191,
  6858956735, 6804642837, 6749615795, 6693851447, 6637342671, 6580082150, 6522080440, 6463311861, 6403768622, 6343461432,
  6282363353, 6220523578, 6157895248, 6094450107, 6030179150, 5965073100, 5899122460, 5832338340, 5764689828, 5696166644,
  5626758246, 5556453755, 5485264481, 5413156411, 5340117689, 5266136126, 5191233464, 5115380552, 5038512008, 4960668381,
  4881823197, 4801939342, 4721042676, 4639073037, 4556065851, 4471946721, 4386736849, 4300407443, 4212937680, 4124311651,
  4034505082, 3943492495, 3851254994, 3757768944, 3663009845, 3566953973, 3469569018, 3370850942, 3270744415, 3169217608,
  3066236963, 2961766746, 2855768762, 2748203231, 2639026599, 2528193440, 2415654415, 2301368077, 2185262564, 2067276076,
  1947341585, 1825385570, 1701327341, 1575078472, 1446540402, 1315607571, 1182148884, 1046023377, 907068946, 765096007,
  619882038, 471155379, 318584251, 161748189, 0]

private def c172_out : List Nat :=
[0, 94908954, 189232035, 282970028, 376123758, 468693972, 560681401, 652086755, 742910727, 833153991,
  922817231, 1011901114, 1100406256, 1188333256, 1275682723, 1362455248, 1448651463, 1534271920, 1619317058, 1703787357,
  1787683280, 1871005813, 1953754924, 2035931047, 2117534597, 2198565967, 2279025532, 2358913645, 2438230639, 2516976826,
  2595152463, 2672757821, 2749793149, 2826258674, 2902154604, 2977481123, 3052238358, 3126426451, 3200045520, 3273095662,
  3345576950, 3417489398, 3488833034, 3559607863, 3629813867, 3699451002, 3768519202, 3837018376, 3904948409, 3972309120,
  4039100344, 4105321890, 4170973542, 4236055057, 4300566166, 4364507084, 4427878421, 4490679731, 4552910625, 4614570599,
  4675659119, 4736175712, 4796119784, 4855490713, 4914288396, 4972512144, 5030161235, 5087234915, 5143732397, 5199652861,
  5254995452, 5309759380, 5363943719, 5417547507, 5470569746, 5523009504, 5574865705, 5626137234, 5676823045, 5726921941,
  5776433019, 5825355108, 5873686879, 5921426959, 5968573928, 6015126320, 6061082742, 6106441629, 6151201365, 6195360283,
  6238916661, 6281868853, 6324215026, 6365953287, 6407081684, 6447598402, 6487501468, 6526788539, 6565457522, 6603506183,
  6640932083, 6677732948, 6713906169, 6749449356, 6784359701, 6818634536, 6852271039, 6885266286, 6917617275, 6949320881,
  6980373849, 7010772832, 7040514366, 7069594864, 7098010621, 7125757767, 7152832428, 7179230433, 7204947449, 7229978973,
  7254320320, 7277966608, 7300912754, 7323153450, 7344683154, 7365496068, 7385586187, 7404947122, 7423572161, 7441454241,
  7458585910, 7474959289, 7490566030, 7505397258, 7519443534, 7532694708, 7545139868, 7556767216, 7567563916, 7577515904,
  7586607607, 7594821591, 7602138038, 7608533108, 7614543813, 7620168448, 7625405282, 7630252575, 7634770166, 7638985301,
  7642803559, 7646223137, 7649237946, 7651850411, 7654058673, 7655860852, 7657255047, 7658234951, 7658803015, 7658957278,
  7658695759, 7658016456, 7656912823, 7655378231, 7653419722, 7651044423, 7648231723, 7644974763, 7641290090, 7637170813,
  7632619471, 7627657754, 7622249885, 7616388721, 7610076754, 7603321411, 7596110487, 7588441553, 7580312139, 7571719768,
  7562661920, 7553141150, 7543154909, 7532695443, 7521760096, 7510351455, 7498466833, 7486114149, 7473280022, 7459945464,
  7446118415, 7431795990, 7417068883, 7401762790, 7385957994, 7369651481, 7352840194, 7335521035, 7317690864, 7299346495,
  7280484698, 7261096296, 7241183872, 7220744055, 7199773424, 7178268509, 7156225786, 7133635490, 7110500189, 7086816198,
  7062579788, 7037787146, 7012427947, 6986504746, 6960013574, 6932950372, 6905311027, 6877091359, 6848287120, 6818893990,
  6788900650, 6758309568, 6727116201, 6695315925, 6662904035, 6629875744, 6596313954, 6562287036, 6527613647, 6492303393,
  6456335990, 6419705931, 6382422997, 6344466094, 6305829422, 6266602091, 6226682901, 6186065666, 6144744101, 6102711762,
  6059962086, 6016488388, 5972300957, 5927375623, 5881705256, 5835282531, 5788117993, 5740185954, 5691478614, 5642006672,
  5591743180, 5540737320, 5488942223, 5436329622, 5382890501, 5328615570, 5273495320, 5217540849, 5160721233, 5103026177,
  5044445126, 4984967186, 4924603653, 4863320497, 4801105846, 4737947495, 4673867167, 4608835695, 4542787677, 4475763641,
  4407737093, 4338670897, 4268590890, 4197436888, 4125244290, 4051938674, 3977541214, 3902023089, 3825363446, 3747546343,
  3668547472, 3588341319, 3506908950, 3424226689, 3340269993, 3255015091, 3168429624, 3080509502, 2991199337, 2900467239,
  2808279584, 2714600566, 2619391913, 2522613760, 2424222459, 2324172482, 2222414377, 2118906572, 2013577063, 1906363894,
  1797199857, 1686011226, 1572717075, 1457228703, 1339447224, 1219266686, 1096555517, 971172156, 842953732, 711709637,
  577215917, 439198763, 297322816, 151160446, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 314 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 184 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 53048799 53460030 1000000 tailC_130_1024 184 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 104900354342 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    104900354342 * 411231 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 314, (runPrimalTours 314 130 1024 40 (gsInitList180 314)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 314) (b := 130) (epsP := 1024) (s_sub_b := 184) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 53048799) (bp := 53460030) (p := 411231) (q := 1000000)
    (D := 1000000000) (A := 104900354342) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 314 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 142) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 314 W14_D_FIN W14_EPS_172 (runCone 314 w14OuterCone c172_out) = 94908953 := by
  change gsClosingVal 314 172 44000 c172_out = 94908953
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 94908953 D24 (16920226 * 16920226) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 314 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 314 314 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 314 314 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 314, (gsSchedUQ24_180 314 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 314 w14OuterStages = (runPrimalTours 314 172 W14_EPS_172 11 (runPrimalTours 314 130 W14_EPS_PRE 40 (gsInitList180 314))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 314 w14OuterStages = (runPrimalTours 314 172 44000 11 (runPrimalTours 314 130 1024 40 (gsInitList180 314))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 314 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 314) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 314) (le_refl 314)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 314) (le_refl 314)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 94908953 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 314 W14_D_FIN W14_EPS_172
            (runCone 314 w14OuterCone (gsSchedUQ24_180 314 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 314 W14_D_FIN W14_EPS_172 (runCone 314 w14OuterCone c172_out) := hmono_n
      _ = 94908953 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((94908953 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((16920226 * 16920226 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
