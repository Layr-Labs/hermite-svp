import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 312` Hermite Multiplier (`gamma = 16637966 / 1000000 = 16.637966`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `94344505` (`gamma_exact = 16.637935 <= 16.637966`).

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
def W14_GAMMA_NUM : Nat := 16637966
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
[0, 785551168, 1566050560, 2341498176, 3111894016, 3877238080, 4637530368, 5392770880, 6142959616, 6888096576,
  7628181760, 8363215168, 9093196800, 9818126656, 10538004736, 11252831040, 11962605568, 12667328320, 13366999296, 14061618496,
  14751185920, 15435701568, 16115165440, 16789577536, 17458937856, 18123246400, 18782503168, 19436708160, 20085861376, 20729962816,
  21369012480, 22003010368, 22631956480, 23255850816, 23874693376, 24488484160, 25097223168, 25700910400, 26299545856, 26893129536,
  27481661440, 28065141568, 28643569920, 29216946496, 29785271296, 30348544320, 30906765568, 31459935040, 32008052736, 32551118656,
  33089132800, 33622095168, 34150005760, 34672864576, 35190671616, 35703426880, 36211130368, 36713782080, 37211382016, 37703930176,
  38191426560, 38673871168, 39151264000, 39623605056, 40090894336, 40553131840, 41010317568, 41462451520, 41909533696, 42351564096,
  42788542720, 43220469568, 43647344640, 44069167936, 44485939456, 44897659200, 45304327168, 45705943360, 46102507776, 46494020416,
  46880481280, 47261890368, 47638247680, 48009553216, 48375806976, 48737008960, 49093159168, 49444257600, 49790304256, 50131299136,
  50467242240, 50798133568, 51123973120, 51444760896, 51760496896, 52071181120, 52376813568, 52677394240, 52972923136, 53263400256,
  53548825600, 53829199168, 54104520960, 54374790976, 54640009216, 54900175680, 55155290368, 55405353280, 55650364416, 55890323776,
  56125231360, 56355087168, 56579891200, 56799643456, 57014343936, 57223992640, 57428589568, 57628134720, 57822628096, 58012069696,
  58196459520, 58375797568, 58550083840, 58719318336, 58883501056, 59042632000, 59196711168, 59345738560, 59489714176, 59628638016,
  59762510080, 59891330368, 60015098880, 60133815616, 60247480576, 60356093760, 60459655168, 60558164800, 60651622656, 60740028736,
  60823383040, 60901685568, 60974936320, 61043135296, 61106282496, 61164377920, 61217421568, 61265413440, 61308353536, 61346241856,
  61379078400, 61406863168, 61429596160, 61447277376, 61459906816, 61467484480, 61470010368, 61467484480, 61459906816, 61447277376,
  61429596160, 61406863168, 61379078400, 61346241856, 61308353536, 61265413440, 61217421568, 61164377920, 61106282496, 61043135296,
  60974936320, 60901685568, 60823383040, 60740028736, 60651622656, 60558164800, 60459655168, 60356093760, 60247480576, 60133815616,
  60015098880, 59891330368, 59762510080, 59628638016, 59489714176, 59345738560, 59196711168, 59042632000, 58883501056, 58719318336,
  58550083840, 58375797568, 58196459520, 58012069696, 57822628096, 57628134720, 57428589568, 57223992640, 57014343936, 56799643456,
  56579891200, 56355087168, 56125231360, 55890323776, 55650364416, 55405353280, 55155290368, 54900175680, 54640009216, 54374790976,
  54104520960, 53829199168, 53548825600, 53263400256, 52972923136, 52677394240, 52376813568, 52071181120, 51760496896, 51444760896,
  51123973120, 50798133568, 50467242240, 50131299136, 49790304256, 49444257600, 49093159168, 48737008960, 48375806976, 48009553216,
  47638247680, 47261890368, 46880481280, 46494020416, 46102507776, 45705943360, 45304327168, 44897659200, 44485939456, 44069167936,
  43647344640, 43220469568, 42788542720, 42351564096, 41909533696, 41462451520, 41010317568, 40553131840, 40090894336, 39623605056,
  39151264000, 38673871168, 38191426560, 37703930176, 37211382016, 36713782080, 36211130368, 35703426880, 35190671616, 34672864576,
  34150005760, 33622095168, 33089132800, 32551118656, 32008052736, 31459935040, 30906765568, 30348544320, 29785271296, 29216946496,
  28643569920, 28065141568, 27481661440, 26893129536, 26299545856, 25700910400, 25097223168, 24488484160, 23874693376, 23255850816,
  22631956480, 22003010368, 21369012480, 20729962816, 20085861376, 19436708160, 18782503168, 18123246400, 17458937856, 16789577536,
  16115165440, 15435701568, 14751185920, 14061618496, 13366999296, 12667328320, 11962605568, 11252831040, 10538004736, 9818126656,
  9093196800, 8363215168, 7628181760, 6888096576, 6142959616, 5392770880, 4637530368, 3877238080, 3111894016, 2341498176,
  1566050560, 785551168, 0]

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
[0, 113759457, 226805060, 339136837, 450754803, 561658957, 671849288, 781325771, 890088362, 998137004,
  1105471623, 1212092126, 1317998406, 1423190334, 1527667766, 1631430535, 1734478455, 1836811319, 1938428898, 2039330941,
  2139517172, 2238987291, 2337740972, 2435777863, 2533097585, 2629699729, 2725583857, 2820749502, 2915196163, 3008923307,
  3101930364, 3194216727, 3285781753, 3376624756, 3466745010, 3556141744, 3644814140, 3732761333, 3819982406, 3906476388,
  3992242251, 4077278906, 4161585198, 4245159906, 4328001733, 4410109305, 4491481163, 4572115755, 4652011430, 4731166428,
  4809578866, 4887246728, 4964167844, 5040339870, 5115760252, 5190431112, 5264354618, 5337532818, 5409967599, 5481660893,
  5552614596, 5622831287, 5692312184, 5761059114, 5829073866, 5896358192, 5962913807, 6028742389, 6093845577, 6158224974,
  6221882100, 6284818482, 6347035611, 6408534940, 6469317883, 6529385816, 6588740031, 6647381829, 6705312472, 6762533185,
  6819045152, 6874849471, 6929947250, 6984339559, 7038027427, 7091011844, 7143293761, 7194874088, 7245753696, 7295933361,
  7345413873, 7394195981, 7442280392, 7489667772, 7536358745, 7582354568, 7627657014, 7672266447, 7716183303, 7759407859,
  7801940346, 7843781070, 7884930172, 7925387748, 7965154577, 8004230655, 8042615930, 8080310302, 8117313623, 8153625695,
  8189246270, 8224175182, 8258412080, 8291956560, 8324808166, 8356966527, 8388431076, 8419201191, 8449276338, 8478655779,
  8507339159, 8535325768, 8562614682, 8589204915, 8615095419, 8640285078, 8664772873, 8688557553, 8711637799, 8734012220,
  8755679353, 8776637832, 8796886040, 8816422283, 8835244784, 8853351949, 8870741970, 8887412551, 8903361726, 8918587340,
  8933086969, 8946858406, 8959899000, 8972206391, 8983777665, 8994610095, 9004700753, 9014046572, 9022644388, 9030490873,
  9037582530, 9043915743, 9049486741, 9054291595, 9058326224, 9061586328, 9064067611, 9065765383, 9066674746, 9066790581,
  9066107535, 9064620000, 9062322106, 9059207694, 9055270303, 9050503141, 9044899150, 9038450773, 9031150037, 9022988514,
  9013957275, 9004046839, 8993247118, 8981547344, 8968936018, 8955400723, 8940928053, 8925503457, 8909111039, 8891733312,
  8873350835, 8853941763, 8833481187, 8811939409, 8789921983, 8767436831, 8744470574, 8721004227, 8697045733, 8672592210,
  8647734354, 8622297864, 8596363026, 8569926829, 8542986220, 8515538103, 8487579341, 8459106751, 8430117107, 8400601235,
  8370561722, 8339995199, 8308898250, 8277267407, 8245099150, 8212383718, 8179123683, 8145315363, 8110955033, 8076038885,
  8040556597, 8004510728, 7967897314, 7930712299, 7892951575, 7854610967, 7815686232, 7776173053, 7736060116, 7695349895,
  7654037851, 7612119365, 7569589737, 7526444186, 7482765618, 7438622411, 7393833226, 7348407677, 7302325483, 7255581145,
  7208184450, 7160114310, 7111364932, 7062025432, 7011994617, 6961266308, 6909834228, 6857691939, 6804832886, 6751250391,
  6696954752, 6641921807, 6586144434, 6529615317, 6472345010, 6414307834, 6355495999, 6295920213, 6235553538, 6174445166,
  6112548239, 6049834502, 5986294949, 5921920302, 5856701065, 5790648348, 5723731240, 5655939459, 5587262465, 5517689377,
  5447231507, 5375854840, 5303547521, 5230297361, 5156126102, 5081004594, 5004867454, 4927755230, 4849641450, 4770488999,
  4690323736, 4609085501, 4526809718, 4443421992, 4358943523, 4273345520, 4186607161, 4098712535, 4009637369, 3919356186,
  3827850088, 3735095441, 3641067746, 3545743278, 3449089726, 3351103054, 3251727931, 3150932528, 3048683286, 2944944472,
  2839677891, 2732843764, 2624398535, 2514296779, 2402489157, 2288934223, 2173560113, 2056305028, 1937101941, 1815877329,
  1692550503, 1567033037, 1439226371, 1309024943, 1176297659, 1040903555, 902680527, 761438991, 616956425, 468961169,
  317121444, 161016785, 0]

private def eVec130 : List Nat :=
[0, 18695565, 37215641, 55559667, 73727099, 91717411, 109530097, 127164668, 144620655, 161897605,
  178995082, 195912670, 212649968, 229206591, 245582173, 261776362, 277788825, 293619241, 309267308, 324732738,
  340015259, 355114612, 370030556, 384762861, 399311313, 413675714, 427855878, 441851632, 455662818, 469289290,
  482730918, 495987581, 509059174, 521945604, 534646787, 547162657, 559493155, 571638237, 583597869, 595372028,
  606960705, 618363900, 629581623, 640613898, 651460756, 662122242, 672598409, 682889321, 692995051, 702915683,
  712651310, 722202034, 731567969, 740749235, 749745963, 758559572, 767191471, 775643058, 783915719, 792010831,
  799929760, 807673861, 815244479, 822642948, 829870592, 836928726, 843818654, 850541669, 857099055, 863492087,
  869722028, 875790134, 881697649, 887445808, 893035837, 898468953, 903746363, 908869263, 913838844, 918656284,
  923322754, 927839415, 932207419, 936427909, 940502021, 944430881, 948215606, 951857304, 955357076, 958716013,
  961935199, 965015709, 967958610, 970764960, 973435809, 975972201, 978375168, 980645738, 982784928, 984793751,
  986673207, 988424293, 990047996, 991545296, 992917165, 994164568, 995288462, 996289798, 997169518, 997928558,
  998567846, 999088303, 999490843, 999776374, 999945795, 1000000000, 999939875, 999766299, 999480145, 999082279,
  998573560, 997954842, 997226969, 996390783, 995447115, 994396794, 993240638, 991979463, 990614076, 989145279,
  987573867, 985900630, 984126351, 982251807, 980277769, 978205003, 976034268, 973766318, 971401900, 968941757,
  966386626, 963737236, 960994312, 958158575, 955230738, 952211510, 949101593, 945901686, 942612480, 939234662,
  935768915, 932215914, 928576331, 924850831, 921040076, 917144721, 913165417, 909102810, 904957541, 900730245,
  896421554, 892032093, 887562484, 883013344, 878385284, 873678911, 868894828, 864033632, 859095917, 854082271,
  848993279, 843829520, 838591568, 833279995, 827895368, 822438247, 816909191, 811308754, 805637483, 799895924,
  794084618, 788204101, 782254906, 776237561, 770220216, 764202871, 758185526, 752168181, 746150836, 740133491,
  734116146, 728098801, 722081456, 716064111, 710046766, 704029421, 698012076, 691994731, 685977386, 679960041,
  673942696, 667925351, 661908006, 655890661, 649873316, 643855971, 637838626, 631821281, 625803936, 619786591,
  613769246, 607751901, 601734556, 595717211, 589699866, 583682521, 577665176, 571647831, 565630486, 559613141,
  553595796, 547578451, 541561106, 535543761, 529526416, 523509071, 517491726, 511474381, 505457036, 499439691,
  493422346, 487405001, 481387656, 475370311, 469352966, 463335621, 457318276, 451300931, 445283586, 439266241,
  433248896, 427231551, 421214206, 415196861, 409179516, 403162171, 397144826, 391127481, 385110136, 379092791,
  373075446, 367058101, 361040756, 355023411, 349006066, 342988721, 336971376, 330954030, 324936684, 318919338,
  312901992, 306884646, 300867300, 294849954, 288832608, 282815262, 276797916, 270780570, 264763224, 258745878,
  252728532, 246711186, 240693840, 234676494, 228659148, 222641802, 216624456, 210607110, 204589764, 198572418,
  192555072, 186537726, 180520380, 174503034, 168485688, 162468342, 156450996, 150433650, 144416304, 138398958,
  132381612, 126364266, 120346920, 114329574, 108312228, 102294882, 96277536, 90260190, 84242844, 78225498,
  72208152, 66190806, 60173460, 54156114, 48138768, 42121422, 36104076, 30086730, 24069384, 18052038,
  12034692, 6017346, 0]

private def u130 : List Nat :=
[0, 113759458, 226805061, 339136838, 450754804, 561658958, 671849289, 781325772, 890088363, 998137005,
  1105471624, 1212092127, 1317998407, 1423190335, 1527667767, 1631430536, 1734478456, 1836811320, 1938428899, 2039330942,
  2139517173, 2238987292, 2337740973, 2435777864, 2533097586, 2629699730, 2725583858, 2820749503, 2915196164, 3008923308,
  3101930365, 3194216728, 3285781754, 3376624757, 3466745011, 3556141745, 3644814141, 3732761334, 3819982407, 3906476389,
  3992242252, 4077278907, 4161585199, 4245159907, 4328001734, 4410109306, 4491481164, 4572115756, 4652011431, 4731166429,
  4809578867, 4887246729, 4964167845, 5040339871, 5115760253, 5190431113, 5264354619, 5337532819, 5409967600, 5481660894,
  5552614597, 5622831288, 5692312185, 5761059115, 5829073867, 5896358193, 5962913808, 6028742390, 6093845578, 6158224975,
  6221882101, 6284818483, 6347035612, 6408534941, 6469317884, 6529385817, 6588740032, 6647381830, 6705312473, 6762533186,
  6819045153, 6874849472, 6929947251, 6984339560, 7038027428, 7091011845, 7143293762, 7194874089, 7245753697, 7295933362,
  7345413874, 7394195982, 7442280393, 7489667773, 7536358746, 7582354569, 7627657015, 7672266448, 7716183304, 7759407860,
  7801940347, 7843781071, 7884930173, 7925387749, 7965154578, 8004230656, 8042615931, 8080310303, 8117313624, 8153625696,
  8189246271, 8224175183, 8258412081, 8291956561, 8324808167, 8356966528, 8388431077, 8419201192, 8449276339, 8478655780,
  8507339160, 8535325769, 8562614683, 8589204916, 8615095420, 8640285079, 8664772874, 8688557554, 8711637800, 8734012221,
  8755679354, 8776637833, 8796886041, 8816422284, 8835244785, 8853351950, 8870741971, 8887412552, 8903361727, 8918587341,
  8933086970, 8946858407, 8959899001, 8972206392, 8983777666, 8994610096, 9004700754, 9014046573, 9022644389, 9030490874,
  9037582531, 9043915744, 9049486742, 9054291596, 9058326225, 9061586329, 9064067612, 9065765384, 9066674747, 9066790582,
  9066107536, 9064620001, 9062322107, 9059207695, 9055270304, 9050503142, 9044899151, 9038450774, 9031150038, 9022988515,
  9013957276, 9004046840, 8993247119, 8981547345, 8968936019, 8955400724, 8940928054, 8925503458, 8909111040, 8891733313,
  8873350836, 8853941764, 8833481188, 8811939410, 8789921984, 8767436832, 8744470575, 8721004228, 8697045734, 8672592211,
  8647734355, 8622297865, 8596363027, 8569926830, 8542986221, 8515538104, 8487579342, 8459106752, 8430117108, 8400601236,
  8370561723, 8339995200, 8308898251, 8277267408, 8245099151, 8212383719, 8179123684, 8145315364, 8110955034, 8076038886,
  8040556598, 8004510729, 7967897315, 7930712300, 7892951576, 7854610968, 7815686233, 7776173054, 7736060117, 7695349896,
  7654037852, 7612119366, 7569589738, 7526444187, 7482765619, 7438622412, 7393833227, 7348407678, 7302325484, 7255581146,
  7208184451, 7160114311, 7111364933, 7062025433, 7011994618, 6961266309, 6909834229, 6857691940, 6804832887, 6751250392,
  6696954753, 6641921808, 6586144435, 6529615318, 6472345011, 6414307835, 6355496000, 6295920214, 6235553539, 6174445167,
  6112548240, 6049834503, 5986294950, 5921920303, 5856701066, 5790648349, 5723731241, 5655939460, 5587262466, 5517689378,
  5447231508, 5375854841, 5303547522, 5230297362, 5156126103, 5081004595, 5004867455, 4927755231, 4849641451, 4770489000,
  4690323737, 4609085502, 4526809719, 4443421993, 4358943524, 4273345521, 4186607162, 4098712536, 4009637370, 3919356187,
  3827850089, 3735095442, 3641067747, 3545743279, 3449089727, 3351103055, 3251727932, 3150932529, 3048683287, 2944944473,
  2839677892, 2732843765, 2624398536, 2514296780, 2402489158, 2288934224, 2173560114, 2056305029, 1937101942, 1815877330,
  1692550504, 1567033038, 1439226372, 1309024944, 1176297660, 1040903556, 902680528, 761438992, 616956426, 468961170,
  317121445, 161016786, 0]

private def c172_out : List Nat :=
[0, 94344506, 188104749, 281281476, 373875417, 465887284, 557317769, 648167545, 738437298, 828127693,
  917239348, 1005772861, 1093728841, 1181107878, 1267910606, 1354137576, 1439789226, 1524866038, 1609368474, 1693297520,
  1776653144, 1859435780, 1941645843, 2023283726, 2104349804, 2184844430, 2264767937, 2344120637, 2422902787, 2501114657,
  2578756497, 2655828535, 2732330978, 2808264010, 2883627758, 2958422363, 3032647945, 3106304600, 3179392401, 3251911362,
  3323861511, 3395242853, 3466055369, 3536299017, 3605973730, 3675079417, 3743615963, 3811583187, 3878980924, 3945808983,
  4012067148, 4077755176, 4142872798, 4207420229, 4271398079, 4334805902, 4397643309, 4459909795, 4521604828, 4582727934,
  4643278519, 4703255960, 4762660156, 4821490416, 4879746020, 4937426213, 4994530208, 5051057185, 5107006289, 5162376730,
  5217167582, 5271377883, 5325006635, 5378052906, 5430515620, 5482393662, 5533685986, 5584391395, 5634508986, 5684037588,
  5732975872, 5781322464, 5829075946, 5876234851, 5922797786, 5968763186, 6014129435, 6058894865, 6103057756, 6146616461,
  6189569147, 6231913921, 6273648831, 6314772062, 6355281641, 6395175225, 6434450721, 6473105894, 6511138307, 6548545685,
  6585325419, 6621475119, 6656991977, 6691873325, 6726116341, 6759718101, 6792675603, 6824985722, 6856645203, 6887650699,
  6917998746, 6947685757, 6976708027, 7005061685, 7032742859, 7059747377, 7086070906, 7111708943, 7136656803, 7160909604,
  7184462263, 7207309472, 7229445689, 7250865116, 7271561748, 7291529196, 7310760748, 7329249341, 7346987523, 7363967415,
  7380180669, 7395618410, 7410271199, 7424128886, 7437180559, 7449414420, 7460817633, 7471376134, 7481074350, 7489894847,
  7497817807, 7504819390, 7511436608, 7517667756, 7523511103, 7528964909, 7534089013, 7538910661, 7543335432, 7547361523,
  7550982845, 7554201823, 7557016598, 7559425290, 7561425998, 7563012415, 7564186992, 7564947768, 7565292762, 7565219972,
  7564722852, 7563794773, 7562442777, 7560673991, 7558467804, 7555817357, 7552739197, 7549226433, 7545281604, 7540926400,
  7536125044, 7530870393, 7525164939, 7519016109, 7512411698, 7505349277, 7497826376, 7489840518, 7481389183, 7472474926,
  7463095197, 7453242244, 7442913410, 7432111282, 7420833173, 7409087002, 7396859388, 7384131343, 7370910807, 7357194895,
  7343074301, 7328374721, 7313176438, 7297476438, 7281271664, 7264559018, 7247335359, 7229597503, 7211342219, 7192560330,
  7173254419, 7153421115, 7133056997, 7112158595, 7090722385, 7068738602, 7046209814, 7023132336, 6999502439, 6975316310,
  6950563624, 6925246936, 6899362277, 6872905588, 6845872756, 6818259601, 6790061875, 6761275258, 6731888431, 6701903862,
  6671317008, 6640123245, 6608317868, 6575896090, 6542940813, 6509520408, 6475453532, 6440749791, 6405388901, 6369365355,
  6332688934, 6295338544, 6257308385, 6218687567, 6179374890, 6139364167, 6098649115, 6057223289, 6015080126, 5972212941,
  5928632023, 5884313202, 5839249348, 5793433136, 5746875111, 5699549585, 5651448758, 5602583329, 5552926350, 5502527003,
  5451338419, 5399332331, 5346499723, 5292831305, 5238317568, 5182969610, 5126756507, 5069667964, 5011693426, 4952821999,
  4893064979, 4832388336, 4770780198, 4708228360, 4644754545, 4580329586, 4514888081, 4448470558, 4381050523, 4312590840,
  4243117346, 4172569857, 4100983772, 4028284669, 3954493722, 3879582110, 3803528980, 3726318390, 3647926032, 3568326392,
  3487500536, 3405424788, 3322074605, 3237426216, 3151447262, 3064133653, 2975430001, 2885304416, 2793723274, 2700650769,
  2606048629, 2509876989, 2412092201, 2312648736, 2211497144, 2108595852, 2003872856, 1897266200, 1788708676, 1678126558,
  1565438920, 1450557061, 1333382095, 1213808070, 1091703414, 966926566, 839314655, 708677073, 574789866, 437379225,
  296109790, 150553933, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 312 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 182 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 52420956 52827320 1000000 tailC_130_1024 182 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 103789009806 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    103789009806 * 406364 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 312, (runPrimalTours 312 130 1024 40 (gsInitList180 312)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 312) (b := 130) (epsP := 1024) (s_sub_b := 182) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 52420956) (bp := 52827320) (p := 406364) (q := 1000000)
    (D := 1000000000) (A := 103789009806) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 312 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 140) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 312 W14_D_FIN W14_EPS_172 (runCone 312 w14OuterCone c172_out) = 94344505 := by
  change gsClosingVal 312 172 44000 c172_out = 94344505
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 94344505 D24 (16637966 * 16637966) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 312 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 312 312 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 312 312 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 312, (gsSchedUQ24_180 312 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 312 w14OuterStages = (runPrimalTours 312 172 W14_EPS_172 11 (runPrimalTours 312 130 W14_EPS_PRE 40 (gsInitList180 312))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 312 w14OuterStages = (runPrimalTours 312 172 44000 11 (runPrimalTours 312 130 1024 40 (gsInitList180 312))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 312 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 312) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 312) (le_refl 312)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 312) (le_refl 312)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 94344505 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 312 W14_D_FIN W14_EPS_172
            (runCone 312 w14OuterCone (gsSchedUQ24_180 312 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 312 W14_D_FIN W14_EPS_172 (runCone 312 w14OuterCone c172_out) := hmono_n
      _ = 94344505 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((94344505 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((16637966 * 16637966 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
