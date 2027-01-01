import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 324` Hermite Multiplier (`gamma = 18436034 / 1000000 = 18.436034`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `97787573` (`gamma_exact = 18.435843 <= 18.436034`).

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
def W14_GAMMA_NUM : Nat := 18436034
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 12 W14_EPS_172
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
[0, 815861824, 1626671872, 2432430144, 3233136640, 4028791360, 4819394304, 5604945472, 6385444864, 7160892480,
  7931288320, 8696632384, 9456924672, 10212165184, 10962353920, 11707490880, 12447576064, 13182609472, 13912591104, 14637520960,
  15357399040, 16072225344, 16781999872, 17486722624, 18186393600, 18881012800, 19570580224, 20255095872, 20934559744, 21608971840,
  22278332160, 22942640704, 23601897472, 24256102464, 24905255680, 25549357120, 26188406784, 26822404672, 27451350784, 28075245120,
  28694087680, 29307878464, 29916617472, 30520304704, 31118940160, 31712523840, 32301055744, 32884535872, 33462964224, 34036340800,
  34604665600, 35167938624, 35726159872, 36279329344, 36827447040, 37370512960, 37908527104, 38441489472, 38969400064, 39492258880,
  40010065920, 40522821184, 41030524672, 41533176384, 42030776320, 42523324480, 43010820864, 43493265472, 43970658304, 44442999360,
  44910288640, 45372526144, 45829711872, 46281845824, 46728928000, 47170958400, 47607937024, 48039863872, 48466738944, 48888562240,
  49305333760, 49717053504, 50123721472, 50525337664, 50921902080, 51313414720, 51699875584, 52081284672, 52457641984, 52828947520,
  53195201280, 53556403264, 53912553472, 54263651904, 54609698560, 54950693440, 55286636544, 55617527872, 55943367424, 56264155200,
  56579891200, 56890575424, 57196207872, 57496788544, 57792317440, 58082794560, 58368219904, 58648593472, 58923915264, 59194185280,
  59459403520, 59719569984, 59974684672, 60224747584, 60469758720, 60709718080, 60944625664, 61174481472, 61399285504, 61619037760,
  61833738240, 62043386944, 62247983872, 62447529024, 62642022400, 62831464000, 63015853824, 63195191872, 63369478144, 63538712640,
  63702895360, 63862026304, 64016105472, 64165132864, 64309108480, 64448032320, 64581904384, 64710724672, 64834493184, 64953209920,
  65066874880, 65175488064, 65279049472, 65377559104, 65471016960, 65559423040, 65642777344, 65721079872, 65794330624, 65862529600,
  65925676800, 65983772224, 66036815872, 66084807744, 66127747840, 66165636160, 66198472704, 66226257472, 66248990464, 66266671680,
  66279301120, 66286878784, 66289404672, 66286878784, 66279301120, 66266671680, 66248990464, 66226257472, 66198472704, 66165636160,
  66127747840, 66084807744, 66036815872, 65983772224, 65925676800, 65862529600, 65794330624, 65721079872, 65642777344, 65559423040,
  65471016960, 65377559104, 65279049472, 65175488064, 65066874880, 64953209920, 64834493184, 64710724672, 64581904384, 64448032320,
  64309108480, 64165132864, 64016105472, 63862026304, 63702895360, 63538712640, 63369478144, 63195191872, 63015853824, 62831464000,
  62642022400, 62447529024, 62247983872, 62043386944, 61833738240, 61619037760, 61399285504, 61174481472, 60944625664, 60709718080,
  60469758720, 60224747584, 59974684672, 59719569984, 59459403520, 59194185280, 58923915264, 58648593472, 58368219904, 58082794560,
  57792317440, 57496788544, 57196207872, 56890575424, 56579891200, 56264155200, 55943367424, 55617527872, 55286636544, 54950693440,
  54609698560, 54263651904, 53912553472, 53556403264, 53195201280, 52828947520, 52457641984, 52081284672, 51699875584, 51313414720,
  50921902080, 50525337664, 50123721472, 49717053504, 49305333760, 48888562240, 48466738944, 48039863872, 47607937024, 47170958400,
  46728928000, 46281845824, 45829711872, 45372526144, 44910288640, 44442999360, 43970658304, 43493265472, 43010820864, 42523324480,
  42030776320, 41533176384, 41030524672, 40522821184, 40010065920, 39492258880, 38969400064, 38441489472, 37908527104, 37370512960,
  36827447040, 36279329344, 35726159872, 35167938624, 34604665600, 34036340800, 33462964224, 32884535872, 32301055744, 31712523840,
  31118940160, 30520304704, 29916617472, 29307878464, 28694087680, 28075245120, 27451350784, 26822404672, 26188406784, 25549357120,
  24905255680, 24256102464, 23601897472, 22942640704, 22278332160, 21608971840, 20934559744, 20255095872, 19570580224, 18881012800,
  18186393600, 17486722624, 16781999872, 16072225344, 15357399040, 14637520960, 13912591104, 13182609472, 12447576064, 11707490880,
  10962353920, 10212165184, 9456924672, 8696632384, 7931288320, 7160892480, 6385444864, 5604945472, 4819394304, 4028791360,
  3233136640, 2432430144, 1626671872, 815861824, 0]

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
[0, 117946647, 235178275, 351695030, 467497051, 582584469, 696957407, 810615978, 923560287, 1035790428,
  1147306487, 1258108538, 1368196643, 1477570855, 1586231213, 1694177745, 1801410465, 1907929374, 2013734460, 2118825697,
  2223203043, 2326866439, 2429815812, 2532051070, 2633572104, 2734378787, 2834470973, 2933848496, 3032511171, 3130458790,
  3227691124, 3324207921, 3420008906, 3515093779, 3609462214, 3703113859, 3796048335, 3888265233, 3979764116, 4070544515,
  4160605931, 4249947829, 4338569640, 4426470758, 4513650538, 4600108296, 4685843304, 4770854792, 4855141942, 4938703889,
  5021539717, 5103648454, 5185029071, 5265680480, 5345601527, 5424790989, 5503247570, 5580969896, 5657956508, 5734205854,
  5809716284, 5884486036, 5958513228, 6031795844, 6104331715, 6176118496, 6247153632, 6317439246, 6386977506, 6455770461,
  6523819996, 6591128044, 6657696501, 6723527946, 6788623598, 6852985282, 6916614789, 6979513870, 7041684240, 7103127576,
  7163845518, 7223839669, 7283111549, 7341662686, 7399494570, 7456608653, 7513006350, 7568689038, 7623658008, 7677914560,
  7731459957, 7784295424, 7836422146, 7887841220, 7938553754, 7988560817, 8037863439, 8086462610, 8134359281, 8181554363,
  8228048725, 8273843145, 8318938412, 8363335274, 8407034440, 8450036574, 8492342301, 8533952878, 8574870078, 8615094265,
  8654625876, 8693465186, 8731612428, 8769067907, 8805831764, 8841904094, 8877285677, 8911976509, 8945976538, 8979285664,
  9011903739, 9043830565, 9075065895, 9105609561, 9135461213, 9164620448, 9193086809, 9220859924, 9247939227, 9274324097,
  9300013998, 9325008193, 9349306328, 9372907691, 9395811359, 9418016347, 9439521605, 9460326019, 9480428568, 9499828003,
  9518523003, 9536512178, 9553794065, 9570367298, 9586230261, 9601381258, 9615818513, 9629540432, 9642545207, 9654830543,
  9666394472, 9677234840, 9687349223, 9696735415, 9705390763, 9713312908, 9720498937, 9726946122, 9732651534, 9737612107,
  9741824677, 9745285916, 9747992327, 9749940294, 9751126047, 9751545656, 9751195039, 9750069898, 9748165935, 9745478462,
  9742002580, 9737733170, 9732664878, 9726792097, 9720108958, 9712609301, 9704286664, 9695134256, 9685145019, 9674311397,
  9662625415, 9650078646, 9636662161, 9622366479, 9607181512, 9591096492, 9574099921, 9556179381, 9537321465, 9517511624,
  9496733960, 9474970987, 9452203264, 9428408947, 9403563125, 9377636102, 9351233430, 9324363032, 9297011529, 9269159937,
  9240816197, 9211977428, 9182734326, 9152912590, 9122592507, 9091771064, 9060445209, 9028611847, 8996267839, 8963410003,
  8930035114, 8896133996, 8861709237, 8826757469, 8791275274, 8755259185, 8718705683, 8681605005, 8643959724, 8605766159,
  8567020584, 8527719191, 8487851657, 8447420543, 8406421883, 8364851623, 8322705654, 8279979801, 8236669820, 8192771396,
  8148273214, 8103177747, 8057480457, 8011176725, 7964261851, 7916731054, 7868667240, 7820138787, 7770964357, 7721153562,
  7670686123, 7619556540, 7567774599, 7515319213, 7462184589, 7408459843, 7354043783, 7298930228, 7243112902, 7186585367,
  7129341068, 7071373328, 7012692444, 6953274253, 6893111634, 6832197271, 6770541719, 6708119297, 6644922216, 6580961184,
  6516209263, 6450715646, 6384433474, 6317334491, 6249409692, 6180649799, 6111045316, 6040607353, 5969304999, 5897127972,
  5824065732, 5750107398, 5675264282, 5599502370, 5522809805, 5445174399, 5366617894, 5287111140, 5206588754, 5125091284,
  5042592258, 4959054561, 4874504052, 4788880571, 4702219542, 4614446570, 4525582856, 4435599608, 4344476003, 4252196131,
  4158735719, 4064069290, 3968177947, 3871038055, 3772625114, 3672915400, 3571876602, 3469504684, 3365744315, 3260563666,
  3153929179, 3045805120, 2936153294, 2824933921, 2712103447, 2597616445, 2481423577, 2363483397, 2243724041, 2122083711,
  1998495378, 1872885521, 1745173449, 1615270738, 1483078826, 1348492153, 1211379624, 1071600274, 928992001, 783365219,
  634497407, 482116905, 325891935, 165402030, 0]

private def eVec130 : List Nat :=
[0, 17606219, 35059361, 52358900, 69504325, 86495144, 103330879, 120011072, 136535278, 152903070,
  169114035, 185167778, 201063918, 216802089, 232381940, 247803135, 263065353, 278168287, 293111644, 307895143,
  322518522, 336981526, 351283919, 365425474, 379405980, 393225236, 406883057, 420379266, 433713703, 446886217,
  459896669, 472744933, 485430894, 497954448, 510315502, 522513975, 534549797, 546422908, 558133257, 569680807,
  581065527, 592287401, 603346419, 614242581, 624975899, 635546393, 645954092, 656199035, 666281269, 676200851,
  685957847, 695552329, 704984381, 714254094, 723361566, 732306904, 741090224, 749711648, 758171307, 766469339,
  774605889, 782581110, 790395163, 798048214, 805540439, 812872016, 820043136, 827055030, 833908926, 840606037,
  847147570, 853534722, 859768680, 865850622, 871781719, 877563130, 883196006, 888681491, 894020718, 899214812,
  904264890, 909172059, 913937419, 918562060, 923047065, 927393509, 931602456, 935674965, 939612085, 943414858,
  947084316, 950621487, 954027386, 957303024, 960449403, 963467518, 966358354, 969122891, 971762101, 974276947,
  976668386, 978937368, 981084834, 983111720, 985018952, 986807451, 988478131, 990031897, 991469649, 992792280,
  994000675, 995095713, 996078266, 996949198, 997709370, 998359632, 998900830, 999333803, 999659383, 999878398,
  999991665, 1000000000, 999904209, 999705092, 999403446, 999000057, 998495711, 997891181, 997187240, 996384652,
  995484177, 994486565, 993392566, 992202921, 990918365, 989539628, 988067435, 986502504, 984845550, 983097279,
  981258395, 979329595, 977311569, 975205005, 973010583, 970728980, 968360865, 965906905, 963367760, 960744084,
  958036529, 955245740, 952372356, 949417013, 946380342, 943262968, 940065511, 936788589, 933432812, 929998787,
  926487116, 922898395, 919233218, 915492173, 911675844, 907784809, 903819643, 899780916, 895669195, 891485040,
  887229010, 882901656, 878503528, 874035170, 869497121, 864889919, 860214095, 855470177, 850658689, 845780151,
  840835078, 835823982, 830747371, 825605749, 820399616, 815129468, 809795798, 804399095, 798939843, 793418523,
  787835613, 782191586, 776486913, 770722061, 764897491, 759013665, 753129839, 747246013, 741362187, 735478361,
  729594535, 723710709, 717826883, 711943057, 706059231, 700175405, 694291579, 688407753, 682523927, 676640101,
  670756275, 664872449, 658988623, 653104797, 647220970, 641337143, 635453316, 629569489, 623685662, 617801835,
  611918008, 606034181, 600150354, 594266527, 588382700, 582498873, 576615046, 570731219, 564847392, 558963565,
  553079738, 547195911, 541312084, 535428257, 529544430, 523660603, 517776776, 511892949, 506009122, 500125295,
  494241468, 488357641, 482473814, 476589987, 470706160, 464822333, 458938506, 453054679, 447170852, 441287025,
  435403198, 429519371, 423635544, 417751717, 411867890, 405984063, 400100236, 394216409, 388332582, 382448755,
  376564928, 370681101, 364797274, 358913447, 353029620, 347145793, 341261966, 335378139, 329494312, 323610485,
  317726658, 311842831, 305959004, 300075177, 294191350, 288307523, 282423696, 276539869, 270656042, 264772215,
  258888388, 253004561, 247120734, 241236907, 235353080, 229469253, 223585426, 217701599, 211817772, 205933945,
  200050118, 194166291, 188282464, 182398637, 176514810, 170630983, 164747156, 158863329, 152979502, 147095675,
  141211848, 135328021, 129444194, 123560367, 117676540, 111792713, 105908886, 100025059, 94141232, 88257405,
  82373578, 76489751, 70605924, 64722097, 58838270, 52954443, 47070616, 41186789, 35302962, 29419135,
  23535308, 17651481, 11767654, 5883827, 0]

private def u130 : List Nat :=
[0, 117946648, 235178276, 351695031, 467497052, 582584470, 696957408, 810615979, 923560288, 1035790429,
  1147306488, 1258108539, 1368196644, 1477570856, 1586231214, 1694177746, 1801410466, 1907929375, 2013734461, 2118825698,
  2223203044, 2326866440, 2429815813, 2532051071, 2633572105, 2734378788, 2834470974, 2933848497, 3032511172, 3130458791,
  3227691125, 3324207922, 3420008907, 3515093780, 3609462215, 3703113860, 3796048336, 3888265234, 3979764117, 4070544516,
  4160605932, 4249947830, 4338569641, 4426470759, 4513650539, 4600108297, 4685843305, 4770854793, 4855141943, 4938703890,
  5021539718, 5103648455, 5185029072, 5265680481, 5345601528, 5424790990, 5503247571, 5580969897, 5657956509, 5734205855,
  5809716285, 5884486037, 5958513229, 6031795845, 6104331716, 6176118497, 6247153633, 6317439247, 6386977507, 6455770462,
  6523819997, 6591128045, 6657696502, 6723527947, 6788623599, 6852985283, 6916614790, 6979513871, 7041684241, 7103127577,
  7163845519, 7223839670, 7283111550, 7341662687, 7399494571, 7456608654, 7513006351, 7568689039, 7623658009, 7677914561,
  7731459958, 7784295425, 7836422147, 7887841221, 7938553755, 7988560818, 8037863440, 8086462611, 8134359282, 8181554364,
  8228048726, 8273843146, 8318938413, 8363335275, 8407034441, 8450036575, 8492342302, 8533952879, 8574870079, 8615094266,
  8654625877, 8693465187, 8731612429, 8769067908, 8805831765, 8841904095, 8877285678, 8911976510, 8945976539, 8979285665,
  9011903740, 9043830566, 9075065896, 9105609562, 9135461214, 9164620449, 9193086810, 9220859925, 9247939228, 9274324098,
  9300013999, 9325008194, 9349306329, 9372907692, 9395811360, 9418016348, 9439521606, 9460326020, 9480428569, 9499828004,
  9518523004, 9536512179, 9553794066, 9570367299, 9586230262, 9601381259, 9615818514, 9629540433, 9642545208, 9654830544,
  9666394473, 9677234841, 9687349224, 9696735416, 9705390764, 9713312909, 9720498938, 9726946123, 9732651535, 9737612108,
  9741824678, 9745285917, 9747992328, 9749940295, 9751126048, 9751545657, 9751195040, 9750069899, 9748165936, 9745478463,
  9742002581, 9737733171, 9732664879, 9726792098, 9720108959, 9712609302, 9704286665, 9695134257, 9685145020, 9674311398,
  9662625416, 9650078647, 9636662162, 9622366480, 9607181513, 9591096493, 9574099922, 9556179382, 9537321466, 9517511625,
  9496733961, 9474970988, 9452203265, 9428408948, 9403563126, 9377636103, 9351233431, 9324363033, 9297011530, 9269159938,
  9240816198, 9211977429, 9182734327, 9152912591, 9122592508, 9091771065, 9060445210, 9028611848, 8996267840, 8963410004,
  8930035115, 8896133997, 8861709238, 8826757470, 8791275275, 8755259186, 8718705684, 8681605006, 8643959725, 8605766160,
  8567020585, 8527719192, 8487851658, 8447420544, 8406421884, 8364851624, 8322705655, 8279979802, 8236669821, 8192771397,
  8148273215, 8103177748, 8057480458, 8011176726, 7964261852, 7916731055, 7868667241, 7820138788, 7770964358, 7721153563,
  7670686124, 7619556541, 7567774600, 7515319214, 7462184590, 7408459844, 7354043784, 7298930229, 7243112903, 7186585368,
  7129341069, 7071373329, 7012692445, 6953274254, 6893111635, 6832197272, 6770541720, 6708119298, 6644922217, 6580961185,
  6516209264, 6450715647, 6384433475, 6317334492, 6249409693, 6180649800, 6111045317, 6040607354, 5969305000, 5897127973,
  5824065733, 5750107399, 5675264283, 5599502371, 5522809806, 5445174400, 5366617895, 5287111141, 5206588755, 5125091285,
  5042592259, 4959054562, 4874504053, 4788880572, 4702219543, 4614446571, 4525582857, 4435599609, 4344476004, 4252196132,
  4158735720, 4064069291, 3968177948, 3871038056, 3772625115, 3672915401, 3571876603, 3469504685, 3365744316, 3260563667,
  3153929180, 3045805121, 2936153295, 2824933922, 2712103448, 2597616446, 2481423578, 2363483398, 2243724042, 2122083712,
  1998495379, 1872885522, 1745173450, 1615270739, 1483078827, 1348492154, 1211379625, 1071600275, 928992002, 783365220,
  634497408, 482116906, 325891936, 165402031, 0]

private def c172_out : List Nat :=
[0, 97787574, 194980081, 291578516, 387583910, 482997168, 577819149, 672050805, 765693040, 858746770,
  951213030, 1043092642, 1134386382, 1225095034, 1315219423, 1404760296, 1493718383, 1582094396, 1669889027, 1757102949,
  1843736848, 1929791389, 2015267190, 2100164849, 2184484975, 2268228158, 2351395032, 2433986148, 2516001944, 2597442902,
  2678309484, 2758602676, 2838322446, 2917469228, 2996043437, 3074045466, 3151475690, 3228334462, 3304622115, 3380338961,
  3455485257, 3530061274, 3604067260, 3677503444, 3750370033, 3822667211, 3894395105, 3965553857, 4036143585, 4106164386,
  4175616333, 4244499440, 4312813735, 4380559223, 4447735885, 4514343679, 4580382538, 4645852371, 4710753063, 4775084433,
  4838846316, 4902038521, 4964660832, 5026713006, 5088194774, 5149106351, 5209448347, 5269220316, 5328421869, 5387052502,
  5445111681, 5502598933, 5559513664, 5615855252, 5671623594, 5726818001, 5781437751, 5835482090, 5888950231, 5941841354,
  5994154604, 6045889191, 6097044189, 6147618636, 6197611534, 6247021951, 6295848811, 6344090999, 6391747469, 6438817025,
  6485298762, 6531191510, 6576493940, 6621204679, 6665322307, 6708845358, 6751772439, 6794101985, 6835832380, 6876961957,
  6917488994, 6957411845, 6996728677, 7035437597, 7073536653, 7111024030, 7147897755, 7184155485, 7219795128, 7254814448,
  7289211007, 7322982532, 7356126412, 7388640258, 7420521262, 7451766756, 7482373919, 7512339825, 7541661473, 7570335738,
  7598359365, 7625729007, 7652441200, 7678492357, 7703878773, 7728596578, 7752641899, 7776010564, 7798698240, 7820700423,
  7842012429, 7862629377, 7882546183, 7901757538, 7920257901, 7938041474, 7955102252, 7971433847, 7987029546, 8001882285,
  8015984613, 8029328651, 8041906051, 8053707938, 8064724873, 8074946707, 8084362526, 8092960533, 8100727892, 8107650540,
  8113712902, 8118897545, 8123184651, 8126550380, 8129531744, 8132127039, 8134334533, 8136152486, 8137640737, 8138826531,
  8139615448, 8140005685, 8139991153, 8139574278, 8138753200, 8137526038, 8135890892, 8133841455, 8131380178, 8128505101,
  8125214241, 8121505597, 8117372624, 8112808691, 8107820842, 8102416203, 8096574162, 8090287861, 8083573848, 8076425230,
  8068844547, 8060853489, 8052416280, 8043525776, 8034184468, 8024399785, 8014159521, 8003461246, 7992302491, 7980680779,
  7968593591, 7956043480, 7943027898, 7929539091, 7915574403, 7901136422, 7886222459, 7870840435, 7854976967, 7838613068,
  7821756678, 7804404913, 7786648465, 7768313031, 7749478894, 7730143040, 7710302412, 7689953913, 7669094401, 7647720691,
  7625829553, 7603411810, 7580470045, 7557000887, 7533000915, 7508466659, 7483394595, 7457774958, 7431610316, 7404896984,
  7377631233, 7349809251, 7321420711, 7292468169, 7262947656, 7232855113, 7202186427, 7170937418, 7139103839, 7106681369,
  7073658688, 7040038265, 7005815557, 6970985940, 6935544709, 6899487078, 6862895947, 6825839689, 6788136959, 6749797364,
  6710800620, 6671141220, 6630828945, 6589842701, 6548176688, 6505920016, 6462971486, 6419324910, 6374974005, 6329912326,
  6284133309, 6237630270, 6190413498, 6142458823, 6093759115, 6044307049, 5994113171, 5943151791, 5891415110, 5838913827,
  5785620994, 5731585793, 5676761355, 5621119413, 5564650951, 5507346679, 5449197089, 5390213278, 5330364321, 5269639924,
  5208029533, 5145522252, 5082129378, 5017816881, 4952572889, 4886385197, 4819275529, 4751214716, 4682137357, 4612083980,
  4541028091, 4468932555, 4395823207, 4321639864, 4246417925, 4170082968, 4092656167, 4014108701, 3934419717, 3853573273,
  3771545061, 3688309568, 3603847858, 3518136256, 3431150219, 3342865977, 3253251169, 3162301706, 3069962200, 2976200761,
  2880983765, 2784275406, 2686037412, 2586229918, 2484809276, 2381729958, 2276942512, 2170405366, 2062046517, 1951804007,
  1839610629, 1725392657, 1609069165, 1490551452, 1369740632, 1246530753, 1120790243, 992377541, 861129776, 726856340,
  589333279, 448286785, 303381497, 154189787, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 324 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 194 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 56109969 56544930 1000000 tailC_130_1024 194 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 110550462140 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    110550462140 * 434961 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 324, (runPrimalTours 324 130 1024 40 (gsInitList180 324)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 324) (b := 130) (epsP := 1024) (s_sub_b := 194) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 56109969) (bp := 56544930) (p := 434961) (q := 1000000)
    (D := 1000000000) (A := 110550462140) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 324 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 152) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 324 W14_D_FIN W14_EPS_172 (runCone 324 w14OuterCone c172_out) = 97787573 := by
  change gsClosingVal 324 172 44000 c172_out = 97787573
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 97787573 D24 (18436034 * 18436034) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 324 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 324 324 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 324 324 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 324, (gsSchedUQ24_180 324 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 324 w14OuterStages = (runPrimalTours 324 172 W14_EPS_172 12 (runPrimalTours 324 130 W14_EPS_PRE 40 (gsInitList180 324))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 324 w14OuterStages = (runPrimalTours 324 172 44000 12 (runPrimalTours 324 130 1024 40 (gsInitList180 324))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 324 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 324) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 324) (le_refl 324)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 324) (le_refl 324)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 97787573 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 324 W14_D_FIN W14_EPS_172
            (runCone 324 w14OuterCone (gsSchedUQ24_180 324 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 324 W14_D_FIN W14_EPS_172 (runCone 324 w14OuterCone c172_out) := hmono_n
      _ = 97787573 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((97787573 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((18436034 * 18436034 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
