import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 461` Hermite Multiplier (`gamma = 609393 / 10000 = 60.939300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `137904622` (`gamma_exact = 60.939283 <= 60.939300`).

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
def W14_GAMMA_NUM : Nat := 609393
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 24 W14_EPS_172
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
[0, 1161908480, 2318765184, 3470570112, 4617323264, 5759024640, 6895674240, 8027272064, 9153818112, 10275312384,
  11391754880, 12503145600, 13609484544, 14710771712, 15807007104, 16898190720, 17984322560, 19065402624, 20141430912, 21212407424,
  22278332160, 23339205120, 24395026304, 25445795712, 26491513344, 27532179200, 28567793280, 29598355584, 30623866112, 31644324864,
  32659731840, 33670087040, 34675390464, 35675642112, 36670841984, 37660990080, 38646086400, 39626130944, 40601123712, 41571064704,
  42535953920, 43495791360, 44450577024, 45400310912, 46344993024, 47284623360, 48219201920, 49148728704, 50073203712, 50992626944,
  51906998400, 52816318080, 53720585984, 54619802112, 55513966464, 56403079040, 57287139840, 58166148864, 59040106112, 59909011584,
  60772865280, 61631667200, 62485417344, 63334115712, 64177762304, 65016357120, 65849900160, 66678391424, 67501830912, 68320218624,
  69133554560, 69941838720, 70745071104, 71543251712, 72336380544, 73124457600, 73907482880, 74685456384, 75458378112, 76226248064,
  76989066240, 77746832640, 78499547264, 79247210112, 79989821184, 80727380480, 81459888000, 82187343744, 82909747712, 83627099904,
  84339400320, 85046648960, 85748845824, 86445990912, 87138084224, 87825125760, 88507115520, 89184053504, 89855939712, 90522774144,
  91184556800, 91841287680, 92492966784, 93139594112, 93781169664, 94417693440, 95049165440, 95675585664, 96296954112, 96913270784,
  97524535680, 98130748800, 98731910144, 99328019712, 99919077504, 100505083520, 101086037760, 101661940224, 102232790912, 102798589824,
  103359336960, 103915032320, 104465675904, 105011267712, 105551807744, 106087296000, 106617732480, 107143117184, 107663450112, 108178731264,
  108688960640, 109194138240, 109694264064, 110189338112, 110679360384, 111164330880, 111644249600, 112119116544, 112588931712, 113053695104,
  113513406720, 113968066560, 114417674624, 114862230912, 115301735424, 115736188160, 116165589120, 116589938304, 117009235712, 117423481344,
  117832675200, 118236817280, 118635907584, 119029946112, 119418932864, 119802867840, 120181751040, 120555582464, 120924362112, 121288089984,
  121646766080, 122000390400, 122348962944, 122692483712, 123030952704, 123364369920, 123692735360, 124016049024, 124334310912, 124647521024,
  124955679360, 125258785920, 125556840704, 125849843712, 126137794944, 126420694400, 126698542080, 126971337984, 127239082112, 127501774464,
  127759415040, 128012003840, 128259540864, 128502026112, 128739459584, 128971841280, 129199171200, 129421449344, 129638675712, 129850850304,
  130057973120, 130260044160, 130457063424, 130649030912, 130835946624, 131017810560, 131194622720, 131366383104, 131533091712, 131694748544,
  131851353600, 132002906880, 132149408384, 132290858112, 132427256064, 132558602240, 132684896640, 132806139264, 132922330112, 133033469184,
  133139556480, 133240592000, 133336575744, 133427507712, 133513387904, 133594216320, 133669992960, 133740717824, 133806390912, 133867012224,
  133922581760, 133973099520, 134018565504, 134058979712, 134094342144, 134124652800, 134149911680, 134170118784, 134185274112, 134195377664,
  134200429440, 134200429440, 134195377664, 134185274112, 134170118784, 134149911680, 134124652800, 134094342144, 134058979712, 134018565504,
  133973099520, 133922581760, 133867012224, 133806390912, 133740717824, 133669992960, 133594216320, 133513387904, 133427507712, 133336575744,
  133240592000, 133139556480, 133033469184, 132922330112, 132806139264, 132684896640, 132558602240, 132427256064, 132290858112, 132149408384,
  132002906880, 131851353600, 131694748544, 131533091712, 131366383104, 131194622720, 131017810560, 130835946624, 130649030912, 130457063424,
  130260044160, 130057973120, 129850850304, 129638675712, 129421449344, 129199171200, 128971841280, 128739459584, 128502026112, 128259540864,
  128012003840, 127759415040, 127501774464, 127239082112, 126971337984, 126698542080, 126420694400, 126137794944, 125849843712, 125556840704,
  125258785920, 124955679360, 124647521024, 124334310912, 124016049024, 123692735360, 123364369920, 123030952704, 122692483712, 122348962944,
  122000390400, 121646766080, 121288089984, 120924362112, 120555582464, 120181751040, 119802867840, 119418932864, 119029946112, 118635907584,
  118236817280, 117832675200, 117423481344, 117009235712, 116589938304, 116165589120, 115736188160, 115301735424, 114862230912, 114417674624,
  113968066560, 113513406720, 113053695104, 112588931712, 112119116544, 111644249600, 111164330880, 110679360384, 110189338112, 109694264064,
  109194138240, 108688960640, 108178731264, 107663450112, 107143117184, 106617732480, 106087296000, 105551807744, 105011267712, 104465675904,
  103915032320, 103359336960, 102798589824, 102232790912, 101661940224, 101086037760, 100505083520, 99919077504, 99328019712, 98731910144,
  98130748800, 97524535680, 96913270784, 96296954112, 95675585664, 95049165440, 94417693440, 93781169664, 93139594112, 92492966784,
  91841287680, 91184556800, 90522774144, 89855939712, 89184053504, 88507115520, 87825125760, 87138084224, 86445990912, 85748845824,
  85046648960, 84339400320, 83627099904, 82909747712, 82187343744, 81459888000, 80727380480, 79989821184, 79247210112, 78499547264,
  77746832640, 76989066240, 76226248064, 75458378112, 74685456384, 73907482880, 73124457600, 72336380544, 71543251712, 70745071104,
  69941838720, 69133554560, 68320218624, 67501830912, 66678391424, 65849900160, 65016357120, 64177762304, 63334115712, 62485417344,
  61631667200, 60772865280, 59909011584, 59040106112, 58166148864, 57287139840, 56403079040, 55513966464, 54619802112, 53720585984,
  52816318080, 51906998400, 50992626944, 50073203712, 49148728704, 48219201920, 47284623360, 46344993024, 45400310912, 44450577024,
  43495791360, 42535953920, 41571064704, 40601123712, 39626130944, 38646086400, 37660990080, 36670841984, 35675642112, 34675390464,
  33670087040, 32659731840, 31644324864, 30623866112, 29598355584, 28567793280, 27532179200, 26491513344, 25445795712, 24395026304,
  23339205120, 22278332160, 21212407424, 20141430912, 19065402624, 17984322560, 16898190720, 15807007104, 14710771712, 13609484544,
  12503145600, 11391754880, 10275312384, 9153818112, 8027272064, 6895674240, 5759024640, 4617323264, 3470570112, 2318765184,
  1161908480, 0]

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
[0, 166713824, 332707937, 497982367, 662537141, 826372290, 989487843, 1151883833, 1313560292, 1474517253,
  1634754751, 1794272822, 1953071501, 2111150825, 2268510832, 2425151560, 2581073047, 2736275333, 2890758457, 3044522458,
  3197567376, 3349893252, 3501500125, 3652388035, 3802557021, 3952007123, 4100738380, 4248750830, 4396044511, 4542619460,
  4688475714, 4833613307, 4978032274, 5121732648, 5264714460, 5406977740, 5548522516, 5689348815, 5829456662, 5968846079,
  6107517086, 6245469701, 6382703939, 6519219812, 6655017329, 6790096496, 6924457316, 7058099787, 7191023905, 7323229661,
  7454717042, 7585486030, 7715536602, 7844868730, 7973482381, 8101377517, 8228554092, 8355012056, 8480751351, 8605771912,
  8730073667, 8853656536, 8976520430, 9098665253, 9220090898, 9340797249, 9460784180, 9580051554, 9698599222, 9816427023,
  9933534781, 10049922309, 10165589402, 10280535840, 10394761384, 10508265815, 10621048930, 10733110545, 10844450491, 10955068616,
  11064964783, 11174138876, 11282590790, 11390320434, 11497327732, 11603612622, 11709175055, 11814014996, 11918132423, 12021527326,
  12124199707, 12226149579, 12327376968, 12427881909, 12527664450, 12626724647, 12725062566, 12822678283, 12919571884, 13015743462,
  13111193119, 13205920965, 13299927117, 13393211700, 13485774846, 13577616694, 13668737388, 13759137078, 13848815920, 13937774076,
  14026011710, 14113528993, 14200326100, 14286403208, 14371760499, 14456398162, 14540316400, 14623515416, 14705995414, 14787756600,
  14868799180, 14949123360, 15028729347, 15107617345, 15185787564, 15263240212, 15339975495, 15415993616, 15491294776, 15565879173,
  15639747002, 15712898454, 15785333716, 15857052971, 15928056397, 15998344168, 16067916452, 16136773411, 16204915201, 16272341973,
  16339053872, 16405051037, 16470333599, 16534901681, 16598755396, 16661894848, 16724320133, 16786031336, 16847028530, 16907311779,
  16966881134, 17025736636, 17083878311, 17141306175, 17198020227, 17254020456, 17309306837, 17363879326, 17417737866, 17470882383,
  17523312784, 17575028962, 17626030788, 17676318118, 17725890785, 17774748603, 17822891366, 17870318844, 17917030785, 17963026914,
  18008306931, 18052870510, 18096717299, 18139846919, 18182258961, 18223952987, 18264928530, 18305185089, 18344722131, 18383539086,
  18421635348, 18459010272, 18495663173, 18531593325, 18566799957, 18601282251, 18635039342, 18668070313, 18700374194, 18731949955,
  18762796508, 18792912699, 18822297305, 18850949030, 18878866500, 18906048256, 18932492746, 18958198319, 18983163215, 19007385551,
  19030863311, 19053594325, 19075576249, 19096806529, 19117287287, 19137020691, 19156008789, 19174253468, 19191756660, 19208520261,
  19224546850, 19239837645, 19254394473, 19268219123, 19281313348, 19293678861, 19305317341, 19316230427, 19326419722, 19335886746,
  19344633026, 19352660053, 19359969280, 19366562121, 19372439953, 19377604066, 19382055762, 19385796303, 19388826914, 19391148780,
  19392762998, 19393670676, 19393872883, 19393370649, 19392164964, 19390256779, 19387647004, 19384336510, 19380326074, 19375616485,
  19370208491, 19364102800, 19357300078, 19349800949, 19341606670, 19332719014, 19323138345, 19312865099, 19301899553, 19290241939,
  19277892562, 19264851563, 19251119037, 19236695764, 19221581740, 19205776913, 19189281183, 19172094402, 19154216372, 19135646845,
  19116385655, 19096432451, 19075786829, 19054448334, 19032416593, 19009691040, 18986271054, 18962156099, 18937345438, 18911838717,
  18885635224, 18858734036, 18831134168, 18802834570, 18773834128, 18744131821, 18713726399, 18682616543, 18650800862, 18618277893,
  18585046270, 18551104376, 18516450517, 18481082916, 18444999979, 18408199898, 18370680377, 18332439450, 18293474962, 18253784489,
  18213365824, 18172216316, 18130333605, 18087714778, 18044357106, 18000257662, 17955413379, 17909821093, 17863477476, 17816379031,
  17768522142, 17719903038, 17670517791, 17620362318, 17569432321, 17517723502, 17465231172, 17411950433, 17357876167, 17303003019,
  17247325382, 17190837387, 17133532874, 17075405381, 17016448117, 16956654024, 16896015545, 16834524707, 16772173082, 16708951741,
  16644851203, 16579861380, 16513971504, 16447170077, 16379444681, 16310781909, 16241167211, 16170584691, 16099016862, 16026444283,
  15952845109, 15878194431, 15802462551, 15726255023, 15649579769, 15572423410, 15494766962, 15416618366, 15337974741, 15258926783,
  15179300191, 15099175252, 15018548953, 14937418242, 14855780023, 14773631159, 14690968467, 14607788722, 14524082748, 14439853133,
  14355096508, 14269809457, 14183988512, 14097630154, 14010724620, 13923274483, 13835276061, 13746725630, 13657619380, 13567946990,
  13477711019, 13386907503, 13295532386, 13203581561, 13111050851, 13017936014, 12924232733, 12829929694, 12735029371, 12639527225,
  12543418637, 12446698907, 12349363254, 12251494584, 12153161275, 12054181989, 11954566338, 11854294043, 11753359603, 11651772806,
  11549512564, 11446573084, 11343043482, 11238822566, 11133904155, 11028281973, 10921949582, 10814900427, 10707127830, 10598642090,
  10489419043, 10379451568, 10268732349, 10157271941, 10045044663, 9932042726, 9818276838, 9703720061, 9588421588, 9472334559,
  9355430720, 9237701065, 9119136316, 8999726977, 8879484158, 8758376948, 8636395065, 8513527969, 8389764779, 8265116807,
  8139550038, 8013052617, 7885612355, 7757250994, 7627939384, 7497612142, 7366309816, 7234005934, 7100663381, 6966308016,
  6830879679, 6694413794, 6556835966, 6418167395, 6278379290, 6137450829, 5995366101, 5852100833, 5707629548, 5561933348,
  5414988599, 5266770802, 5117256232, 4966412578, 4814235804, 4660670579, 4505685074, 4349245730, 4191316814, 4031860132,
  3870835903, 3708200572, 3543908714, 3377910990, 3210165954, 3040601742, 2869156556, 2695763367, 2520348653, 2342831725,
  2163124157, 1981127389, 1796735859, 1609818474, 1420234268, 1227821139, 1032389501, 833716833, 631531475, 425501648,
  215206887, 0]

private def eVec130 : List Nat :=
[0, 10461004, 20877889, 31250319, 41577964, 51860497, 62097593, 72288933, 82434200, 92533082,
  102585270, 112590458, 122548345, 132458633, 142321026, 152135236, 161900973, 171617955, 181285902, 190904536,
  200473585, 209992780, 219461855, 228880548, 238248599, 247565754, 256831760, 266046369, 275209337, 284320423,
  293379387, 302385996, 311340019, 320241227, 329089397, 337884308, 346625741, 355313484, 363947325, 372527055,
  381052473, 389523375, 397939564, 406300847, 414607032, 422857930, 431053357, 439193132, 447277076, 455305014,
  463276774, 471192187, 479051086, 486853311, 494598699, 502287097, 509918348, 517492304, 525008817, 532467742,
  539868937, 547212265, 554497590, 561724778, 568893701, 576004231, 583056245, 590049622, 596984242, 603859992,
  610676757, 617434429, 624132900, 630772067, 637351827, 643872084, 650332747, 656733728, 663074948, 669356327,
  675577795, 681739284, 687840731, 693882077, 699863268, 705784256, 711644994, 717445442, 723185562, 728865323,
  734484695, 740043654, 745542180, 750980255, 756357866, 761675005, 766931667, 772127848, 777263552, 782338784,
  787353552, 792307868, 797201750, 802035215, 806808286, 811520988, 816173351, 820765405, 825297187, 829768734,
  834180088, 838531291, 842822391, 847053437, 851224482, 855335582, 859386793, 863378176, 867309796, 871181716,
  874994006, 878746737, 882439980, 886073813, 889648313, 893163559, 896619636, 900016627, 903354619, 906633702,
  909853966, 913015505, 916118415, 919162792, 922148736, 925076349, 927945733, 930756994, 933510238, 936205573,
  938843112, 941422965, 943945246, 946410071, 948817557, 951167823, 953460989, 955697177, 957876510, 959999113,
  962065113, 964074636, 966027812, 967924772, 969765647, 971550570, 973279676, 974953099, 976570978, 978133449,
  979640652, 981092727, 982489816, 983832060, 985119605, 986352593, 987531171, 988655485, 989725683, 990741913,
  991704325, 992613068, 993468295, 994270156, 995018806, 995714397, 996357084, 996947022, 997484367, 997969275,
  998401905, 998782414, 999110961, 999387705, 999612805, 999786424, 999908721, 999979859, 1000000000, 999969306,
  999887942, 999756070, 999573854, 999341461, 999059055, 998726801, 998344866, 997913416, 997432618, 996902639,
  996323646, 995695808, 995019292, 994294267, 993521107, 992700180, 991831856, 990916498, 989954469, 988946127,
  987891828, 986791926, 985646773, 984456715, 983222098, 981943266, 980620558, 979254311, 977844861, 976392540,
  974897678, 973360602, 971781637, 970161104, 968499325, 966796615, 965053290, 963269662, 961446042, 959582736,
  957680051, 955738289, 953757750, 951738734, 949681535, 947586448, 945453764, 943283773, 941076760, 938833012,
  936552811, 934236436, 931884167, 929496279, 927073047, 924614742, 922121634, 919593991, 917032079, 914436160,
  911806497, 909143350, 906446975, 903717628, 900955564, 898161033, 895334286, 892475570, 889585131, 886663214,
  883710059, 880725909, 877711000, 874665570, 871589854, 868484084, 865348491, 862183306, 858988755, 855765065,
  852512459, 849231160, 845921390, 842583366, 839217306, 835823426, 832401940, 828953060, 825476997, 821973960,
  818444157, 814887792, 811305072, 807696198, 804061372, 800400793, 796714659, 793003167, 789266512, 785504888,
  781718486, 777907498, 774072112, 770212516, 766328896, 762421437, 758490323, 754535735, 750557854, 746556860,
  742532929, 738486238, 734416963, 730325277, 726211353, 722075361, 717917472, 713737854, 709536673, 705314096,
  701070288, 696805411, 692519629, 688213101, 683885987, 679538445, 675170634, 670782708, 666374822, 661947130,
  657499784, 653032936, 648546735, 644041331, 639516870, 634973500, 630411366, 625830613, 621231383, 616613819,
  611978061, 607324251, 602652526, 597980801, 593309076, 588637351, 583965626, 579293901, 574622176, 569950451,
  565278726, 560607001, 555935276, 551263551, 546591826, 541920101, 537248376, 532576651, 527904926, 523233201,
  518561476, 513889751, 509218026, 504546301, 499874576, 495202851, 490531126, 485859401, 481187676, 476515951,
  471844226, 467172501, 462500776, 457829051, 453157326, 448485601, 443813876, 439142151, 434470426, 429798701,
  425126976, 420455251, 415783526, 411111801, 406440076, 401768351, 397096626, 392424901, 387753176, 383081451,
  378409726, 373738001, 369066276, 364394551, 359722826, 355051101, 350379376, 345707651, 341035926, 336364201,
  331692476, 327020751, 322349026, 317677301, 313005576, 308333851, 303662126, 298990401, 294318676, 289646951,
  284975226, 280303501, 275631776, 270960051, 266288326, 261616601, 256944876, 252273151, 247601426, 242929701,
  238257976, 233586251, 228914526, 224242801, 219571076, 214899351, 210227626, 205555901, 200884176, 196212451,
  191540726, 186869001, 182197276, 177525551, 172853826, 168182101, 163510376, 158838651, 154166926, 149495201,
  144823476, 140151751, 135480026, 130808301, 126136576, 121464851, 116793126, 112121401, 107449676, 102777951,
  98106226, 93434501, 88762776, 84091051, 79419326, 74747601, 70075876, 65404151, 60732426, 56060701,
  51388976, 46717251, 42045526, 37373801, 32702076, 28030351, 23358626, 18686901, 14015176, 9343451,
  4671726, 0]

private def u130 : List Nat :=
[0, 166713825, 332707938, 497982368, 662537142, 826372291, 989487844, 1151883834, 1313560293, 1474517254,
  1634754752, 1794272823, 1953071502, 2111150826, 2268510833, 2425151562, 2581073049, 2736275335, 2890758459, 3044522460,
  3197567378, 3349893254, 3501500127, 3652388037, 3802557023, 3952007125, 4100738382, 4248750832, 4396044513, 4542619462,
  4688475717, 4833613310, 4978032277, 5121732651, 5264714463, 5406977743, 5548522519, 5689348818, 5829456665, 5968846082,
  6107517089, 6245469704, 6382703942, 6519219815, 6655017332, 6790096499, 6924457320, 7058099791, 7191023909, 7323229665,
  7454717046, 7585486034, 7715536606, 7844868734, 7973482385, 8101377521, 8228554096, 8355012060, 8480751355, 8605771916,
  8730073671, 8853656540, 8976520434, 9098665257, 9220090902, 9340797254, 9460784185, 9580051559, 9698599227, 9816427028,
  9933534786, 10049922314, 10165589407, 10280535845, 10394761389, 10508265820, 10621048935, 10733110550, 10844450496, 10955068621,
  11064964788, 11174138881, 11282590795, 11390320439, 11497327737, 11603612627, 11709175060, 11814015002, 11918132429, 12021527332,
  12124199713, 12226149585, 12327376974, 12427881915, 12527664456, 12626724653, 12725062572, 12822678289, 12919571890, 13015743468,
  13111193125, 13205920971, 13299927123, 13393211706, 13485774852, 13577616700, 13668737394, 13759137084, 13848815926, 13937774082,
  14026011716, 14113528999, 14200326106, 14286403214, 14371760505, 14456398168, 14540316407, 14623515423, 14705995421, 14787756607,
  14868799187, 14949123367, 15028729354, 15107617352, 15185787571, 15263240219, 15339975502, 15415993623, 15491294783, 15565879180,
  15639747009, 15712898461, 15785333723, 15857052978, 15928056404, 15998344175, 16067916459, 16136773418, 16204915208, 16272341980,
  16339053879, 16405051044, 16470333606, 16534901688, 16598755403, 16661894855, 16724320140, 16786031343, 16847028537, 16907311786,
  16966881141, 17025736643, 17083878318, 17141306182, 17198020234, 17254020463, 17309306844, 17363879333, 17417737873, 17470882390,
  17523312791, 17575028969, 17626030795, 17676318125, 17725890792, 17774748610, 17822891373, 17870318851, 17917030792, 17963026921,
  18008306938, 18052870517, 18096717306, 18139846926, 18182258968, 18223952994, 18264928537, 18305185096, 18344722138, 18383539093,
  18421635355, 18459010279, 18495663180, 18531593332, 18566799964, 18601282258, 18635039349, 18668070320, 18700374201, 18731949962,
  18762796515, 18792912706, 18822297312, 18850949037, 18878866507, 18906048263, 18932492753, 18958198326, 18983163222, 19007385558,
  19030863318, 19053594332, 19075576256, 19096806536, 19117287294, 19137020698, 19156008796, 19174253475, 19191756667, 19208520268,
  19224546857, 19239837652, 19254394480, 19268219130, 19281313355, 19293678868, 19305317348, 19316230434, 19326419729, 19335886753,
  19344633033, 19352660060, 19359969287, 19366562128, 19372439960, 19377604073, 19382055769, 19385796310, 19388826921, 19391148787,
  19392763005, 19393670683, 19393872890, 19393370656, 19392164971, 19390256786, 19387647011, 19384336517, 19380326081, 19375616492,
  19370208498, 19364102807, 19357300085, 19349800956, 19341606677, 19332719021, 19323138352, 19312865106, 19301899560, 19290241946,
  19277892569, 19264851570, 19251119044, 19236695771, 19221581747, 19205776920, 19189281190, 19172094409, 19154216379, 19135646852,
  19116385662, 19096432458, 19075786836, 19054448341, 19032416600, 19009691047, 18986271061, 18962156106, 18937345445, 18911838723,
  18885635230, 18858734042, 18831134174, 18802834576, 18773834134, 18744131827, 18713726405, 18682616549, 18650800868, 18618277899,
  18585046276, 18551104382, 18516450523, 18481082922, 18444999985, 18408199904, 18370680383, 18332439456, 18293474968, 18253784495,
  18213365830, 18172216322, 18130333611, 18087714784, 18044357112, 18000257668, 17955413385, 17909821099, 17863477482, 17816379037,
  17768522148, 17719903044, 17670517797, 17620362324, 17569432327, 17517723508, 17465231178, 17411950438, 17357876172, 17303003024,
  17247325387, 17190837392, 17133532879, 17075405386, 17016448122, 16956654029, 16896015550, 16834524712, 16772173087, 16708951746,
  16644851208, 16579861385, 16513971509, 16447170082, 16379444686, 16310781914, 16241167216, 16170584696, 16099016867, 16026444288,
  15952845114, 15878194436, 15802462556, 15726255028, 15649579774, 15572423415, 15494766967, 15416618371, 15337974746, 15258926787,
  15179300195, 15099175256, 15018548957, 14937418246, 14855780027, 14773631163, 14690968471, 14607788726, 14524082752, 14439853137,
  14355096512, 14269809461, 14183988516, 14097630158, 14010724624, 13923274487, 13835276065, 13746725634, 13657619384, 13567946994,
  13477711023, 13386907507, 13295532390, 13203581565, 13111050855, 13017936018, 12924232737, 12829929698, 12735029375, 12639527229,
  12543418640, 12446698910, 12349363257, 12251494587, 12153161278, 12054181992, 11954566341, 11854294046, 11753359606, 11651772809,
  11549512567, 11446573087, 11343043485, 11238822569, 11133904158, 11028281976, 10921949585, 10814900430, 10707127833, 10598642093,
  10489419046, 10379451571, 10268732352, 10157271944, 10045044666, 9932042729, 9818276841, 9703720064, 9588421591, 9472334562,
  9355430722, 9237701067, 9119136318, 8999726979, 8879484160, 8758376950, 8636395067, 8513527971, 8389764781, 8265116809,
  8139550040, 8013052619, 7885612357, 7757250996, 7627939386, 7497612144, 7366309818, 7234005936, 7100663383, 6966308018,
  6830879681, 6694413796, 6556835968, 6418167397, 6278379292, 6137450831, 5995366103, 5852100835, 5707629550, 5561933350,
  5414988601, 5266770803, 5117256233, 4966412579, 4814235805, 4660670580, 4505685075, 4349245731, 4191316815, 4031860133,
  3870835904, 3708200573, 3543908715, 3377910991, 3210165955, 3040601743, 2869156557, 2695763368, 2520348654, 2342831726,
  2163124158, 1981127390, 1796735860, 1609818475, 1420234269, 1227821140, 1032389502, 833716834, 631531476, 425501649,
  215206888, 0]

private def c172_m0 : List Nat :=
[0, 137906736, 275221592, 411944687, 548076141, 683616075, 818564610, 952921870, 1086687977, 1219863056,
  1352447231, 1484440627, 1615843369, 1746655582, 1876877391, 2006508921, 2135550296, 2264001640, 2391863076, 2519134727,
  2645816714, 2771909159, 2897412181, 3022325898, 3146650428, 3270385886, 3393532386, 3516090040, 3638058958, 3759439248,
  3880231015, 4000434367, 4120049412, 4239076257, 4357515006, 4475365758, 4592628609, 4709303651, 4825390974, 4940890662,
  5055802799, 5170127464, 5283864732, 5397014672, 5509577348, 5621552820, 5732941143, 5843742365, 5953956530, 6063583676,
  6172623835, 6281077032, 6388943288, 6496222615, 6602915021, 6709020505, 6814539062, 6919470680, 7023815339, 7127573012,
  7230743663, 7333327248, 7435323716, 7536733005, 7637555046, 7737789760, 7837437058, 7936496843, 8034969007, 8132853432,
  8230149990, 8326858542, 8422978938, 8518511017, 8613454606, 8707809519, 8801575558, 8894752513, 8987340160, 9079338262,
  9170746567, 9261564809, 9351792708, 9441429967, 9530476275, 9618931303, 9706794706, 9794066122, 9880745170, 9966831451,
  10052324546, 10137224016, 10221529403, 10305240227, 10388355986, 10470876153, 10552800179, 10634127488, 10714857479, 10794989524,
  10874522965, 10953457114, 11031791254, 11109524634, 11186656468, 11263185933, 11339112169, 11414434275, 11489151305, 11563262269,
  11636766126, 11709661783, 11781948091, 11853623837, 11924687741, 11995138450, 12064974527, 12134194442, 12202796559, 12270779114,
  12338143473, 12404890987, 12471022987, 12536540786, 12601446039, 12665740549, 12729425559, 12792502295, 12854971940, 12916835684,
  12978094700, 13038750143, 13098803150, 13158254815, 13217106240, 13275358508, 13333012686, 13390069822, 13446530920, 13502396940,
  13557668877, 13612347762, 13666434500, 13719929950, 13772835064, 13825150747, 13876877914, 13928017601, 13978570629, 14028537774,
  14077919821, 14126717594, 14174931841, 14222563292, 14269612658, 14316080632, 14361967887, 14407275109, 14452002963, 14496152067,
  14539723019, 14582716428, 14625132885, 14666973023, 14708237394, 14748926435, 14789040628, 14828580436, 14867546844, 14905939821,
  14943759801, 14981007198, 15017682406, 15053785800, 15089317733, 15124278538, 15158668527, 15192487957, 15225737099, 15258416202,
  15290525494, 15322065181, 15353035449, 15383436425, 15413268249, 15442531041, 15471224897, 15499349892, 15526906038, 15553893364,
  15580311875, 15606161552, 15631442352, 15656154209, 15680297032, 15703870706, 15726875050, 15749309899, 15771175062, 15792470323,
  15813195439, 15833350141, 15852934644, 15871949559, 15890394439, 15908268895, 15925572424, 15942304491, 15958464624, 15974052229,
  15989066683, 16003507884, 16017375142, 16030667736, 16043384912, 16055525883, 16067089829, 16078075895, 16088483291, 16098311091,
  16107558333, 16116224019, 16124307217, 16131806851, 16138721806, 16145051037, 16150793347, 16155947832, 16160513321, 16164488485,
  16167871951, 16170662300, 16172858066, 16174457855, 16175460103, 16175863193, 16175665459, 16174865178, 16173460706, 16171450208,
  16168831792, 16165603506, 16161763535, 16157309906, 16152240276, 16146552552, 16140244499, 16133313679, 16125757819, 16117574309,
  16108760759, 16099314361, 16089232447, 16078512196, 16067150683, 16055144906, 16042491741, 16029187932, 16015230133, 16000614879,
  15985338584, 15969397542, 15952787883, 15935505735, 15917546925, 15898907121, 15879581819, 15859566335, 15838855787, 15817445092,
  15795328941, 15772501793, 15748957850, 15724691107, 15699695175, 15673963342, 15647488544, 15620263330, 15592279822, 15563529671,
  15534004002, 15503693376, 15472587644, 15440675892, 15407946324, 15374386103, 15339981166, 15304715938, 15268572987, 15231532494,
  15193570619, 15155224379, 15116492070, 15077371960, 15037862309, 14998022956, 14957881147, 14917342460, 14876405093, 14835062958,
  14793318479, 14751169797, 14708615031, 14665652282, 14622275241, 14578486360, 14534283679, 14489665215, 14444628967, 14399168390,
  14353276854, 14306961401, 14260229158, 14213059514, 14165445610, 14117403993, 14068927772, 14020019485, 13970700823, 13920936010,
  13870717902, 13820048991, 13768936704, 13717368836, 13665342957, 13612856599, 13559907284, 13506492492, 13452614777, 13398271591,
  13343455180, 13288162888, 13232397303, 13176155736, 13119446108, 13062255036, 13004563534, 12946379540, 12887700171, 12828616119,
  12768953081, 12708791341, 12648127883, 12586959652, 12525283549, 12463096433, 12400395119, 12337176378, 12273431031, 12209161663,
  12144364902, 12079037327, 12013175467, 11946775800, 11879828559, 11812336313, 11744295377, 11675702022, 11606552436, 11536836292,
  11466556146, 11395708030, 11324287883, 11252291593, 11179714981, 11106553798, 11032803724, 10958453439, 10883505413, 10807955102,
  10731797882, 10655029048, 10577643813, 10499725078, 10421341216, 10342310882, 10262643684, 10182319336, 10101332332, 10019692453,
  9937378605, 9854384988, 9770800712, 9686524578, 9601550398, 9515871889, 9429482606, 9342375986, 9254545343, 9166000968,
  9076718689, 8986691377, 8895911707, 8804390225, 8712101242, 8619036958, 8525208071, 8430587634, 8335224830, 8239072788,
  8142103243, 8044307177, 7945675301, 7846198107, 7745886692, 7644710132, 7542658132, 7439720137, 7335885252, 7231164774,
  7125524673, 7018953077, 6911437781, 6803000509, 6693612092, 6583207129, 6471826148, 6359442656, 6246019516, 6131582565,
  6016071618, 5899522075, 5781859515, 5663105110, 5543230041, 5422213453, 5300039405, 5176683589, 5052120492, 4926331178,
  4799291972, 4670978331, 4541366485, 4410424073, 4278147006, 4144479896, 4009390854, 3872846254, 3734810292, 3595244694,
  3454109596, 3311361350, 3166954428, 3020839378, 2872974629, 2723288176, 2571718062, 2418197081, 2262651506, 2105000411,
  1945155095, 1783016671, 1618479188, 1451411075, 1281670769, 1109095400, 933494360, 754643695, 572269597, 386036705,
  195517391, 0]

private def c172_out : List Nat :=
[0, 137904623, 275217379, 411938386, 548067764, 683605633, 818552116, 952907336, 1086671416, 1219844480,
  1352426652, 1484418058, 1615818822, 1746629070, 1876848926, 2006478515, 2135517962, 2263967390, 2391826923, 2519096683,
  2645776792, 2771867371, 2897368540, 3022280417, 3146603120, 3270336763, 3393481461, 3516037326, 3638004467, 3759382993,
  3880173010, 4000374624, 4119987945, 4239013078, 4357450127, 4475299192, 4592560369, 4709233751, 4825319427, 4940817481,
  5055727997, 5170051054, 5283786726, 5396935083, 5509496190, 5621470106, 5732856885, 5843656577, 5953869225, 6063494867,
  6172533534, 6280985253, 6388850043, 6496127918, 6602818885, 6708922943, 6814440087, 6919370305, 7023713578, 7127469878,
  7230639169, 7333221407, 7435216540, 7536624508, 7637445241, 7737678660, 7837324676, 7936383192, 8034854101, 8132737284,
  8230032612, 8326739947, 8422859140, 8518390029, 8613332441, 8707686190, 8801451078, 8894626895, 8987213417, 9079210407,
  9170617613, 9261434769, 9351661595, 9441297794, 9530343055, 9618797049, 9706659432, 9793929840, 9880607893, 9966693192,
  10052185318, 10137083833, 10221388278, 10305098172, 10388213014, 10470732277, 10552655412, 10633981843, 10714710969, 10794842161,
  10874374762, 10953308084, 11031641410, 11109373988, 11186505033, 11263033722, 11338959195, 11414280550, 11488996842, 11563107081,
  11636610226, 11709505184, 11781790804, 11853465875, 11924529117, 11994979177, 12064814617, 12134033908, 12202635414, 12270617370,
  12337981143, 12404728083, 12470859521, 12536376771, 12601281487, 12665575472, 12729259969, 12792336204, 12854805359, 12916668626,
  12977927176, 13038582165, 13098634730, 13158085964, 13216936969, 13275188829, 13332842610, 13389899361, 13446360085, 13502225742,
  13557497327, 13612175871, 13666262279, 13719757410, 13772662216, 13824977602, 13876704482, 13927843893, 13978396656, 14028363546,
  14077745348, 14126542887, 14174756910, 14222388147, 14269437310, 14315905091, 14361792163, 14407099212, 14451826904, 14495975855,
  14539546664, 14582539940, 14624956274, 14666796298, 14708060564, 14748749511, 14788863619, 14828403351, 14867369693, 14905762613,
  14943582545, 14980829904, 15017505083, 15053608457, 15089140379, 15124101182, 15158491178, 15192310624, 15225559791, 15258238928,
  15290348263, 15321888002, 15352858330, 15383259374, 15413091276, 15442354154, 15471048105, 15499173202, 15526729459, 15553716904,
  15580135542, 15605985355, 15631266299, 15655978308, 15680121292, 15703695134, 15726699654, 15749134687, 15771000042, 15792295503,
  15813020827, 15833175745, 15852760472, 15871775619, 15890220738, 15908095441, 15925399224, 15942131553, 15958291955, 15973879837,
  15988894575, 16003336067, 16017203624, 16030496524, 16043214013, 16055355304, 16066919577, 16077905977, 16088313714, 16098141862,
  16107389460, 16116055508, 16124139075, 16131639085, 16138554423, 16144884043, 16150626749, 16155781636, 16160347534, 16164323114,
  16167707003, 16170497781, 16172693982, 16174294213, 16175296909, 16175700454, 16175503181, 16174703368, 16173299369, 16171289351,
  16168671421, 16165443627, 16161604154, 16157151029, 16152081910, 16146394703, 16140087173, 16133156882, 16125601557, 16117418587,
  16108605583, 16099159737, 16089078381, 16078358694, 16066997750, 16054992548, 16042339963, 16029036740, 16015079533, 16000464877,
  15985189184, 15969248751, 15952639706, 15935358177, 15917399992, 15898760818, 15879436151, 15859421307, 15838711405, 15817301361,
  15795185866, 15772359379, 15748816102, 15724550031, 15699554776, 15673823625, 15647349514, 15620124992, 15592142180, 15563392730,
  15533867767, 15503557852, 15472452836, 15440541805, 15407812962, 15374253471, 15339849269, 15304584781, 15268442574, 15231402830,
  15193441709, 15155096223, 15116364668, 15077245312, 15037736415, 14997897816, 14957756760, 14917218827, 14876282214, 14834940832,
  14793197107, 14751049179, 14708495167, 14665533172, 14622156885, 14578368758, 14534166831, 14489549121, 14444513627, 14399053804,
  14353163021, 14306848322, 14260116833, 14212947942, 14165334791, 14117293928, 14068818460, 14019910927, 13970593019, 13920828960,
  13870611606, 13819943449, 13768831916, 13717264802, 13665239677, 13612754072, 13559805511, 13506391473, 13452514512, 13398172080,
  13343356423, 13288064885, 13232300054, 13176059241, 13119350367, 13062160049, 13004469301, 12946286061, 12887607446, 12828524148,
  12768861864, 12708700877, 12648038173, 12586870695, 12525195346, 12463008984, 12400308424, 12337090437, 12273345844, 12209077229,
  12144281221, 12078954400, 12013093294, 11946694380, 11879747893, 11812256401, 11744216219, 11675623618, 11606474786, 11536759396,
  11466480004, 11395632642, 11324213249, 11252217713, 11179641854, 11106481425, 11032732105, 10958382574, 10883435301, 10807885743,
  10731729277, 10654961197, 10577576716, 10499658735, 10421275627, 10342246047, 10262579603, 10182256009, 10101269759, 10019630634,
  9937317540, 9854324677, 9770741155, 9686465775, 9601492349, 9515814594, 9429426065, 9342320199, 9254490310, 9165946689,
  9076665164, 8986638606, 8895859690, 8804338962, 8712050733, 8618987203, 8525159070, 8430539387, 8335177337, 8239026049,
  8142057258, 8044261946, 7945630824, 7846154384, 7745843723, 7644667916, 7542616669, 7439679428, 7335845297, 7231125573,
  7125486226, 7018915384, 6911400842, 6802964324, 6693576661, 6583172452, 6471792225, 6359409486, 6245987100, 6131550903,
  6016040710, 5899491921, 5781830114, 5663076463, 5543202148, 5422186314, 5300013020, 5176657958, 5052095615, 4926307055,
  4799268603, 4670955716, 4541344624, 4410402966, 4278126653, 4144460297, 4009372008, 3872828162, 3734792953, 3595228109,
  3454093765, 3311346273, 3166940105, 3020825809, 2872961813, 2723276114, 2571706754, 2418186527, 2262641705, 2104991364,
  1945146801, 1783009131, 1618472402, 1451405043, 1281665491, 1109090876, 933490590, 754640679, 572267335, 386035197,
  195516637, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 461 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 331 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 86310030 86979100 1000000 tailC_130_1024 331 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 202644931017 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    202644931017 * 669070 ^ 60 ≤ 7 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 461, (runPrimalTours 461 130 1024 60 (gsInitList180 461)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 461) (b := 130) (epsP := 1024) (s_sub_b := 331) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 86310030) (bp := 86979100) (p := 669070) (q := 1000000)
    (D := 1000000000) (A := 202644931017) (B := 7) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 461 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 289) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 461 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 289) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 461 172 44000 24 u130 = c172_out := by
  have ha0 : runPrimalTours 461 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 461 172 44000 24 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 461 172 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 461 172 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 461 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 461 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 461 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 137904622 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 461 W14_D_FIN W14_EPS_172 (runCone 461 w14OuterCone c172_out) = 137904622 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 137904622 D24 (609393 * 609393) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 461 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 461 461 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 461 461 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 461, (gsSchedUQ24_180 461 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 461 w14OuterStages = (runPrimalTours 461 172 W14_EPS_172 24 (runPrimalTours 461 130 W14_EPS_PRE 60 (gsInitList180 461))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 461 w14OuterStages = (runPrimalTours 461 172 44000 24 (runPrimalTours 461 130 1024 60 (gsInitList180 461))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 461 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 461) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 461) (le_refl 461)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 461) (le_refl 461)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 137904622 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 461 W14_D_FIN W14_EPS_172
            (runCone 461 w14OuterCone (gsSchedUQ24_180 461 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 461 W14_D_FIN W14_EPS_172 (runCone 461 w14OuterCone c172_out) := hmono_n
      _ = 137904622 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((137904622 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((609393 * 609393 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
