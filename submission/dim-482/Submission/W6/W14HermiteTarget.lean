import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 482` Hermite Multiplier (`gamma = 732214 / 10000 = 73.221400`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x6 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `144065460` (`gamma_exact = 73.221221 <= 73.221400`).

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
def W14_GAMMA_NUM : Nat := 732214
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 6 W14_EPS_172
  , .primal 172 21 W14_EPS_172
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
[0, 1214952128, 2424852480, 3629701056, 4829497856, 6024242880, 7213936128, 8398577600, 9578167296, 10752705216,
  11922191360, 13086625728, 14246008320, 15400339136, 16549618176, 17693845440, 18833020928, 19967144640, 21096216576, 22220236736,
  23339205120, 24453121728, 25561986560, 26665799616, 27764560896, 28858270400, 29946928128, 31030534080, 32109088256, 33182590656,
  34251041280, 35314440128, 36372787200, 37426082496, 38474326016, 39517517760, 40555657728, 41588745920, 42616782336, 43639766976,
  44657699840, 45670580928, 46678410240, 47681187776, 48678913536, 49671587520, 50659209728, 51641780160, 52619298816, 53591765696,
  54559180800, 55521544128, 56478855680, 57431115456, 58378323456, 59320479680, 60257584128, 61189636800, 62116637696, 63038586816,
  63955484160, 64867329728, 65774123520, 66675865536, 67572555776, 68464194240, 69350780928, 70232315840, 71108798976, 71980230336,
  72846609920, 73707937728, 74564213760, 75415438016, 76261610496, 77102731200, 77938800128, 78769817280, 79595782656, 80416696256,
  81232558080, 82043368128, 82849126400, 83649832896, 84445487616, 85236090560, 86021641728, 86802141120, 87577588736, 88347984576,
  89113328640, 89873620928, 90628861440, 91379050176, 92124187136, 92864272320, 93599305728, 94329287360, 95054217216, 95774095296,
  96488921600, 97198696128, 97903418880, 98603089856, 99297709056, 99987276480, 100671792128, 101351256000, 102025668096, 102695028416,
  103359336960, 104018593728, 104672798720, 105321951936, 105966053376, 106605103040, 107239100928, 107868047040, 108491941376, 109110783936,
  109724574720, 110333313728, 110937000960, 111535636416, 112129220096, 112717752000, 113301232128, 113879660480, 114453037056, 115021361856,
  115584634880, 116142856128, 116696025600, 117244143296, 117787209216, 118325223360, 118858185728, 119386096320, 119908955136, 120426762176,
  120939517440, 121447220928, 121949872640, 122447472576, 122940020736, 123427517120, 123909961728, 124387354560, 124859695616, 125326984896,
  125789222400, 126246408128, 126698542080, 127145624256, 127587654656, 128024633280, 128456560128, 128883435200, 129305258496, 129722030016,
  130133749760, 130540417728, 130942033920, 131338598336, 131730110976, 132116571840, 132497980928, 132874338240, 133245643776, 133611897536,
  133973099520, 134329249728, 134680348160, 135026394816, 135367389696, 135703332800, 136034224128, 136360063680, 136680851456, 136996587456,
  137307271680, 137612904128, 137913484800, 138209013696, 138499490816, 138784916160, 139065289728, 139340611520, 139610881536, 139876099776,
  140136266240, 140391380928, 140641443840, 140886454976, 141126414336, 141361321920, 141591177728, 141815981760, 142035734016, 142250434496,
  142460083200, 142664680128, 142864225280, 143058718656, 143248160256, 143432550080, 143611888128, 143786174400, 143955408896, 144119591616,
  144278722560, 144432801728, 144581829120, 144725804736, 144864728576, 144998600640, 145127420928, 145251189440, 145369906176, 145483571136,
  145592184320, 145695745728, 145794255360, 145887713216, 145976119296, 146059473600, 146137776128, 146211026880, 146279225856, 146342373056,
  146400468480, 146453512128, 146501504000, 146544444096, 146582332416, 146615168960, 146642953728, 146665686720, 146683367936, 146695997376,
  146703575040, 146706100928, 146703575040, 146695997376, 146683367936, 146665686720, 146642953728, 146615168960, 146582332416, 146544444096,
  146501504000, 146453512128, 146400468480, 146342373056, 146279225856, 146211026880, 146137776128, 146059473600, 145976119296, 145887713216,
  145794255360, 145695745728, 145592184320, 145483571136, 145369906176, 145251189440, 145127420928, 144998600640, 144864728576, 144725804736,
  144581829120, 144432801728, 144278722560, 144119591616, 143955408896, 143786174400, 143611888128, 143432550080, 143248160256, 143058718656,
  142864225280, 142664680128, 142460083200, 142250434496, 142035734016, 141815981760, 141591177728, 141361321920, 141126414336, 140886454976,
  140641443840, 140391380928, 140136266240, 139876099776, 139610881536, 139340611520, 139065289728, 138784916160, 138499490816, 138209013696,
  137913484800, 137612904128, 137307271680, 136996587456, 136680851456, 136360063680, 136034224128, 135703332800, 135367389696, 135026394816,
  134680348160, 134329249728, 133973099520, 133611897536, 133245643776, 132874338240, 132497980928, 132116571840, 131730110976, 131338598336,
  130942033920, 130540417728, 130133749760, 129722030016, 129305258496, 128883435200, 128456560128, 128024633280, 127587654656, 127145624256,
  126698542080, 126246408128, 125789222400, 125326984896, 124859695616, 124387354560, 123909961728, 123427517120, 122940020736, 122447472576,
  121949872640, 121447220928, 120939517440, 120426762176, 119908955136, 119386096320, 118858185728, 118325223360, 117787209216, 117244143296,
  116696025600, 116142856128, 115584634880, 115021361856, 114453037056, 113879660480, 113301232128, 112717752000, 112129220096, 111535636416,
  110937000960, 110333313728, 109724574720, 109110783936, 108491941376, 107868047040, 107239100928, 106605103040, 105966053376, 105321951936,
  104672798720, 104018593728, 103359336960, 102695028416, 102025668096, 101351256000, 100671792128, 99987276480, 99297709056, 98603089856,
  97903418880, 97198696128, 96488921600, 95774095296, 95054217216, 94329287360, 93599305728, 92864272320, 92124187136, 91379050176,
  90628861440, 89873620928, 89113328640, 88347984576, 87577588736, 86802141120, 86021641728, 85236090560, 84445487616, 83649832896,
  82849126400, 82043368128, 81232558080, 80416696256, 79595782656, 78769817280, 77938800128, 77102731200, 76261610496, 75415438016,
  74564213760, 73707937728, 72846609920, 71980230336, 71108798976, 70232315840, 69350780928, 68464194240, 67572555776, 66675865536,
  65774123520, 64867329728, 63955484160, 63038586816, 62116637696, 61189636800, 60257584128, 59320479680, 58378323456, 57431115456,
  56478855680, 55521544128, 54559180800, 53591765696, 52619298816, 51641780160, 50659209728, 49671587520, 48678913536, 47681187776,
  46678410240, 45670580928, 44657699840, 43639766976, 42616782336, 41588745920, 40555657728, 39517517760, 38474326016, 37426082496,
  36372787200, 35314440128, 34251041280, 33182590656, 32109088256, 31030534080, 29946928128, 28858270400, 27764560896, 26665799616,
  25561986560, 24453121728, 23339205120, 22220236736, 21096216576, 19967144640, 18833020928, 17693845440, 16549618176, 15400339136,
  14246008320, 13086625728, 11922191360, 10752705216, 9578167296, 8398577600, 7213936128, 6024242880, 4829497856, 3629701056,
  2424852480, 1214952128, 0]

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
[0, 174223088, 347726223, 520509402, 692572623, 863915886, 1034539191, 1204442542, 1373625942, 1542089397,
  1709832915, 1876856503, 2043160172, 2208743934, 2373607802, 2537751791, 2701175916, 2863880196, 3025864649, 3187129296,
  3347674159, 3507499261, 3666604626, 3824990281, 3982656252, 4139602568, 4295829258, 4451336353, 4606123885, 4760191886,
  4913540389, 5066169429, 5218079042, 5369269263, 5519740129, 5669491678, 5818523948, 5966836977, 6114430805, 6261305470,
  6407461013, 6552897473, 6697614890, 6841613305, 6984892756, 7127453284, 7269294928, 7410417727, 7550821719, 7690506942,
  7829473433, 7967721229, 8105250364, 8242060873, 8378152789, 8513526143, 8648180965, 8782117283, 8915335124, 9047834513,
  9179615472, 9310678021, 9441022178, 9570647957, 9699555371, 9827744430, 9955215139, 10081967500, 10208001513, 10333317173,
  10457914471, 10581793394, 10704953923, 10827396036, 10949119706, 11070124899, 11190411577, 11309979694, 11428829200, 11546960037,
  11664372140, 11781065436, 11897039846, 12012295282, 12126831646, 12240648833, 12353746726, 12466125199, 12577784115, 12688723325,
  12798942667, 12908441967, 13017221036, 13125279671, 13232617651, 13339234737, 13445130709, 13550305366, 13654758523, 13758490011,
  13861499678, 13963787387, 14065353022, 14166196478, 14266317664, 14365716504, 14464392936, 14562346911, 14659578394, 14756087363,
  14851873808, 14946937730, 15041279144, 15134898075, 15227794558, 15319968640, 15411420378, 15502149839, 15592157098, 15681442240,
  15770005359, 15857846558, 15944965946, 16031363640, 16117039765, 16201994453, 16286227842, 16369740077, 16452531309, 16534601693,
  16615951390, 16696580566, 16776489391, 16855678040, 16934146690, 17011895523, 17088924728, 17165234508, 17240825065, 17315696605,
  17389849333, 17463283455, 17535999177, 17607996705, 17679276245, 17749838006, 17819682196, 17888809021, 17957218684, 18024911386,
  18091887325, 18158146696, 18223689689, 18288516493, 18352627290, 18416022258, 18478701571, 18540665397, 18601913898, 18662447230,
  18722265543, 18781368983, 18839757690, 18897431794, 18954391418, 19010636675, 19066167669, 19120984496, 19175087240, 19228475976,
  19281150767, 19333111664, 19384358707, 19434891924, 19484711329, 19533816923, 19582208694, 19629886617, 19676850648, 19723100730,
  19768636788, 19813458731, 19857566450, 19900959818, 19943638690, 19985602899, 20026852259, 20067386563, 20107205582, 20146309065,
  20184696736, 20222368295, 20259323416, 20295561747, 20331082908, 20365886492, 20399972060, 20433339145, 20465987246, 20497915829,
  20529124325, 20559612128, 20589378594, 20618423037, 20646744731, 20674342904, 20701216740, 20727365373, 20752787886, 20777483308,
  20801450611, 20824688705, 20847196437, 20868972585, 20890015852, 20910324864, 20929898161, 20948734193, 20966831308, 20984187745,
  21000801623, 21016670925, 21031793481, 21046166947, 21059788768, 21072661068, 21084786014, 21096165654, 21106801875, 21116696609,
  21125851752, 21134269883, 21141952220, 21148900590, 21155116782, 21160602548, 21165359603, 21169389624, 21172694252, 21175275089,
  21177133655, 21178271477, 21178690046, 21178390814, 21177375196, 21175644569, 21173200224, 21170043462, 21166175545, 21161597697,
  21156311104, 21150316863, 21143616082, 21136209831, 21128099139, 21119284996, 21109768353, 21099550120, 21088631168, 21077012273,
  21064694225, 21051677773, 21037963624, 21023552444, 21008444857, 20992642120, 20976146005, 20958956878, 20941075174, 20922501170,
  20903235097, 20883277261, 20862627803, 20841286818, 20819255087, 20796532605, 20773119320, 20749015132, 20724219893, 20698733405,
  20672555420, 20645685772, 20618124110, 20589870030, 20560923076, 20531282877, 20500948866, 20469920421, 20438197008, 20405777888,
  20372662708, 20338850757, 20304341111, 20269132784, 20233224727, 20196615826, 20159305061, 20121291181, 20082572867, 20043148728,
  20003017300, 19962177219, 19920626867, 19878364550, 19835388491, 19791697095, 19747288556, 19702160577, 19656311192, 19609738246,
  19562439315, 19514412192, 19465654225, 19416163056, 19365935770, 19314969640, 19263261738, 19210808997, 19157608252, 19103656177,
  19048949274, 18993483926, 18937256364, 18880262658, 18822498727, 18763960271, 18704642994, 18644542206, 18583653009, 18521970284,
  18459488677, 18396202582, 18332106128, 18267193156, 18201457205, 18134891483, 18067488932, 17999241995, 17930142699, 17860182616,
  17789352817, 17717643821, 17645045540, 17571547205, 17497137319, 17421803464, 17345532234, 17268309078, 17190118099, 17110941812,
  17030760774, 16949553142, 16867294006, 16783953668, 16700137682, 16615853970, 16531089153, 16445824246, 16360067192, 16273815109,
  16187158693, 16099923643, 16012190245, 15923955488, 15835216318, 15745969641, 15656212318, 15565941168, 15475152964, 15383838532,
  15292000458, 15199635375, 15106739865, 15013310462, 14919343645, 14824829653, 14729771058, 14634164178, 14538005288, 14441290580,
  14344009732, 14246165303, 14147753329, 14048769754, 13949210470, 13849071302, 13748348007, 13647036268, 13545124771, 13442615989,
  13339505385, 13235788339, 13131460151, 13026516040, 12921038912, 12815097145, 12708509400, 12601285290, 12493404536, 12384861638,
  12275666383, 12165797683, 12055249744, 11944111684, 11832282309, 11719755439, 11606524798, 11492583949, 11377926336, 11262545281,
  11146451082, 11029619577, 10912043644, 10793715967, 10674647100, 10554811364, 10434200969, 10312826622, 10190661386, 10067754454,
  9944058967, 9819546670, 9694208557, 9568035350, 9441017553, 9313166276, 9184450607, 9054860266, 8924384711, 8793013063,
  8660756633, 8527581406, 8393475527, 8258426807, 8122456988, 7985536920, 7847601220, 7708690436, 7568778096, 7427827084,
  7285863261, 7142826466, 6998752123, 6853565836, 6707288807, 6559892244, 6411355324, 6261662138, 6110788412, 5958708669,
  5805404011, 5650850804, 5495024549, 5337901520, 5179449408, 5019664175, 4858490491, 4695896528, 4531848726, 4366311352,
  4199246211, 4030613524, 3860369735, 3688469419, 3514863237, 3339509743, 3162337073, 2983283428, 2802281781, 2619258609,
  2434133223, 2246817197, 2057211971, 1865211983, 1670686139, 1473493475, 1273471887, 1070431791, 864150665, 654356849,
  440718564, 222815345, 0]

private def eVec130 : List Nat :=
[0, 9832081, 19626308, 29382380, 39099998, 48778866, 58418693, 68019188, 77580064, 87101039,
  96581831, 106022163, 115421760, 124780351, 134097668, 143373444, 152607417, 161799327, 170948919, 180055938,
  189120134, 198141259, 207119068, 216053320, 224943776, 233790201, 242592361, 251350027, 260062971, 268730971,
  277353804, 285931252, 294463101, 302949138, 311389153, 319782940, 328130295, 336431018, 344684910, 352891776,
  361051425, 369163666, 377228313, 385245183, 393214093, 401134867, 409007328, 416831304, 424606625, 432333124,
  440010636, 447639000, 455218057, 462747650, 470227626, 477657833, 485038125, 492368354, 499648379, 506878058,
  514057254, 521185833, 528263661, 535290608, 542266547, 549191354, 556064906, 562887083, 569657768, 576376847,
  583044207, 589659737, 596223332, 602734886, 609194297, 615601464, 621956290, 628258680, 634508541, 640705783,
  646850316, 652942056, 658980919, 664966824, 670899692, 676779446, 682606011, 688379317, 694099292, 699765870,
  705378984, 710938571, 716444571, 721896925, 727295575, 732640467, 737931550, 743168778, 748352108, 753481500,
  758556921, 763578337, 768545722, 773459052, 778318306, 783123466, 787874520, 792571457, 797214270, 801802956,
  806337514, 810817948, 815244264, 819616471, 823934581, 828198609, 832408574, 836564497, 840666402, 844714316,
  848708268, 852648291, 856534421, 860366694, 864145151, 867869836, 871540792, 875158070, 878721718, 882231790,
  885688341, 889091428, 892441111, 895737451, 898980514, 902170366, 905307074, 908390710, 911421347, 914399058,
  917323921, 920196014, 923015417, 925782214, 928496488, 931158326, 933767815, 936325045, 938830107, 941283094,
  943684102, 946033225, 948330563, 950576214, 952770280, 954912863, 957004067, 959043998, 961032762, 962970467,
  964857224, 966693142, 968478335, 970212916, 971896999, 973530701, 975114139, 976647430, 978130696, 979564055,
  980947631, 982281546, 983565924, 984800889, 985986568, 987123088, 988210576, 989249162, 990238975, 991180146,
  992072806, 992917087, 993713124, 994461049, 995160998, 995813107, 996417511, 996974348, 997483756, 997945873,
  998360837, 998728790, 999049872, 999324223, 999551985, 999733301, 999868313, 999957164, 1000000000, 999996964,
  999948200, 999853855, 999714075, 999529005, 999298793, 999023585, 998703530, 998338775, 997929469, 997475760,
  996977798, 996435731, 995849710, 995219885, 994546406, 993829424, 993069090, 992265554, 991418968, 990529484,
  989597253, 988622428, 987605161, 986545603, 985443909, 984300401, 983115402, 981889230, 980622203, 979314635,
  977966837, 976579118, 975151787, 973685148, 972179503, 970635152, 969052392, 967431520, 965772829, 964076609,
  962343149, 960572736, 958765654, 956922184, 955042607, 953127201, 951176241, 949190001, 947168751, 945112762,
  943022301, 940897632, 938739019, 936546723, 934321004, 932062117, 929770319, 927445862, 925088998, 922699976,
  920279043, 917826445, 915342425, 912827226, 910281087, 907704245, 905096938, 902459399, 899791861, 897094555,
  894367709, 891611552, 888826308, 886012202, 883169454, 880298286, 877398917, 874471562, 871516438, 868533758,
  865523733, 862486575, 859422493, 856331692, 853214379, 850070757, 846901030, 843705397, 840484058, 837237211,
  833965052, 830667776, 827345576, 823998643, 820627168, 817231340, 813811346, 810367372, 806899602, 803408220,
  799893407, 796355343, 792794207, 789210177, 785603428, 781974136, 778322474, 774648614, 770952727, 767234981,
  763495546, 759734589, 755952274, 752148765, 748324227, 744478821, 740612707, 736726045, 732818992, 728891706,
  724944342, 720977054, 716989997, 712983321, 708957179, 704911718, 700847089, 696763439, 692660914, 688539658,
  684399817, 680241534, 676064949, 671870204, 667657439, 663426791, 659178400, 654912401, 650628929, 646328119,
  642010105, 637675019, 633322991, 628954153, 624568634, 620166562, 615748064, 611313267, 606862296, 602395275,
  597912329, 593413578, 588899146, 584369153, 579839160, 575309167, 570779174, 566249181, 561719188, 557189195,
  552659202, 548129209, 543599216, 539069223, 534539230, 530009237, 525479244, 520949251, 516419258, 511889265,
  507359272, 502829279, 498299286, 493769293, 489239300, 484709307, 480179314, 475649321, 471119328, 466589335,
  462059342, 457529349, 452999356, 448469363, 443939370, 439409377, 434879384, 430349391, 425819398, 421289405,
  416759412, 412229419, 407699426, 403169433, 398639440, 394109447, 389579454, 385049461, 380519468, 375989475,
  371459482, 366929489, 362399496, 357869503, 353339510, 348809517, 344279524, 339749531, 335219538, 330689545,
  326159552, 321629559, 317099566, 312569573, 308039580, 303509587, 298979594, 294449601, 289919608, 285389615,
  280859622, 276329629, 271799636, 267269643, 262739650, 258209657, 253679664, 249149670, 244619676, 240089682,
  235559688, 231029694, 226499700, 221969706, 217439712, 212909718, 208379724, 203849730, 199319736, 194789742,
  190259748, 185729754, 181199760, 176669766, 172139772, 167609778, 163079784, 158549790, 154019796, 149489802,
  144959808, 140429814, 135899820, 131369826, 126839832, 122309838, 117779844, 113249850, 108719856, 104189862,
  99659868, 95129874, 90599880, 86069886, 81539892, 77009898, 72479904, 67949910, 63419916, 58889922,
  54359928, 49829934, 45299940, 40769946, 36239952, 31709958, 27179964, 22649970, 18119976, 13589982,
  9059988, 4529994, 0]

private def u130 : List Nat :=
[0, 174223089, 347726224, 520509403, 692572624, 863915887, 1034539192, 1204442543, 1373625943, 1542089398,
  1709832916, 1876856504, 2043160173, 2208743935, 2373607803, 2537751792, 2701175917, 2863880197, 3025864650, 3187129297,
  3347674160, 3507499262, 3666604627, 3824990282, 3982656253, 4139602569, 4295829259, 4451336354, 4606123886, 4760191887,
  4913540390, 5066169430, 5218079043, 5369269264, 5519740130, 5669491679, 5818523949, 5966836978, 6114430806, 6261305471,
  6407461014, 6552897474, 6697614891, 6841613306, 6984892757, 7127453285, 7269294929, 7410417728, 7550821720, 7690506943,
  7829473434, 7967721230, 8105250365, 8242060874, 8378152790, 8513526144, 8648180966, 8782117284, 8915335125, 9047834514,
  9179615473, 9310678022, 9441022179, 9570647958, 9699555372, 9827744431, 9955215140, 10081967501, 10208001514, 10333317174,
  10457914472, 10581793395, 10704953924, 10827396037, 10949119707, 11070124900, 11190411578, 11309979695, 11428829201, 11546960038,
  11664372141, 11781065437, 11897039847, 12012295283, 12126831647, 12240648834, 12353746727, 12466125200, 12577784116, 12688723326,
  12798942668, 12908441968, 13017221037, 13125279672, 13232617652, 13339234738, 13445130710, 13550305367, 13654758524, 13758490012,
  13861499679, 13963787388, 14065353023, 14166196479, 14266317665, 14365716505, 14464392937, 14562346912, 14659578395, 14756087364,
  14851873809, 14946937731, 15041279145, 15134898076, 15227794559, 15319968641, 15411420379, 15502149840, 15592157099, 15681442241,
  15770005360, 15857846559, 15944965947, 16031363641, 16117039766, 16201994454, 16286227843, 16369740078, 16452531310, 16534601694,
  16615951391, 16696580567, 16776489392, 16855678041, 16934146691, 17011895524, 17088924729, 17165234509, 17240825066, 17315696606,
  17389849334, 17463283456, 17535999178, 17607996706, 17679276246, 17749838007, 17819682197, 17888809022, 17957218685, 18024911387,
  18091887326, 18158146697, 18223689690, 18288516494, 18352627291, 18416022259, 18478701572, 18540665398, 18601913899, 18662447231,
  18722265544, 18781368984, 18839757691, 18897431795, 18954391419, 19010636676, 19066167670, 19120984497, 19175087241, 19228475977,
  19281150768, 19333111665, 19384358708, 19434891925, 19484711330, 19533816924, 19582208695, 19629886618, 19676850649, 19723100731,
  19768636789, 19813458732, 19857566451, 19900959819, 19943638691, 19985602900, 20026852260, 20067386564, 20107205583, 20146309066,
  20184696737, 20222368296, 20259323417, 20295561748, 20331082909, 20365886493, 20399972061, 20433339146, 20465987247, 20497915830,
  20529124326, 20559612129, 20589378595, 20618423038, 20646744732, 20674342905, 20701216741, 20727365374, 20752787887, 20777483309,
  20801450612, 20824688706, 20847196438, 20868972586, 20890015853, 20910324865, 20929898162, 20948734194, 20966831309, 20984187746,
  21000801624, 21016670926, 21031793482, 21046166948, 21059788769, 21072661069, 21084786015, 21096165655, 21106801876, 21116696610,
  21125851753, 21134269884, 21141952221, 21148900591, 21155116783, 21160602549, 21165359604, 21169389625, 21172694253, 21175275090,
  21177133656, 21178271478, 21178690047, 21178390815, 21177375197, 21175644570, 21173200225, 21170043463, 21166175546, 21161597698,
  21156311105, 21150316864, 21143616083, 21136209832, 21128099140, 21119284997, 21109768354, 21099550121, 21088631169, 21077012274,
  21064694226, 21051677774, 21037963625, 21023552445, 21008444858, 20992642121, 20976146006, 20958956879, 20941075175, 20922501171,
  20903235098, 20883277262, 20862627804, 20841286819, 20819255088, 20796532606, 20773119321, 20749015133, 20724219894, 20698733406,
  20672555421, 20645685773, 20618124111, 20589870031, 20560923077, 20531282878, 20500948867, 20469920422, 20438197009, 20405777889,
  20372662709, 20338850758, 20304341112, 20269132785, 20233224728, 20196615827, 20159305062, 20121291182, 20082572868, 20043148729,
  20003017301, 19962177220, 19920626868, 19878364551, 19835388492, 19791697096, 19747288557, 19702160578, 19656311193, 19609738247,
  19562439316, 19514412193, 19465654226, 19416163057, 19365935771, 19314969641, 19263261739, 19210808998, 19157608253, 19103656178,
  19048949275, 18993483927, 18937256365, 18880262659, 18822498728, 18763960272, 18704642995, 18644542207, 18583653010, 18521970285,
  18459488678, 18396202583, 18332106129, 18267193157, 18201457206, 18134891484, 18067488933, 17999241996, 17930142700, 17860182617,
  17789352818, 17717643822, 17645045541, 17571547206, 17497137320, 17421803465, 17345532235, 17268309079, 17190118100, 17110941813,
  17030760775, 16949553143, 16867294007, 16783953669, 16700137683, 16615853971, 16531089154, 16445824247, 16360067193, 16273815110,
  16187158694, 16099923644, 16012190246, 15923955489, 15835216319, 15745969642, 15656212319, 15565941169, 15475152965, 15383838533,
  15292000459, 15199635376, 15106739866, 15013310463, 14919343646, 14824829654, 14729771059, 14634164179, 14538005289, 14441290581,
  14344009733, 14246165304, 14147753330, 14048769755, 13949210471, 13849071303, 13748348008, 13647036269, 13545124772, 13442615990,
  13339505386, 13235788340, 13131460152, 13026516041, 12921038913, 12815097146, 12708509401, 12601285291, 12493404537, 12384861639,
  12275666384, 12165797684, 12055249745, 11944111685, 11832282310, 11719755440, 11606524799, 11492583950, 11377926337, 11262545282,
  11146451083, 11029619578, 10912043645, 10793715968, 10674647101, 10554811365, 10434200970, 10312826623, 10190661387, 10067754455,
  9944058968, 9819546671, 9694208558, 9568035351, 9441017554, 9313166277, 9184450608, 9054860267, 8924384712, 8793013064,
  8660756634, 8527581407, 8393475528, 8258426808, 8122456989, 7985536921, 7847601221, 7708690437, 7568778097, 7427827085,
  7285863262, 7142826467, 6998752124, 6853565837, 6707288808, 6559892245, 6411355325, 6261662139, 6110788413, 5958708670,
  5805404012, 5650850805, 5495024550, 5337901521, 5179449409, 5019664176, 4858490492, 4695896529, 4531848727, 4366311353,
  4199246212, 4030613525, 3860369736, 3688469420, 3514863238, 3339509744, 3162337074, 2983283429, 2802281782, 2619258610,
  2434133224, 2246817198, 2057211972, 1865211984, 1670686140, 1473493476, 1273471888, 1070431792, 864150666, 654356850,
  440718565, 222815346, 0]

private def c171_out : List Nat :=
[0, 145640329, 290679016, 435116095, 578951604, 722185586, 864818088, 1006849161, 1148278860, 1289107245,
  1429334379, 1568960329, 1707985165, 1846408961, 1984231795, 2121453748, 2258074904, 2394095350, 2529515174, 2664334469,
  2798553333, 2932171862, 3065190156, 3197608316, 3329426447, 3460644654, 3591263044, 3721281727, 3850700813, 3979520414,
  4107740644, 4235361616, 4362383446, 4488806251, 4614630147, 4739855251, 4864481682, 4988509557, 5111938995, 5234770114,
  5357003032, 5478637868, 5599674738, 5720113760, 5839955051, 5959198726, 6077844899, 6195893685, 6313345196, 6430199542,
  6546456834, 6662117179, 6777180683, 6891647451, 7005517588, 7118791202, 7231468399, 7343549282, 7455033950, 7565922499,
  7676215023, 7785911610, 7895012347, 8003517318, 8111426603, 8218740278, 8325458414, 8431581078, 8537108332, 8642040232,
  8746376830, 8850118172, 8953264298, 9055815244, 9157771039, 9259131706, 9359897261, 9460067716, 9559643074, 9658623334,
  9757008488, 9854798521, 9951993409, 10048593122, 10144597620, 10240006856, 10334820775, 10429039312, 10522662393, 10615689936,
  10708121847, 10799958025, 10891198358, 10981842722, 11071890984, 11161343001, 11250198617, 11338457665, 11426119966, 11513185328,
  11599653546, 11685524402, 11770797665, 11855473090, 11939550417, 12023029372, 12105909665, 12188190990, 12269873025, 12350955431,
  12431437852, 12511319913, 12590601221, 12669281363, 12747359907, 12824836400, 12901710367, 12977981312, 13053648715, 13128712031,
  13203170690, 13277024097, 13350271627, 13422912629, 13494946419, 13566372285, 13637189479, 13707397220, 13776994689, 13845981030,
  13914355343, 13982116687, 14049264074, 14115796465, 14181712769, 14247011837, 14311692458, 14375753352, 14439193165, 14502010458,
  14564203700, 14625771251, 14686711341, 14747025382, 14806714767, 14865780871, 14924225411, 14982050253, 15039256700, 15095846037,
  15151819506, 15207178356, 15261923817, 15316057101, 15369579402, 15422491871, 15474795666, 15526491926, 15577581772, 15628066308,
  15677946592, 15727223637, 15775898492, 15823972241, 15871445842, 15918320206, 15964596336, 16010275189, 16055357731, 16099845050,
  16143738018, 16187037459, 16229744208, 16271859138, 16313383046, 16354316709, 16394660887, 16434416319, 16473583727, 16512163842,
  16550157376, 16587564992, 16624387334, 16660625057, 16696278795, 16731349227, 16765836949, 16799742441, 16833066229, 16865808817,
  16897971238, 16929553498, 16960556074, 16990979422, 17020823977, 17050090154, 17078778347, 17106888929, 17134422252, 17161378612,
  17187758318, 17213561659, 17238788901, 17263440289, 17287516045, 17311016333, 17333941332, 17356291196, 17378066059, 17399266031,
  17419891160, 17439941510, 17459417120, 17478318007, 17496644162, 17514395552, 17531572120, 17548173784, 17564200395, 17579651821,
  17594527904, 17608828459, 17622553275, 17635702114, 17648275224, 17660273253, 17671695783, 17682542455, 17692812793, 17702506293,
  17711622510, 17720160879, 17728120804, 17735502213, 17742304443, 17748526800, 17754168555, 17759228947, 17763707181, 17767602428,
  17770913923, 17773640764, 17775782014, 17777336697, 17778303905, 17778682586, 17778471647, 17777670065, 17776276665, 17774290567,
  17771710622, 17768535521, 17764763912, 17760394395, 17755425523, 17749855923, 17743684048, 17736908301, 17729527032, 17721538537,
  17712941189, 17703733170, 17693912604, 17683477554, 17672426222, 17660756650, 17648466508, 17635553718, 17622016058, 17607851103,
  17593056593, 17577629928, 17561568732, 17544870206, 17527531693, 17509550381, 17490923354, 17471647620, 17451720061, 17431137428,
  17409896382, 17387993464, 17365425091, 17342187563, 17318277013, 17293689571, 17268421067, 17242467168, 17215823370, 17188484986,
  17160447133, 17131704723, 17102252443, 17072084744, 17041195821, 17009579659, 16977229858, 16944139693, 16910302084, 16875709563,
  16840354232, 16804227720, 16767321126, 16729624983, 16691129110, 16651822556, 16611693482, 16570729005, 16528915007, 16486235850,
  16442674028, 16398209636, 16352818724, 16307041742, 16260876959, 16214322635, 16167438609, 16120252127, 16072668768, 16024686729,
  15976299921, 15927510769, 15878317414, 15828717976, 15778710554, 15728288841, 15677455288, 15626207934, 15574544798, 15522463878,
  15469958628, 15417022419, 15363662293, 15309885377, 15255671060, 15201012483, 15145926193, 15090405299, 15034452340, 14978089005,
  14921279519, 14864016738, 14806303154, 14748146194, 14689533653, 14630463101, 14570932070, 14510938082, 14450478617, 14389556230,
  14328168371, 14266307287, 14203970322, 14141160064, 14077873825, 14014119524, 13949883780, 13885147605, 13819918939, 13754194897,
  13688066173, 13621358463, 13554152050, 13486443919, 13418231015, 13349510239, 13280278450, 13210532463, 13140269049, 13069479030,
  12998164989, 12926323555, 12853951307, 12781044775, 12707600435, 12633608522, 12559071604, 12483985996, 12408347969, 12332153710,
  12255392894, 12178068076, 12100175287, 12021710468, 11942669506, 11863048221, 11782842365, 11702047618, 11620652661, 11538659962,
  11456064978, 11372863085, 11289049578, 11204619670, 11119656262, 11034227727, 10948152721, 10861440850, 10774071829, 10686040153,
  10597355602, 10507997082, 10417958792, 10327329844, 10236009037, 10143990184, 10051267002, 9957833046, 9863681753, 9768806438,
  9673217390, 9576890439, 9479818455, 9381994113, 9283427958, 9184094302, 9083985345, 8983111786, 8881446677, 8779039200,
  8675842486, 8571828268, 8466987530, 8361310982, 8254789115, 8147433027, 8039211794, 7930115121, 7820132453, 7709252896,
  7597487746, 7484802973, 7371186705, 7256626736, 7141144791, 7024711702, 6907262066, 6788836412, 6669408247, 6548940434,
  6427458810, 6304903191, 6181308976, 6056601743, 5930802666, 5803882924, 5675821664, 5546602944, 5416202456, 5284594686,
  5151760700, 5017676822, 4882318509, 4745661990, 4607674906, 4468353166, 4327641384, 4185507669, 4041918397, 3896837762,
  3750227492, 3602047721, 3452254803, 3300803208, 3147643486, 2992734064, 2836002938, 2677388152, 2516822498, 2354232250,
  2189536482, 2022646493, 1853463397, 1681881242, 1507768456, 1330983477, 1151363436, 968717723, 782822386, 593403615,
  400126050, 202562063, 0]

private def c172_m0 : List Nat :=
[0, 144065662, 287537463, 430415469, 572699747, 714390369, 855487410, 995990949, 1135901069, 1275217854,
  1413941393, 1552071778, 1689609102, 1826553463, 1962904961, 2098663698, 2233829778, 2368403308, 2502384399, 2635773161,
  2768569707, 2900774151, 3032386609, 3163407198, 3293836037, 3423673245, 3552918944, 3681573256, 3809636303, 3937108209,
  4063989098, 4190279095, 4315978324, 4441086910, 4565604978, 4689532654, 4812870062, 4935617326, 5057774570, 5179341918,
  5300319492, 5420707414, 5540505805, 5659714785, 5778334472, 5896364983, 6013806434, 6130658938, 6246922607, 6362597552,
  6477683881, 6592181699, 6706091113, 6819412233, 6932145164, 7044290010, 7155846871, 7266815843, 7377197018, 7486990486,
  7596196331, 7704814637, 7812845482, 7920288942, 8027145085, 8133413977, 8239095677, 8344190239, 8448697712, 8552618140,
  8655951561, 8758698006, 8860857502, 8962430068, 9063415718, 9163814458, 9263626288, 9362851203, 9461489191, 9559540233,
  9657004300, 9753881357, 9850171360, 9945874258, 10040989989, 10135518484, 10229459664, 10322813440, 10415579715, 10507758381,
  10599349320, 10690352403, 10780767492, 10870594438, 10959833078, 11048483240, 11136544738, 11224017374, 11310900938, 11397195206,
  11482899941, 11568014891, 11652539790, 11736474357, 11819818296, 11902571296, 11984733028, 12066303147, 12147281291, 12227667079,
  12307460111, 12386659969, 12465266214, 12543278388, 12620696011, 12697518580, 12773745570, 12849376430, 12924410585, 12998847434,
  13072686348, 13145926670, 13218567712, 13290608756, 13362049052, 13432887813, 13503124218, 13572757405, 13641786473, 13710210477,
  13778028426, 13845239280, 13911841946, 13977835274, 14043218052, 14107989000, 14172146764, 14235689907, 14298616900, 14360926107,
  14422615763, 14483687235, 14544141872, 14603981007, 14663205953, 14721818363, 14779820041, 14837212230, 14893996156, 14950173002,
  15005743958, 15060710197, 15115072873, 15168833124, 15221992043, 15274550732, 15326510276, 15377871740, 15428636172, 15478804576,
  15528377913, 15577357177, 15625743399, 15673537483, 15720740290, 15767352771, 15813375830, 15858810383, 15903657465, 15947917898,
  15991592458, 16034681929, 16077187136, 16119108827, 16160447731, 16201204559, 16241380004, 16280974740, 16319989452, 16358424806,
  16396281418, 16433559887, 16470260822, 16506384814, 16541932496, 16576904419, 16611301022, 16645122786, 16678370173, 16711044169,
  16743144742, 16774672326, 16805627336, 16836010166, 16865821190, 16895060761, 16923729212, 16951826855, 16979353948, 17006310760,
  17032697542, 17058514521, 17083761903, 17108439874, 17132548560, 17156088103, 17179058621, 17201460212, 17223292948, 17244556844,
  17265251927, 17285378202, 17304935651, 17323924231, 17342343875, 17360194493, 17377475969, 17394188122, 17410330787, 17425903774,
  17440906866, 17455339820, 17469202368, 17482494724, 17495217498, 17507370244, 17518952574, 17529963983, 17540403937, 17550271964,
  17559567470, 17568289831, 17576438946, 17584014125, 17591014646, 17597439756, 17603288668, 17608560561, 17613254580, 17617369935,
  17620905701, 17623860916, 17626234581, 17628025764, 17629233389, 17629856342, 17629893577, 17629343896, 17628206396, 17626479906,
  17624163098, 17621254598, 17617752987, 17613656799, 17608964640, 17603674945, 17597786099, 17591296434, 17584204228, 17576507836,
  17568205424, 17559295100, 17549774911, 17539643043, 17528897522, 17517536006, 17505556402, 17492956475, 17479733786, 17465886062,
  17451410693, 17436305290, 17420567045, 17404193289, 17387181201, 17369527856, 17351230252, 17332285265, 17312689639, 17292440028,
  17271532968, 17249964871, 17227732033, 17204830583, 17181256648, 17157006057, 17132074476, 17106457402, 17080150150, 17053147840,
  17025445387, 16997037484, 16967918588, 16938082902, 16907524420, 16876236754, 16844213192, 16811446670, 16777929736, 16743654512,
  16708612649, 16672795273, 16636192945, 16598795515, 16560592070, 16521570813, 16481718907, 16441022289, 16399465385, 16357030762,
  16313698601, 16269445063, 16224807160, 16179783187, 16134371413, 16088570098, 16042439081, 15996005608, 15949175258, 15901946228,
  15854312429, 15806276286, 15757835940, 15708989511, 15659735098, 15610066394, 15559985850, 15509491505, 15458581378, 15407253467,
  15355501226, 15303318026, 15250710910, 15197687003, 15144225695, 15090320127, 15035986847, 14981218962, 14926019012, 14870408687,
  14814352211, 14757842439, 14700881864, 14643477913, 14585618382, 14527300840, 14468522818, 14409281839, 14349575383, 14289406005,
  14228771156, 14167663082, 14106079127, 14044021879, 13981488649, 13918487357, 13855004622, 13791021456, 13726545799, 13661574767,
  13596199052, 13530244351, 13463790947, 13396835826, 13329375931, 13261408165, 13192929386, 13123936409, 13054426004, 12984388994,
  12913827962, 12842739537, 12771120298, 12698966775, 12626275444, 12553036540, 12479252631, 12404920032, 12330035014, 12254593765,
  12178585958, 12102014149, 12024874369, 11947162559, 11868874606, 11790006330, 11710553483, 11630511745, 11549869797, 11468630107,
  11386788132, 11304339248, 11221278750, 11137601851, 11053391453, 10968715927, 10883393930, 10797435068, 10710819057, 10623540390,
  10535608848, 10447003337, 10357718057, 10267842118, 10177274320, 10086008477, 9994038304, 9901357357, 9807959073, 9713836767,
  9619000728, 9523426786, 9427107811, 9330036478, 9232223333, 9133642686, 9034286738, 8934166188, 8833254088, 8731599620,
  8629155915, 8525894706, 8421806977, 8316883438, 8211114580, 8104511501, 7997043277, 7888699613, 7779469954, 7669343406,
  7558331265, 7446399501, 7333536242, 7219729283, 7105000348, 6989320268, 6872623642, 6754950998, 6636275842, 6516561039,
  6395832424, 6274029814, 6151188608, 6027234384, 5902188316, 5776021583, 5648713332, 5520247621, 5390600142, 5259745381,
  5127664404, 4994333535, 4859728231, 4723824721, 4586590646, 4448021916, 4308063143, 4166682437, 4023846174, 3879518548,
  3733661287, 3586234526, 3437194617, 3286496032, 3134089319, 2979932906, 2823954790, 2666093013, 2506280368, 2344443129,
  2180500370, 2014363390, 1845933303, 1675104157, 1501744380, 1325712411, 1146845379, 964952676, 779810348, 591144586,
  398620031, 201809054, 0]

private def c172_out : List Nat :=
[0, 144065462, 287537065, 430414873, 572698954, 714389380, 855486227, 995989573, 1135899500, 1275216094,
  1413939443, 1552069639, 1689606775, 1826550949, 1962902261, 2098660813, 2233826710, 2368400057, 2502380966, 2635769548,
  2768565915, 2900770181, 3032382462, 3163402875, 3293831539, 3423668574, 3552914101, 3681568241, 3809631118, 3937102855,
  4063983576, 4190273406, 4315972469, 4441080890, 4565598795, 4689526308, 4812863554, 4935610658, 5057767743, 5179334933,
  5300312350, 5420700116, 5540498352, 5659707178, 5778326712, 5896357072, 6013798373, 6130650728, 6246914250, 6362589048,
  6477675231, 6592172905, 6706082176, 6819403154, 6932135944, 7044280651, 7155837373, 7266806207, 7377187246, 7486980579,
  7596186290, 7704804463, 7812835177, 7920278506, 8027134520, 8133403284, 8239084857, 8344179293, 8448686642, 8552606947,
  8655940246, 8758686570, 8860845946, 8962418394, 9063403926, 9163802550, 9263614265, 9362839066, 9461476942, 9559527872,
  9656991829, 9753868777, 9850158672, 9945861462, 10040977087, 10135505477, 10229446553, 10322800227, 10415566400, 10507744966,
  10599335806, 10690338791, 10780753783, 10870580633, 10959819179, 11048469248, 11136530654, 11224003199, 11310886673, 11397180852,
  11482885499, 11568000362, 11652525175, 11736459658, 11819803514, 11902556432, 11984718083, 12066288123, 12147266188, 12227651898,
  12307444854, 12386644637, 12465250809, 12543262911, 12620680462, 12697502961, 12773729881, 12849360673, 12924394761, 12998831544,
  13072670393, 13145910651, 13218551630, 13290592613, 13362032848, 13432871550, 13503107896, 13572741026, 13641770038, 13710193987,
  13778011883, 13845222685, 13911825300, 13977818577, 14043201305, 14107972204, 14172129921, 14235673018, 14298599966, 14360909129,
  14422598742, 14483670172, 14544124769, 14603963864, 14663188771, 14721801144, 14779802786, 14837194940, 14893978831, 14950155643,
  15005726566, 15060692773, 15115055419, 15168815640, 15221974531, 15274533193, 15326492710, 15377854148, 15428618556, 15478786937,
  15528360251, 15577339493, 15625725694, 15673519759, 15720722547, 15767335010, 15813358053, 15858792590, 15903639657, 15947900076,
  15991574623, 16034664082, 16077169278, 16119090958, 16160429852, 16201186672, 16241362110, 16280956839, 16319971545, 16358406893,
  16396263501, 16433541967, 16470242900, 16506366890, 16541914571, 16576886494, 16611283097, 16645104862, 16678352251, 16711026250,
  16743126827, 16774654416, 16805609432, 16835992268, 16865803299, 16895042878, 16923711338, 16951808991, 16979336094, 17006292918,
  17032679711, 17058496702, 17083744098, 17108422083, 17132530784, 17156070343, 17179040878, 17201442486, 17223275240, 17244539154,
  17265234256, 17285360551, 17304918020, 17323906621, 17342326287, 17360176927, 17377458426, 17394170603, 17410313293, 17425886305,
  17440889423, 17455322404, 17469184979, 17482477363, 17495200166, 17507352942, 17518935302, 17529946742, 17540386728, 17550254787,
  17559550325, 17568272720, 17576421869, 17583997083, 17590997640, 17597422786, 17603271734, 17608543664, 17613237721, 17617353115,
  17620888920, 17623844174, 17626217879, 17628009103, 17629216770, 17629839765, 17629877042, 17629327405, 17628189949, 17626463504,
  17624146741, 17621238287, 17617736722, 17613640580, 17608948468, 17603658821, 17597770023, 17591280407, 17584188251, 17576491909,
  17568189548, 17559279275, 17549759138, 17539627322, 17528881854, 17517520391, 17505540840, 17492940967, 17479718333, 17465870664,
  17451395351, 17436290004, 17420551815, 17404178116, 17387166086, 17369512799, 17351215254, 17332270326, 17312674760, 17292425209,
  17271518209, 17249950173, 17227717396, 17204816008, 17181242135, 17156991607, 17132060090, 17106443080, 17080135893, 17053133648,
  17025431260, 16997023422, 16967904592, 16938068972, 16907510557, 16876222958, 16844199464, 16811433010, 16777916145, 16743640990,
  16708599197, 16672781891, 16636179633, 16598782273, 16560578899, 16521557713, 16481705879, 16441009333, 16399452502, 16357017952,
  16313685865, 16269432401, 16224794572, 16179770673, 16134358973, 16088557732, 16042426789, 15995993390, 15949163114, 15901934158,
  15854300433, 15806264364, 15757824092, 15708977737, 15659723398, 15610054768, 15559974298, 15509480028, 15458569975, 15407242138,
  15355489971, 15303306845, 15250699803, 15197675970, 15144214736, 15090309242, 15035976036, 14981208225, 14926008349, 14870398098,
  14814341696, 14757831999, 14700871498, 14643467622, 14585608165, 14527290697, 14468512749, 14409271844, 14349565463, 14289396159,
  14228761384, 14167653384, 14106069503, 14044012329, 13981479173, 13918477955, 13854995294, 13791012202, 13726536619, 13661565661,
  13596190020, 13530235393, 13463782063, 13396827016, 13329367195, 13261399503, 13192920798, 13123927895, 13054417564, 12984380628,
  12913819670, 12842731319, 12771112154, 12698958705, 12626267448, 12553028618, 12479244783, 12404912258, 12330027314, 12254586139,
  12178578406, 12102006671, 12024866965, 11947155229, 11868867350, 11789999148, 11710546376, 11630504712, 11549862838, 11468623222,
  11386781321, 11304332511, 11221272087, 11137595263, 11053384939, 10968709487, 10883387564, 10797428776, 10710812839, 10623534246,
  10535602778, 10446997341, 10357712135, 10267836270, 10177268546, 10086002777, 9994032678, 9901351806, 9807953596, 9713831364,
  9618995399, 9523421531, 9427102630, 9330031371, 9232218300, 9133637727, 9034281853, 8934161377, 8833249351, 8731594957,
  8629151326, 8525890191, 8421802536, 8316879071, 8211110287, 8104507282, 7997039132, 7888695542, 7779465957, 7669339483,
  7558327416, 7446395726, 7333532541, 7219725656, 7104996795, 6989316789, 6872620237, 6754947667, 6636272585, 6516557856,
  6395829315, 6274026779, 6151185647, 6027231497, 5902185503, 5776018844, 5648710667, 5520245030, 5390597625, 5259742939,
  5127662036, 4994331241, 4859726011, 4723822575, 4586588574, 4448019918, 4308061219, 4166680587, 4023844398, 3879516846,
  3733659659, 3586232972, 3437193137, 3286494626, 3134087987, 2979931648, 2823953606, 2666091903, 2506279332, 2344442167,
  2180499482, 2014362576, 1845932563, 1675103491, 1501743788, 1325711893, 1146844935, 964952306, 779810052, 591144364,
  398619883, 201808980, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 482 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 352 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 89391840 90084800 1000000 tailC_130_1024 352 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 219015032471 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    219015032471 * 692960 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 482, (runPrimalTours 482 130 1024 80 (gsInitList180 482)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 482) (b := 130) (epsP := 1024) (s_sub_b := 352) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 89391840) (bp := 90084800) (p := 692960) (q := 1000000)
    (D := 1000000000) (A := 219015032471) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 482 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 311) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 482 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 310) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 482 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 310) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 482 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 482 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 482 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 482 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 482 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 482 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 482 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 482 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 144065460 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 482 W14_D_FIN W14_EPS_172 (runCone 482 w14OuterCone c172_out) = 144065460 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 144065460 D24 (732214 * 732214) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 482 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 482 482 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 482 482 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 482, (gsSchedUQ24_180 482 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 482 w14OuterStages = (runPrimalTours 482 172 W14_EPS_172 21 (runPrimalTours 482 171 W14_EPS_172 6 (runPrimalTours 482 130 W14_EPS_PRE 80 (gsInitList180 482)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 482 w14OuterStages = (runPrimalTours 482 172 44000 21 (runPrimalTours 482 171 44000 6 (runPrimalTours 482 130 1024 80 (gsInitList180 482)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 482, (runPrimalTours 482 171 44000 6 (runPrimalTours 482 130 1024 80 (gsInitList180 482))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 482 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 482) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 482) (le_refl 482)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 482) (le_refl 482)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 144065460 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 482 W14_D_FIN W14_EPS_172
            (runCone 482 w14OuterCone (gsSchedUQ24_180 482 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 482 W14_D_FIN W14_EPS_172 (runCone 482 w14OuterCone c172_out) := hmono_n
      _ = 144065460 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((144065460 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((732214 * 732214 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
