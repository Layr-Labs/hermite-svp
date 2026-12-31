import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 541` Hermite Multiplier (`gamma = 1227149 / 10000 = 122.714900`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 169x5 -> 171x2 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `161392187` (`gamma_exact = 122.714680 <= 122.714900`).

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
def W14_GAMMA_NUM : Nat := 1227149
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 169 5 W14_EPS_172
  , .primal 171 2 W14_EPS_172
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
[0, 1363979520, 2722907264, 4076783232, 5425607424, 6769379840, 8108100480, 9441769344, 10770386432, 12093951744,
  13412465280, 14725927040, 16034337024, 17337695232, 18636001664, 19929256320, 21217459200, 22500610304, 23778709632, 25051757184,
  26319752960, 27582696960, 28840589184, 30093429632, 31341218304, 32583955200, 33821640320, 35054273664, 36281855232, 37504385024,
  38721863040, 39934289280, 41141663744, 42343986432, 43541257344, 44733476480, 45920643840, 47102759424, 48279823232, 49451835264,
  50618795520, 51780704000, 52937560704, 54089365632, 55236118784, 56377820160, 57514469760, 58646067584, 59772613632, 60894107904,
  62010550400, 63121941120, 64228280064, 65329567232, 66425802624, 67516986240, 68603118080, 69684198144, 70760226432, 71831202944,
  72897127680, 73958000640, 75013821824, 76064591232, 77110308864, 78150974720, 79186588800, 80217151104, 81242661632, 82263120384,
  83278527360, 84288882560, 85294185984, 86294437632, 87289637504, 88279785600, 89264881920, 90244926464, 91219919232, 92189860224,
  93154749440, 94114586880, 95069372544, 96019106432, 96963788544, 97903418880, 98837997440, 99767524224, 100691999232, 101611422464,
  102525793920, 103435113600, 104339381504, 105238597632, 106132761984, 107021874560, 107905935360, 108784944384, 109658901632, 110527807104,
  111391660800, 112250462720, 113104212864, 113952911232, 114796557824, 115635152640, 116468695680, 117297186944, 118120626432, 118939014144,
  119752350080, 120560634240, 121363866624, 122162047232, 122955176064, 123743253120, 124526278400, 125304251904, 126077173632, 126845043584,
  127607861760, 128365628160, 129118342784, 129866005632, 130608616704, 131346176000, 132078683520, 132806139264, 133528543232, 134245895424,
  134958195840, 135665444480, 136367641344, 137064786432, 137756879744, 138443921280, 139125911040, 139802849024, 140474735232, 141141569664,
  141803352320, 142460083200, 143111762304, 143758389632, 144399965184, 145036488960, 145667960960, 146294381184, 146915749632, 147532066304,
  148143331200, 148749544320, 149350705664, 149946815232, 150537873024, 151123879040, 151704833280, 152280735744, 152851586432, 153417385344,
  153978132480, 154533827840, 155084471424, 155630063232, 156170603264, 156706091520, 157236528000, 157761912704, 158282245632, 158797526784,
  159307756160, 159812933760, 160313059584, 160808133632, 161298155904, 161783126400, 162263045120, 162737912064, 163207727232, 163672490624,
  164132202240, 164586862080, 165036470144, 165481026432, 165920530944, 166354983680, 166784384640, 167208733824, 167628031232, 168042276864,
  168451470720, 168855612800, 169254703104, 169648741632, 170037728384, 170421663360, 170800546560, 171174377984, 171543157632, 171906885504,
  172265561600, 172619185920, 172967758464, 173311279232, 173649748224, 173983165440, 174311530880, 174634844544, 174953106432, 175266316544,
  175574474880, 175877581440, 176175636224, 176468639232, 176756590464, 177039489920, 177317337600, 177590133504, 177857877632, 178120569984,
  178378210560, 178630799360, 178878336384, 179120821632, 179358255104, 179590636800, 179817966720, 180040244864, 180257471232, 180469645824,
  180676768640, 180878839680, 181075858944, 181267826432, 181454742144, 181636606080, 181813418240, 181985178624, 182151887232, 182313544064,
  182470149120, 182621702400, 182768203904, 182909653632, 183046051584, 183177397760, 183303692160, 183424934784, 183541125632, 183652264704,
  183758352000, 183859387520, 183955371264, 184046303232, 184132183424, 184213011840, 184288788480, 184359513344, 184425186432, 184485807744,
  184541377280, 184591895040, 184637361024, 184677775232, 184713137664, 184743448320, 184768707200, 184788914304, 184804069632, 184814173184,
  184819224960, 184819224960, 184814173184, 184804069632, 184788914304, 184768707200, 184743448320, 184713137664, 184677775232, 184637361024,
  184591895040, 184541377280, 184485807744, 184425186432, 184359513344, 184288788480, 184213011840, 184132183424, 184046303232, 183955371264,
  183859387520, 183758352000, 183652264704, 183541125632, 183424934784, 183303692160, 183177397760, 183046051584, 182909653632, 182768203904,
  182621702400, 182470149120, 182313544064, 182151887232, 181985178624, 181813418240, 181636606080, 181454742144, 181267826432, 181075858944,
  180878839680, 180676768640, 180469645824, 180257471232, 180040244864, 179817966720, 179590636800, 179358255104, 179120821632, 178878336384,
  178630799360, 178378210560, 178120569984, 177857877632, 177590133504, 177317337600, 177039489920, 176756590464, 176468639232, 176175636224,
  175877581440, 175574474880, 175266316544, 174953106432, 174634844544, 174311530880, 173983165440, 173649748224, 173311279232, 172967758464,
  172619185920, 172265561600, 171906885504, 171543157632, 171174377984, 170800546560, 170421663360, 170037728384, 169648741632, 169254703104,
  168855612800, 168451470720, 168042276864, 167628031232, 167208733824, 166784384640, 166354983680, 165920530944, 165481026432, 165036470144,
  164586862080, 164132202240, 163672490624, 163207727232, 162737912064, 162263045120, 161783126400, 161298155904, 160808133632, 160313059584,
  159812933760, 159307756160, 158797526784, 158282245632, 157761912704, 157236528000, 156706091520, 156170603264, 155630063232, 155084471424,
  154533827840, 153978132480, 153417385344, 152851586432, 152280735744, 151704833280, 151123879040, 150537873024, 149946815232, 149350705664,
  148749544320, 148143331200, 147532066304, 146915749632, 146294381184, 145667960960, 145036488960, 144399965184, 143758389632, 143111762304,
  142460083200, 141803352320, 141141569664, 140474735232, 139802849024, 139125911040, 138443921280, 137756879744, 137064786432, 136367641344,
  135665444480, 134958195840, 134245895424, 133528543232, 132806139264, 132078683520, 131346176000, 130608616704, 129866005632, 129118342784,
  128365628160, 127607861760, 126845043584, 126077173632, 125304251904, 124526278400, 123743253120, 122955176064, 122162047232, 121363866624,
  120560634240, 119752350080, 118939014144, 118120626432, 117297186944, 116468695680, 115635152640, 114796557824, 113952911232, 113104212864,
  112250462720, 111391660800, 110527807104, 109658901632, 108784944384, 107905935360, 107021874560, 106132761984, 105238597632, 104339381504,
  103435113600, 102525793920, 101611422464, 100691999232, 99767524224, 98837997440, 97903418880, 96963788544, 96019106432, 95069372544,
  94114586880, 93154749440, 92189860224, 91219919232, 90244926464, 89264881920, 88279785600, 87289637504, 86294437632, 85294185984,
  84288882560, 83278527360, 82263120384, 81242661632, 80217151104, 79186588800, 78150974720, 77110308864, 76064591232, 75013821824,
  73958000640, 72897127680, 71831202944, 70760226432, 69684198144, 68603118080, 67516986240, 66425802624, 65329567232, 64228280064,
  63121941120, 62010550400, 60894107904, 59772613632, 58646067584, 57514469760, 56377820160, 55236118784, 54089365632, 52937560704,
  51780704000, 50618795520, 49451835264, 48279823232, 47102759424, 45920643840, 44733476480, 43541257344, 42343986432, 41141663744,
  39934289280, 38721863040, 37504385024, 36281855232, 35054273664, 33821640320, 32583955200, 31341218304, 30093429632, 28840589184,
  27582696960, 26319752960, 25051757184, 23778709632, 22500610304, 21217459200, 19929256320, 18636001664, 17337695232, 16034337024,
  14725927040, 13412465280, 12093951744, 10770386432, 9441769344, 8108100480, 6769379840, 5425607424, 4076783232, 2722907264,
  1363979520, 0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 195320561, 389921777, 583803655, 776966202, 969409425, 1161133330, 1352137922, 1542423207, 1731989190,
  1920835876, 2108963268, 2296371369, 2483060182, 2669029708, 2854279948, 3038810902, 3222622570, 3405714949, 3588088035,
  3769741825, 3950676312, 4130891490, 4310387350, 4489163881, 4667221072, 4844558909, 5021177377, 5197076459, 5372256138,
  5546716395, 5720457211, 5893478565, 6065780437, 6237362805, 6408225647, 6578368941, 6747792665, 6916496796, 7084481312,
  7251746190, 7418291409, 7584116946, 7749222780, 7913608889, 8077275253, 8240221853, 8402448668, 8563955680, 8724742872,
  8884810226, 9044157726, 9202785358, 9360693107, 9517880960, 9674348906, 9830096934, 9985125034, 10139433198, 10293021419,
  10445889691, 10598038010, 10749466373, 10900174778, 11050163224, 11199431713, 11347980248, 11495808832, 11642917471, 11789306172,
  11934974944, 12079923797, 12224152743, 12367661795, 12510450967, 12652520276, 12793869739, 12934499376, 13074409207, 13213599254,
  13352069540, 13489820089, 13626850928, 13763162083, 13898753583, 14033625457, 14167777736, 14301210451, 14433923635, 14565917322,
  14697191546, 14827746342, 14957581747, 15086697797, 15215094530, 15342771984, 15469730197, 15595969208, 15721489057, 15846289784,
  15970371428, 16093734029, 16216377627, 16338302262, 16459507974, 16579994802, 16699762785, 16818811961, 16937142368, 17054754043,
  17171647022, 17287821341, 17403277034, 17518014133, 17632032670, 17745332676, 17857914178, 17969777203, 18080921775, 18191347917,
  18301055650, 18410044990, 18518315953, 18625868551, 18732702793, 18838818686, 18944216231, 19048895428, 19152856272, 19256098754,
  19358622860, 19460428573, 19561515870, 19661884724, 19761535101, 19860466962, 19958680263, 20056174953, 20152950973, 20249008259,
  20344346739, 20438966333, 20532866953, 20626048501, 20718510872, 20810253949, 20901277606, 20991581706, 21081166100, 21170030626,
  21258175110, 21345599363, 21432303182, 21518286345, 21603548615, 21688089771, 21771909612, 21855007952, 21937384624, 22019039475,
  22099972368, 22180183187, 22259671827, 22338438197, 22416482221, 22493803836, 22570402995, 22646279662, 22721433815, 22795865443,
  22869574549, 22942561147, 23014825261, 23086366928, 23157186194, 23227283116, 23296657761, 23365310204, 23433240530, 23500448833,
  23566935215, 23632699786, 23697742664, 23762063973, 23825663845, 23888542418, 23950699837, 24012136252, 24072851820, 24132846701,
  24192121061, 24250675070, 24308508902, 24365622736, 24422016752, 24477691141, 24532646104, 24586881845, 24640398569, 24693196481,
  24745275787, 24796636693, 24847279405, 24897204129, 24946411074, 24994900448, 25042672456, 25089727303, 25136065189, 25181686312,
  25226590866, 25270779043, 25314251031, 25357007012, 25399047164, 25440371661, 25480980671, 25520874356, 25560052872, 25598516369,
  25636264993, 25673298883, 25709618171, 25745222978, 25780113419, 25814289597, 25847751607, 25880499535, 25912533455, 25943853430,
  25974459511, 26004351738, 26033530139, 26061994728, 26089745506, 26116782461, 26143105567, 26168714782, 26193610047, 26217791289,
  26241258416, 26264011319, 26286049871, 26307373926, 26327983319, 26347877863, 26367057351, 26385521554, 26403270220, 26420303074,
  26436619816, 26452220121, 26467103636, 26481269981, 26494718749, 26507449501, 26519461769, 26530755054, 26541328821, 26551182501,
  26560315488, 26568727137, 26576416764, 26583383642, 26589626999, 26595146019, 26599939836, 26604007533, 26607348139, 26609960626,
  26611843904, 26612996820, 26613418151, 26613106602, 26612060798, 26610279279, 26607760495, 26604502794, 26600504415, 26595763477,
  26590277962, 26584045702, 26577064352, 26569331357, 26560848841, 26551618971, 26541643795, 26530925199, 26519465116, 26507265443,
  26494328758, 26480656279, 26466249833, 26451111209, 26435242159, 26418644398, 26401319603, 26383269415, 26364495436, 26344999185,
  26324782191, 26303845944, 26282191896, 26259821462, 26236736019, 26212936858, 26188425279, 26163202546, 26137269882, 26110628473,
  26083279416, 26055223819, 26026462751, 25996997242, 25966828283, 25935956823, 25904383774, 25872110006, 25839136295, 25805463431,
  25771092163, 25736023198, 25700257202, 25663794799, 25626637245, 25588786314, 25550242371, 25511005851, 25471077030, 25430456141,
  25389143489, 25347139215, 25304443414, 25261056866, 25216979567, 25172211465, 25126752461, 25080602405, 25033761100, 24986228299,
  24938003835, 24889087356, 24839478460, 24789176690, 24738181675, 24686492848, 24634109587, 24581031357, 24527257421, 24472787425,
  24417620657, 24361756195, 24305193052, 24247930179, 24189966462, 24131300881, 24071932185, 24011859055, 23951080100, 23889593856,
  23827398958, 23764493790, 23700876656, 23636545781, 23571499569, 23505736214, 23439253419, 23372049218, 23304121455, 23235467707,
  23166085768, 23095972985, 23025126999, 22953544897, 22881223951, 22808161232, 22734353675, 22659798114, 22584491223, 22508429503,
  22431609339, 22354026961, 22275678439, 22196559691, 22116666419, 22035994326, 21954538722, 21872294709, 21789257168, 21705420745,
  21620779833, 21535328563, 21449060775, 21361970007, 21274049468, 21185292100, 21095690347, 21005236235, 20913921335, 20821736719,
  20728672906, 20634719809, 20539866658, 20444101956, 20347413285, 20249787239, 20151209267, 20051663472, 19951132368, 19849596514,
  19747034066, 19643420113, 19538724959, 19433554156, 19327915628, 19221795994, 19115176271, 19008064400, 18900457501, 18792446268,
  18683856402, 18574768188, 18465178615, 18355084629, 18244483136, 18133370997, 18021745031, 17909602011, 17796932762, 17683739872,
  17570019973, 17455769647, 17340985428, 17225663795, 17109794986, 16993381574, 16876419878, 16758906172, 16640836648, 16522200984,
  16403001739, 16283234949, 16162896558, 16041982458, 15920488474, 15798410362, 15675743807, 15552477494, 15428613896, 15304148475,
  15179076613, 15053393609, 14927094681, 14800262737, 14672966154, 14545023593, 14416444667, 14287209097, 14157311383, 14026761312,
  13895537796, 13763635041, 13631142164, 13497957973, 13364076287, 13229490830, 13094195165, 12958182736, 12821446865, 12683997850,
  12545811529, 12406880780, 12267198286, 12126774603, 11985584051, 11843618839, 11700889676, 11557369624, 11413107876, 11268057573,
  11122190459, 10975497529, 10827969506, 10679596893, 10530390800, 10380320315, 10229375158, 10077544787, 9924818323, 9771207076,
  9616677033, 9461216338, 9304812802, 9147488167, 8989213282, 8829922765, 8669657165, 8508390008, 8346084180, 8182765541,
  8018373929, 7852944770, 7686403667, 7518771822, 7350020443, 7180128707, 7009080705, 6836852163, 6663417603, 6488758129,
  6312850106, 6135669034, 5957191189, 5777384261, 5596244212, 5413715712, 5229766932, 5044364314, 4857472124, 4669052167,
  4479064663, 4287466058, 4094210926, 3899249928, 3702541617, 3504014131, 3303605670, 3101249206, 2896871218, 2690391016,
  2481720174, 2270760131, 2057405327, 1841524667, 1622977187, 1401600783, 1177205871, 949569929, 718421297, 483428196,
  244170161, 0]

private def eVec130 : List Nat :=
[0, 8396794, 16768131, 25113789, 33433548, 41727190, 49994496, 58235252, 66449243, 74636257,
  82796082, 90928510, 99033332, 107110342, 115159335, 123180109, 131172462, 139136193, 147071104, 154976999,
  162853682, 170700958, 178518637, 186306527, 194064439, 201792186, 209489582, 217156442, 224792583, 232397826,
  239971989, 247514895, 255026367, 262506232, 269954316, 277370448, 284754457, 292106177, 299425440, 306712082,
  313965940, 321186852, 328374660, 335529205, 342650331, 349737883, 356791709, 363811657, 370797579, 377749327,
  384666754, 391549716, 398398072, 405211680, 411990402, 418734099, 425442637, 432115882, 438753701, 445355965,
  451922544, 458453312, 464948143, 471406915, 477829504, 484215793, 490565661, 496878993, 503155673, 509395589,
  515598629, 521764684, 527893645, 533985406, 540039863, 546056913, 552036454, 557978387, 563882614, 569749039,
  575577568, 581368107, 587120566, 592834855, 598510887, 604148575, 609747834, 615308582, 620830738, 626314222,
  631758957, 637164864, 642531871, 647859904, 653148891, 658398763, 663609450, 668780887, 673913008, 679005750,
  684059051, 689072849, 694047086, 698981706, 703876651, 708731867, 713547302, 718322905, 723058625, 727754415,
  732410227, 737026017, 741601739, 746137353, 750632817, 755088091, 759503137, 763877920, 768212404, 772506554,
  776760339, 780973728, 785146692, 789279201, 793371229, 797422752, 801433744, 805404184, 809334049, 813223320,
  817071978, 820880006, 824647388, 828374108, 832060154, 835705513, 839310175, 842874129, 846397368, 849879884,
  853321671, 856722725, 860083042, 863402621, 866681459, 869919557, 873116917, 876273541, 879389432, 882464596,
  885499039, 888492768, 891445790, 894358116, 897229757, 900060724, 902851032, 905600700, 908309746, 910978192,
  913606061, 916193378, 918740172, 921246472, 923712309, 926137716, 928522730, 930867386, 933171724, 935435784,
  937659610, 939843245, 941986735, 944090128, 946153473, 948176820, 950160223, 952103735, 954007411, 955871310,
  957695488, 959480006, 961224927, 962930311, 964596224, 966222731, 967809898, 969357795, 970866490, 972336054,
  973766559, 975158078, 976510685, 977824457, 979099469, 980335799, 981533526, 982692730, 983813492, 984895893,
  985940018, 986945950, 987913773, 988843574, 989735440, 990589459, 991405718, 992184308, 992925319, 993628843,
  994294970, 994923795, 995515411, 996069912, 996587393, 997067951, 997511681, 997918682, 998289050, 998622886,
  998920288, 999181355, 999406190, 999594892, 999747564, 999864307, 999945225, 999990422, 1000000000, 999974065,
  999912721, 999816075, 999684231, 999517296, 999315378, 999078583, 998807019, 998500794, 998160016, 997784795,
  997375240, 996931460, 996453565, 995941666, 995395873, 994816297, 994203048, 993556240, 992875983, 992162390,
  991415572, 990635642, 989822714, 988976899, 988098312, 987187066, 986243274, 985267050, 984258508, 983217762,
  982144926, 981040116, 979903445, 978735028, 977534980, 976303416, 975040451, 973746201, 972420779, 971064302,
  969676885, 968258644, 966809693, 965330149, 963820127, 962279743, 960709112, 959108349, 957477572, 955816894,
  954126433, 952406303, 950656620, 948877500, 947069169, 945231853, 943365773, 941471151, 939548207, 937597158,
  935618222, 933611611, 931577540, 929516219, 927427858, 925312665, 923170847, 921002608, 918808151, 916587678,
  914341390, 912069485, 909772159, 907449609, 905102028, 902729609, 900332544, 897911021, 895465228, 892995354,
  890501582, 887984096, 885443080, 882878713, 880291176, 877680647, 875047303, 872391319, 869712869, 867012126,
  864289262, 861544447, 858777849, 855989637, 853179976, 850349032, 847496968, 844623946, 841730128, 838815674,
  835880743, 832925492, 829950077, 826954654, 823939376, 820904396, 817849866, 814775936, 811682755, 808570472,
  805439233, 802289184, 799120470, 795933235, 792727620, 789503768, 786261818, 783001910, 779724182, 776428771,
  773115812, 769785442, 766437794, 763073001, 759691194, 756292505, 752877063, 749444998, 745996437, 742531507,
  739050334, 735553043, 732039758, 728510602, 724965697, 721405164, 717829123, 714237694, 710630996, 707009144,
  703372257, 699720450, 696053837, 692372533, 688676650, 684966300, 681241596, 677502646, 673749562, 669982451,
  666201422, 662406581, 658598035, 654775889, 650940248, 647091215, 643228894, 639353387, 635464796, 631563220,
  627648760, 623721515, 619781583, 615829063, 611864049, 607886640, 603896930, 599895013, 595880985, 591854937,
  587816962, 583767152, 579705599, 575632392, 571547621, 567451375, 563343742, 559224810, 555094666, 550953396,
  546801086, 542637820, 538463683, 534289546, 530115409, 525941272, 521767135, 517592998, 513418861, 509244724,
  505070587, 500896450, 496722313, 492548176, 488374039, 484199902, 480025765, 475851628, 471677491, 467503354,
  463329217, 459155080, 454980943, 450806806, 446632669, 442458532, 438284395, 434110258, 429936121, 425761984,
  421587847, 417413710, 413239573, 409065436, 404891299, 400717162, 396543025, 392368888, 388194751, 384020614,
  379846477, 375672340, 371498203, 367324066, 363149929, 358975792, 354801655, 350627518, 346453381, 342279244,
  338105107, 333930970, 329756833, 325582696, 321408559, 317234422, 313060285, 308886148, 304712011, 300537874,
  296363737, 292189600, 288015463, 283841326, 279667189, 275493052, 271318915, 267144778, 262970641, 258796504,
  254622367, 250448230, 246274093, 242099956, 237925819, 233751682, 229577545, 225403408, 221229271, 217055134,
  212880997, 208706860, 204532723, 200358586, 196184449, 192010312, 187836175, 183662038, 179487901, 175313764,
  171139627, 166965490, 162791353, 158617216, 154443079, 150268942, 146094805, 141920668, 137746531, 133572394,
  129398257, 125224120, 121049983, 116875846, 112701709, 108527572, 104353435, 100179298, 96005161, 91831024,
  87656887, 83482750, 79308613, 75134476, 70960339, 66786202, 62612065, 58437928, 54263791, 50089654,
  45915517, 41741380, 37567242, 33393104, 29218966, 25044828, 20870690, 16696552, 12522414, 8348276,
  4174138, 0]

private def u130 : List Nat :=
[0, 195320562, 389921778, 583803656, 776966203, 969409427, 1161133332, 1352137924, 1542423209, 1731989192,
  1920835878, 2108963271, 2296371372, 2483060185, 2669029711, 2854279951, 3038810906, 3222622574, 3405714953, 3588088039,
  3769741829, 3950676317, 4130891495, 4310387355, 4489163886, 4667221077, 4844558915, 5021177383, 5197076465, 5372256144,
  5546716401, 5720457217, 5893478572, 6065780444, 6237362812, 6408225654, 6578368948, 6747792673, 6916496804, 7084481320,
  7251746198, 7418291417, 7584116954, 7749222789, 7913608898, 8077275262, 8240221862, 8402448677, 8563955689, 8724742882,
  8884810236, 9044157736, 9202785368, 9360693117, 9517880970, 9674348917, 9830096945, 9985125045, 10139433209, 10293021430,
  10445889702, 10598038022, 10749466385, 10900174790, 11050163236, 11199431725, 11347980260, 11495808844, 11642917484, 11789306185,
  11934974957, 12079923810, 12224152756, 12367661808, 12510450980, 12652520290, 12793869753, 12934499390, 13074409221, 13213599268,
  13352069554, 13489820103, 13626850943, 13763162098, 13898753598, 14033625472, 14167777751, 14301210466, 14433923650, 14565917338,
  14697191562, 14827746358, 14957581763, 15086697813, 15215094546, 15342772000, 15469730213, 15595969225, 15721489074, 15846289801,
  15970371445, 16093734046, 16216377644, 16338302279, 16459507991, 16579994820, 16699762803, 16818811979, 16937142386, 17054754061,
  17171647040, 17287821359, 17403277052, 17518014151, 17632032689, 17745332695, 17857914197, 17969777222, 18080921794, 18191347936,
  18301055669, 18410045009, 18518315972, 18625868570, 18732702813, 18838818706, 18944216251, 19048895448, 19152856292, 19256098774,
  19358622880, 19460428593, 19561515890, 19661884744, 19761535121, 19860466983, 19958680284, 20056174974, 20152950994, 20249008280,
  20344346760, 20438966354, 20532866974, 20626048522, 20718510893, 20810253970, 20901277627, 20991581728, 21081166122, 21170030648,
  21258175132, 21345599385, 21432303204, 21518286367, 21603548637, 21688089793, 21771909634, 21855007974, 21937384646, 22019039497,
  22099972390, 22180183209, 22259671850, 22338438220, 22416482244, 22493803859, 22570403018, 22646279685, 22721433838, 22795865466,
  22869574572, 22942561170, 23014825284, 23086366951, 23157186217, 23227283139, 23296657784, 23365310227, 23433240553, 23500448856,
  23566935238, 23632699810, 23697742688, 23762063997, 23825663869, 23888542442, 23950699861, 24012136276, 24072851844, 24132846725,
  24192121085, 24250675094, 24308508926, 24365622760, 24422016776, 24477691165, 24532646128, 24586881869, 24640398593, 24693196505,
  24745275811, 24796636717, 24847279429, 24897204153, 24946411098, 24994900472, 25042672480, 25089727327, 25136065213, 25181686336,
  25226590890, 25270779067, 25314251055, 25357007036, 25399047188, 25440371685, 25480980695, 25520874380, 25560052896, 25598516393,
  25636265017, 25673298907, 25709618195, 25745223002, 25780113443, 25814289621, 25847751631, 25880499559, 25912533479, 25943853454,
  25974459535, 26004351762, 26033530163, 26061994752, 26089745530, 26116782485, 26143105591, 26168714806, 26193610071, 26217791313,
  26241258440, 26264011343, 26286049895, 26307373950, 26327983343, 26347877887, 26367057375, 26385521578, 26403270244, 26420303098,
  26436619840, 26452220145, 26467103660, 26481270005, 26494718773, 26507449525, 26519461793, 26530755078, 26541328845, 26551182525,
  26560315512, 26568727161, 26576416788, 26583383666, 26589627023, 26595146043, 26599939860, 26604007557, 26607348163, 26609960650,
  26611843928, 26612996844, 26613418175, 26613106626, 26612060822, 26610279303, 26607760519, 26604502818, 26600504438, 26595763500,
  26590277985, 26584045725, 26577064375, 26569331380, 26560848864, 26551618994, 26541643818, 26530925222, 26519465139, 26507265466,
  26494328781, 26480656302, 26466249856, 26451111232, 26435242182, 26418644421, 26401319626, 26383269438, 26364495459, 26344999207,
  26324782213, 26303845966, 26282191918, 26259821484, 26236736041, 26212936880, 26188425301, 26163202568, 26137269904, 26110628495,
  26083279438, 26055223841, 26026462773, 25996997264, 25966828305, 25935956845, 25904383796, 25872110027, 25839136316, 25805463452,
  25771092184, 25736023219, 25700257223, 25663794820, 25626637266, 25588786335, 25550242392, 25511005872, 25471077051, 25430456162,
  25389143510, 25347139235, 25304443434, 25261056886, 25216979587, 25172211485, 25126752481, 25080602425, 25033761120, 24986228319,
  24938003855, 24889087376, 24839478480, 24789176710, 24738181695, 24686492867, 24634109606, 24581031376, 24527257440, 24472787444,
  24417620676, 24361756214, 24305193071, 24247930198, 24189966481, 24131300900, 24071932204, 24011859073, 23951080118, 23889593874,
  23827398976, 23764493808, 23700876674, 23636545799, 23571499587, 23505736232, 23439253437, 23372049236, 23304121473, 23235467724,
  23166085785, 23095973002, 23025127016, 22953544914, 22881223968, 22808161249, 22734353692, 22659798131, 22584491240, 22508429520,
  22431609355, 22354026977, 22275678455, 22196559707, 22116666435, 22035994342, 21954538738, 21872294725, 21789257184, 21705420761,
  21620779849, 21535328578, 21449060790, 21361970022, 21274049483, 21185292115, 21095690362, 21005236250, 20913921350, 20821736734,
  20728672921, 20634719824, 20539866672, 20444101970, 20347413299, 20249787253, 20151209281, 20051663486, 19951132382, 19849596528,
  19747034080, 19643420127, 19538724972, 19433554169, 19327915641, 19221796007, 19115176284, 19008064413, 18900457514, 18792446281,
  18683856415, 18574768201, 18465178627, 18355084641, 18244483148, 18133371009, 18021745043, 17909602023, 17796932774, 17683739884,
  17570019985, 17455769659, 17340985439, 17225663806, 17109794997, 16993381585, 16876419889, 16758906183, 16640836659, 16522200995,
  16403001750, 16283234960, 16162896568, 16041982468, 15920488484, 15798410372, 15675743817, 15552477504, 15428613906, 15304148485,
  15179076623, 15053393619, 14927094690, 14800262746, 14672966163, 14545023602, 14416444676, 14287209106, 14157311392, 14026761321,
  13895537805, 13763635050, 13631142172, 13497957981, 13364076295, 13229490838, 13094195173, 12958182744, 12821446873, 12683997858,
  12545811537, 12406880788, 12267198293, 12126774610, 11985584058, 11843618846, 11700889683, 11557369631, 11413107883, 11268057580,
  11122190466, 10975497536, 10827969512, 10679596899, 10530390806, 10380320321, 10229375164, 10077544793, 9924818329, 9771207082,
  9616677039, 9461216344, 9304812807, 9147488172, 8989213287, 8829922770, 8669657170, 8508390013, 8346084185, 8182765546,
  8018373934, 7852944775, 7686403671, 7518771826, 7350020447, 7180128711, 7009080709, 6836852167, 6663417607, 6488758133,
  6312850110, 6135669038, 5957191192, 5777384264, 5596244215, 5413715715, 5229766935, 5044364317, 4857472127, 4669052170,
  4479064666, 4287466061, 4094210928, 3899249930, 3702541619, 3504014133, 3303605672, 3101249208, 2896871220, 2690391018,
  2481720176, 2270760133, 2057405328, 1841524668, 1622977188, 1401600784, 1177205872, 949569930, 718421298, 483428197,
  244170162, 0]

private def c169_out : List Nat :=
[0, 167303910, 333993887, 500069844, 665531693, 830379346, 994612712, 1158231699, 1321236213, 1483626160,
  1645401442, 1806561960, 1967107613, 2127038298, 2286353909, 2445054338, 2603139474, 2760609204, 2917463412, 3073701978,
  3229324779, 3384331689, 3538722579, 3692497315, 3845655759, 3998197769, 4150123200, 4301431900, 4452123713, 4602198478,
  4751656028, 4900496189, 5048718783, 5196323624, 5343310518, 5489679264, 5635429654, 5780561468, 5925074499, 6068968552,
  6212243445, 6354899006, 6496935073, 6638351493, 6779148123, 6919324829, 7058881486, 7197817978, 7336134198, 7473830046,
  7610905432, 7747360273, 7883194496, 8018408034, 8153000828, 8286972826, 8420323985, 8553054267, 8685163643, 8816652090,
  8947519591, 9077766137, 9207391726, 9336396362, 9464780055, 9592542821, 9719684682, 9846205666, 9972105805, 10097385137,
  10222043705, 10346081557, 10469498747, 10592295332, 10714471374, 10836026940, 10956962101, 11077276932, 11196971512, 11316045925,
  11434500258, 11552334602, 11669549049, 11786143700, 11902118654, 12017474015, 12132209890, 12246326387, 12359823617, 12472701695,
  12584960736, 12696600860, 12807622187, 12918024839, 13027808940, 13136974615, 13245521992, 13353451199, 13460762365, 13567455621,
  13673531098, 13778988928, 13883829244, 13988052178, 14091657864, 14194646435, 14297018024, 14398772764, 14499910788, 14600432228,
  14700337217, 14799625885, 14898298362, 14996354777, 15093795258, 15190619931, 15286828920, 15382422352, 15477400357, 15571763063,
  15665510594, 15758643073, 15851160618, 15943063347, 16034351371, 16125024801, 16215083745, 16304528308, 16393358590, 16481574688,
  16569176694, 16656164695, 16742538773, 16828299005, 16913445465, 16997978219, 17081897329, 17165202851, 17247894835, 17329973325,
  17411438359, 17492289968, 17572528179, 17652153012, 17731164480, 17809562588, 17887347333, 17964518704, 18041076682, 18117021241,
  18192352344, 18267069946, 18341173993, 18414664422, 18487541159, 18559804121, 18631453214, 18702488333, 18772909365, 18842716182,
  18911908646, 18980486607, 19048449901, 19115798353, 19182531774, 19248649961, 19314152697, 19379039752, 19443310879, 19506965816,
  19570004286, 19632425995, 19694230632, 19755417868, 19815987355, 19875938728, 19935271601, 19993985569, 20052080205, 20109555060,
  20166409664, 20222643523, 20278256117, 20333246901, 20387615303, 20441360724, 20494482535, 20546980076, 20598852657, 20650099553,
  20700720003, 20750713210, 20800078337, 20848814504, 20896920788, 20944396219, 20991239775, 21037450380, 21083026900, 21127968138,
  21172272825, 21215939617, 21258967085, 21301353704, 21343097839, 21384197722, 21424654860, 21464471105, 21503648460, 21542188357,
  21580092209, 21617361384, 21653997258, 21690001185, 21725374502, 21760118527, 21794234532, 21827723796, 21860587579, 21892827121,
  21924443645, 21955438326, 21985812293, 22015566711, 22044702780, 22073221570, 22101124106, 22128411502, 22155084828, 22181145160,
  22206593697, 22231431419, 22255659258, 22279278156, 22302289092, 22324692968, 22346490665, 22367683046, 22388270954, 22408255210,
  22427636648, 22446416080, 22464594268, 22482171954, 22499149891, 22515528811, 22531309489, 22546492616, 22561078767, 22575068560,
  22588462592, 22601261994, 22613466859, 22625077754, 22636095224, 22646519795, 22656351969, 22665592228, 22674241032, 22682298819,
  22689765969, 22696642878, 22702929917, 22708627435, 22713735759, 22718255194, 22722185983, 22725528385, 22728282635, 22730448945,
  22732027502, 22733018431, 22733421872, 22733237941, 22732466729, 22731108301, 22729162698, 22726629936, 22723510004, 22719802825,
  22715508337, 22710626452, 22705157054, 22699100000, 22692455121, 22685222737, 22677403573, 22668997276, 22660003551, 22650421986,
  22640252138, 22629493625, 22618145942, 22606208554, 22593681454, 22580564038, 22566855669, 22552555675, 22537663352, 22522177960,
  22506098724, 22489424935, 22472155745, 22454290268, 22435827580, 22416766826, 22397107004, 22376847070, 22355986052, 22334522822,
  22312456551, 22289786137, 22266510318, 22242627785, 22218137183, 22193037108, 22167326230, 22141003044, 22114065993, 22086513467,
  22058343800, 22029555405, 22000146500, 21970115246, 21939459741, 21908178223, 21876268769, 21843729079, 21810557107, 21776750662,
  21742307347, 21707224932, 21671500843, 21635132731, 21598117822, 21560453481, 21522136921, 21483165246, 21443535484, 21403244536,
  21362289171, 21320666065, 21278371772, 21235402724, 21191755231, 21147425435, 21102409475, 21056703187, 21010302241, 20963202135,
  20915398182, 20866885495, 20817658981, 20767713319, 20717042949, 20665642052, 20613504597, 20560624164, 20506994003, 20452607006,
  20397455673, 20341532067, 20284827774, 20227333845, 20169040757, 20109938264, 20050015344, 19989260076, 19927659482, 19865199335,
  19801863872, 19737635440, 19672493959, 19606415258, 19539947016, 19473149072, 19406048672, 19338551394, 19270655436, 19202354710,
  19133651640, 19064544367, 18995031010, 18925109670, 18854774038, 18784026566, 18712865294, 18641288239, 18569293400, 18496874232,
  18424024104, 18350750060, 18277059226, 18202930990, 18128358495, 18053358287, 17977923475, 17902056597, 17825779344, 17749055940,
  17671879241, 17594251739, 17516180861, 17437654402, 17358669932, 17279224983, 17199317077, 17118943694, 17038107388, 16956805611,
  16875030609, 16792779726, 16710055550, 16626855392, 16543187173, 16459037510, 16374387417, 16289244832, 16203606872, 16117564229,
  16030942600, 15943822269, 15856200220, 15768073397, 15679438703, 15590292996, 15500633091, 15410455759, 15319751821, 15228523862,
  15136768509, 15044482343, 14951661892, 14858303633, 14764397801, 14669946964, 14574947437, 14479395491, 14383287314, 14286612579,
  14189373842, 14091567135, 13993188397, 13894233516, 13794698312, 13694578538, 13593869873, 13492560997, 13390654380, 13288145478,
  13185029667, 13081302242, 12976958416, 12872081090, 12766738637, 12660749712, 12554123923, 12446840984, 12338895389, 12230296919,
  12121024480, 12011072272, 11900529405, 11789294680, 11677361909, 11564724809, 11451376935, 11337311724, 11222522490, 11107019524,
  10990778654, 10873792751, 10756054490, 10637574417, 10518326843, 10398303968, 10277516490, 10155937462, 10033616067, 9910505434,
  9786577298, 9661822641, 9536232174, 9409796389, 9282526383, 9154391231, 9025380640, 8895484054, 8764690578, 8633011509,
  8500412817, 8366882630, 8232408743, 8097012880, 7960665872, 7823302318, 7684962746, 7545620663, 7405238932, 7263843390,
  7121373852, 6977865718, 6833244567, 6687531571, 6540697911, 6392722732, 6243590093, 6093275686, 5941753998, 5789006093,
  5635008296, 5479736064, 5323165627, 5165264624, 5006028966, 4845403265, 4683355631, 4519852440, 4354857886, 4188333697,
  4020240008, 3850533171, 3679167658, 3506094017, 3331270677, 3154625633, 2976096928, 2795617356, 2613113189, 2428503503,
  2241699596, 2052602581, 1861106507, 1667079803, 1470380906, 1270846946, 1068287315, 862478059, 653145370, 439953887,
  222475982, 0]

private def c171_out : List Nat :=
[0, 164097819, 327594757, 490490761, 652785775, 814479742, 975572601, 1136064290, 1295954745, 1455243898,
  1613931679, 1772018015, 1929502830, 2086386045, 2242667578, 2398347342, 2553425249, 2707901205, 2861775113, 3015046872,
  3167716376, 3319783515, 3471248174, 3622110233, 3772369566, 3922026042, 4071079524, 4219529869, 4367376928, 4514620543,
  4661260550, 4807296777, 4952729042, 5097557156, 5241780938, 5385400219, 5528414842, 5670824660, 5812629533, 5953829330,
  6094423930, 6234413219, 6373797090, 6512575447, 6650748199, 6788315263, 6925276565, 7061632037, 7197381620, 7332525259,
  7467062908, 7600994527, 7734320083, 7867039549, 7999152904, 8130660133, 8261561228, 8391856186, 8521545011, 8650627713,
  8779104306, 8906974811, 9034239252, 9160897659, 9286950067, 9412396515, 9537237047, 9661471711, 9785100560, 9908123649,
  10030541039, 10152352795, 10273558984, 10394159678, 10514154952, 10633544885, 10752329558, 10870509056, 10988083466, 11105052880,
  11221417392, 11337177097, 11452332092, 11566882478, 11680828357, 11794169832, 11906907010, 12019039999, 12130568908, 12241493847,
  12351814928, 12461532265, 12570645972, 12679156163, 12787062955, 12894366464, 13001066806, 13107164099, 13212658460, 13317550007,
  13421838857, 13525525127, 13628608933, 13731090393, 13832969621, 13934246733, 14034921843, 14134995064, 14234466507, 14333336283,
  14431604500, 14529271266, 14626336686, 14722800867, 14818663918, 14913925947, 15008587059, 15102647355, 15196106933, 15288965889,
  15381224314, 15472882296, 15563939923, 15654397277, 15744254438, 15833511479, 15922168470, 16010225476, 16097682557, 16184539768,
  16270797159, 16356454774, 16441512651, 16525970824, 16609829320, 16693088160, 16775747359, 16857806925, 16939266861, 17020127164,
  17100387823, 17180048820, 17259110128, 17337571714, 17415433535, 17492695541, 17569357672, 17645419860, 17720882028, 17795744088,
  17870005944, 17943667489, 18016728606, 18089189168, 18161049038, 18232308065, 18302966089, 18373022936, 18442478420, 18511332344,
  18579584496, 18647234652, 18714282572, 18780728004, 18846570679, 18911810315, 18976446613, 19040479258, 19103907918, 19166732243,
  19228951866, 19290566401, 19351575443, 19411978566, 19471775325, 19530965253, 19589547861, 19647522637, 19704889043, 19761646517,
  19817794471, 19873332289, 19928259327, 19982574909, 20036278331, 20089368853, 20141845702, 20193708068, 20244955102, 20295585913,
  20345599568, 20394995086, 20443771438, 20491927541, 20539462255, 20586374377, 20632662635, 20678325683, 20723362092, 20767770339,
  20811548793, 20854695693, 20897212474, 20939100554, 20980361331, 21020996545, 21061008086, 21100397281, 21139165437, 21177313819,
  21214843698, 21251756328, 21288052944, 21323734762, 21358802955, 21393258702, 21427103166, 21460337490, 21492962798, 21524980171,
  21556390643, 21587195285, 21617395202, 21646991373, 21675984730, 21704376297, 21732167052, 21759357982, 21785950195, 21811944583,
  21837341991, 21862143274, 21886349325, 21909960961, 21932978980, 21955404160, 21977237261, 21998479023, 22019130197, 22039191514,
  22058663657, 22077547289, 22095843083, 22113551693, 22130673816, 22147210066, 22163160943, 22178526990, 22193308730, 22207507213,
  22221122465, 22234154980, 22246605231, 22258473672, 22269760735, 22280466832, 22290592353, 22300137668, 22309103089, 22317488944,
  22325295538, 22332523154, 22339172053, 22345242475, 22350734600, 22355648623, 22359984716, 22363743029, 22366923687, 22369526755,
  22371552313, 22373000416, 22373871096, 22374164361, 22373880193, 22373018551, 22371579368, 22369562512, 22366967865, 22363795284,
  22360044599, 22355715615, 22350808109, 22345322344, 22339258981, 22332617618, 22325397910, 22317599397, 22309221589, 22300264055,
  22290726244, 22280607574, 22269907988, 22258626837, 22246763439, 22234317081, 22221287016, 22207672462, 22193472603, 22178686688,
  22163313829, 22147353101, 22130803543, 22113664260, 22095934212, 22077612320, 22058697574, 22039188812, 22019085166, 21998385500,
  21977088519, 21955192882, 21932697202, 21909600045, 21885900050, 21861595683, 21836685359, 21811167440, 21785040234, 21758302125,
  21730951308, 21702985919, 21674404033, 21645203864, 21615383465, 21584940519, 21553872958, 21522178573, 21489854949, 21456899837,
  21423310650, 21389085022, 21354220166, 21318713435, 21282562029, 21245763043, 21208313494, 21170210277, 21131450154, 21092029795,
  21051945753, 21011194455, 20969772212, 20927675167, 20884899460, 20841440932, 20797295260, 20752457951, 20706924328, 20660689517,
  20613748441, 20566095797, 20517726045, 20468633391, 20418811829, 20368254969, 20316956096, 20264908140, 20212103642, 20158534713,
  20104192992, 20049069588, 19993155043, 19936439184, 19878911071, 19820558874, 19761369719, 19701329496, 19640422577, 19578631465,
  19515936264, 19452313032, 19388303731, 19323906629, 19259119986, 19194003641, 19128584840, 19062769161, 18996554802, 18929935675,
  18862914204, 18795488530, 18727656772, 18659417031, 18590762998, 18521697125, 18452217452, 18382321996, 18312008756, 18241271187,
  18170102658, 18098510213, 18026500978, 17954054341, 17881163445, 17807844836, 17734091623, 17659906344, 17585310690, 17510268885,
  17434773785, 17358827882, 17282438603, 17205593743, 17128290872, 17050527522, 16972301215, 16893609431, 16814454724, 16734834546,
  16654741143, 16574171859, 16493129282, 16411610723, 16329624103, 16247156039, 16164187545, 16080726559, 15996770198, 15912409154,
  15827469124, 15742030392, 15656089942, 15569644718, 15482691623, 15395227515, 15307249209, 15218753476, 15129731137, 15040184777,
  14950111023, 14859506456, 14768367604, 14676690944, 14584466711, 14491697473, 14398379545, 14304509198, 14210082620, 14115089484,
  14019532346, 13923407238, 13826710099, 13729436817, 13631583212, 13533145037, 13434117971, 13334490694, 13234265676, 13133438372,
  13032004160, 12929958334, 12827296107, 12724100380, 12620439526, 12516132200, 12411188010, 12305586670, 12199322674, 12092405803,
  11984814963, 11876544354, 11767683086, 11658129960, 11547878788, 11436923287, 11325257012, 11212873400, 11099765765, 10985944398,
  10871385127, 10756080823, 10640024161, 10523225687, 10405659712, 10287318436, 10168212557, 10048315128, 9927675332, 9806246298,
  9683999761, 9560926703, 9437017835, 9312263649, 9186675242, 9060221689, 8932892696, 8804677709, 8675565832, 8545568362,
  8414651269, 8282802681, 8150010393, 8016296129, 7881630720, 7745948765, 7609290792, 7471630308, 7332930176, 7193216233,
  7052428294, 6910601759, 6767662207, 6623630810, 6478478749, 6332185169, 6184734129, 6036101321, 5886261232, 5735194926,
  5582878728, 5429288095, 5274399257, 5118179853, 4960625794, 4801681692, 4641315657, 4479494065, 4316181110, 4151338520,
  3984926430, 3816901192, 3647217278, 3475825236, 3302683494, 3127720049, 2950872943, 2772074970, 2591252402, 2408324315,
  2223202007, 2035786591, 1845972116, 1653627011, 1458609713, 1260757352, 1059879320, 855751663, 648100573, 436590689,
  220794383, 0]

private def c172_m0 : List Nat :=
[0, 161394475, 322198080, 482410790, 642032579, 801063416, 959503267, 1117352096, 1274609862, 1431276521,
  1587352026, 1742836325, 1897729363, 2052031080, 2205741411, 2358860288, 2511387637, 2663323379, 2814667430, 2965419701,
  3115580096, 3265148513, 3414124844, 3562508975, 3710300783, 3857500139, 4004106904, 4150120932, 4295542067, 4440370162,
  4584605079, 4728246688, 4871294867, 5013749505, 5155610502, 5296877766, 5437551212, 5577630763, 5717116349, 5856007908,
  5994305384, 6132008728, 6269117899, 6405632861, 6541553586, 6676880051, 6811612240, 6945750142, 7079293753, 7212243074,
  7344598113, 7476358881, 7607525396, 7738097681, 7868075764, 7997459678, 8126249461, 8254445157, 8382046814, 8509054483,
  8635468221, 8761288089, 8886514151, 9011146475, 9135185133, 9258630200, 9381481755, 9503739880, 9625404660, 9746476184,
  9866954543, 9986839831, 10106132146, 10224831588, 10342938259, 10460452262, 10577373705, 10693702698, 10809439352, 10924583780,
  11039136095, 11153096414, 11266464854, 11379241533, 11491426572, 11603020091, 11714022213, 11824433060, 11934252755, 12043481423,
  12152119188, 12260166175, 12367622509, 12474488315, 12580763718, 12686448842, 12791543812, 12896048753, 12999963787, 13103289037,
  13206024624, 13308170670, 13409727294, 13510694615, 13611072750, 13710861814, 13810061922, 13908673185, 14006695713, 14104129614,
  14200974995, 14297231961, 14392900623, 14487981086, 14582473454, 14676377826, 14769694299, 14862422965, 14954563914, 15046117230,
  15137082996, 15227461292, 15317252192, 15406455766, 15495072078, 15583101188, 15670543150, 15757398013, 15843665821, 15929346612,
  16014440417, 16098947263, 16182867169, 16266200148, 16348946208, 16431105348, 16512677563, 16593662841, 16674061163, 16753872500,
  16833096817, 16911734070, 16989784208, 17067247169, 17144122884, 17220411274, 17296112251, 17371225717, 17445751564, 17519689674,
  17593039919, 17665802160, 17737976248, 17809562021, 17880559306, 17950967917, 18020787657, 18090018315, 18158659667, 18226711476,
  18294173490, 18361045444, 18427327057, 18493018032, 18558118058, 18622626807, 18686543934, 18749869076, 18812601852, 18874741863,
  18936288691, 18997241897, 19057601022, 19117365586, 19176535087, 19235108999, 19293086772, 19350467831, 19407251574, 19463437373,
  19519024571, 19574012480, 19628400382, 19682187526, 19735373127, 19787956362, 19839936370, 19891312250, 19942083057, 19992247800,
  20041805439, 20090754881, 20139094976, 20186824511, 20233942207, 20280446711, 20326336585, 20371610300, 20416266220, 20460302580,
  20503720747, 20546522071, 20588707883, 20630279498, 20671238569, 20711586899, 20751325732, 20790456293, 20828979765, 20866897339,
  20904210187, 20940919465, 20977026309, 21012531813, 21047437079, 21081743191, 21115451215, 21148562200, 21181077149, 21212997022,
  21244322815, 21275055558, 21305196156, 21334745469, 21363704448, 21392073998, 21419855034, 21447048592, 21473655493, 21499676513,
  21525112437, 21549964090, 21574232219, 21597917554, 21621020806, 21643542668, 21665483814, 21686844928, 21707626677, 21727829678,
  21747454528, 21766501838, 21784972198, 21802866241, 21820184518, 21836927468, 21853095572, 21868689292, 21883709615, 21898156508,
  21912030406, 21925331723, 21938060853, 21950218171, 21961804029, 21972818761, 21983262679, 21993136040, 22002439115, 22011172152,
  22019335380, 22026929006, 22033953214, 22040408132, 22046293900, 22051610638, 22056358442, 22060537386, 22064147483, 22067188761,
  22069661226, 22071564858, 22072899616, 22073665432, 22073862216, 22073489852, 22072548160, 22071036974, 22068956104, 22066305334,
  22063084421, 22059293096, 22054931573, 22050000464, 22044499321, 22038427756, 22031785265, 22024571314, 22016785430, 22008427020,
  21999495460, 21989990649, 21979911896, 21969258481, 21958029649, 21946224614, 21933842555, 21920882617, 21907344011, 21893225810,
  21878527053, 21863246741, 21847383942, 21830937581, 21813906543, 21796289782, 21778086101, 21759294596, 21739914096, 21719943273,
  21699380754, 21678225119, 21656474902, 21634128710, 21611184978, 21587642090, 21563498378, 21538752121, 21513401674, 21487445202,
  21460880814, 21433706557, 21405920616, 21377521018, 21348505421, 21318871731, 21288617713, 21257740930, 21226239108, 21194109637,
  21161350127, 21127957771, 21093929900, 21059263693, 21023956225, 20988004494, 20951405376, 20914155615, 20876251865, 20837690662,
  20798468418, 20758581429, 20718025824, 20676797731, 20634892977, 20592307230, 20549035987, 20505074562, 20460418075, 20415061441,
  20368999353, 20322226268, 20274736390, 20226523713, 20177581848, 20127904083, 20077483354, 20026312210, 19974382773, 19921686694,
  19868215098, 19813958546, 19758906888, 19703049212, 19646373721, 19588867578, 19530516719, 19471305571, 19411216700, 19350230289,
  19288322497, 19226030340, 19163352113, 19100286085, 19036830516, 18973045245, 18908957518, 18844472914, 18779589630, 18714301577,
  18648611180, 18582516580, 18516015897, 18449107230, 18381784272, 18314049474, 18245900875, 18177336494, 18108354329, 18038947834,
  17969110380, 17898849010, 17828170849, 17757055287, 17685495465, 17613507931, 17541085792, 17468231588, 17394967009, 17321256279,
  17247092253, 17172477424, 17097419219, 17021905434, 16945933638, 16869501362, 16792606129, 16715245419, 16637421787, 16559132684,
  16480370356, 16401132147, 16321420645, 16241233161, 16160577615, 16079440626, 15997803206, 15915673295, 15833048009, 15750018040,
  15666409085, 15582301427, 15497692052, 15412577903, 15326955883, 15240822850, 15154175619, 15067010960, 14979319696, 14891104410,
  14802361731, 14713088238, 14623280461, 14532934876, 14442041718, 14350603555, 14258616702, 14166077430, 14072981927, 13979319866,
  13885093803, 13790299769, 13694933705, 13598991498, 13502468968, 13405361867, 13307665875, 13209369673, 13110475729, 13010979500,
  12910876362, 12810161610, 12708830457, 12606965805, 12504636025, 12401659774, 12298046658, 12193776393, 12088843472, 11983257676,
  11876997911, 11770058377, 11662528184, 11554306132, 11445386035, 11335761608, 11225426407, 11114373869, 11002597309, 10890107016,
  10776878820, 10662905591, 10548180004, 10432712605, 10316477704, 10199467502, 10081692698, 9963126344, 9843817622, 9723719663,
  9602804200, 9481062217, 9358484424, 9235061312, 9110803979, 8985681501, 8859683583, 8732799670, 8605018868, 8476352473,
  8346766455, 8216248942, 8084787729, 7952404540, 7819070206, 7684719326, 7549392428, 7413063018, 7275693961, 7137311092,
  6997854228, 6857358768, 6715750290, 6573049968, 6429228981, 6284266476, 6138146511, 5990844778, 5842335763, 5692600532,
  5541615409, 5389355851, 5235798087, 5080909758, 4924686774, 4767073747, 4608038787, 4447548270, 4285566390, 4122054875,
  3956973860, 3790279697, 3621926858, 3451865891, 3280055224, 3106422854, 2930906823, 2753439924, 2573948431, 2392351418,
  2208560184, 2022475843, 1833992443, 1642978412, 1449292189, 1252770903, 1053223946, 850427364, 644107348, 433928539,
  219463308, 0]

private def c172_out : List Nat :=
[0, 161392198, 322193535, 482403987, 642023526, 801052123, 959489744, 1117336352, 1274591906, 1431256363,
  1587329676, 1742811793, 1897702658, 2052002212, 2205710390, 2358827124, 2511352340, 2663285959, 2814627897, 2965378064,
  3115536365, 3265102699, 3414076957, 3562459025, 3710248780, 3857446093, 4004050826, 4150062833, 4295481957, 4440308052,
  4584540979, 4728180608, 4871226817, 5013679496, 5155538545, 5296803871, 5437475390, 5577553025, 5717036705, 5855926369,
  5994221961, 6131923432, 6269030740, 6405543850, 6541462734, 6676787369, 6811517738, 6945653832, 7079195646, 7212143181,
  7344496444, 7476255448, 7607420210, 7737990753, 7867967105, 7997349298, 8126137372, 8254331370, 8381931340, 8508937334,
  8635349408, 8761167623, 8886392043, 9011022736, 9135059774, 9258503232, 9381353190, 9503609729, 9625272935, 9746342896,
  9866819703, 9986703451, 10105994237, 10224692161, 10342797325, 10460309833, 10577229791, 10693557311, 10809292504, 10924435482,
  11038986359, 11152945250, 11266312274, 11379087549, 11491271194, 11602863331, 11713864082, 11824273570, 11934091918, 12043319250,
  12151955690, 12260001363, 12367456395, 12474320910, 12580595033, 12686278889, 12791372603, 12895876298, 12999790098, 13103114125,
  13205848501, 13307993347, 13409548783, 13510514927, 13610891896, 13710679806, 13809878771, 13908488902, 14006510310, 14103943103,
  14200787386, 14297043266, 14392710853, 14487790253, 14582281569, 14676184900, 14769500343, 14862227991, 14954367933, 15045920253,
  15136885035, 15227262358, 15317052296, 15406254919, 15494870291, 15582898472, 15670339517, 15757193474, 15843460387, 15929140294,
  16014233227, 16098739211, 16182658267, 16265990407, 16348735639, 16430893962, 16512465371, 16593449854, 16673847392, 16753657957,
  16832881513, 16911518016, 16989567414, 17067029647, 17143904645, 17220192329, 17295892610, 17371005391, 17445530564, 17519468011,
  17592817604, 17665579203, 17737752660, 17809337813, 17880334489, 17950742502, 18020561654, 18089791735, 18158432521, 18226483775,
  18293945245, 18360816665, 18427097754, 18492788217, 18557887741, 18622395999, 18686312645, 18749637317, 18812369634, 18874509196,
  18936055585, 18997008363, 19057367071, 19117131228, 19176300333, 19234873859, 19292851256, 19350231950, 19407015339, 19463200794,
  19518787657, 19573775242, 19628162831, 19681949672, 19735134980, 19787717932, 19839697668, 19891073286, 19941843841, 19992008342,
  20041565749, 20090514969, 20138854852, 20186584185, 20233701689, 20280206011, 20326095713, 20371369266, 20416025034, 20460061252,
  20503479287, 20546280488, 20588466188, 20630037700, 20670996677, 20711344923, 20751083681, 20790214177, 20828737594, 20866655122,
  20903967934, 20940677184, 20976784010, 21012289505, 21047194771, 21081500892, 21115208934, 21148319946, 21180834931, 21212754849,
  21244080695, 21274813500, 21304954169, 21334503561, 21363462627, 21391832273, 21419613414, 21446807085, 21473414108, 21499435258,
  21524871321, 21549723120, 21573991404, 21597676902, 21620780325, 21643302366, 21665243699, 21686605008, 21707386960, 21727590171,
  21747215240, 21766262776, 21784733370, 21802627654, 21819946180, 21836689386, 21852857754, 21868451746, 21883472348, 21897919528,
  21911793720, 21925095338, 21937824777, 21949982411, 21961568593, 21972583655, 21983027910, 21992901616, 22002205042, 22010938438,
  22019102032, 22026696030, 22033720617, 22040175921, 22046062082, 22051379219, 22056127429, 22060306785, 22063917301, 22066959005,
  22069431902, 22071335974, 22072671177, 22073437445, 22073634687, 22073262788, 22072321567, 22070810859, 22068730473, 22066080193,
  22062859776, 22059068953, 22054707939, 22049777344, 22044276722, 22038205683, 22031563724, 22024350311, 22016564971, 22008207111,
  21999276107, 21989771857, 21979693672, 21969040830, 21957812577, 21946008126, 21933626657, 21920667315, 21907129310, 21893011716,
  21878313572, 21863033878, 21847171703, 21830725971, 21813695567, 21796079445, 21777876409, 21759085554, 21739705710, 21719735548,
  21699173695, 21678018731, 21656269190, 21633923679, 21610980633, 21587438436, 21563295420, 21538549865, 21513200124, 21487244364,
  21460680692, 21433507156, 21405721941, 21377323074, 21348308212, 21318675262, 21288421989, 21257545955, 21226044887, 21193916174,
  21161157428, 21127765840, 21093738741, 21059073311, 21023766624, 20987815679, 20951217352, 20913968386, 20876065436, 20837505037,
  20798283601, 20758397425, 20717842637, 20676615365, 20634711437, 20592126520, 20548856111, 20504895524, 20460239879, 20414884092,
  20368822854, 20322050624, 20274561604, 20226349789, 20177408791, 20127731897, 20077312043, 20026141778, 19974213223, 19921518030,
  19868047324, 19813791666, 19758740906, 19702884132, 19646209546, 19588704312, 19530354366, 19471144135, 19411056185, 19350070698,
  19288163833, 19225872604, 19163195305, 19100130205, 19036675564, 18972891221, 18908804422, 18844320746, 18779438390, 18714151265,
  18648461796, 18582368124, 18515868369, 18448960630, 18381638600, 18313904730, 18245757059, 18177193606, 18108212369, 18038806802,
  17968970276, 17898709833, 17828032600, 17756917966, 17685359072, 17613372465, 17540951254, 17468097978, 17394834327, 17321124524,
  17246961426, 17172347525, 17097290248, 17021777390, 16945806522, 16869375174, 16792480869, 16715121087, 16637298383, 16559010207,
  16480248806, 16401011524, 16321300949, 16241114393, 16160459775, 16079323714, 15997687222, 15915558239, 15832933880, 15749904839,
  15666296812, 15582190082, 15497581634, 15412468413, 15326847320, 15240715214, 15154068911, 15066905180, 14979214844, 14891000486,
  14802258735, 14712986170, 14623179321, 14532834664, 14441942434, 14350505199, 14258519274, 14165980930, 14072886354, 13979225221,
  13885000086, 13790206980, 13694841844, 13598900565, 13502378963, 13405272790, 13307577726, 13209282452, 13110389436, 13010894135,
  12910791925, 12810078101, 12708747876, 12606884152, 12504555300, 12401579977, 12297967789, 12193698452, 12088766459, 11983181591,
  11876922754, 11769984148, 11662454883, 11554233759, 11445314589, 11335691090, 11225356817, 11114305207, 11002529575, 10890040210,
  10776812942, 10662840641, 10548115982, 10432649510, 10316415537, 10199406263, 10081632387, 9963066961, 9843759167, 9723662136,
  9602747601, 9481006546, 9358429681, 9235007497, 9110751092, 8985629542, 8859632552, 8732749567, 8604969693, 8476304226,
  8346719136, 8216202551, 8084742265, 7952360003, 7819026597, 7684676644, 7549350674, 7413022192, 7275654062, 7137272121,
  6997816185, 6857321653, 6715714103, 6573014709, 6429194650, 6284233073, 6138114036, 5990813231, 5842305144, 5692570841,
  5541586646, 5389328016, 5235771180, 5080883779, 4924661723, 4767049624, 4608015592, 4447526003, 4285545051, 4122034464,
  3956954377, 3790261142, 3621909230, 3451849191, 3280039452, 3106408009, 2930892906, 2753426935, 2573936370, 2392340285,
  2208549979, 2022466566, 1833984094, 1642970991, 1449285696, 1252765338, 1053219308, 850423654, 644104566, 433926684,
  219462380, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 541 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 411 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 96562434 97310980 1000000 tailC_130_1024 411 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 268273200120 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    268273200120 * 748546 ^ 80 ≤ 24 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 24 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 541, (runPrimalTours 541 130 1024 80 (gsInitList180 541)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 541) (b := 130) (epsP := 1024) (s_sub_b := 411) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 96562434) (bp := 97310980) (p := 748546) (q := 1000000)
    (D := 1000000000) (A := 268273200120) (B := 24) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 541 169 44000 5 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 372) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c171_all : runPrimalTours 541 171 44000 2 c169_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 370) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 541 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 369) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 541 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 369) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 541 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 541 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 541 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 541 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 541 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 541 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 541 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 541 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 161392187 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 541 W14_D_FIN W14_EPS_172 (runCone 541 w14OuterCone c172_out) = 161392187 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 161392187 D24 (1227149 * 1227149) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 541 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 541 541 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 541 541 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 541, (gsSchedUQ24_180 541 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 541 w14OuterStages = (runPrimalTours 541 172 W14_EPS_172 24 (runPrimalTours 541 171 W14_EPS_172 2 (runPrimalTours 541 169 W14_EPS_172 5 (runPrimalTours 541 130 W14_EPS_PRE 80 (gsInitList180 541))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 541 w14OuterStages = (runPrimalTours 541 172 44000 24 (runPrimalTours 541 171 44000 2 (runPrimalTours 541 169 44000 5 (runPrimalTours 541 130 1024 80 (gsInitList180 541))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 541, (runPrimalTours 541 169 44000 5 (runPrimalTours 541 130 1024 80 (gsInitList180 541))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 541, (runPrimalTours 541 171 44000 2 (runPrimalTours 541 169 44000 5 (runPrimalTours 541 130 1024 80 (gsInitList180 541)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 541 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 541) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 541) (le_refl 541)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 541) (le_refl 541)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 161392187 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 541 W14_D_FIN W14_EPS_172
            (runCone 541 w14OuterCone (gsSchedUQ24_180 541 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 541 W14_D_FIN W14_EPS_172 (runCone 541 w14OuterCone c172_out) := hmono_n
      _ = 161392187 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((161392187 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1227149 * 1227149 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
