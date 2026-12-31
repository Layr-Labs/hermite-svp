import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 646` Hermite Multiplier (`gamma = 3071422 / 10000 = 307.142200`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x1 -> 170x9 -> 171x1 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `192176648` (`gamma_exact = 307.142073 <= 307.142200`).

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
def W14_GAMMA_NUM : Nat := 3071422
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 9 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 17 W14_EPS_172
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
[0, 1629197760, 3253343744, 4872437952, 6486480384, 8095471040, 9699409920, 11298297024, 12892132352, 14480915904,
  16064647680, 17643327680, 19216955904, 20785532352, 22349057024, 23907529920, 25460951040, 27009320384, 28552637952, 30090903744,
  31624117760, 33152280000, 34675390464, 36193449152, 37706456064, 39214411200, 40717314560, 42215166144, 43707965952, 45195713984,
  46678410240, 48156054720, 49628647424, 51096188352, 52558677504, 54016114880, 55468500480, 56915834304, 58358116352, 59795346624,
  61227525120, 62654651840, 64076726784, 65493749952, 66905721344, 68312640960, 69714508800, 71111324864, 72503089152, 73889801664,
  75271462400, 76648071360, 78019628544, 79386133952, 80747587584, 82103989440, 83455339520, 84801637824, 86142884352, 87479079104,
  88810222080, 90136313280, 91457352704, 92773340352, 94084276224, 95390160320, 96690992640, 97986773184, 99277501952, 100563178944,
  101843804160, 103119377600, 104389899264, 105655369152, 106915787264, 108171153600, 109421468160, 110666730944, 111906941952, 113142101184,
  114372208640, 115597264320, 116817268224, 118032220352, 119242120704, 120446969280, 121646766080, 122841511104, 124031204352, 125215845824,
  126395435520, 127569973440, 128739459584, 129903893952, 131063276544, 132217607360, 133366886400, 134511113664, 135650289152, 136784412864,
  137913484800, 139037504960, 140156473344, 141270389952, 142379254784, 143483067840, 144581829120, 145675538624, 146764196352, 147847802304,
  148926356480, 149999858880, 151068309504, 152131708352, 153190055424, 154243350720, 155291594240, 156334785984, 157372925952, 158406014144,
  159434050560, 160457035200, 161474968064, 162487849152, 163495678464, 164498456000, 165496181760, 166488855744, 167476477952, 168459048384,
  169436567040, 170409033920, 171376449024, 172338812352, 173296123904, 174248383680, 175195591680, 176137747904, 177074852352, 178006905024,
  178933905920, 179855855040, 180772752384, 181684597952, 182591391744, 183493133760, 184389824000, 185281462464, 186168049152, 187049584064,
  187926067200, 188797498560, 189663878144, 190525205952, 191381481984, 192232706240, 193078878720, 193919999424, 194756068352, 195587085504,
  196413050880, 197233964480, 198049826304, 198860636352, 199666394624, 200467101120, 201262755840, 202053358784, 202838909952, 203619409344,
  204394856960, 205165252800, 205930596864, 206690889152, 207446129664, 208196318400, 208941455360, 209681540544, 210416573952, 211146555584,
  211871485440, 212591363520, 213306189824, 214015964352, 214720687104, 215420358080, 216114977280, 216804544704, 217489060352, 218168524224,
  218842936320, 219512296640, 220176605184, 220835861952, 221490066944, 222139220160, 222783321600, 223422371264, 224056369152, 224685315264,
  225309209600, 225928052160, 226541842944, 227150581952, 227754269184, 228352904640, 228946488320, 229535020224, 230118500352, 230696928704,
  231270305280, 231838630080, 232401903104, 232960124352, 233513293824, 234061411520, 234604477440, 235142491584, 235675453952, 236203364544,
  236726223360, 237244030400, 237756785664, 238264489152, 238767140864, 239264740800, 239757288960, 240244785344, 240727229952, 241204622784,
  241676963840, 242144253120, 242606490624, 243063676352, 243515810304, 243962892480, 244404922880, 244841901504, 245273828352, 245700703424,
  246122526720, 246539298240, 246951017984, 247357685952, 247759302144, 248155866560, 248547379200, 248933840064, 249315249152, 249691606464,
  250062912000, 250429165760, 250790367744, 251146517952, 251497616384, 251843663040, 252184657920, 252520601024, 252851492352, 253177331904,
  253498119680, 253813855680, 254124539904, 254430172352, 254730753024, 255026281920, 255316759040, 255602184384, 255882557952, 256157879744,
  256428149760, 256693368000, 256953534464, 257208649152, 257458712064, 257703723200, 257943682560, 258178590144, 258408445952, 258633249984,
  258853002240, 259067702720, 259277351424, 259481948352, 259681493504, 259875986880, 260065428480, 260249818304, 260429156352, 260603442624,
  260772677120, 260936859840, 261095990784, 261250069952, 261399097344, 261543072960, 261681996800, 261815868864, 261944689152, 262068457664,
  262187174400, 262300839360, 262409452544, 262513013952, 262611523584, 262704981440, 262793387520, 262876741824, 262955044352, 263028295104,
  263096494080, 263159641280, 263217736704, 263270780352, 263318772224, 263361712320, 263399600640, 263432437184, 263460221952, 263482954944,
  263500636160, 263513265600, 263520843264, 263523369152, 263520843264, 263513265600, 263500636160, 263482954944, 263460221952, 263432437184,
  263399600640, 263361712320, 263318772224, 263270780352, 263217736704, 263159641280, 263096494080, 263028295104, 262955044352, 262876741824,
  262793387520, 262704981440, 262611523584, 262513013952, 262409452544, 262300839360, 262187174400, 262068457664, 261944689152, 261815868864,
  261681996800, 261543072960, 261399097344, 261250069952, 261095990784, 260936859840, 260772677120, 260603442624, 260429156352, 260249818304,
  260065428480, 259875986880, 259681493504, 259481948352, 259277351424, 259067702720, 258853002240, 258633249984, 258408445952, 258178590144,
  257943682560, 257703723200, 257458712064, 257208649152, 256953534464, 256693368000, 256428149760, 256157879744, 255882557952, 255602184384,
  255316759040, 255026281920, 254730753024, 254430172352, 254124539904, 253813855680, 253498119680, 253177331904, 252851492352, 252520601024,
  252184657920, 251843663040, 251497616384, 251146517952, 250790367744, 250429165760, 250062912000, 249691606464, 249315249152, 248933840064,
  248547379200, 248155866560, 247759302144, 247357685952, 246951017984, 246539298240, 246122526720, 245700703424, 245273828352, 244841901504,
  244404922880, 243962892480, 243515810304, 243063676352, 242606490624, 242144253120, 241676963840, 241204622784, 240727229952, 240244785344,
  239757288960, 239264740800, 238767140864, 238264489152, 237756785664, 237244030400, 236726223360, 236203364544, 235675453952, 235142491584,
  234604477440, 234061411520, 233513293824, 232960124352, 232401903104, 231838630080, 231270305280, 230696928704, 230118500352, 229535020224,
  228946488320, 228352904640, 227754269184, 227150581952, 226541842944, 225928052160, 225309209600, 224685315264, 224056369152, 223422371264,
  222783321600, 222139220160, 221490066944, 220835861952, 220176605184, 219512296640, 218842936320, 218168524224, 217489060352, 216804544704,
  216114977280, 215420358080, 214720687104, 214015964352, 213306189824, 212591363520, 211871485440, 211146555584, 210416573952, 209681540544,
  208941455360, 208196318400, 207446129664, 206690889152, 205930596864, 205165252800, 204394856960, 203619409344, 202838909952, 202053358784,
  201262755840, 200467101120, 199666394624, 198860636352, 198049826304, 197233964480, 196413050880, 195587085504, 194756068352, 193919999424,
  193078878720, 192232706240, 191381481984, 190525205952, 189663878144, 188797498560, 187926067200, 187049584064, 186168049152, 185281462464,
  184389824000, 183493133760, 182591391744, 181684597952, 180772752384, 179855855040, 178933905920, 178006905024, 177074852352, 176137747904,
  175195591680, 174248383680, 173296123904, 172338812352, 171376449024, 170409033920, 169436567040, 168459048384, 167476477952, 166488855744,
  165496181760, 164498456000, 163495678464, 162487849152, 161474968064, 160457035200, 159434050560, 158406014144, 157372925952, 156334785984,
  155291594240, 154243350720, 153190055424, 152131708352, 151068309504, 149999858880, 148926356480, 147847802304, 146764196352, 145675538624,
  144581829120, 143483067840, 142379254784, 141270389952, 140156473344, 139037504960, 137913484800, 136784412864, 135650289152, 134511113664,
  133366886400, 132217607360, 131063276544, 129903893952, 128739459584, 127569973440, 126395435520, 125215845824, 124031204352, 122841511104,
  121646766080, 120446969280, 119242120704, 118032220352, 116817268224, 115597264320, 114372208640, 113142101184, 111906941952, 110666730944,
  109421468160, 108171153600, 106915787264, 105655369152, 104389899264, 103119377600, 101843804160, 100563178944, 99277501952, 97986773184,
  96690992640, 95390160320, 94084276224, 92773340352, 91457352704, 90136313280, 88810222080, 87479079104, 86142884352, 84801637824,
  83455339520, 82103989440, 80747587584, 79386133952, 78019628544, 76648071360, 75271462400, 73889801664, 72503089152, 71111324864,
  69714508800, 68312640960, 66905721344, 65493749952, 64076726784, 62654651840, 61227525120, 59795346624, 58358116352, 56915834304,
  55468500480, 54016114880, 52558677504, 51096188352, 49628647424, 48156054720, 46678410240, 45195713984, 43707965952, 42215166144,
  40717314560, 39214411200, 37706456064, 36193449152, 34675390464, 33152280000, 31624117760, 30090903744, 28552637952, 27009320384,
  25460951040, 23907529920, 22349057024, 20785532352, 19216955904, 17643327680, 16064647680, 14480915904, 12892132352, 11298297024,
  9699409920, 8095471040, 6486480384, 4872437952, 3253343744, 1629197760, 0]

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
[0, 232923674, 465127877, 696612610, 927377874, 1157423669, 1386749996, 1615356855, 1843244245, 2070412167,
  2296860621, 2522589606, 2747599121, 2971889165, 3195459738, 3418310839, 3640442466, 3861854618, 4082547293, 4302520490,
  4521774206, 4740308440, 4958123189, 5175218451, 5391594224, 5607250505, 5822187292, 6036404581, 6249902370, 6462680656,
  6674739436, 6886078707, 7096698465, 7306598708, 7515779432, 7724240634, 7931982311, 8139004459, 8345307075, 8550890156,
  8755753699, 8959897700, 9163322156, 9366027064, 9568012421, 9769278224, 9969824470, 10169651157, 10368758281, 10567145841,
  10764813833, 10961762256, 11157991107, 11353500384, 11548290086, 11742360211, 11935710757, 12128341724, 12320253110, 12511444914,
  12701917136, 12891669776, 13080702834, 13269016309, 13456610202, 13643484514, 13829639246, 14015074398, 14199789973, 14383785972,
  14567062397, 14749619250, 14931456534, 15112574251, 15292972405, 15472650999, 15651610037, 15829849522, 16007369459, 16184169853,
  16360250708, 16535612029, 16710253822, 16884176092, 17057378845, 17229862087, 17401625824, 17572670063, 17742994810, 17912600072,
  18081485857, 18249652171, 18417099022, 18583826418, 18749834367, 18915122876, 19079691953, 19243541606, 19406671843, 19569082673,
  19730774103, 19891746142, 20051998797, 20211532077, 20370345989, 20528440541, 20685815741, 20842471596, 20998408113, 21153625299,
  21308123160, 21461901703, 21614960934, 21767300858, 21918921480, 22069822804, 22220004834, 22369467574, 22518211025, 22666235190,
  22813540069, 22960125662, 23105991968, 23251138985, 23395566710, 23539275138, 23682264264, 23824534080, 23966084578, 24106915748,
  24247027577, 24386420052, 24525093158, 24663046878, 24800281195, 24936796091, 25072591545, 25207667538, 25342024048, 25475661054,
  25608578535, 25740776468, 25872254831, 26003013601, 26133052756, 26262372273, 26390972130, 26518852306, 26646012778, 26772453526,
  26898174529, 27023175767, 27147457221, 27271018872, 27393860702, 27515982695, 27637384834, 27758067104, 27878029492, 27997271984,
  28115794568, 28233597234, 28350679972, 28467042774, 28582685633, 28697608543, 28811811500, 28925294501, 29038057544, 29150100629,
  29261423757, 29372026930, 29481910153, 29591073431, 29699516771, 29807240182, 29914243674, 30020527258, 30126090948, 30230934759,
  30335058707, 30438462809, 30541147084, 30643111553, 30744356238, 30844881162, 30944686350, 31043771827, 31142137621, 31239783760,
  31336710273, 31432917191, 31528404545, 31623172368, 31717220693, 31810549556, 31903158991, 31995049034, 32086219722, 32176671093,
  32266403185, 32355416036, 32443709686, 32531284174, 32618139539, 32704275822, 32789693062, 32874391299, 32958370573, 33041630923,
  33124172389, 33205995010, 33287098824, 33367483869, 33447150183, 33526097801, 33604326758, 33681837089, 33758628827, 33834702003,
  33910056647, 33984692788, 34058610451, 34131809662, 34204290443, 34276052814, 34347096793, 34417422395, 34487029632, 34555918513,
  34624089044, 34691541228, 34758275064, 34824290546, 34889587666, 34954166411, 35018026763, 35081168699, 35143592191, 35205297206,
  35266283706, 35326551646, 35386100974, 35444931633, 35503043558, 35560436677, 35617110910, 35673066168, 35728302355, 35782819364,
  35836617079, 35889695374, 35942054112, 35993693144, 36044612309, 36094811432, 36144290324, 36193048781, 36241086583, 36288403491,
  36334999286, 36380873765, 36426026744, 36470458054, 36514167543, 36557155074, 36599420531, 36640963809, 36681784817, 36721883479,
  36761259733, 36799913530, 36837844835, 36875053626, 36911539893, 36947303638, 36982344874, 37016663627, 37050259932, 37083133837,
  37115285398, 37146714681, 37177421763, 37207406728, 37236669670, 37265210691, 37293029901, 37320127417, 37346503364, 37372157874,
  37397091086, 37421303144, 37444794198, 37467564404, 37489613924, 37510942923, 37531551571, 37551440042, 37570608514, 37589057169,
  37606786196, 37623795798, 37640086178, 37655657540, 37670510090, 37684644034, 37698059578, 37710756929, 37722736291, 37733997874,
  37744541886, 37754368533, 37763478018, 37771870543, 37779546304, 37786505497, 37792748313, 37798274939, 37803085558, 37807180348,
  37810559483, 37813223131, 37815171454, 37816404609, 37816922745, 37816726008, 37815814537, 37814188463, 37811847909, 37808792988,
  37805023804, 37800540453, 37795343020, 37789431579, 37782806192, 37775466911, 37767413777, 37758646817, 37749166045, 37738971461,
  37728063054, 37716440799, 37704104652, 37691054556, 37677290437, 37662812202, 37647619744, 37631712934, 37615091628, 37597755659,
  37579704841, 37560938968, 37541457810, 37521261115, 37500348608, 37478719989, 37456374932, 37433313085, 37409534069, 37385037475,
  37359822865, 37333889772, 37307237695, 37279866101, 37251774420, 37222962046, 37193428334, 37163172599, 37132194115, 37100492111,
  37068065769, 37034914224, 37001036559, 36966431804, 36931098929, 36895036846, 36858244401, 36820720371, 36782463460, 36743472294,
  36703745414, 36663281268, 36622078205, 36580134465, 36537448165, 36494017289, 36449839667, 36404912956, 36359234600, 36312806722,
  36265631490, 36217710952, 36169046995, 36119641551, 36069496516, 36018614469, 35966996629, 35914644821, 35861560835, 35807746424,
  35753203301, 35697933145, 35641937595, 35585218254, 35527776642, 35469614286, 35410732677, 35351133268, 35290817473, 35229786669,
  35168042146, 35105585206, 35042417111, 34978539086, 34913952316, 34848657898, 34782656940, 34715950511, 34648539641, 34580425320,
  34511608499, 34442090088, 34371870958, 34300951886, 34229333661, 34157017031, 34084002704, 34010291346, 33935883581, 33860780666,
  33784984374, 33708495069, 33631313187, 33553439005, 33474872755, 33395614742, 33315665107, 33235023945, 33153692036, 33071669376,
  32988955913, 32905551547, 32821456130, 32736669464, 32651191301, 32565021475, 32478159635, 32390605377, 32302358246, 32213417869,
  32123783680, 32033455058, 31942431467, 31850712170, 31758296813, 31665184684, 31571374860, 31476866356, 31381658122, 31285749044,
  31189138101, 31091824044, 30993805552, 30895081235, 30795649630, 30695509371, 30594658842, 30493096347, 30390820110, 30287828537,
  30184119820, 30079691663, 29974542100, 29868668976, 29762069867, 29654742566, 29546684422, 29437893075, 29328365612, 29218099304,
  29107091224, 28995338305, 28882837383, 28769585130, 28655578049, 28540812524, 28425284784, 28308990901, 28191926792, 28074088159,
  27955470704, 27836069738, 27715880363, 27594897461, 27473115677, 27350529404, 27227132773, 27102919624, 26977883495, 26852017595,
  26725314866, 26597767752, 26469368278, 26340108017, 26209978040, 26078968866, 25947070407, 25814271895, 25680561832, 25545927800,
  25410356392, 25273833058, 25136341902, 24997865437, 24858384222, 24717876413, 24576317099, 24433676583, 24290560419, 24146976529,
  24002911534, 23858346450, 23713289218, 23567736957, 23421780363, 23275245135, 23128211560, 22980676625, 22832637278, 22684090423,
  22535032923, 22385461595, 22235373214, 22084758604, 21933620353, 21781955092, 21629759405, 21477029824, 21323762830, 21169948660,
  21015589887, 20860682830, 20705223763, 20549208877, 20392627851, 20235483244, 20077771092, 19919487340, 19760627879, 19601188533,
  19441165060, 19280553143, 19119341469, 18957532510, 18795121728, 18632104504, 18468476138, 18304231849, 18139454543, 17974212598,
  17808324676, 17641800389, 17474619458, 17306776382, 17138280949, 16969112071, 16799263955, 16628825717, 16457696165, 16285869118,
  16113338300, 15940097273, 15766139482, 15591458250, 15416063874, 15239932191, 15063056080, 14885428225, 14707059181, 14527923267,
  14348012694, 14167338170, 13985872757, 13803665648, 13620669984, 13436857509, 13252219218, 13066745833, 12880427858, 12693276403,
  12505260557, 12316370038, 12126594306, 11935922480, 11744365872, 11551890468, 11358484411, 11164135513, 10968865516, 10772645270,
  10575409392, 10377198430, 10177985912, 9977734723, 9776470722, 9574133749, 9370759228, 9166272764, 8960695557, 8753998817,
  8546161720, 8337168356, 8126994452, 7915614531, 7703009695, 7489156310, 7274029877, 7057606671, 6839854381, 6620768971,
  6400295110, 6178400969, 5955052990, 5730215439, 5503850121, 5275917256, 5046373289, 4815172795, 4582266435, 4347612763,
  4111139915, 3872786093, 3632484268, 3390160918, 3145735354, 2899119151, 2650213747, 2398913582, 2145087561, 1888594719,
  1629272954, 1366932680, 1101351376, 832257382, 559318920, 282115523, 0]

private def eVec130 : List Nat :=
[0, 6640840, 13267668, 19880351, 26478754, 33062747, 39632197, 46186972, 52726942, 59251976,
  65761946, 72256723, 78736178, 85200184, 91648615, 98081343, 104498243, 110899191, 117284062, 123652733,
  130005081, 136340982, 142660316, 148962962, 155248800, 161517709, 167769570, 174004266, 180221679, 186421691,
  192604186, 198769050, 204916165, 211045420, 217156699, 223249890, 229324880, 235381559, 241419814, 247439537,
  253440617, 259422945, 265386414, 271330916, 277256344, 283162593, 289049556, 294917129, 300765209, 306593692,
  312402475, 318191456, 323960536, 329709612, 335438585, 341147357, 346835828, 352503902, 358151482, 363778471,
  369384773, 374970295, 380534942, 386078620, 391601238, 397102703, 402582924, 408041810, 413479273, 418895222,
  424289570, 429662229, 435013113, 440342134, 445649209, 450934251, 456197177, 461437905, 466656350, 471852433,
  477026070, 482177184, 487305692, 492411518, 497494582, 502554808, 507592118, 512606436, 517597688, 522565799,
  527510694, 532432302, 537330549, 542205365, 547056677, 551884416, 556688513, 561468898, 566225504, 570958264,
  575667111, 580351978, 585012802, 589649518, 594262061, 598850369, 603414380, 607954032, 612469265, 616960018,
  621426232, 625867848, 630284809, 634677057, 639044535, 643387188, 647704962, 651997800, 656265650, 660508459,
  664726174, 668918745, 673086119, 677228247, 681345079, 685436568, 689502664, 693543320, 697558489, 701548126,
  705512186, 709450623, 713363394, 717250456, 721111766, 724947282, 728756964, 732540771, 736298663, 740030601,
  743736548, 747416466, 751070318, 754698068, 758299680, 761875121, 765424357, 768947354, 772444080, 775914503,
  779358593, 782776320, 786167653, 789532565, 792871027, 796183012, 799468495, 802727448, 805959847, 809165669,
  812344888, 815497483, 818623432, 821722713, 824795305, 827841190, 830860347, 833852758, 836818406, 839757274,
  842669346, 845554605, 848413038, 851244630, 854049369, 856827240, 859578233, 862302337, 864999541, 867669834,
  870313209, 872929657, 875519169, 878081740, 880617363, 883126033, 885607744, 888062492, 890490274, 892891088,
  895264931, 897611801, 899931698, 902224622, 904490573, 906729552, 908941562, 911126606, 913284685, 915415805,
  917519969, 919597183, 921647452, 923670784, 925667185, 927636663, 929579225, 931494882, 933383643, 935245518,
  937080517, 938888653, 940669937, 942424381, 944152000, 945852807, 947526816, 949174042, 950794501, 952388210,
  953955184, 955495441, 957008999, 958495876, 959956092, 961389666, 962796619, 964176969, 965530740, 966857953,
  968158629, 969432792, 970680465, 971901673, 973096438, 974264787, 975406744, 976522335, 977611588, 978674528,
  979711183, 980721582, 981705752, 982663721, 983595521, 984501180, 985380728, 986234197, 987061617, 987863021,
  988638440, 989387906, 990111453, 990809115, 991480924, 992126916, 992747125, 993341586, 993910335, 994453407,
  994970840, 995462672, 995928941, 996369687, 996784951, 997174775, 997539199, 997878269, 998192028, 998480521,
  998743793, 998981892, 999194863, 999382757, 999545620, 999683504, 999796457, 999884531, 999947778, 999986250,
  1000000000, 999989081, 999953549, 999893456, 999808861, 999699817, 999566383, 999408614, 999226570, 999020309,
  998789889, 998535370, 998256811, 997954274, 997627819, 997277508, 996903403, 996505565, 996084059, 995638946,
  995170291, 994678158, 994162611, 993623716, 993061537, 992476140, 991867591, 991235957, 990581305, 989903701,
  989203212, 988479907, 987733854, 986965121, 986173776, 985359889, 984523529, 983664765, 982783667, 981880304,
  980954748, 980007069, 979037337, 978045623, 977031998, 975996534, 974939303, 973860375, 972759823, 971637720,
  970494136, 969329145, 968142820, 966935232, 965706455, 964456562, 963185627, 961893721, 960580919, 959247295,
  957892921, 956517871, 955122220, 953706041, 952269408, 950812395, 949335077, 947837527, 946319820, 944782029,
  943224231, 941646497, 940048904, 938431526, 936794437, 935137711, 933461424, 931765649, 930050462, 928315936,
  926562147, 924789169, 922997076, 921185944, 919355846, 917506858, 915639053, 913752506, 911847292, 909923485,
  907981159, 906020388, 904041248, 902043811, 900028153, 897994347, 895942467, 893872588, 891784783, 889679126,
  887555691, 885414552, 883255781, 881079453, 878885641, 876674419, 874445859, 872200035, 869937019, 867656945,
  865359943, 863046143, 860715675, 858368667, 856005246, 853625538, 851229669, 848817763, 846389944, 843946333,
  841487052, 839012222, 836521963, 834016392, 831495628, 828959788, 826408988, 823843343, 821262966, 818667972,
  816058472, 813434579, 810796402, 808144053, 805477639, 802797270, 800103052, 797395092, 794673495, 791938367,
  789189812, 786427933, 783652832, 780864612, 778063372, 775249214, 772422236, 769582537, 766730216, 763865368,
  760988091, 758098481, 755196631, 752282636, 749356590, 746418585, 743468714, 740507067, 737533735, 734548808,
  731552375, 728544525, 725525345, 722494923, 719453346, 716400698, 713337065, 710262532, 707177182, 704081100,
  700974366, 697857063, 694729273, 691591076, 688442553, 685283782, 682114842, 678935812, 675746769, 672547791,
  669338953, 666120332, 662892003, 659654040, 656406518, 653149510, 649883089, 646607328, 643322298, 640028071,
  636724717, 633412307, 630090910, 626760596, 623421432, 620073488, 616716830, 613351526, 609977642, 606595244,
  603204398, 599805169, 596397620, 592981817, 589557822, 586125699, 582685511, 579237318, 575781183, 572317167,
  568845331, 565365734, 561878436, 558383498, 554880976, 551370930, 547853418, 544328497, 540796223, 537256654,
  533709846, 530155855, 526594734, 523026541, 519451328, 515869150, 512280060, 508684112, 505081359, 501471852,
  497855644, 494232786, 490603329, 486967324, 483324822, 479675872, 476020525, 472358829, 468697133, 465035437,
  461373741, 457712045, 454050349, 450388653, 446726957, 443065261, 439403565, 435741869, 432080173, 428418477,
  424756781, 421095085, 417433389, 413771693, 410109997, 406448301, 402786605, 399124909, 395463213, 391801517,
  388139821, 384478125, 380816429, 377154733, 373493037, 369831341, 366169645, 362507949, 358846253, 355184557,
  351522861, 347861165, 344199469, 340537773, 336876077, 333214381, 329552685, 325890989, 322229293, 318567597,
  314905901, 311244205, 307582509, 303920813, 300259117, 296597421, 292935725, 289274029, 285612333, 281950637,
  278288941, 274627245, 270965549, 267303853, 263642157, 259980461, 256318765, 252657069, 248995373, 245333677,
  241671981, 238010285, 234348589, 230686893, 227025197, 223363501, 219701805, 216040109, 212378413, 208716717,
  205055021, 201393325, 197731629, 194069933, 190408237, 186746541, 183084845, 179423149, 175761453, 172099757,
  168438061, 164776365, 161114668, 157452971, 153791274, 150129577, 146467880, 142806183, 139144486, 135482789,
  131821092, 128159395, 124497698, 120836001, 117174304, 113512607, 109850910, 106189213, 102527516, 98865819,
  95204122, 91542425, 87880728, 84219031, 80557334, 76895637, 73233940, 69572243, 65910546, 62248849,
  58587152, 54925455, 51263758, 47602061, 43940364, 40278667, 36616970, 32955273, 29293576, 25631879,
  21970182, 18308485, 14646788, 10985091, 7323394, 3661697, 0]

private def u130 : List Nat :=
[0, 232923675, 465127878, 696612611, 927377875, 1157423670, 1386749997, 1615356856, 1843244246, 2070412168,
  2296860622, 2522589607, 2747599122, 2971889167, 3195459740, 3418310841, 3640442468, 3861854620, 4082547295, 4302520492,
  4521774208, 4740308442, 4958123191, 5175218453, 5391594226, 5607250507, 5822187295, 6036404584, 6249902373, 6462680659,
  6674739439, 6886078710, 7096698468, 7306598711, 7515779435, 7724240637, 7931982314, 8139004462, 8345307078, 8550890159,
  8755753703, 8959897704, 9163322160, 9366027068, 9568012425, 9769278228, 9969824474, 10169651161, 10368758285, 10567145845,
  10764813837, 10961762260, 11157991111, 11353500388, 11548290091, 11742360216, 11935710762, 12128341729, 12320253115, 12511444919,
  12701917141, 12891669781, 13080702839, 13269016314, 13456610207, 13643484519, 13829639251, 14015074403, 14199789978, 14383785978,
  14567062403, 14749619256, 14931456540, 15112574257, 15292972411, 15472651005, 15651610043, 15829849528, 16007369465, 16184169859,
  16360250714, 16535612035, 16710253828, 16884176098, 17057378851, 17229862094, 17401625831, 17572670070, 17742994817, 17912600079,
  18081485864, 18249652178, 18417099029, 18583826425, 18749834374, 18915122883, 19079691960, 19243541613, 19406671850, 19569082680,
  19730774110, 19891746149, 20051998805, 20211532085, 20370345997, 20528440549, 20685815749, 20842471604, 20998408121, 21153625307,
  21308123168, 21461901711, 21614960942, 21767300866, 21918921488, 22069822812, 22220004842, 22369467582, 22518211033, 22666235198,
  22813540077, 22960125671, 23105991977, 23251138994, 23395566719, 23539275147, 23682264273, 23824534089, 23966084587, 24106915757,
  24247027586, 24386420061, 24525093167, 24663046887, 24800281204, 24936796100, 25072591554, 25207667547, 25342024057, 25475661063,
  25608578544, 25740776477, 25872254841, 26003013611, 26133052766, 26262372283, 26390972140, 26518852316, 26646012788, 26772453536,
  26898174539, 27023175777, 27147457231, 27271018882, 27393860712, 27515982705, 27637384844, 27758067114, 27878029502, 27997271994,
  28115794578, 28233597244, 28350679982, 28467042784, 28582685643, 28697608553, 28811811510, 28925294512, 29038057555, 29150100640,
  29261423768, 29372026941, 29481910164, 29591073442, 29699516782, 29807240193, 29914243685, 30020527269, 30126090959, 30230934770,
  30335058718, 30438462820, 30541147095, 30643111564, 30744356249, 30844881173, 30944686361, 31043771838, 31142137632, 31239783771,
  31336710284, 31432917202, 31528404556, 31623172379, 31717220704, 31810549567, 31903159002, 31995049045, 32086219733, 32176671104,
  32266403197, 32355416048, 32443709698, 32531284186, 32618139551, 32704275834, 32789693074, 32874391311, 32958370585, 33041630935,
  33124172401, 33205995022, 33287098836, 33367483881, 33447150195, 33526097813, 33604326770, 33681837101, 33758628839, 33834702015,
  33910056659, 33984692800, 34058610463, 34131809674, 34204290455, 34276052826, 34347096805, 34417422407, 34487029644, 34555918525,
  34624089056, 34691541240, 34758275076, 34824290558, 34889587678, 34954166423, 35018026775, 35081168711, 35143592203, 35205297218,
  35266283718, 35326551658, 35386100986, 35444931645, 35503043570, 35560436689, 35617110922, 35673066180, 35728302367, 35782819376,
  35836617091, 35889695386, 35942054124, 35993693156, 36044612321, 36094811444, 36144290336, 36193048793, 36241086595, 36288403503,
  36334999298, 36380873777, 36426026756, 36470458066, 36514167555, 36557155086, 36599420543, 36640963821, 36681784829, 36721883491,
  36761259745, 36799913542, 36837844847, 36875053638, 36911539905, 36947303650, 36982344886, 37016663639, 37050259944, 37083133849,
  37115285410, 37146714693, 37177421775, 37207406740, 37236669682, 37265210703, 37293029913, 37320127429, 37346503376, 37372157886,
  37397091098, 37421303156, 37444794210, 37467564416, 37489613936, 37510942935, 37531551583, 37551440054, 37570608526, 37589057181,
  37606786208, 37623795810, 37640086190, 37655657552, 37670510102, 37684644046, 37698059590, 37710756941, 37722736303, 37733997886,
  37744541898, 37754368545, 37763478030, 37771870555, 37779546316, 37786505509, 37792748325, 37798274951, 37803085570, 37807180360,
  37810559495, 37813223143, 37815171466, 37816404621, 37816922757, 37816726020, 37815814549, 37814188475, 37811847921, 37808793000,
  37805023816, 37800540465, 37795343032, 37789431591, 37782806204, 37775466923, 37767413789, 37758646829, 37749166057, 37738971473,
  37728063066, 37716440811, 37704104664, 37691054568, 37677290449, 37662812214, 37647619756, 37631712946, 37615091640, 37597755671,
  37579704853, 37560938980, 37541457822, 37521261127, 37500348620, 37478720001, 37456374944, 37433313097, 37409534081, 37385037487,
  37359822877, 37333889784, 37307237707, 37279866113, 37251774432, 37222962058, 37193428345, 37163172610, 37132194126, 37100492122,
  37068065780, 37034914235, 37001036570, 36966431815, 36931098940, 36895036857, 36858244412, 36820720382, 36782463471, 36743472305,
  36703745425, 36663281279, 36622078216, 36580134476, 36537448176, 36494017300, 36449839678, 36404912967, 36359234611, 36312806733,
  36265631501, 36217710963, 36169047006, 36119641562, 36069496527, 36018614480, 35966996640, 35914644832, 35861560846, 35807746435,
  35753203312, 35697933156, 35641937606, 35585218265, 35527776652, 35469614296, 35410732687, 35351133278, 35290817483, 35229786679,
  35168042156, 35105585216, 35042417121, 34978539096, 34913952326, 34848657908, 34782656950, 34715950521, 34648539651, 34580425330,
  34511608509, 34442090098, 34371870968, 34300951896, 34229333671, 34157017041, 34084002714, 34010291356, 33935883591, 33860780676,
  33784984384, 33708495079, 33631313197, 33553439015, 33474872764, 33395614751, 33315665116, 33235023954, 33153692045, 33071669385,
  32988955922, 32905551556, 32821456139, 32736669473, 32651191310, 32565021484, 32478159644, 32390605386, 32302358255, 32213417878,
  32123783689, 32033455067, 31942431476, 31850712179, 31758296822, 31665184693, 31571374869, 31476866365, 31381658131, 31285749053,
  31189138110, 31091824052, 30993805560, 30895081243, 30795649638, 30695509379, 30594658850, 30493096355, 30390820118, 30287828545,
  30184119828, 30079691671, 29974542108, 29868668984, 29762069875, 29654742574, 29546684430, 29437893083, 29328365620, 29218099312,
  29107091232, 28995338313, 28882837391, 28769585138, 28655578057, 28540812532, 28425284791, 28308990908, 28191926799, 28074088166,
  27955470711, 27836069745, 27715880370, 27594897468, 27473115684, 27350529411, 27227132780, 27102919631, 26977883502, 26852017602,
  26725314873, 26597767759, 26469368285, 26340108024, 26209978047, 26078968873, 25947070414, 25814271902, 25680561839, 25545927807,
  25410356398, 25273833064, 25136341908, 24997865443, 24858384228, 24717876419, 24576317105, 24433676589, 24290560425, 24146976535,
  24002911540, 23858346456, 23713289224, 23567736963, 23421780369, 23275245141, 23128211566, 22980676631, 22832637284, 22684090429,
  22535032929, 22385461601, 22235373220, 22084758609, 21933620358, 21781955097, 21629759410, 21477029829, 21323762835, 21169948665,
  21015589892, 20860682835, 20705223768, 20549208882, 20392627856, 20235483249, 20077771097, 19919487345, 19760627884, 19601188538,
  19441165065, 19280553148, 19119341474, 18957532515, 18795121733, 18632104508, 18468476142, 18304231853, 18139454547, 17974212602,
  17808324680, 17641800393, 17474619462, 17306776386, 17138280953, 16969112075, 16799263959, 16628825721, 16457696169, 16285869122,
  16113338304, 15940097277, 15766139486, 15591458254, 15416063878, 15239932195, 15063056084, 14885428229, 14707059184, 14527923270,
  14348012697, 14167338173, 13985872760, 13803665651, 13620669987, 13436857512, 13252219221, 13066745836, 12880427861, 12693276406,
  12505260560, 12316370041, 12126594309, 11935922483, 11744365875, 11551890471, 11358484414, 11164135516, 10968865519, 10772645273,
  10575409395, 10377198432, 10177985914, 9977734725, 9776470724, 9574133751, 9370759230, 9166272766, 8960695559, 8753998819,
  8546161722, 8337168358, 8126994454, 7915614533, 7703009697, 7489156312, 7274029879, 7057606673, 6839854383, 6620768973,
  6400295112, 6178400971, 5955052992, 5730215441, 5503850122, 5275917257, 5046373290, 4815172796, 4582266436, 4347612764,
  4111139916, 3872786094, 3632484269, 3390160919, 3145735355, 2899119152, 2650213748, 2398913583, 2145087562, 1888594720,
  1629272955, 1366932681, 1101351377, 832257383, 559318921, 282115524, 0]

private def c169_out : List Nat :=
[0, 222812391, 444965082, 666457717, 887289941, 1107461402, 1326971750, 1545820637, 1764007717, 1981532646,
  2198395083, 2414594687, 2630131122, 2845004052, 3059213144, 3272758066, 3485638490, 3697854088, 3909404536, 4120289511,
  4330508692, 4540061760, 4748948399, 4957168294, 5164721133, 5371606605, 5577824401, 5783374215, 5988255743, 6192468682,
  6396012732, 6598887595, 6801092974, 7002628575, 7203494105, 7403689274, 7603213793, 7802067376, 8000249738, 8197760596,
  8394599670, 8590766680, 8786261350, 8981083404, 9175232569, 9368708574, 9561511148, 9753640024, 9945094936, 10135875620,
  10325981813, 10515413255, 10704169686, 10892250849, 11079656488, 11266386350, 11452440182, 11637817733, 11822518754, 12006542997,
  12189890217, 12372560168, 12554552608, 12735867295, 12916503989, 13096462451, 13275742443, 13454343730, 13632266076, 13809509248,
  13986073014, 14161957142, 14337161403, 14511685567, 14685529406, 14858692694, 15031175205, 15202976714, 15374096996, 15544535828,
  15714292988, 15883368253, 16051761403, 16219472216, 16386500473, 16552845953, 16718508437, 16883487706, 17047783541, 17211395723,
  17374324033, 17536568251, 17698128159, 17859003538, 18019194169, 18178699834, 18337520314, 18495655392, 18653104851, 18809868475,
  18965946048, 19121337355, 19276042182, 19430060317, 19583391548, 19736035664, 19887992455, 20039261713, 20189843232, 20339736805,
  20488942229, 20637459300, 20785287818, 20932427583, 21078878397, 21224640064, 21369712390, 21514095182, 21657788248, 21800791400,
  21943104450, 22084727213, 22225659505, 22365901145, 22505451953, 22644311751, 22782480364, 22919957619, 23056743343, 23192837368,
  23328239525, 23462949650, 23596967579, 23730293151, 23862926207, 23994866590, 24126114146, 24256668722, 24386530168, 24515698335,
  24644173077, 24771954250, 24899041712, 25025435323, 25151134945, 25276140442, 25400451681, 25524068529, 25646990856, 25769218534,
  25890751436, 26011589438, 26131732417, 26251180252, 26369932824, 26487990015, 26605351708, 26722017789, 26837988145, 26953262664,
  27067841236, 27181723752, 27294910104, 27407400186, 27519193892, 27630291118, 27740691760, 27850395716, 27959402885, 28067713165,
  28175326457, 28282242661, 28388461678, 28493983409, 28598807756, 28702934621, 28806363907, 28909095515, 29011129348, 29112465307,
  29213103294, 29313043210, 29412284956, 29510828432, 29608673538, 29705820171, 29802268230, 29898017610, 29993068206, 30087419912,
  30181072620, 30274026220, 30366280599, 30457835644, 30548691239, 30638847265, 30728303600, 30817060120, 30905116698, 30992473203,
  31079129501, 31165085454, 31250340920, 31334895753, 31418749802, 31501902911, 31584354920, 31666105662, 31747154965, 31827502651,
  31907148534, 31986092423, 32064334118, 32141873412, 32218710088, 32294843921, 32370274677, 32445002109, 32519025961, 32592345964,
  32664961834, 32736873304, 32808080119, 32878582038, 32948378833, 33017470290, 33085856205, 33153536393, 33220510675, 33286778886,
  33352340871, 33417196487, 33481345601, 33544788092, 33607523849, 33669552771, 33730874767, 33791489755, 33851397663, 33910598427,
  33969091992, 34026878312, 34083957349, 34140329073, 34195993461, 34250950497, 34305200173, 34358742488, 34411577446, 34463705059,
  34515125343, 34565838322, 34615844024, 34665142483, 34713733737, 34761617829, 34808794807, 34855264722, 34901027630, 34946083590,
  34990432664, 35034074921, 35077010441, 35119239305, 35160761597, 35201577401, 35241686802, 35281089887, 35319786743, 35357777457,
  35395062120, 35431640822, 35467513654, 35502680703, 35537142057, 35570897802, 35603948021, 35636292796, 35667932206, 35698866328,
  35729095236, 35758619000, 35787437687, 35815551361, 35842960080, 35869663900, 35895662873, 35920957046, 35945546462, 35969431156,
  35992611159, 36015086492, 36036857173, 36057923210, 36078284605, 36097941351, 36116893432, 36135140825, 36152683496, 36169521403,
  36185654493, 36201082703, 36215805961, 36229824181, 36243137266, 36255745107, 36267647582, 36278844555, 36289335876, 36299121383,
  36308200896, 36316574221, 36324241147, 36331201447, 36337454875, 36343001169, 36347840047, 36351971206, 36355394325, 36358109059,
  36360115042, 36361411886, 36361999178, 36361876480, 36361043328, 36359499231, 36357243668, 36354276089, 36350595912, 36346202523,
  36341095271, 36335273471, 36328736399, 36321483291, 36313513341, 36304825697, 36295419459, 36285293677, 36274447347, 36262879406,
  36250588731, 36237574131, 36223834342, 36209368024, 36194173748, 36178249991, 36161595125, 36144207402, 36126084935, 36107225675,
  36087631167, 36067302994, 36046242651, 36024451511, 36001930985, 35978682461, 35954707854, 35930008036, 35904584350, 35878438112,
  35851570613, 35823983118, 35795676865, 35766653067, 35736912911, 35706457521, 35675288032, 35643405550, 35610811155, 35577505901,
  35543490815, 35508766858, 35473335003, 35437196194, 35400351348, 35362801354, 35324547034, 35285589221, 35245928720, 35205566306,
  35164502726, 35122738698, 35080274910, 35037112021, 34993250618, 34948691301, 34903434638, 34857481167, 34810831394, 34763485796,
  34715445336, 34666711376, 34617284197, 34567164136, 34516351407, 34464846191, 34412648725, 34359759120, 34306177453, 34251904327,
  34196939743, 34141283665, 34084936021, 34027896700, 33970165554, 33911742395, 33852627099, 33792819398, 33732318985, 33671125510,
  33609238688, 33546658085, 33483383221, 33419413685, 33354748907, 33289388612, 33223332250, 33156579106, 33089128417, 33020979369,
  32952131097, 32882582806, 32812333523, 32741382221, 32669727816, 32597369166, 32524305202, 32450534662, 32376056219, 32300868484,
  32224970203, 32148359958, 32071035951, 31992996637, 31914240322, 31834765102, 31754569239, 31673650647, 31592007464, 31509637397,
  31426538294, 31342707844, 31258143627, 31172843143, 31086803763, 31000022723, 30912497163, 30824224101, 30735200428, 30645422911,
  30554888147, 30463592729, 30371532941, 30278704902, 30185104556, 30090727659, 29995569765, 29899626220, 29802892140, 29705362401,
  29607031617, 29507894189, 29407944125, 29307175104, 29205580445, 29103153072, 28999885473, 28895769657, 28790797098, 28684958695,
  28578244626, 28470644292, 28362146198, 28252737795, 28142405292, 28031133372, 27918904845, 27805700136, 27691495954, 27576902231,
  27461978806, 27346752925, 27231130167, 27115108729, 26998682522, 26881853971, 26764621217, 26646982380, 26528935559, 26410474447,
  26291601495, 26172314742, 26052612207, 25932491888, 25811947239, 25690971631, 25569572107, 25447755792, 25325502076, 25202804100,
  25079678412, 24956118119, 24832125761, 24707723028, 24582874144, 24457571964, 24331818981, 24205622622, 24078970683, 23951860733,
  23824290303, 23696256916, 23567758052, 23438796266, 23309369009, 23179468527, 23049092164, 22918242508, 22786916870, 22655123170,
  22522848027, 22390072453, 22256804388, 22123040948, 21988872825, 21854125716, 21718879904, 21583132375, 21446880072, 21310119898,
  21172848711, 21035063326, 20896760513, 20757931095, 20618577655, 20478696822, 20338285175, 20197339244, 20055855505, 19913824193,
  19771247876, 19628122869, 19484445443, 19340211786, 19195411571, 19050047354, 18904115166, 18757610948, 18610530587, 18462869903,
  18314624649, 18165790503, 18016356147, 17866324049, 17715689666, 17564448374, 17412595468, 17260126162, 17107123356, 16953655422,
  16799541017, 16644789747, 16489381328, 16333310253, 16176586303, 16019188384, 15861110696, 15702442349, 15543082143, 15383023892,
  15222261311, 15060787957, 14898597265, 14735682551, 14572054104, 14407687754, 14242576371, 14076712630, 13910107077, 13742734022,
  13574585666, 13405672708, 13235968200, 13065521324, 12894285211, 12722231594, 12549351457, 12375635510, 12201074244, 12025678757,
  11849418125, 11672282053, 11494259986, 11315341030, 11135536481, 10954812309, 10773156642, 10590557275, 10407035932, 10222563444,
  10037074410, 9850609358, 9663141794, 9474634583, 9285113560, 9094518542, 8902884928, 8710138296, 8516299820, 8321340679,
  8125240020, 7927981901, 7729542014, 7529894845, 7329021460, 7126898183, 6923500471, 6718804553, 6512778070, 6305416932,
  6096665751, 5886492637, 5674863966, 5461743932, 5247094263, 5030875094, 4813042777, 4593551784, 4372352663, 4149403842,
  3924633318, 3697979133, 3469374080, 3238744433, 3006009266, 2771079878, 2533857383, 2294235829, 2052083644, 1807259267,
  1559599827, 1308914716, 1054979980, 797521810, 536204847, 270601462, 0]

private def c170_out : List Nat :=
[0, 195350282, 390099144, 584246547, 777792453, 970736823, 1163079621, 1354820810, 1545960354, 1736498219,
  1926434370, 2115768774, 2304501399, 2492632213, 2680161185, 2867088285, 3053413483, 3239136751, 3424258062, 3608777389,
  3792694706, 3976009989, 4158723213, 4340834356, 4522343395, 4703250309, 4883555078, 5063257682, 5242358103, 5420856323,
  5598752325, 5776046094, 5952737615, 6128826874, 6304313858, 6479198554, 6653480952, 6827161041, 7000238811, 7172714254,
  7344587362, 7515858128, 7686526546, 7856592611, 8026056318, 8194917664, 8363176646, 8530833262, 8697887511, 8864339392,
  9030188906, 9195436053, 9360080835, 9524123255, 9687563315, 9850401020, 10012636374, 10174269382, 10335300050, 10495728385,
  10655554393, 10814778082, 10973399459, 11131418533, 11288835314, 11445649810, 11601862031, 11757471988, 11912479690, 12066885149,
  12220688375, 12373889380, 12526488175, 12678484772, 12829879182, 12980671417, 13130861488, 13280449407, 13429435186, 13577818837,
  13725600371, 13872779799, 14019357132, 14165332380, 14310705554, 14455476664, 14599645720, 14743212730, 14886177703, 15028540647,
  15170301569, 15311460475, 15452017371, 15591972262, 15731325151, 15870076042, 16008224936, 16145771834, 16282716735, 16419059638,
  16554800540, 16689939436, 16824476320, 16958411184, 17091744019, 17224474814, 17356603556, 17488130230, 17619054819, 17749377304,
  17879097664, 18008215875, 18136731911, 18264645744, 18391957342, 18518666671, 18644773694, 18770278370, 18895180657, 19019480507,
  19143177871, 19266272694, 19388764919, 19510654484, 19631941323, 19752625365, 19872706536, 19992184756, 20111059940, 20229331999,
  20347000837, 20464066352, 20580528437, 20696386977, 20811641852, 20926292934, 21040340087, 21153783167, 21266622021, 21378856487,
  21490486412, 21601511652, 21711932074, 21821747558, 21930957992, 22039563273, 22147563305, 22254958001, 22361747282, 22467931077,
  22573509322, 22678481960, 22782848943, 22886610229, 22989765783, 23092315577, 23194259591, 23295597809, 23396330223, 23496456831,
  23595977637, 23694892651, 23793201889, 23890905372, 23988003127, 24084495188, 24180381593, 24275662386, 24370337616, 24464407336,
  24557871604, 24650730482, 24742984037, 24834632340, 24925675466, 25016113493, 25105946505, 25195174588, 25283797831, 25371816328,
  25459230176, 25546039475, 25632244329, 25717844843, 25802841126, 25887233288, 25971021446, 26054205716, 26136786216, 26218763067,
  26300136391, 26380906313, 26461072958, 26540636454, 26619596930, 26697954517, 26775709346, 26852861549, 26929411260, 27005358613,
  27080703743, 27155446785, 27229587875, 27303127149, 27376064742, 27448400791, 27520135431, 27591268797, 27661801024, 27731732247,
  27801062598, 27869792211, 27937921217, 28005449747, 28072377930, 28138705893, 28204433763, 28269561664, 28334089718, 28398018045,
  28461346767, 28524076009, 28586205892, 28647736535, 28708668053, 28769000558, 28828734158, 28887868958, 28946405059, 29004342561,
  29061681559, 29118422144, 29174564403, 29230108416, 29285054260, 29339402005, 29393151717, 29446303457, 29498857280, 29550813234,
  29602171363, 29652931703, 29703094284, 29752659131, 29801626260, 29849995683, 29897767406, 29944941425, 29991517731, 30037496304,
  30082877118, 30127660138, 30171845320, 30215432612, 30258421951, 30300813266, 30342606476, 30383801490, 30424398207, 30464396514,
  30503796289, 30542597400, 30580799700, 30618403033, 30655407229, 30691812105, 30727617468, 30762823108, 30797428803, 30831434317,
  30864839399, 30897643783, 30929847188, 30961449316, 30992449852, 31022848465, 31052644807, 31081838509, 31110429186, 31138416431,
  31165799818, 31192578900, 31218753209, 31244322254, 31269285520, 31293642467, 31317392530, 31340535116, 31363069607, 31384995353,
  31406311675, 31427017863, 31447113172, 31466596822, 31485467997, 31503725840, 31521369454, 31538397897, 31554810180, 31570605264,
  31585782057, 31600339407, 31614276099, 31627590851, 31640282303, 31652349011, 31663789437, 31674601933, 31684784721, 31694339224,
  31703266845, 31711569333, 31719248587, 31726305937, 31732742697, 31738560136, 31743759531, 31748342139, 31752309200, 31755661935,
  31758401521, 31760529141, 31762045962, 31762953130, 31763251774, 31762942978, 31762027780, 31760507253, 31758382506, 31755654521,
  31752324233, 31748392668, 31743860808, 31738729641, 31733000280, 31726673618, 31719750503, 31712231791, 31704118378, 31695411082,
  31686110702, 31676218019, 31665733793, 31654658766, 31642993690, 31630739298, 31617896272, 31604465276, 31590446985, 31575842053,
  31560651178, 31544874975, 31528513943, 31511568625, 31494039544, 31475927754, 31457233276, 31437956605, 31418098214, 31397658555,
  31376638060, 31355037140, 31332856185, 31310095563, 31286755586, 31262836579, 31238338846, 31213262669, 31187608308, 31161376000,
  31134565924, 31107178273, 31079213217, 31050670902, 31021551452, 30991854930, 30961581412, 30930730952, 30899303578, 30867299295,
  30834718083, 30801559897, 30767824666, 30733512255, 30698622542, 30663155381, 30627110598, 30590487994, 30553287341, 30515508901,
  30477153338, 30438220243, 30398709267, 30358619944, 30317951778, 30276704333, 30234877053, 30192469349, 30149481162, 30105911836,
  30061760684, 30017026985, 29971709985, 29925808895, 29879322892, 29832251218, 29784592978, 29736347240, 29687513034, 29638089458,
  29588075464, 29537469965, 29486271942, 29434480225, 29382093939, 29329111939, 29275532920, 29221355532, 29166578379, 29111200016,
  29055219072, 28998634003, 28941443213, 28883645054, 28825237822, 28766219891, 28706589443, 28646344602, 28585483432, 28524004134,
  28461904749, 28399182945, 28335836642, 28271863617, 28207261440, 28142027849, 28076160240, 28009656234, 27942513027, 27874727956,
  27806298205, 27737220851, 27667492895, 27597111213, 27526072548, 27454373552, 27382010757, 27308980571, 27235279283, 27160903014,
  27085847884, 27010109709, 26933684143, 26856566667, 26778752579, 26700236978, 26621014759, 26541080589, 26460428899, 26379053862,
  26296949441, 26214109210, 26130526417, 26046193954, 25961104322, 25875249590, 25788621350, 25701210665, 25613008024, 25524003200,
  25434185193, 25343542110, 25252061005, 25159727693, 25066526461, 24972439716, 24877447452, 24781525595, 24685215937, 24588516738,
  24491487837, 24394156480, 24296428246, 24198301332, 24099769649, 24000835622, 23901497392, 23801753079, 23701600782, 23601034194,
  23500055766, 23398663537, 23296855526, 23194629731, 23091979606, 22988898522, 22885393521, 22781471730, 22677112538, 22572309086,
  22467077921, 22361412152, 22255314318, 22148806109, 22041851748, 21934444092, 21826585633, 21718283798, 21609526382, 21500310956,
  21390635050, 21280496187, 21169891847, 21058824585, 20947291852, 20835285894, 20722804055, 20609848922, 20496417808, 20382518632,
  20268138013, 20153256963, 20037883422, 19922014505, 19805740906, 19688888321, 19571537033, 19453684028, 19335326249, 19216460598,
  19097083935, 18977193074, 18856784785, 18735849891, 18614390975, 18492404666, 18369887543, 18246836136, 18123246921, 17999110133,
  17874428340, 17749197857, 17623414955, 17497075821, 17370170130, 17242700437, 17114662773, 16986053079, 16856867242, 16727101082,
  16596750351, 16465810729, 16334270897, 16202133323, 16069393464, 15936046696, 15802088314, 15667513531, 15532405249, 15396831839,
  15260611958, 15123755212, 14986241317, 14848064766, 14709235340, 14569731945, 14429548781, 14288774958, 14147309276, 14005145549,
  13862277492, 13718698661, 13574402493, 13429382303, 13283648380, 13137176554, 12989959695, 12841990478, 12693279448, 12543800917,
  12393547085, 12242528651, 12090718667, 11938166315, 11784824726, 11630665633, 11475680020, 11319858597, 11163191855, 11005690892,
  10847324784, 10688083236, 10527955693, 10366931261, 10205021236, 10042191588, 9878430445, 9713725602, 9548098782, 9381520818,
  9213926308, 9045355780, 8875782740, 8705170052, 8533543553, 8360843059, 8187103969, 8012251861, 7836307909, 7659243292,
  7481037157, 7301673562, 7121128199, 6939375554, 6756396693, 6572167940, 6386664752, 6199863358, 6011731399, 5822264785,
  5631408128, 5439129538, 5245395391, 5050169881, 4853414736, 4655090091, 4455152298, 4253555829, 4050251232, 3845196935,
  3638320934, 3429561273, 3218850744, 3006115621, 2791274978, 2574240114, 2354912143, 2133185113, 1908927452, 1681997599,
  1452232683, 1219442096, 983401884, 743838238, 500415799, 252706938, 0]

private def c171_out : List Nat :=
[0, 194661369, 388723862, 582187442, 775052072, 967317716, 1158984338, 1350051905, 1540520382, 1730389736,
  1919659935, 2108330948, 2296402743, 2483875291, 2670748563, 2857022530, 3042697165, 3227772441, 3412248332, 3596124814,
  3779401862, 3962079453, 4144157565, 4325636176, 4506515266, 4686794815, 4866474804, 5045555216, 5224036033, 5401917239,
  5579198819, 5755880758, 5931963043, 6107445661, 6282328601, 6456611851, 6630295402, 6803379244, 6975863369, 7147747770,
  7319032439, 7489717371, 7659802561, 7829288004, 7998173697, 8166459638, 8334145824, 8501232254, 8667718927, 8833605844,
  8998893005, 9163580412, 9327668068, 9491155975, 9654044137, 9816332558, 9978021244, 10139110199, 10299599430, 10459488943,
  10618778746, 10777468846, 10935559251, 11093049969, 11249941010, 11406232382, 11561924095, 11717016159, 11871508584, 12025401381,
  12178694560, 12331388132, 12483482107, 12634976497, 12785871312, 12936166563, 13085862262, 13234958419, 13383455044, 13531352149,
  13678649743, 13825347837, 13971446440, 14116945562, 14261845211, 14406145396, 14549846125, 14692947406, 14835449245, 14977351648,
  15118654620, 15259358166, 15399462290, 15538966994, 15677872280, 15816178148, 15953884598, 16090991628, 16227499235, 16363407415,
  16498716161, 16633425467, 16767535323, 16901045718, 17033956641, 17166268076, 17297980008, 17429092418, 17559605286, 17689518589,
  17818832302, 17947546397, 18075660844, 18203175610, 18330090660, 18456405955, 18582121453, 18707237110, 18831752877, 18955668702,
  19078984530, 19201700302, 19323815954, 19445331419, 19566246625, 19686561495, 19806275949, 19925389900, 20043903256, 20161815921,
  20279127791, 20395838757, 20511948704, 20627457510, 20742365045, 20856671171, 20970375744, 21083478608, 21195979601, 21307878567,
  21419175362, 21529869851, 21639961912, 21749451430, 21858338301, 21966622427, 22074303718, 22181382093, 22287857477, 22393729805,
  22498999018, 22603665063, 22707727897, 22811187481, 22914043785, 23016296784, 23117946460, 23218992802, 23319435804, 23419275467,
  23518511797, 23617144806, 23715174511, 23812600937, 23909424112, 24005644072, 24101260856, 24196274508, 24290685078, 24384492620,
  24477697191, 24570298855, 24662297677, 24753693728, 24844487082, 24934677818, 25024266017, 25113251765, 25201635150, 25289416264,
  25376595203, 25463172065, 25549146951, 25634519965, 25719291212, 25803460804, 25887028851, 25969995467, 26052360767, 26134124869,
  26215287891, 26295849955, 26375811182, 26455171697, 26533931624, 26612091089, 26689650220, 26766609144, 26842967991, 26918726890,
  26993885970, 27068445361, 27142405194, 27215765600, 27288526708, 27360688649, 27432251552, 27503215546, 27573580760, 27643347322,
  27712515359, 27781084997, 27849056361, 27916429575, 27983204760, 28049382036, 28114961523, 28179943336, 28244327591, 28308114404,
  28371303893, 28433896174, 28495891360, 28557289560, 28618090881, 28678295425, 28737903292, 28796914577, 28855329374, 28913147772,
  28970369857, 29026995709, 29083025404, 29138459013, 29193296601, 29247538228, 29301183950, 29354233815, 29406687867, 29458546143,
  29509808675, 29560475487, 29610546599, 29660022022, 29708901762, 29757185819, 29804874186, 29851966847, 29898463778, 29944364947,
  29989670314, 30034379831, 30078493439, 30122011072, 30164932653, 30207258097, 30248987307, 30290120178, 30330656593, 30370596424,
  30409939535, 30448685775, 30486834983, 30524386985, 30561341594, 30597698611, 30633457823, 30668619005, 30703181915, 30737146299,
  30770511887, 30803278393, 30835445517, 30867012940, 30897980327, 30928347326, 30958113566, 30987278657, 31015842191, 31043803738,
  31071162848, 31097919050, 31124071850, 31149620730, 31174565148, 31198904537, 31222638302, 31245765822, 31268286446, 31290199493,
  31311504251, 31332199974, 31352285881, 31371761154, 31390624936, 31408876330, 31426514392, 31443538134, 31459946517, 31475738449,
  31490912779, 31505468293, 31519403710, 31532717673, 31545408740, 31557475375, 31568915935, 31579728644, 31589914907, 31599476109,
  31608413977, 31616730387, 31624426653, 31631504070, 31637963890, 31643807372, 31649035756, 31653650265, 31657652102, 31661042428,
  31663822410, 31665993198, 31667555923, 31668511698, 31668861590, 31668606623, 31667747854, 31666286377, 31664223159, 31661559121,
  31658295276, 31654432589, 31649972036, 31644914713, 31639261501, 31633013233, 31626170754, 31618734945, 31610706612, 31602086542,
  31592875502, 31583074241, 31572683488, 31561703984, 31550136449, 31537981555, 31525239953, 31511912307, 31497999261, 31483501501,
  31468419631, 31452754140, 31436505561, 31419674406, 31402261717, 31384267508, 31365692263, 31346536447, 31326800502, 31306484851,
  31285589896, 31264116018, 31242063576, 31219432874, 31196224229, 31172437937, 31148074272, 31123133485, 31097615807, 31071521409,
  31044850477, 31017603173, 30989779637, 30961379987, 30932404278, 30902852581, 30872724943, 30842021386, 30810741909, 30778886487,
  30746455069, 30713447579, 30679863877, 30645703837, 30610967306, 30575654107, 30539764036, 30503296861, 30466252838, 30428632619,
  30390435794, 30351662011, 30312310800, 30272381663, 30231874162, 30190787738, 30149121800, 30106876284, 30064050533, 30020643858,
  29976655538, 29932084817, 29886930907, 29841192983, 29794870287, 29747961924, 29700466961, 29652384430, 29603713428, 29554452908,
  29504601784, 29454159038, 29403123502, 29351494300, 29299270289, 29246450166, 29193032584, 29139016149, 29084399420, 29029181029,
  28973359435, 28916933046, 28859900217, 28802259250, 28744008523, 28685146223, 28625670479, 28565579361, 28504871075, 28443543668,
  28381594816, 28319022445, 28255824339, 28191998078, 28127541406, 28062451729, 27996726676, 27930363453, 27863359407, 27795711732,
  27727417516, 27658473771, 27588877385, 27518625115, 27447713625, 27376139461, 27303899045, 27230988682, 27157404509, 27083142661,
  27008198972, 26932569114, 26856248587, 26779232709, 26701516602, 26623095182, 26543963140, 26464114931, 26383544755, 26302246602,
  26220214075, 26137440454, 26053918664, 25969641241, 25884600290, 25798787445, 25712193810, 25624809921, 25536625600, 25447629902,
  25357810992, 25267155990, 25175650783, 25083279737, 24990025349, 24895867719, 24800782900, 24705312011, 24609453321, 24513205090,
  24416627157, 24319746768, 24222469502, 24124793556, 24026712841, 23928229782, 23829342520, 23730049175, 23630347846, 23530232226,
  23429704766, 23328763505, 23227406462, 23125631635, 23023432478, 22920802362, 22817748329, 22714277506, 22610369282, 22506016798,
  22401236601, 22296021800, 22190374934, 22084317693, 21977814300, 21870857612, 21763450121, 21655599254, 21547292806, 21438528348,
  21329303410, 21219615515, 21109462143, 20998845849, 20887764083, 20776209093, 20664178222, 20551674057, 20438693911, 20325245703,
  20211316052, 20096885970, 19981963397, 19866545448, 19750722817, 19634321200, 19517420880, 19400018842, 19282112031, 19163697348,
  19044771652, 18925331759, 18805374438, 18684890512, 18563882564, 18442347223, 18320281068, 18197680629, 18074542382, 17950856562,
  17826625737, 17701846222, 17576514288, 17450626122, 17324171399, 17197152674, 17069565978, 16941407252, 16812672383, 16683357191,
  16553457428, 16422968774, 16291879910, 16160193304, 16027904413, 15895008613, 15761501199, 15627377384, 15492720070, 15357597628,
  15221828715, 15085422937, 14948360010, 14810634427, 14672255969, 14533203542, 14393471346, 14253148491, 14112133777, 13970421017,
  13828003928, 13684876065, 13541030865, 13396461643, 13251178688, 13105157830, 12958391939, 12810873690, 12662613628, 12513586065,
  12363783201, 12213215735, 12061856719, 11909755335, 11756864714, 11603156589, 11448621944, 11293251489, 11137035715, 10979985720,
  10822070580, 10663280000, 10503603425, 10343029961, 10181570904, 10019192224, 9855882049, 9691628174, 9526452322, 9360325326,
  9193181783, 9025062223, 8855940151, 8685778431, 8514602900, 8342353374, 8169065252, 7994664112, 7819171128, 7642557479,
  7464802312, 7285889685, 7105795290, 6924493613, 6741965720, 6558187935, 6373135715, 6186785289, 5999104298, 5810088652,
  5619682963, 5427855341, 5234572162, 5039797620, 4843493443, 4645619766, 4446132941, 4244987439, 4042133810, 3837530481,
  3631105448, 3422796755, 3212537194, 3000253039, 2785863364, 2569279468, 2350402465, 2129126403, 1905319710, 1678840825,
  1449526877, 1217187258, 981598014, 742485336, 499513864, 252255970, 0]

private def c172_m0 : List Nat :=
[0, 192193800, 383795472, 574805008, 765222401, 955047646, 1144280737, 1332921669, 1520970438, 1708427041,
  1895291475, 2081563737, 2267243826, 2452331742, 2636827484, 2820731052, 3004042447, 3186761672, 3368888729, 3550423621,
  3731366351, 3911716925, 4091475348, 4270641625, 4449215764, 4627197771, 4804587655, 4981385424, 5157591088, 5333204657,
  5508226141, 5682655552, 5856492902, 6029738204, 6202391471, 6374452717, 6545921956, 6716799204, 6887084476, 7056777788,
  7225879158, 7394388603, 7562306141, 7729631790, 7896365570, 8062507500, 8228057600, 8393015890, 8557382392, 8721157127,
  8884340117, 9046931385, 9208930953, 9370338844, 9531155082, 9691379690, 9851012693, 10010054115, 10168503980, 10326362313,
  10483629140, 10640304485, 10796388373, 10951880830, 11106781881, 11261091551, 11414809866, 11567936851, 11720472531, 11872416931,
  12023770075, 12174531989, 12324702696, 12474282221, 12623270587, 12771667818, 12919473936, 13066688964, 13213312924, 13359345836,
  13504787722, 13649638601, 13793898493, 13937567416, 14080645387, 14223132423, 14365028540, 14506333753, 14647048075, 14787171518,
  14926704093, 15065645811, 15203996680, 15341756706, 15478925896, 15615504254, 15751491782, 15886888480, 16021694347, 16155909381,
  16289533576, 16422566925, 16555009418, 16686861045, 16818121791, 16948791639, 17078870571, 17208358565, 17337255597, 17465561639,
  17593276661, 17720400629, 17846933506, 17972875252, 18098225823, 18222985172, 18347153246, 18470729991, 18593715346, 18716109247,
  18837911625, 18959122407, 19079741513, 19199768860, 19319204358, 19438047911, 19556299418, 19673958770, 19791025853, 19907500544,
  20023382714, 20138672225, 20253368931, 20367472675, 20480983310, 20593900698, 20706224709, 20817955221, 20929092123, 21039635315,
  21149584705, 21258940209, 21367701749, 21475869255, 21583442665, 21690421923, 21796806981, 21902597797, 22007794335, 22112396567,
  22216404470, 22319818029, 22422637232, 22524862076, 22626492561, 22727528695, 22827970490, 22927817964, 23027071139, 23125730044,
  23223794711, 23321265179, 23418141492, 23514423697, 23610111847, 23705205998, 23799706210, 23893612548, 23986925081, 24079643879,
  24171769019, 24263300579, 24354238641, 24444583291, 24534334617, 24623492711, 24712057667, 24800029582, 24887408556, 24974194692,
  25060388094, 25145988868, 25230997125, 25315412976, 25399236534, 25482467913, 25565107229, 25647154599, 25728610142, 25809473978,
  25889746229, 25969427016, 26048516462, 26127014690, 26204921825, 26282237991, 26358963314, 26435097918, 26510641928, 26585595470,
  26659958668, 26733731647, 26806914531, 26879507443, 26951510506, 27022923842, 27093747572, 27163981815, 27233626691, 27302682316,
  27371148806, 27439026275, 27506314835, 27573014597, 27639125668, 27704648155, 27769582164, 27833927805, 27897685184, 27960854404,
  28023435566, 28085428765, 28146834095, 28207651644, 28267881498, 28327523739, 28386578448, 28445045698, 28502925560, 28560218098,
  28616923372, 28673041436, 28728572340, 28783516127, 28837872836, 28891642498, 28944825139, 28997420779, 29049429432, 29100851105,
  29151685797, 29201933504, 29251594214, 29300667907, 29349154555, 29397054123, 29444366568, 29491091837, 29537229870, 29582780598,
  29627743942, 29672119813, 29715908114, 29759108737, 29801721565, 29843746469, 29885183310, 29926031940, 29966292197, 30005963907,
  30045046886, 30083540936, 30121445846, 30158761393, 30195487340, 30231623435, 30267169412, 30302124991, 30336489876, 30370263755,
  30403446300, 30436037167, 30468035992, 30499442396, 30530255979, 30560476323, 30590102989, 30619135519, 30647573433, 30675416229,
  30702663381, 30729314339, 30755368528, 30780825347, 30805684167, 30829944331, 30853605152, 30876665912, 30899125860, 30920984211,
  30942240143, 30962892795, 30982941265, 31002384609, 31021221836, 31039451906, 31057073726, 31074086146, 31090487955, 31106277872,
  31121454544, 31136016535, 31149962315, 31163290248, 31175998570, 31188088648, 31199561832, 31210419453, 31220662826, 31230293606,
  31239313595, 31247724037, 31255526158, 31262721142, 31269310179, 31275294442, 31280675086, 31285453249, 31289630024, 31293206514,
  31296183803, 31298562958, 31300345027, 31301531014, 31302121879, 31302118618, 31301522262, 31300333716, 31298553840, 31296183585,
  31293223857, 31289675571, 31285539763, 31280817255, 31275508823, 31269615252, 31263137366, 31256075914, 31248431626, 31240205213,
  31231397368, 31222008765, 31212040090, 31201492008, 31190365137, 31178660075, 31166377432, 31153517799, 31140081809, 31126070014,
  31111482852, 31096320805, 31080584335, 31064274430, 31047391056, 31029934649, 31011905623, 30993304372, 30974131271, 30954386674,
  30934070913, 30913184301, 30891727095, 30869699566, 30847101964, 30823934517, 30800197431, 30775890892, 30751015027, 30725569977,
  30699555861, 30672972777, 30645820798, 30618099938, 30589810225, 30560951664, 30531524237, 30501527902, 30470962592, 30439828216,
  30408124659, 30375851741, 30343009297, 30309597136, 30275615042, 30241062773, 30205940060, 30170247118, 30133984558, 30097151933,
  30059748855, 30021774819, 29983229293, 29944111803, 29904421756, 29864158529, 29823322021, 29781911542, 29739926370, 29697365752,
  29654228901, 29610514997, 29566223185, 29521352676, 29475902544, 29429871827, 29383259526, 29336064710, 29288286304, 29239923193,
  29190974331, 29141438521, 29091314860, 29040602177, 28989299144, 28937404387, 28884916488, 28831833980, 28778155470, 28723879394,
  28669004136, 28613528028, 28557449349, 28500766454, 28443477509, 28385580622, 28327073841, 28267955351, 28208223179, 28147874983,
  28086908669, 28025322003, 27963112547, 27900278028, 27836815835, 27772723580, 27707998455, 27642637791, 27576638767, 27509998459,
  27442713865, 27374781861, 27306199191, 27236962509, 27167068351, 27096513129, 27025293140, 26953404512, 26880843374, 26807605553,
  26733686717, 26659082363, 26583787805, 26507798163, 26431108354, 26353713069, 26275606766, 26196783648, 26117237710, 26036962564,
  25955951497, 25874197446, 25791692959, 25708430158, 25624400695, 25539595695, 25454005719, 25367620617, 25280429477, 25192420502,
  25103580856, 25013896475, 24923351785, 24831929353, 24739609361, 24646367969, 24552742213, 24458730387, 24364330760, 24269541592,
  24174422722, 24079001396, 23983183193, 23886966310, 23790344658, 23693320662, 23595892463, 23498058181, 23399815915, 23301159358,
  23202090961, 23102608763, 23002710783, 22902395019, 22801654925, 22700483872, 22598888902, 22496877142, 22394427981, 22291534560,
  22188213426, 22084457688, 21980269885, 21875671706, 21770627376, 21665129751, 21559181323, 21452789519, 21345942134, 21238636738,
  21130870863, 21022642031, 20913947722, 20804790491, 20695167788, 20585071860, 20474500051, 20363454949, 20251933866, 20139944721,
  20027474133, 19914503114, 19801039604, 19687080718, 19572717150, 19457774596, 19342333339, 19226390364, 19109942616, 18992986996,
  18875520363, 18757539532, 18639041274, 18520016410, 18400467525, 18280391247, 18159784155, 18038642779, 17916963595, 17794736837,
  17671965075, 17548644623, 17424771752, 17300342649, 17175346989, 17049787327, 16923659694, 16796960031, 16669684225, 16541828096,
  16413387396, 16284357805, 16154728004, 16024500461, 15893670633, 15762233896, 15630185545, 15497520793, 15364322541, 15230659162,
  15096349312, 14961402597, 14825798732, 14689532212, 14552612817, 14415019452, 14276746318, 14137882526, 13998326875, 13858073178,
  13717115152, 13575446352, 13433060215, 13289950056, 13146126164, 13001564369, 12856257541, 12710198354, 12563397355, 12415828855,
  12267485054, 12118376651, 11968476698, 11817834377, 11666402819, 11514153757, 11361078175, 11207166783, 11052410072, 10896819140,
  10740363063, 10583031546, 10424814034, 10265699633, 10105699639, 9944780022, 9782928910, 9620134097, 9456417308, 9291749375,
  9126064895, 8959404397, 8791741388, 8623038731, 8453322263, 8282531800, 8110702741, 7937760664, 7763726743, 7588572157,
  7412276053, 7234822488, 7056187156, 6876344542, 6695275711, 6512956989, 6329363832, 6144472469, 5958250540, 5770693956,
  5581747330, 5391378771, 5199554655, 5006239176, 4811394062, 4614979447, 4416951684, 4217265245, 4015870679, 3812726413,
  3607760443, 3400910813, 3192110315, 2981285223, 2768354611, 2553229778, 2335811837, 2115994838, 1893647208, 1668627385,
  1440772500, 1209891943, 975761762, 738108147, 496595738, 250796907, 0]

private def c172_out : List Nat :=
[0, 192181016, 383769940, 574766764, 765171482, 954984089, 1144204579, 1332832947, 1520869190, 1708313305,
  1895165288, 2081425138, 2267092853, 2452168433, 2636651878, 2820543188, 3003842364, 3186549409, 3368664325, 3550187116,
  3731117786, 3911456340, 4091202783, 4270357121, 4448919361, 4626889510, 4804267577, 4981053571, 5157247501, 5332849377,
  5507859210, 5682277012, 5856102795, 6029336572, 6201978357, 6374028163, 6545486005, 6716351899, 6886625860, 7056307905,
  7225398051, 7393896316, 7561802717, 7729117274, 7895840005, 8061970931, 8227510071, 8392457446, 8556813078, 8720576988,
  8883749198, 9046329730, 9208318608, 9369715854, 9530521493, 9690735548, 9850358043, 10009389003, 10167828453, 10325676417,
  10482932921, 10639597989, 10795671647, 10951153921, 11106044836, 11260344417, 11414052690, 11567169680, 11719695412, 11871629912,
  12022973204, 12173725313, 12323886264, 12473456080, 12622434785, 12770822403, 12918618957, 13065824469, 13212438961, 13358462455,
  13503894971, 13648736529, 13792987148, 13936646847, 14079715644, 14222193555, 14364080596, 14505376782, 14646082126, 14786196641,
  14925720338, 15064653227, 15202995317, 15340746615, 15477907126, 15614476855, 15750455804, 15885843974, 16020641363, 16154847969,
  16288463786, 16421488808, 16553923025, 16685766426, 16817018997, 16947680721, 17077751580, 17207231552, 17336120612, 17464418734,
  17592125886, 17719242036, 17845767146, 17971701176, 18097044083, 18221795819, 18345956332, 18469525567, 18592503464, 18714889958,
  18836684981, 18957888459, 19078500314, 19198520461, 19317948810, 19436785267, 19555029729, 19672682089, 19789742231, 19906210034,
  20022085368, 20137368095, 20252058068, 20366155132, 20479659139, 20592569951, 20704887438, 20816611479, 20927741962, 21038278788,
  21148221864, 21257571106, 21366326436, 21474487785, 21582055090, 21689028296, 21795407354, 21901192222, 22006382865, 22110979255,
  22214981368, 22318389189, 22421202707, 22523421918, 22625046823, 22726077429, 22826513749, 22926355800, 23025603604, 23124257190,
  23222316591, 23319781845, 23416652996, 23512930092, 23608613185, 23703702331, 23798197591, 23892099029, 23985406713, 24078120715,
  24170241111, 24261767979, 24352701401, 24443041463, 24532788253, 24621941863, 24710502386, 24798469921, 24885844567, 24972626426,
  25058815602, 25144412202, 25229416337, 25313828118, 25397647657, 25480875069, 25563510469, 25645553975, 25727005705, 25807865779,
  25888134319, 25967811446, 26046897283, 26125391953, 26203295581, 26280608291, 26357330208, 26433461457, 26509002163, 26583952452,
  26658312447, 26732082274, 26805262056, 26877851917, 26949851979, 27021262364, 27092083193, 27162314586, 27231956661, 27301009535,
  27369473324, 27437348142, 27504634101, 27571331311, 27637439880, 27702959914, 27767891520, 27832234807, 27895989881, 27959156845,
  28021735800, 28083726841, 28145130062, 28205945551, 28266173393, 28325813672, 28384866467, 28443331852, 28501209897, 28558500666,
  28615204219, 28671320611, 28726849890, 28781792101, 28836147281, 28889915462, 28943096670, 28995690924, 29047698238, 29099118619,
  29149952067, 29200198577, 29249858137, 29298930727, 29347416319, 29395314878, 29442626360, 29489350713, 29535487877, 29581037782,
  29626000349, 29670375489, 29714163105, 29757363090, 29799975325, 29841999682, 29883436022, 29924284196, 29964544042, 30004215388,
  30043298048, 30081791823, 30119696504, 30157011866, 30193737673, 30229873673, 30265419600, 30300375173, 30334740097, 30368514059,
  30401696732, 30434287770, 30466286811, 30497693474, 30528507360, 30558728051, 30588355108, 30617388072, 30645826463, 30673669779,
  30700917494, 30727569058, 30753623896, 30779081407, 30803940962, 30828201904, 30851863545, 30874925168, 30897386022, 30919245320,
  30940502241, 30961155924, 30981205467, 31000649926, 31019488309, 31037719577, 31055342636, 31072356337, 31088759467, 31104550747,
  31119728823, 31134292258, 31148239523, 31161568982, 31174278870, 31186370554, 31197845384, 31208704692, 31218949791, 31228582336,
  31237604129, 31246016414, 31253820417, 31261017321, 31267608316, 31273594575, 31278977253, 31283757487, 31287936372, 31291515008,
  31294494480, 31296875854, 31298660179, 31299848458, 31300441652, 31300440755, 31299846799, 31298660688, 31296883282, 31294515533,
  31291558345, 31288012634, 31283879436, 31279159572, 31273853817, 31267962957, 31261487816, 31254429143, 31246787667, 31238564099,
  31229759132, 31220373439, 31210407706, 31199862599, 31188738735, 31177036712, 31164757140, 31151900609, 31138467752, 31124459121,
  31109875155, 31094716334, 31078983121, 31062676503, 31045796447, 31028343387, 31010317738, 30991719895, 30972550231, 30952809100,
  30932496834, 30911613746, 30890160093, 30868136146, 30845542154, 30822378345, 30798644926, 30774342082, 30749469940, 30724028641,
  30698018304, 30671439025, 30644290879, 30616573878, 30588288052, 30559433405, 30530009918, 30500017549, 30469456232, 30438325875,
  30406626363, 30374357516, 30341519169, 30308111130, 30274133184, 30239585088, 30204466573, 30168777854, 30132519542, 30095691189,
  30058292407, 30020322692, 29981781511, 29942668391, 29902982738, 29862723929, 29821891862, 29780485847, 29738505163, 29695949056,
  29652816740, 29609107393, 29564820161, 29519954255, 29474508748, 29428482679, 29381875049, 29334684926, 29286911235, 29238552860,
  29189608756, 29140077726, 29089958867, 29039251007, 28987952818, 28936062927, 28883579915, 28830502315, 28776828734, 28722557607,
  28667687319, 28612216201, 28556142533, 28499464669, 28442180775, 28384288959, 28325787269, 28266673890, 28206946848, 28146603801,
  28085642657, 28024061180, 27961856932, 27899027640, 27835570693, 27771483703, 27706763861, 27641408499, 27575414796, 27508779827,
  27441500590, 27373573961, 27304996685, 27235765415, 27165876686, 27095326912, 27024112388, 26952229243, 26879673605, 26806441302,
  26732528001, 26657929199, 26582640210, 26506656154, 26429971948, 26352582283, 26274481617, 26195664152, 26116123884, 26035854424,
  25954849059, 25873100726, 25790601973, 25707344923, 25623321226, 25538522008, 25452937830, 25366558542, 25279373231, 25191370101,
  25102536315, 25012857809, 24922319010, 24830902484, 24738588413, 24645352957, 24551733136, 24457727246, 24363333555, 24268550323,
  24173437389, 24078021999, 23982209731, 23885998783, 23789383067, 23692365007, 23594942744, 23497114397, 23398878067, 23300227446,
  23201164984, 23101688722, 23001796677, 22901486848, 22800752690, 22699587573, 22597998539, 22495992715, 22393549490, 22290662005,
  22187346807, 22083597005, 21979415137, 21874822894, 21769784500, 21664292811, 21558350319, 21451964451, 21345123002, 21237823542,
  21130063603, 21021840707, 20913152334, 20804001038, 20694384271, 20584294279, 20473728406, 20362689240, 20251174092, 20139190883,
  20026726230, 19913761147, 19800303572, 19686350622, 19571992989, 19457056370, 19341621049, 19225684010, 19109242198, 18992292514,
  18874831817, 18756856922, 18638364600, 18519345672, 18399802723, 18279732381, 18159131225, 18037995784, 17916322536, 17794101714,
  17671335887, 17548021371, 17424154435, 17299731268, 17174741543, 17049187816, 16923066119, 16796372391, 16669102520, 16541252327,
  16412817563, 16283793908, 16154170043, 16023948436, 15893124544, 15761693743, 15629651328, 15496992512, 15363800196, 15230142753,
  15095838838, 14960898059, 14825300130, 14689039545, 14552126085, 14414538656, 14276271458, 14137413601, 13997863886, 13857616125,
  13716664035, 13575001171, 13432620970, 13289516746, 13145698790, 13001142931, 12855842038, 12709788787, 12562993724, 12415431160,
  12267093295, 12117990828, 11968096810, 11817460425, 11666034803, 11513791677, 11360722030, 11206816573, 11052065798, 10896480802,
  10740030661, 10582705080, 10424493504, 10265385038, 10105390979, 9944477298, 9782632122, 9619843245, 9456132392, 9291470394,
  9125791850, 8959137288, 8791480215, 8622783494, 8453072962, 8282288435, 8110465311, 7937529170, 7763501185, 7588352535,
  7412062366, 7234614737, 7055985340, 6876148662, 6695085767, 6512772980, 6329185759, 6144300332, 5958084339, 5770533691,
  5581593000, 5391230377, 5199412196, 5006102653, 4811263474, 4614854795, 4416832968, 4217152465, 4015763835, 3812625505,
  3607665471, 3400821777, 3192027215, 2981208059, 2768283383, 2553164486, 2335752481, 2115941417, 1893599723, 1668585836,
  1440736886, 1209862265, 975738019, 738090340, 496583867, 250790972, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 646 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 516 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105424476 106241720 1000000 tailC_130_1024 516 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 367884682157 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    367884682157 * 817244 ^ 120 ≤ 12 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 12 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 646, (runPrimalTours 646 130 1024 120 (gsInitList180 646)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 646) (b := 130) (epsP := 1024) (s_sub_b := 516) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105424476) (bp := 106241720) (p := 817244) (q := 1000000)
    (D := 1000000000) (A := 367884682157) (B := 12) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 646 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 477) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 646 170 44000 9 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 476) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 646 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 475) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 646 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 474) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 646 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 474) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 646 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 646 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 646 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 646 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 646 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 646 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 646 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 646 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 192176648 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 646 W14_D_FIN W14_EPS_172 (runCone 646 w14OuterCone c172_out) = 192176648 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 192176648 D24 (3071422 * 3071422) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 646 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 646 646 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 646 646 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 646, (gsSchedUQ24_180 646 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 646 w14OuterStages = (runPrimalTours 646 172 W14_EPS_172 17 (runPrimalTours 646 171 W14_EPS_172 1 (runPrimalTours 646 170 W14_EPS_172 9 (runPrimalTours 646 169 W14_EPS_172 1 (runPrimalTours 646 130 W14_EPS_PRE 120 (gsInitList180 646)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 646 w14OuterStages = (runPrimalTours 646 172 44000 17 (runPrimalTours 646 171 44000 1 (runPrimalTours 646 170 44000 9 (runPrimalTours 646 169 44000 1 (runPrimalTours 646 130 1024 120 (gsInitList180 646)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 646, (runPrimalTours 646 169 44000 1 (runPrimalTours 646 130 1024 120 (gsInitList180 646))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 646, (runPrimalTours 646 170 44000 9 (runPrimalTours 646 169 44000 1 (runPrimalTours 646 130 1024 120 (gsInitList180 646)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h1 r hr
  have h3 : ∀ r ≤ 646, (runPrimalTours 646 171 44000 1 (runPrimalTours 646 170 44000 9 (runPrimalTours 646 169 44000 1 (runPrimalTours 646 130 1024 120 (gsInitList180 646))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 646 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 646) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 646) (le_refl 646)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 646) (le_refl 646)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 192176648 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 646 W14_D_FIN W14_EPS_172
            (runCone 646 w14OuterCone (gsSchedUQ24_180 646 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 646 W14_D_FIN W14_EPS_172 (runCone 646 w14OuterCone c172_out) := hmono_n
      _ = 192176648 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((192176648 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3071422 * 3071422 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
