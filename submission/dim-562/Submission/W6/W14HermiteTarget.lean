import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 562` Hermite Multiplier (`gamma = 1473292 / 10000 = 147.329200`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x2 -> 170x5 -> 171x2 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `167525205` (`gamma_exact = 147.324873 <= 147.329200`).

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
def W14_GAMMA_NUM : Nat := 1473292
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 5 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1417023168, 2828994560, 4235914176, 5637782016, 7034598080, 8426362368, 9813074880, 11194735616, 12571344576,
  13942901760, 15309407168, 16670860800, 18027262656, 19378612736, 20724911040, 22066157568, 23402352320, 24733495296, 26059586496,
  27380625920, 28696613568, 30007549440, 31313433536, 32614265856, 33910046400, 35200775168, 36486452160, 37767077376, 39042650816,
  40313172480, 41578642368, 42839060480, 44094426816, 45344741376, 46590004160, 47830215168, 49065374400, 50295481856, 51520537536,
  52740541440, 53955493568, 55165393920, 56370242496, 57570039296, 58764784320, 59954477568, 61139119040, 62318708736, 63493246656,
  64662732800, 65827167168, 66986549760, 68140880576, 69290159616, 70434386880, 71573562368, 72707686080, 73836758016, 74960778176,
  76079746560, 77193663168, 78302528000, 79406341056, 80505102336, 81598811840, 82687469568, 83771075520, 84849629696, 85923132096,
  86991582720, 88054981568, 89113328640, 90166623936, 91214867456, 92258059200, 93296199168, 94329287360, 95357323776, 96380308416,
  97398241280, 98411122368, 99418951680, 100421729216, 101419454976, 102412128960, 103399751168, 104382321600, 105359840256, 106332307136,
  107299722240, 108262085568, 109219397120, 110171656896, 111118864896, 112061021120, 112998125568, 113930178240, 114857179136, 115779128256,
  116696025600, 117607871168, 118514664960, 119416406976, 120313097216, 121204735680, 122091322368, 122972857280, 123849340416, 124720771776,
  125587151360, 126448479168, 127304755200, 128155979456, 129002151936, 129843272640, 130679341568, 131510358720, 132336324096, 133157237696,
  133973099520, 134783909568, 135589667840, 136390374336, 137186029056, 137976632000, 138762183168, 139542682560, 140318130176, 141088526016,
  141853870080, 142614162368, 143369402880, 144119591616, 144864728576, 145604813760, 146339847168, 147069828800, 147794758656, 148514636736,
  149229463040, 149939237568, 150643960320, 151343631296, 152038250496, 152727817920, 153412333568, 154091797440, 154766209536, 155435569856,
  156099878400, 156759135168, 157413340160, 158062493376, 158706594816, 159345644480, 159979642368, 160608588480, 161232482816, 161851325376,
  162465116160, 163073855168, 163677542400, 164276177856, 164869761536, 165458293440, 166041773568, 166620201920, 167193578496, 167761903296,
  168325176320, 168883397568, 169436567040, 169984684736, 170527750656, 171065764800, 171598727168, 172126637760, 172649496576, 173167303616,
  173680058880, 174187762368, 174690414080, 175188014016, 175680562176, 176168058560, 176650503168, 177127896000, 177600237056, 178067526336,
  178529763840, 178986949568, 179439083520, 179886165696, 180328196096, 180765174720, 181197101568, 181623976640, 182045799936, 182462571456,
  182874291200, 183280959168, 183682575360, 184079139776, 184470652416, 184857113280, 185238522368, 185614879680, 185986185216, 186352438976,
  186713640960, 187069791168, 187420889600, 187766936256, 188107931136, 188443874240, 188774765568, 189100605120, 189421392896, 189737128896,
  190047813120, 190353445568, 190654026240, 190949555136, 191240032256, 191525457600, 191805831168, 192081152960, 192351422976, 192616641216,
  192876807680, 193131922368, 193381985280, 193626996416, 193866955776, 194101863360, 194331719168, 194556523200, 194776275456, 194990975936,
  195200624640, 195405221568, 195604766720, 195799260096, 195988701696, 196173091520, 196352429568, 196526715840, 196695950336, 196860133056,
  197019264000, 197173343168, 197322370560, 197466346176, 197605270016, 197739142080, 197867962368, 197991730880, 198110447616, 198224112576,
  198332725760, 198436287168, 198534796800, 198628254656, 198716660736, 198800015040, 198878317568, 198951568320, 199019767296, 199082914496,
  199141009920, 199194053568, 199242045440, 199284985536, 199322873856, 199355710400, 199383495168, 199406228160, 199423909376, 199436538816,
  199444116480, 199446642368, 199444116480, 199436538816, 199423909376, 199406228160, 199383495168, 199355710400, 199322873856, 199284985536,
  199242045440, 199194053568, 199141009920, 199082914496, 199019767296, 198951568320, 198878317568, 198800015040, 198716660736, 198628254656,
  198534796800, 198436287168, 198332725760, 198224112576, 198110447616, 197991730880, 197867962368, 197739142080, 197605270016, 197466346176,
  197322370560, 197173343168, 197019264000, 196860133056, 196695950336, 196526715840, 196352429568, 196173091520, 195988701696, 195799260096,
  195604766720, 195405221568, 195200624640, 194990975936, 194776275456, 194556523200, 194331719168, 194101863360, 193866955776, 193626996416,
  193381985280, 193131922368, 192876807680, 192616641216, 192351422976, 192081152960, 191805831168, 191525457600, 191240032256, 190949555136,
  190654026240, 190353445568, 190047813120, 189737128896, 189421392896, 189100605120, 188774765568, 188443874240, 188107931136, 187766936256,
  187420889600, 187069791168, 186713640960, 186352438976, 185986185216, 185614879680, 185238522368, 184857113280, 184470652416, 184079139776,
  183682575360, 183280959168, 182874291200, 182462571456, 182045799936, 181623976640, 181197101568, 180765174720, 180328196096, 179886165696,
  179439083520, 178986949568, 178529763840, 178067526336, 177600237056, 177127896000, 176650503168, 176168058560, 175680562176, 175188014016,
  174690414080, 174187762368, 173680058880, 173167303616, 172649496576, 172126637760, 171598727168, 171065764800, 170527750656, 169984684736,
  169436567040, 168883397568, 168325176320, 167761903296, 167193578496, 166620201920, 166041773568, 165458293440, 164869761536, 164276177856,
  163677542400, 163073855168, 162465116160, 161851325376, 161232482816, 160608588480, 159979642368, 159345644480, 158706594816, 158062493376,
  157413340160, 156759135168, 156099878400, 155435569856, 154766209536, 154091797440, 153412333568, 152727817920, 152038250496, 151343631296,
  150643960320, 149939237568, 149229463040, 148514636736, 147794758656, 147069828800, 146339847168, 145604813760, 144864728576, 144119591616,
  143369402880, 142614162368, 141853870080, 141088526016, 140318130176, 139542682560, 138762183168, 137976632000, 137186029056, 136390374336,
  135589667840, 134783909568, 133973099520, 133157237696, 132336324096, 131510358720, 130679341568, 129843272640, 129002151936, 128155979456,
  127304755200, 126448479168, 125587151360, 124720771776, 123849340416, 122972857280, 122091322368, 121204735680, 120313097216, 119416406976,
  118514664960, 117607871168, 116696025600, 115779128256, 114857179136, 113930178240, 112998125568, 112061021120, 111118864896, 110171656896,
  109219397120, 108262085568, 107299722240, 106332307136, 105359840256, 104382321600, 103399751168, 102412128960, 101419454976, 100421729216,
  99418951680, 98411122368, 97398241280, 96380308416, 95357323776, 94329287360, 93296199168, 92258059200, 91214867456, 90166623936,
  89113328640, 88054981568, 86991582720, 85923132096, 84849629696, 83771075520, 82687469568, 81598811840, 80505102336, 79406341056,
  78302528000, 77193663168, 76079746560, 74960778176, 73836758016, 72707686080, 71573562368, 70434386880, 69290159616, 68140880576,
  66986549760, 65827167168, 64662732800, 63493246656, 62318708736, 61139119040, 59954477568, 58764784320, 57570039296, 56370242496,
  55165393920, 53955493568, 52740541440, 51520537536, 50295481856, 49065374400, 47830215168, 46590004160, 45344741376, 44094426816,
  42839060480, 41578642368, 40313172480, 39042650816, 37767077376, 36486452160, 35200775168, 33910046400, 32614265856, 31313433536,
  30007549440, 28696613568, 27380625920, 26059586496, 24733495296, 23402352320, 22066157568, 20724911040, 19378612736, 18027262656,
  16670860800, 15309407168, 13942901760, 12571344576, 11194735616, 9813074880, 8426362368, 7034598080, 5637782016, 4235914176,
  2828994560, 1417023168, 0]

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
[0, 202834450, 404949395, 606344841, 807020796, 1006977266, 1206214259, 1404731781, 1602529840, 1799608444,
  1995967600, 2191607317, 2386527602, 2580728463, 2774209908, 2966971946, 3159014584, 3350337830, 3540941693, 3730826180,
  3919991300, 4108437060, 4296163467, 4483170529, 4669458254, 4855026648, 5039875717, 5224005468, 5407415907, 5590107039,
  5772078869, 5953331401, 6133864639, 6313678587, 6492773246, 6671148619, 6848804706, 7025741507, 7201959021, 7377457246,
  7552236179, 7726295815, 7899636149, 8072257173, 8244158879, 8415341257, 8585804294, 8755547977, 8924572291, 9092877219,
  9260462744, 9427328847, 9593475509, 9758902710, 9923610428, 10087598642, 10250867331, 10413416472, 10575246042, 10736356020,
  10896746383, 11056417108, 11215368173, 11373599556, 11531111236, 11687903192, 11843975403, 11999327849, 12153960511, 12307873370,
  12461066408, 12613539609, 12765292956, 12916326434, 13066640030, 13216233730, 13365107522, 13513261396, 13660695342, 13807409352,
  13953403419, 14098677537, 14243231702, 14387065911, 14530180162, 14672574455, 14814248791, 14955203172, 15095437603, 15234952089,
  15373746637, 15511821256, 15649175956, 15785810748, 15921725646, 16056920665, 16191395821, 16325151131, 16458186614, 16590502291,
  16722098184, 16852974316, 16983130712, 17112567397, 17241284399, 17369281745, 17496559466, 17623117591, 17748956153, 17874075184,
  17998474717, 18122154787, 18245115430, 18367356681, 18488878577, 18609681156, 18729764456, 18849128515, 18967773373, 19085699069,
  19202905642, 19319393132, 19435161580, 19550211025, 19664541507, 19778153065, 19891045739, 20003219568, 20114674590, 20225410843,
  20335428364, 20444727190, 20553307355, 20661168894, 20768311840, 20874736224, 20980442076, 21085429424, 21189698295, 21293248714,
  21396080703, 21498194282, 21599589469, 21700266279, 21800224724, 21899464813, 21997986552, 22095789944, 22192874987, 22289241677,
  22384890005, 22479819958, 22574031518, 22667524662, 22760299362, 22852355585, 22943693293, 23034312440, 23124212976, 23213394843,
  23301857976, 23389602303, 23476627744, 23562934210, 23648521605, 23733389822, 23817538745, 23900968248, 23983678194, 24065668434,
  24146938806, 24227489136, 24307319236, 24386428901, 24464817911, 24542486027, 24619433030, 24695658717, 24771162904, 24845945422,
  24920006119, 24993344858, 25065961523, 25137856009, 25209028225, 25279478095, 25349205557, 25418210562, 25486493075, 25554053074,
  25620890549, 25687005502, 25752397946, 25817067907, 25881015420, 25944240533, 26006743302, 26068523793, 26129582082, 26189918255,
  26249532405, 26308424634, 26366595052, 26424043776, 26480770931, 26536776649, 26592061069, 26646624335, 26700466597, 26753588011,
  26805988739, 26857668945, 26908628800, 26958868479, 27008388159, 27057188022, 27105268257, 27152629067, 27199270655, 27245193225,
  27290396983, 27334882135, 27378648887, 27421697446, 27464028016, 27505640807, 27546536027, 27586713882, 27626174575, 27664918307,
  27702945276, 27740255677, 27776849701, 27812727535, 27847889362, 27882335360, 27916065703, 27949080559, 27981380090, 28012964452,
  28043833796, 28073988267, 28103428004, 28132153138, 28160163792, 28187460079, 28214042103, 28239909960, 28265063735, 28289503501,
  28313229322, 28336241249, 28358539323, 28380123570, 28400994006, 28421150630, 28440593431, 28459322384, 28477337445, 28494638557,
  28511225646, 28527098619, 28542257369, 28556701767, 28570431669, 28583446908, 28595747298, 28607332633, 28618202683, 28628357196,
  28637795897, 28646518486, 28654524637, 28661813998, 28668386190, 28674240804, 28679377402, 28683795517, 28687494648, 28690474262,
  28692733789, 28694272623, 28695090119, 28695185592, 28694558316, 28693207520, 28691132386, 28688332049, 28684805592, 28680552044,
  28675570377, 28669859502, 28663418265, 28656245443, 28648339740, 28639699782, 28630324110, 28620211172, 28609359317, 28597766785,
  28585431693, 28572352025, 28558525611, 28543950107, 28528622959, 28512546289, 28495722265, 28478152935, 28459840186, 28440785950,
  28420992123, 28400461284, 28379194651, 28357194051, 28334461273, 28310998070, 28286806155, 28261887207, 28236242865, 28209874732,
  28182784328, 28154973180, 28126442779, 28097194578, 28067229991, 28036550395, 28005157080, 27973051348, 27940234461, 27906707644,
  27872472082, 27837528872, 27801879122, 27765523901, 27728464239, 27690701126, 27652235513, 27613068310, 27573200388, 27532632523,
  27491365506, 27449400084, 27406736965, 27363376815, 27319320258, 27274568551, 27229123467, 27182985370, 27136154696, 27088631722,
  27040416680, 26991509875, 26941911448, 26891621494, 26840640793, 26788969341, 26736607086, 26683553928, 26629809719, 26575374261,
  26520247306, 26464428688, 26407918056, 26350715006, 26292819083, 26234229914, 26174946933, 26114969518, 26054297135, 25992929046,
  25930864897, 25868103976, 25804645360, 25740488064, 25675631038, 25610073168, 25543813433, 25476850583, 25409183299, 25340810190,
  25271729793, 25201940742, 25131441420, 25060230133, 24988305104, 24915664739, 24842307230, 24768230281, 24693431926, 24617910010,
  24541662109, 24464686016, 24386979080, 24308538941, 24229362686, 24149447586, 24068790714, 23987389003, 23905239289, 23822338244,
  23738682371, 23654268054, 23569091522, 23483148847, 23396435946, 23308948521, 23220682274, 23131632516, 23041794349, 22951162655,
  22859732079, 22767497014, 22674451591, 22580589650, 22485904729, 22390390037, 22294038516, 22196842609, 22098794343, 21999885290,
  21900106521, 21799448555, 21697901304, 21595454000, 21492095144, 21387812320, 21282592120, 21176419994, 21069280046, 20961154789,
  20852024782, 20741868180, 20630660074, 20518370766, 20405605810, 20292373128, 20178659341, 20064445464, 19949739440, 19834538387,
  19718933001, 19602748981, 19486066614, 19368882887, 19251194748, 19132999101, 19014292809, 18895072689, 18775335516, 18655072114,
  18534285071, 18412971018, 18291126539, 18168748166, 18045832379, 17922369417, 17798361852, 17673806002, 17548698143, 17423034465,
  17296804647, 17170011248, 17042650304, 16914717759, 16786209506, 16657121368, 16527449103, 16397188394, 16266327927, 16134870176,
  16002810602, 15870144586, 15736867428, 15602974347, 15468548249, 15333657512, 15198120798, 15061947719, 14925117996, 14787626128,
  14649481903, 14510664233, 14371167325, 14231080295, 14090301951, 13948826112, 13806646502, 13663756683, 13520150100, 13375820075,
  13230776906, 13084996431, 12938471528, 12791194881, 12643177045, 12494392339, 12344832974, 12194509658, 12043395453, 11891539552,
  11738895095, 11585433828, 11431146745, 11276024568, 11120057801, 10963257554, 10805592916, 10647053605, 10487629081, 10327308463,
  10166103063, 10003978866, 9840924017, 9676926327, 9512007538, 9346138500, 9179253830, 9011394076, 8842532766, 8672632785,
  8501719992, 8329734227, 8156710914, 7982575658, 7807349659, 7631004126, 7453518237, 7274876081, 7095053385, 6914024672,
  6731771044, 6548268867, 6363493642, 6177421644, 5990020562, 5801286360, 5611163707, 5419620774, 5226624002, 5032137658,
  4836123548, 4638541891, 4439349132, 4238499846, 4035944694, 3831642230, 3625520590, 3417517976, 3207567359, 2995595217,
  2781520861, 2565255865, 2346701669, 2125752711, 1902277898, 1676136264, 1447165707, 1215176641, 979946545, 741203759,
  498616504, 251764315, 0]

private def eVec130 : List Nat :=
[0, 7978036, 15933695, 23866778, 31777086, 39664424, 47528594, 55369403, 63186659, 70980169,
  78749744, 86495194, 94216331, 101912970, 109584925, 117232013, 124854051, 132450858, 140022255, 147568063,
  155088104, 162582204, 170050188, 177491882, 184907115, 192295716, 199657517, 206992348, 214300045, 221580442,
  228833374, 236058679, 243256197, 250425767, 257567231, 264680432, 271765213, 278821420, 285848900, 292847501,
  299817073, 306757466, 313668532, 320550125, 327402099, 334224310, 341016616, 347778875, 354510948, 361212695,
  367883980, 374524666, 381134620, 387713707, 394261795, 400778755, 407264458, 413718775, 420141581, 426532750,
  432892159, 439219686, 445515211, 451778613, 458009777, 464208584, 470374920, 476508672, 482609728, 488677976,
  494713309, 500715617, 506684794, 512620737, 518523340, 524392503, 530228125, 536030106, 541798349, 547532758,
  553233237, 558899694, 564532036, 570130174, 575694017, 581223479, 586718473, 592178914, 597604719, 602995807,
  608352096, 613673507, 618959964, 624211389, 629427708, 634608848, 639754736, 644865302, 649940476, 654980192,
  659984382, 664952981, 669885926, 674783154, 679644605, 684470220, 689259939, 694013706, 698731466, 703413164,
  708058748, 712668167, 717241370, 721778309, 726278936, 730743205, 735171072, 739562492, 743917424, 748235827,
  752517662, 756762889, 760971473, 765143377, 769278567, 773377009, 777438672, 781463525, 785451539, 789402684,
  793316936, 797194266, 801034652, 804838069, 808604496, 812333912, 816026296, 819681630, 823299897, 826881081,
  830425167, 833932139, 837401987, 840834698, 844230262, 847588668, 850909910, 854193980, 857440872, 860650580,
  863823102, 866958434, 870056574, 873117523, 876141280, 879127846, 882077225, 884989420, 887864436, 890702278,
  893502952, 896266467, 898992831, 901682054, 904334146, 906949119, 909526985, 912067758, 914571453, 917038085,
  919467670, 921860225, 924215770, 926534322, 928815902, 931060531, 933268232, 935439029, 937572949, 939670020,
  941730273, 943753738, 945740449, 947690441, 949603751, 951480418, 953320480, 955123980, 956890961, 958621466,
  960315543, 961973238, 963594599, 965179678, 966728527, 968241196, 969717743, 971158221, 972562687, 973931200,
  975263820, 976560606, 977821620, 979046926, 980236588, 981390670, 982509239, 983592363, 984640110, 985652549,
  986629751, 987571787, 988478731, 989350655, 990187634, 990989744, 991757060, 992489660, 993187622, 993851024,
  994479947, 995074471, 995634677, 996160648, 996652466, 997110215, 997533980, 997923845, 998279896, 998602220,
  998890904, 999146035, 999367703, 999555996, 999711004, 999832817, 999921527, 999977224, 1000000000, 999989948,
  999947162, 999871734, 999763758, 999623330, 999450544, 999245496, 999008281, 998738996, 998437738, 998104604,
  997739691, 997343098, 996914922, 996455263, 995964219, 995441890, 994888375, 994303775, 993688190, 993041721,
  992364468, 991656532, 990918016, 990149020, 989349648, 988520000, 987660179, 986770289, 985850431, 984900709,
  983921226, 982912086, 981873392, 980805247, 979707757, 978581024, 977425152, 976240247, 975026413, 973783753,
  972512374, 971212378, 969883872, 968526961, 967141748, 965728339, 964286840, 962817355, 961319990, 959794849,
  958242038, 956661663, 955053829, 953418640, 951756202, 950066622, 948350003, 946606451, 944836071, 943038970,
  941215251, 939365020, 937488383, 935585443, 933656307, 931701176, 929720250, 927713726, 925681803, 923624676,
  921542537, 919435581, 917303997, 915147975, 912967704, 910763369, 908535156, 906283248, 904007828, 901709076,
  899387172, 897042295, 894674620, 892284324, 889871579, 887436560, 884979437, 882500380, 879999558, 877477138,
  874933287, 872368170, 869781949, 867174788, 864546847, 861898286, 859229264, 856539939, 853830466, 851101000,
  848351695, 845582705, 842794179, 839986269, 837159124, 834312891, 831447718, 828563749, 825661131, 822740005,
  819800515, 816842802, 813867006, 810873266, 807861720, 804832505, 801785757, 798721610, 795640200, 792541658,
  789426116, 786293705, 783144555, 779978794, 776796551, 773597952, 770383123, 767152188, 763905273, 760642498,
  757363988, 754069862, 750760241, 747435243, 744094988, 740739593, 737369173, 733983845, 730583724, 727168922,
  723739554, 720295730, 716837563, 713365162, 709878638, 706378098, 702863651, 699335403, 695793461, 692237930,
  688668915, 685086519, 681490845, 677881995, 674260071, 670625173, 666977402, 663316855, 659643632, 655957830,
  652259545, 648548874, 644825912, 641090753, 637343492, 633584221, 629813033, 626030019, 622235271, 618428878,
  614610931, 610781518, 606940727, 603088646, 599225362, 595350960, 591465527, 587569148, 583661905, 579743884,
  575815167, 571875835, 567925972, 563965658, 559994973, 556013996, 552022809, 548021487, 544010111, 539988757,
  535957501, 531916420, 527865590, 523805086, 519744582, 515684078, 511623574, 507563070, 503502566, 499442062,
  495381558, 491321054, 487260550, 483200046, 479139542, 475079038, 471018534, 466958030, 462897526, 458837022,
  454776518, 450716014, 446655510, 442595006, 438534502, 434473998, 430413494, 426352990, 422292486, 418231982,
  414171478, 410110974, 406050470, 401989966, 397929462, 393868958, 389808454, 385747950, 381687446, 377626942,
  373566438, 369505934, 365445430, 361384926, 357324422, 353263918, 349203414, 345142910, 341082406, 337021902,
  332961398, 328900894, 324840390, 320779886, 316719382, 312658878, 308598374, 304537870, 300477366, 296416862,
  292356358, 288295854, 284235350, 280174845, 276114340, 272053835, 267993330, 263932825, 259872320, 255811815,
  251751310, 247690805, 243630300, 239569795, 235509290, 231448785, 227388280, 223327775, 219267270, 215206765,
  211146260, 207085755, 203025250, 198964745, 194904240, 190843735, 186783230, 182722725, 178662220, 174601715,
  170541210, 166480705, 162420200, 158359695, 154299190, 150238685, 146178180, 142117675, 138057170, 133996665,
  129936160, 125875655, 121815150, 117754645, 113694140, 109633635, 105573130, 101512625, 97452120, 93391615,
  89331110, 85270605, 81210100, 77149595, 73089090, 69028585, 64968080, 60907575, 56847070, 52786565,
  48726060, 44665555, 40605050, 36544545, 32484040, 28423535, 24363030, 20302525, 16242020, 12181515,
  8121010, 4060505, 0]

private def u130 : List Nat :=
[0, 202834451, 404949396, 606344842, 807020797, 1006977267, 1206214260, 1404731782, 1602529841, 1799608445,
  1995967601, 2191607318, 2386527603, 2580728464, 2774209909, 2966971947, 3159014585, 3350337831, 3540941694, 3730826181,
  3919991301, 4108437061, 4296163468, 4483170530, 4669458255, 4855026649, 5039875718, 5224005469, 5407415908, 5590107040,
  5772078870, 5953331402, 6133864640, 6313678588, 6492773247, 6671148620, 6848804707, 7025741508, 7201959022, 7377457247,
  7552236180, 7726295816, 7899636150, 8072257174, 8244158880, 8415341258, 8585804295, 8755547978, 8924572292, 9092877220,
  9260462745, 9427328848, 9593475510, 9758902711, 9923610429, 10087598643, 10250867332, 10413416473, 10575246043, 10736356021,
  10896746384, 11056417109, 11215368174, 11373599557, 11531111237, 11687903193, 11843975404, 11999327850, 12153960512, 12307873371,
  12461066409, 12613539610, 12765292957, 12916326435, 13066640031, 13216233731, 13365107523, 13513261397, 13660695343, 13807409353,
  13953403420, 14098677538, 14243231703, 14387065912, 14530180163, 14672574456, 14814248792, 14955203173, 15095437604, 15234952090,
  15373746638, 15511821257, 15649175957, 15785810749, 15921725647, 16056920666, 16191395822, 16325151132, 16458186615, 16590502292,
  16722098185, 16852974317, 16983130713, 17112567398, 17241284400, 17369281746, 17496559467, 17623117592, 17748956154, 17874075185,
  17998474718, 18122154788, 18245115431, 18367356682, 18488878578, 18609681157, 18729764457, 18849128516, 18967773374, 19085699070,
  19202905643, 19319393133, 19435161581, 19550211026, 19664541508, 19778153066, 19891045740, 20003219569, 20114674591, 20225410844,
  20335428365, 20444727191, 20553307356, 20661168895, 20768311841, 20874736225, 20980442077, 21085429425, 21189698296, 21293248715,
  21396080704, 21498194283, 21599589470, 21700266280, 21800224725, 21899464814, 21997986553, 22095789945, 22192874988, 22289241678,
  22384890006, 22479819959, 22574031519, 22667524663, 22760299363, 22852355586, 22943693294, 23034312441, 23124212977, 23213394844,
  23301857977, 23389602304, 23476627745, 23562934211, 23648521606, 23733389823, 23817538746, 23900968249, 23983678195, 24065668435,
  24146938807, 24227489137, 24307319237, 24386428902, 24464817912, 24542486028, 24619433031, 24695658718, 24771162905, 24845945423,
  24920006120, 24993344859, 25065961524, 25137856010, 25209028226, 25279478096, 25349205558, 25418210563, 25486493076, 25554053075,
  25620890550, 25687005503, 25752397947, 25817067908, 25881015421, 25944240534, 26006743303, 26068523794, 26129582083, 26189918256,
  26249532406, 26308424635, 26366595053, 26424043777, 26480770932, 26536776650, 26592061070, 26646624336, 26700466598, 26753588012,
  26805988740, 26857668946, 26908628801, 26958868480, 27008388160, 27057188023, 27105268258, 27152629068, 27199270656, 27245193226,
  27290396984, 27334882136, 27378648888, 27421697447, 27464028017, 27505640808, 27546536028, 27586713883, 27626174576, 27664918308,
  27702945277, 27740255678, 27776849702, 27812727536, 27847889363, 27882335361, 27916065704, 27949080560, 27981380091, 28012964453,
  28043833797, 28073988268, 28103428005, 28132153139, 28160163793, 28187460080, 28214042104, 28239909961, 28265063736, 28289503502,
  28313229323, 28336241250, 28358539324, 28380123571, 28400994007, 28421150631, 28440593432, 28459322385, 28477337446, 28494638558,
  28511225647, 28527098620, 28542257370, 28556701768, 28570431670, 28583446909, 28595747299, 28607332634, 28618202684, 28628357197,
  28637795898, 28646518487, 28654524638, 28661813999, 28668386191, 28674240805, 28679377403, 28683795518, 28687494649, 28690474263,
  28692733790, 28694272624, 28695090120, 28695185593, 28694558317, 28693207521, 28691132387, 28688332050, 28684805593, 28680552045,
  28675570378, 28669859503, 28663418266, 28656245444, 28648339741, 28639699783, 28630324111, 28620211173, 28609359318, 28597766786,
  28585431694, 28572352026, 28558525612, 28543950108, 28528622960, 28512546290, 28495722266, 28478152936, 28459840187, 28440785951,
  28420992124, 28400461285, 28379194652, 28357194052, 28334461274, 28310998071, 28286806156, 28261887208, 28236242866, 28209874733,
  28182784329, 28154973181, 28126442780, 28097194579, 28067229992, 28036550396, 28005157081, 27973051349, 27940234462, 27906707645,
  27872472083, 27837528873, 27801879123, 27765523902, 27728464240, 27690701127, 27652235514, 27613068311, 27573200389, 27532632524,
  27491365507, 27449400085, 27406736966, 27363376816, 27319320259, 27274568552, 27229123468, 27182985371, 27136154697, 27088631723,
  27040416681, 26991509876, 26941911449, 26891621495, 26840640794, 26788969342, 26736607087, 26683553929, 26629809720, 26575374262,
  26520247307, 26464428689, 26407918057, 26350715007, 26292819084, 26234229915, 26174946934, 26114969519, 26054297136, 25992929047,
  25930864898, 25868103977, 25804645361, 25740488065, 25675631039, 25610073169, 25543813434, 25476850584, 25409183300, 25340810191,
  25271729794, 25201940743, 25131441421, 25060230134, 24988305105, 24915664740, 24842307231, 24768230282, 24693431927, 24617910011,
  24541662110, 24464686017, 24386979081, 24308538942, 24229362687, 24149447587, 24068790715, 23987389004, 23905239290, 23822338245,
  23738682372, 23654268055, 23569091523, 23483148848, 23396435947, 23308948522, 23220682275, 23131632517, 23041794350, 22951162656,
  22859732080, 22767497015, 22674451592, 22580589651, 22485904730, 22390390038, 22294038517, 22196842610, 22098794344, 21999885291,
  21900106522, 21799448556, 21697901305, 21595454001, 21492095145, 21387812321, 21282592121, 21176419995, 21069280047, 20961154790,
  20852024783, 20741868181, 20630660075, 20518370767, 20405605811, 20292373129, 20178659342, 20064445465, 19949739441, 19834538388,
  19718933002, 19602748982, 19486066615, 19368882888, 19251194749, 19132999102, 19014292810, 18895072690, 18775335517, 18655072115,
  18534285072, 18412971019, 18291126540, 18168748167, 18045832380, 17922369418, 17798361853, 17673806003, 17548698144, 17423034466,
  17296804648, 17170011249, 17042650305, 16914717760, 16786209507, 16657121369, 16527449104, 16397188395, 16266327928, 16134870177,
  16002810603, 15870144587, 15736867429, 15602974348, 15468548250, 15333657513, 15198120799, 15061947720, 14925117997, 14787626129,
  14649481904, 14510664234, 14371167326, 14231080296, 14090301952, 13948826113, 13806646503, 13663756684, 13520150101, 13375820076,
  13230776907, 13084996432, 12938471529, 12791194882, 12643177046, 12494392340, 12344832975, 12194509659, 12043395454, 11891539553,
  11738895096, 11585433829, 11431146746, 11276024569, 11120057802, 10963257555, 10805592917, 10647053606, 10487629082, 10327308464,
  10166103064, 10003978867, 9840924018, 9676926328, 9512007539, 9346138501, 9179253831, 9011394077, 8842532767, 8672632786,
  8501719993, 8329734228, 8156710915, 7982575659, 7807349660, 7631004127, 7453518238, 7274876082, 7095053386, 6914024673,
  6731771045, 6548268868, 6363493643, 6177421645, 5990020563, 5801286361, 5611163708, 5419620775, 5226624003, 5032137659,
  4836123549, 4638541892, 4439349133, 4238499847, 4035944695, 3831642231, 3625520591, 3417517977, 3207567360, 2995595218,
  2781520862, 2565255866, 2346701670, 2125752712, 1902277899, 1676136265, 1447165708, 1215176642, 979946546, 741203760,
  498616505, 251764316, 0]

private def c169_out : List Nat :=
[0, 186321785, 371999573, 557033042, 741421872, 925165743, 1108264338, 1290717342, 1472524441, 1653685325,
  1834199684, 2014067211, 2193287601, 2371860551, 2549785759, 2727062927, 2903691757, 3079671955, 3255003227, 3429685282,
  3603717831, 3777100586, 3949833263, 4121915578, 4293347250, 4464127999, 4634257548, 4803735620, 4972561942, 5140736242,
  5308258249, 5475127694, 5641344310, 5806907832, 5971817995, 6136074538, 6299677200, 6462625722, 6624919846, 6786559315,
  6947543875, 7107873273, 7267547255, 7426565571, 7584927971, 7742634206, 7899684028, 8056077191, 8211813448, 8366892554,
  8521314265, 8675078338, 8828184529, 8980632597, 9132422299, 9283553394, 9434025640, 9583838797, 9732992624, 9881486881,
  10029321326, 10176495719, 10323009818, 10468863383, 10614056171, 10758587940, 10902458446, 11045667446, 11188214695, 11330099946,
  11471322953, 11611883467, 11751781239, 11891016016, 12029587546, 12167495573, 12304739839, 12441320085, 12577236048, 12712487464,
  12847074065, 12980995579, 13114251733, 13246842248, 13378766843, 13510025231, 13640617123, 13770542223, 13899800231, 14028390841,
  14156313741, 14283568614, 14410155136, 14536072974, 14661321789, 14785901232, 14909810946, 15033050564, 15155619729, 15277518096,
  15398745330, 15519301107, 15639185112, 15758397041, 15876936602, 15994803510, 16111997490, 16228518276, 16344365611, 16459539246,
  16574038942, 16687864468, 16801015601, 16913492125, 17025293834, 17136420527, 17246872013, 17356648106, 17465748629, 17574173410,
  17681922284, 17788995093, 17895391684, 18001111911, 18106155634, 18210522718, 18314213033, 18417226455, 18519562865, 18621222148,
  18722204194, 18822508897, 18922136156, 19021085874, 19119357956, 19216952313, 19313868858, 19410107507, 19505668182, 19600550815,
  19694755338, 19788281687, 19881129798, 19973299608, 20064791058, 20155604088, 20245738639, 20335194655, 20423972082, 20512070865,
  20599490949, 20686232278, 20772294796, 20857678446, 20942383170, 21026408909, 21109755602, 21192423187, 21274411600, 21355720774,
  21436350641, 21516301130, 21595572167, 21674163676, 21752075580, 21829307796, 21905860238, 21981732815, 22056925431, 22131437987,
  22205270379, 22278422495, 22350894219, 22422685429, 22493795996, 22564225786, 22633974656, 22703042456, 22771429030, 22839134214,
  22906157834, 22972499709, 23038159647, 23103137447, 23167432899, 23231045781, 23293975862, 23356222898, 23417786634, 23478666802,
  23538863122, 23598375301, 23657203031, 23715345990, 23772803841, 23829576232, 23885662793, 23941063137, 23995776861, 24049803542,
  24103142738, 24155793988, 24207756808, 24259030692, 24309615110, 24359509509, 24408713310, 24457225906, 24505046662, 24552174913,
  24598609964, 24644351086, 24689397514, 24733748446, 24777403040, 24820360412, 24862619633, 24904179724, 24945039655, 24985198339,
  25024654628, 25063407305, 25101455079, 25138796577, 25175430330, 25211354765, 25246568178, 25281072471, 25314869889, 25347962825,
  25380353100, 25412042512, 25443032813, 25473325759, 25502923085, 25531826504, 25560037708, 25587558341, 25614390053, 25640534471,
  25665993202, 25690767832, 25714859897, 25738270887, 25761002323, 25783055759, 25804432620, 25825134280, 25845162203, 25864517805,
  25883202507, 25901217851, 25918565157, 25935245696, 25951260746, 25966611621, 25981299556, 25995325763, 26008691433, 26021397735,
  26033445817, 26044836834, 26055571919, 26065652154, 26075078598, 26083852319, 26091974362, 26099445814, 26106267676, 26112440831,
  26117966203, 26122844694, 26127077736, 26130665724, 26133609523, 26135909976, 26137567903, 26138584101, 26138959343, 26138694380,
  26137789937, 26136246683, 26134065297, 26131246435, 26127790727, 26123698780, 26118971177, 26113608439, 26107611099, 26100979666,
  26093714623, 26085816427, 26077285473, 26068122168, 26058326892, 26047900001, 26036841822, 26025152657, 26012832781, 25999882441,
  25986301816, 25972091099, 25957250454, 25941780018, 25925679898, 25908950172, 25891591410, 25873604581, 25854989576, 25835746344,
  25815874714, 25795374483, 25774245507, 25752487519, 25730100218, 25707083834, 25683437994, 25659162293, 25634256290, 25608719509,
  25582551438, 25555751528, 25528319295, 25500254114, 25471555322, 25442222216, 25412254159, 25381650368, 25350410017, 25318532348,
  25286016448, 25252861702, 25219067219, 25184631948, 25149554789, 25113834595, 25077470169, 25040460387, 25002803948, 24964499499,
  24925545632, 24885940882, 24845683860, 24804772984, 24763206612, 24720983038, 24678100695, 24634557854, 24590352407, 24545482500,
  24499946133, 24453741098, 24406865352, 24359316509, 24311092406, 24262190453, 24212608201, 24162343043, 24111392266, 24059753078,
  24007422560, 23954397659, 23900675228, 23846251998, 23791124575, 23735289444, 23678742920, 23621481315, 23563500635, 23504796720,
  23445365238, 23385201669, 23324301294, 23262659186, 23200270189, 23137128907, 23073229684, 23008566652, 22943133552, 22876923794,
  22809930430, 22742146116, 22673563075, 22604173049, 22533967244, 22462936292, 22391070101, 22318357802, 22244787626, 22170346745,
  22095021083, 22018795027, 21941651071, 21863569284, 21784525640, 21705092455, 21625329568, 21545264225, 21464802005, 21383941104,
  21302675435, 21221007422, 21138935206, 21056456906, 20973570623, 20890270049, 20806557635, 20722431420, 20637889423, 20552929642,
  20467545531, 20381730461, 20295491474, 20208835697, 20121742519, 20034205081, 19946239930, 19857840175, 19769008355, 19679766159,
  19590077812, 19499936170, 19409343725, 19318307904, 19226816502, 19134867089, 19042457197, 18949584348, 18856246022, 18762444774,
  18668178054, 18573438109, 18478222283, 18382533164, 18286368063, 18189734901, 18092620295, 17995005259, 17896897731, 17798294828,
  17699287243, 17599700672, 17499615398, 17399028406, 17297936641, 17196337004, 17094226354, 16991601506, 16888459231, 16784790350,
  16680597448, 16575877153, 16470626044, 16364840650, 16258517449, 16151646674, 16044230895, 15936266426, 15827749538, 15718676418,
  15609036741, 15498833062, 15388061412, 15276717731, 15164797907, 15052297761, 14939213044, 14825539436, 14711265618, 14596394058,
  14480920213, 14364839459, 14248147091, 14130838322, 14012996053, 13894688657, 13775734789, 13656144057, 13535896175, 13414985637,
  13293422225, 13171184843, 13048267692, 12924759882, 12800560214, 12675662500, 12550060457, 12423747640, 12296717486, 12168963310,
  12040495401, 11911289589, 11781338743, 11650635539, 11519190523, 11386978006, 11253990188, 11120237768, 10985693797, 10850407459,
  10714331884, 10577438805, 10439719205, 10301163795, 10161763067, 10021528118, 9880428024, 9738452490, 9595590961, 9451832543,
  9307188531, 9161624897, 9015129768, 8867690938, 8719330132, 8570018181, 8419689684, 8268385169, 8116078143, 7962731469,
  7808370984, 7652936504, 7496463428, 7338877334, 7180199396, 7020400793, 6859460672, 6697363090, 6534083740, 6369597109,
  6203884261, 6036921521, 5868684347, 5699148967, 5528283021, 5356082420, 5182491777, 5007479201, 4831011067, 4653051571,
  4473562439, 4292503807, 4109832027, 3925501571, 3739462988, 3551674705, 3362064718, 3170571071, 2977126556, 2781657447,
  2584082818, 2384313968, 2182252010, 1977790993, 1770799346, 1561135506, 1348636603, 1133112029, 914337831, 692040199,
  465883773, 235440925, 0]

private def c170_out : List Nat :=
[0, 170855959, 341108678, 510758138, 679804319, 848247201, 1016086764, 1183322987, 1349955849, 1515985327,
  1681411398, 1846234039, 2010453225, 2174068930, 2337081128, 2499489791, 2661294891, 2822496397, 2983094279, 3143088503,
  3302479036, 3461265841, 3619448881, 3777028118, 3934003510, 4090375014, 4246142585, 4401306176, 4555865737, 4709821217,
  4863172562, 5015919714, 5168062614, 5319601199, 5470535404, 5620865160, 5770590394, 5919711032, 6068226994, 6216138197,
  6363444553, 6510145972, 6656242358, 6801733611, 6946619625, 7090900291, 7234575492, 7377645108, 7520109011, 7661967068,
  7803219138, 7943865074, 8083904722, 8223337918, 8362164491, 8500384261, 8637997056, 8775002714, 8911401086, 9047192033,
  9182375427, 9316951148, 9450919084, 9584279131, 9717031195, 9849175188, 9980711032, 10111638655, 10241957993, 10371668990,
  10500771598, 10629265774, 10757151484, 10884428699, 11011097397, 11137157564, 11262609191, 11387452276, 11511686821, 11635312836,
  11758330337, 11880739346, 12002539890, 12123732001, 12244315717, 12364291081, 12483658140, 12602416947, 12720567559, 12838110036,
  12955044444, 13071370853, 13187089336, 13302199970, 13416702837, 13530598022, 13643885613, 13756565702, 13868638385, 13980103760,
  14090961928, 14201212992, 14310857062, 14419894246, 14528324657, 14636148408, 14743365615, 14849976396, 14955980871, 15061379162,
  15166171393, 15270357688, 15373938173, 15476912976, 15579282225, 15681046049, 15782204579, 15882757945, 15982706278, 16082049711,
  16180788375, 16278922402, 16376451924, 16473377072, 16569697978, 16665414773, 16760527588, 16855036552, 16948941793, 17042243440,
  17134941619, 17227036455, 17318528072, 17409416592, 17499702136, 17589384822, 17678464770, 17766942102, 17854816939, 17942089398,
  18028759593, 18114827634, 18200293629, 18285157682, 18369419893, 18453080362, 18536139183, 18618596446, 18700452237, 18781706637,
  18862359723, 18942411565, 19021862230, 19100711778, 19178960264, 19256607737, 19333654241, 19410099813, 19485944484, 19561188280,
  19635831218, 19709873311, 19783314565, 19856154979, 19928394544, 20000033242, 20071071048, 20141507929, 20211343844, 20280578741,
  20349212560, 20417245231, 20484676675, 20551506804, 20617735518, 20683362707, 20748388252, 20812812022, 20876633874, 20939853653,
  21002471193, 21064486315, 21125898826, 21186708520, 21246915179, 21306518570, 21365518444, 21423914539, 21481706576, 21538894261,
  21595477283, 21651455315, 21706828010, 21761595005, 21815755917, 21869310344, 21922257864, 21974598034, 22026330389, 22077454441,
  22127969680, 22177875571, 22227171552, 22275857035, 22323931405, 22371394018, 22418244199, 22464481241, 22510104404, 22555112914,
  22599505958, 22643282685, 22686442201, 22728983570, 22770905807, 22812207878, 22852888695, 22892947112, 22932381920, 22971191840,
  23009375518, 23046931515, 23083858298, 23120154225, 23155817521, 23190849628, 23225251966, 23259026301, 23292174547, 23324698053,
  23356598149, 23387876121, 23418533261, 23448570844, 23477990126, 23506792344, 23534978690, 23562550365, 23589508551, 23615854410,
  23641589087, 23666713681, 23691229245, 23715136868, 23738437675, 23761132663, 23783222781, 23804709072, 23825592532, 23845874164,
  23865555095, 23884636234, 23903118443, 23921002593, 23938289595, 23954980280, 23971075463, 23986575937, 24001482478, 24015795841,
  24029516793, 24042646080, 24055184399, 24067132427, 24078490852, 24089260342, 24099441609, 24109035280, 24118041869, 24126461931,
  24134296003, 24141545152, 24148209412, 24154289291, 24159785274, 24164697827, 24169027395, 24172774401, 24175939247, 24178522313,
  24180523925, 24181944420, 24182784114, 24183043301, 24182722253, 24181821220, 24180340392, 24178279975, 24175640149, 24172421074,
  24168622885, 24164245656, 24159289475, 24153754407, 24147640492, 24140947746, 24133676160, 24125825701, 24117396310, 24108387861,
  24098800245, 24088633325, 24077886939, 24066560899, 24054654988, 24042169478, 24029105043, 24015461286, 24001237868, 23986434334,
  23971050198, 23955085035, 23938538298, 23921409409, 23903698319, 23885404382, 23866526921, 23847065225, 23827018550, 23806386117,
  23785167113, 23763360790, 23740966262, 23717982606, 23694408863, 23670244140, 23645487398, 23620137560, 23594193616, 23567654405,
  23540519062, 23512786451, 23484455276, 23455524197, 23425991826, 23395856727, 23365117538, 23333772724, 23301820698, 23269259820,
  23236088396, 23202304808, 23167907247, 23132893845, 23097262674, 23061011944, 23024139705, 22986643633, 22948521656, 22909771559,
  22870390921, 22830377488, 22789728665, 22748442079, 22706514935, 22663944579, 22620728202, 22576862889, 22532345649, 22487173365,
  22441342788, 22394850578, 22347693275, 22299867294, 22251368932, 22202194318, 22152339578, 22101800537, 22050572855, 21998652022,
  21946033342, 21892711922, 21838682663, 21783940240, 21728479091, 21672293397, 21615377126, 21557723861, 21499326856, 21440179011,
  21380272833, 21319600397, 21258153304, 21195922622, 21132898847, 21069071759, 21004430365, 20938962778, 20872656059, 20805496029,
  20737466982, 20668551331, 20598729077, 20527976152, 20456835426, 20385305159, 20313445190, 20241282765, 20168723462, 20095765479,
  20022402728, 19948637633, 19874468335, 19799892953, 19724909588, 19649511932, 19573702436, 19497479139, 19420840060, 19343783196,
  19266302003, 19188389851, 19110053782, 19031300923, 18952110663, 18872476143, 18792413910, 18711917073, 18630988171, 18549648893,
  18467863464, 18385624740, 18302935213, 18219802310, 18136213826, 18052167331, 17967660357, 17882690426, 17797255018, 17711356688,
  17624992886, 17538155859, 17450842951, 17363056750, 17274794567, 17186064323, 17096852635, 17007140517, 16916935907, 16826235922,
  16735131254, 16643447600, 16551265244, 16458581170, 16365392323, 16271695604, 16177487872, 16082765942, 15987526585, 15891760622,
  15795470638, 15698653261, 15601305070, 15503422594, 15405002311, 15306034454, 15206521593, 15106460042, 15005846071, 14904675869,
  14802939110, 14700638348, 14597769616, 14494328853, 14390311947, 14285714719, 14180532920, 14074762230, 13968391330, 13861422688,
  13753851761, 13645673925, 13536884475, 13427478624, 13317539273, 13207134795, 13096083845, 12984396031, 12872051067, 12759043447,
  12645382952, 12531048488, 12416034255, 12300429363, 12184132613, 12067137817, 11949438692, 11831028793, 11711901557, 11592050299,
  11471485308, 11350182414, 11228134486, 11105334200, 10981792102, 10857482503, 10732397603, 10606548101, 10479907048, 10352523628,
  10224350971, 10095360810, 9965544128, 9834891636, 9703393826, 9571061795, 9437864619, 9303792003, 9168833392, 9032977892,
  8896236798, 8758576082, 8619983871, 8480447959, 8339990071, 8198581038, 8056155459, 7912753862, 7768349754, 7622905998,
  7476448431, 7328916869, 7180346711, 7030663535, 6879888515, 6727992830, 6574955626, 6420760962, 6265384530, 6108800817,
  5950990887, 5791931065, 5631596809, 5469964347, 5307001319, 5142703636, 4977015910, 4809906252, 4641341036, 4471284458,
  4299698244, 4126542530, 3951773668, 3775346130, 3597210465, 3417325100, 3235618031, 3052027302, 2866485705, 2678919514,
  2489247803, 2297381871, 2103222831, 1906664732, 1707576003, 1505815081, 1301219096, 1093597440, 882726159, 668331445,
  450077937, 227538007, 0]

private def c171_out : List Nat :=
[0, 169306487, 338015793, 506127915, 673642849, 840560591, 1006881135, 1172604476, 1337730607, 1502259521,
  1666191208, 1829525659, 1992262862, 2154402805, 2315945474, 2476890854, 2637238929, 2796989680, 2956143088, 3114699131,
  3272657785, 3430019025, 3586782824, 3742949152, 3898517977, 4053489266, 4207862982, 4361639086, 4514817536, 4667398288,
  4819381295, 4970766506, 5121553868, 5271743323, 5421334812, 5570328270, 5718723630, 5866520820, 6013719764, 6160320382,
  6306322589, 6451726296, 6596531408, 6740737825, 6884345443, 7027354150, 7169763830, 7311574359, 7452785606, 7593397435,
  7733409700, 7872822249, 8011634919, 8149847540, 8287459949, 8424471993, 8560883531, 8696694433, 8831904577, 8966513850,
  9100522147, 9233929370, 9366735431, 9498940247, 9630543745, 9761545858, 9891946527, 10021745699, 10150943329, 10279539378,
  10407533814, 10534926611, 10661717750, 10787907218, 10913495007, 11038481116, 11162865549, 11286648317, 11409829434, 11532408923,
  11654386811, 11775763129, 11896537914, 12016711208, 12136283056, 12255253509, 12373622622, 12491390454, 12608557067, 12725122528,
  12841086907, 12956450279, 13071212721, 13185374314, 13298935143, 13411895295, 13524254861, 13636013935, 13747172612, 13857730991,
  13967689176, 14077047270, 14185805379, 14293963611, 14401522075, 14508480883, 14614840149, 14720599988, 14825760516, 14930321850,
  15034284110, 15137647415, 15240411886, 15342577645, 15444144814, 15545113515, 15645483872, 15745256007, 15844430045, 15943006108,
  16040984319, 16138364802, 16235147678, 16331333069, 16426921097, 16521911881, 16616305541, 16710102195, 16803301960, 16895904950,
  16987911280, 17079321062, 17170134406, 17260351420, 17349972213, 17438996898, 17527425584, 17615258378, 17702495383, 17789136699,
  17875182423, 17960632647, 18045487461, 18129746952, 18213411205, 18296480298, 18378954307, 18460833301, 18542117344, 18622806497,
  18702900814, 18782400344, 18861305131, 18939615213, 19017330622, 19094451384, 19170977518, 19246909038, 19322245950, 19396988256,
  19471135951, 19544689021, 19617647446, 19690011198, 19761780239, 19832954525, 19903534002, 19973518609, 20042908273, 20111702914,
  20179902442, 20247506756, 20314515746, 20380929291, 20446747260, 20511969512, 20576595893, 20640626237, 20704060367, 20766898092,
  20829139210, 20890783505, 20951830747, 21012280693, 21072133084, 21131387647, 21190044094, 21248102121, 21305561407, 21362421615,
  21418682390, 21474343358, 21529404127, 21583864286, 21637723404, 21690981029, 21743636688, 21795689885, 21847140102, 21897986794,
  21948229393, 21997867304, 22046899904, 22095326542, 22143146536, 22190359174, 22236963709, 22282959361, 22328345312, 22373120706,
  22417284645, 22460836188, 22503774347, 22546098084, 22587806309, 22628897874, 22669371567, 22709226110, 22748460148, 22787072244,
  22825060867, 22862424377, 22899161005, 22935272160, 22970759231, 23005623590, 23039866950, 23073491174, 23106497562, 23138887396,
  23170661914, 23201822361, 23232369965, 23262305935, 23291631462, 23320347693, 23348455782, 23375956867, 23402852065, 23429142476,
  23454829156, 23479913115, 23504395399, 23528277089, 23551559139, 23574242458, 23596328046, 23617816857, 23638709854, 23659008122,
  23678712530, 23697823899, 23716343062, 23734270888, 23751608172, 23768355688, 23784514193, 23800084424, 23815067099, 23829462947,
  23843272677, 23856496950, 23869136407, 23881191699, 23892663460, 23903552364, 23913859005, 23923583861, 23932727454, 23941290287,
  23949273389, 23956676765, 23963500889, 23969746214, 23975413172, 23980502176, 23985013618, 23988947868, 23992305276, 23995086135,
  23997290753, 23998919415, 23999972385, 24000449905, 24000352196, 23999679419, 23998431750, 23996609342, 23994212326, 23991240810,
  23987694839, 23983574475, 23978879755, 23973610693, 23967767279, 23961349477, 23954357228, 23946790448, 23938648986, 23929932708,
  23920641453, 23910775034, 23900333238, 23889315825, 23877723041, 23865555531, 23852812876, 23839494714, 23825600568, 23811129932,
  23796082358, 23780457279, 23764254097, 23747472739, 23730112540, 23712172803, 23693652798, 23674551762, 23654868897, 23634603372,
  23613754421, 23592321140, 23570302590, 23547697793, 23524505840, 23500725676, 23476356207, 23451396407, 23425845100, 23399701404,
  23372964168, 23345632082, 23317703791, 23289177894, 23260052942, 23230327560, 23200000200, 23169069263, 23137533097, 23105389997,
  23072638333, 23039276286, 23005301978, 22970713471, 22935508965, 22899686500, 22863243745, 22826178620, 22788488902, 22750172164,
  22711226143, 22671648239, 22631436074, 22590586848, 22549097901, 22506966421, 22464189490, 22420764113, 22376687172, 22331955417,
  22286565506, 22240513979, 22193797252, 22146411624, 22098353225, 22049618184, 22000202329, 21950101327, 21899310672, 21847825675,
  21795641452, 21742752914, 21689154746, 21634841398, 21579807063, 21524045725, 21467550982, 21410316108, 21352334023, 21293597256,
  21234097908, 21173827607, 21112777451, 21050937971, 20988298984, 20924849539, 20860577795, 20795470868, 20729514638, 20662693467,
  20594989847, 20526383872, 20456851590, 20386933238, 20316627085, 20245931391, 20174905995, 20103578143, 20031853414, 19959730005,
  19887201827, 19814271305, 19740936580, 19667195772, 19593046980, 19518483897, 19443508974, 19368120250, 19292315744, 19216093454,
  19139446834, 19062369255, 18984867760, 18906949474, 18828593787, 18749793840, 18670566181, 18590903917, 18510809588, 18430304884,
  18349354029, 18267949878, 18186094924, 18103796594, 18021042684, 17937830763, 17854158362, 17770023004, 17685422169, 17600358412,
  17514829184, 17428826731, 17342348397, 17255396770, 17167969161, 17080073490, 16991696376, 16902818831, 16813448795, 16723583384,
  16633313290, 16542464210, 16451116427, 16359266927, 16266912653, 16174050508, 16080677350, 15986789994, 15892385210, 15797453821,
  15701998410, 15606015606, 15509501988, 15412454086, 15314868376, 15216735093, 15118056805, 15018829827, 14919050430, 14818714802,
  14717812616, 14616346428, 14514312269, 14411706080, 14308523748, 14204761093, 14100413867, 13995477750, 13889941423, 13783807354,
  13677071000, 13569727737, 13461772860, 13353201582, 13244096805, 13134526900, 13024310524, 12913457283, 12801946893, 12689773847,
  12576947926, 12463448036, 12349268377, 12234498059, 12119035882, 12002875660, 11886011108, 11768435782, 11650143119, 11531126434,
  11411396016, 11290927695, 11169714341, 11047748629, 10925041105, 10801566079, 10677315752, 10552300823, 10426494344, 10299945497,
  10172607413, 10044451825, 9915469717, 9785651799, 9654988562, 9523491104, 9391128501, 9257890458, 9123766420, 8988745493,
  8852838973, 8716012830, 8578255192, 8439553854, 8299930540, 8159356081, 8017765076, 7875198053, 7731628518, 7587019336,
  7441396342, 7294699353, 7146963768, 6998115165, 6848174718, 6697113606, 6544910976, 6391550886, 6237009028, 6081259888,
  5924284532, 5766059284, 5606559601, 5445761712, 5283633258, 5120170149, 4955316997, 4789041912, 4621311270, 4452089265,
  4281337625, 4109016485, 3935082197, 3759489233, 3582188141, 3403137349, 3222264854, 3039508698, 2854801674, 2668070056,
  2479232918, 2288201559, 2094877093, 1899153568, 1700899412, 1499973064, 1296211653, 1089424571, 879387864, 665827723,
  448408789, 226703433, 0]

private def c172_m0 : List Nat :=
[0, 167527902, 334464950, 500811158, 666566539, 831731107, 996304872, 1160287844, 1323680032, 1486481444,
  1648692084, 1810311957, 1971341066, 2131779411, 2291626991, 2450883802, 2609549840, 2767625098, 2925109567, 3082003235,
  3238306088, 3394018109, 3549139280, 3703669579, 3857608982, 4010957461, 4163714986, 4315881524, 4467457037, 4618441486,
  4768834826, 4918637010, 5067847987, 5216467700, 5364496090, 5511933093, 5658778640, 5805032657, 5950695066, 6095765782,
  6240244715, 6384131771, 6527426847, 6670129836, 6812240622, 6953759084, 7094685091, 7235018506, 7374759183, 7513906965,
  7652461705, 7790423265, 7927791515, 8064566333, 8200747609, 8336335242, 8471329140, 8605729218, 8739535400, 8872747615,
  9005365801, 9137389902, 9268819870, 9399655663, 9529897245, 9659544588, 9788597670, 9917056474, 10044920990, 10172191213,
  10298867144, 10424948791, 10550436166, 10675329286, 10799628174, 10923332858, 11046443372, 11168959753, 11290882046, 11412210298,
  11532944561, 11653084891, 11772631349, 11891584000, 12009942911, 12127708154, 12244879805, 12361457942, 12477442647, 12592834006,
  12707632107, 12821837042, 12935448905, 13048467793, 13160893806, 13272727046, 13383967617, 13494615626, 13604671184, 13714134401,
  13823005390, 13931284265, 14038971142, 14146066139, 14252569374, 14358480967, 14463801039, 14568529711, 14672667107, 14776213350,
  14879168564, 14981532874, 15083306404, 15184489280, 15285081626, 15385083567, 15484495229, 15583316735, 15681548210, 15779189777,
  15876241558, 15972703675, 16068576249, 16163859400, 16258553247, 16352657906, 16446173493, 16539100122, 16631437905, 16723186951,
  16814347369, 16904919265, 16994902746, 17084297920, 17173104894, 17261323772, 17348954653, 17435997633, 17522452805, 17608320258,
  17693600077, 17778292345, 17862397141, 17945914540, 18028844611, 18111187419, 18192943024, 18274111479, 18354692834, 18434687133,
  18514094413, 18592914706, 18671148039, 18748794431, 18825853895, 18902326438, 18978212060, 19053510756, 19128222513, 19202347312,
  19275885126, 19348835919, 19421199646, 19492976256, 19564165689, 19634767875, 19704782734, 19774210179, 19843050111, 19911302423,
  19978966997, 20046043705, 20112532407, 20178432955, 20243745187, 20308468929, 20372603997, 20436150192, 20499107304, 20561475109,
  20623253370, 20684441835, 20745040238, 20805048299, 20864465721, 20923292193, 20981527387, 21039170957, 21096222541, 21152681758,
  21208548209, 21263821476, 21318501119, 21372586681, 21426077681, 21478973617, 21531273962, 21582978167, 21634085657, 21684595830,
  21734508058, 21783821683, 21832536019, 21880650347, 21928163916, 21975075940, 22021385597, 22067092026, 22112194326, 22156691552,
  22200582713, 22243866769, 22286542627, 22328609136, 22370065085, 22410909194, 22451140109, 22490756393, 22529756517, 22568138845,
  22605901612, 22643046185, 22679573914, 22715486131, 22750784149, 22785469622, 22819544353, 22853009586, 22885866546, 22918116416,
  22949760387, 22980799632, 23011235305, 23041068543, 23070300441, 23098932100, 23126964604, 23154399019, 23181236393, 23207477731,
  23233123992, 23258176172, 23282635301, 23306502284, 23329777981, 23352463343, 23374559275, 23396066693, 23416986631, 23437319912,
  23457067311, 23476229613, 23494807643, 23512802148, 23530213858, 23547043485, 23563291721, 23578959240, 23594046726, 23608554846,
  23622484217, 23635835437, 23648609116, 23660805844, 23672426254, 23683470898, 23693940213, 23703834682, 23713154766, 23721901452,
  23730074708, 23737674968, 23744702646, 23751158137, 23757041814, 23762354031, 23767095121, 23771265396, 23774865114, 23777894544,
  23780353936, 23782243519, 23783563498, 23784314059, 23784495329, 23784107448, 23783150536, 23781624690, 23779529983, 23776866428,
  23773634054, 23769832866, 23765462845, 23760523948, 23755016109, 23748939237, 23742293217, 23735077868, 23727293025, 23718938497,
  23710014068, 23700519495, 23690454510, 23679819326, 23668614555, 23656839750, 23644494522, 23631578367, 23618090752, 23604031204,
  23589399129, 23574193903, 23558415425, 23542063006, 23525135923, 23507633423, 23489554719, 23470898990, 23451665382, 23431853105,
  23411461233, 23390488805, 23368934821, 23346798350, 23324078316, 23300773604, 23276883168, 23252405812, 23227340632, 23201686456,
  23175441957, 23148605761, 23121176448, 23093152553, 23064532682, 23035315270, 23005498702, 22975081310, 22944061372, 22912437243,
  22880207089, 22847369018, 22813921078, 22779861454, 22745188172, 22709898890, 22673991515, 22637463812, 22600313343, 22562537834,
  22524134676, 22485101479, 22445435435, 22405133875, 22364193979, 22322612821, 22280387400, 22237514592, 22193991141, 22149813700,
  22104978805, 22059482869, 22013322188, 21966492890, 21918991103, 21870812655, 21821953214, 21772408276, 21722173156, 21671242973,
  21619612643, 21567276858, 21514230077, 21460466501, 21405980126, 21350764563, 21294813099, 21238118671, 21180673828, 21122470691,
  21063500911, 21003755614, 20943225361, 20881900002, 20819768624, 20756819430, 20693039584, 20628415022, 20562930170, 20496567595,
  20429307479, 20361125982, 20292560120, 20223608189, 20154268457, 20084539184, 20014480209, 19944118778, 19873360469, 19802203480,
  19730641723, 19658677622, 19586309318, 19513534930, 19440352559, 19366755896, 19292747393, 19218325090, 19143487004, 19068231134,
  18992550935, 18916439777, 18839904702, 18762952837, 18685563571, 18607730045, 18529468806, 18450772963, 18371645054, 18292106770,
  18212122335, 18131684605, 18050796072, 17969464163, 17887676673, 17805431172, 17722725192, 17639556255, 17555921841, 17471824504,
  17387261696, 17302225663, 17216713749, 17130728542, 17044267353, 16957338103, 16869927409, 16782016285, 16693612669, 16604713678,
  16515410004, 16425527344, 16335145982, 16244262902, 16152875049, 16060979324, 15968572586, 15875651650, 15782213287, 15688248318,
  15593759328, 15498742944, 15403195747, 15307114265, 15210494976, 15113328113, 15015616245, 14917355687, 14818542710, 14719173502,
  14619237736, 14518737968, 14417670230, 14316030461, 14213814549, 14111018315, 14007637510, 13903667814, 13799097907, 13693930259,
  13588160326, 13481783484, 13374795028, 13267190171, 13159051814, 13050448330, 12941198374, 12831311554, 12720767584, 12609560958,
  12497701457, 12385167987, 12271954748, 12158150850, 12043655094, 11928461292, 11812563161, 11695954256, 11578628014, 11460577749,
  11341813752, 11222311851, 11102064917, 10981065625, 10859324521, 10736815916, 10613532010, 10489483501, 10364643442, 10239061016,
  10112689352, 9985500185, 9857484497, 9728632999, 9598936183, 9468405146, 9337008964, 9204737342, 9071579725, 8937525218,
  8802585118, 8666725395, 8529934177, 8392199259, 8253542365, 8113934326, 7973309741, 7831709138, 7689106024, 7545463262,
  7400806689, 7255076120, 7108306955, 6960424773, 6811450746, 6661356055, 6510119845, 6357726175, 6204150737, 6049368018,
  5893359082, 5736100254, 5577566991, 5417735523, 5256573489, 5094076800, 4930190068, 4764881404, 4598117182, 4429861598,
  4260076378, 4088721658, 3915753790, 3741127246, 3564792574, 3386708203, 3206802128, 3025012392, 2841271789, 2655506592,
  2467635875, 2277570937, 2085212891, 1890455786, 1693168051, 1493208123, 1290413132, 1084592470, 875522183, 662928463,
  446475949, 225737013, 0]

private def c172_out : List Nat :=
[0, 167525251, 334459657, 500803233, 666555993, 831717949, 996289113, 1160269495, 1323659103, 1486457944,
  1648666025, 1810283349, 1971309919, 2131745735, 2291590797, 2450845101, 2609508643, 2767581415, 2925063409, 3081954612,
  3238255011, 3393964590, 3549083330, 3703611209, 3857548202, 4010894283, 4163649421, 4315813583, 4467386731, 4618368826,
  4768759824, 4918559677, 5067768334, 5216385739, 5364411832, 5511846550, 5658689823, 5804941578, 5950601736, 6095670212,
  6240146918, 6384031758, 6527324630, 6670025426, 6812134031, 6953650324, 7094574174, 7234905444, 7374643987, 7513789648,
  7652342279, 7790301742, 7927667907, 8064440652, 8200619866, 8336205450, 8471197311, 8605595365, 8739399534, 8872609749,
  9005225947, 9137248073, 9268676078, 9399509920, 9529749564, 9659394981, 9788446148, 9916903050, 10044765676, 10172034022,
  10298708089, 10424787884, 10550273419, 10675164712, 10799461786, 10923164668, 11046273392, 11168787996, 11290708524, 11412035024,
  11532767548, 11652906152, 11772450896, 11891401845, 12009759067, 12127522634, 12244692621, 12361269107, 12477252174, 12592641907,
  12707438395, 12821641729, 12935252004, 13048269317, 13160693767, 13272525457, 13383764491, 13494410975, 13604465021, 13713926739,
  13822796242, 13931073644, 14038759060, 14145852608, 14252354407, 14358264577, 14463583238, 14568310513, 14672446524, 14775991395,
  14878945250, 14981308213, 15083080409, 15184261963, 15284853000, 15384853645, 15484264023, 15583084259, 15681314476, 15778954797,
  15876005345, 15972466242, 16068337609, 16163619565, 16258312229, 16352415718, 16445930148, 16538855632, 16631192283, 16722940210,
  16814099522, 16904670324, 16994652723, 17084046828, 17172852746, 17261070579, 17348700428, 17435742389, 17522196554, 17608063013,
  17693341850, 17778033148, 17862136987, 17945653441, 18028582580, 18110924468, 18192679165, 18273846725, 18354427197, 18434420625,
  18513827047, 18592646494, 18670878992, 18748524562, 18825583216, 18902054961, 18977939797, 19053237719, 19127948715, 19202072765,
  19275609842, 19348559910, 19420922925, 19492698835, 19563887579, 19634489088, 19704503283, 19773930075, 19842769367, 19911021051,
  19978685008, 20045761111, 20112249220, 20178149187, 20243460850, 20308184035, 20372318557, 20435864218, 20498820808, 20561188102,
  20622965864, 20684153842, 20744751770, 20804759367, 20864176337, 20923002369, 20981237134, 21038880287, 21095931465, 21152390288,
  21208256356, 21263529251, 21318208535, 21372293748, 21425784411, 21478680021, 21530980052, 21582683954, 21633791152, 21684301045,
  21734213004, 21783526372, 21832240461, 21880354553, 21927867897, 21974779708, 22021089163, 22066795402, 22111897522, 22156394579,
  22200285582, 22243569491, 22286245213, 22328311597, 22369767432, 22410611438, 22450842261, 22490458464, 22529458518, 22567840786,
  22605603504, 22642748039, 22679275741, 22715187941, 22750485952, 22785171429, 22819246175, 22852711433, 22885568428, 22917818344,
  22949462371, 22980501681, 23010937429, 23040770753, 23070002746, 23098634510, 23126667129, 23154101669, 23180939178, 23207180660,
  23232827075, 23257879418, 23282338720, 23306205885, 23329481773, 23352167336, 23374263478, 23395771115, 23416691282, 23437024801,
  23456772447, 23475935005, 23494513299, 23512508078, 23529920071, 23546749989, 23562998524, 23578666351, 23593754154, 23608262600,
  23622192305, 23635543868, 23648317898, 23660514985, 23672135762, 23683180781, 23693650480, 23703545341, 23712865825, 23721612920,
  23729786592, 23737387276, 23744415387, 23750871318, 23756755443, 23762068116, 23766809670, 23770980417, 23774580614, 23777610531,
  23780070418, 23781960503, 23783280992, 23784032070, 23784213864, 23783826515, 23782870142, 23781344842, 23779250689, 23776587695,
  23773355889, 23769555276, 23765185837, 23760247530, 23754740288, 23748664020, 23742018610, 23734803878, 23727019659, 23718665762,
  23709741970, 23700248041, 23690183706, 23679549180, 23668345073, 23656570939, 23644226388, 23631310917, 23617823992, 23603765140,
  23589133768, 23573929252, 23558151490, 23541799792, 23524873437, 23507371671, 23489293707, 23470638725, 23451405870, 23431594352,
  23411203245, 23390231587, 23368678379, 23346542690, 23323823444, 23300519526, 23276629890, 23252153339, 23227088970, 23201435611,
  23175191934, 23148356566, 23120928087, 23092905031, 23064286005, 23035069444, 23005253732, 22974837201, 22943818130, 22912194874,
  22879965598, 22847128410, 22813681358, 22779622627, 22744950244, 22709661866, 22673755400, 22637228611, 22600079061, 22562304477,
  22523902248, 22484869985, 22445204880, 22404904265, 22363965318, 22322385115, 22280160654, 22237288810, 22193766327, 22149589860,
  22104755944, 22059260991, 22013101297, 21966272992, 21918772202, 21870594756, 21821736321, 21772192394, 21721958289, 21671029126,
  21619399821, 21567065065, 21514019317, 21460256779, 21405771446, 21350556929, 21294606516, 21237913143, 21180469359, 21122267285,
  21063298573, 21003554348, 20943025171, 20881700892, 20819570599, 20756622494, 20692843741, 20628220276, 20562736525, 20496375055,
  20429116048, 20360935664, 20292370915, 20223420097, 20154081478, 20084353318, 20014295456, 19943935138, 19873177942, 19802022066,
  19730461422, 19658498434, 19586131243, 19513357968, 19440176710, 19366581160, 19292573770, 19218152580, 19143315607, 19068060850,
  18992381764, 18916271718, 18839737756, 18762787004, 18685398851, 18607566438, 18529306312, 18450611582, 18371484786, 18291947615,
  18211964293, 18131527676, 18050640256, 17969309460, 17887523083, 17805278695, 17722573828, 17639406004, 17555772703, 17471676479,
  17387114784, 17302079864, 17216569063, 17130584969, 17044124893, 16957196756, 16869787175, 16781877164, 16693474661, 16604576783,
  16515274222, 16425392675, 16335012426, 16244130459, 16152743719, 16060849107, 15968443482, 15875523659, 15782086409, 15688122553,
  15593634676, 15498619405, 15403073321, 15306992952, 15210374775, 15113209025, 15015498270, 14917238825, 14818426961, 14719058866,
  14619124213, 14518625558, 14417558933, 14315920277, 14213705478, 14110910356, 14007530664, 13903562081, 13798993287, 13693826752,
  13588057932, 13481682203, 13374694860, 13267091116, 13158953872, 13050351501, 12941102658, 12831216951, 12720674094, 12609468581,
  12497610193, 12385077836, 12271865710, 12158062925, 12043568282, 11928375593, 11812478575, 11695870783, 11578545654, 11460496502,
  11341733618, 11222232830, 11101987009, 10980988830, 10859248839, 10736741347, 10613458554, 10489411158, 10364572212, 10238990899,
  10112620348, 9985432294, 9857417719, 9728567334, 9598871631, 9468341707, 9336946637, 9204676128, 9071519624, 8937466230,
  8802527243, 8666668633, 8529878528, 8392144723, 8253488942, 8113882016, 7973258544, 7831659054, 7689057053, 7545415404,
  7400759944, 7255030488, 7108262436, 6960381367, 6811408453, 6661314875, 6510079778, 6357687221, 6204112896, 6049331290,
  5893323467, 5736065752, 5577533602, 5417703247, 5256542326, 5094046750, 4930161131, 4764853580, 4598090471, 4429836000,
  4260051893, 4088698286, 3915731531, 3741106100, 3564772541, 3386689283, 3206784321, 3024995698, 2841256208, 2655492123,
  2467622519, 2277558694, 2085201761, 1890445769, 1693159147, 1493200332, 1290406454, 1084586905, 875517731, 662925124,
  446473723, 225735900, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 562 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 432 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 98675970 99440900 1000000 tailC_130_1024 432 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 286973874679 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    286973874679 * 764930 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 562, (runPrimalTours 562 130 1024 100 (gsInitList180 562)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 562) (b := 130) (epsP := 1024) (s_sub_b := 432) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 98675970) (bp := 99440900) (p := 764930) (q := 1000000)
    (D := 1000000000) (A := 286973874679) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 562 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 393) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 562 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 392) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 562 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 391) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 562 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 390) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 562 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 390) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 562 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 562 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 562 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 562 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 562 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 562 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 562 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 562 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 167525205 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 562 W14_D_FIN W14_EPS_172 (runCone 562 w14OuterCone c172_out) = 167525205 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 167525205 D24 (1473292 * 1473292) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 562 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 562 562 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 562 562 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 562, (gsSchedUQ24_180 562 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 562 w14OuterStages = (runPrimalTours 562 172 W14_EPS_172 22 (runPrimalTours 562 171 W14_EPS_172 2 (runPrimalTours 562 170 W14_EPS_172 5 (runPrimalTours 562 169 W14_EPS_172 2 (runPrimalTours 562 130 W14_EPS_PRE 100 (gsInitList180 562)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 562 w14OuterStages = (runPrimalTours 562 172 44000 22 (runPrimalTours 562 171 44000 2 (runPrimalTours 562 170 44000 5 (runPrimalTours 562 169 44000 2 (runPrimalTours 562 130 1024 100 (gsInitList180 562)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 562, (runPrimalTours 562 169 44000 2 (runPrimalTours 562 130 1024 100 (gsInitList180 562))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 562, (runPrimalTours 562 170 44000 5 (runPrimalTours 562 169 44000 2 (runPrimalTours 562 130 1024 100 (gsInitList180 562)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 562, (runPrimalTours 562 171 44000 2 (runPrimalTours 562 170 44000 5 (runPrimalTours 562 169 44000 2 (runPrimalTours 562 130 1024 100 (gsInitList180 562))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 562 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 562) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 562) (le_refl 562)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 562) (le_refl 562)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 167525205 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 562 W14_D_FIN W14_EPS_172
            (runCone 562 w14OuterCone (gsSchedUQ24_180 562 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 562 W14_D_FIN W14_EPS_172 (runCone 562 w14OuterCone c172_out) := hmono_n
      _ = 167525205 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((167525205 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1473292 * 1473292 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
