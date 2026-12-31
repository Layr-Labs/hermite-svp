import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 581` Hermite Multiplier (`gamma = 1738666 / 10000 = 173.866600`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x8 -> 171x1 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `173083425` (`gamma_exact = 173.866547 <= 173.866600`).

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
def W14_GAMMA_NUM : Nat := 1738666
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 21 W14_EPS_172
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
[0, 1465015040, 2924978304, 4379889792, 5829749504, 7274557440, 8714313600, 10149017984, 11578670592, 13003271424,
  14422820480, 15837317760, 17246763264, 18651156992, 20050498944, 21444789120, 22834027520, 24218214144, 25597348992, 26971432064,
  28340463360, 29704442880, 31063370624, 32417246592, 33766070784, 35109843200, 36448563840, 37782232704, 39110849792, 40434415104,
  41752928640, 43066390400, 44374800384, 45678158592, 46976465024, 48269719680, 49557922560, 50841073664, 52119172992, 53392220544,
  54660216320, 55923160320, 57181052544, 58433892992, 59681681664, 60924418560, 62162103680, 63394737024, 64622318592, 65844848384,
  67062326400, 68274752640, 69482127104, 70684449792, 71881720704, 73073939840, 74261107200, 75443222784, 76620286592, 77792298624,
  78959258880, 80121167360, 81278024064, 82429828992, 83576582144, 84718283520, 85854933120, 86986530944, 88113076992, 89234571264,
  90351013760, 91462404480, 92568743424, 93670030592, 94766265984, 95857449600, 96943581440, 98024661504, 99100689792, 100171666304,
  101237591040, 102298464000, 103354285184, 104405054592, 105450772224, 106491438080, 107527052160, 108557614464, 109583124992, 110603583744,
  111618990720, 112629345920, 113634649344, 114634900992, 115630100864, 116620248960, 117605345280, 118585389824, 119560382592, 120530323584,
  121495212800, 122455050240, 123409835904, 124359569792, 125304251904, 126243882240, 127178460800, 128107987584, 129032462592, 129951885824,
  130866257280, 131775576960, 132679844864, 133579060992, 134473225344, 135362337920, 136246398720, 137125407744, 137999364992, 138868270464,
  139732124160, 140590926080, 141444676224, 142293374592, 143137021184, 143975616000, 144809159040, 145637650304, 146461089792, 147279477504,
  148092813440, 148901097600, 149704329984, 150502510592, 151295639424, 152083716480, 152866741760, 153644715264, 154417636992, 155185506944,
  155948325120, 156706091520, 157458806144, 158206468992, 158949080064, 159686639360, 160419146880, 161146602624, 161869006592, 162586358784,
  163298659200, 164005907840, 164708104704, 165405249792, 166097343104, 166784384640, 167466374400, 168143312384, 168815198592, 169482033024,
  170143815680, 170800546560, 171452225664, 172098852992, 172740428544, 173376952320, 174008424320, 174634844544, 175256212992, 175872529664,
  176483794560, 177090007680, 177691169024, 178287278592, 178878336384, 179464342400, 180045296640, 180621199104, 181192049792, 181757848704,
  182318595840, 182874291200, 183424934784, 183970526592, 184511066624, 185046554880, 185576991360, 186102376064, 186622708992, 187137990144,
  187648219520, 188153397120, 188653522944, 189148596992, 189638619264, 190123589760, 190603508480, 191078375424, 191548190592, 192012953984,
  192472665600, 192927325440, 193376933504, 193821489792, 194260994304, 194695447040, 195124848000, 195549197184, 195968494592, 196382740224,
  196791934080, 197196076160, 197595166464, 197989204992, 198378191744, 198762126720, 199141009920, 199514841344, 199883620992, 200247348864,
  200606024960, 200959649280, 201308221824, 201651742592, 201990211584, 202323628800, 202651994240, 202975307904, 203293569792, 203606779904,
  203914938240, 204218044800, 204516099584, 204809102592, 205097053824, 205379953280, 205657800960, 205930596864, 206198340992, 206461033344,
  206718673920, 206971262720, 207218799744, 207461284992, 207698718464, 207931100160, 208158430080, 208380708224, 208597934592, 208810109184,
  209017232000, 209219303040, 209416322304, 209608289792, 209795205504, 209977069440, 210153881600, 210325641984, 210492350592, 210654007424,
  210810612480, 210962165760, 211108667264, 211250116992, 211386514944, 211517861120, 211644155520, 211765398144, 211881588992, 211992728064,
  212098815360, 212199850880, 212295834624, 212386766592, 212472646784, 212553475200, 212629251840, 212699976704, 212765649792, 212826271104,
  212881840640, 212932358400, 212977824384, 213018238592, 213053601024, 213083911680, 213109170560, 213129377664, 213144532992, 213154636544,
  213159688320, 213159688320, 213154636544, 213144532992, 213129377664, 213109170560, 213083911680, 213053601024, 213018238592, 212977824384,
  212932358400, 212881840640, 212826271104, 212765649792, 212699976704, 212629251840, 212553475200, 212472646784, 212386766592, 212295834624,
  212199850880, 212098815360, 211992728064, 211881588992, 211765398144, 211644155520, 211517861120, 211386514944, 211250116992, 211108667264,
  210962165760, 210810612480, 210654007424, 210492350592, 210325641984, 210153881600, 209977069440, 209795205504, 209608289792, 209416322304,
  209219303040, 209017232000, 208810109184, 208597934592, 208380708224, 208158430080, 207931100160, 207698718464, 207461284992, 207218799744,
  206971262720, 206718673920, 206461033344, 206198340992, 205930596864, 205657800960, 205379953280, 205097053824, 204809102592, 204516099584,
  204218044800, 203914938240, 203606779904, 203293569792, 202975307904, 202651994240, 202323628800, 201990211584, 201651742592, 201308221824,
  200959649280, 200606024960, 200247348864, 199883620992, 199514841344, 199141009920, 198762126720, 198378191744, 197989204992, 197595166464,
  197196076160, 196791934080, 196382740224, 195968494592, 195549197184, 195124848000, 194695447040, 194260994304, 193821489792, 193376933504,
  192927325440, 192472665600, 192012953984, 191548190592, 191078375424, 190603508480, 190123589760, 189638619264, 189148596992, 188653522944,
  188153397120, 187648219520, 187137990144, 186622708992, 186102376064, 185576991360, 185046554880, 184511066624, 183970526592, 183424934784,
  182874291200, 182318595840, 181757848704, 181192049792, 180621199104, 180045296640, 179464342400, 178878336384, 178287278592, 177691169024,
  177090007680, 176483794560, 175872529664, 175256212992, 174634844544, 174008424320, 173376952320, 172740428544, 172098852992, 171452225664,
  170800546560, 170143815680, 169482033024, 168815198592, 168143312384, 167466374400, 166784384640, 166097343104, 165405249792, 164708104704,
  164005907840, 163298659200, 162586358784, 161869006592, 161146602624, 160419146880, 159686639360, 158949080064, 158206468992, 157458806144,
  156706091520, 155948325120, 155185506944, 154417636992, 153644715264, 152866741760, 152083716480, 151295639424, 150502510592, 149704329984,
  148901097600, 148092813440, 147279477504, 146461089792, 145637650304, 144809159040, 143975616000, 143137021184, 142293374592, 141444676224,
  140590926080, 139732124160, 138868270464, 137999364992, 137125407744, 136246398720, 135362337920, 134473225344, 133579060992, 132679844864,
  131775576960, 130866257280, 129951885824, 129032462592, 128107987584, 127178460800, 126243882240, 125304251904, 124359569792, 123409835904,
  122455050240, 121495212800, 120530323584, 119560382592, 118585389824, 117605345280, 116620248960, 115630100864, 114634900992, 113634649344,
  112629345920, 111618990720, 110603583744, 109583124992, 108557614464, 107527052160, 106491438080, 105450772224, 104405054592, 103354285184,
  102298464000, 101237591040, 100171666304, 99100689792, 98024661504, 96943581440, 95857449600, 94766265984, 93670030592, 92568743424,
  91462404480, 90351013760, 89234571264, 88113076992, 86986530944, 85854933120, 84718283520, 83576582144, 82429828992, 81278024064,
  80121167360, 78959258880, 77792298624, 76620286592, 75443222784, 74261107200, 73073939840, 71881720704, 70684449792, 69482127104,
  68274752640, 67062326400, 65844848384, 64622318592, 63394737024, 62162103680, 60924418560, 59681681664, 58433892992, 57181052544,
  55923160320, 54660216320, 53392220544, 52119172992, 50841073664, 49557922560, 48269719680, 46976465024, 45678158592, 44374800384,
  43066390400, 41752928640, 40434415104, 39110849792, 37782232704, 36448563840, 35109843200, 33766070784, 32417246592, 31063370624,
  29704442880, 28340463360, 26971432064, 25597348992, 24218214144, 22834027520, 21444789120, 20050498944, 18651156992, 17246763264,
  15837317760, 14422820480, 13003271424, 11578670592, 10149017984, 8714313600, 7274557440, 5829749504, 4379889792, 2924978304,
  1465015040, 0]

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
[0, 209637493, 418555407, 626753743, 834232503, 1040991689, 1247031303, 1452351348, 1656951827, 1860832742,
  2063994098, 2266435897, 2468158144, 2669160843, 2869443998, 3069007615, 3267851698, 3465976252, 3663381283, 3860066797,
  4056032800, 4251279299, 4445806299, 4639613808, 4832701832, 5025070378, 5216719454, 5407649067, 5597859225, 5787349935,
  5976121206, 6164173045, 6351505460, 6538118459, 6724012050, 6909186242, 7093641042, 7277376459, 7460392500, 7642689174,
  7824266488, 8005124449, 8185263065, 8364682343, 8543382290, 8721362913, 8898624218, 9075166211, 9250988897, 9426092281,
  9600476367, 9774141159, 9947086660, 10119312873, 10290819799, 10461607439, 10631675794, 10801024862, 10969654641, 11137565128,
  11304756318, 11471228206, 11636980784, 11802014044, 11966327975, 12129922566, 12292797803, 12454953671, 12616390153, 12777107232,
  12937104889, 13096383105, 13254941859, 13412781131, 13569900899, 13726301141, 13881981836, 14036942960, 14191184492, 14344706408,
  14497508687, 14649591306, 14800954243, 14951597477, 15101520987, 15250724752, 15399208752, 15546972967, 15694017380, 15840341972,
  15985946726, 16130831627, 16274996659, 16418441808, 16561167062, 16703172408, 16844457836, 16985023336, 17124868900, 17263994521,
  17402400193, 17540085912, 17677051675, 17813297480, 17948823327, 18083629216, 18217715151, 18351081135, 18483727174, 18615653275,
  18746859447, 18877345700, 19007112046, 19136158498, 19264485071, 19392091780, 19518978644, 19645145681, 19770592912, 19895320359,
  20019328045, 20142615994, 20265184233, 20387032788, 20508161688, 20628570962, 20748260641, 20867230757, 20985481342, 21103012429,
  21219824053, 21335916249, 21451289054, 21565942504, 21679876637, 21793091491, 21905587104, 22017363516, 22128420765, 22238758892,
  22348377936, 22457277937, 22565458936, 22672920971, 22779664083, 22885688311, 22990993694, 23095580270, 23199448077, 23302597152,
  23405027532, 23506739251, 23607732344, 23708006843, 23807562781, 23906400187, 24004519089, 24101919514, 24198601487, 24294565030,
  24389810163, 24484336903, 24578145266, 24671235264, 24763606907, 24855260200, 24946195145, 25036411742, 25125909986, 25214689868,
  25302751374, 25390094487, 25476719184, 25562625438, 25647813215, 25732282477, 25816033178, 25899065268, 25981378689, 26062973376,
  26143849256, 26224006250, 26303444270, 26382163218, 26460162989, 26537443466, 26614004523, 26689846023, 26764967817, 26839369743,
  26913051627, 26986013280, 27058254499, 27129775063, 27200574733, 27270653289, 27340010530, 27408646271, 27476560343, 27543752594,
  27610222887, 27675971106, 27740997146, 27805300916, 27868882340, 27931741356, 27993877915, 28055291982, 28115983535, 28175952564,
  28235199070, 28293723068, 28351524583, 28408603650, 28464960316, 28520594638, 28575506683, 28629696526, 28683164252, 28735909955,
  28787933738, 28839235709, 28889815987, 28939674696, 28988811968, 29037227941, 29084922760, 29131896576, 29178149544, 29223681825,
  29268493585, 29312584994, 29355956226, 29398607460, 29440538877, 29481750666, 29522243030, 29562016171, 29601070295, 29639405607,
  29677022313, 29713920619, 29750100731, 29785562855, 29820307200, 29854333974, 29887643383, 29920235630, 29952110916, 29983269439,
  30013711394, 30043436971, 30072446359, 30100739740, 30128317292, 30155179189, 30181325599, 30206756684, 30231472600, 30255473497,
  30278759521, 30301330812, 30323187500, 30344329708, 30364757549, 30384471127, 30403470538, 30421755866, 30439327186, 30456184561,
  30472328042, 30487757669, 30502473470, 30516475459, 30529763637, 30542337992, 30554198499, 30565345114, 30575777780, 30585496422,
  30594500949, 30602791252, 30610367204, 30617228660, 30623375453, 30628807397, 30633524285, 30637525888, 30640811955, 30643382210,
  30645236353, 30646374058, 30646794973, 30646498718, 30645484886, 30643753038, 30641302707, 30638133392, 30634244559, 30629635639,
  30624306026, 30618255076, 30611482103, 30603986381, 30595767138, 30586823558, 30577154775, 30566759872, 30555637878, 30543787765,
  30531208443, 30517898759, 30503857490, 30489083341, 30473574937, 30457330818, 30440349434, 30422629133, 30404168154, 30384964616,
  30365016502, 30344321642, 30322877692, 30300682097, 30277736981, 30254044511, 30229606735, 30204425539, 30178502857, 30151840584,
  30124441299, 30096306220, 30067437174, 30037835950, 30007504300, 29976443939, 29944656544, 29912143756, 29878907177, 29844948327,
  29810268733, 29774869886, 29738753238, 29701920204, 29664372161, 29626110400, 29587136222, 29547450889, 29507055625, 29465951616,
  29424139959, 29381621762, 29338398095, 29294469987, 29249838428, 29204504369, 29158468720, 29111732352, 29064296041, 29016160577,
  28967326709, 28917795144, 28867566548, 28816641545, 28765021392, 28712707861, 28659701318, 28606002198, 28551610778, 28496527289,
  28440752037, 28384285163, 28327126762, 28269277615, 28210737717, 28151507016, 28091585412, 28030972757, 27969668853, 27907673452,
  27844986388, 27781607310, 27717535814, 27652771444, 27587313829, 27521162402, 27454316541, 27386775712, 27318539176, 27249606580,
  27179977213, 27109650151, 27038624408, 26966898935, 26894472618, 26821344437, 26747513141, 26672977411, 26597735856, 26521787012,
  26445129515, 26367761747, 26289682014, 26210888539, 26131379727, 26051153772, 25970208377, 25888541576, 25806151214, 25723034867,
  25639190328, 25554614945, 25469306360, 25383261658, 25296478112, 25208952794, 25120682637, 25031664476, 24941894985, 24851370666,
  24760087902, 24668042924, 24575231802, 24481650455, 24387294583, 24292159890, 24196241686, 24099535073, 24002034932, 23903735909,
  23804632398, 23704718528, 23603988140, 23502434773, 23400051635, 23296831668, 23192767315, 23087850603, 22982073104, 22875425889,
  22767899477, 22659483780, 22550168029, 22439940727, 22328789456, 22216700810, 22103660238, 21989651843, 21874658140, 21758659686,
  21641634638, 21523558086, 21404400332, 21284766930, 21164665802, 21044083569, 20923001246, 20801426776, 20679357277, 20556883445,
  20433830979, 20310280165, 20186227992, 20061671406, 19936607313, 19811032574, 19684944008, 19558338388, 19431206540, 19303551050,
  19175368551, 19046655625, 18917408806, 18787624573, 18657293165, 18526417154, 18394992858, 18263016552, 18130484428, 17997386164,
  17863724319, 17729494929, 17594693938, 17459317238, 17323360654, 17186819943, 17049690788, 16911961875, 16773635677, 16634707657,
  16495173195, 16355027591, 16214266064, 16072971520, 15931212337, 15788807176, 15645765650, 15502067480, 15357707166, 15212694495,
  15067008379, 14920643024, 14773687548, 14626040757, 14477696471, 14328648414, 14178890149, 14028415120, 13877216649, 13725305034,
  13572656113, 13419262764, 13265117671, 13110231388, 12954578236, 12798150425, 12640958662, 12482976010, 12324251662, 12164738759,
  12004409046, 11843253517, 11681262894, 11518427681, 11354758988, 11190225903, 11024818146, 10858525175, 10691336111, 10523262265,
  10354269622, 10184346327, 10013480191, 9841692956, 9668955472, 9495202356, 9320474156, 9144744400, 8967975972, 8790194733,
  8611340522, 8431448763, 8250445060, 8068350615, 7885136636, 7700782300, 7515271698, 7328580556, 7140683397, 6951561323,
  6761190700, 6569547029, 6376606584, 6182337056, 5986734407, 5789743307, 5591331928, 5391466710, 5190111920, 4987229363,
  4782779260, 4576718055, 4369000323, 4159576725, 3948405815, 3735415729, 3520544668, 3303725605, 3084885017, 2863942215,
  2640808773, 2415386131, 2187568727, 1957225467, 1724215387, 1488376383, 1249518871, 1007420329, 761809097, 512353396,
  258632761, 0]

private def eVec130 : List Nat :=
[0, 7632350, 15244698, 22836862, 30408661, 37959916, 45490449, 53000082, 60488640, 67955946,
  75401828, 82826112, 90228627, 97609202, 104967668, 112303857, 119617600, 126908733, 134177090, 141422507,
  148644823, 155843874, 163019501, 170171545, 177299847, 184404250, 191484599, 198540739, 205572517, 212579779,
  219562375, 226520154, 233452968, 240360669, 247243109, 254100144, 260931629, 267737421, 274517378, 281271358,
  287999223, 294700833, 301376050, 308024739, 314646764, 321241992, 327810289, 334351523, 340865565, 347352283,
  353811551, 360243241, 366647227, 373023385, 379371589, 385691719, 391983651, 398247267, 404482447, 410689073,
  416867027, 423016195, 429136462, 435227714, 441289839, 447322725, 453326263, 459300344, 465244860, 471159704,
  477044771, 482899956, 488725158, 494520273, 500285201, 506019842, 511724098, 517397873, 523041069, 528653593,
  534235351, 539786250, 545306199, 550795109, 556252891, 561679457, 567074721, 572438598, 577771005, 583071858,
  588341078, 593578582, 598784293, 603958133, 609100025, 614209895, 619287668, 624333272, 629346634, 634327686,
  639276357, 644192581, 649076289, 653927418, 658745902, 663531679, 668284687, 673004866, 677692156, 682346500,
  686967839, 691556119, 696111286, 700633285, 705122065, 709577574, 713999764, 718388585, 722743991, 727065934,
  731354371, 735609257, 739830550, 744018208, 748172191, 752292459, 756378975, 760431702, 764450604, 768435646,
  772386796, 776304020, 780187288, 784036569, 787851835, 791633057, 795380209, 799093266, 802772202, 806416995,
  810027621, 813604060, 817146291, 820654296, 824128056, 827567553, 830972773, 834343700, 837680320, 840982621,
  844250590, 847484217, 850683492, 853848407, 856978952, 860075123, 863136912, 866164315, 869157328, 872115949,
  875040175, 877930006, 880785442, 883606483, 886393132, 889145392, 891863265, 894546758, 897195875, 899810624,
  902391011, 904937045, 907448736, 909926093, 912369128, 914777852, 917152278, 919492420, 921798293, 924069911,
  926307290, 928510449, 930679404, 932814174, 934914779, 936981239, 939013576, 941011810, 942975964, 944906063,
  946802130, 948664191, 950492270, 952286395, 954046592, 955772892, 957465323, 959123918, 960748711, 962339736,
  963897030, 965420630, 966910576, 968366909, 969789671, 971178904, 972534654, 973856966, 975145889, 976401469,
  977623758, 978812805, 979968664, 981091387, 982181029, 983237645, 984261293, 985252029, 986209912, 987135003,
  988027363, 988887052, 989714135, 990508674, 991270735, 992000384, 992697686, 993362710, 993995523, 994596196,
  995164797, 995701399, 996206073, 996678891, 997119926, 997529253, 997906946, 998253081, 998567734, 998850982,
  999102902, 999323574, 999513075, 999671485, 999798884, 999895354, 999960975, 999995830, 1000000000, 999973569,
  999916621, 999829240, 999711510, 999563516, 999385344, 999177081, 998938812, 998670624, 998372606, 998044844,
  997687428, 997300445, 996883986, 996438139, 995962994, 995458641, 994925171, 994362675, 993771243, 993150968,
  992501941, 991824255, 991118001, 990383272, 989620161, 988828762, 988009167, 987161471, 986285766, 985382149,
  984450712, 983491550, 982504758, 981490430, 980448663, 979379550, 978283188, 977159672, 976009097, 974831560,
  973627157, 972395982, 971138133, 969853707, 968542798, 967205504, 965841921, 964452146, 963036276, 961594407,
  960126636, 958633060, 957113776, 955568881, 953998471, 952402644, 950781497, 949135127, 947463631, 945767105,
  944045647, 942299354, 940528323, 938732651, 936912434, 935067770, 933198756, 931305487, 929388062, 927446577,
  925481129, 923491813, 921478727, 919441967, 917381715, 915298152, 913191457, 911061809, 908909383, 906734355,
  904536899, 902317187, 900075391, 897811680, 895526223, 893219187, 890890738, 888541042, 886170260, 883778557,
  881366091, 878933024, 876479514, 874005718, 871511791, 868997890, 866464167, 863910775, 861337865, 858745588,
  856134092, 853503525, 850854034, 848185765, 845498861, 842793467, 840069724, 837327774, 834567757, 831789812,
  828994076, 826180686, 823349779, 820501489, 817635949, 814753293, 811853652, 808937157, 806003937, 803054121,
  800087836, 797105211, 794106369, 791091436, 788060535, 785013790, 781951322, 778873253, 775779702, 772670788,
  769546629, 766407344, 763253047, 760083855, 756899883, 753701243, 750488049, 747260412, 744018445, 740762256,
  737491956, 734207652, 730909454, 727597467, 724271797, 720932551, 717579831, 714213743, 710834388, 707441870,
  704036288, 700617744, 697186337, 693742166, 690285330, 686815926, 683334050, 679839799, 676333267, 672814549,
  669283740, 665740931, 662186215, 658619684, 655041429, 651451539, 647850105, 644237215, 640612957, 636977419,
  633330687, 629672848, 626003987, 622324189, 618633538, 614932117, 611220009, 607497297, 603764062, 600020385,
  596266346, 592502025, 588727502, 584942853, 581148159, 577343495, 573528938, 569704565, 565870452, 562026672,
  558173300, 554310411, 550438076, 546556370, 542665364, 538765130, 534855738, 530937259, 527009763, 523073319,
  519127997, 515173864, 511210989, 507248114, 503285239, 499322364, 495359489, 491396614, 487433739, 483470864,
  479507989, 475545114, 471582239, 467619364, 463656489, 459693614, 455730739, 451767864, 447804988, 443842112,
  439879236, 435916360, 431953484, 427990608, 424027732, 420064856, 416101980, 412139104, 408176228, 404213352,
  400250476, 396287600, 392324724, 388361848, 384398972, 380436096, 376473220, 372510344, 368547468, 364584592,
  360621716, 356658840, 352695964, 348733088, 344770212, 340807336, 336844460, 332881584, 328918708, 324955832,
  320992956, 317030080, 313067204, 309104328, 305141452, 301178576, 297215700, 293252824, 289289948, 285327072,
  281364196, 277401320, 273438444, 269475568, 265512692, 261549816, 257586940, 253624064, 249661188, 245698312,
  241735436, 237772560, 233809684, 229846808, 225883932, 221921056, 217958180, 213995304, 210032428, 206069552,
  202106676, 198143800, 194180924, 190218048, 186255172, 182292296, 178329420, 174366544, 170403668, 166440792,
  162477916, 158515040, 154552164, 150589288, 146626412, 142663536, 138700660, 134737784, 130774908, 126812032,
  122849156, 118886280, 114923404, 110960528, 106997652, 103034776, 99071900, 95109024, 91146148, 87183272,
  83220396, 79257520, 75294644, 71331768, 67368892, 63406016, 59443140, 55480264, 51517388, 47554512,
  43591636, 39628760, 35665884, 31703008, 27740132, 23777256, 19814380, 15851504, 11888628, 7925752,
  3962876, 0]

private def u130 : List Nat :=
[0, 209637494, 418555408, 626753744, 834232504, 1040991690, 1247031304, 1452351349, 1656951828, 1860832743,
  2063994099, 2266435898, 2468158145, 2669160844, 2869443999, 3069007616, 3267851699, 3465976253, 3663381284, 3860066798,
  4056032801, 4251279300, 4445806300, 4639613809, 4832701833, 5025070379, 5216719455, 5407649068, 5597859227, 5787349937,
  5976121208, 6164173047, 6351505462, 6538118461, 6724012052, 6909186244, 7093641044, 7277376461, 7460392502, 7642689176,
  7824266490, 8005124451, 8185263067, 8364682345, 8543382292, 8721362915, 8898624220, 9075166213, 9250988899, 9426092283,
  9600476369, 9774141161, 9947086662, 10119312875, 10290819801, 10461607441, 10631675796, 10801024864, 10969654644, 11137565131,
  11304756321, 11471228209, 11636980787, 11802014047, 11966327978, 12129922569, 12292797806, 12454953674, 12616390156, 12777107235,
  12937104892, 13096383108, 13254941862, 13412781134, 13569900902, 13726301144, 13881981839, 14036942963, 14191184495, 14344706411,
  14497508690, 14649591309, 14800954246, 14951597480, 15101520990, 15250724755, 15399208755, 15546972970, 15694017383, 15840341975,
  15985946729, 16130831630, 16274996662, 16418441812, 16561167066, 16703172412, 16844457840, 16985023340, 17124868904, 17263994525,
  17402400197, 17540085916, 17677051679, 17813297484, 17948823331, 18083629220, 18217715155, 18351081139, 18483727178, 18615653279,
  18746859451, 18877345704, 19007112050, 19136158502, 19264485075, 19392091784, 19518978648, 19645145685, 19770592916, 19895320363,
  20019328049, 20142615998, 20265184237, 20387032792, 20508161692, 20628570966, 20748260645, 20867230761, 20985481346, 21103012433,
  21219824057, 21335916253, 21451289058, 21565942508, 21679876641, 21793091495, 21905587108, 22017363520, 22128420770, 22238758897,
  22348377941, 22457277942, 22565458941, 22672920976, 22779664088, 22885688316, 22990993699, 23095580275, 23199448082, 23302597157,
  23405027537, 23506739256, 23607732349, 23708006848, 23807562786, 23906400192, 24004519094, 24101919519, 24198601492, 24294565035,
  24389810168, 24484336908, 24578145271, 24671235269, 24763606912, 24855260205, 24946195150, 25036411747, 25125909991, 25214689873,
  25302751379, 25390094492, 25476719189, 25562625443, 25647813220, 25732282482, 25816033183, 25899065273, 25981378694, 26062973381,
  26143849261, 26224006255, 26303444275, 26382163223, 26460162994, 26537443471, 26614004528, 26689846028, 26764967822, 26839369748,
  26913051632, 26986013285, 27058254504, 27129775068, 27200574738, 27270653294, 27340010535, 27408646276, 27476560348, 27543752599,
  27610222892, 27675971111, 27740997151, 27805300921, 27868882345, 27931741361, 27993877920, 28055291987, 28115983540, 28175952569,
  28235199075, 28293723073, 28351524588, 28408603655, 28464960321, 28520594643, 28575506688, 28629696531, 28683164257, 28735909960,
  28787933743, 28839235714, 28889815992, 28939674701, 28988811973, 29037227946, 29084922765, 29131896581, 29178149549, 29223681830,
  29268493590, 29312584999, 29355956231, 29398607465, 29440538882, 29481750671, 29522243035, 29562016176, 29601070300, 29639405612,
  29677022318, 29713920624, 29750100736, 29785562860, 29820307205, 29854333979, 29887643388, 29920235635, 29952110921, 29983269444,
  30013711399, 30043436976, 30072446364, 30100739745, 30128317297, 30155179194, 30181325604, 30206756689, 30231472605, 30255473502,
  30278759526, 30301330817, 30323187505, 30344329713, 30364757554, 30384471132, 30403470543, 30421755871, 30439327191, 30456184566,
  30472328047, 30487757674, 30502473475, 30516475464, 30529763642, 30542337997, 30554198504, 30565345119, 30575777785, 30585496427,
  30594500954, 30602791257, 30610367209, 30617228665, 30623375458, 30628807402, 30633524290, 30637525893, 30640811960, 30643382215,
  30645236358, 30646374063, 30646794978, 30646498723, 30645484891, 30643753043, 30641302712, 30638133397, 30634244564, 30629635644,
  30624306031, 30618255081, 30611482108, 30603986386, 30595767143, 30586823563, 30577154780, 30566759877, 30555637883, 30543787770,
  30531208448, 30517898764, 30503857495, 30489083346, 30473574942, 30457330823, 30440349439, 30422629138, 30404168159, 30384964621,
  30365016507, 30344321647, 30322877697, 30300682102, 30277736986, 30254044516, 30229606740, 30204425544, 30178502862, 30151840589,
  30124441304, 30096306225, 30067437179, 30037835955, 30007504305, 29976443944, 29944656549, 29912143761, 29878907182, 29844948332,
  29810268738, 29774869891, 29738753243, 29701920209, 29664372166, 29626110405, 29587136227, 29547450894, 29507055630, 29465951621,
  29424139964, 29381621767, 29338398100, 29294469992, 29249838433, 29204504374, 29158468725, 29111732357, 29064296046, 29016160582,
  28967326714, 28917795149, 28867566553, 28816641550, 28765021397, 28712707866, 28659701323, 28606002203, 28551610783, 28496527294,
  28440752042, 28384285167, 28327126766, 28269277619, 28210737721, 28151507020, 28091585416, 28030972761, 27969668857, 27907673456,
  27844986392, 27781607314, 27717535818, 27652771448, 27587313833, 27521162406, 27454316545, 27386775716, 27318539180, 27249606584,
  27179977217, 27109650155, 27038624412, 26966898939, 26894472622, 26821344441, 26747513145, 26672977415, 26597735860, 26521787016,
  26445129519, 26367761751, 26289682018, 26210888543, 26131379731, 26051153776, 25970208381, 25888541580, 25806151218, 25723034871,
  25639190332, 25554614949, 25469306364, 25383261662, 25296478116, 25208952798, 25120682641, 25031664480, 24941894989, 24851370670,
  24760087906, 24668042928, 24575231806, 24481650459, 24387294587, 24292159894, 24196241690, 24099535077, 24002034936, 23903735913,
  23804632401, 23704718531, 23603988143, 23502434776, 23400051638, 23296831671, 23192767318, 23087850606, 22982073107, 22875425892,
  22767899480, 22659483783, 22550168032, 22439940730, 22328789459, 22216700813, 22103660241, 21989651846, 21874658143, 21758659689,
  21641634641, 21523558089, 21404400335, 21284766933, 21164665805, 21044083572, 20923001249, 20801426779, 20679357280, 20556883448,
  20433830982, 20310280168, 20186227995, 20061671409, 19936607316, 19811032577, 19684944011, 19558338391, 19431206543, 19303551053,
  19175368554, 19046655628, 18917408809, 18787624576, 18657293168, 18526417157, 18394992861, 18263016555, 18130484431, 17997386167,
  17863724322, 17729494931, 17594693940, 17459317240, 17323360656, 17186819945, 17049690790, 16911961877, 16773635679, 16634707659,
  16495173197, 16355027593, 16214266066, 16072971522, 15931212339, 15788807178, 15645765652, 15502067482, 15357707168, 15212694497,
  15067008381, 14920643026, 14773687550, 14626040759, 14477696473, 14328648416, 14178890151, 14028415122, 13877216651, 13725305036,
  13572656115, 13419262766, 13265117673, 13110231390, 12954578238, 12798150427, 12640958664, 12482976012, 12324251664, 12164738761,
  12004409048, 11843253519, 11681262896, 11518427683, 11354758990, 11190225905, 11024818148, 10858525177, 10691336113, 10523262267,
  10354269624, 10184346328, 10013480192, 9841692957, 9668955473, 9495202357, 9320474157, 9144744401, 8967975973, 8790194734,
  8611340523, 8431448764, 8250445061, 8068350616, 7885136637, 7700782301, 7515271699, 7328580557, 7140683398, 6951561324,
  6761190701, 6569547030, 6376606585, 6182337057, 5986734408, 5789743308, 5591331929, 5391466711, 5190111921, 4987229364,
  4782779261, 4576718056, 4369000324, 4159576726, 3948405816, 3735415730, 3520544669, 3303725606, 3084885018, 2863942216,
  2640808774, 2415386132, 2187568728, 1957225468, 1724215388, 1488376384, 1249518872, 1007420330, 761809098, 512353397,
  258632762, 0]

private def c170_out : List Nat :=
[0, 176031008, 351460293, 526287851, 700513678, 874137770, 1047160124, 1219580736, 1391399604, 1562616725,
  1733232096, 1903245715, 2072657579, 2241467687, 2409676035, 2577282622, 2744287444, 2910690499, 3076491784, 3241691296,
  3406289031, 3570284986, 3733679156, 3896471536, 4058662121, 4220250905, 4381237882, 4541623044, 4701406384, 4860587892,
  5019167559, 5177145374, 5334521325, 5491295399, 5647467582, 5803037859, 5958006213, 6112372626, 6266137078, 6419299548,
  6571860013, 6723818448, 6875174827, 7025929121, 7176081300, 7325631331, 7474579178, 7622924805, 7770668171, 7917809235,
  8064347950, 8210284269, 8355618141, 8500349511, 8644478322, 8788004513, 8930928019, 9073248773, 9214966701, 9356081728,
  9496593773, 9636502751, 9775808572, 9914511141, 10052610358, 10190106117, 10326998308, 10463286813, 10598971508, 10734052262,
  10868528938, 11002401391, 11135669467, 11268333004, 11400391830, 11531845784, 11662694712, 11792938473, 11922576937, 12051609984,
  12180037502, 12307859387, 12435075544, 12561685885, 12687690330, 12813088808, 12937881255, 13062067614, 13185647835, 13308621877,
  13430989703, 13552751286, 13673906603, 13794455638, 13914398383, 14033734835, 14152464997, 14270588877, 14388106490, 14505017857,
  14621323005, 14737021966, 14852114777, 14966601481, 15080482125, 15193756760, 15306425444, 15418488237, 15529945204, 15640796415,
  15751041942, 15860681864, 15969716261, 16078145217, 16185968821, 16293187164, 16399800341, 16505808451, 16611211594, 16716009875,
  16820203399, 16923792278, 17026776623, 17129156548, 17230932169, 17332103605, 17432670975, 17532634401, 17631994006, 17730749915,
  17828902255, 17926451153, 18023396738, 18119739139, 18215478487, 18310614913, 18405148548, 18499079525, 18592407976, 18685134034,
  18777257831, 18868779499, 18959699170, 19050016977, 19139733050, 19228847520, 19317360516, 19405272167, 19492582601, 19579291944,
  19665400321, 19750907856, 19835814670, 19920120882, 20003826611, 20086931976, 20169437099, 20251342099, 20332647092, 20413352192,
  20493457508, 20572963147, 20651869211, 20730175799, 20807883009, 20884990934, 20961499664, 21037409282, 21112719868, 21187431497,
  21261544237, 21335058153, 21407973304, 21480289744, 21552007519, 21623126671, 21693647235, 21763569240, 21832892709, 21901617657,
  21969744095, 22037272028, 22104201451, 22170532353, 22236264714, 22301398506, 22365933693, 22429870231, 22493208066, 22555947135,
  22618087366, 22679628676, 22740570975, 22800914160, 22860658118, 22919802726, 22978347851, 23036293347, 23093639056, 23150384808,
  23206530420, 23262075697, 23317020430, 23371364397, 23425107361, 23478249071, 23530789260, 23582727646, 23634063932, 23684797804,
  23734928929, 23784456959, 23833381526, 23881702244, 23929418706, 23976530487, 24023037139, 24068938195, 24114233163, 24158921528,
  24203002751, 24246476266, 24289341482, 24331597780, 24373244511, 24414280996, 24454706524, 24494520352, 24533721700, 24572309752,
  24610283652, 24647642502, 24684385362, 24720511243, 24756019106, 24790907859, 24825176352, 24858823370, 24891847631, 24924247776,
  24956022362, 24987169851, 25017688597, 25047576821, 25076835951, 25105467396, 25133472909, 25160854393, 25187613184, 25213750600,
  25239267914, 25264166408, 25288447344, 25312111966, 25335161500, 25357597127, 25379420035, 25400631395, 25421232358, 25441224057,
  25460607580, 25479383969, 25497554303, 25515119694, 25532081128, 25548439545, 25564195975, 25579351403, 25593906823, 25607863351,
  25621221885, 25633983276, 25646148385, 25657718111, 25668693277, 25679074686, 25688863122, 25698059350, 25706664115, 25714678173,
  25722102261, 25728937066, 25735183255, 25740841506, 25745912478, 25750396872, 25754295306, 25757608284, 25760336353, 25762480039,
  25764040399, 25765017459, 25765411716, 25765223647, 25764453709, 25763102337, 25761169945, 25758656926, 25755563652, 25751890438,
  25747637613, 25742805485, 25737394339, 25731404438, 25724836022, 25717689274, 25709964390, 25701661543, 25692780883, 25683322538,
  25673286572, 25662673066, 25651482076, 25639713635, 25627367749, 25614444402, 25600943553, 25586865134, 25572209012, 25556975069,
  25541163161, 25524773118, 25507804743, 25490257812, 25472132590, 25453429743, 25434148866, 25414289612, 25393851519, 25372834093,
  25351236902, 25329059391, 25306300976, 25282961599, 25259040608, 25234537318, 25209451011, 25183780935, 25157526305, 25130686301,
  25103260167, 25075247011, 25046645903, 25017455876, 24987676031, 24957305323, 24926342666, 24894787045, 24862637292, 24829892535,
  24796551631, 24762613278, 24728076129, 24692938790, 24657199818, 24620857846, 24583911331, 24546358680, 24508198247, 24469428331,
  24430047308, 24390053363, 24349444622, 24308219150, 24266375152, 24223910671, 24180823378, 24137111195, 24092771900, 24047803067,
  24002202435, 23955967403, 23909095594, 23861584206, 23813430579, 23764631899, 23715185245, 23665087620, 23614335902, 23562926836,
  23510857077, 23458123158, 23404721490, 23350648364, 23295899904, 23240472230, 23184361162, 23127562355, 23070071292, 23011883273,
  22952993400, 22893396569, 22833087449, 22772060473, 22710309817, 22647829444, 22584612932, 22520653530, 22455944133, 22390477243,
  22324244930, 22257238790, 22189449885, 22120868708, 22051485034, 21981287864, 21910265307, 21838404419, 21765691017, 21692109390,
  21617641945, 21542268680, 21465965522, 21389274563, 21312194063, 21234783861, 21157071203, 21078961668, 21000453452, 20921540468,
  20842225140, 20762505609, 20682379994, 20601846396, 20520898507, 20439538778, 20357765248, 20275575936, 20192968839, 20109937413,
  20026475028, 19942588726, 19858285634, 19773545141, 19688360388, 19602747922, 19516700852, 19430221717, 19343332206, 19255996544,
  19168207587, 19079967827, 18991284691, 18902145974, 18812549246, 18722492039, 18631971875, 18540986234, 18449537671, 18357623636,
  18265236376, 18172373235, 18079036801, 17985224385, 17890943908, 17796181987, 17700919636, 17605164793, 17508914575, 17412259675,
  17315025789, 17217293200, 17119058893, 17020319813, 16921072861, 16821314896, 16721042733, 16620253143, 16518936947, 16417096730,
  16314729120, 16211830696, 16108397987, 16004427471, 15899909381, 15794846287, 15689234503, 15583070300, 15476349865, 15369062873,
  15261211879, 15152792914, 15043801918, 14934234779, 14824087318, 14713355286, 14602034363, 14490113230, 14377594355, 14264473195,
  14150745126, 14036405443, 13921449359, 13805959775, 13690005064, 13573403881, 13456165834, 13338270637, 13219712784, 13100502056,
  12980617359, 12860052893, 12738897768, 12617050785, 12494505756, 12371256398, 12247296266, 12122618797, 11997217306, 11871102082,
  11744248955, 11616650794, 11488300275, 11359207944, 11229348112, 11098712979, 10967313244, 10835121958, 10702188305, 10568465415,
  10433925021, 10298558106, 10162355381, 10025307338, 9887425074, 9748677665, 9609054816, 9468545972, 9327140239, 9184848912,
  9041637963, 8897495519, 8752409374, 8606401253, 8459441987, 8311466175, 8162514345, 8012560004, 7861566015, 7709558215,
  7556476420, 7402356029, 7247122620, 7090797367, 6933351449, 6774764012, 6615019115, 6454092450, 6291958504, 6128598341,
  5963988286, 5798103797, 5630921102, 5462407841, 5292559925, 5121321967, 4948662076, 4774546627, 4598939816, 4421803369,
  4243097422, 4062778327, 3880800556, 3697114658, 3511679060, 3324421758, 3135280796, 2944188966, 2751072542, 2555850598,
  2358434433, 2158725160, 1956616828, 1751977866, 1544666711, 1334520493, 1121348604, 904927091, 684982144, 461178403,
  233088240, 0]

private def c171_out : List Nat :=
[0, 175271472, 349944369, 524018691, 697494436, 870371605, 1042650197, 1214330213, 1385411652, 1555894515,
  1725778803, 1895064516, 2063751654, 2231840217, 2399330206, 2566221621, 2732514461, 2898208727, 3063304417, 3227801530,
  3391700065, 3555000020, 3717701392, 3879804178, 4041308374, 4202213976, 4362520979, 4522229377, 4681339162, 4839850327,
  4997762863, 5155076760, 5311792007, 5467908592, 5623426501, 5778345719, 5932666229, 6086388013, 6239511051, 6392035322,
  6543960803, 6695287468, 6846015291, 6996144242, 7145674289, 7294605399, 7442937536, 7590670661, 7737804732, 7884339705,
  8030275534, 8175612168, 8320349554, 8464487635, 8608026351, 8750965639, 8893305432, 9035045657, 9176186240, 9316727101,
  9456668155, 9596009313, 9734750481, 9872891559, 10010432443, 10147373022, 10283713180, 10419452793, 10554591731, 10689129858,
  10823067028, 10956403089, 11089137879, 11221271227, 11352802972, 11483732961, 11614061052, 11743787116, 11872911032, 12001432688,
  12129351980, 12256668811, 12383383093, 12509494745, 12635003695, 12759909877, 12884213233, 13007913711, 13131011268, 13253505867,
  13375397477, 13496686074, 13617371640, 13737454164, 13856933641, 13975810071, 14094083460, 14211753820, 14328821169, 14445285531,
  14561146934, 14676405413, 14791061007, 14905113760, 15018563720, 15131410940, 15243655477, 15355297392, 15466336751, 15576773623,
  15686608081, 15795840202, 15904470066, 16012497756, 16119923360, 16226746969, 16332968676, 16438588578, 16543606773, 16648023363,
  16751838455, 16855052155, 16957664571, 17059675815, 17161085999, 17261895239, 17362103650, 17461711351, 17560718462, 17659125103,
  17756931396, 17854137465, 17950743433, 18046749425, 18142155567, 18236961984, 18331168803, 18424776150, 18517784152, 18610192936,
  18702002628, 18793213354, 18883825239, 18973838409, 19063252988, 19152069099, 19240286866, 19327906409, 19414927849, 19501351304,
  19587176892, 19672404727, 19757034924, 19841067594, 19924502849, 20007340805, 20089581575, 20171225269, 20252271993, 20332721851,
  20412574943, 20491831365, 20570491209, 20648554566, 20726021523, 20802892163, 20879166563, 20954844797, 21029926932, 21104413031,
  21178303152, 21251597348, 21324295665, 21396398144, 21467904820, 21538815721, 21609130871, 21678850285, 21747973973, 21816501939,
  21884434181, 21951770688, 22018511443, 22084656420, 22150205584, 22215158893, 22279516297, 22343277736, 22406443140, 22469012431,
  22530985522, 22592362314, 22653142700, 22713326560, 22772913766, 22831904179, 22890297646, 22948094004, 23005293077, 23061894677,
  23117898603, 23173304641, 23228112563, 23282322126, 23335933074, 23388945135, 23441358022, 23493171433, 23544385048, 23594998530,
  23645011525, 23694423661, 23743234547, 23791443772, 23839050905, 23886055495, 23932457070, 23978255134, 24023449168, 24068038628,
  24112022946, 24155401526, 24198173746, 24240338953, 24281896465, 24322845568, 24363185515, 24402915525, 24442034778, 24480542416,
  24518437540, 24555719206, 24592386424, 24628438155, 24663873304, 24698690720, 24732889189, 24766467428, 24799424078, 24831757698,
  24863466750, 24894549590, 24925004441, 24954832709, 24984035779, 25012615380, 25040573389, 25067911119, 25094629867, 25120730886,
  25146215435, 25171084756, 25195340071, 25218982585, 25242013460, 25264433863, 25286244945, 25307447838, 25328043655, 25348033464,
  25367418290, 25386199191, 25404377262, 25421953470, 25438928736, 25455304074, 25471080451, 25486258842, 25500840345, 25514825841,
  25528216165, 25541012161, 25553214712, 25564824624, 25575842684, 25586269661, 25596106303, 25605353341, 25614011516, 25622081550,
  25629564114, 25636459861, 25642769455, 25648493540, 25653632803, 25658187849, 25662159167, 25665547291, 25668352735, 25670576540,
  25672218721, 25673279763, 25673760130, 25673660266, 25672980595, 25671721519, 25669883419, 25667466655, 25664471532, 25660898367,
  25656747457, 25652019076, 25646713477, 25640830890, 25634371487, 25627335454, 25619722955, 25611534130, 25602769097, 25593427912,
  25583510647, 25573017348, 25561948039, 25550302720, 25538081365, 25525283924, 25511910322, 25497960419, 25483434089, 25468331181,
  25452651518, 25436394896, 25419561084, 25402150337, 25384163310, 25365599592, 25346458831, 25326740559, 25306444277, 25285569548,
  25264115814, 25242082485, 25219469496, 25196276191, 25172501882, 25148145848, 25123207334, 25097685551, 25071579676, 25044888951,
  25017612481, 24989749334, 24961298542, 24932259203, 24902630271, 24872410659, 24841599350, 24810195176, 24778197262, 24745604465,
  24712415484, 24678628971, 24644243533, 24609257729, 24573670191, 24537479379, 24500683701, 24463281513, 24425271117, 24386650891,
  24347419024, 24307573645, 24267112823, 24226034765, 24184337519, 24142018760, 24099076416, 24055508271, 24011311905, 23966485063,
  23921025151, 23874929797, 23828196209, 23780821734, 23732803566, 23684138795, 23634824432, 23584857366, 23534234353, 23482952058,
  23431007028, 23378395685, 23325114334, 23271159113, 23216526157, 23161211300, 23105210215, 23048518402, 22991131180, 22933043670,
  22874250789, 22814747229, 22754527445, 22693585637, 22631915795, 22569511524, 22506366102, 22442472456, 22377823121, 22312410204,
  22246225338, 22179259627, 22111503608, 22042947104, 21973579170, 21903387971, 21832360628, 21760483026, 21687739533, 21614112647,
  21539582467, 21464125047, 21388281557, 21312050266, 21235429434, 21158478900, 21081225910, 21003576043, 20925527496, 20847074180,
  20768218520, 20688958657, 20609292711, 20529218781, 20448730560, 20367830499, 20286516637, 20204786993, 20122639565, 20040067807,
  19957065090, 19873638457, 19789795033, 19705514208, 19620789123, 19535636326, 19450048924, 19364029457, 19277599615, 19190723622,
  19103394333, 19015614241, 18927390773, 18838711725, 18749574666, 18659977127, 18569916631, 18479390658, 18388401763, 18296947397,
  18205019806, 18112616334, 18019739569, 17926386822, 17832566013, 17738263761, 17643461078, 17548165904, 17452375355, 17356180123,
  17259405905, 17162132984, 17064358346, 16966078934, 16867291651, 16767993355, 16668180861, 16567850939, 16466994412, 16365613863,
  16263705921, 16161267165, 16058294125, 15954783277, 15850724856, 15746121430, 15640969314, 15535264779, 15429004013, 15322176689,
  15214785363, 15106826066, 14998294739, 14889187269, 14779499476, 14669227113, 14558365858, 14446904393, 14334845186, 14222183694,
  14108915293, 13995035278, 13880538863, 13765508948, 13650013905, 13533872391, 13417094012, 13299658484, 13181560300, 13062809241,
  12943384213, 12823279416, 12702583960, 12581196645, 12459111285, 12336321595, 12212821132, 12088603331, 11963661508, 11838005952,
  11711612493, 11584474001, 11456583151, 11327950489, 11198550325, 11068374860, 10937434793, 10805703176, 10673229191, 10539965969,
  10405885243, 10270977997, 10135234941, 9998646566, 9861223970, 9722936229, 9583773048, 9443723872, 9302777807, 9160946149,
  9018194868, 8874512092, 8729885616, 8584337164, 8437837567, 8290321424, 8141829263, 7992334590, 7841800270, 7690252138,
  7537630011, 7383969288, 7229195547, 7073329962, 6916343712, 6758215944, 6598930716, 6438463720, 6276789442, 6113888948,
  5949738562, 5784313741, 5617590714, 5449537122, 5280148875, 5109370585, 4937170362, 4763514582, 4588367439, 4411690661,
  4233444383, 4053584957, 3872066855, 3688840625, 3503864695, 3317067062, 3128385768, 2937753606, 2745096850, 2550334574,
  2353378077, 2154128473, 1952479810, 1748300516, 1541449030, 1331762481, 1119050261, 903088416, 683603137, 460259065,
  232628571, 0]

private def c172_m0 : List Nat :=
[0, 173088563, 345585850, 517491885, 688806694, 859530301, 1029662731, 1199204009, 1368154158, 1536513203,
  1704281166, 1871458071, 2038043940, 2204038795, 2369442657, 2534255547, 2698477485, 2862108490, 3025148581, 3187597775,
  3349456089, 3510723539, 3671400139, 3831485903, 3990980843, 4149884970, 4308198295, 4465920826, 4623052570, 4779593533,
  4935543719, 5090903130, 5245671767, 5399849629, 5553436712, 5706433012, 5858838522, 6010653232, 6161877131, 6312510204,
  6462552436, 6612003807, 6760864296, 6909133878, 7056812526, 7203900210, 7350396896, 7496302547, 7641617123, 7786340580,
  7930472870, 8074013942, 8216963740, 8359322205, 8501089272, 8642264872, 8782848932, 8922841372, 9062242109, 9201051053,
  9339268108, 9476893173, 9613926140, 9750366894, 9886215313, 10021471267, 10156134618, 10290205219, 10423682915, 10556567558,
  10688859010, 10820557141, 10951661830, 11082172965, 11212090446, 11341414182, 11470144087, 11598280084, 11725822104, 11852770084,
  11979123968, 12104883708, 12230049262, 12354620594, 12478597676, 12601980486, 12724769007, 12846963229, 12968563147, 13089568762,
  13209980082, 13329797119, 13449019890, 13567648418, 13685682731, 13803122862, 13919968850, 14036220739, 14151878576, 14266942412,
  14381412305, 14495288315, 14608570506, 14721258946, 14833353708, 14944854866, 15055762499, 15166076690, 15275797524, 15384925089,
  15493459476, 15601400780, 15708749098, 15815504530, 15921667178, 16027237146, 16132214541, 16236599474, 16340392056, 16443592399,
  16546200617, 16648216826, 16749641143, 16850473687, 16950714578, 17050363937, 17149421886, 17247888548, 17345764046, 17443048504,
  17539742047, 17635844800, 17731356887, 17826278434, 17920609565, 18014350406, 18107501081, 18200061713, 18292032426, 18383413343,
  18474204585, 18564406274, 18654018529, 18743041468, 18831475209, 18919319868, 19006575558, 19093242391, 19179320477, 19264809924,
  19349710838, 19434023326, 19517747497, 19600883458, 19683431312, 19765391158, 19846763093, 19927547209, 20007743596, 20087352338,
  20166373518, 20244807216, 20322653507, 20399912459, 20476584138, 20552668603, 20628165908, 20703076103, 20777399231, 20851135330,
  20924284432, 20996846563, 21068821743, 21140209984, 21211011294, 21281225673, 21350853116, 21419893610, 21488347136, 21556213666,
  21623493165, 21690185589, 21756290886, 21821808995, 21886739847, 21951083362, 22014839452, 22078008020, 22140588958, 22202582148,
  22263987462, 22324804761, 22385033895, 22444674703, 22503727012, 22562190637, 22620065379, 22677351028, 22734047360, 22790154138,
  22845671111, 22900598012, 22954934561, 23008680462, 23061835403, 23114399056, 23166371076, 23217751100, 23268538748, 23318733620,
  23368335298, 23417343343, 23465757297, 23513576680, 23560800989, 23607429699, 23653462259, 23698898094, 23743736604, 23787977159,
  23831619102, 23874661746, 23917104373, 23958946231, 24000186535, 24040824463, 24080859155, 24120289708, 24159115178, 24197334574,
  24234946856, 24271950930, 24308345647, 24344129795, 24379302094, 24413861190, 24447805646, 24481133933, 24513844415, 24545935327,
  24577408037, 24608263894, 24638504229, 24668130357, 24697143932, 24725546756, 24753340073, 24780525109, 24807103047, 24833075077,
  24858442372, 24883206088, 24907367361, 24930927285, 24953886962, 24976247476, 24998009893, 25019175261, 25039744585, 25059718824,
  25079098974, 25097886065, 25116081003, 25133684647, 25150697948, 25167121812, 25182957154, 25198205009, 25212866199, 25226941500,
  25240431697, 25253337614, 25265659999, 25277399582, 25288557074, 25299133168, 25309128537, 25318543867, 25327379824, 25335637025,
  25343316068, 25350417562, 25356942098, 25362890310, 25368262749, 25373059852, 25377282102, 25380929961, 25384004415, 25386505432,
  25388433446, 25389788872, 25390572104, 25390783517, 25390423463, 25389492276, 25387990268, 25385917695, 25383274829, 25380061919,
  25376279193, 25371926857, 25367005097, 25361514039, 25355453825, 25348824574, 25341626382, 25333859323, 25325523411, 25316618674,
  25307145117, 25297102721, 25286491444, 25275311219, 25263561955, 25251243537, 25238355785, 25224898533, 25210871590, 25196274741,
  25181107742, 25165370325, 25149062705, 25132185492, 25114738239, 25096720558, 25078131945, 25058971867, 25039239850, 25018935301,
  24998057596, 24976606634, 24954581725, 24931982147, 24908807147, 24885055938, 24860727699, 24835821576, 24810336779, 24784272382,
  24757627424, 24730400905, 24702591894, 24674199315, 24645222054, 24615659064, 24585509149, 24554771405, 24523444661, 24491527589,
  24459018815, 24425916920, 24392220438, 24357927976, 24323037968, 24287548799, 24251458802, 24214766255, 24177469513, 24139566741,
  24101056048, 24061935481, 24022203226, 23981857309, 23940895387, 23899315368, 23857115017, 23814291895, 23770843730, 23726767911,
  23682062049, 23636723336, 23590749103, 23544136530, 23496882691, 23448984585, 23400439087, 23351242942, 23301392804, 23250885208,
  23199716567, 23147883177, 23095381166, 23042206663, 22988355495, 22933823330, 22878605664, 22822697812, 22766094894, 22708791825,
  22650783298, 22592063770, 22532627444, 22472468315, 22411579994, 22349955770, 22287588578, 22224470967, 22160595058, 22095952503,
  22030534428, 21964331393, 21897333249, 21829529082, 21760907096, 21691454455, 21621157094, 21549999440, 21477964060, 21405031136,
  21331176827, 21256938153, 21182313410, 21107300866, 21031898781, 20956166994, 20880132751, 20803701630, 20726871829, 20649637260,
  20572000347, 20493959231, 20415512031, 20336656848, 20257387373, 20177706058, 20097610943, 20017100045, 19936171363, 19854818352,
  19773034382, 19690826495, 19608201818, 19525139740, 19441633402, 19357699351, 19273330696, 19188529975, 19103318879, 19017661632,
  18931551090, 18844989745, 18757985024, 18670524722, 18582606409, 18494227617, 18405385868, 18316078642, 18226308493, 18136072873,
  18045364028, 17954179302, 17862521283, 17770387282, 17677785220, 17584701714, 17491117778, 17397041350, 17302469547, 17207493061,
  17111937589, 17015883415, 16919327523, 16822266858, 16724698321, 16626618771, 16528025023, 16428913848, 16329276067, 16229114265,
  16128425070, 16027205061, 15925450767, 15823158666, 15720318991, 15616934311, 15513000942, 15408515153, 15303473133, 15197864555,
  15091691975, 14984951425, 14877638844, 14769750120, 14661281074, 14552227457, 14442584949, 14332342231, 14221501771, 14110059026,
  13998009372, 13885348104, 13772070435, 13658259266, 13543982970, 13429060202, 13313500570, 13197283788, 13080404350, 12962872037,
  12844665755, 12725779704, 12606302994, 12486134426, 12365267812, 12243696869, 12121415152, 11998416098, 11874693021, 11750256212,
  11625081500, 11499161754, 11372489650, 11245075734, 11116894317, 10987937599, 10858216278, 10727703407, 10596448169, 10464403694,
  10331541715, 10197853215, 10063328905, 9927959277, 9791755428, 9654686434, 9516742000, 9377911571, 9238184252, 9097571340,
  8956038805, 8813574775, 8670167045, 8525837339, 8380556488, 8234259091, 8086985676, 7938709750, 7789394176, 7639064791,
  7487661410, 7335219433, 7181664439, 7027017600, 6871250097, 6714341075, 6556274593, 6397026343, 6236570812, 6074889064,
  5911957424, 5747751349, 5582247069, 5415412223, 5247242722, 5077683178, 4906701702, 4734264668, 4560336272, 4384878240,
  4207850708, 4029210028, 3848910672, 3666903189, 3483146006, 3297567119, 3110104572, 2920691157, 2729253148, 2535709619,
  2339971869, 2141941011, 1941511094, 1738550547, 1532917807, 1324450004, 1112956530, 898213431, 679946899, 457821573,
  231409825, 0]

private def c172_out : List Nat :=
[0, 173083595, 345575931, 517477033, 688786927, 859505637, 1029633188, 1199169604, 1368114910, 1536469129,
  1704232285, 1871404401, 2037985499, 2203975602, 2369374731, 2534182906, 2698400148, 2862026476, 3025061908, 3187506462,
  3349360155, 3510623003, 3671295020, 3831376221, 3990866617, 4149766220, 4308075040, 4465793086, 4622920365, 4779456882,
  4935402642, 5090757647, 5245521898, 5399695394, 5553278131, 5706270105, 5858671309, 6010481734, 6161701368, 6312330197,
  6462368205, 6611815373, 6760671679, 6908937099, 7056611606, 7203695169, 7350187755, 7496089327, 7641399845, 7786119265,
  7930247540, 8073784618, 8216730443, 8359084956, 8500848092, 8642019783, 8782599955, 8922588529, 9061985421, 9200790542,
  9339003796, 9476625081, 9613654290, 9750091307, 9885936011, 10021188272, 10155847952, 10289914904, 10423388973, 10556270011,
  10688557881, 10820252452, 10951353602, 11081861221, 11211775209, 11341095473, 11469821929, 11597954500, 11725493116, 11852437714,
  11978788239, 12104544642, 12229706881, 12354274922, 12478248735, 12601628298, 12724413595, 12846604615, 12968201354, 13089203813,
  13209611999, 13329425925, 13448645608, 13567271071, 13685302342, 13802739454, 13919582445, 14035831359, 14151486244, 14266547152,
  14381014139, 14494887266, 14608166597, 14720852201, 14832944149, 14944442516, 15055347381, 15165658826, 15275376937, 15384501802,
  15493033512, 15600972162, 15708317849, 15815070673, 15921230736, 16026798142, 16131772998, 16236155415, 16339945503, 16443143375,
  16545749145, 16647762929, 16749184844, 16850015009, 16950253544, 17049900570, 17148956209, 17247420583, 17345293816, 17442576032,
  17539267356, 17635367912, 17730877825, 17825797221, 17920126224, 18013864959, 18107013550, 18199572122, 18291540798, 18382919700,
  18473708950, 18563908669, 18653518977, 18742539992, 18830971831, 18918814610, 19006068442, 19092733440, 19178809714, 19264297371,
  19349196518, 19433507261, 19517229710, 19600363970, 19682910146, 19764868336, 19846238637, 19927021142, 20007215940, 20086823115,
  20165842751, 20244274927, 20322119717, 20399377191, 20476047414, 20552130445, 20627626338, 20702535143, 20776856903, 20850591656,
  20923739433, 20996300261, 21068274159, 21139661141, 21210461213, 21280674376, 21350300624, 21419339945, 21487792320, 21555657721,
  21622936112, 21689627449, 21755731680, 21821248745, 21886178574, 21950521088, 22014276199, 22077443808, 22140023809, 22202016083,
  22263420501, 22324236925, 22384465206, 22444105182, 22503156680, 22561619514, 22619493487, 22676778388, 22733473993, 22789580065,
  22845096352, 22900022588, 22954358492, 23008103769, 23061258107, 23113821177, 23165792634, 23217172116, 23267959242, 23318153613,
  23367754810, 23416762395, 23465175909, 23512994872, 23560218781, 23606847111, 23652879311, 23698314806, 23743152995, 23787393250,
  23831034913, 23874077296, 23916519682, 23958361319, 23999601422, 24040239169, 24080273699, 24119704110, 24158529457, 24196748749,
  24234360946, 24271364956, 24307759628, 24343543749, 24378716041, 24413275149, 24447219637, 24480547975, 24513258527, 24545349528,
  24576822345, 24607678328, 24637918808, 24667545099, 24696558856, 24724961881, 24752755417, 24779940690, 24806518883, 24832491186,
  24857858772, 24882622796, 24906784395, 24930344662, 24953304700, 24975665592, 24997428404, 25018594185, 25039163938, 25059138624,
  25078519237, 25097306808, 25115502242, 25133106399, 25150120230, 25166544640, 25182380543, 25197628976, 25212290760, 25226366671,
  25239857493, 25252764051, 25265087093, 25276827349, 25287985529, 25298562326, 25308558414, 25317974478, 25326811184, 25335069149,
  25342748971, 25349851259, 25356376604, 25362325639, 25367698916, 25372496872, 25376719989, 25380368729, 25383444079, 25385946006,
  25387874945, 25389231310, 25390015495, 25390227874, 25389868800, 25388938606, 25387437605, 25385366053, 25382724221, 25379512358,
  25375730693, 25371379432, 25366458759, 25360968802, 25354909702, 25348281577, 25341084524, 25333318617, 25324983870, 25316080310,
  25306607943, 25296566749, 25285956686, 25274777688, 25263029664, 25250712498, 25237826009, 25224370033, 25210344378, 25195748828,
  25180583141, 25164847047, 25148540762, 25131664896, 25114219002, 25096202691, 25077615459, 25058456773, 25038726159, 25018423025,
  24997546746, 24976097221, 24954073760, 24931475642, 24908302113, 24884552385, 24860225638, 24835321018, 24809837734, 24783774861,
  24757131437, 24729906463, 24702099007, 24673707994, 24644732309, 24615170905, 24585022586, 24554286449, 24522961322, 24491045876,
  24458538739, 24425438491, 24391743665, 24357452869, 24322564537, 24287077054, 24250988752, 24214297910, 24177002882, 24139101834,
  24100592874, 24061474049, 24021743545, 23981399388, 23940439236, 23898860996, 23856662433, 23813841108, 23770394749, 23726320745,
  23681616706, 23636279825, 23590307433, 23543696710, 23496444730, 23448548491, 23400004869, 23350810609, 23300962364, 23250456669,
  23199289938, 23147458465, 23094958380, 23041785811, 22987936585, 22933406370, 22878190662, 22822284777, 22765683833, 22708382747,
  22650376210, 22591658680, 22532224360, 22472067245, 22411180946, 22349558751, 22287193595, 22224078028, 22160204171, 22095563676,
  22030147667, 21963946706, 21896950643, 21829148565, 21760528675, 21691078137, 21620782887, 21549627351, 21477594095, 21404663302,
  21330811132, 21256574597, 21181951992, 21106941586, 21031541639, 20955811990, 20879779885, 20803350903, 20726523241, 20649290810,
  20571656035, 20493617057, 20415171996, 20336318951, 20257051615, 20177372439, 20097279462, 20016770703, 19935844160, 19854493287,
  19772711455, 19690505707, 19607883168, 19524823228, 19441319028, 19357387116, 19273020599, 19188222017, 19103013060, 19017357952,
  18931249548, 18844690341, 18757687758, 18670229595, 18582313421, 18493936767, 18405097156, 18315792068, 18226024058, 18135790577,
  18045083871, 17953901284, 17862245404, 17770113542, 17677513618, 17584432251, 17490850453, 17396776164, 17302206500, 17207232153,
  17111678820, 17015626784, 16919073031, 16822014504, 16724448106, 16626370695, 16527779086, 16428670049, 16329034407, 16228874743,
  16128187686, 16026969815, 15925217660, 15822927697, 15720090161, 15616707620, 15512776389, 15408292739, 15303252858, 15197646419,
  15091475978, 14984737566, 14877427124, 14769540539, 14661073631, 14552022153, 14442381783, 14332141203, 14221302881, 14109862274,
  13997814758, 13885155628, 13771880098, 13658071068, 13543796910, 13428876281, 13313318787, 13197104144, 13080226845, 12962696671,
  12844492528, 12725608616, 12606134045, 12485967615, 12365103140, 12243534335, 12121254757, 11998257841, 11874536903, 11750102232,
  11624929658, 11499012051, 11372342086, 11244930309, 11116751030, 10987796450, 10858077268, 10727566536, 10596313436, 10464271099,
  10331411258, 10197724897, 10063202726, 9927835236, 9791633525, 9654566669, 9516624373, 9377796082, 9238070902, 9097460129,
  8955929733, 8813467842, 8670062251, 8525734684, 8380455972, 8234160714, 8086889438, 7938615650, 7789302215, 7638974968,
  7487573726, 7335133888, 7181581032, 7026936332, 6871170967, 6714264084, 6556199741, 6396953630, 6236500237, 6074820628,
  5911891127, 5747687191, 5582185049, 5415352342, 5247184980, 5077627575, 4906648237, 4734213342, 4560287084, 4384831191,
  4207805798, 4029167257, 3848870040, 3666864695, 3483109650, 3297532902, 3110072493, 2920661216, 2729225345, 2535683954,
  2339948342, 2141919623, 1941491845, 1738533436, 1532902835, 1324437171, 1112945836, 898204876, 679940482, 457817295,
  231407686, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 581 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 451 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100423920 101202400 1000000 tailC_130_1024 451 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 304420900125 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    304420900125 * 778480 ^ 100 ≤ 5 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 581, (runPrimalTours 581 130 1024 100 (gsInitList180 581)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 581) (b := 130) (epsP := 1024) (s_sub_b := 451) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100423920) (bp := 101202400) (p := 778480) (q := 1000000)
    (D := 1000000000) (A := 304420900125) (B := 5) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 581 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 411) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 581 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 410) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 581 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 409) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 581 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 409) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 581 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 581 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 581 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 581 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 581 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 581 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 581 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 581 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 173083425 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 581 W14_D_FIN W14_EPS_172 (runCone 581 w14OuterCone c172_out) = 173083425 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 173083425 D24 (1738666 * 1738666) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 581 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 581 581 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 581 581 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 581, (gsSchedUQ24_180 581 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 581 w14OuterStages = (runPrimalTours 581 172 W14_EPS_172 21 (runPrimalTours 581 171 W14_EPS_172 1 (runPrimalTours 581 170 W14_EPS_172 8 (runPrimalTours 581 130 W14_EPS_PRE 100 (gsInitList180 581))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 581 w14OuterStages = (runPrimalTours 581 172 44000 21 (runPrimalTours 581 171 44000 1 (runPrimalTours 581 170 44000 8 (runPrimalTours 581 130 1024 100 (gsInitList180 581))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 581, (runPrimalTours 581 170 44000 8 (runPrimalTours 581 130 1024 100 (gsInitList180 581))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 581, (runPrimalTours 581 171 44000 1 (runPrimalTours 581 170 44000 8 (runPrimalTours 581 130 1024 100 (gsInitList180 581)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 581 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 581) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 581) (le_refl 581)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 581) (le_refl 581)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 173083425 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 581 W14_D_FIN W14_EPS_172
            (runCone 581 w14OuterCone (gsSchedUQ24_180 581 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 581 W14_D_FIN W14_EPS_172 (runCone 581 w14OuterCone c172_out) := hmono_n
      _ = 173083425 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((173083425 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1738666 * 1738666 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
