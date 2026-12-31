import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 509` Hermite Multiplier (`gamma = 928175 / 10000 = 92.817500`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x7 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `152022857` (`gamma_exact = 92.817407 <= 92.817500`).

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
def W14_GAMMA_NUM : Nat := 928175
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 172 25 W14_EPS_172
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
[0, 1283151104, 2561250432, 3834297984, 5102293760, 6365237760, 7623129984, 8875970432, 10123759104, 11366496000,
  12604181120, 13836814464, 15064396032, 16286925824, 17504403840, 18716830080, 19924204544, 21126527232, 22323798144, 23516017280,
  24703184640, 25885300224, 27062364032, 28234376064, 29401336320, 30563244800, 31720101504, 32871906432, 34018659584, 35160360960,
  36297010560, 37428608384, 38555154432, 39676648704, 40793091200, 41904481920, 43010820864, 44112108032, 45208343424, 46299527040,
  47385658880, 48466738944, 49542767232, 50613743744, 51679668480, 52740541440, 53796362624, 54847132032, 55892849664, 56933515520,
  57969129600, 58999691904, 60025202432, 61045661184, 62061068160, 63071423360, 64076726784, 65076978432, 66072178304, 67062326400,
  68047422720, 69027467264, 70002460032, 70972401024, 71937290240, 72897127680, 73851913344, 74801647232, 75746329344, 76685959680,
  77620538240, 78550065024, 79474540032, 80393963264, 81308334720, 82217654400, 83121922304, 84021138432, 84915302784, 85804415360,
  86688476160, 87567485184, 88441442432, 89310347904, 90174201600, 91033003520, 91886753664, 92735452032, 93579098624, 94417693440,
  95251236480, 96079727744, 96903167232, 97721554944, 98534890880, 99343175040, 100146407424, 100944588032, 101737716864, 102525793920,
  103308819200, 104086792704, 104859714432, 105627584384, 106390402560, 107148168960, 107900883584, 108648546432, 109391157504, 110128716800,
  110861224320, 111588680064, 112311084032, 113028436224, 113740736640, 114447985280, 115150182144, 115847327232, 116539420544, 117226462080,
  117908451840, 118585389824, 119257276032, 119924110464, 120585893120, 121242624000, 121894303104, 122540930432, 123182505984, 123819029760,
  124450501760, 125076921984, 125698290432, 126314607104, 126925872000, 127532085120, 128133246464, 128729356032, 129320413824, 129906419840,
  130487374080, 131063276544, 131634127232, 132199926144, 132760673280, 133316368640, 133867012224, 134412604032, 134953144064, 135488632320,
  136019068800, 136544453504, 137064786432, 137580067584, 138090296960, 138595474560, 139095600384, 139590674432, 140080696704, 140565667200,
  141045585920, 141520452864, 141990268032, 142455031424, 142914743040, 143369402880, 143819010944, 144263567232, 144703071744, 145137524480,
  145566925440, 145991274624, 146410572032, 146824817664, 147234011520, 147638153600, 148037243904, 148431282432, 148820269184, 149204204160,
  149583087360, 149956918784, 150325698432, 150689426304, 151048102400, 151401726720, 151750299264, 152093820032, 152432289024, 152765706240,
  153094071680, 153417385344, 153735647232, 154048857344, 154357015680, 154660122240, 154958177024, 155251180032, 155539131264, 155822030720,
  156099878400, 156372674304, 156640418432, 156903110784, 157160751360, 157413340160, 157660877184, 157903362432, 158140795904, 158373177600,
  158600507520, 158822785664, 159040012032, 159252186624, 159459309440, 159661380480, 159858399744, 160050367232, 160237282944, 160419146880,
  160595959040, 160767719424, 160934428032, 161096084864, 161252689920, 161404243200, 161550744704, 161692194432, 161828592384, 161959938560,
  162086232960, 162207475584, 162323666432, 162434805504, 162540892800, 162641928320, 162737912064, 162828844032, 162914724224, 162995552640,
  163071329280, 163142054144, 163207727232, 163268348544, 163323918080, 163374435840, 163419901824, 163460316032, 163495678464, 163525989120,
  163551248000, 163571455104, 163586610432, 163596713984, 163601765760, 163601765760, 163596713984, 163586610432, 163571455104, 163551248000,
  163525989120, 163495678464, 163460316032, 163419901824, 163374435840, 163323918080, 163268348544, 163207727232, 163142054144, 163071329280,
  162995552640, 162914724224, 162828844032, 162737912064, 162641928320, 162540892800, 162434805504, 162323666432, 162207475584, 162086232960,
  161959938560, 161828592384, 161692194432, 161550744704, 161404243200, 161252689920, 161096084864, 160934428032, 160767719424, 160595959040,
  160419146880, 160237282944, 160050367232, 159858399744, 159661380480, 159459309440, 159252186624, 159040012032, 158822785664, 158600507520,
  158373177600, 158140795904, 157903362432, 157660877184, 157413340160, 157160751360, 156903110784, 156640418432, 156372674304, 156099878400,
  155822030720, 155539131264, 155251180032, 154958177024, 154660122240, 154357015680, 154048857344, 153735647232, 153417385344, 153094071680,
  152765706240, 152432289024, 152093820032, 151750299264, 151401726720, 151048102400, 150689426304, 150325698432, 149956918784, 149583087360,
  149204204160, 148820269184, 148431282432, 148037243904, 147638153600, 147234011520, 146824817664, 146410572032, 145991274624, 145566925440,
  145137524480, 144703071744, 144263567232, 143819010944, 143369402880, 142914743040, 142455031424, 141990268032, 141520452864, 141045585920,
  140565667200, 140080696704, 139590674432, 139095600384, 138595474560, 138090296960, 137580067584, 137064786432, 136544453504, 136019068800,
  135488632320, 134953144064, 134412604032, 133867012224, 133316368640, 132760673280, 132199926144, 131634127232, 131063276544, 130487374080,
  129906419840, 129320413824, 128729356032, 128133246464, 127532085120, 126925872000, 126314607104, 125698290432, 125076921984, 124450501760,
  123819029760, 123182505984, 122540930432, 121894303104, 121242624000, 120585893120, 119924110464, 119257276032, 118585389824, 117908451840,
  117226462080, 116539420544, 115847327232, 115150182144, 114447985280, 113740736640, 113028436224, 112311084032, 111588680064, 110861224320,
  110128716800, 109391157504, 108648546432, 107900883584, 107148168960, 106390402560, 105627584384, 104859714432, 104086792704, 103308819200,
  102525793920, 101737716864, 100944588032, 100146407424, 99343175040, 98534890880, 97721554944, 96903167232, 96079727744, 95251236480,
  94417693440, 93579098624, 92735452032, 91886753664, 91033003520, 90174201600, 89310347904, 88441442432, 87567485184, 86688476160,
  85804415360, 84915302784, 84021138432, 83121922304, 82217654400, 81308334720, 80393963264, 79474540032, 78550065024, 77620538240,
  76685959680, 75746329344, 74801647232, 73851913344, 72897127680, 71937290240, 70972401024, 70002460032, 69027467264, 68047422720,
  67062326400, 66072178304, 65076978432, 64076726784, 63071423360, 62061068160, 61045661184, 60025202432, 58999691904, 57969129600,
  56933515520, 55892849664, 54847132032, 53796362624, 52740541440, 51679668480, 50613743744, 49542767232, 48466738944, 47385658880,
  46299527040, 45208343424, 44112108032, 43010820864, 41904481920, 40793091200, 39676648704, 38555154432, 37428608384, 36297010560,
  35160360960, 34018659584, 32871906432, 31720101504, 30563244800, 29401336320, 28234376064, 27062364032, 25885300224, 24703184640,
  23516017280, 22323798144, 21126527232, 19924204544, 18716830080, 17504403840, 16286925824, 15064396032, 13836814464, 12604181120,
  11366496000, 10123759104, 8875970432, 7623129984, 6365237760, 5102293760, 3834297984, 2561250432, 1283151104, 0]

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
[0, 183880415, 367041326, 549482712, 731204550, 912206817, 1092489492, 1272052551, 1450895973, 1629019735,
  1806423815, 1983108192, 2159072845, 2334317753, 2508842896, 2682648255, 2855733811, 3028099546, 3199745443, 3370671487,
  3540877662, 3710363954, 3879130351, 4047176840, 4214503411, 4381110054, 4546996761, 4712163525, 4876610340, 5040337202,
  5203344108, 5365631056, 5527198046, 5688045079, 5848172157, 6007579284, 6166266466, 6324233711, 6481481027, 6638008424,
  6793815913, 6948903508, 7103271224, 7256919076, 7409847083, 7562055263, 7713543637, 7864312227, 8014361056, 8163690149,
  8312299531, 8460189230, 8607359273, 8753809691, 8899540513, 9044551772, 9188843500, 9332415730, 9475268497, 9617401837,
  9758815785, 9899510378, 10039485654, 10178741651, 10317278407, 10455095962, 10592194355, 10728573625, 10864233812, 10999174957,
  11133397099, 11266900278, 11399684533, 11531749904, 11663096430, 11793724149, 11923633099, 12052823317, 12181294840, 12309047702,
  12436081938, 12562397581, 12687994662, 12812873211, 12937033256, 13060474824, 13183197940, 13305202626, 13426488902, 13547056786,
  13666906292, 13786037433, 13904450219, 14022144655, 14139120744, 14255378484, 14370917871, 14485738896, 14599841546, 14713225802,
  14825891643, 14937839040, 15049067960, 15159578365, 15269370209, 15378443442, 15486798006, 15594433836, 15701350860, 15807548997,
  15913028160, 16017788252, 16121829166, 16225150786, 16327752986, 16429635629, 16530798566, 16631241635, 16730964662, 16829967459,
  16928249821, 17025811528, 17122652341, 17218772040, 17314170424, 17408847308, 17502802523, 17596035917, 17688547353, 17780336715,
  17871403898, 17961748811, 18051371378, 18140271537, 18228449239, 18315904449, 18402637145, 18488647317, 18573934967, 18658500108,
  18742342766, 18825462976, 18907860786, 18989536252, 19070489440, 19150720426, 19230229296, 19309016143, 19387081069, 19464424184,
  19541045605, 19616945457, 19692123872, 19766580988, 19840316950, 19913331909, 19985626020, 20057199444, 20128052347, 20198184899,
  20267597275, 20336289652, 20404262212, 20471515144, 20538048651, 20603862935, 20668958202, 20733334657, 20796992506, 20859931955,
  20922153211, 20983656478, 21044441966, 21104509883, 21163860435, 21222493825, 21280410254, 21337609920, 21394093018, 21449859739,
  21504910270, 21559244794, 21612863489, 21665766529, 21717954082, 21769426310, 21820183369, 21870225409, 21919552576, 21968165010,
  22016062841, 22063246192, 22109715176, 22155469897, 22200510451, 22244836922, 22288449385, 22331347903, 22373532527, 22415003297,
  22455760241, 22495803374, 22535132695, 22573748193, 22611649843, 22648837601, 22685311410, 22721071196, 22756116866, 22790448313,
  22824065408, 22856968007, 22889155943, 22920629030, 22951387061, 22981429807, 23010757017, 23039368415, 23067263701, 23094442549,
  23120904607, 23146649496, 23171676807, 23195986102, 23219576914, 23242448742, 23264601052, 23286033276, 23306744806, 23326734999,
  23346003169, 23364548590, 23382370491, 23399468054, 23415840414, 23431486654, 23446405803, 23460596833, 23474058655, 23486790114,
  23498789989, 23510056983, 23520589722, 23530386747, 23539446506, 23547767348, 23555347513, 23562185118, 23568278147, 23573624430,
  23578221623, 23582067172, 23585163199, 23587511872, 23589115239, 23589975187, 23590093648, 23589472518, 23588114376, 23586020440,
  23583192537, 23579632456, 23575341949, 23570322731, 23564576480, 23558104835, 23550909399, 23542991692, 23534353241, 23524995537,
  23514920033, 23504128143, 23492621243, 23480400625, 23467467590, 23453823400, 23439469280, 23424406414, 23408635900, 23392158846,
  23374976322, 23357089357, 23338498941, 23319206025, 23299211519, 23278516294, 23257121126, 23235026805, 23212234080, 23188743658,
  23164556205, 23139672345, 23114093335, 23087820947, 23060855547, 23033197570, 23004847293, 22975804947, 22946070838, 22915645107,
  22884527850, 22852719846, 22820221091, 22787031533, 22753151072, 22718579560, 22683316799, 22647362541, 22610716620, 22573378685,
  22535348332, 22496625105, 22457208633, 22417098349, 22376293631, 22334793945, 22292598553, 22249707100, 22206118876, 22161832957,
  22116848357, 22071164028, 22024778854, 21977691816, 21929901663, 21881407076, 21832206664, 21782298964, 21731682610, 21680355985,
  21628317395, 21575565063, 21522097395, 21467912583, 21413008331, 21357382673, 21301033454, 21243958250, 21186154854, 21127620615,
  21068353173, 21008349614, 20947607211, 20886123036, 20823894022, 20760917005, 20697188657, 20632705481, 20567463861, 20501460026,
  20434690047, 20367149843, 20298835114, 20229741564, 20159864503, 20089199033, 20017740035, 19945482156, 19872419788, 19798547061,
  19723857816, 19648345592, 19572003597, 19494824773, 19416801563, 19337925994, 19258189638, 19177583566, 19096098297, 19013723743,
  18930449136, 18846262977, 18761152849, 18675105346, 18588105917, 18500138666, 18411186106, 18321228796, 18230244891, 18138209482,
  18045092871, 17951500612, 17857440627, 17762899537, 17667858357, 17572325030, 17476296674, 17379863985, 17282852662, 17185342991,
  17087331961, 16988816519, 16889793569, 16790259973, 16690212550, 16589648073, 16488557368, 16386943022, 16284801666, 16182129884,
  16078924208, 15975181118, 15870890853, 15766055985, 15660672832, 15554737669, 15448246688, 15341189567, 15233568865, 15125380618,
  15016620770, 14907285213, 14797369772, 14686870204, 14575782192, 14464094422, 14351809368, 14238922491, 14125429172, 14011324711,
  13896604327, 13781350926, 13665632886, 13549268868, 13432268485, 13314611458, 13196292287, 13077320759, 12957675786, 12837351574,
  12716437241, 12594831593, 12472528451, 12349521538, 12225804416, 12101370530, 11976213202, 11850342730, 11723734952, 11596382746,
  11468278796, 11339433656, 11209821647, 11079434979, 10948284360, 10816342851, 10683659646, 10550187886, 10415899316, 10280784930,
  10144835450, 10008041380, 9870413830, 9731921889, 9592555275, 9452303448, 9311155527, 9169122824, 9026171324, 8882289172,
  8737464179, 8591718087, 8445021746, 8297309773, 8148622716, 7998934103, 7848206819, 7696466723, 7543653655, 7389803039,
  7234840479, 7078787177, 6921614341, 6763301149, 6603831690, 6443181691, 6281325675, 6118244744, 5953915264, 5788312736,
  5621413435, 5453185050, 5283623545, 5112673589, 4940303353, 4766479278, 4591165631, 4414324217, 4235915257, 4055895195,
  3874218606, 3690836151, 3505706384, 3318757441, 3129927523, 2939149603, 2746350158, 2551448499, 2354356200, 2154974701,
  1953198440, 1748896323, 1541927386, 1332129525, 1119313156, 903255757, 683685668, 460271110, 232591618, 0]

private def eVec130 : List Nat :=
[0, 9121983, 18212601, 27271591, 36298691, 45293643, 54256189, 63186075, 72083048, 80946857,
  89777255, 98573996, 107336837, 116065535, 124759853, 133419552, 142044400, 150634163, 159188613, 167707520,
  176190661, 184637811, 193048751, 201423262, 209761128, 218062136, 226326073, 234552731, 242741903, 250893385,
  259006974, 267082470, 275119677, 283118399, 291078442, 298999617, 306881736, 314724612, 322528061, 330291903,
  338015958, 345700049, 353344003, 360947647, 368510811, 376033328, 383515032, 390955761, 398355353, 405713651,
  413030497, 420305739, 427539224, 434730803, 441880329, 448987656, 456052643, 463075148, 470055033, 476992163,
  483886403, 490737621, 497545688, 504310477, 511031863, 517709721, 524343933, 530934378, 537480941, 543983506,
  550441963, 556856199, 563226108, 569551582, 575832520, 582068817, 588260375, 594407096, 600508885, 606565647,
  612577291, 618543727, 624464868, 630340629, 636170925, 641955675, 647694799, 653388220, 659035862, 664637651,
  670193516, 675703386, 681167193, 686584871, 691956356, 697281586, 702560499, 707793038, 712979146, 718118766,
  723211847, 728258337, 733258186, 738211347, 743117773, 747977421, 752790247, 757556211, 762275275, 766947399,
  771572550, 776150693, 780681796, 785165829, 789602762, 793992568, 798335222, 802630699, 806878978, 811080037,
  815233858, 819340423, 823399715, 827411722, 831376434, 835293844, 839163948, 842986744, 846762234, 850490423,
  854171317, 857804926, 861391263, 864930342, 868422182, 871866802, 875264225, 878614476, 881917582, 885173573,
  888382482, 891544343, 894659192, 897727069, 900748014, 903722071, 906649285, 909529704, 912363377, 915150355,
  917890693, 920584444, 923231668, 925832422, 928386769, 930894770, 933356490, 935771996, 938141356, 940464640,
  942741918, 944973265, 947158754, 949298463, 951392468, 953440849, 955443686, 957401063, 959313062, 961179769,
  963001270, 964777653, 966509007, 968195422, 969836990, 971433804, 972985958, 974493548, 975956669, 977375421,
  978749900, 980080208, 981366445, 982608714, 983807117, 984961759, 986072744, 987140180, 988164171, 989144828,
  990082258, 990976572, 991827879, 992636292, 993401923, 994124884, 994805290, 995443256, 996038896, 996592328,
  997103667, 997573032, 998000540, 998386311, 998730465, 999033120, 999294399, 999514423, 999693313, 999831193,
  999928184, 999984412, 1000000000, 999975073, 999909755, 999804173, 999658453, 999472721, 999247103, 998981729,
  998676724, 998332218, 997948339, 997525215, 997062976, 996561752, 996021673, 995442868, 994825468, 994169604,
  993475406, 992743007, 991972538, 991164131, 990317917, 989434028, 988512598, 987553759, 986557644, 985524385,
  984454116, 983346970, 982203081, 981022581, 979805605, 978552287, 977262760, 975937159, 974575617, 973178268,
  971745247, 970276688, 968772865, 967234048, 965660506, 964052508, 962410318, 960734198, 959024411, 957281214,
  955504866, 953695620, 951853730, 949979448, 948073022, 946134699, 944164725, 942163344, 940130796, 938067322,
  935973160, 933848546, 931693713, 929508895, 927294321, 925050222, 922776824, 920474352, 918143030, 915783080,
  913394722, 910978175, 908533656, 906061379, 903561559, 901034406, 898480132, 895898945, 893291052, 890656659,
  887995969, 885309184, 882596505, 879858132, 877094263, 874305092, 871490815, 868651626, 865787715, 862899273,
  859986488, 857049548, 854088639, 851103944, 848095648, 845063931, 842008973, 838930954, 835830051, 832706440,
  829560295, 826391790, 823201097, 819988386, 816753827, 813497588, 810219836, 806920736, 803600453, 800259149,
  796896986, 793514124, 790110723, 786686941, 783242934, 779778859, 776294869, 772791118, 769267757, 765724938,
  762162809, 758581521, 754981220, 751362052, 747724163, 744067696, 740392794, 736699600, 732988253, 729258894,
  725511662, 721746692, 717964123, 714164089, 710346725, 706512165, 702660539, 698791980, 694906618, 691004582,
  687086000, 683151000, 679199708, 675232250, 671248749, 667249329, 663234112, 659203220, 655156775, 651094894,
  647017697, 642925302, 638817826, 634695384, 630558092, 626406065, 622239414, 618058254, 613862695, 609652848,
  605428824, 601190730, 596938676, 592672769, 588393116, 584099821, 579792991, 575472729, 571139138, 566792321,
  562432381, 558072441, 553712501, 549352561, 544992621, 540632681, 536272741, 531912801, 527552861, 523192920,
  518832979, 514473038, 510113097, 505753156, 501393215, 497033274, 492673333, 488313392, 483953451, 479593510,
  475233569, 470873628, 466513687, 462153746, 457793805, 453433864, 449073923, 444713982, 440354041, 435994100,
  431634159, 427274218, 422914277, 418554336, 414194395, 409834454, 405474513, 401114572, 396754631, 392394690,
  388034749, 383674808, 379314867, 374954926, 370594985, 366235044, 361875103, 357515162, 353155221, 348795280,
  344435339, 340075398, 335715457, 331355516, 326995575, 322635634, 318275693, 313915752, 309555811, 305195870,
  300835929, 296475988, 292116047, 287756106, 283396165, 279036224, 274676283, 270316342, 265956401, 261596460,
  257236519, 252876578, 248516637, 244156696, 239796755, 235436814, 231076873, 226716932, 222356991, 217997050,
  213637109, 209277168, 204917227, 200557286, 196197345, 191837404, 187477463, 183117522, 178757581, 174397640,
  170037699, 165677758, 161317817, 156957876, 152597935, 148237994, 143878053, 139518112, 135158171, 130798230,
  126438289, 122078348, 117718407, 113358466, 108998525, 104638584, 100278643, 95918702, 91558761, 87198820,
  82838879, 78478938, 74118997, 69759056, 65399115, 61039174, 56679233, 52319292, 47959351, 43599410,
  39239469, 34879528, 30519587, 26159646, 21799705, 17439764, 13079823, 8719882, 4359941, 0]

private def u130 : List Nat :=
[0, 183880416, 367041327, 549482713, 731204551, 912206818, 1092489493, 1272052552, 1450895974, 1629019736,
  1806423816, 1983108193, 2159072846, 2334317754, 2508842897, 2682648256, 2855733812, 3028099547, 3199745444, 3370671488,
  3540877663, 3710363955, 3879130352, 4047176841, 4214503412, 4381110055, 4546996762, 4712163526, 4876610341, 5040337203,
  5203344109, 5365631057, 5527198047, 5688045080, 5848172158, 6007579285, 6166266467, 6324233712, 6481481028, 6638008425,
  6793815914, 6948903509, 7103271225, 7256919077, 7409847084, 7562055264, 7713543638, 7864312228, 8014361057, 8163690150,
  8312299532, 8460189231, 8607359274, 8753809692, 8899540514, 9044551773, 9188843501, 9332415731, 9475268498, 9617401838,
  9758815786, 9899510379, 10039485655, 10178741652, 10317278408, 10455095963, 10592194356, 10728573626, 10864233813, 10999174958,
  11133397100, 11266900279, 11399684534, 11531749905, 11663096431, 11793724150, 11923633100, 12052823318, 12181294841, 12309047703,
  12436081939, 12562397582, 12687994663, 12812873212, 12937033257, 13060474825, 13183197941, 13305202627, 13426488903, 13547056787,
  13666906293, 13786037434, 13904450220, 14022144656, 14139120745, 14255378485, 14370917872, 14485738897, 14599841547, 14713225803,
  14825891644, 14937839041, 15049067961, 15159578366, 15269370210, 15378443443, 15486798007, 15594433837, 15701350861, 15807548998,
  15913028161, 16017788253, 16121829167, 16225150787, 16327752987, 16429635630, 16530798567, 16631241636, 16730964663, 16829967460,
  16928249822, 17025811529, 17122652342, 17218772041, 17314170425, 17408847309, 17502802524, 17596035918, 17688547354, 17780336716,
  17871403899, 17961748812, 18051371379, 18140271538, 18228449240, 18315904450, 18402637146, 18488647318, 18573934968, 18658500109,
  18742342767, 18825462977, 18907860787, 18989536253, 19070489441, 19150720427, 19230229297, 19309016144, 19387081070, 19464424185,
  19541045606, 19616945458, 19692123873, 19766580989, 19840316951, 19913331910, 19985626021, 20057199445, 20128052348, 20198184900,
  20267597276, 20336289653, 20404262213, 20471515145, 20538048652, 20603862936, 20668958203, 20733334658, 20796992507, 20859931956,
  20922153212, 20983656479, 21044441967, 21104509884, 21163860436, 21222493826, 21280410255, 21337609921, 21394093019, 21449859740,
  21504910271, 21559244795, 21612863490, 21665766530, 21717954083, 21769426311, 21820183370, 21870225410, 21919552577, 21968165011,
  22016062842, 22063246193, 22109715177, 22155469898, 22200510452, 22244836923, 22288449386, 22331347904, 22373532528, 22415003298,
  22455760242, 22495803375, 22535132696, 22573748194, 22611649844, 22648837602, 22685311411, 22721071197, 22756116867, 22790448314,
  22824065409, 22856968008, 22889155944, 22920629031, 22951387062, 22981429808, 23010757018, 23039368416, 23067263702, 23094442550,
  23120904608, 23146649497, 23171676808, 23195986103, 23219576915, 23242448743, 23264601053, 23286033277, 23306744807, 23326735000,
  23346003170, 23364548591, 23382370492, 23399468055, 23415840415, 23431486655, 23446405804, 23460596834, 23474058656, 23486790115,
  23498789990, 23510056984, 23520589723, 23530386748, 23539446507, 23547767349, 23555347514, 23562185119, 23568278148, 23573624431,
  23578221624, 23582067173, 23585163200, 23587511873, 23589115240, 23589975188, 23590093649, 23589472519, 23588114377, 23586020441,
  23583192538, 23579632457, 23575341950, 23570322732, 23564576481, 23558104836, 23550909400, 23542991693, 23534353242, 23524995538,
  23514920034, 23504128144, 23492621244, 23480400626, 23467467591, 23453823401, 23439469281, 23424406415, 23408635901, 23392158847,
  23374976323, 23357089358, 23338498942, 23319206026, 23299211520, 23278516295, 23257121127, 23235026806, 23212234081, 23188743659,
  23164556206, 23139672346, 23114093336, 23087820948, 23060855548, 23033197571, 23004847294, 22975804948, 22946070839, 22915645108,
  22884527851, 22852719847, 22820221092, 22787031534, 22753151073, 22718579561, 22683316800, 22647362542, 22610716621, 22573378686,
  22535348333, 22496625106, 22457208634, 22417098350, 22376293632, 22334793946, 22292598554, 22249707101, 22206118877, 22161832958,
  22116848358, 22071164029, 22024778855, 21977691817, 21929901664, 21881407077, 21832206665, 21782298965, 21731682611, 21680355986,
  21628317396, 21575565064, 21522097396, 21467912584, 21413008332, 21357382674, 21301033455, 21243958251, 21186154855, 21127620616,
  21068353174, 21008349615, 20947607212, 20886123037, 20823894023, 20760917006, 20697188658, 20632705482, 20567463862, 20501460027,
  20434690048, 20367149844, 20298835115, 20229741565, 20159864504, 20089199034, 20017740036, 19945482157, 19872419789, 19798547062,
  19723857817, 19648345593, 19572003598, 19494824774, 19416801564, 19337925995, 19258189639, 19177583567, 19096098298, 19013723744,
  18930449137, 18846262978, 18761152850, 18675105347, 18588105918, 18500138667, 18411186107, 18321228797, 18230244892, 18138209483,
  18045092872, 17951500613, 17857440628, 17762899538, 17667858358, 17572325031, 17476296675, 17379863986, 17282852663, 17185342992,
  17087331962, 16988816520, 16889793570, 16790259974, 16690212551, 16589648074, 16488557369, 16386943023, 16284801667, 16182129885,
  16078924209, 15975181119, 15870890854, 15766055986, 15660672833, 15554737670, 15448246689, 15341189568, 15233568866, 15125380619,
  15016620771, 14907285214, 14797369773, 14686870205, 14575782193, 14464094423, 14351809369, 14238922492, 14125429173, 14011324712,
  13896604328, 13781350927, 13665632887, 13549268869, 13432268486, 13314611459, 13196292288, 13077320760, 12957675787, 12837351575,
  12716437242, 12594831594, 12472528452, 12349521539, 12225804417, 12101370531, 11976213203, 11850342731, 11723734953, 11596382747,
  11468278797, 11339433657, 11209821648, 11079434980, 10948284361, 10816342852, 10683659647, 10550187887, 10415899317, 10280784931,
  10144835451, 10008041381, 9870413831, 9731921890, 9592555276, 9452303449, 9311155528, 9169122825, 9026171325, 8882289173,
  8737464180, 8591718088, 8445021747, 8297309774, 8148622717, 7998934104, 7848206820, 7696466724, 7543653656, 7389803040,
  7234840480, 7078787178, 6921614342, 6763301150, 6603831691, 6443181692, 6281325676, 6118244745, 5953915265, 5788312737,
  5621413436, 5453185051, 5283623546, 5112673590, 4940303354, 4766479279, 4591165632, 4414324218, 4235915258, 4055895196,
  3874218607, 3690836152, 3505706385, 3318757442, 3129927524, 2939149604, 2746350159, 2551448500, 2354356201, 2154974702,
  1953198441, 1748896324, 1541927387, 1332129526, 1119313157, 903255758, 683685669, 460271111, 232591619, 0]

private def c170_out : List Nat :=
[0, 154130200, 307658551, 460584883, 612909035, 764630858, 915750215, 1066266977, 1216181025, 1365492247,
  1514200540, 1662305808, 1809807964, 1956706929, 2103002630, 2248695003, 2393783991, 2538269543, 2682151617, 2825430175,
  2968105188, 3110176633, 3251644492, 3392508755, 3532769417, 3672426479, 3811479947, 3949929835, 4087776161, 4225018950,
  4361658232, 4497694041, 4633126416, 4767955401, 4902181045, 5035803401, 5168822526, 5301238481, 5433051332, 5564261149,
  5694868004, 5824871974, 5954273140, 6083071585, 6211267396, 6338860664, 6465851482, 6592239946, 6718026154, 6843210210,
  6967792218, 7091772283, 7215150514, 7337927021, 7460101916, 7581675313, 7702647328, 7823018079, 7942787683, 8061956260,
  8180523932, 8298490820, 8415857047, 8532622736, 8648788011, 8764352997, 8879317818, 8993682599, 9107447465, 9220612541,
  9333177951, 9445143819, 9556510269, 9667277423, 9777445404, 9887014332, 9995984328, 10104355510, 10212127996, 10319301902,
  10425877341, 10531854426, 10637233267, 10742013976, 10846196667, 10949781452, 11052768440, 11155157737, 11256949444, 11358143661,
  11458740483, 11558740001, 11658142306, 11756947484, 11855155616, 11952766779, 12049781045, 12146198482, 12242019151, 12337243109,
  12431870408, 12525901093, 12619335205, 12712172778, 12804413840, 12896058412, 12987106510, 13077558143, 13167413313, 13256672018,
  13345334247, 13433399981, 13520869193, 13607741848, 13694017903, 13779697306, 13864779997, 13949265905, 14033154951, 14116447046,
  14199142092, 14281239979, 14362740588, 14443643788, 14523949439, 14603657388, 14682767470, 14761279509, 14839193315, 14916508685,
  14993225404, 15069343243, 15144861957, 15219781289, 15294100966, 15367820699, 15440940183, 15513459097, 15585377103, 15656693845,
  15727408949, 15797522021, 15867032649, 15935940400, 16004244820, 16071945435, 16139041746, 16205533232, 16271419347, 16336699520,
  16401373152, 16465439617, 16528898260, 16591748395, 16653989305, 16715620240, 16776640414, 16837049005, 16896845150, 16956027945,
  17014596443, 17072549649, 17129886517, 17186605950, 17242706790, 17298187817, 17353047742, 17407285199, 17460898740, 17513886821,
  17566247788, 17617979857, 17669084446, 17719562955, 17769417128, 17818648857, 17867259470, 17915250275, 17962622537, 18009377527,
  18055516499, 18101040688, 18145951311, 18190249539, 18233936553, 18277013513, 18319481563, 18361341826, 18402595382, 18443243265,
  18483286543, 18522726322, 18561563579, 18599799244, 18637434341, 18674469845, 18710906742, 18746746140, 18781988928, 18816635950,
  18850688058, 18884146144, 18917011022, 18949283488, 18980964317, 19012054267, 19042554075, 19072464489, 19101786239, 19130520003,
  19158666441, 19186226224, 19213200002, 19239588470, 19265392238, 19290611802, 19315247702, 19339300457, 19362771117, 19385659700,
  19407966696, 19429692576, 19450837788, 19471402761, 19491387901, 19510793595, 19529620208, 19547868048, 19565537438, 19582628678,
  19599142046, 19615077799, 19630436170, 19645217336, 19659421485, 19673048784, 19686099377, 19698573385, 19710470866, 19721791894,
  19732536519, 19742704766, 19752296637, 19761312109, 19769751134, 19777613638, 19784899483, 19791608544, 19797740671, 19803295688,
  19808273392, 19812673552, 19816496428, 19819742680, 19822411897, 19824503727, 19826017701, 19826953320, 19827310145, 19827087617,
  19826285145, 19824902666, 19822939522, 19820395023, 19817268445, 19813559031, 19809265990, 19804388496, 19798925789, 19792876971,
  19786241106, 19779017223, 19771204416, 19762801635, 19753807790, 19744221860, 19734042672, 19723269349, 19711900743, 19699935547,
  19687372408, 19674209927, 19660446657, 19646081226, 19631112086, 19615537638, 19599356232, 19582566162, 19565165799, 19547153324,
  19528526858, 19509284461, 19489424333, 19468944513, 19447842666, 19426116710, 19403764419, 19380783362, 19357171274, 19332925550,
  19308043807, 19282523239, 19256361181, 19229554815, 19202101216, 19173997383, 19145240189, 19115826376, 19085752593, 19055015370,
  19023611113, 18991536109, 18958786477, 18925358334, 18891247495, 18856449611, 18820960162, 18784774443, 18747887552, 18710294381,
  18671989595, 18632967624, 18593222638, 18552748599, 18511539078, 18469587322, 18426886222, 18383428275, 18339205549, 18294209635,
  18248431592, 18201861909, 18154490356, 18106305932, 18057296741, 18007449837, 17956751032, 17905184612, 17852732981, 17799376132,
  17745089989, 17690416045, 17635352560, 17579959373, 17524263730, 17468171210, 17411680009, 17354784040, 17297485727, 17239783211,
  17181674611, 17123158028, 17064227154, 17004884440, 16945127925, 16884955628, 16824365546, 16763351135, 16701905765, 16640036478,
  16577750401, 16515026923, 16451859185, 16388263734, 16324233679, 16259771559, 16194899063, 16129580416, 16063808474, 15997585729,
  15930919608, 15863797906, 15796218193, 15728178001, 15659674852, 15590706226, 15521274678, 15451377658, 15381007413, 15310161287,
  15238841868, 15167046467, 15094783005, 15022038099, 14948792763, 14875054935, 14800821732, 14726183846, 14650966975, 14575251401,
  14499034109, 14422312044, 14345082107, 14267341157, 14189086009, 14110313434, 14031014253, 13951191051, 13870840456, 13789959047,
  13708543353, 13626589852, 13544088777, 13461042698, 13377447929, 13293300741, 13208597321, 13123327344, 13037493364, 12951091414,
  12864117433, 12776567309, 12688436863, 12599721846, 12510417938, 12420513820, 12330011960, 12238907815, 12147196761, 12054874093,
  11961935024, 11868462455, 11774524759, 11679940591, 11584719559, 11488841377, 11392300539, 11295106826, 11197239144, 11098691693,
  10999553583, 10899723615, 10799195601, 10697963258, 10596020141, 10493359687, 10389975211, 10285877002, 10181040890, 10075459744,
  9969126240, 9862050924, 9754208107, 9645589989, 9536207269, 9426032998, 9315116360, 9203410485, 9090887106, 8977537206,
  8863351496, 8748320468, 8632455219, 8515724825, 8398118991, 8279627162, 8160238444, 8039964132, 7918770198, 7796644769,
  7673575639, 7549584533, 7424642282, 7298683485, 7171748670, 7043811344, 6914834370, 6784843585, 6653778805, 6521675429,
  6388459035, 6254150797, 6118721894, 5982151472, 5844423590, 5705513940, 5565397009, 5424053861, 5281460821, 5137593347,
  4992427667, 4845931421, 4698100520, 4548879577, 4398236701, 4246138267, 4092548471, 3937429039, 3780740107, 3622438027,
  3462477271, 3300808388, 3137389805, 2972149518, 2805025571, 2635950756, 2464851347, 2291646418, 2116247268, 1938555010,
  1758463693, 1575841746, 1390547606, 1202418403, 1011263529, 816859031, 618931099, 417144373, 211071225, 0]

private def c172_m0 : List Nat :=
[0, 152023632, 303453630, 454289902, 604532364, 754180938, 903235554, 1051696150, 1199562670, 1346835065,
  1493513294, 1639597321, 1785087118, 1929982662, 2074283937, 2217990933, 2361103645, 2503622075, 2645546229, 2786876120,
  2927611765, 3067753187, 3207300414, 3346253479, 3484612421, 3622377283, 3759548113, 3896124963, 4032107889, 4167496952,
  4302292216, 4436493750, 4570101625, 4703115916, 4835536702, 4967364066, 5098598093, 5229238871, 5359286491, 5488741048,
  5617602639, 5745871364, 5873547325, 6000630626, 6127121373, 6253019678, 6378325652, 6503039406, 6627161055, 6750690715,
  6873628503, 6995974538, 7117728940, 7238891830, 7359463330, 7479443562, 7598832650, 7717630718, 7835837890, 7953454292,
  8070480048, 8186915283, 8302760122, 8418014690, 8532679112, 8646753511, 8760238010, 8873132733, 8985437801, 9097153334,
  9208279453, 9318816276, 9428763920, 9538122501, 9646892132, 9755072926, 9862664992, 9969668439, 10076083372, 10181909898,
  10287148127, 10391798164, 10495860113, 10599334074, 10702220143, 10804518412, 10906228971, 11007351904, 11107887295, 11207835222,
  11307195761, 11405968980, 11504154945, 11601753715, 11698765344, 11795189881, 11891027370, 11986277849, 12080941350, 12175017898,
  12268507513, 12361410209, 12453725992, 12545454863, 12636596816, 12727151839, 12817119912, 12906501008, 12995295091, 13083502117,
  13171122034, 13258154782, 13344600291, 13430458481, 13515729265, 13600412545, 13684508213, 13768016151, 13850936230, 13933268312,
  14015012248, 14096167876, 14176735022, 14256713502, 14336103117, 14414903657, 14493114898, 14570736603, 14647768520, 14724210383,
  14800061911, 14875322809, 14949992764, 15024071449, 15097558518, 15170453609, 15242756341, 15314466314, 15385583110, 15456106291,
  15526035398, 15595369951, 15664109447, 15732253361, 15799801142, 15866752216, 15933105981, 15998861808, 16064019040, 16128576990,
  16192534939, 16255892137, 16318647798, 16380801099, 16442351180, 16503297139, 16563638031, 16623372866, 16682500603, 16741020149,
  16798930354, 16856230006, 16912917825, 16968992458, 17024452468, 17079296325, 17133522393, 17187128907, 17240117234, 17292488724,
  17344244709, 17395386502, 17445915757, 17495834278, 17545143307, 17593844070, 17641937750, 17689425538, 17736308606, 17782588109,
  17828265185, 17873340926, 17917816435, 17961692796, 18004971074, 18047652318, 18089737532, 18131227676, 18172123745, 18212426770,
  18252137655, 18291257260, 18329786536, 18367726389, 18405077733, 18441841604, 18478018824, 18513610168, 18548616422, 18583038409,
  18616876877, 18650132557, 18682806159, 18714898376, 18746409881, 18777341360, 18807693478, 18837466853, 18866662083, 18895279777,
  18923320526, 18950784962, 18977673638, 19003986991, 19029725503, 19054889635, 19079480375, 19103497690, 19126942014, 19149813762,
  19172113328, 19193841086, 19214997389, 19235582570, 19255596942, 19275040761, 19293914298, 19312217802, 19329951501, 19347115602,
  19363710290, 19379735691, 19395191947, 19410079177, 19424397477, 19438146921, 19451327523, 19463939310, 19475982288, 19487456437,
  19498361716, 19508698057, 19518465370, 19527663539, 19536292384, 19544351739, 19551841414, 19558761192, 19565110831, 19570890062,
  19576099099, 19580738554, 19584807979, 19588306985, 19591235069, 19593591697, 19595376396, 19596588572, 19597227602, 19597293384,
  19596785229, 19595702415, 19594044188, 19591809761, 19588998313, 19585608990, 19581641002, 19577093423, 19571965291, 19566255608,
  19559963441, 19553087715, 19545627316, 19537581197, 19528948161, 19519727305, 19509917457, 19499517289, 19488525428, 19476940455,
  19464760903, 19451985379, 19438612318, 19424640104, 19410067070, 19394891494, 19379111730, 19362725945, 19345732246, 19328128682,
  19309913437, 19291084538, 19271639642, 19251576657, 19230893347, 19209587275, 19187656166, 19165097411, 19141908620, 19118086986,
  19093629840, 19068534361, 19042797623, 19016416626, 18989388244, 18961709222, 18933376214, 18904385755, 18874734258, 18844418019,
  18813433167, 18781775829, 18749441833, 18716426847, 18682726367, 18648335708, 18613249989, 18577464126, 18540972812, 18503770504,
  18465851405, 18427209509, 18387838428, 18347731449, 18306881509, 18265281156, 18222922512, 18179797229, 18135896431, 18091210680,
  18045729826, 17999442956, 17952338273, 17904402940, 17855622894, 17805982561, 17755464508, 17704048916, 17651711946, 17598990611,
  17545883206, 17492388000, 17438503253, 17384288804, 17329771899, 17274858117, 17219545655, 17163828424, 17107708849, 17051185071,
  16994255210, 16936917365, 16879165229, 16821001253, 16762423476, 16703429917, 16644018574, 16584182901, 16523916269, 16463225720,
  16402118381, 16340573641, 16278584641, 16216167928, 16153316611, 16090033229, 16026339472, 15962199563, 15897606359, 15832562352,
  15767074969, 15701132005, 15634731031, 15567869577, 15500545166, 15432755278, 15364502468, 15295784187, 15226592681, 15156925294,
  15086784613, 15016167951, 14945083227, 14873517060, 14801450462, 14728891373, 14655836908, 14582377761, 14508339628, 14433802792,
  14358764239, 14283220912, 14207169713, 14130607502, 14053531093, 13975937256, 13897816814, 13819172350, 13740000493, 13660297822,
  13580060867, 13499286104, 13417963768, 13336096427, 13253680396, 13170711946, 13087187264, 13003096025, 12918440784, 12833217572,
  12747422330, 12661050945, 12574099237, 12486562958, 12398437788, 12309712408, 12220389286, 12130463879, 12039931563, 11948787633,
  11857027302, 11764733472, 11671974514, 11578569085, 11484526791, 11389827348, 11294465249, 11198450275, 11101761332, 11004392620,
  10906433249, 10807782019, 10708432744, 10608379139, 10507614760, 10406133044, 10303927306, 10201007835, 10097350461, 9992948054,
  9887793289, 9781896711, 9675232632, 9567793252, 9459589270, 9350593738, 9240855838, 9130328701, 9018984060, 8906812899,
  8793805928, 8679953638, 8565267127, 8449715471, 8333288375, 8215975284, 8097765304, 7978669731, 7858654535, 7737707844,
  7615817453, 7493005086, 7369241574, 7244461516, 7118705440, 6991946852, 6864148616, 6735336569, 6605450527, 6474525889,
  6342488233, 6209358733, 6075108568, 5939716885, 5803167742, 5665436831, 5526498638, 5386334229, 5244919928, 5102231192,
  4958244250, 4812926743, 4666274581, 4518232376, 4368768238, 4217848543, 4065437485, 3911496792, 3755986599, 3598863258,
  3440081241, 3279591096, 3117351251, 2953289702, 2787344493, 2619448416, 2449527745, 2277501554, 2103281142, 1926767623,
  1747855045, 1566411836, 1382296435, 1195345971, 1005369836, 812144076, 615394882, 414786895, 209892486, 0]

private def c172_out : List Nat :=
[0, 152022858, 303452086, 454287591, 604529289, 754177103, 903230963, 1051690806, 1199556577, 1346828228,
  1493505716, 1639589006, 1785078070, 1929972885, 2074273434, 2217979708, 2361091702, 2503609417, 2645532860, 2786862044,
  2927596986, 3067737709, 3207284241, 3346236615, 3484594870, 3622359049, 3759529200, 3896105375, 4032087630, 4167476026,
  4302270627, 4436471501, 4570078720, 4703092360, 4835512499, 4967339219, 5098572606, 5229212748, 5359259736, 5488713665,
  5617574632, 5745842737, 5873518082, 6000600772, 6127090912, 6252988614, 6378293989, 6503007149, 6627128208, 6750657282,
  6873594488, 6995939945, 7117693773, 7238856093, 7359427027, 7479406697, 7598795227, 7717592741, 7835799364, 7953415220,
  8070440434, 8186875132, 8302719438, 8417973477, 8532637374, 8646711252, 8760195235, 8873089445, 8985394005, 9097109035,
  9208234654, 9318770982, 9428718135, 9538076229, 9646845377, 9755025692, 9862617284, 9969620260, 10076034727, 10181860791,
  10287098562, 10391748146, 10495809646, 10599283162, 10702168790, 10804466622, 10906176748, 11007299252, 11107834218, 11207781725,
  11307141847, 11405914654, 11504100211, 11601698577, 11698709806, 11795133948, 11890971046, 11986221138, 12080884256, 12174960425,
  12268449666, 12361351991, 12453667408, 12545395916, 12636537511, 12727092180, 12817059903, 12906440653, 12995234394, 13083441082,
  13171060666, 13258093084, 13344538267, 13430396136, 13515666603, 13600349570, 13684444929, 13767952562, 13850872341, 13933204127,
  14014947770, 14096103109, 14176669971, 14256648171, 14336037510, 14414837778, 14493048751, 14570670191, 14647701848, 14724143455,
  14799994731, 14875255381, 14949925092, 15024003537, 15097490370, 15170385229, 15242687733, 15314397482, 15385514058, 15456037023,
  15525965918, 15595300263, 15664039555, 15732183269, 15799730854, 15866681735, 15933035311, 15998790953, 16063948004, 16128505777,
  16192463553, 16255820582, 16318576078, 16380729218, 16442279142, 16503224948, 16563565691, 16623300380, 16682427975, 16740947383,
  16798857454, 16856156976, 16912844669, 16968919179, 17024379070, 17079222812, 17133448769, 17187055175, 17240043399, 17292414789,
  17344170678, 17395312379, 17445841546, 17495759981, 17545068928, 17593769613, 17641863219, 17689350936, 17736233937, 17782513376,
  17828190391, 17873266076, 17917741532, 17961617843, 18004896075, 18047577276, 18089662451, 18131152559, 18172048595, 18212351590,
  18252062449, 18291182031, 18329711287, 18367651123, 18405002454, 18441766315, 18477943528, 18513534868, 18548541121, 18582963110,
  18616801584, 18650057272, 18682730885, 18714823116, 18746334639, 18777266139, 18807618281, 18837391683, 18866586942, 18895204669,
  18923245453, 18950709928, 18977598645, 19003912042, 19029650601, 19054814784, 19079405577, 19103422948, 19126867331, 19149739140,
  19172038770, 19193766595, 19214922968, 19235508222, 19255522669, 19274966566, 19293840183, 19312143770, 19329877555, 19347041745,
  19363636524, 19379662019, 19395118371, 19410005700, 19424324101, 19438073649, 19451254357, 19463866253, 19475909342, 19487383605,
  19498289000, 19508625460, 19518392894, 19527591187, 19536220158, 19544279642, 19551769448, 19558689360, 19565039135, 19570818504,
  19576027682, 19580667279, 19584736849, 19588236003, 19591164236, 19593521016, 19595305869, 19596518201, 19597157390, 19597223333,
  19596715341, 19595632692, 19593974632, 19591740374, 19588929098, 19585539949, 19581572137, 19577024736, 19571896784, 19566187283,
  19559895301, 19553019762, 19545559551, 19537513622, 19528880779, 19519660117, 19509850466, 19499450497, 19488458837, 19476874066,
  19464694718, 19451919400, 19438546547, 19424574543, 19410001721, 19394826359, 19379046811, 19362661244, 19345667765, 19328064422,
  19309849400, 19291020726, 19271576057, 19251513301, 19230830222, 19209524382, 19187593508, 19165034989, 19141846436, 19118025041,
  19093568136, 19068472900, 19042736407, 19016355656, 18989327522, 18961648750, 18933315993, 18904325787, 18874674545, 18844358562,
  18813373968, 18781716890, 18749383156, 18716368433, 18682668217, 18648277824, 18613192373, 18577406780, 18540915736, 18503713700,
  18465794874, 18427153254, 18387782450, 18347675750, 18306826090, 18265226019, 18222867658, 18179742659, 18135842147, 18091156683,
  18045676118, 17999389538, 17952285146, 17904350106, 17855570355, 17805930318, 17755412562, 17703997269, 17651660599, 17598939564,
  17545832460, 17492337555, 17438453109, 17384238961, 17329722356, 17274808874, 17219496712, 17163779781, 17107660507, 17051137030,
  16994207469, 16936869925, 16879118089, 16820954413, 16762376937, 16703383678, 16643972635, 16584137263, 16523870931, 16463180683,
  16402073645, 16340529205, 16278540505, 16216124093, 16153273076, 16089989994, 16026296537, 15962156929, 15897564026, 15832520319,
  15767033237, 15701090574, 15634689900, 15567828746, 15500504635, 15432715048, 15364462538, 15295744557, 15226553351, 15156886264,
  15086745884, 15016129522, 14945045099, 14873479232, 14801412935, 14728854146, 14655799982, 14582341135, 14508303302, 14433766766,
  14358728513, 14283185486, 14207134588, 14130572677, 14053496568, 13975903032, 13897782890, 13819138726, 13739967169, 13660264798,
  13580028143, 13499253680, 13417931644, 13336064603, 13253648872, 13170680722, 13087156341, 13003065402, 12918410461, 12833187549,
  12747392607, 12661021522, 12574070114, 12486534136, 12398409267, 12309684187, 12220361365, 12130436258, 12039904242, 11948760612,
  11857000582, 11764707052, 11671948395, 11578543266, 11484501272, 11389802129, 11294440330, 11198425656, 11101737013, 11004368601,
  10906409530, 10807758601, 10708409626, 10608356322, 10507592244, 10406110829, 10303905391, 10200986221, 10097329147, 9992927040,
  9887772575, 9781876298, 9675212519, 9567773439, 9459569757, 9350574525, 9240836926, 9130310089, 9018965749, 8906794888,
  8793788217, 8679936228, 8565250018, 8449698662, 8333271866, 8215959076, 8097749396, 7978654123, 7858639227, 7737692836,
  7615802745, 7492990678, 7369227466, 7244447708, 7118691932, 6991933644, 6864135709, 6735323962, 6605438220, 6474513882,
  6342476526, 6209347326, 6075097461, 5939706078, 5803157235, 5665426624, 5526488732, 5386324623, 5244910622, 5102222186,
  4958235545, 4812918338, 4666266476, 4518224571, 4368760733, 4217841338, 4065430580, 3911490187, 3755980294, 3598857253,
  3440075536, 3279585691, 3117346146, 2953284898, 2787339989, 2619444213, 2449523842, 2277497952, 2103277840, 1926764621,
  1747852343, 1566409435, 1382294334, 1195344170, 1005368335, 812142875, 615393982, 414786295, 209892186, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 509 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 379 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 92921796 93642120 1000000 tailC_130_1024 379 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 240957271211 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    240957271211 * 720324 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 509, (runPrimalTours 509 130 1024 80 (gsInitList180 509)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 509) (b := 130) (epsP := 1024) (s_sub_b := 379) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 92921796) (bp := 93642120) (p := 720324) (q := 1000000)
    (D := 1000000000) (A := 240957271211) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 509 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 339) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 509 172 44000 14 c170_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 337) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 509 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 337) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 509 172 44000 25 c170_out = c172_out := by
  have ha0 : runPrimalTours 509 172 44000 14 c170_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 509 172 44000 25 c170_out = c172_out :=
    (congrArg (fun t => runPrimalTours 509 172 44000 t c170_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 509 172 44000 14 11 c170_out).trans
        ((congrArg (runPrimalTours 509 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 509 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 509 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 152022857 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 509 W14_D_FIN W14_EPS_172 (runCone 509 w14OuterCone c172_out) = 152022857 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 152022857 D24 (928175 * 928175) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 509 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 509 509 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 509 509 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 509, (gsSchedUQ24_180 509 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 509 w14OuterStages = (runPrimalTours 509 172 W14_EPS_172 25 (runPrimalTours 509 170 W14_EPS_172 7 (runPrimalTours 509 130 W14_EPS_PRE 80 (gsInitList180 509)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 509 w14OuterStages = (runPrimalTours 509 172 44000 25 (runPrimalTours 509 170 44000 7 (runPrimalTours 509 130 1024 80 (gsInitList180 509)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 509, (runPrimalTours 509 170 44000 7 (runPrimalTours 509 130 1024 80 (gsInitList180 509))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 509 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 509) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 509) (le_refl 509)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 509) (le_refl 509)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 152022857 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 509 W14_D_FIN W14_EPS_172
            (runCone 509 w14OuterCone (gsSchedUQ24_180 509 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 509 W14_D_FIN W14_EPS_172 (runCone 509 w14OuterCone c172_out) := hmono_n
      _ = 152022857 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((152022857 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((928175 * 928175 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
