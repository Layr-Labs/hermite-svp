import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 451` Hermite Multiplier (`gamma = 558696 / 10000 = 55.869600`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `134990133` (`gamma_exact = 55.869547 <= 55.869600`).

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
def W14_GAMMA_NUM : Nat := 558696
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 23 W14_EPS_172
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
[0, 1136649600, 2268247424, 3394793472, 4516287744, 5632730240, 6744120960, 7850459904, 8951747072, 10047982464,
  11139166080, 12225297920, 13306377984, 14382406272, 15453382784, 16519307520, 17580180480, 18636001664, 19686771072, 20732488704,
  21773154560, 22808768640, 23839330944, 24864841472, 25885300224, 26900707200, 27911062400, 28916365824, 29916617472, 30911817344,
  31901965440, 32887061760, 33867106304, 34842099072, 35812040064, 36776929280, 37736766720, 38691552384, 39641286272, 40585968384,
  41525598720, 42460177280, 43389704064, 44314179072, 45233602304, 46147973760, 47057293440, 47961561344, 48860777472, 49754941824,
  50644054400, 51528115200, 52407124224, 53281081472, 54149986944, 55013840640, 55872642560, 56726392704, 57575091072, 58418737664,
  59257332480, 60090875520, 60919366784, 61742806272, 62561193984, 63374529920, 64182814080, 64986046464, 65784227072, 66577355904,
  67365432960, 68148458240, 68926431744, 69699353472, 70467223424, 71230041600, 71987808000, 72740522624, 73488185472, 74230796544,
  74968355840, 75700863360, 76428319104, 77150723072, 77868075264, 78580375680, 79287624320, 79989821184, 80686966272, 81379059584,
  82066101120, 82748090880, 83425028864, 84096915072, 84763749504, 85425532160, 86082263040, 86733942144, 87380569472, 88022145024,
  88658668800, 89290140800, 89916561024, 90537929472, 91154246144, 91765511040, 92371724160, 92972885504, 93568995072, 94160052864,
  94746058880, 95327013120, 95902915584, 96473766272, 97039565184, 97600312320, 98156007680, 98706651264, 99252243072, 99792783104,
  100328271360, 100858707840, 101384092544, 101904425472, 102419706624, 102929936000, 103435113600, 103935239424, 104430313472, 104920335744,
  105405306240, 105885224960, 106360091904, 106829907072, 107294670464, 107754382080, 108209041920, 108658649984, 109103206272, 109542710784,
  109977163520, 110406564480, 110830913664, 111250211072, 111664456704, 112073650560, 112477792640, 112876882944, 113270921472, 113659908224,
  114043843200, 114422726400, 114796557824, 115165337472, 115529065344, 115887741440, 116241365760, 116589938304, 116933459072, 117271928064,
  117605345280, 117933710720, 118257024384, 118575286272, 118888496384, 119196654720, 119499761280, 119797816064, 120090819072, 120378770304,
  120661669760, 120939517440, 121212313344, 121480057472, 121742749824, 122000390400, 122252979200, 122500516224, 122743001472, 122980434944,
  123212816640, 123440146560, 123662424704, 123879651072, 124091825664, 124298948480, 124501019520, 124698038784, 124890006272, 125076921984,
  125258785920, 125435598080, 125607358464, 125774067072, 125935723904, 126092328960, 126243882240, 126390383744, 126531833472, 126668231424,
  126799577600, 126925872000, 127047114624, 127163305472, 127274444544, 127380531840, 127481567360, 127577551104, 127668483072, 127754363264,
  127835191680, 127910968320, 127981693184, 128047366272, 128107987584, 128163557120, 128214074880, 128259540864, 128299955072, 128335317504,
  128365628160, 128390887040, 128411094144, 128426249472, 128436353024, 128441404800, 128441404800, 128436353024, 128426249472, 128411094144,
  128390887040, 128365628160, 128335317504, 128299955072, 128259540864, 128214074880, 128163557120, 128107987584, 128047366272, 127981693184,
  127910968320, 127835191680, 127754363264, 127668483072, 127577551104, 127481567360, 127380531840, 127274444544, 127163305472, 127047114624,
  126925872000, 126799577600, 126668231424, 126531833472, 126390383744, 126243882240, 126092328960, 125935723904, 125774067072, 125607358464,
  125435598080, 125258785920, 125076921984, 124890006272, 124698038784, 124501019520, 124298948480, 124091825664, 123879651072, 123662424704,
  123440146560, 123212816640, 122980434944, 122743001472, 122500516224, 122252979200, 122000390400, 121742749824, 121480057472, 121212313344,
  120939517440, 120661669760, 120378770304, 120090819072, 119797816064, 119499761280, 119196654720, 118888496384, 118575286272, 118257024384,
  117933710720, 117605345280, 117271928064, 116933459072, 116589938304, 116241365760, 115887741440, 115529065344, 115165337472, 114796557824,
  114422726400, 114043843200, 113659908224, 113270921472, 112876882944, 112477792640, 112073650560, 111664456704, 111250211072, 110830913664,
  110406564480, 109977163520, 109542710784, 109103206272, 108658649984, 108209041920, 107754382080, 107294670464, 106829907072, 106360091904,
  105885224960, 105405306240, 104920335744, 104430313472, 103935239424, 103435113600, 102929936000, 102419706624, 101904425472, 101384092544,
  100858707840, 100328271360, 99792783104, 99252243072, 98706651264, 98156007680, 97600312320, 97039565184, 96473766272, 95902915584,
  95327013120, 94746058880, 94160052864, 93568995072, 92972885504, 92371724160, 91765511040, 91154246144, 90537929472, 89916561024,
  89290140800, 88658668800, 88022145024, 87380569472, 86733942144, 86082263040, 85425532160, 84763749504, 84096915072, 83425028864,
  82748090880, 82066101120, 81379059584, 80686966272, 79989821184, 79287624320, 78580375680, 77868075264, 77150723072, 76428319104,
  75700863360, 74968355840, 74230796544, 73488185472, 72740522624, 71987808000, 71230041600, 70467223424, 69699353472, 68926431744,
  68148458240, 67365432960, 66577355904, 65784227072, 64986046464, 64182814080, 63374529920, 62561193984, 61742806272, 60919366784,
  60090875520, 59257332480, 58418737664, 57575091072, 56726392704, 55872642560, 55013840640, 54149986944, 53281081472, 52407124224,
  51528115200, 50644054400, 49754941824, 48860777472, 47961561344, 47057293440, 46147973760, 45233602304, 44314179072, 43389704064,
  42460177280, 41525598720, 40585968384, 39641286272, 38691552384, 37736766720, 36776929280, 35812040064, 34842099072, 33867106304,
  32887061760, 31901965440, 30911817344, 29916617472, 28916365824, 27911062400, 26900707200, 25885300224, 24864841472, 23839330944,
  22808768640, 21773154560, 20732488704, 19686771072, 18636001664, 17580180480, 16519307520, 15453382784, 14382406272, 13306377984,
  12225297920, 11139166080, 10047982464, 8951747072, 7850459904, 6744120960, 5632730240, 4516287744, 3394793472, 2268247424,
  1136649600, 0]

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
[0, 163142804, 325566217, 487270275, 648255016, 808520477, 968066698, 1126893717, 1285001574, 1442390309,
  1599059961, 1755010570, 1910242176, 2064754819, 2218548539, 2371623375, 2523979365, 2675616549, 2826534964, 2976734647,
  3126215634, 3274977961, 3423021662, 3570346769, 3716953314, 3862841327, 4008010837, 4152461870, 4296194450, 4439208600,
  4581504340, 4723081688, 4863940659, 5004081265, 5143503515, 5282207415, 5420192968, 5557460173, 5694009025, 5829839515,
  5964951629, 6099345350, 6233020655, 6365977516, 6498215901, 6629735770, 6760537079, 6890619776, 7019983804, 7148629098,
  7276555586, 7403763188, 7530251816, 7656021372, 7781071750, 7905402835, 8029014500, 8151906608, 8274079009, 8395531543,
  8516264035, 8636276296, 8755568122, 8874139293, 8991989571, 9109118735, 9225526583, 9341212931, 9456177611, 9570420469,
  9683941369, 9796740196, 9908816844, 10020171222, 10130803254, 10240712877, 10349900044, 10458364719, 10566106879, 10673126515,
  10779423629, 10884998235, 10989850357, 11093980032, 11197387306, 11300072236, 11402034889, 11503275340, 11603793674, 11703589985,
  11802664375, 11901016954, 11998647840, 12095557157, 12191745037, 12287211618, 12381957045, 12475981468, 12569285044, 12661867933,
  12753730301, 12844872318, 12935294158, 13024995999, 13113978023, 13202240420, 13289783391, 13376607140, 13462711872, 13548097792,
  13632765105, 13716714019, 13799944739, 13882457471, 13964252424, 14045329805, 14125689821, 14205332676, 14284258570, 14362467701,
  14439960263, 14516736448, 14592796443, 14668140432, 14742768592, 14816681097, 14889878115, 14962359807, 15034126331, 15105177836,
  15175514468, 15245136366, 15314043661, 15382236476, 15449714924, 15516479110, 15582529128, 15647865064, 15712486992, 15776394975,
  15839589064, 15902069299, 15963835708, 16024888305, 16085227091, 16144852054, 16203763168, 16261960391, 16319443664, 16376212914,
  16432268049, 16487608960, 16542235520, 16596147583, 16649344983, 16701827535, 16753595031, 16804647242, 16854983916, 16904604778,
  16953509528, 17001697840, 17049169363, 17095923716, 17141960491, 17187279251, 17231879527, 17275760820, 17318922595, 17361364283,
  17403085278, 17444084935, 17484362570, 17523917455, 17562748820, 17600855847, 17638237671, 17674893376, 17710821990, 17746022485,
  17780493771, 17814234695, 17847244034, 17879520492, 17911062695, 17941869184, 17971938408, 18001268715, 18029858344, 18057705414,
  18084807907, 18111163655, 18136770313, 18161625326, 18185730818, 18209088956, 18231701788, 18253571200, 18274699125, 18295087459,
  18314738781, 18333654310, 18351835872, 18369285256, 18386004214, 18401994461, 18417257674, 18431795493, 18445609521, 18458701278,
  18471072292, 18482724053, 18493658013, 18503875587, 18513378152, 18522166999, 18530243428, 18537608703, 18544264047, 18550210646,
  18555449597, 18559982008, 18563808948, 18566931447, 18569350496, 18571067044, 18572082003, 18572396242, 18572010539, 18570925683,
  18569142423, 18566661466, 18563483478, 18559609082, 18555039536, 18549776613, 18543820677, 18537172165, 18529831352, 18521798471,
  18513073827, 18503657561, 18493549768, 18482751228, 18471261937, 18459081843, 18446210847, 18432648799, 18418395502, 18403450709,
  18387814252, 18371485781, 18354464893, 18336751131, 18318344123, 18299243304, 18279448051, 18258957829, 18237771901, 18215889913,
  18193311153, 18170034698, 18146059563, 18121384698, 18096008989, 18069931415, 18043150727, 18015665604, 17987474657, 17958576421,
  17928969531, 17898652371, 17867623245, 17835880378, 17803422174, 17770246826, 17736352039, 17701735846, 17666396091, 17630330351,
  17593536420, 17556011645, 17517753667, 17478759573, 17439026635, 17398551924, 17357332375, 17315364822, 17272645939, 17229172227,
  17184940071, 17139945701, 17094185187, 17047654447, 17000349183, 16952265098, 16903397502, 16853741497, 16803291964, 16752043549,
  16699990645, 16647127383, 16593447603, 16538944843, 16483612312, 16427442952, 16370429207, 16312563103, 16253836211, 16194239603,
  16133763798, 16072398708, 16010133565, 15946956871, 15882856208, 15817818170, 15751828206, 15684870419, 15616927323, 15547979477,
  15478005037, 15406979092, 15334871946, 15262289151, 15189238630, 15115707004, 15041675289, 14967151426, 14892132534, 14816709309,
  14740707451, 14664207245, 14587205679, 14509699701, 14431686216, 14353162085, 14274124127, 14194569115, 14114487874, 14033882992,
  13952751101, 13871088783, 13788892571, 13706158946, 13622878145, 13539052741, 13454679053, 13369753355, 13284271839, 13198224182,
  13111612945, 13024434163, 12936683780, 12848357688, 12759451712, 12669961608, 12579883061, 12489204756, 12397929166, 12306051753,
  12213567898, 12120472902, 12026761982, 11932518045, 11837809470, 11742454917, 11646463999, 11549816437, 11452506731, 11354544668,
  11255909160, 11156594413, 11056689544, 10956093361, 10854799683, 10752802234, 10650094577, 10546670155, 10442522292, 10337661285,
  10232062972, 10125720230, 10018625744, 9910790069, 9802187525, 9692810321, 9582669166, 9471737122, 9360063382, 9247601087,
  9134321981, 9020217059, 8905277043, 8789492437, 8672874351, 8555391874, 8437034725, 8317792362, 8197653906, 8076630667,
  7954688632, 7831815945, 7708000417, 7583263790, 7457576913, 7330874404, 7203196812, 7074517663, 6944799843, 6814069211,
  6682265607, 6549424455, 6415471360, 6280427523, 6144264152, 6006960424, 5868500430, 5728859896, 5588013344, 5445941878,
  5302621863, 5158028799, 5012138962, 4864920041, 4716368000, 4566427508, 4415066736, 4262252126, 4107947944, 3952115995,
  3794716499, 3635705902, 3475038777, 3312665787, 3148545484, 2982606006, 2814785553, 2645017097, 2473227117, 2299334923,
  2123252089, 1944880054, 1764113258, 1580820606, 1394861134, 1206072738, 1014265833, 819217899, 620657274, 418252181,
  211582153, 0]

private def eVec130 : List Nat :=
[0, 10788611, 21529645, 32222752, 42867582, 53463792, 64011040, 74508991, 84957311, 95355674,
  105703754, 116001232, 126247790, 136443117, 146586904, 156678846, 166718643, 176705998, 186640618, 196522214,
  206350502, 216125199, 225846030, 235512719, 245124997, 254682598, 264185261, 273632725, 283024738, 292361048,
  301641407, 310865572, 320033304, 329144365, 338198524, 347195552, 356135222, 365017314, 373841610, 382607895,
  391315957, 399965590, 408556589, 417088754, 425561888, 433975798, 442330293, 450625187, 458860296, 467035441,
  475150445, 483205135, 491199341, 499132896, 507005639, 514817407, 522568046, 530257401, 537885322, 545451662,
  552956277, 560399027, 567779774, 575098384, 582354725, 589548672, 596680104, 603748907, 610754973, 617698197,
  624578481, 631395733, 638149863, 644840790, 651468436, 658032727, 664533595, 670970978, 677344816, 683655057,
  689901650, 696084551, 702203719, 708259119, 714250720, 720178492, 726042415, 731842468, 737578637, 743250911,
  748859282, 754403749, 759884310, 765300972, 770653742, 775942632, 781167657, 786328837, 791426195, 796459755,
  801429547, 806335605, 811177964, 815956662, 820671743, 825323252, 829911237, 834435750, 838896844, 843294579,
  847629013, 851900210, 856108236, 860253159, 864335051, 868353985, 872310039, 876203290, 880033821, 883801715,
  887507059, 891149942, 894730455, 898248691, 901704747, 905098719, 908430708, 911700817, 914909148, 918055810,
  921140910, 924164558, 927126868, 930027952, 932867928, 935646912, 938365026, 941022390, 943619127, 946155362,
  948631223, 951046837, 953402334, 955697845, 957933504, 960109444, 962225802, 964282715, 966280322, 968218763,
  970098179, 971918713, 973680510, 975383714, 977028473, 978614934, 980143246, 981613559, 983026025, 984380796,
  985678025, 986917867, 988100478, 989226015, 990294633, 991306493, 992261754, 993160576, 994003119, 994789547,
  995520023, 996194709, 996813770, 997377372, 997885681, 998338863, 998737086, 999080518, 999369328, 999603686,
  999783761, 999909724, 999981746, 1000000000, 999964657, 999875891, 999733875, 999538783, 999290790, 998990069,
  998636797, 998231149, 997773302, 997263431, 996701938, 996089219, 995425667, 994711675, 993947631, 993133918,
  992270920, 991359015, 990398580, 989389988, 988333609, 987229811, 986078959, 984881415, 983637537, 982347683,
  981012205, 979631456, 978205782, 976735531, 975221043, 973662661, 972060721, 970415559, 968727507, 966996895,
  965224050, 963409298, 961552960, 959655357, 957716805, 955737621, 953718115, 951658600, 949559382, 947420767,
  945243057, 943026554, 940771557, 938478360, 936147258, 933778543, 931372503, 928929427, 926449598, 923933300,
  921380813, 918792416, 916168384, 913508993, 910814513, 908085214, 905321366, 902523232, 899691078, 896825164,
  893925751, 890993096, 888027455, 885029082, 881998228, 878935143, 875840075, 872713271, 869554974, 866365426,
  863144868, 859893539, 856611675, 853299511, 849957281, 846585214, 843183542, 839752491, 836292288, 832803157,
  829285321, 825738999, 822164412, 818561777, 814931309, 811273223, 807587731, 803875044, 800135371, 796368920,
  792575897, 788756505, 784910949, 781039428, 777142144, 773219293, 769271074, 765297680, 761299305, 757276143,
  753228383, 749156214, 745059825, 740939401, 736795128, 732627189, 728435766, 724221040, 719983189, 715722393,
  711438827, 707132666, 702804084, 698453255, 694080348, 689685534, 685268981, 680830856, 676371326, 671890555,
  667388707, 662865943, 658322424, 653758311, 649173761, 644568932, 639943980, 635299059, 630634323, 625949925,
  621246016, 616522745, 611780263, 607037781, 602295299, 597552817, 592810335, 588067853, 583325371, 578582889,
  573840407, 569097925, 564355443, 559612961, 554870479, 550127997, 545385515, 540643033, 535900551, 531158069,
  526415587, 521673105, 516930623, 512188141, 507445659, 502703177, 497960695, 493218213, 488475731, 483733249,
  478990767, 474248285, 469505803, 464763321, 460020839, 455278357, 450535875, 445793393, 441050911, 436308429,
  431565947, 426823465, 422080983, 417338501, 412596019, 407853537, 403111055, 398368572, 393626089, 388883606,
  384141123, 379398640, 374656157, 369913674, 365171191, 360428708, 355686225, 350943742, 346201259, 341458776,
  336716293, 331973810, 327231327, 322488844, 317746361, 313003878, 308261395, 303518912, 298776429, 294033946,
  289291463, 284548980, 279806497, 275064014, 270321531, 265579048, 260836565, 256094082, 251351599, 246609116,
  241866633, 237124150, 232381667, 227639184, 222896701, 218154218, 213411735, 208669252, 203926769, 199184286,
  194441803, 189699320, 184956837, 180214354, 175471871, 170729388, 165986905, 161244422, 156501939, 151759456,
  147016973, 142274490, 137532007, 132789524, 128047041, 123304558, 118562075, 113819592, 109077109, 104334626,
  99592143, 94849660, 90107177, 85364694, 80622211, 75879728, 71137245, 66394762, 61652279, 56909796,
  52167313, 47424830, 42682347, 37939864, 33197381, 28454898, 23712415, 18969932, 14227449, 9484966,
  4742483, 0]

private def u130 : List Nat :=
[0, 163142805, 325566218, 487270276, 648255017, 808520478, 968066699, 1126893718, 1285001575, 1442390310,
  1599059962, 1755010571, 1910242177, 2064754820, 2218548540, 2371623376, 2523979366, 2675616550, 2826534965, 2976734648,
  3126215635, 3274977962, 3423021663, 3570346770, 3716953315, 3862841328, 4008010838, 4152461871, 4296194451, 4439208601,
  4581504341, 4723081689, 4863940660, 5004081266, 5143503517, 5282207417, 5420192970, 5557460175, 5694009027, 5829839517,
  5964951631, 6099345352, 6233020657, 6365977518, 6498215903, 6629735772, 6760537081, 6890619778, 7019983806, 7148629100,
  7276555588, 7403763190, 7530251818, 7656021374, 7781071752, 7905402837, 8029014502, 8151906610, 8274079011, 8395531545,
  8516264037, 8636276298, 8755568124, 8874139295, 8991989573, 9109118737, 9225526585, 9341212933, 9456177613, 9570420471,
  9683941371, 9796740198, 9908816846, 10020171224, 10130803256, 10240712879, 10349900046, 10458364722, 10566106882, 10673126518,
  10779423632, 10884998238, 10989850360, 11093980035, 11197387309, 11300072239, 11402034892, 11503275343, 11603793677, 11703589988,
  11802664378, 11901016957, 11998647843, 12095557160, 12191745040, 12287211621, 12381957048, 12475981471, 12569285047, 12661867936,
  12753730304, 12844872321, 12935294161, 13024996002, 13113978026, 13202240423, 13289783394, 13376607143, 13462711875, 13548097795,
  13632765108, 13716714022, 13799944742, 13882457474, 13964252427, 14045329808, 14125689824, 14205332679, 14284258573, 14362467704,
  14439960266, 14516736451, 14592796446, 14668140435, 14742768595, 14816681100, 14889878118, 14962359810, 15034126334, 15105177839,
  15175514471, 15245136369, 15314043664, 15382236479, 15449714927, 15516479113, 15582529131, 15647865067, 15712486995, 15776394978,
  15839589067, 15902069302, 15963835711, 16024888308, 16085227094, 16144852057, 16203763171, 16261960394, 16319443667, 16376212917,
  16432268052, 16487608963, 16542235523, 16596147586, 16649344986, 16701827538, 16753595034, 16804647245, 16854983919, 16904604781,
  16953509531, 17001697843, 17049169366, 17095923719, 17141960494, 17187279254, 17231879530, 17275760823, 17318922598, 17361364286,
  17403085281, 17444084938, 17484362573, 17523917458, 17562748823, 17600855850, 17638237674, 17674893379, 17710821993, 17746022488,
  17780493774, 17814234698, 17847244037, 17879520495, 17911062698, 17941869187, 17971938411, 18001268718, 18029858347, 18057705417,
  18084807910, 18111163658, 18136770316, 18161625329, 18185730821, 18209088959, 18231701791, 18253571203, 18274699128, 18295087462,
  18314738784, 18333654313, 18351835875, 18369285259, 18386004217, 18401994464, 18417257677, 18431795496, 18445609524, 18458701281,
  18471072295, 18482724056, 18493658016, 18503875590, 18513378155, 18522167002, 18530243431, 18537608706, 18544264050, 18550210649,
  18555449600, 18559982011, 18563808951, 18566931450, 18569350499, 18571067047, 18572082006, 18572396245, 18572010542, 18570925686,
  18569142426, 18566661469, 18563483481, 18559609085, 18555039539, 18549776616, 18543820680, 18537172168, 18529831355, 18521798474,
  18513073830, 18503657564, 18493549771, 18482751231, 18471261940, 18459081846, 18446210850, 18432648802, 18418395505, 18403450712,
  18387814255, 18371485784, 18354464896, 18336751134, 18318344126, 18299243307, 18279448054, 18258957832, 18237771904, 18215889916,
  18193311156, 18170034701, 18146059566, 18121384701, 18096008992, 18069931418, 18043150730, 18015665607, 17987474660, 17958576424,
  17928969534, 17898652374, 17867623248, 17835880381, 17803422177, 17770246829, 17736352042, 17701735849, 17666396094, 17630330354,
  17593536423, 17556011648, 17517753670, 17478759576, 17439026638, 17398551927, 17357332378, 17315364825, 17272645942, 17229172230,
  17184940074, 17139945704, 17094185190, 17047654450, 17000349186, 16952265101, 16903397505, 16853741500, 16803291967, 16752043552,
  16699990648, 16647127386, 16593447606, 16538944846, 16483612315, 16427442955, 16370429210, 16312563106, 16253836214, 16194239606,
  16133763801, 16072398710, 16010133567, 15946956873, 15882856210, 15817818172, 15751828208, 15684870421, 15616927325, 15547979479,
  15478005039, 15406979094, 15334871948, 15262289153, 15189238632, 15115707006, 15041675291, 14967151428, 14892132536, 14816709311,
  14740707453, 14664207247, 14587205681, 14509699703, 14431686218, 14353162087, 14274124129, 14194569117, 14114487876, 14033882994,
  13952751103, 13871088785, 13788892573, 13706158948, 13622878147, 13539052743, 13454679055, 13369753357, 13284271841, 13198224184,
  13111612947, 13024434165, 12936683782, 12848357690, 12759451714, 12669961610, 12579883063, 12489204758, 12397929168, 12306051755,
  12213567900, 12120472904, 12026761984, 11932518047, 11837809472, 11742454919, 11646464001, 11549816439, 11452506733, 11354544670,
  11255909162, 11156594415, 11056689546, 10956093363, 10854799685, 10752802236, 10650094579, 10546670157, 10442522294, 10337661287,
  10232062974, 10125720231, 10018625745, 9910790070, 9802187526, 9692810322, 9582669167, 9471737123, 9360063383, 9247601088,
  9134321982, 9020217060, 8905277044, 8789492438, 8672874352, 8555391875, 8437034726, 8317792363, 8197653907, 8076630668,
  7954688633, 7831815946, 7708000418, 7583263791, 7457576914, 7330874405, 7203196813, 7074517664, 6944799844, 6814069212,
  6682265608, 6549424456, 6415471361, 6280427524, 6144264153, 6006960425, 5868500431, 5728859897, 5588013345, 5445941879,
  5302621864, 5158028800, 5012138963, 4864920042, 4716368001, 4566427509, 4415066737, 4262252127, 4107947945, 3952115996,
  3794716500, 3635705903, 3475038778, 3312665788, 3148545485, 2982606007, 2814785554, 2645017098, 2473227118, 2299334924,
  2123252090, 1944880055, 1764113259, 1580820607, 1394861135, 1206072739, 1014265834, 819217900, 620657275, 418252182,
  211582154, 0]

private def c172_m0 : List Nat :=
[0, 134991450, 269392251, 403202528, 536422405, 669052007, 801091459, 932540884, 1063400406, 1193670148,
  1323350231, 1452440776, 1580941902, 1708853729, 1836176373, 1962909950, 2089054573, 2214610354, 2339577404, 2463955831,
  2587745740, 2710947238, 2833560435, 2955585436, 3077022345, 3197871262, 3318132282, 3437805499, 3556891001, 3675388873,
  3793299199, 3910622057, 4027357522, 4143505664, 4259066547, 4374040231, 4488426770, 4602226213, 4715438604, 4828063981,
  4940102375, 5051553812, 5162418312, 5272695888, 5382386548, 5491490291, 5600007111, 5707936997, 5815279929, 5922035880,
  6028204813, 6133786685, 6238781444, 6343189029, 6447009371, 6550242390, 6652887998, 6754946098, 6856416582, 6957299331,
  7057594217, 7157301102, 7256419836, 7354950258, 7452892194, 7550245459, 7647009855, 7743185171, 7838771184, 7933767656,
  8028174336, 8121990958, 8215217241, 8307852889, 8399897590, 8491351016, 8582212822, 8672482645, 8762160105, 8851244802,
  8939736318, 9027634214, 9114938031, 9201647290, 9287761488, 9373280099, 9458202573, 9542528335, 9626256783, 9709387289,
  9791919196, 9873851816, 9955184431, 10035916290, 10116046608, 10195574562, 10274499291, 10352819894, 10430535426, 10507644896,
  10584147264, 10660041436, 10735326263, 10810000533, 10884062966, 10957512208, 11030346822, 11102565279, 11174165942, 11245147047,
  11315509961, 11385256034, 11454386597, 11522902964, 11590806789, 11658099875, 11724783465, 11790858785, 11856327018, 11921189355,
  11985446968, 12049101012, 12112152624, 12174602898, 12236452935, 12297703820, 12358356619, 12418412380, 12477872107, 12536736760,
  12595007334, 12652684859, 12709770241, 12766264339, 12822168105, 12877482443, 12932208269, 12986346618, 13039898313, 13092864128,
  13145244849, 13197041299, 13248254227, 13298884363, 13348932417, 13398399083, 13447285034, 13495590955, 13543317512, 13590465322,
  13637034983, 13683027105, 13728442278, 13773281136, 13817544229, 13861231996, 13904344919, 13946883459, 13988848604, 14030240320,
  14071059042, 14111305185, 14150979142, 14190081288, 14228611976, 14266571539, 14303960289, 14340778484, 14377026394, 14412704268,
  14447812334, 14482350799, 14516319847, 14549719606, 14582550216, 14614811797, 14646504445, 14677628235, 14708183179, 14738169306,
  14767586620, 14796435103, 14824714713, 14852425382, 14879567020, 14906139512, 14932142677, 14957576349, 14982440338, 15006734428,
  15030458376, 15053611913, 15076195254, 15098209009, 15119652732, 15140526034, 15160828410, 15180559328, 15199718314, 15218304775,
  15236318087, 15253758149, 15270624271, 15286915731, 15302631775, 15317771617, 15332334436, 15346319377, 15359725651, 15372552332,
  15384798457, 15396463028, 15407545114, 15418043638, 15427957486, 15437285612, 15446026819, 15454180203, 15461744594, 15468718662,
  15475101035, 15480890293, 15486084970, 15490683673, 15494684836, 15498086844, 15500888030, 15503086672, 15504681124, 15505669553,
  15506050066, 15505820711, 15504979673, 15503524979, 15501454286, 15498765501, 15495456390, 15491524514, 15486967600, 15481783037,
  15475968437, 15469520991, 15462438031, 15454716736, 15446354181, 15437347364, 15427693160, 15417388315, 15406429482, 15394813196,
  15382535870, 15369593800, 15355983114, 15341699941, 15326740108, 15311099283, 15294772962, 15277756460, 15260044897, 15241633188,
  15222516025, 15202687867, 15182142916, 15160875167, 15138878230, 15116145394, 15092669595, 15068443382, 15043458876, 15017707729,
  14991181065, 14963869446, 14935762723, 14906849982, 14877119426, 14846558219, 14815152297, 14782886086, 14749742153, 14715700680,
  14680737827, 14645390610, 14609657323, 14573536235, 14537025606, 14500185275, 14463042488, 14425502824, 14387564479, 14349221366,
  14310475909, 14271326249, 14231770505, 14191806778, 14151428760, 14110638902, 14069435243, 14027815802, 13985778576, 13943317021,
  13900424507, 13857108076, 13813374855, 13769204233, 13724589351, 13679546756, 13634069557, 13588160293, 13541840653, 13495074862,
  13447855776, 13400185887, 13352072622, 13303503776, 13254476919, 13204989583, 13155039290, 13104623520, 13053744828, 13002400664,
  12950583275, 12898290005, 12845523442, 12792280897, 12738570291, 12684378241, 12629685761, 12574500789, 12518820442, 12462735413,
  12406071398, 12348908680, 12291244244, 12233075035, 12174397954, 12115209860, 12055507568, 11995287849, 11934541524, 11873271178,
  11811473439, 11749144886, 11686282048, 11622881403, 11558933184, 11494439961, 11429398048, 11363803716, 11297653152, 11230936031,
  11163654908, 11095805814, 11027384689, 10958387421, 10888809831, 10818647670, 10747896618, 10676545356, 10604596352, 10532045063,
  10458886865, 10385117053, 10310730840, 10235811127, 10160426287, 10084394975, 10007726799, 9930401473, 9852413491, 9773772634,
  9694457808, 9614463213, 9533877959, 9452600847, 9370625689, 9287946202, 9204555941, 9120448343, 9035616723, 8950071370,
  8863788114, 8776759824, 8688979176, 8600456716, 8511166755, 8421101493, 8330271629, 8238650214, 8146286432, 8053133413,
  7959162890, 7864365846, 7768732992, 7672254820, 7574942427, 7476764889, 7377711911, 7277772938, 7176937076, 7075215620,
  6972574542, 6869001969, 6764485695, 6659047445, 6552658050, 6445252109, 6336870150, 6227485680, 6117061562, 6005623633,
  5893111709, 5779561189, 5664897651, 5549142269, 5432266222, 5314248656, 5195073630, 5074716836, 4953152761, 4830362469,
  4706322285, 4581007667, 4454394843, 4326451453, 4197173408, 4066505321, 3934415301, 3800869723, 3665832783, 3529266207,
  3391130131, 3251380907, 3109973007, 2966856980, 2821991253, 2675303822, 2526732731, 2376210772, 2223664219, 2069012146,
  1912165852, 1753026450, 1591487989, 1427418898, 1260677614, 1091101267, 918499249, 742647607, 563272531, 380038661,
  192518369, 0]

private def c172_out : List Nat :=
[0, 134990135, 269389628, 403198604, 536417189, 669045507, 801083682, 932531839, 1063390101, 1193658590,
  1323337428, 1452426736, 1580926634, 1708837240, 1836158671, 1962891043, 2089034470, 2214589063, 2339554933, 2463932188,
  2587720933, 2710921276, 2833533325, 2955557187, 3076992965, 3197840759, 3318100665, 3437772776, 3556857180, 3675353963,
  3793263208, 3910584993, 4027319394, 4143466480, 4259026315, 4373998960, 4488384468, 4602182888, 4715394264, 4828018634,
  4940056030, 5051506478, 5162369997, 5272646601, 5382336296, 5491439083, 5599954956, 5707883903, 5815225905, 5921980933,
  6028148953, 6133729920, 6238723782, 6343130479, 6446949941, 6550182089, 6652826834, 6754884079, 6856353716, 6957235628,
  7057529685, 7157235749, 7256353671, 7354883289, 7452824429, 7550176907, 7646940524, 7743115070, 7838700321, 7933696040,
  8028101975, 8121917860, 8215143415, 8307778343, 8399822333, 8491275056, 8582136167, 8672405304, 8762082086, 8851166114,
  8939656969, 9027554212, 9114857385, 9201566008, 9287679578, 9373197570, 9458119433, 9542444593, 9626172447, 9709302368,
  9791833697, 9873765748, 9955097803, 10035829110, 10115958884, 10195486302, 10274410504, 10352730588, 10430445609, 10507554576,
  10584056449, 10659950135, 10735234484, 10809908284, 10883970255, 10957419043, 11030253212, 11102471232, 11174071467, 11245052151,
  11315414653, 11385160321, 11454290488, 11522806467, 11590709912, 11658002625, 11724685851, 11790760814, 11856228698, 11921090693,
  11985347972, 12049001690, 12112052983, 12174502946, 12236352680, 12297603269, 12358255779, 12418311258, 12477770711, 12536635097,
  12594905411, 12652582684, 12709667821, 12766161681, 12822065216, 12877379330, 12932104939, 12986243078, 13039794569, 13092760187,
  13145140718, 13196936985, 13248149737, 13298779703, 13348827595, 13398294104, 13447179905, 13495485683, 13543212103, 13590359783,
  13636929320, 13682921325, 13728336387, 13773175140, 13817438135, 13861125810, 13904238647, 13946777108, 13988742179, 14030133828,
  14070952489, 14111198576, 14150872484, 14189974587, 14228505238, 14266464770, 14303853495, 14340671670, 14376919565, 14412597430,
  14447705493, 14482243961, 14516213018, 14549612791, 14582443421, 14614705028, 14646397707, 14677521533, 14708076519, 14738062693,
  14767480060, 14796328601, 14824608274, 14852319012, 14879460724, 14906033295, 14932036544, 14957470306, 14982334390, 15006628580,
  15030352633, 15053506280, 15076089736, 15098103611, 15119547459, 15140420891, 15160723402, 15180454460, 15199613591, 15218200201,
  15236213667, 15253653888, 15270520173, 15286811802, 15302528020, 15317668040, 15332231042, 15346216171, 15359622637, 15372449514,
  15384695840, 15396360617, 15407442913, 15417941652, 15427855719, 15437184068, 15445925502, 15454079118, 15461643745, 15468618054,
  15475000671, 15480790178, 15485985108, 15490584068, 15494585493, 15497987767, 15500789222, 15502988138, 15504582868, 15505571579,
  15505952378, 15505723313, 15504882569, 15503428173, 15501357782, 15498669303, 15495360502, 15491428940, 15486872343, 15481688102,
  15475873827, 15469426710, 15462344083, 15454623124, 15446260909, 15437254436, 15427600580, 15417296086, 15406337607, 15394721679,
  15382444715, 15369503010, 15355892694, 15341609893, 15326650436, 15311009990, 15294684052, 15277667937, 15259956763, 15241545447,
  15222428681, 15202600923, 15182056375, 15160789032, 15138792505, 15116060082, 15092584700, 15068358907, 15043374824, 15017624103,
  14991097869, 14963786683, 14935680395, 14906768093, 14877037979, 14846477217, 14815071743, 14782805984, 14749662506, 14715621491,
  14680659099, 14645312342, 14609579515, 14573458887, 14536948718, 14500108847, 14462966520, 14425427316, 14387489432, 14349146779,
  14310401782, 14271252582, 14231697299, 14191734032, 14151356474, 14110567076, 14069363877, 14027744896, 13985708131, 13943247036,
  13900354982, 13857039011, 13813306250, 13769136088, 13724521666, 13679479532, 13634002793, 13588093989, 13541774810, 13495009480,
  13447790854, 13400121425, 13352008620, 13303440235, 13254413839, 13204926963, 13154977130, 13104561820, 13053683588, 13002339885,
  12950522957, 12898230148, 12845464046, 12792221962, 12738511816, 12684320227, 12629628207, 12574443696, 12518763809, 12462679240,
  12406015685, 12348853427, 12291189452, 12233020703, 12174344083, 12115156450, 12055454619, 11995235360, 11934489496, 11873219610,
  11811422331, 11749094238, 11686231861, 11622831676, 11558883918, 11494391155, 11429349702, 11363755830, 11297605727, 11230889066,
  11163608403, 11095759769, 11027339105, 10958342298, 10888765168, 10818603467, 10747852875, 10676502073, 10604553529, 10532002700,
  10458844962, 10385075610, 10310689857, 10235770605, 10160386225, 10084355374, 10007687658, 9930362793, 9852375272, 9773734876,
  9694420511, 9614426377, 9533841584, 9452564932, 9370590235, 9287911208, 9204521407, 9120414269, 9035583109, 8950038216,
  8863755420, 8776727591, 8688947404, 8600425405, 8511135904, 8421071102, 8330241698, 8238620744, 8146257422, 8053104863,
  7959134800, 7864338217, 7768705824, 7672228112, 7574916179, 7476739101, 7377686583, 7277748070, 7176912668, 7075191673,
  6972551055, 6868978942, 6764463129, 6659025340, 6552636406, 6445230926, 6336849428, 6227465418, 6117041761, 6005604292,
  5893092828, 5779542768, 5664879690, 5549124768, 5432249181, 5314232076, 5195057511, 5074701178, 4953137563, 4830347732,
  4706308009, 4580993851, 4454381487, 4326438558, 4197160974, 4066493347, 3934403787, 3800858670, 3665822190, 3529256075,
  3391120460, 3251371697, 3109964258, 2966848691, 2821983424, 2675296454, 2526725823, 2376204324, 2223658231, 2069006618,
  1912160784, 1753021843, 1591483843, 1427415212, 1260674389, 1091098503, 918496946, 742645764, 563271148, 380037739,
  192517908, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 451 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 321 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 84727329 85384130 1000000 tailC_130_1024 321 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 195059728628 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    195059728628 * 656801 ^ 60 ≤ 3 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 451, (runPrimalTours 451 130 1024 60 (gsInitList180 451)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 451) (b := 130) (epsP := 1024) (s_sub_b := 321) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 84727329) (bp := 85384130) (p := 656801) (q := 1000000)
    (D := 1000000000) (A := 195059728628) (B := 3) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 451 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 279) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 451 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 279) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 451 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 451 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 451 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 451 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 451 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 451 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 451 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 451 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 134990133 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 451 W14_D_FIN W14_EPS_172 (runCone 451 w14OuterCone c172_out) = 134990133 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 134990133 D24 (558696 * 558696) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 451 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 451 451 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 451 451 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 451, (gsSchedUQ24_180 451 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 451 w14OuterStages = (runPrimalTours 451 172 W14_EPS_172 23 (runPrimalTours 451 130 W14_EPS_PRE 60 (gsInitList180 451))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 451 w14OuterStages = (runPrimalTours 451 172 44000 23 (runPrimalTours 451 130 1024 60 (gsInitList180 451))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 451 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 451) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 451) (le_refl 451)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 451) (le_refl 451)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 134990133 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 451 W14_D_FIN W14_EPS_172
            (runCone 451 w14OuterCone (gsSchedUQ24_180 451 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 451 W14_D_FIN W14_EPS_172 (runCone 451 w14OuterCone c172_out) := hmono_n
      _ = 134990133 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((134990133 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((558696 * 558696 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
