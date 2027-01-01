import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 476` Hermite Multiplier (`gamma = 694696 / 10000 = 69.469600`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `142300584` (`gamma_exact = 69.469505 <= 69.469600`).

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
def W14_GAMMA_NUM : Nat := 694696
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1199796800, 2394541824, 3584235072, 4768876544, 5948466240, 7123004160, 8292490304, 9456924672, 10616307264,
  11770638080, 12919917120, 14064144384, 15203319872, 16337443584, 17466515520, 18590535680, 19709504064, 20823420672, 21932285504,
  23036098560, 24134859840, 25228569344, 26317227072, 27400833024, 28479387200, 29552889600, 30621340224, 31684739072, 32743086144,
  33796381440, 34844624960, 35887816704, 36925956672, 37959044864, 38987081280, 40010065920, 41027998784, 42040879872, 43048709184,
  44051486720, 45049212480, 46041886464, 47029508672, 48012079104, 48989597760, 49962064640, 50929479744, 51891843072, 52849154624,
  53801414400, 54748622400, 55690778624, 56627883072, 57559935744, 58486936640, 59408885760, 60325783104, 61237628672, 62144422464,
  63046164480, 63942854720, 64834493184, 65721079872, 66602614784, 67479097920, 68350529280, 69216908864, 70078236672, 70934512704,
  71785736960, 72631909440, 73473030144, 74309099072, 75140116224, 75966081600, 76786995200, 77602857024, 78413667072, 79219425344,
  80020131840, 80815786560, 81606389504, 82391940672, 83172440064, 83947887680, 84718283520, 85483627584, 86243919872, 86999160384,
  87749349120, 88494486080, 89234571264, 89969604672, 90699586304, 91424516160, 92144394240, 92859220544, 93568995072, 94273717824,
  94973388800, 95668008000, 96357575424, 97042091072, 97721554944, 98395967040, 99065327360, 99729635904, 100388892672, 101043097664,
  101692250880, 102336352320, 102975401984, 103609399872, 104238345984, 104862240320, 105481082880, 106094873664, 106703612672, 107307299904,
  107905935360, 108499519040, 109088050944, 109671531072, 110249959424, 110823336000, 111391660800, 111954933824, 112513155072, 113066324544,
  113614442240, 114157508160, 114695522304, 115228484672, 115756395264, 116279254080, 116797061120, 117309816384, 117817519872, 118320171584,
  118817771520, 119310319680, 119797816064, 120280260672, 120757653504, 121229994560, 121697283840, 122159521344, 122616707072, 123068841024,
  123515923200, 123957953600, 124394932224, 124826859072, 125253734144, 125675557440, 126092328960, 126504048704, 126910716672, 127312332864,
  127708897280, 128100409920, 128486870784, 128868279872, 129244637184, 129615942720, 129982196480, 130343398464, 130699548672, 131050647104,
  131396693760, 131737688640, 132073631744, 132404523072, 132730362624, 133051150400, 133366886400, 133677570624, 133983203072, 134283783744,
  134579312640, 134869789760, 135155215104, 135435588672, 135710910464, 135981180480, 136246398720, 136506565184, 136761679872, 137011742784,
  137256753920, 137496713280, 137731620864, 137961476672, 138186280704, 138406032960, 138620733440, 138830382144, 139034979072, 139234524224,
  139429017600, 139618459200, 139802849024, 139982187072, 140156473344, 140325707840, 140489890560, 140649021504, 140803100672, 140952128064,
  141096103680, 141235027520, 141368899584, 141497719872, 141621488384, 141740205120, 141853870080, 141962483264, 142066044672, 142164554304,
  142258012160, 142346418240, 142429772544, 142508075072, 142581325824, 142649524800, 142712672000, 142770767424, 142823811072, 142871802944,
  142914743040, 142952631360, 142985467904, 143013252672, 143035985664, 143053666880, 143066296320, 143073873984, 143076399872, 143073873984,
  143066296320, 143053666880, 143035985664, 143013252672, 142985467904, 142952631360, 142914743040, 142871802944, 142823811072, 142770767424,
  142712672000, 142649524800, 142581325824, 142508075072, 142429772544, 142346418240, 142258012160, 142164554304, 142066044672, 141962483264,
  141853870080, 141740205120, 141621488384, 141497719872, 141368899584, 141235027520, 141096103680, 140952128064, 140803100672, 140649021504,
  140489890560, 140325707840, 140156473344, 139982187072, 139802849024, 139618459200, 139429017600, 139234524224, 139034979072, 138830382144,
  138620733440, 138406032960, 138186280704, 137961476672, 137731620864, 137496713280, 137256753920, 137011742784, 136761679872, 136506565184,
  136246398720, 135981180480, 135710910464, 135435588672, 135155215104, 134869789760, 134579312640, 134283783744, 133983203072, 133677570624,
  133366886400, 133051150400, 132730362624, 132404523072, 132073631744, 131737688640, 131396693760, 131050647104, 130699548672, 130343398464,
  129982196480, 129615942720, 129244637184, 128868279872, 128486870784, 128100409920, 127708897280, 127312332864, 126910716672, 126504048704,
  126092328960, 125675557440, 125253734144, 124826859072, 124394932224, 123957953600, 123515923200, 123068841024, 122616707072, 122159521344,
  121697283840, 121229994560, 120757653504, 120280260672, 119797816064, 119310319680, 118817771520, 118320171584, 117817519872, 117309816384,
  116797061120, 116279254080, 115756395264, 115228484672, 114695522304, 114157508160, 113614442240, 113066324544, 112513155072, 111954933824,
  111391660800, 110823336000, 110249959424, 109671531072, 109088050944, 108499519040, 107905935360, 107307299904, 106703612672, 106094873664,
  105481082880, 104862240320, 104238345984, 103609399872, 102975401984, 102336352320, 101692250880, 101043097664, 100388892672, 99729635904,
  99065327360, 98395967040, 97721554944, 97042091072, 96357575424, 95668008000, 94973388800, 94273717824, 93568995072, 92859220544,
  92144394240, 91424516160, 90699586304, 89969604672, 89234571264, 88494486080, 87749349120, 86999160384, 86243919872, 85483627584,
  84718283520, 83947887680, 83172440064, 82391940672, 81606389504, 80815786560, 80020131840, 79219425344, 78413667072, 77602857024,
  76786995200, 75966081600, 75140116224, 74309099072, 73473030144, 72631909440, 71785736960, 70934512704, 70078236672, 69216908864,
  68350529280, 67479097920, 66602614784, 65721079872, 64834493184, 63942854720, 63046164480, 62144422464, 61237628672, 60325783104,
  59408885760, 58486936640, 57559935744, 56627883072, 55690778624, 54748622400, 53801414400, 52849154624, 51891843072, 50929479744,
  49962064640, 48989597760, 48012079104, 47029508672, 46041886464, 45049212480, 44051486720, 43048709184, 42040879872, 41027998784,
  40010065920, 38987081280, 37959044864, 36925956672, 35887816704, 34844624960, 33796381440, 32743086144, 31684739072, 30621340224,
  29552889600, 28479387200, 27400833024, 26317227072, 25228569344, 24134859840, 23036098560, 21932285504, 20823420672, 19709504064,
  18590535680, 17466515520, 16337443584, 15203319872, 14064144384, 12919917120, 11770638080, 10616307264, 9456924672, 8292490304,
  7123004160, 5948466240, 4768876544, 3584235072, 2394541824, 1199796800, 0]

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
[0, 172076753, 343433555, 514070412, 683987331, 853184321, 1021661392, 1189418556, 1356455826, 1522773216,
  1688370743, 1853248424, 2017406279, 2180844328, 2343562592, 2505561096, 2666839863, 2827398920, 2987238293, 3146358011,
  3304758103, 3462438600, 3619399533, 3775640935, 3931162840, 4085965282, 4240048296, 4393411919, 4546056187, 4697981138,
  4849186809, 4999673240, 5149440469, 5298488536, 5446817481, 5594427343, 5741318162, 5887489978, 6032942831, 6177676761,
  6321691807, 6464988007, 6607565401, 6749424026, 6890563919, 7030985116, 7170687653, 7309671564, 7447936881, 7585483636,
  7722311859, 7858421579, 7993812822, 8128485612, 8262439972, 8395675922, 8528193480, 8659992661, 8791073477, 8921435937,
  9051080047, 9180005810, 9308213225, 9435702287, 9562472987, 9688525311, 9813859242, 9938474757, 10062371828, 10185550423,
  10308010502, 10429752021, 10550774928, 10671079166, 10790664670, 10909531368, 11027679180, 11145108018, 11261817784, 11377808372,
  11493079667, 11607631542, 11721463860, 11834576471, 11946969215, 12058641917, 12169594388, 12279826424, 12389337805, 12498128293,
  12606197667, 12713545725, 12820172283, 12926077173, 13031260241, 13135721352, 13239460389, 13342477247, 13444771835, 13546344077,
  13647193910, 13747321287, 13846726172, 13945408542, 14043368388, 14140605712, 14237120528, 14332912860, 14427982745, 14522330229,
  14615955369, 14708858232, 14801038893, 14892497437, 14983233958, 15073248558, 15162541347, 15251112443, 15338961970, 15426090060,
  15512496851, 15598182488, 15683147121, 15767390907, 15850914006, 15933716584, 16015798811, 16097160861, 16177802913, 16257725147,
  16336927754, 16415410935, 16493174894, 16570219836, 16646545966, 16722153490, 16797042614, 16871213544, 16944666486, 17017401649,
  17089419240, 17160719466, 17231302531, 17301168635, 17370317976, 17438750748, 17506467143, 17573467348, 17639751547, 17705319917,
  17770172632, 17834309860, 17897731762, 17960438496, 18022430211, 18083707053, 18144269161, 18204116666, 18263249691, 18321668349,
  18379372745, 18436362973, 18492639119, 18548201257, 18603049450, 18657183749, 18710604194, 18763310813, 18815303620, 18866582616,
  18917147789, 18966999113, 19016136546, 19064560029, 19112269489, 19159264834, 19205545955, 19251112725, 19295964998, 19340102609,
  19383525371, 19426233077, 19468225498, 19509502382, 19550063454, 19589908414, 19629036936, 19667448669, 19705143232, 19742120217,
  19778379187, 19813919673, 19848741176, 19882843161, 19916225059, 19948886264, 19980826131, 20012043976, 20042539071, 20072310646,
  20101357883, 20129679917, 20157275832, 20184144656, 20210285361, 20235696857, 20260377991, 20284327540, 20307544209, 20330026623,
  20351773322, 20372782756, 20393053273, 20412583112, 20431370392, 20449413095, 20466709053, 20483255921, 20499051144, 20514096846,
  20528395194, 20541948236, 20554757858, 20566825993, 20578154537, 20588746070, 20598601809, 20607723581, 20616113175, 20623772343,
  20630702800, 20636906223, 20642384252, 20647138490, 20651170457, 20654481681, 20657073652, 20658947822, 20660105606, 20660548381,
  20660277438, 20659294077, 20657599562, 20655195116, 20652081925, 20648261086, 20643733707, 20638500857, 20632563566, 20625922825,
  20618579583, 20610534752, 20601789201, 20592343708, 20582199062, 20571356012, 20559815265, 20547577487, 20534643301, 20521013965,
  20506691252, 20491675526, 20475967224, 20459566621, 20442473950, 20424689516, 20406213460, 20387045877, 20367187547, 20346638466,
  20325398582, 20303467796, 20280845958, 20257532871, 20233528288, 20208832041, 20183443780, 20157363102, 20130589550, 20103122752,
  20074962143, 20046107100, 20016557088, 19986311370, 19955369592, 19923731042, 19891394797, 19858359872, 19824625217, 19790189718,
  19755052354, 19719211876, 19682666963, 19645416226, 19607458200, 19568791520, 19529414570, 19489325654, 19448522997, 19407005003,
  19364769865, 19321815288, 19278139305, 19233739760, 19188614230, 19142760509, 19096175944, 19048858176, 19000804292, 18952011564,
  18902477063, 18852197724, 18801170381, 18749391708, 18696858206, 18643566260, 18589512100, 18534691796, 18479101266, 18422736212,
  18365592337, 18307664951, 18248949156, 18189439833, 18129131628, 18068018934, 18006095882, 17943356312, 17879793762, 17815401441,
  17750172291, 17684098756, 17617172862, 17549386180, 17480729782, 17411194187, 17340769308, 17269444375, 17197207891, 17124047438,
  17049949610, 16974899856, 16898882279, 16821879393, 16743871757, 16664837527, 16584751792, 16503584856, 16421942271, 16339831960,
  16257240544, 16174149039, 16090565386, 16006486704, 15922003689, 15836942041, 15751382045, 15665320689, 15578754921, 15491681646,
  15404097725, 15315999977, 15227385175, 15138244144, 15048579472, 14958387791, 14867665683, 14776409681, 14684616266, 14592275675,
  14499390481, 14405957003, 14311971515, 14217430209, 14122322762, 14026651735, 13930413163, 13833602990, 13736217108, 13638251342,
  13539701448, 13440563111, 13340825016, 13240489636, 13139552433, 13038008788, 12935854002, 12833083292, 12729779565, 12626011200,
  12521596857, 12416546149, 12310838797, 12204469301, 12097447448, 11989752150, 11881377613, 11772412954, 11662756981, 11552403513,
  11441346274, 11329578827, 11217094615, 11103886962, 10989966165, 10875308062, 10759905530, 10643751254, 10526855789, 10409193455,
  10290756461, 10171555516, 10051563682, 9930830152, 9809308067, 9686969171, 9563804459, 9439804653, 9314960257, 9189282381,
  9062740114, 8935323175, 8807021022, 8677822776, 8547739747, 8416737922, 8284805445, 8151930127, 8018133710, 7883387043,
  7747624744, 7610887362, 7473148423, 7334370813, 7194580391, 7053716997, 6911816055, 6768803170, 6624699543, 6479476382,
  6333112864, 6185593080, 6036892756, 5886986414, 5735855158, 5583475353, 5429822499, 5274872872, 5118594161, 4960982330,
  4801982048, 4641561486, 4479687086, 4316323114, 4151431375, 3984972089, 3816901702, 3647174787, 3475742007, 3302561914,
  3127562646, 2950682403, 2771854157, 2591004387, 2408052403, 2222909779, 2035477954, 1845651368, 1653298926, 1458279664,
  1260431478, 1059564783, 855457059, 647836644, 436371761, 220641943, 0]

private def eVec130 : List Nat :=
[0, 10004258, 19968994, 29893898, 39778663, 49622984, 59426560, 69189094, 78910291, 88589858,
  98227509, 107822958, 117375922, 126886124, 136353287, 145777139, 155157412, 164493838, 173786155, 183034103,
  192237426, 201395870, 210509184, 219577122, 228599439, 237575894, 246506250, 255390271, 264227726, 273018385,
  281762025, 290458421, 299107355, 307708609, 316261971, 324767230, 333224179, 341632613, 349992331, 358303135,
  366564828, 374777219, 382940118, 391053338, 399116696, 407130010, 415093104, 423005801, 430867929, 438679320,
  446439808, 454149227, 461807418, 469414223, 476969486, 484473055, 491924780, 499324516, 506672116, 513967441,
  521210351, 528400711, 535538387, 542623248, 549655167, 556634019, 563559680, 570432031, 577250954, 584016334,
  590728060, 597386021, 603990110, 610540222, 617036256, 623478112, 629865693, 636198903, 642477651, 648701847,
  654871404, 660986236, 667046262, 673051400, 679001574, 684896707, 690736726, 696521562, 702251144, 707925407,
  713544290, 719107734, 724615685, 730068095, 735464917, 740806111, 746091640, 751321468, 756495567, 761613911,
  766676476, 771683245, 776634203, 781529337, 786368640, 791152106, 795879736, 800551529, 805167493, 809727636,
  814231968, 818680505, 823073265, 827410269, 831691541, 835917107, 840086997, 844201243, 848259882, 852262951,
  856210491, 860102545, 863939159, 867720383, 871446266, 875116864, 878732232, 882292428, 885797514, 889247552,
  892642608, 895982751, 899268049, 902498575, 905674404, 908795611, 911862275, 914874477, 917832299, 920735826,
  923585143, 926380339, 929121504, 931808730, 934442110, 937021740, 939547718, 942020141, 944439111, 946804729,
  949117100, 951376327, 953582519, 955735784, 957836230, 959883970, 961879116, 963821782, 965712083, 967550137,
  969336060, 971069973, 972751995, 974382249, 975960857, 977487945, 978963635, 980388057, 981761335, 983083600,
  984354981, 985575609, 986745614, 987865130, 988934290, 989953229, 990922083, 991840986, 992710077, 993529494,
  994299375, 995019860, 995691089, 996313204, 996886346, 997410659, 997886285, 998313368, 998692054, 999022487,
  999304814, 999539181, 999725735, 999864624, 999955996, 1000000000, 999996786, 999946503, 999849301, 999705333,
  999514748, 999277698, 998994336, 998664814, 998289285, 997867903, 997400821, 996888193, 996330174, 995726917,
  995078579, 994385315, 993647279, 992864629, 992037519, 991166107, 990250548, 989291000, 988287620, 987240745,
  986150708, 985017843, 983842479, 982624943, 981365559, 980064648, 978722531, 977339525, 975915943, 974452099,
  972948301, 971404857, 969822073, 968200250, 966539689, 964840688, 963103543, 961328547, 959515991, 957666164,
  955779354, 953855843, 951895915, 949899850, 947867926, 945800418, 943697601, 941559746, 939387122, 937179997,
  934938636, 932663303, 930354259, 928011764, 925636074, 923227444, 920786130, 918312381, 915806447, 913268576,
  910699014, 908098004, 905465788, 902802606, 900108697, 897384297, 894629640, 891844959, 889030485, 886186448,
  883313074, 880410589, 877479218, 874519182, 871530702, 868513996, 865469283, 862396777, 859296692, 856169240,
  853014632, 849833076, 846624781, 843389951, 840128791, 836841503, 833528288, 830189347, 826824875, 823435071,
  820020129, 816580241, 813115601, 809626399, 806112822, 802575060, 799013298, 795427720, 791818510, 788185850,
  784529920, 780850898, 777148964, 773424292, 769677058, 765907435, 762115596, 758301711, 754465950, 750608481,
  746729472, 742829088, 738907493, 734964850, 731001322, 727017069, 723012251, 718987025, 714941549, 710875979,
  706790469, 702685172, 698560240, 694415826, 690252078, 686069145, 681867175, 677646314, 673406708, 669148501,
  664871835, 660576854, 656263697, 651932504, 647583415, 643216567, 638832097, 634430139, 630010830, 625574301,
  621120686, 616650116, 612162722, 607658632, 603137975, 598600880, 594047471, 589477876, 584908281, 580338686,
  575769091, 571199496, 566629901, 562060306, 557490711, 552921116, 548351520, 543781924, 539212328, 534642732,
  530073136, 525503540, 520933944, 516364348, 511794752, 507225156, 502655560, 498085964, 493516368, 488946772,
  484377176, 479807580, 475237984, 470668388, 466098792, 461529196, 456959600, 452390004, 447820408, 443250812,
  438681216, 434111620, 429542024, 424972428, 420402832, 415833236, 411263640, 406694044, 402124448, 397554852,
  392985256, 388415660, 383846064, 379276468, 374706872, 370137276, 365567680, 360998084, 356428488, 351858892,
  347289296, 342719700, 338150104, 333580508, 329010912, 324441316, 319871720, 315302124, 310732528, 306162932,
  301593336, 297023740, 292454144, 287884548, 283314952, 278745356, 274175760, 269606164, 265036568, 260466972,
  255897376, 251327780, 246758184, 242188588, 237618992, 233049396, 228479800, 223910204, 219340608, 214771012,
  210201416, 205631820, 201062224, 196492628, 191923032, 187353436, 182783840, 178214244, 173644648, 169075052,
  164505456, 159935860, 155366264, 150796668, 146227072, 141657476, 137087880, 132518284, 127948688, 123379092,
  118809496, 114239900, 109670304, 105100708, 100531112, 95961516, 91391920, 86822324, 82252728, 77683132,
  73113536, 68543940, 63974344, 59404748, 54835152, 50265556, 45695960, 41126364, 36556768, 31987172,
  27417576, 22847980, 18278384, 13708788, 9139192, 4569596, 0]

private def u130 : List Nat :=
[0, 172076754, 343433556, 514070414, 683987333, 853184323, 1021661395, 1189418559, 1356455829, 1522773220,
  1688370747, 1853248428, 2017406283, 2180844333, 2343562597, 2505561101, 2666839869, 2827398926, 2987238299, 3146358018,
  3304758110, 3462438607, 3619399541, 3775640943, 3931162848, 4085965291, 4240048305, 4393411928, 4546056196, 4697981148,
  4849186819, 4999673250, 5149440480, 5298488547, 5446817492, 5594427355, 5741318174, 5887489990, 6032942843, 6177676774,
  6321691820, 6464988020, 6607565415, 6749424040, 6890563933, 7030985130, 7170687668, 7309671579, 7447936896, 7585483651,
  7722311875, 7858421595, 7993812838, 8128485628, 8262439989, 8395675939, 8528193497, 8659992678, 8791073495, 8921435955,
  9051080065, 9180005828, 9308213244, 9435702306, 9562473006, 9688525330, 9813859262, 9938474777, 10062371848, 10185550443,
  10308010523, 10429752042, 10550774949, 10671079187, 10790664691, 10909531390, 11027679202, 11145108040, 11261817806, 11377808395,
  11493079690, 11607631565, 11721463883, 11834576494, 11946969239, 12058641941, 12169594412, 12279826448, 12389337829, 12498128318,
  12606197692, 12713545750, 12820172308, 12926077198, 13031260267, 13135721378, 13239460415, 13342477273, 13444771861, 13546344103,
  13647193937, 13747321314, 13846726199, 13945408569, 14043368415, 14140605739, 14237120556, 14332912888, 14427982773, 14522330257,
  14615955397, 14708858260, 14801038921, 14892497466, 14983233987, 15073248587, 15162541376, 15251112472, 15338961999, 15426090089,
  15512496881, 15598182518, 15683147151, 15767390937, 15850914036, 15933716614, 16015798841, 16097160891, 16177802944, 16257725178,
  16336927785, 16415410966, 16493174925, 16570219867, 16646545997, 16722153521, 16797042646, 16871213576, 16944666518, 17017401681,
  17089419272, 17160719498, 17231302563, 17301168667, 17370318008, 17438750780, 17506467175, 17573467381, 17639751580, 17705319950,
  17770172665, 17834309893, 17897731795, 17960438529, 18022430244, 18083707086, 18144269194, 18204116699, 18263249724, 18321668382,
  18379372778, 18436363007, 18492639153, 18548201291, 18603049484, 18657183783, 18710604228, 18763310847, 18815303654, 18866582650,
  18917147823, 18966999147, 19016136580, 19064560063, 19112269523, 19159264868, 19205545989, 19251112759, 19295965032, 19340102643,
  19383525405, 19426233111, 19468225532, 19509502416, 19550063488, 19589908448, 19629036970, 19667448703, 19705143266, 19742120251,
  19778379221, 19813919707, 19848741210, 19882843195, 19916225093, 19948886298, 19980826165, 20012044010, 20042539105, 20072310680,
  20101357917, 20129679951, 20157275866, 20184144690, 20210285395, 20235696891, 20260378025, 20284327574, 20307544243, 20330026657,
  20351773356, 20372782790, 20393053307, 20412583146, 20431370426, 20449413129, 20466709087, 20483255955, 20499051178, 20514096880,
  20528395228, 20541948270, 20554757892, 20566826027, 20578154571, 20588746104, 20598601843, 20607723615, 20616113209, 20623772377,
  20630702834, 20636906257, 20642384285, 20647138523, 20651170490, 20654481714, 20657073685, 20658947855, 20660105639, 20660548414,
  20660277471, 20659294110, 20657599595, 20655195149, 20652081958, 20648261119, 20643733740, 20638500890, 20632563598, 20625922857,
  20618579615, 20610534784, 20601789233, 20592343740, 20582199094, 20571356044, 20559815297, 20547577519, 20534643333, 20521013997,
  20506691283, 20491675557, 20475967255, 20459566652, 20442473981, 20424689547, 20406213491, 20387045908, 20367187578, 20346638497,
  20325398613, 20303467826, 20280845988, 20257532901, 20233528318, 20208832071, 20183443810, 20157363132, 20130589580, 20103122782,
  20074962173, 20046107129, 20016557117, 19986311399, 19955369621, 19923731071, 19891394826, 19858359901, 19824625246, 19790189746,
  19755052382, 19719211904, 19682666991, 19645416254, 19607458228, 19568791548, 19529414598, 19489325682, 19448523024, 19407005030,
  19364769892, 19321815315, 19278139332, 19233739787, 19188614257, 19142760536, 19096175970, 19048858202, 19000804318, 18952011590,
  18902477089, 18852197750, 18801170407, 18749391733, 18696858231, 18643566285, 18589512125, 18534691821, 18479101291, 18422736237,
  18365592362, 18307664975, 18248949180, 18189439857, 18129131652, 18068018958, 18006095906, 17943356336, 17879793785, 17815401464,
  17750172314, 17684098779, 17617172885, 17549386203, 17480729805, 17411194209, 17340769330, 17269444397, 17197207913, 17124047460,
  17049949632, 16974899877, 16898882300, 16821879414, 16743871778, 16664837548, 16584751813, 16503584877, 16421942291, 16339831980,
  16257240564, 16174149059, 16090565406, 16006486724, 15922003708, 15836942060, 15751382064, 15665320708, 15578754940, 15491681665,
  15404097744, 15315999995, 15227385193, 15138244162, 15048579490, 14958387809, 14867665701, 14776409698, 14684616283, 14592275692,
  14499390498, 14405957020, 14311971532, 14217430226, 14122322778, 14026651751, 13930413179, 13833603006, 13736217124, 13638251358,
  13539701463, 13440563126, 13340825031, 13240489651, 13139552448, 13038008803, 12935854016, 12833083306, 12729779579, 12626011214,
  12521596871, 12416546163, 12310838811, 12204469314, 12097447461, 11989752163, 11881377626, 11772412967, 11662756994, 11552403525,
  11441346286, 11329578839, 11217094627, 11103886974, 10989966177, 10875308074, 10759905541, 10643751265, 10526855800, 10409193466,
  10290756472, 10171555527, 10051563692, 9930830162, 9809308077, 9686969181, 9563804469, 9439804663, 9314960267, 9189282390,
  9062740123, 8935323184, 8807021031, 8677822785, 8547739756, 8416737930, 8284805453, 8151930135, 8018133718, 7883387051,
  7747624752, 7610887369, 7473148430, 7334370820, 7194580398, 7053717004, 6911816062, 6768803177, 6624699549, 6479476388,
  6333112870, 6185593086, 6036892762, 5886986420, 5735855163, 5583475358, 5429822504, 5274872877, 5118594166, 4960982335,
  4801982053, 4641561490, 4479687090, 4316323118, 4151431379, 3984972093, 3816901706, 3647174790, 3475742010, 3302561917,
  3127562649, 2950682406, 2771854160, 2591004390, 2408052405, 2222909781, 2035477956, 1845651370, 1653298928, 1458279666,
  1260431479, 1059564784, 855457060, 647836645, 436371762, 220641944, 0]

private def c172_m0 : List Nat :=
[0, 142304649, 284015858, 425133711, 565658298, 705589709, 844928039, 983673384, 1121825845, 1259385524,
  1396352525, 1532726954, 1668508923, 1803698542, 1938295923, 2072301180, 2205714430, 2338535789, 2470765376, 2602403311,
  2733449715, 2863904710, 2993768419, 3123040965, 3251722472, 3379813064, 3507312866, 3634222003, 3760540600, 3886268782,
  4011406674, 4135954400, 4259912084, 4383279850, 4506057820, 4628246115, 4749844857, 4870854165, 4991274157, 5111104951,
  5230346662, 5348999404, 5467063289, 5584538427, 5701424926, 5817722892, 5933432431, 6048553653, 6163086664, 6277031567,
  6390388462, 6503157445, 6615338609, 6726932042, 6837937830, 6948356056, 7058186799, 7167430133, 7276086128, 7384154849,
  7491636355, 7598530700, 7704837933, 7810558099, 7915691234, 8020237371, 8124196536, 8227568748, 8330354021, 8432552361,
  8534163769, 8635188239, 8735625759, 8835476310, 8934739863, 9033416384, 9131505828, 9229008143, 9325923269, 9422251136,
  9517991665, 9613144767, 9707710345, 9801688292, 9895078489, 9987880807, 10080095109, 10171721244, 10262759051, 10353208357,
  10443068977, 10532340712, 10621023353, 10709116675, 10796620441, 10883534399, 10969858284, 11055591814, 11140734694, 11225286612,
  11309247240, 11392616232, 11475393227, 11557577843, 11639169681, 11720168323, 11800573330, 11880384243, 11959600583, 12038221846,
  12116247508, 12193677018, 12270509801, 12346745255, 12422382752, 12497421635, 12571861216, 12645700777, 12718939568, 12791576802,
  12863611658, 12935043274, 13005870749, 13076093138, 13145709451, 13214718647, 13283119633, 13350911259, 13418092313, 13484661515,
  13550617512, 13615958866, 13680684049, 13744791424, 13808279226, 13871148823, 13933401564, 13995038781, 14056061788, 14116472239,
  14176271937, 14235462125, 14294044030, 14352018834, 14409387728, 14466151884, 14522312458, 14577870586, 14632827363, 14687183891,
  14740941253, 14794100516, 14846662728, 14898628893, 14949999971, 15000776957, 15050960882, 15100552651, 15149553124, 15197963252,
  15245783940, 15293016103, 15339660777, 15385718784, 15431190899, 15476077908, 15520380635, 15564099828, 15607236216, 15649790511,
  15691763406, 15733155574, 15773967701, 15814200452, 15853854445, 15892930278, 15931428560, 15969349882, 16006694877, 16043464097,
  16079657980, 16115277008, 16150321642, 16184792869, 16218690657, 16252015441, 16284767634, 16316947632, 16348555808, 16379592515,
  16410058087, 16439952836, 16469277019, 16498030906, 16526214747, 16553828770, 16580873182, 16607348168, 16633253854, 16658590382,
  16683357871, 16707556417, 16731186095, 16754246918, 16776738914, 16798662088, 16820016421, 16840801871, 16861018371, 16880665831,
  16899744135, 16918253103, 16936192569, 16953562343, 16970362209, 16986591924, 17002251219, 17017340309, 17031859804, 17045809258,
  17059188282, 17071996372, 17084232995, 17095897678, 17106989827, 17117508819, 17127454552, 17136826336, 17145623450, 17153845141,
  17161490621, 17168559070, 17175049633, 17180961520, 17186293806, 17191045529, 17195215690, 17198803357, 17201807455, 17204226869,
  17206060553, 17207307310, 17207966237, 17208036162, 17207515757, 17206403649, 17204698419, 17202398600, 17199502800, 17196009453,
  17191916944, 17187223605, 17181927714, 17176027627, 17169521509, 17162407468, 17154683552, 17146347946, 17137398677, 17127833402,
  17117650029, 17106846322, 17095419843, 17083368319, 17070689140, 17057379917, 17043437842, 17028860246, 17013644308, 16997787103,
  16981285630, 16964136764, 16946337250, 16927883741, 16908772773, 16889000759, 16868563994, 16847458608, 16825680728, 16803226182,
  16780090638, 16756269592, 16731758359, 16706552058, 16680645605, 16654033693, 16626710779, 16598671066, 16569908549, 16540416839,
  16510189224, 16479218640, 16447497636, 16415018334, 16381772385, 16347750914, 16312944482, 16277342940, 16240935374, 16203709988,
  16165653946, 16126753183, 16086992126, 16046353342, 16004817012, 15962359297, 15919517217, 15876289068, 15832673118, 15788667627,
  15744332434, 15699694784, 15654660257, 15609227050, 15563389074, 15517148755, 15470504233, 15423453627, 15375995037, 15328122156,
  15279837435, 15231138914, 15182024610, 15132492522, 15082536105, 15032148728, 14981337435, 14930109352, 14878443867, 14826334122,
  14773796665, 14720824603, 14667420476, 14613605974, 14559345321, 14504631373, 14449466621, 14393858494, 14337794786, 14281273067,
  14224290868, 14166845712, 14108935080, 14050561525, 13991722499, 13932410248, 13872622116, 13812360691, 13751623284, 13690417816,
  13628730904, 13566543562, 13503863728, 13440688519, 13377108627, 13312949749, 13248292168, 13183132870, 13117468798, 13051296855,
  12984613899, 12917416745, 12849702163, 12781460976, 12712695767, 12643403165, 12573579749, 12503222049, 12432326541, 12360883460,
  12288895374, 12216358598, 12143269403, 12069623977, 11995411993, 11920636007, 11845292050, 11769376063, 11692883933, 11615811480,
  11538154457, 11459908543, 11381062418, 11301618551, 11221572399, 11140919338, 11059654663, 10977773588, 10895359013, 10812479311,
  10728953137, 10644790098, 10559969910, 10474487066, 10388351347, 10301541659, 10214052202, 10125972086, 10037200112, 9947730092,
  9857555743, 9766670620, 9675068160, 9582741677, 9489701462, 9395923343, 9301400191, 9206124681, 9110107359, 9013322535,
  8915762410, 8817437683, 8718321406, 8618462762, 8517814880, 8416349495, 8314057589, 8210929873, 8106956839, 8002149584,
  7896477183, 7789929342, 7682495507, 7574164782, 7464948464, 7354812523, 7243745087, 7131733951, 7018800839, 6904916582,
  6790015779, 6674138958, 6557259625, 6439340645, 6320407853, 6200401066, 6079355683, 5957197282, 5833947037, 5709576127,
  5584063699, 5457393811, 5329542155, 5200483218, 5070198064, 4938663018, 4805853537, 4671745851, 4536307599, 4399534692,
  4261371742, 4121786859, 3980746419, 3838214616, 3694153178, 3548522240, 3401278154, 3252375392, 3101764502, 2949403912,
  2795221619, 2639155665, 2481138843, 2321097427, 2158950492, 1994609335, 1827975071, 1658941748, 1487377795, 1313141649,
  1136070440, 955973560, 772627055, 585757117, 395028385, 200013231, 0]

private def c172_out : List Nat :=
[0, 142300586, 284007754, 425121588, 565642178, 705569614, 844903991, 983645406, 1121793959, 1259349752,
  1396312889, 1532683477, 1668461627, 1803647449, 1938241056, 2072242562, 2205652083, 2338469736, 2470695640, 2602329915,
  2733372682, 2863824063, 2993684180, 3122953157, 3251631118, 3379718188, 3507214491, 3634120153, 3760435298, 3886160052,
  4011294539, 4135838883, 4259793209, 4383157639, 4505932297, 4628117304, 4749712781, 4870718848, 4991135623, 5110963223,
  5230201764, 5348851360, 5466912122, 5584384161, 5701267585, 5817562499, 5933269010, 6048387228, 6162917259, 6276859206,
  6390213169, 6502979244, 6615157524, 6726748097, 6837751048, 6948166461, 7057994415, 7167234985, 7275888239, 7383954243,
  7491433056, 7598324732, 7704629321, 7810346866, 7915477405, 8020020970, 8123977586, 8227347274, 8330130046, 8432325910,
  8533934865, 8634956907, 8735392023, 8835240193, 8934501390, 9033175578, 9131262713, 9228762744, 9325675609, 9422001239,
  9517739555, 9612890469, 9707453883, 9801429689, 9894817769, 9987617995, 10079830228, 10171454318, 10262490104, 10352937413,
  10442796059, 10532065845, 10620746560, 10708837979, 10796339866, 10883251969, 10969574023, 11055305746, 11140446842, 11224997000,
  11308955892, 11392323172, 11475098477, 11557281427, 11638871623, 11719868646, 11800272058, 11880081400, 11959296191, 12037915930,
  12115940090, 12193368122, 12270199450, 12346433473, 12422069562, 12497107060, 12571545279, 12645383502, 12718620977, 12791256919,
  12863290506, 12934720876, 13005547128, 13075768317, 13145383453, 13214391495, 13282791350, 13350581868, 13417761836, 13484329975,
  13550284932, 13615625269, 13680349457, 13744455860, 13807942713, 13870811383, 13933063220, 13994699555, 14055721702, 14116131315,
  14175930197, 14235119591, 14293700723, 14351674775, 14409042939, 14465806386, 14521966272, 14577523733, 14632479864, 14686835766,
  14740592523, 14793751201, 14846312849, 14898278470, 14949649024, 15000425506, 15050608947, 15100200252, 15149200280, 15197609983,
  15245430266, 15292662043, 15339306350, 15385364009, 15430835796, 15475722495, 15520024931, 15563743851, 15606879985, 15649434045,
  15691406723, 15732798692, 15773610638, 15813843226, 15853497074, 15892572780, 15931070953, 15968992183, 16006337104, 16043106267,
  16079300110, 16114919115, 16149963744, 16184434983, 16218332800, 16251657629, 16284409885, 16316589961, 16348198232, 16379235051,
  16409700751, 16439595644, 16468919987, 16497674050, 16525858083, 16553472314, 16580516950, 16606992175, 16632898116, 16658234914,
  16683002689, 16707201537, 16730831531, 16753892685, 16776385027, 16798308562, 16819663271, 16840449112, 16860666018, 16880313898,
  16899392637, 16917902054, 16935841984, 16953212236, 16970012594, 16986242815, 17001902630, 17016992254, 17031512297, 17045462313,
  17058841913, 17071650592, 17083887818, 17095553117, 17106645895, 17117165529, 17127111918, 17136484371, 17145282168, 17153504554,
  17161150742, 17168219912, 17174711209, 17180623843, 17185956888, 17190709382, 17194880327, 17198468790, 17201473697, 17203893932,
  17205728449, 17206976051, 17207635835, 17207706630, 17207187107, 17206075892, 17204371567, 17202072665, 17199177793, 17195685386,
  17191593828, 17186901451, 17181606535, 17175707433, 17169202312, 17162089279, 17154366382, 17146031806, 17137083578, 17127519355,
  17117337044, 17106534410, 17095109016, 17083058587, 17070380514, 17057072407, 17043131458, 17028554998, 17013340207, 16997484160,
  16980983855, 16963836167, 16946037841, 16927585530, 16908475770, 16888704974, 16868269437, 16847165288, 16825388655, 16802935366,
  16779801088, 16755981318, 16731471370, 16706266364, 16680361216, 16653750618, 16626429028, 16598390648, 16569629473, 16540139114,
  16509912859, 16478943645, 16447224019, 16414746104, 16381501551, 16347481485, 16312676467, 16277076347, 16240670213, 16203446267,
  16165391673, 16126492367, 16086732776, 16046095466, 16004560619, 15962104394, 15919263805, 15876037146, 15832422686, 15788418685,
  15744084982, 15699448823, 15654415787, 15608984071, 15563147586, 15516908757, 15470265725, 15423216610, 15375759511, 15327888121,
  15279604891, 15230907860, 15181795047, 15132264450, 15082309523, 15031923637, 14981113834, 14929887241, 14878223247, 14826114993,
  14773579026, 14720608455, 14667205819, 14613392808, 14559133645, 14504421187, 14449257926, 14393651289, 14337589071, 14281068843,
  14224088135, 14166644470, 14108735328, 14050363264, 13991525728, 13932214967, 13872428325, 13812168390, 13751432474, 13690228496,
  13628543075, 13566357223, 13503678880, 13440505161, 13376926760, 13312769373, 13248113283, 13182955475, 13117292894, 13051122441,
  12984440975, 12917245312, 12849532221, 12781292525, 12712528807, 12643237696, 12573415771, 12503059562, 12432165545, 12360723955,
  12288737360, 12216202075, 12143114371, 12069470435, 11995259942, 11920485447, 11845142981, 11769228485, 11692737846, 11615666884,
  11538011351, 11459766927, 11380922293, 11301479917, 11221435256, 11140783686, 11059520502, 10977640917, 10895227833, 10812349621,
  10728824938, 10644663390, 10559844692, 10474363339, 10388229111, 10301420914, 10213932948, 10125854323, 10037083839, 9947615309,
  9857442450, 9766558817, 9674957847, 9582632855, 9489594130, 9395817502, 9301295841, 9206021822, 9110005990, 9013222657,
  8915664023, 8817340787, 8718226001, 8618368847, 8517722456, 8416258561, 8313968146, 8210841921, 8106870377, 8002064612,
  7896393702, 7789847352, 7682415007, 7574085773, 7464870946, 7354736496, 7243670551, 7131660905, 7018729283, 6904846517,
  6789947204, 6674071874, 6557194032, 6439276542, 6320345241, 6200339945, 6079296053, 5957139143, 5833890389, 5709520970,
  5584010033, 5457341636, 5329491471, 5200434024, 5070150361, 4938616806, 4805808816, 4671702620, 4536265859, 4399494443,
  4261332984, 4121749592, 3980710643, 3838180331, 3694120384, 3548490937, 3401248342, 3252347070, 3101737671, 2949378572,
  2795197769, 2639133306, 2481117975, 2321078050, 2158932605, 1994592939, 1827960166, 1658928334, 1487365871, 1313131216,
  1136061498, 955966108, 772621094, 585752646, 395025404, 200011740, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 476 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 346 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 88543149 89229530 1000000 tailC_130_1024 346 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 214276022870 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    214276022870 * 686381 ^ 60 ≤ 34 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 34 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 476, (runPrimalTours 476 130 1024 60 (gsInitList180 476)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 476) (b := 130) (epsP := 1024) (s_sub_b := 346) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 88543149) (bp := 89229530) (p := 686381) (q := 1000000)
    (D := 1000000000) (A := 214276022870) (B := 34) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 476 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 304) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 476 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 304) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 476 172 44000 25 u130 = c172_out := by
  have ha0 : runPrimalTours 476 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 476 172 44000 25 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 476 172 44000 t u130) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 476 172 44000 14 11 u130).trans
        ((congrArg (runPrimalTours 476 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 476 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 476 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 142300584 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 476 W14_D_FIN W14_EPS_172 (runCone 476 w14OuterCone c172_out) = 142300584 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 142300584 D24 (694696 * 694696) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 476 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 476 476 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 476 476 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 476, (gsSchedUQ24_180 476 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 476 w14OuterStages = (runPrimalTours 476 172 W14_EPS_172 25 (runPrimalTours 476 130 W14_EPS_PRE 60 (gsInitList180 476))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 476 w14OuterStages = (runPrimalTours 476 172 44000 25 (runPrimalTours 476 130 1024 60 (gsInitList180 476))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 476 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 476) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 476) (le_refl 476)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 476) (le_refl 476)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 142300584 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 476 W14_D_FIN W14_EPS_172
            (runCone 476 w14OuterCone (gsSchedUQ24_180 476 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 476 W14_D_FIN W14_EPS_172 (runCone 476 w14OuterCone c172_out) := hmono_n
      _ = 142300584 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((142300584 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((694696 * 694696 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
