import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 441` Hermite Multiplier (`gamma = 512444 / 10000 = 51.244400`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `132090072` (`gamma_exact = 51.243609 <= 51.244400`).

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
def W14_GAMMA_NUM : Nat := 512444
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1111390720, 2217729664, 3319016832, 4415252224, 5506435840, 6592567680, 7673647744, 8749676032, 9820652544,
  10886577280, 11947450240, 13003271424, 14054040832, 15099758464, 16140424320, 17176038400, 18206600704, 19232111232, 20252569984,
  21267976960, 22278332160, 23283635584, 24283887232, 25279087104, 26269235200, 27254331520, 28234376064, 29209368832, 30179309824,
  31144199040, 32104036480, 33058822144, 34008556032, 34953238144, 35892868480, 36827447040, 37756973824, 38681448832, 39600872064,
  40515243520, 41424563200, 42328831104, 43228047232, 44122211584, 45011324160, 45895384960, 46774393984, 47648351232, 48517256704,
  49381110400, 50239912320, 51093662464, 51942360832, 52786007424, 53624602240, 54458145280, 55286636544, 56110076032, 56928463744,
  57741799680, 58550083840, 59353316224, 60151496832, 60944625664, 61732702720, 62515728000, 63293701504, 64066623232, 64834493184,
  65597311360, 66355077760, 67107792384, 67855455232, 68598066304, 69335625600, 70068133120, 70795588864, 71517992832, 72235345024,
  72947645440, 73654894080, 74357090944, 75054236032, 75746329344, 76433370880, 77115360640, 77792298624, 78464184832, 79131019264,
  79792801920, 80449532800, 81101211904, 81747839232, 82389414784, 83025938560, 83657410560, 84283830784, 84905199232, 85521515904,
  86132780800, 86738993920, 87340155264, 87936264832, 88527322624, 89113328640, 89694282880, 90270185344, 90841036032, 91406834944,
  91967582080, 92523277440, 93073921024, 93619512832, 94160052864, 94695541120, 95225977600, 95751362304, 96271695232, 96786976384,
  97297205760, 97802383360, 98302509184, 98797583232, 99287605504, 99772576000, 100252494720, 100727361664, 101197176832, 101661940224,
  102121651840, 102576311680, 103025919744, 103470476032, 103909980544, 104344433280, 104773834240, 105198183424, 105617480832, 106031726464,
  106440920320, 106845062400, 107244152704, 107638191232, 108027177984, 108411112960, 108789996160, 109163827584, 109532607232, 109896335104,
  110255011200, 110608635520, 110957208064, 111300728832, 111639197824, 111972615040, 112300980480, 112624294144, 112942556032, 113255766144,
  113563924480, 113867031040, 114165085824, 114458088832, 114746040064, 115028939520, 115306787200, 115579583104, 115847327232, 116110019584,
  116367660160, 116620248960, 116867785984, 117110271232, 117347704704, 117580086400, 117807416320, 118029694464, 118246920832, 118459095424,
  118666218240, 118868289280, 119065308544, 119257276032, 119444191744, 119626055680, 119802867840, 119974628224, 120141336832, 120302993664,
  120459598720, 120611152000, 120757653504, 120899103232, 121035501184, 121166847360, 121293141760, 121414384384, 121530575232, 121641714304,
  121747801600, 121848837120, 121944820864, 122035752832, 122121633024, 122202461440, 122278238080, 122348962944, 122414636032, 122475257344,
  122530826880, 122581344640, 122626810624, 122667224832, 122702587264, 122732897920, 122758156800, 122778363904, 122793519232, 122803622784,
  122808674560, 122808674560, 122803622784, 122793519232, 122778363904, 122758156800, 122732897920, 122702587264, 122667224832, 122626810624,
  122581344640, 122530826880, 122475257344, 122414636032, 122348962944, 122278238080, 122202461440, 122121633024, 122035752832, 121944820864,
  121848837120, 121747801600, 121641714304, 121530575232, 121414384384, 121293141760, 121166847360, 121035501184, 120899103232, 120757653504,
  120611152000, 120459598720, 120302993664, 120141336832, 119974628224, 119802867840, 119626055680, 119444191744, 119257276032, 119065308544,
  118868289280, 118666218240, 118459095424, 118246920832, 118029694464, 117807416320, 117580086400, 117347704704, 117110271232, 116867785984,
  116620248960, 116367660160, 116110019584, 115847327232, 115579583104, 115306787200, 115028939520, 114746040064, 114458088832, 114165085824,
  113867031040, 113563924480, 113255766144, 112942556032, 112624294144, 112300980480, 111972615040, 111639197824, 111300728832, 110957208064,
  110608635520, 110255011200, 109896335104, 109532607232, 109163827584, 108789996160, 108411112960, 108027177984, 107638191232, 107244152704,
  106845062400, 106440920320, 106031726464, 105617480832, 105198183424, 104773834240, 104344433280, 103909980544, 103470476032, 103025919744,
  102576311680, 102121651840, 101661940224, 101197176832, 100727361664, 100252494720, 99772576000, 99287605504, 98797583232, 98302509184,
  97802383360, 97297205760, 96786976384, 96271695232, 95751362304, 95225977600, 94695541120, 94160052864, 93619512832, 93073921024,
  92523277440, 91967582080, 91406834944, 90841036032, 90270185344, 89694282880, 89113328640, 88527322624, 87936264832, 87340155264,
  86738993920, 86132780800, 85521515904, 84905199232, 84283830784, 83657410560, 83025938560, 82389414784, 81747839232, 81101211904,
  80449532800, 79792801920, 79131019264, 78464184832, 77792298624, 77115360640, 76433370880, 75746329344, 75054236032, 74357090944,
  73654894080, 72947645440, 72235345024, 71517992832, 70795588864, 70068133120, 69335625600, 68598066304, 67855455232, 67107792384,
  66355077760, 65597311360, 64834493184, 64066623232, 63293701504, 62515728000, 61732702720, 60944625664, 60151496832, 59353316224,
  58550083840, 57741799680, 56928463744, 56110076032, 55286636544, 54458145280, 53624602240, 52786007424, 51942360832, 51093662464,
  50239912320, 49381110400, 48517256704, 47648351232, 46774393984, 45895384960, 45011324160, 44122211584, 43228047232, 42328831104,
  41424563200, 40515243520, 39600872064, 38681448832, 37756973824, 36827447040, 35892868480, 34953238144, 34008556032, 33058822144,
  32104036480, 31144199040, 30179309824, 29209368832, 28234376064, 27254331520, 26269235200, 25279087104, 24283887232, 23283635584,
  22278332160, 21267976960, 20252569984, 19232111232, 18206600704, 17176038400, 16140424320, 15099758464, 14054040832, 13003271424,
  11947450240, 10886577280, 9820652544, 8749676032, 7673647744, 6592567680, 5506435840, 4415252224, 3319016832, 2217729664,
  1111390720, 0]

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
[0, 159576595, 318434187, 476572816, 633992522, 790693344, 946675321, 1101938491, 1256482892, 1410308561,
  1563415535, 1715803848, 1867473535, 2018424628, 2168657160, 2318171160, 2466966656, 2615043675, 2762402242, 2909042379,
  3054964106, 3200167440, 3344652397, 3488418989, 3631467225, 3773797112, 3915408651, 4056301842, 4196476680, 4335933156,
  4474671256, 4612690963, 4749992254, 4886575102, 5022439473, 5157585328, 5292012623, 5425721307, 5558711322, 5690982603,
  5822535077, 5953368665, 6083483279, 6212878821, 6341555186, 6469512257, 6596749908, 6723268002, 6849066390, 6974144910,
  7098503388, 7222141635, 7345059448, 7467256606, 7588732870, 7709488020, 7829521855, 7948834190, 8067424856, 8185293701,
  8302440588, 8418865401, 8534568035, 8649548399, 8763806417, 8877342027, 8990155180, 9102245841, 9213613988, 9324259611,
  9434182711, 9543383303, 9651861412, 9759617073, 9866650333, 9972961249, 10078549888, 10183416325, 10287560645, 10390982942,
  10493683319, 10595661884, 10696918756, 10797454059, 10897267925, 10996360492, 11094731905, 11192382315, 11289311877, 11385520752,
  11481009106, 11575777109, 11669824935, 11763152763, 11855760774, 11947649157, 12038818115, 12129267850, 12218998568, 12308010474,
  12396303774, 12483878674, 12570735380, 12656874098, 12742295037, 12826998405, 12910984408, 12994253249, 13076805129, 13158640246,
  13239758794, 13320160965, 13399846947, 13478816922, 13557071068, 13634609559, 13711432563, 13787540242, 13862932752, 13937610243,
  14011572861, 14084820745, 14157354027, 14229172829, 14300277264, 14370667436, 14440343441, 14509305363, 14577553277, 14645087246,
  14711907321, 14778013542, 14843405937, 14908084520, 14972049292, 15035300241, 15097837342, 15159660551, 15220769811, 15281165047,
  15340846168, 15399813065, 15458065611, 15515603661, 15572427048, 15628535586, 15683929068, 15738607265, 15792569926, 15845816775,
  15898347511, 15950161810, 16001259319, 16051639658, 16101302420, 16150247166, 16198473429, 16245980708, 16292768469, 16338836143,
  16384183124, 16428808768, 16472712389, 16515893261, 16558350612, 16600083626, 16641091437, 16681373128, 16720927728, 16759754209,
  16797851481, 16835218391, 16871853716, 16907756161, 16942924351, 16977356826, 17011052036, 17044008329, 17076223944, 17107697000,
  17138425480, 17168407214, 17197639858, 17226120857, 17253852335, 17280836459, 17307075277, 17332570675, 17357324587, 17381338908,
  17404616217, 17427157732, 17448965280, 17470040650, 17490385594, 17510001827, 17528891026, 17547054832, 17564494847, 17581212590,
  17597209590, 17612487337, 17627047283, 17640890843, 17654019394, 17666434227, 17678136643, 17689127904, 17699409234, 17708981819,
  17717846756, 17726005153, 17733458080, 17740206566, 17746251601, 17751594136, 17756235081, 17760175307, 17763415590, 17765956720,
  17767799446, 17768944475, 17769392473, 17769144064, 17768200504, 17766563567, 17764233618, 17761211092, 17757496266, 17753089371,
  17747990713, 17742200433, 17735718626, 17728546073, 17720682769, 17712128662, 17702883652, 17692947591, 17682320281, 17671001474,
  17658991004, 17646288519, 17632893617, 17618805841, 17604024820, 17588549987, 17572380720, 17555516485, 17537956543, 17519700541,
  17500747768, 17481097300, 17460748151, 17439699272, 17417949549, 17395497962, 17372343260, 17348484124, 17323919163, 17298646913,
  17272666009, 17245974835, 17218571696, 17190454815, 17161622597, 17132073236, 17101804435, 17070814228, 17039100460, 17006660707,
  16973492762, 16939593973, 16904961982, 16869593874, 16833486922, 16796638197, 16759044634, 16720703067, 16681610170, 16641762445,
  16601156275, 16559787891, 16517653363, 16474748610, 16431069332, 16386611233, 16341369623, 16295339604, 16248516057, 16200893628,
  16152466711, 16103229435, 16053175641, 16002298868, 15950592324, 15898048951, 15844661192, 15790421074, 15735320169, 15679349547,
  15622499729, 15564760626, 15506121469, 15446570761, 15386096084, 15324684032, 15262320054, 15198988253, 15134671144, 15069349284,
  15003000830, 14935600872, 14867119712, 14798162903, 14728738369, 14658832730, 14588427001, 14517529124, 14446136219, 14374338981,
  14301963109, 14229088889, 14155713310, 14081833318, 14007445819, 13932547674, 13857135702, 13781206676, 13704751422, 13627772526,
  13550266621, 13472230289, 13393660064, 13314552425, 13234897611, 13154698194, 13073950492, 12992650780, 12910795250, 12828373580,
  12745388329, 12661835533, 12577711136, 12493011030, 12407731040, 12321866922, 12235414361, 12148362042, 12060712438, 11972461012,
  11883603144, 11794134134, 11704049201, 11613431251, 11522348662, 11430620095, 11338255163, 11245233587, 11151549867, 11057213790,
  10962204268, 10866515507, 10770236625, 10673266428, 10575598736, 10477227273, 10378145602, 10278347167, 10177825290, 10076590269,
  9974617942, 9871901187, 9768432688, 9664222999, 9559246441, 9453495223, 9346980054, 9239673996, 9131626242, 9022789933,
  8913136814, 8802657879, 8691343850, 8579185231, 8466193132, 8352336641, 8237605478, 8121989101, 8005476631, 7888079379,
  7769763330, 7650516629, 7530327087, 7409216446, 7287155556, 7164079034, 7040027428, 6914974266, 6788882432, 6661777787,
  6533600170, 6404385005, 6274057896, 6142640045, 6010102660, 5876424918, 5741590910, 5605576362, 5468355796, 5329910316,
  5190216287, 5049249210, 4906985359, 4763392425, 4618466370, 4472151864, 4324417079, 4175228455, 4024550259, 3872344296,
  3718570787, 3563186176, 3406145038, 3247398034, 3086903718, 2924590226, 2760395759, 2594253289, 2426089295, 2255823087,
  2083366239, 1908620191, 1731479381, 1551812715, 1369479229, 1184316819, 996135901, 804713953, 609779315, 411000208,
  207956167, 0]

private def eVec130 : List Nat :=
[0, 11136908, 22222414, 33256147, 44237740, 55166828, 66043053, 76866061, 87635501, 98351029,
  109012302, 119618985, 130170743, 140667249, 151108179, 161493213, 171822035, 182094334, 192309804, 202468140,
  212569046, 222612225, 232597388, 242524249, 252392525, 262201938, 271952216, 281643087, 291274286, 300845551,
  310356625, 319807254, 329197187, 338526180, 347793991, 357000381, 366145116, 375227966, 384248705, 393207111,
  402102964, 410936050, 419706158, 428413079, 437056612, 445636555, 454152713, 462604892, 470992905, 479316566,
  487575692, 495770107, 503899635, 511964106, 519963352, 527897212, 535765531, 543568161, 551304961, 558975792,
  566580526, 574119038, 581591210, 588996928, 596336086, 603608582, 610814321, 617953211, 625025168, 632030111,
  638967966, 645838663, 652642137, 659378329, 666047184, 672648653, 679182689, 685649253, 692048308, 698379823,
  704643772, 710840132, 716968885, 723030016, 729023517, 734949382, 740807609, 746598202, 752321166, 757976512,
  763564256, 769084414, 774537008, 779922065, 785239613, 790489684, 795672316, 800787547, 805835421, 810815984,
  815729286, 820575378, 825354318, 830066164, 834710979, 839288827, 843799777, 848243900, 852621270, 856931963,
  861176058, 865353639, 869464790, 873509598, 877488154, 881400550, 885246882, 889027246, 892741744, 896390476,
  899973549, 903491068, 906943144, 910329888, 913651412, 916907833, 920099269, 923225839, 926287665, 929284871,
  932217583, 935085928, 937890036, 940630037, 943306065, 945918255, 948466744, 950951668, 953373169, 955731387,
  958026466, 960258550, 962427785, 964534319, 966578301, 968559881, 970479210, 972336443, 974131733, 975865237,
  977537111, 979147514, 980696604, 982184544, 983611494, 984977618, 986283080, 987528044, 988712677, 989837147,
  990901621, 991906269, 992851260, 993736766, 994562959, 995330012, 996038098, 996687391, 997278068, 997810303,
  998284275, 998700160, 999058138, 999358386, 999601084, 999786414, 999914555, 999985690, 1000000000, 999957668,
  999858878, 999703814, 999492659, 999225598, 998903062, 998525477, 998093267, 997606852, 997066649, 996473071,
  995826529, 995127431, 994376181, 993573180, 992718826, 991813514, 990857637, 989851582, 988795737, 987690483,
  986536202, 985333270, 984082062, 982782948, 981436298, 980042477, 978601848, 977114770, 975581602, 974002698,
  972378410, 970709086, 968995073, 967236715, 965434353, 963588326, 961698969, 959766616, 957791597, 955774241,
  953714874, 951613817, 949471393, 947287920, 945063712, 942799084, 940494346, 938149808, 935765774, 933342549,
  930880435, 928379730, 925840732, 923263735, 920649031, 917996910, 915307660, 912581567, 909818914, 907019983,
  904185052, 901314398, 898408297, 895467020, 892490839, 889480021, 886434834, 883355542, 880242407, 877095689,
  873915647, 870702536, 867456613, 864178128, 860867332, 857524475, 854149802, 850743558, 847305986, 843837327,
  840337820, 836807703, 833247211, 829656577, 826036034, 822385811, 818706138, 814997239, 811259341, 807492666,
  803697436, 799873870, 796022186, 792142601, 788235328, 784300582, 780338574, 776349513, 772333607, 768291062,
  764222085, 760126877, 756005641, 751858578, 747685885, 743487759, 739264398, 735015994, 730742740, 726444827,
  722122446, 717775783, 713405027, 709010363, 704591973, 700150041, 695684749, 691196275, 686684797, 682150494,
  677593540, 673014110, 668412377, 663788511, 659142684, 654475064, 649785820, 645075116, 640343119, 635589992,
  630815898, 626020998, 621205452, 616389906, 611574360, 606758814, 601943268, 597127722, 592312176, 587496630,
  582681084, 577865538, 573049992, 568234446, 563418900, 558603354, 553787808, 548972262, 544156716, 539341170,
  534525624, 529710078, 524894532, 520078986, 515263440, 510447894, 505632348, 500816802, 496001256, 491185710,
  486370164, 481554618, 476739072, 471923526, 467107980, 462292434, 457476888, 452661342, 447845796, 443030250,
  438214704, 433399158, 428583612, 423768066, 418952520, 414136974, 409321428, 404505882, 399690336, 394874790,
  390059244, 385243698, 380428152, 375612606, 370797060, 365981514, 361165968, 356350422, 351534876, 346719330,
  341903784, 337088238, 332272692, 327457146, 322641600, 317826054, 313010508, 308194962, 303379416, 298563870,
  293748324, 288932778, 284117232, 279301686, 274486140, 269670594, 264855048, 260039502, 255223956, 250408410,
  245592864, 240777318, 235961772, 231146226, 226330680, 221515134, 216699588, 211884042, 207068496, 202252950,
  197437404, 192621858, 187806312, 182990766, 178175220, 173359674, 168544128, 163728582, 158913036, 154097490,
  149281944, 144466398, 139650852, 134835306, 130019760, 125204214, 120388668, 115573122, 110757576, 105942030,
  101126484, 96310938, 91495392, 86679846, 81864299, 77048752, 72233205, 67417658, 62602111, 57786564,
  52971017, 48155470, 43339923, 38524376, 33708829, 28893282, 24077735, 19262188, 14446641, 9631094,
  4815547, 0]

private def u130 : List Nat :=
[0, 159576596, 318434188, 476572817, 633992523, 790693345, 946675322, 1101938492, 1256482893, 1410308562,
  1563415536, 1715803849, 1867473536, 2018424629, 2168657161, 2318171161, 2466966657, 2615043676, 2762402243, 2909042380,
  3054964107, 3200167441, 3344652398, 3488418990, 3631467226, 3773797113, 3915408652, 4056301843, 4196476681, 4335933157,
  4474671257, 4612690964, 4749992255, 4886575103, 5022439474, 5157585329, 5292012624, 5425721308, 5558711323, 5690982604,
  5822535078, 5953368666, 6083483280, 6212878822, 6341555187, 6469512258, 6596749909, 6723268003, 6849066391, 6974144911,
  7098503389, 7222141636, 7345059449, 7467256607, 7588732871, 7709488021, 7829521856, 7948834191, 8067424857, 8185293702,
  8302440589, 8418865402, 8534568036, 8649548400, 8763806418, 8877342028, 8990155181, 9102245842, 9213613989, 9324259612,
  9434182712, 9543383304, 9651861413, 9759617074, 9866650334, 9972961250, 10078549889, 10183416326, 10287560646, 10390982943,
  10493683320, 10595661885, 10696918757, 10797454060, 10897267926, 10996360493, 11094731906, 11192382316, 11289311878, 11385520753,
  11481009107, 11575777110, 11669824936, 11763152764, 11855760775, 11947649158, 12038818116, 12129267851, 12218998569, 12308010475,
  12396303775, 12483878675, 12570735381, 12656874099, 12742295038, 12826998406, 12910984409, 12994253250, 13076805130, 13158640247,
  13239758795, 13320160966, 13399846948, 13478816923, 13557071069, 13634609560, 13711432564, 13787540243, 13862932753, 13937610244,
  14011572862, 14084820746, 14157354028, 14229172830, 14300277265, 14370667437, 14440343442, 14509305364, 14577553278, 14645087247,
  14711907322, 14778013543, 14843405938, 14908084521, 14972049293, 15035300242, 15097837343, 15159660552, 15220769812, 15281165048,
  15340846169, 15399813066, 15458065612, 15515603662, 15572427049, 15628535587, 15683929069, 15738607266, 15792569927, 15845816776,
  15898347512, 15950161811, 16001259320, 16051639659, 16101302421, 16150247167, 16198473430, 16245980709, 16292768470, 16338836144,
  16384183125, 16428808769, 16472712390, 16515893262, 16558350613, 16600083627, 16641091438, 16681373129, 16720927729, 16759754210,
  16797851482, 16835218392, 16871853717, 16907756162, 16942924352, 16977356827, 17011052037, 17044008330, 17076223945, 17107697001,
  17138425481, 17168407215, 17197639859, 17226120858, 17253852336, 17280836460, 17307075278, 17332570676, 17357324588, 17381338909,
  17404616218, 17427157733, 17448965281, 17470040651, 17490385595, 17510001828, 17528891027, 17547054833, 17564494848, 17581212591,
  17597209591, 17612487338, 17627047284, 17640890844, 17654019395, 17666434228, 17678136644, 17689127905, 17699409235, 17708981820,
  17717846757, 17726005154, 17733458081, 17740206567, 17746251602, 17751594137, 17756235082, 17760175308, 17763415591, 17765956721,
  17767799447, 17768944476, 17769392474, 17769144065, 17768200505, 17766563568, 17764233619, 17761211093, 17757496267, 17753089372,
  17747990714, 17742200434, 17735718627, 17728546074, 17720682770, 17712128663, 17702883653, 17692947592, 17682320282, 17671001475,
  17658991005, 17646288520, 17632893618, 17618805842, 17604024821, 17588549988, 17572380721, 17555516486, 17537956544, 17519700542,
  17500747769, 17481097301, 17460748152, 17439699273, 17417949550, 17395497963, 17372343261, 17348484125, 17323919164, 17298646914,
  17272666010, 17245974836, 17218571697, 17190454816, 17161622598, 17132073237, 17101804436, 17070814229, 17039100461, 17006660708,
  16973492763, 16939593974, 16904961983, 16869593875, 16833486923, 16796638198, 16759044635, 16720703068, 16681610171, 16641762446,
  16601156276, 16559787892, 16517653364, 16474748611, 16431069333, 16386611234, 16341369624, 16295339605, 16248516058, 16200893629,
  16152466712, 16103229436, 16053175642, 16002298869, 15950592325, 15898048952, 15844661193, 15790421075, 15735320170, 15679349548,
  15622499730, 15564760627, 15506121470, 15446570762, 15386096085, 15324684033, 15262320055, 15198988254, 15134671145, 15069349285,
  15003000831, 14935600873, 14867119713, 14798162904, 14728738370, 14658832731, 14588427002, 14517529125, 14446136220, 14374338982,
  14301963110, 14229088890, 14155713311, 14081833319, 14007445820, 13932547675, 13857135703, 13781206677, 13704751423, 13627772527,
  13550266622, 13472230290, 13393660065, 13314552426, 13234897612, 13154698195, 13073950493, 12992650781, 12910795251, 12828373581,
  12745388330, 12661835534, 12577711137, 12493011031, 12407731041, 12321866923, 12235414362, 12148362043, 12060712439, 11972461013,
  11883603145, 11794134135, 11704049202, 11613431252, 11522348663, 11430620096, 11338255164, 11245233588, 11151549868, 11057213791,
  10962204269, 10866515508, 10770236626, 10673266429, 10575598737, 10477227274, 10378145603, 10278347168, 10177825291, 10076590270,
  9974617943, 9871901188, 9768432689, 9664223000, 9559246442, 9453495224, 9346980055, 9239673997, 9131626243, 9022789934,
  8913136815, 8802657880, 8691343851, 8579185232, 8466193133, 8352336642, 8237605479, 8121989102, 8005476632, 7888079380,
  7769763331, 7650516630, 7530327088, 7409216447, 7287155557, 7164079035, 7040027429, 6914974267, 6788882433, 6661777788,
  6533600171, 6404385006, 6274057897, 6142640046, 6010102661, 5876424919, 5741590911, 5605576363, 5468355797, 5329910317,
  5190216288, 5049249211, 4906985360, 4763392426, 4618466371, 4472151865, 4324417080, 4175228456, 4024550260, 3872344297,
  3718570788, 3563186177, 3406145039, 3247398035, 3086903719, 2924590227, 2760395760, 2594253290, 2426089296, 2255823088,
  2083366240, 1908620192, 1731479382, 1551812716, 1369479230, 1184316820, 996135902, 804713954, 609779316, 411000209,
  207956168, 0]

private def c172_m0 : List Nat :=
[0, 132090866, 263592317, 394504471, 524827445, 654561355, 783706315, 912262436, 1040229829, 1167608602,
  1294398861, 1420600712, 1546214264, 1671239624, 1795676895, 1919526177, 2042787566, 2165461154, 2287547031, 2409045281,
  2529955988, 2650279231, 2770015084, 2889163617, 3007724894, 3125698975, 3243085914, 3359885761, 3476098558, 3591724344,
  3706763151, 3821215004, 3935079923, 4048357922, 4161049007, 4273153178, 4384670430, 4495600751, 4605944121, 4715700513,
  4824869891, 4933452211, 5041447421, 5148855460, 5255676259, 5361909739, 5467555811, 5572614378, 5677085332, 5780968555,
  5884263918, 5986971282, 6089090499, 6190621407, 6291563832, 6391917589, 6491682480, 6590858295, 6689444809, 6787441786,
  6884848974, 6981666107, 7077892904, 7173529069, 7268574291, 7363028241, 7456890574, 7550160927, 7642838920, 7734924153,
  7826416208, 7917314646, 8007619009, 8097328817, 8186443567, 8274962733, 8362885765, 8450212088, 8536941101, 8623072175,
  8708604652, 8793537846, 8877871038, 8961603477, 9044734378, 9127262918, 9209188236, 9290509431, 9371225558, 9451335626,
  9530838595, 9609733372, 9688018806, 9765693686, 9842756732, 9919206590, 9995041823, 10070260902, 10144862191, 10218843925,
  10292207471, 10364954178, 10437085378, 10508602385, 10579506853, 10649800585, 10719484824, 10788560796, 10857029684, 10924892678,
  10992150951, 11058805658, 11124857936, 11190308879, 11255159588, 11319411148, 11383064624, 11446121065, 11508581474, 11570446812,
  11631718074, 11692396290, 11752482365, 11811977159, 11870881623, 11929196663, 11986923193, 12044062249, 12100614652, 12156581178,
  12211962612, 12266759779, 12320973426, 12374604283, 12427653061, 12480120453, 12532007132, 12583313784, 12634041074, 12684189620,
  12733760019, 12782752882, 12831168798, 12879008401, 12926272242, 12972960759, 13019074434, 13064613729, 13109579630, 13153972105,
  13197791588, 13241038494, 13283713217, 13325816131, 13367347589, 13408307925, 13448697450, 13488516421, 13527765109, 13566443763,
  13604552612, 13642091862, 13679061697, 13715462245, 13751293647, 13786556021, 13821249465, 13855374052, 13888929795, 13921916723,
  13954334841, 13986184130, 14017464547, 14048176026, 14078318475, 14107891780, 14136895760, 14165330249, 14193195057, 14220489968,
  14247214738, 14273369099, 14298953266, 14323967849, 14348412402, 14372286536, 14395589746, 14418321499, 14440481322, 14462068622,
  14483082775, 14503523679, 14523390645, 14542682951, 14561399843, 14579540535, 14597104205, 14614089999, 14630497128, 14646324665,
  14661571649, 14676237080, 14690320027, 14703819414, 14716734127, 14729063119, 14740805194, 14751959448, 14762524710, 14772499651,
  14781882898, 14790673032, 14798868586, 14806468167, 14813470211, 14819873101, 14825675170, 14830874697, 14835470036, 14839459353,
  14842840755, 14845612291, 14847772146, 14849318346, 14850248549, 14850560661, 14850252448, 14849321472, 14847765459, 14845581799,
  14842768103, 14839321562, 14835239509, 14830519122, 14825157476, 14819151570, 14812498279, 14805194347, 14797236428, 14788621058,
  14779344650, 14769403499, 14758793734, 14747511482, 14735552572, 14722912671, 14709587275, 14695571700, 14680861064, 14665450284,
  14649334052, 14632506825, 14614962807, 14596695992, 14577699991, 14557968092, 14537493231, 14516267957, 14494284391, 14471534185,
  14448008464, 14423697789, 14398592010, 14372680215, 14345950606, 14318390347, 14289985375, 14260720115, 14230577134, 14199536614,
  14167574715, 14135228451, 14102496118, 14069375984, 14035866309, 14002026932, 13967885099, 13933346388, 13898408997, 13863066838,
  13827322335, 13791173629, 13754618839, 13717656066, 13680279001, 13642490096, 13604287391, 13565668903, 13526632631, 13487172030,
  13447280470, 13406964993, 13366232726, 13325063058, 13283449130, 13241407489, 13198931244, 13156022933, 13112704247, 13068939410,
  13024721278, 12980052343, 12934940032, 12889372140, 12843346237, 12796859855, 12749910516, 12702495700, 12654617961, 12606274751,
  12557458316, 12508166000, 12458400391, 12408158800, 12357449148, 12306258052, 12254566526, 12202382508, 12149703115, 12096619039,
  12042955977, 11988794213, 11934130731, 11878962476, 11823286349, 11767099209, 11710397871, 11653179106, 11595433735, 11537164343,
  11478367558, 11419039959, 11359178075, 11298778384, 11237831119, 11176338849, 11114297890, 11051704511, 10988554901, 10924838733,
  10860558563, 10795710423, 10730290252, 10664293938, 10597717302, 10530556095, 10462805997, 10394455689, 10325507639, 10255957304,
  10185800060, 10115031202, 10043645943, 9971727184, 9899343298, 9826312940, 9752645718, 9678321346, 9603334318, 9527694415,
  9451380543, 9374386902, 9296802602, 9218526444, 9139552240, 9059873707, 8979484400, 8898377756, 8816547089, 8734002690,
  8650720388, 8566693052, 8481913358, 8396391852, 8310102845, 8223038537, 8135209627, 8046589166, 7957226338, 7867074273,
  7776104704, 7684308614, 7591676714, 7498199496, 7403888057, 7308711473, 7212659449, 7115721430, 7017886521, 6919166019,
  6819525895, 6718954275, 6617438955, 6515001659, 6411613218, 6307208231, 6201827226, 6095443710, 5988020546, 5879583571,
  5770072600, 5659523033, 5547860449, 5435106020, 5321230927, 5206214315, 5090040243, 4972684403, 4854121282, 4734331944,
  4613292714, 4490979049, 4367367179, 4242424743, 4116147652, 3988480518, 3859391452, 3728846828, 3596810842, 3463245220,
  3328110098, 3191361828, 3052954882, 2912839809, 2770975036, 2627288559, 2481718422, 2334197417, 2184651818, 2033000699,
  1879155359, 1723016911, 1564479404, 1403411267, 1239670937, 1073095544, 903494480, 730643791, 554269669, 374036753,
  189517415, 0]

private def c172_out : List Nat :=
[0, 132090075, 263590740, 394502113, 524824311, 654557450, 783701644, 912257004, 1040223641, 1167601663,
  1294391175, 1420592284, 1546205100, 1671229729, 1795666274, 1919514835, 2042775508, 2165448385, 2287533556, 2409031105,
  2529941116, 2650263668, 2769998835, 2889146687, 3007707289, 3125680700, 3243066974, 3359866161, 3476078304, 3591703441,
  3706741604, 3821192818, 3935057104, 4048334474, 4161024936, 4273128489, 4384645129, 4495574843, 4605917611, 4715673406,
  4824842192, 4933423925, 5041418553, 5148826016, 5255646244, 5361879158, 5467524670, 5572582681, 5677053085, 5780935763,
  5884230586, 5986937416, 6089056104, 6190586488, 6291528395, 6391881639, 6491646022, 6590821334, 6689407351, 6787403836,
  6884810537, 6981627188, 7077853509, 7173489203, 7268533959, 7362987448, 7456849325, 7550119228, 7642796776, 7734881570,
  7826373191, 7917271200, 8007575139, 8097284528, 8186398864, 8274917622, 8362840251, 8450166177, 8536894797, 8623025484,
  8708557579, 8793490396, 8877823217, 8961555290, 9044685830, 9127214014, 9209138982, 9290459832, 9371175619, 9451285352,
  9530787991, 9609682443, 9687967558, 9765642124, 9842704861, 9919154415, 9994989350, 10070208136, 10144809136, 10218790586,
  10292153853, 10364900287, 10437031219, 10508547963, 10579452173, 10649745652, 10719429643, 10788505372, 10856974022, 10924836783,
  10992094828, 11058749311, 11124801370, 11190252098, 11255102597, 11319353952, 11383007228, 11446063473, 11508523691, 11570388842,
  11631659922, 11692337960, 11752423862, 11811918488, 11870822788, 11929137668, 11986864043, 12044002948, 12100555205, 12156521589,
  12211902885, 12266699918, 12320913435, 12374544167, 12427592824, 12480060099, 12531946666, 12583253209, 12633980395, 12684128840,
  12733699143, 12782691913, 12831107741, 12878947259, 12926211019, 12972899460, 13019013062, 13064552288, 13109518124, 13153910538,
  13197729964, 13240976817, 13283651490, 13325754358, 13367285774, 13408246071, 13448635561, 13488454501, 13527703162, 13566381793,
  13604490621, 13642029854, 13678999676, 13715400214, 13751231610, 13786493982, 13821187427, 13855312018, 13888867769, 13921854708,
  13954272840, 13986122146, 14017402584, 14048114087, 14078256564, 14107829900, 14136833914, 14165268441, 14193133290, 14220428245,
  14247153063, 14273307475, 14298891696, 14323906336, 14348350949, 14372225146, 14395528422, 14418260245, 14440420141, 14462007516,
  14483021747, 14503462733, 14523329783, 14542622177, 14561339160, 14579479945, 14597043712, 14614029606, 14630436837, 14646264479,
  14661511570, 14676177112, 14690260172, 14703759675, 14716674507, 14729003621, 14740745820, 14751900201, 14762465593, 14772440667,
  14781824049, 14790614321, 14798810016, 14806409741, 14813411931, 14819814970, 14825617190, 14830816870, 14835412365, 14839401840,
  14842783404, 14845555104, 14847715125, 14849261494, 14850191868, 14850504154, 14850196117, 14849265319, 14847709487, 14845526011,
  14842712501, 14839266149, 14835184286, 14830464092, 14825102641, 14819096933, 14812443842, 14805140113, 14797182399, 14788567236,
  14779291037, 14769350097, 14758740545, 14747458509, 14735499817, 14722860136, 14709534963, 14695519612, 14680809203, 14665398652,
  14649282651, 14632455657, 14614911874, 14596645296, 14577649534, 14557917876, 14537443258, 14516218229, 14494234911, 14471484954,
  14447959485, 14423649063, 14398543540, 14372632002, 14345902653, 14318342656, 14289937947, 14260672952, 14230530238, 14199489987,
  14167528359, 14135182366, 14102450304, 14069330441, 14035821037, 14001981931, 13967840369, 13933301930, 13898364810, 13863022922,
  13827278690, 13791130255, 13754575736, 13717613234, 13680236441, 13642447808, 13604245374, 13565627158, 13526591157, 13487130827,
  13447239538, 13406924332, 13366192336, 13325022939, 13283409282, 13241367912, 13198891938, 13155983899, 13112665484, 13068900918,
  13024683057, 12980014393, 12934902353, 12889334732, 12843309100, 12796822989, 12749873921, 12702459376, 12654581909, 12606238970,
  12557422806, 12508130761, 12458365423, 12408124103, 12357414722, 12306223897, 12254532642, 12202348895, 12149669773, 12096585968,
  12042923177, 11988761684, 11934098473, 11878930489, 11823254633, 11767067764, 11710366697, 11653148203, 11595403103, 11537133982,
  11478337468, 11419010140, 11359148527, 11298749107, 11237802113, 11176310115, 11114269427, 11051676319, 10988526980, 10924811084,
  10860531185, 10795683316, 10730263416, 10664267373, 10597691008, 10530530072, 10462780245, 10394430208, 10325482429, 10255932365,
  10185775392, 10115006805, 10043621817, 9971703329, 9899319714, 9826289627, 9752622676, 9678298575, 9603311818, 9527672186,
  9451358585, 9374365215, 9296781186, 9218505299, 9139531366, 9059853104, 8979464068, 8898357695, 8816527300, 8733983172,
  8650701141, 8566674076, 8481894653, 8396373418, 8310084682, 8223020645, 8135192006, 8046571816, 7957209259, 7867057465,
  7776088167, 7684292348, 7591660719, 7498183772, 7403872604, 7308696291, 7212644538, 7115706790, 7017872153, 6919151922,
  6819512069, 6718940721, 6617425672, 6514988647, 6411600477, 6307195761, 6201815027, 6095431782, 5988008889, 5879572185,
  5770061486, 5659512191, 5547849878, 5435095721, 5321220899, 5206204558, 5090030757, 4972675188, 4854112338, 4734323271,
  4613284312, 4490970919, 4367359320, 4242417155, 4116140335, 3988473472, 3859384677, 3728840324, 3596804609, 3463239258,
  3328104407, 3191356408, 3052949733, 2912834931, 2770970429, 2627284223, 2481714357, 2334193623, 2184648295, 2032997447,
  1879152378, 1723014201, 1564476965, 1403409099, 1239669040, 1073093918, 903493125, 730642707, 554268856, 374036211,
  189517144, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 441 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 311 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 83064648 83708560 1000000 tailC_130_1024 311 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 187607877776 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    187607877776 * 643912 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 441, (runPrimalTours 441 130 1024 60 (gsInitList180 441)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 441) (b := 130) (epsP := 1024) (s_sub_b := 311) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 83064648) (bp := 83708560) (p := 643912) (q := 1000000)
    (D := 1000000000) (A := 187607877776) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 441 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 269) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 441 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 269) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 441 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 441 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 441 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 441 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 441 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 441 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 441 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 441 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 132090072 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 441 W14_D_FIN W14_EPS_172 (runCone 441 w14OuterCone c172_out) = 132090072 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 132090072 D24 (512444 * 512444) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 441 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 441 441 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 441 441 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 441, (gsSchedUQ24_180 441 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 441 w14OuterStages = (runPrimalTours 441 172 W14_EPS_172 21 (runPrimalTours 441 130 W14_EPS_PRE 60 (gsInitList180 441))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 441 w14OuterStages = (runPrimalTours 441 172 44000 21 (runPrimalTours 441 130 1024 60 (gsInitList180 441))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 441 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 441) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 441) (le_refl 441)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 441) (le_refl 441)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 132090072 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 441 W14_D_FIN W14_EPS_172
            (runCone 441 w14OuterCone (gsSchedUQ24_180 441 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 441 W14_D_FIN W14_EPS_172 (runCone 441 w14OuterCone c172_out) := hmono_n
      _ = 132090072 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((132090072 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((512444 * 512444 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
