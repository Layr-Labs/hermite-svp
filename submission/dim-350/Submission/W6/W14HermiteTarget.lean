import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 350` Hermite Multiplier (`gamma = 23367305 / 1000000 = 23.367305`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `105741349` (`gamma_exact = 23.367304 <= 23.367305`).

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
def W14_GAMMA_NUM : Nat := 23367305
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 881534912, 1758018048, 2629449408, 3495828992, 4357156800, 5213432832, 6064657088, 6910829568, 7751950272,
  8588019200, 9419036352, 10245001728, 11065915328, 11881777152, 12692587200, 13498345472, 14299051968, 15094706688, 15885309632,
  16670860800, 17451360192, 18226807808, 18997203648, 19762547712, 20522840000, 21278080512, 22028269248, 22773406208, 23513491392,
  24248524800, 24978506432, 25703436288, 26423314368, 27138140672, 27847915200, 28552637952, 29252308928, 29946928128, 30636495552,
  31321011200, 32000475072, 32674887168, 33344247488, 34008556032, 34667812800, 35322017792, 35971171008, 36615272448, 37254322112,
  37888320000, 38517266112, 39141160448, 39760003008, 40373793792, 40982532800, 41586220032, 42184855488, 42778439168, 43366971072,
  43950451200, 44528879552, 45102256128, 45670580928, 46233853952, 46792075200, 47345244672, 47893362368, 48436428288, 48974442432,
  49507404800, 50035315392, 50558174208, 51075981248, 51588736512, 52096440000, 52599091712, 53096691648, 53589239808, 54076736192,
  54559180800, 55036573632, 55508914688, 55976203968, 56438441472, 56895627200, 57347761152, 57794843328, 58236873728, 58673852352,
  59105779200, 59532654272, 59954477568, 60371249088, 60782968832, 61189636800, 61591252992, 61987817408, 62379330048, 62765790912,
  63147200000, 63523557312, 63894862848, 64261116608, 64622318592, 64978468800, 65329567232, 65675613888, 66016608768, 66352551872,
  66683443200, 67009282752, 67330070528, 67645806528, 67956490752, 68262123200, 68562703872, 68858232768, 69148709888, 69434135232,
  69714508800, 69989830592, 70260100608, 70525318848, 70785485312, 71040600000, 71290662912, 71535674048, 71775633408, 72010540992,
  72240396800, 72465200832, 72684953088, 72899653568, 73109302272, 73313899200, 73513444352, 73707937728, 73897379328, 74081769152,
  74261107200, 74435393472, 74604627968, 74768810688, 74927941632, 75082020800, 75231048192, 75375023808, 75513947648, 75647819712,
  75776640000, 75900408512, 76019125248, 76132790208, 76241403392, 76344964800, 76443474432, 76536932288, 76625338368, 76708692672,
  76786995200, 76860245952, 76928444928, 76991592128, 77049687552, 77102731200, 77150723072, 77193663168, 77231551488, 77264388032,
  77292172800, 77314905792, 77332587008, 77345216448, 77352794112, 77355320000, 77352794112, 77345216448, 77332587008, 77314905792,
  77292172800, 77264388032, 77231551488, 77193663168, 77150723072, 77102731200, 77049687552, 76991592128, 76928444928, 76860245952,
  76786995200, 76708692672, 76625338368, 76536932288, 76443474432, 76344964800, 76241403392, 76132790208, 76019125248, 75900408512,
  75776640000, 75647819712, 75513947648, 75375023808, 75231048192, 75082020800, 74927941632, 74768810688, 74604627968, 74435393472,
  74261107200, 74081769152, 73897379328, 73707937728, 73513444352, 73313899200, 73109302272, 72899653568, 72684953088, 72465200832,
  72240396800, 72010540992, 71775633408, 71535674048, 71290662912, 71040600000, 70785485312, 70525318848, 70260100608, 69989830592,
  69714508800, 69434135232, 69148709888, 68858232768, 68562703872, 68262123200, 67956490752, 67645806528, 67330070528, 67009282752,
  66683443200, 66352551872, 66016608768, 65675613888, 65329567232, 64978468800, 64622318592, 64261116608, 63894862848, 63523557312,
  63147200000, 62765790912, 62379330048, 61987817408, 61591252992, 61189636800, 60782968832, 60371249088, 59954477568, 59532654272,
  59105779200, 58673852352, 58236873728, 57794843328, 57347761152, 56895627200, 56438441472, 55976203968, 55508914688, 55036573632,
  54559180800, 54076736192, 53589239808, 53096691648, 52599091712, 52096440000, 51588736512, 51075981248, 50558174208, 50035315392,
  49507404800, 48974442432, 48436428288, 47893362368, 47345244672, 46792075200, 46233853952, 45670580928, 45102256128, 44528879552,
  43950451200, 43366971072, 42778439168, 42184855488, 41586220032, 40982532800, 40373793792, 39760003008, 39141160448, 38517266112,
  37888320000, 37254322112, 36615272448, 35971171008, 35322017792, 34667812800, 34008556032, 33344247488, 32674887168, 32000475072,
  31321011200, 30636495552, 29946928128, 29252308928, 28552637952, 27847915200, 27138140672, 26423314368, 25703436288, 24978506432,
  24248524800, 23513491392, 22773406208, 22028269248, 21278080512, 20522840000, 19762547712, 18997203648, 18226807808, 17451360192,
  16670860800, 15885309632, 15094706688, 14299051968, 13498345472, 12692587200, 11881777152, 11065915328, 10245001728, 9419036352,
  8588019200, 7751950272, 6910829568, 6064657088, 5213432832, 4357156800, 3495828992, 2629449408, 1758018048, 881534912,
  0]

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
[0, 127121475, 253522952, 379204611, 504166643, 628409249, 751932633, 874737000, 996822555, 1118189504,
  1238838053, 1358768408, 1477980775, 1596475363, 1714252380, 1831312031, 1947654521, 2063280050, 2178188816, 2292381013,
  2405856833, 2518616464, 2630660088, 2741987883, 2852600023, 2962496676, 3071678004, 3180144163, 3287895303, 3394931570,
  3501253103, 3606860034, 3711752484, 3815930568, 3919394389, 4022144043, 4124179614, 4225501177, 4326108795, 4426002519,
  4525182389, 4623648433, 4721400665, 4818439086, 4914763684, 5010374433, 5105271291, 5199454200, 5292923085, 5385677855,
  5477718401, 5569044596, 5659656294, 5749553330, 5838735517, 5927202648, 6014954494, 6101990803, 6188311301, 6273915686,
  6358803634, 6442974792, 6526428780, 6609165191, 6691183586, 6772483498, 6853064426, 6932925836, 7012067159, 7090487789,
  7168187081, 7245164351, 7321418872, 7396949872, 7471756535, 7545837995, 7619193335, 7691821584, 7763721714, 7834892635,
  7905333194, 7975042168, 8044018262, 8112260101, 8179766225, 8246535084, 8312565026, 8377854290, 8442400995, 8506203124,
  8569258507, 8631564800, 8693119448, 8753924575, 8813982348, 8873294815, 8931863862, 8989691423, 9046779393, 9103130351,
  9158745515, 9213626712, 9267775731, 9321194324, 9373884206, 9425847054, 9477084509, 9527598173, 9577389565, 9626460214,
  9674811610, 9722445205, 9769362414, 9815564614, 9861053096, 9905829161, 9949894071, 9993249050, 10035895284, 10077833870,
  10119065916, 10159592491, 10199414625, 10238533309, 10276949493, 10314664087, 10351677962, 10387991894, 10423606673, 10458523048,
  10492741726, 10526263373, 10559088613, 10591218702, 10622655414, 10653399114, 10683450237, 10712809059, 10741475813, 10769450804,
  10796734173, 10823326015, 10849227111, 10874437455, 10898956996, 10922785635, 10945923223, 10968369561, 10990124403, 11011187582,
  11031558746, 11051237493, 11070223366, 11088515994, 11106114810, 11123019192, 11139228606, 11154742313, 11169559960, 11183680836,
  11197104017, 11209828517, 11221853287, 11233177213, 11243799275, 11253718222, 11262932735, 11271441423, 11279242822, 11286335567,
  11292718042, 11298388551, 11303345319, 11307586750, 11311111038, 11313915886, 11315999328, 11317359208, 11317993103, 11317898807,
  11317073667, 11315515324, 11313220865, 11310187562, 11306412486, 11301892572, 11296624654, 11290605406, 11283831329, 11276298808,
  11268004073, 11258943194, 11249112090, 11238506461, 11227122011, 11214954050, 11201997680, 11188247782, 11173699002, 11158345733,
  11142182106, 11125201961, 11107398837, 11088765942, 11069296218, 11048982108, 11027815639, 11005788382, 10982891409, 10959115239,
  10934449785, 10908884277, 10882407218, 10855006190, 10826667787, 10797377458, 10767119306, 10735875845, 10703627634, 10670352829,
  10636026519, 10600619008, 10564735848, 10528384963, 10491552972, 10454220892, 10416396664, 10378077408, 10339353818, 10300051595,
  10260251024, 10219949094, 10179142751, 10137828901, 10096004405, 10053666082, 10010810705, 9967429099, 9923523852, 9879091596,
  9834128913, 9788632337, 9742598347, 9696017182, 9648891413, 9601217360, 9552991297, 9504209416, 9454861395, 9404949793,
  9354470646, 9303419898, 9251793441, 9199587100, 9146796631, 9093417719, 9039439049, 8984863094, 8929685316, 8873901097,
  8817505736, 8760494452, 8702950151, 8644941211, 8586286293, 8526995010, 8467047083, 8406437012, 8345174584, 8283238711,
  8220623599, 8157418365, 8093521817, 8028927774, 7963629960, 7897621938, 7830897152, 7763448924, 7695287552, 7626388874,
  7556745768, 7486350918, 7415214878, 7343311969, 7270634400, 7197192880, 7122960471, 7047986366, 6972223706, 6895644235,
  6818238948, 6739998568, 6660913598, 6580995148, 6500212306, 6418554792, 6336012064, 6252573243, 6168249639, 6083007239,
  5996834187, 5909718294, 5821681302, 5732694060, 5642691186, 5551713229, 5459733715, 5366715530, 5272684534, 5177580566,
  5081439050, 4984185590, 4885841388, 4786377652, 4685773559, 4584013200, 4481072301, 4376925384, 4271553553, 4164933173,
  4057039744, 3947849542, 3837330257, 3725477851, 3612236994, 3497575857, 3381460882, 3263856335, 3144724021, 3024024160,
  2901713198, 2777745709, 2652072354, 2524651686, 2395411843, 2264291025, 2131222204, 1996131859, 1858939300, 1719556101,
  1577883701, 1433816540, 1287223523, 1137963686, 985874925, 830767656, 672419357, 510558368, 344852910, 174882518,
  0]

private def eVec130 : List Nat :=
[0, 15631192, 31145350, 46541980, 61820600, 76980741, 92021953, 106943795, 121745842, 136427682,
  150988919, 165429166, 179748051, 193945217, 208020316, 221973014, 235802991, 249509937, 263093555, 276553560,
  289889677, 303101645, 316189214, 329152142, 341990203, 354703178, 367290860, 379753054, 392089573, 404300241,
  416384894, 428343376, 440175541, 451881253, 463460386, 474912823, 486238456, 497437188, 508508928, 519453595,
  530271119, 540961436, 551524492, 561960239, 572268640, 582449665, 592503291, 602429506, 612228302, 621899681,
  631443651, 640860230, 650149439, 659311311, 668345883, 677253199, 686033311, 694686277, 703212163, 711611040,
  719882985, 728028083, 736046424, 743938104, 751703227, 759341901, 766854239, 774240363, 781500396, 788634472,
  795642726, 802525300, 809282342, 815914003, 822420442, 828801820, 835058306, 841190071, 847197292, 853080152,
  858838835, 864473533, 869984440, 875371757, 880635687, 885776438, 890794221, 895689253, 900461754, 905111947,
  909640060, 914046325, 918330976, 922494949, 926539172, 930464567, 934272047, 937962519, 941536884, 944996035,
  948340858, 951572232, 954691030, 957698119, 960594356, 963380596, 966057684, 968626460, 971087756, 973442401,
  975691213, 977835008, 979874593, 981810770, 983644333, 985376074, 987006773, 988537210, 989968155, 991300374,
  992534626, 993671664, 994712236, 995657085, 996506947, 997262552, 997924625, 998493887, 998971050, 999356823,
  999651910, 999857008, 999972809, 1000000000, 999939263, 999791273, 999556703, 999236218, 998830479, 998340142,
  997765857, 997108271, 996368024, 995545753, 994642087, 993657653, 992593072, 991448962, 990225933, 988924592,
  987545543, 986089383, 984556705, 982948097, 981264144, 979505426, 977672516, 975765987, 973786405, 971734330,
  969610322, 967414933, 965148712, 962812205, 960405952, 957930489, 955386348, 952774059, 950094146, 947347128,
  944533521, 941653839, 938708588, 935698274, 932623398, 929484455, 926281938, 923016337, 919688137, 916297819,
  912845862, 909332738, 905758920, 902124873, 898431061, 894677944, 890865978, 886995616, 883067306, 879081495,
  875038625, 870939135, 866783460, 862572032, 858305281, 853983632, 849607507, 845177325, 840693503, 836156452,
  831566583, 826924301, 822230009, 817484109, 812686996, 807839064, 802940706, 797992307, 792994255, 787946929,
  782850710, 777705974, 772513093, 767272438, 761984377, 756649274, 751267491, 745839387, 740365318, 734845639,
  729280699, 723670848, 718060997, 712451146, 706841295, 701231444, 695621593, 690011742, 684401891, 678792040,
  673182189, 667572338, 661962487, 656352636, 650742785, 645132934, 639523083, 633913232, 628303381, 622693530,
  617083679, 611473828, 605863977, 600254126, 594644275, 589034424, 583424573, 577814722, 572204871, 566595020,
  560985169, 555375318, 549765467, 544155616, 538545765, 532935914, 527326063, 521716212, 516106361, 510496510,
  504886659, 499276808, 493666957, 488057106, 482447255, 476837404, 471227553, 465617702, 460007851, 454398000,
  448788149, 443178298, 437568447, 431958596, 426348745, 420738894, 415129043, 409519192, 403909341, 398299490,
  392689639, 387079788, 381469936, 375860084, 370250232, 364640380, 359030528, 353420676, 347810824, 342200972,
  336591120, 330981268, 325371416, 319761564, 314151712, 308541860, 302932008, 297322156, 291712304, 286102452,
  280492600, 274882748, 269272896, 263663044, 258053192, 252443340, 246833488, 241223636, 235613784, 230003932,
  224394080, 218784228, 213174376, 207564524, 201954672, 196344820, 190734968, 185125116, 179515264, 173905412,
  168295560, 162685708, 157075856, 151466004, 145856152, 140246300, 134636448, 129026596, 123416744, 117806892,
  112197040, 106587188, 100977336, 95367484, 89757632, 84147780, 78537928, 72928076, 67318224, 61708372,
  56098520, 50488668, 44878816, 39268964, 33659112, 28049260, 22439408, 16829556, 11219704, 5609852,
  0]

private def u130 : List Nat :=
[0, 127121476, 253522953, 379204612, 504166644, 628409250, 751932634, 874737001, 996822556, 1118189505,
  1238838054, 1358768409, 1477980776, 1596475364, 1714252381, 1831312032, 1947654522, 2063280051, 2178188817, 2292381014,
  2405856834, 2518616465, 2630660089, 2741987884, 2852600024, 2962496677, 3071678005, 3180144164, 3287895304, 3394931571,
  3501253104, 3606860035, 3711752485, 3815930569, 3919394390, 4022144044, 4124179615, 4225501178, 4326108796, 4426002520,
  4525182390, 4623648434, 4721400666, 4818439087, 4914763685, 5010374434, 5105271292, 5199454201, 5292923086, 5385677856,
  5477718402, 5569044597, 5659656295, 5749553331, 5838735518, 5927202649, 6014954495, 6101990804, 6188311302, 6273915687,
  6358803635, 6442974793, 6526428781, 6609165192, 6691183587, 6772483499, 6853064427, 6932925837, 7012067160, 7090487790,
  7168187082, 7245164352, 7321418873, 7396949873, 7471756536, 7545837996, 7619193336, 7691821585, 7763721715, 7834892636,
  7905333195, 7975042169, 8044018263, 8112260102, 8179766226, 8246535085, 8312565027, 8377854291, 8442400996, 8506203125,
  8569258508, 8631564801, 8693119449, 8753924576, 8813982349, 8873294816, 8931863863, 8989691424, 9046779394, 9103130352,
  9158745516, 9213626713, 9267775732, 9321194325, 9373884207, 9425847055, 9477084510, 9527598174, 9577389566, 9626460215,
  9674811611, 9722445206, 9769362415, 9815564615, 9861053097, 9905829162, 9949894072, 9993249051, 10035895285, 10077833871,
  10119065917, 10159592492, 10199414626, 10238533310, 10276949494, 10314664088, 10351677963, 10387991895, 10423606674, 10458523049,
  10492741727, 10526263374, 10559088614, 10591218703, 10622655415, 10653399115, 10683450238, 10712809060, 10741475814, 10769450805,
  10796734174, 10823326016, 10849227112, 10874437456, 10898956997, 10922785636, 10945923224, 10968369562, 10990124404, 11011187583,
  11031558747, 11051237494, 11070223367, 11088515995, 11106114811, 11123019193, 11139228607, 11154742314, 11169559961, 11183680837,
  11197104018, 11209828518, 11221853288, 11233177214, 11243799276, 11253718223, 11262932736, 11271441424, 11279242823, 11286335568,
  11292718043, 11298388552, 11303345320, 11307586751, 11311111039, 11313915887, 11315999329, 11317359209, 11317993104, 11317898808,
  11317073668, 11315515325, 11313220866, 11310187563, 11306412487, 11301892573, 11296624655, 11290605407, 11283831330, 11276298809,
  11268004074, 11258943195, 11249112091, 11238506462, 11227122012, 11214954051, 11201997681, 11188247783, 11173699003, 11158345734,
  11142182107, 11125201962, 11107398838, 11088765943, 11069296219, 11048982109, 11027815640, 11005788383, 10982891410, 10959115240,
  10934449786, 10908884278, 10882407219, 10855006191, 10826667788, 10797377459, 10767119307, 10735875846, 10703627635, 10670352830,
  10636026520, 10600619009, 10564735849, 10528384964, 10491552973, 10454220893, 10416396665, 10378077409, 10339353819, 10300051596,
  10260251025, 10219949095, 10179142752, 10137828902, 10096004406, 10053666083, 10010810706, 9967429100, 9923523853, 9879091597,
  9834128914, 9788632338, 9742598348, 9696017183, 9648891414, 9601217361, 9552991298, 9504209417, 9454861396, 9404949794,
  9354470647, 9303419899, 9251793442, 9199587101, 9146796632, 9093417720, 9039439050, 8984863095, 8929685317, 8873901098,
  8817505737, 8760494453, 8702950152, 8644941212, 8586286294, 8526995011, 8467047084, 8406437013, 8345174585, 8283238712,
  8220623600, 8157418366, 8093521818, 8028927775, 7963629961, 7897621939, 7830897153, 7763448925, 7695287553, 7626388875,
  7556745769, 7486350919, 7415214879, 7343311970, 7270634401, 7197192881, 7122960472, 7047986367, 6972223707, 6895644236,
  6818238949, 6739998569, 6660913599, 6580995149, 6500212307, 6418554793, 6336012065, 6252573244, 6168249640, 6083007240,
  5996834188, 5909718295, 5821681303, 5732694061, 5642691187, 5551713230, 5459733716, 5366715531, 5272684535, 5177580567,
  5081439051, 4984185591, 4885841389, 4786377653, 4685773560, 4584013201, 4481072302, 4376925385, 4271553554, 4164933174,
  4057039745, 3947849543, 3837330258, 3725477852, 3612236995, 3497575858, 3381460883, 3263856336, 3144724022, 3024024161,
  2901713199, 2777745710, 2652072355, 2524651687, 2395411844, 2264291026, 2131222205, 1996131860, 1858939301, 1719556102,
  1577883702, 1433816541, 1287223524, 1137963687, 985874926, 830767657, 672419358, 510558369, 344852911, 174882519,
  0]

private def c172_out : List Nat :=
[0, 105741352, 210872154, 315391128, 419296919, 522588090, 625263112, 727320349, 828758036, 929577540,
  1029780211, 1129367380, 1228340361, 1326700808, 1424450524, 1521590752, 1618122717, 1714047603, 1809366600, 1904080881,
  1998191601, 2091699896, 2184606861, 2276913597, 2368621188, 2459730700, 2550243181, 2640159636, 2729481024, 2818208340,
  2906342615, 2993884753, 3080835615, 3167196151, 3252967267, 3338149878, 3422745019, 3506753512, 3590176132, 3673013665,
  3755266934, 3836936688, 3918023656, 3998528549, 4078452060, 4157794863, 4236557642, 4314741064, 4392345745, 4469372284,
  4545821290, 4621693354, 4696989108, 4771709104, 4845853781, 4919423619, 4992419081, 5064841153, 5136689803, 5207965465,
  5278668554, 5348799463, 5418358567, 5487346219, 5555762752, 5623608478, 5690883654, 5757588550, 5823723416, 5889288480,
  5954283949, 6018710007, 6082566781, 6145854412, 6208573020, 6270722700, 6332303527, 6393315514, 6453758689, 6513633057,
  6572938599, 6631675273, 6689843012, 6747441725, 6804471297, 6860931547, 6916822310, 6972143395, 7026894585, 7081075639,
  7134686287, 7187726743, 7240197619, 7292098467, 7343428899, 7394188411, 7444376469, 7493992600, 7543036211, 7591506678,
  7639403899, 7686727185, 7733475814, 7779649032, 7825246053, 7870266055, 7914708184, 7958571650, 8001855527, 8044558854,
  8086680631, 8128219927, 8169175666, 8209546733, 8249332082, 8288530517, 8327141134, 8365162761, 8402594070, 8439433688,
  8475680195, 8511332125, 8546388085, 8580846510, 8614705784, 8647964240, 8680620156, 8712671886, 8744117597, 8774955396,
  8805183331, 8834799587, 8863802191, 8892188801, 8919957323, 8947105522, 8973630960, 8999531364, 9024804123, 9049446848,
  9073456731, 9096831104, 9119567146, 9141661931, 9163112458, 9183915602, 9204068108, 9223566629, 9242407701, 9260587737,
  9278103032, 9294949716, 9311123916, 9326621460, 9341438015, 9355569077, 9369009962, 9381755789, 9393801473, 9405141707,
  9415770949, 9425683401, 9434873058, 9443333531, 9451058108, 9458039726, 9464270933, 9469743850, 9474450129, 9478380895,
  9481526709, 9483877421, 9485422119, 9486149005, 9486045243, 9485096769, 9483288010, 9480601532, 9477017517, 9472512124,
  9467622367, 9462346540, 9456682912, 9450629743, 9444246872, 9437561545, 9430479341, 9422998457, 9415112804, 9406824807,
  9398132607, 9389034324, 9379528057, 9369607499, 9359275101, 9348528902, 9337366921, 9325787156, 9313783061, 9301348007,
  9288489036, 9275213275, 9261500113, 9247342691, 9232757556, 9217737817, 9202286013, 9186423834, 9170115503, 9153353877,
  9136141448, 9118485643, 9100374257, 9081804861, 9062774985, 9043282152, 9023323842, 9002902610, 8982015906, 8960655977,
  8938820167, 8916511064, 8893725980, 8870472834, 8846738245, 8822503225, 8797775714, 8772552827, 8746925258, 8720718703,
  8694013445, 8666806469, 8639094720, 8610875099, 8582144465, 8552899633, 8523137374, 8492848510, 8462035624, 8430695345,
  8398824252, 8366418875, 8333475690, 8299984932, 8265949169, 8231364716, 8196227844, 8160534740, 8124275079, 8087451416,
  8050059782, 8012096118, 7973556311, 7934436181, 7894731480, 7854437888, 7813544086, 7772052542, 7729958713, 7687257975,
  7643945623, 7600016870, 7555554618, 7510627238, 7465053387, 7418842671, 7371974805, 7324444284, 7276260888, 7227403523,
  7177866389, 7127738596, 7076918944, 7025401246, 6973179219, 6920246418, 6866596280, 6812222120, 6757134227, 6701308431,
  6644737602, 6587414415, 6529349415, 6470516914, 6410909112, 6350536708, 6289372754, 6227466432, 6164770873, 6101257810,
  6036918227, 5971742834, 5905722122, 5838867189, 5771147111, 5702551593, 5633070080, 5562691678, 5491427683, 5419244065,
  5346128952, 5272070138, 5197089348, 5121157414, 5044208933, 4966284435, 4887357425, 4807390767, 4726410298, 4644355834,
  4561262774, 4477056696, 4391758774, 4305340187, 4217780082, 4129062517, 4039163184, 3948056569, 3855723738, 3762141015,
  3667283857, 3571128493, 3473642564, 3374821979, 3274611352, 3172978792, 3069890675, 2965311195, 2859202080, 2751523465,
  2642231702, 2531281262, 2418622695, 2304214428, 2187984457, 2069870826, 1949806327, 1827717234, 1703522621, 1577133787,
  1448451846, 1317370846, 1183759215, 1047475392, 908356506, 766211948, 620817766, 471900150, 319123740, 162060908,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 350 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 220 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 63463743 63955710 1000000 tailC_130_1024 220 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 125966316759 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    125966316759 * 491967 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 350, (runPrimalTours 350 130 1024 40 (gsInitList180 350)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 350) (b := 130) (epsP := 1024) (s_sub_b := 220) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 63463743) (bp := 63955710) (p := 491967) (q := 1000000)
    (D := 1000000000) (A := 125966316759) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 350 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 178) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 350 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 350 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 105741349 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 350 W14_D_FIN W14_EPS_172 (runCone 350 w14OuterCone c172_out) = 105741349 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 105741349 D24 (23367305 * 23367305) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 350 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 350 350 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 350 350 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 350, (gsSchedUQ24_180 350 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 350 w14OuterStages = (runPrimalTours 350 172 W14_EPS_172 13 (runPrimalTours 350 130 W14_EPS_PRE 40 (gsInitList180 350))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 350 w14OuterStages = (runPrimalTours 350 172 44000 13 (runPrimalTours 350 130 1024 40 (gsInitList180 350))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 350 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 350) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 350) (le_refl 350)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 350) (le_refl 350)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 105741349 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 350 W14_D_FIN W14_EPS_172
            (runCone 350 w14OuterCone (gsSchedUQ24_180 350 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 350 W14_D_FIN W14_EPS_172 (runCone 350 w14OuterCone c172_out) := hmono_n
      _ = 105741349 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((105741349 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((23367305 * 23367305 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
