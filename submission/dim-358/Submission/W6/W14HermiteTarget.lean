import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 358` Hermite Multiplier (`gamma = 25115955 / 1000000 = 25.115955`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `108162815` (`gamma_exact = 25.115950 <= 25.115955`).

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
def W14_GAMMA_NUM : Nat := 25115955
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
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
[0, 901742016, 1798432256, 2690070720, 3576657408, 4458192320, 5334675456, 6206106816, 7072486400, 7933814208,
  8790090240, 9641314496, 10487486976, 11328607680, 12164676608, 12995693760, 13821659136, 14642572736, 15458434560, 16269244608,
  17075002880, 17875709376, 18671364096, 19461967040, 20247518208, 21028017600, 21803465216, 22573861056, 23339205120, 24099497408,
  24854737920, 25604926656, 26350063616, 27090148800, 27825182208, 28555163840, 29280093696, 29999971776, 30714798080, 31424572608,
  32129295360, 32828966336, 33523585536, 34213152960, 34897668608, 35577132480, 36251544576, 36920904896, 37585213440, 38244470208,
  38898675200, 39547828416, 40191929856, 40830979520, 41464977408, 42093923520, 42717817856, 43336660416, 43950451200, 44559190208,
  45162877440, 45761512896, 46355096576, 46943628480, 47527108608, 48105536960, 48678913536, 49247238336, 49810511360, 50368732608,
  50921902080, 51470019776, 52013085696, 52551099840, 53084062208, 53611972800, 54134831616, 54652638656, 55165393920, 55673097408,
  56175749120, 56673349056, 57165897216, 57653393600, 58135838208, 58613231040, 59085572096, 59552861376, 60015098880, 60472284608,
  60924418560, 61371500736, 61813531136, 62250509760, 62682436608, 63109311680, 63531134976, 63947906496, 64359626240, 64766294208,
  65167910400, 65564474816, 65955987456, 66342448320, 66723857408, 67100214720, 67471520256, 67837774016, 68198976000, 68555126208,
  68906224640, 69252271296, 69593266176, 69929209280, 70260100608, 70585940160, 70906727936, 71222463936, 71533148160, 71838780608,
  72139361280, 72434890176, 72725367296, 73010792640, 73291166208, 73566488000, 73836758016, 74101976256, 74362142720, 74617257408,
  74867320320, 75112331456, 75352290816, 75587198400, 75817054208, 76041858240, 76261610496, 76476310976, 76685959680, 76890556608,
  77090101760, 77284595136, 77474036736, 77658426560, 77837764608, 78012050880, 78181285376, 78345468096, 78504599040, 78658678208,
  78807705600, 78951681216, 79090605056, 79224477120, 79353297408, 79477065920, 79595782656, 79709447616, 79818060800, 79921622208,
  80020131840, 80113589696, 80201995776, 80285350080, 80363652608, 80436903360, 80505102336, 80568249536, 80626344960, 80679388608,
  80727380480, 80770320576, 80808208896, 80841045440, 80868830208, 80891563200, 80909244416, 80921873856, 80929451520, 80931977408,
  80929451520, 80921873856, 80909244416, 80891563200, 80868830208, 80841045440, 80808208896, 80770320576, 80727380480, 80679388608,
  80626344960, 80568249536, 80505102336, 80436903360, 80363652608, 80285350080, 80201995776, 80113589696, 80020131840, 79921622208,
  79818060800, 79709447616, 79595782656, 79477065920, 79353297408, 79224477120, 79090605056, 78951681216, 78807705600, 78658678208,
  78504599040, 78345468096, 78181285376, 78012050880, 77837764608, 77658426560, 77474036736, 77284595136, 77090101760, 76890556608,
  76685959680, 76476310976, 76261610496, 76041858240, 75817054208, 75587198400, 75352290816, 75112331456, 74867320320, 74617257408,
  74362142720, 74101976256, 73836758016, 73566488000, 73291166208, 73010792640, 72725367296, 72434890176, 72139361280, 71838780608,
  71533148160, 71222463936, 70906727936, 70585940160, 70260100608, 69929209280, 69593266176, 69252271296, 68906224640, 68555126208,
  68198976000, 67837774016, 67471520256, 67100214720, 66723857408, 66342448320, 65955987456, 65564474816, 65167910400, 64766294208,
  64359626240, 63947906496, 63531134976, 63109311680, 62682436608, 62250509760, 61813531136, 61371500736, 60924418560, 60472284608,
  60015098880, 59552861376, 59085572096, 58613231040, 58135838208, 57653393600, 57165897216, 56673349056, 56175749120, 55673097408,
  55165393920, 54652638656, 54134831616, 53611972800, 53084062208, 52551099840, 52013085696, 51470019776, 50921902080, 50368732608,
  49810511360, 49247238336, 48678913536, 48105536960, 47527108608, 46943628480, 46355096576, 45761512896, 45162877440, 44559190208,
  43950451200, 43336660416, 42717817856, 42093923520, 41464977408, 40830979520, 40191929856, 39547828416, 38898675200, 38244470208,
  37585213440, 36920904896, 36251544576, 35577132480, 34897668608, 34213152960, 33523585536, 32828966336, 32129295360, 31424572608,
  30714798080, 29999971776, 29280093696, 28555163840, 27825182208, 27090148800, 26350063616, 25604926656, 24854737920, 24099497408,
  23339205120, 22573861056, 21803465216, 21028017600, 20247518208, 19461967040, 18671364096, 17875709376, 17075002880, 16269244608,
  15458434560, 14642572736, 13821659136, 12995693760, 12164676608, 11328607680, 10487486976, 9641314496, 8790090240, 7933814208,
  7072486400, 6206106816, 5334675456, 4458192320, 3576657408, 2690070720, 1798432256, 901742016, 0]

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
[0, 129974352, 259227405, 387759304, 515570200, 642660248, 769029609, 894678449, 1019606938, 1143815251,
  1267303565, 1390072062, 1512120931, 1633450375, 1754060596, 1873951800, 1993124192, 2111577978, 2229313364, 2346330557,
  2462629761, 2578211186, 2693075040, 2807221529, 2920650856, 3033363222, 3145358825, 3256637860, 3367200518, 3477046986,
  3586177447, 3694592079, 3802291056, 3909274546, 4015542711, 4121095707, 4225933684, 4330056788, 4433465159, 4536158927,
  4638138215, 4739403136, 4839953794, 4939790285, 5038912693, 5137321093, 5235015548, 5331996109, 5428262816, 5523815697,
  5618654767, 5712780025, 5806191460, 5898889047, 5990872742, 6082142488, 6172698211, 6262539818, 6351667202, 6440080234,
  6527778770, 6614762643, 6701031667, 6786585635, 6871424318, 6955547465, 7038954800, 7121646023, 7203620808, 7284878803,
  7365419629, 7445242877, 7524348109, 7602734858, 7680402623, 7757350871, 7833579032, 7909086499, 7983872629, 8057936736,
  8131278094, 8203895932, 8275789432, 8346957729, 8417399906, 8487114992, 8556101959, 8624359718, 8691887114, 8758682926,
  8824745857, 8890074533, 8954667495, 9018523191, 9081639970, 9144016072, 9205649614, 9266538580, 9326680800, 9386073930,
  9444715416, 9502607380, 9559751990, 9616151294, 9671807179, 9726721577, 9780896384, 9834334179, 9887036180, 9939004214,
  9990240070, 10040745500, 10090522219, 10139571905, 10187896197, 10235496698, 10282374928, 10328532414, 10373970647, 10418691080,
  10462695127, 10505984164, 10548559483, 10590422385, 10631574132, 10672015949, 10711749021, 10750774444, 10789093327, 10826706740,
  10863615712, 10899821233, 10935324254, 10970125685, 11004226397, 11037627166, 11070328782, 11102331994, 11133637509, 11164245993,
  11194158070, 11223374997, 11251898547, 11279729084, 11306867044, 11333312704, 11359066295, 11384128123, 11408498329, 11432177009,
  11455164942, 11477462124, 11499068503, 11519983979, 11540208404, 11559741580, 11578583259, 11596733275, 11614191277, 11630956861,
  11647029571, 11662409036, 11677094689, 11691085908, 11704382159, 11716982704, 11728887188, 11740094901, 11750604919, 11760416256,
  11769527864, 11777938627, 11785647526, 11792653310, 11798954660, 11804550185, 11809438422, 11813618005, 11817087317, 11819844664,
  11821888269, 11823216538, 11823827663, 11823719348, 11822889627, 11821336345, 11819057078, 11816049619, 11812311317, 11807839812,
  11802632190, 11796685724, 11789997486, 11782564409, 11774383329, 11765450918, 11755763679, 11745317996, 11734110098, 11722136056,
  11709391789, 11695872997, 11681575384, 11666494260, 11650624727, 11633961667, 11616499725, 11598233294, 11579156504, 11559263196,
  11538546909, 11517000851, 11494617964, 11471390691, 11447311059, 11422370640, 11396560505, 11369871173, 11342292556, 11313813886,
  11284423664, 11254109474, 11222857908, 11190654416, 11157483102, 11123326479, 11088165106, 11051977138, 11014737666, 10976416992,
  10937620670, 10898356622, 10858611469, 10818366226, 10777628836, 10736396417, 10694759665, 10652544279, 10609830545, 10566615452,
  10522895947, 10478668934, 10433931276, 10388679790, 10342911250, 10296616482, 10249798073, 10202452654, 10154576809, 10106167070,
  10057219917, 10007725589, 9957686658, 9907099442, 9855960216, 9804265172, 9752003988, 9699179223, 9645786913, 9591823002,
  9537283382, 9482163878, 9426460247, 9370168172, 9313276339, 9255787222, 9197696282, 9138998900, 9079690376, 9019765929,
  8959308465, 8898386362, 8836818281, 8774613836, 8711752746, 8648229512, 8584053921, 8519204885, 8453676611, 8387558215,
  8320748505, 8253241300, 8185030324, 8116109139, 8046471190, 7976109799, 7905035264, 7833223423, 7760667154, 7687359141,
  7613309938, 7538493866, 7462903135, 7386548453, 7309402882, 7231515614, 7152839791, 7073347158, 6993028709, 6911875166,
  6829877033, 6747045420, 6663349416, 6578778739, 6493322849, 6406970865, 6319734099, 6231578536, 6142492321, 6052463265,
  5961513110, 5869612706, 5776696670, 5682805550, 5587912874, 5491981527, 5395037368, 5297020237, 5197965558, 5097798936,
  4996541571, 4894164672, 4790647417, 4685973895, 4580119833, 4473059754, 4364774760, 4255241217, 4144434626, 4032331262,
  3918898814, 3804133246, 3687979227, 3570404928, 3451376790, 3330859080, 3208813603, 3085200580, 2959976455, 2833095803,
  2704509285, 2574175455, 2442022449, 2307988468, 2172006485, 2034002977, 1893897255, 1751600893, 1607015331, 1460035007,
  1310528827, 1158355827, 1003353903, 845333471, 684072009, 519297857, 350679236, 177795681, 0]

private def eVec130 : List Nat :=
[0, 15109536, 30110801, 45003299, 59786550, 74460084, 89023449, 103476203, 117817920, 132048185,
  146166597, 160172768, 174066323, 187846897, 201514139, 215067711, 228507285, 241832547, 255043192, 268138927,
  281119473, 293984558, 306733925, 319367325, 331884520, 344285283, 356569399, 368736660, 380786870, 392719843,
  404535403, 416233382, 427813623, 439275978, 450620308, 461846484, 472954385, 483943900, 494814924, 505567363,
  516201132, 526716153, 537112356, 547389680, 557548071, 567587484, 577507881, 587309232, 596991514, 606554712,
  615998817, 625323829, 634529755, 643616607, 652584404, 661433175, 670162953, 678773776, 687265692, 695638753,
  703893019, 712028553, 720045428, 727943720, 735723512, 743384892, 750927955, 758352800, 765659533, 772848264,
  779919109, 786872190, 793707632, 800425566, 807026130, 813509463, 819875712, 826125026, 832257563, 838273479,
  844172941, 849956117, 855623178, 861174303, 866609672, 871929470, 877133887, 882223117, 887197355, 892056802,
  896801664, 901432148, 905948466, 910350833, 914639468, 918814594, 922876434, 926825218, 930661179, 934384550,
  937995569, 941495101, 944884004, 948163129, 951333319, 954395413, 957350243, 960198633, 962941403, 965579364,
  968113323, 970544080, 972872429, 975099158, 977225048, 979250875, 981177408, 983005412, 984735645, 986368858,
  987905798, 989347205, 990693814, 991946355, 993105551, 994172120, 995146774, 996030221, 996823163, 997526295,
  998140308, 998665888, 999103715, 999454464, 999718804, 999897402, 999990916, 1000000000, 999925304, 999767473,
  999527146, 999204958, 998801538, 998317511, 997753498, 997110113, 996387967, 995587666, 994709811, 993754999,
  992723822, 991616867, 990434716, 989177949, 987847140, 986442858, 984965667, 983416130, 981794802, 980102236,
  978338980, 976505577, 974602567, 972630486, 970589864, 968481230, 966305106, 964062011, 961752461, 959376966,
  956936035, 954430170, 951859870, 949225633, 946527948, 943767305, 940944188, 938059077, 935112449, 932104778,
  929036532, 925908178, 922720179, 919472992, 916167074, 912802876, 909380847, 905901430, 902365069, 898772200,
  895123258, 891418676, 887658880, 883844296, 879975344, 876052444, 872076010, 868046453, 863964184, 859829606,
  855643123, 851405133, 847116034, 842776217, 838386074, 833945991, 829456352, 824917539, 820329930, 815693900,
  811009822, 806278065, 801498997, 796672980, 791800377, 786881545, 781916840, 776906616, 771851221, 766751004,
  761606310, 756417480, 751184854, 745908769, 740589560, 735227557, 729823091, 724376487, 718888070, 713358162,
  707828254, 702298346, 696768438, 691238530, 685708622, 680178714, 674648806, 669118898, 663588990, 658059082,
  652529174, 646999266, 641469358, 635939450, 630409542, 624879634, 619349726, 613819818, 608289910, 602760002,
  597230094, 591700186, 586170278, 580640370, 575110462, 569580554, 564050646, 558520738, 552990830, 547460922,
  541931014, 536401106, 530871198, 525341290, 519811382, 514281474, 508751566, 503221658, 497691750, 492161842,
  486631934, 481102026, 475572118, 470042210, 464512302, 458982394, 453452486, 447922578, 442392670, 436862762,
  431332854, 425802946, 420273038, 414743130, 409213222, 403683314, 398153406, 392623498, 387093590, 381563682,
  376033774, 370503866, 364973958, 359444050, 353914142, 348384234, 342854326, 337324418, 331794510, 326264602,
  320734694, 315204786, 309674878, 304144970, 298615062, 293085154, 287555246, 282025338, 276495430, 270965522,
  265435614, 259905706, 254375798, 248845890, 243315982, 237786074, 232256166, 226726258, 221196350, 215666442,
  210136534, 204606626, 199076718, 193546810, 188016902, 182486994, 176957086, 171427178, 165897270, 160367361,
  154837452, 149307543, 143777634, 138247725, 132717816, 127187907, 121657998, 116128089, 110598180, 105068271,
  99538362, 94008453, 88478544, 82948635, 77418726, 71888817, 66358908, 60828999, 55299090, 49769181,
  44239272, 38709363, 33179454, 27649545, 22119636, 16589727, 11059818, 5529909, 0]

private def u130 : List Nat :=
[0, 129974353, 259227406, 387759305, 515570201, 642660249, 769029610, 894678450, 1019606939, 1143815252,
  1267303566, 1390072063, 1512120932, 1633450376, 1754060597, 1873951801, 1993124193, 2111577979, 2229313365, 2346330558,
  2462629762, 2578211187, 2693075041, 2807221530, 2920650857, 3033363223, 3145358826, 3256637861, 3367200519, 3477046987,
  3586177448, 3694592080, 3802291057, 3909274547, 4015542712, 4121095708, 4225933685, 4330056789, 4433465160, 4536158928,
  4638138216, 4739403137, 4839953795, 4939790286, 5038912694, 5137321094, 5235015549, 5331996110, 5428262817, 5523815698,
  5618654768, 5712780026, 5806191461, 5898889048, 5990872743, 6082142489, 6172698212, 6262539819, 6351667203, 6440080235,
  6527778771, 6614762644, 6701031668, 6786585636, 6871424319, 6955547466, 7038954801, 7121646024, 7203620809, 7284878804,
  7365419630, 7445242878, 7524348110, 7602734859, 7680402624, 7757350872, 7833579033, 7909086500, 7983872630, 8057936737,
  8131278095, 8203895933, 8275789433, 8346957730, 8417399907, 8487114993, 8556101960, 8624359719, 8691887115, 8758682927,
  8824745858, 8890074534, 8954667496, 9018523192, 9081639971, 9144016073, 9205649615, 9266538581, 9326680801, 9386073931,
  9444715417, 9502607381, 9559751991, 9616151295, 9671807180, 9726721578, 9780896385, 9834334180, 9887036181, 9939004215,
  9990240071, 10040745501, 10090522220, 10139571906, 10187896198, 10235496699, 10282374929, 10328532415, 10373970648, 10418691081,
  10462695128, 10505984165, 10548559484, 10590422386, 10631574133, 10672015950, 10711749022, 10750774445, 10789093328, 10826706741,
  10863615713, 10899821234, 10935324255, 10970125686, 11004226398, 11037627167, 11070328783, 11102331995, 11133637510, 11164245994,
  11194158071, 11223374998, 11251898548, 11279729085, 11306867045, 11333312705, 11359066296, 11384128124, 11408498330, 11432177010,
  11455164943, 11477462125, 11499068504, 11519983980, 11540208405, 11559741581, 11578583260, 11596733276, 11614191278, 11630956862,
  11647029572, 11662409037, 11677094690, 11691085909, 11704382160, 11716982705, 11728887189, 11740094902, 11750604920, 11760416257,
  11769527865, 11777938628, 11785647527, 11792653311, 11798954661, 11804550186, 11809438423, 11813618006, 11817087318, 11819844665,
  11821888270, 11823216539, 11823827664, 11823719349, 11822889628, 11821336346, 11819057079, 11816049620, 11812311318, 11807839813,
  11802632191, 11796685725, 11789997487, 11782564410, 11774383330, 11765450919, 11755763680, 11745317997, 11734110099, 11722136057,
  11709391790, 11695872998, 11681575385, 11666494261, 11650624728, 11633961668, 11616499726, 11598233295, 11579156505, 11559263197,
  11538546910, 11517000852, 11494617965, 11471390692, 11447311060, 11422370641, 11396560506, 11369871174, 11342292557, 11313813887,
  11284423665, 11254109475, 11222857909, 11190654417, 11157483103, 11123326480, 11088165107, 11051977139, 11014737667, 10976416993,
  10937620671, 10898356623, 10858611470, 10818366227, 10777628837, 10736396418, 10694759666, 10652544280, 10609830546, 10566615453,
  10522895948, 10478668935, 10433931277, 10388679791, 10342911251, 10296616483, 10249798074, 10202452655, 10154576810, 10106167071,
  10057219918, 10007725590, 9957686659, 9907099443, 9855960217, 9804265173, 9752003989, 9699179224, 9645786914, 9591823003,
  9537283383, 9482163879, 9426460248, 9370168173, 9313276340, 9255787223, 9197696283, 9138998901, 9079690377, 9019765930,
  8959308466, 8898386363, 8836818282, 8774613837, 8711752747, 8648229513, 8584053922, 8519204886, 8453676612, 8387558216,
  8320748506, 8253241301, 8185030325, 8116109140, 8046471191, 7976109800, 7905035265, 7833223424, 7760667155, 7687359142,
  7613309939, 7538493867, 7462903136, 7386548454, 7309402883, 7231515615, 7152839792, 7073347159, 6993028710, 6911875167,
  6829877034, 6747045421, 6663349417, 6578778740, 6493322850, 6406970866, 6319734100, 6231578537, 6142492322, 6052463266,
  5961513111, 5869612707, 5776696671, 5682805551, 5587912875, 5491981528, 5395037369, 5297020238, 5197965559, 5097798937,
  4996541572, 4894164673, 4790647418, 4685973896, 4580119834, 4473059755, 4364774761, 4255241218, 4144434627, 4032331263,
  3918898815, 3804133247, 3687979228, 3570404929, 3451376791, 3330859081, 3208813604, 3085200581, 2959976456, 2833095804,
  2704509286, 2574175456, 2442022450, 2307988469, 2172006486, 2034002978, 1893897256, 1751600894, 1607015332, 1460035008,
  1310528828, 1158355828, 1003353904, 845333472, 684072010, 519297858, 350679237, 177795682, 0]

private def c172_out : List Nat :=
[0, 108162817, 215723278, 322680523, 429033650, 534781714, 639923724, 744458640, 848385369, 951702761,
  1054409604, 1156504618, 1257986449, 1358853661, 1459104724, 1558738002, 1657751730, 1756147275, 1853925986, 1951089196,
  2047638218, 2143574706, 2238900462, 2333616730, 2427724736, 2521225663, 2614120701, 2706411023, 2798097783, 2889182119,
  2979665125, 3069547902, 3158831534, 3247517087, 3335605609, 3423098105, 3509995534, 3596298891, 3682009207, 3767127386,
  3851654289, 3935590866, 4018938023, 4101696675, 4183867857, 4265452391, 4346451052, 4426864626, 4506693936, 4585939731,
  4664602740, 4742683674, 4820183226, 4897102070, 4973440890, 5049200353, 5124381076, 5198983656, 5273008703, 5346456808,
  5419328604, 5491624642, 5563345360, 5634491240, 5705062743, 5775060857, 5844485548, 5913337251, 5981616381, 6049323332,
  6116458477, 6183022170, 6249014744, 6314436511, 6379287728, 6443568666, 6507279574, 6570420680, 6632992190, 6694994289,
  6756427105, 6817290778, 6877585427, 6937311149, 6996468018, 7055056046, 7113075263, 7170525673, 7227407257, 7283719972,
  7339463753, 7394638508, 7449244121, 7503280412, 7556747216, 7609644342, 7661971574, 7713728669, 7764915358, 7815531856,
  7865578774, 7915055664, 7963962138, 8012297692, 8060061792, 8107253965, 8153873618, 8199920127, 8245393390, 8290292718,
  8334617389, 8378366649, 8421539711, 8464135755, 8506153926, 8547593434, 8588453353, 8628732722, 8668430541, 8707545879,
  8746077660, 8784024769, 8821386160, 8858160637, 8894347295, 8929944964, 8964952315, 8999367975, 9033190524, 9066418496,
  9099050498, 9131084965, 9162520281, 9193354779, 9223586737, 9253214509, 9282236262, 9310650103, 9338454080, 9365646378,
  9392225024, 9418187675, 9443532239, 9468256480, 9492357960, 9515834405, 9538683206, 9560901973, 9582487898, 9603438313,
  9623750397, 9643421224, 9662447793, 9680826979, 9698555527, 9715630090, 9732047204, 9747803282, 9762894619, 9777317345,
  9791067586, 9804141171, 9816533768, 9828240872, 9839257799, 9849579667, 9859201393, 9868117669, 9876322953, 9883811447,
  9890577146, 9896613661, 9901914280, 9906471940, 9910279189, 9913328148, 9915610469, 9917117277, 9917839133, 9917765887,
  9916886627, 9915189555, 9912661835, 9909289403, 9905056686, 9899946250, 9893938277, 9887008927, 9879695212, 9871995427,
  9863907841, 9855430714, 9846623885, 9837514600, 9828008438, 9818103596, 9807793985, 9797082030, 9785965872, 9774443631,
  9762513406, 9750168890, 9737412534, 9724242377, 9710656438, 9696652715, 9682224662, 9667365650, 9652082721, 9636383002,
  9620245882, 9603664502, 9586655409, 9569211712, 9551335950, 9533049813, 9514317524, 9495131940, 9475495553, 9455415790,
  9434880446, 9413887092, 9392433258, 9370516467, 9348134199, 9325289009, 9301978348, 9278194462, 9253934695, 9229201634,
  9203992592, 9178315488, 9152156941, 9125497963, 9098346494, 9070699649, 9042648122, 9014017609, 8984888393, 8955257460,
  8925121753, 8894478174, 8863323583, 8831654794, 8799468577, 8766755755, 8733518911, 8699754674, 8665459623, 8630630288,
  8595263145, 8559348429, 8522888708, 8485880297, 8448319467, 8410202405, 8371518786, 8332271165, 8292455573, 8252067951,
  8211104186, 8169560098, 8127431439, 8084713889, 8041396129, 7997480627, 7952962840, 7907838144, 7862101834, 7815749123,
  7768862913, 7721511575, 7673513766, 7624879092, 7575587269, 7525632790, 7475025436, 7423744113, 7371783021, 7319231270,
  7265987660, 7212046005, 7157400020, 7102043261, 7045969165, 6989171047, 6931659196, 6873409442, 6814414655, 6754667510,
  6694178552, 6632922093, 6570890333, 6508093971, 6444506059, 6380175779, 6315056262, 6249119241, 6182355700, 6114756349,
  6046311679, 5977032788, 5906888752, 5835869276, 5763963805, 5691161445, 5617473492, 5542865916, 5467326845, 5390844074,
  5313439326, 5235083434, 5155710996, 5075362540, 4994011572, 4911620956, 4828216529, 4743738107, 4658221089, 4571591053,
  4483869173, 4395026628, 4305042565, 4213901042, 4121577751, 4028047178, 3933290389, 3837283708, 3740002592, 3641423270,
  3541513383, 3440268841, 3337634256, 3233577738, 3128065663, 3021062225, 2912529152, 2802426579, 2690710858, 2577336461,
  2462253936, 2345421711, 2226767782, 2106230193, 1983741736, 1859228685, 1732610114, 1603797322, 1472691423, 1339186465,
  1203150876, 1064443095, 922900251, 778331736, 630513596, 479172022, 323971655, 164484866, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 358 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 228 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 65555478 66063660 1000000 tailC_130_1024 228 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 130914692268 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    130914692268 * 508182 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 358, (runPrimalTours 358 130 1024 40 (gsInitList180 358)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 358) (b := 130) (epsP := 1024) (s_sub_b := 228) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 65555478) (bp := 66063660) (p := 508182) (q := 1000000)
    (D := 1000000000) (A := 130914692268) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 358 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 186) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 358 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 358 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 108162815 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 358 W14_D_FIN W14_EPS_172 (runCone 358 w14OuterCone c172_out) = 108162815 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 108162815 D24 (25115955 * 25115955) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 358 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 358 358 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 358 358 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 358, (gsSchedUQ24_180 358 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 358 w14OuterStages = (runPrimalTours 358 172 W14_EPS_172 14 (runPrimalTours 358 130 W14_EPS_PRE 40 (gsInitList180 358))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 358 w14OuterStages = (runPrimalTours 358 172 44000 14 (runPrimalTours 358 130 1024 40 (gsInitList180 358))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 358 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 358) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 358) (le_refl 358)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 358) (le_refl 358)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 108162815 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 358 W14_D_FIN W14_EPS_172
            (runCone 358 w14OuterCone (gsSchedUQ24_180 358 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 358 W14_D_FIN W14_EPS_172 (runCone 358 w14OuterCone c172_out) := hmono_n
      _ = 108162815 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((108162815 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((25115955 * 25115955 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
