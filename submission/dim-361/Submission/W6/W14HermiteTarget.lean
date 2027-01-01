import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 361` Hermite Multiplier (`gamma = 25793687 / 1000000 = 25.793687`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `109056243` (`gamma_exact = 25.793675 <= 25.793687`).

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
def W14_GAMMA_NUM : Nat := 25793687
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
[0, 909319680, 1813587584, 2712803712, 3606968064, 4496080640, 5380141440, 6259150464, 7133107712, 8002013184,
  8865866880, 9724668800, 10578418944, 11427117312, 12270763904, 13109358720, 13942901760, 14771393024, 15594832512, 16413220224,
  17226556160, 18034840320, 18838072704, 19636253312, 20429382144, 21217459200, 22000484480, 22778457984, 23551379712, 24319249664,
  25082067840, 25839834240, 26592548864, 27340211712, 28082822784, 28820382080, 29552889600, 30280345344, 31002749312, 31720101504,
  32432401920, 33139650560, 33841847424, 34538992512, 35231085824, 35918127360, 36600117120, 37277055104, 37948941312, 38615775744,
  39277558400, 39934289280, 40585968384, 41232595712, 41874171264, 42510695040, 43142167040, 43768587264, 44389955712, 45006272384,
  45617537280, 46223750400, 46824911744, 47421021312, 48012079104, 48598085120, 49179039360, 49754941824, 50325792512, 50891591424,
  51452338560, 52008033920, 52558677504, 53104269312, 53644809344, 54180297600, 54710734080, 55236118784, 55756451712, 56271732864,
  56781962240, 57287139840, 57787265664, 58282339712, 58772361984, 59257332480, 59737251200, 60212118144, 60681933312, 61146696704,
  61606408320, 62061068160, 62510676224, 62955232512, 63394737024, 63829189760, 64258590720, 64682939904, 65102237312, 65516482944,
  65925676800, 66329818880, 66728909184, 67122947712, 67511934464, 67895869440, 68274752640, 68648584064, 69017363712, 69381091584,
  69739767680, 70093392000, 70441964544, 70785485312, 71123954304, 71457371520, 71785736960, 72109050624, 72427312512, 72740522624,
  73048680960, 73351787520, 73649842304, 73942845312, 74230796544, 74513696000, 74791543680, 75064339584, 75332083712, 75594776064,
  75852416640, 76105005440, 76352542464, 76595027712, 76832461184, 77064842880, 77292172800, 77514450944, 77731677312, 77943851904,
  78150974720, 78353045760, 78550065024, 78742032512, 78928948224, 79110812160, 79287624320, 79459384704, 79626093312, 79787750144,
  79944355200, 80095908480, 80242409984, 80383859712, 80520257664, 80651603840, 80777898240, 80899140864, 81015331712, 81126470784,
  81232558080, 81333593600, 81429577344, 81520509312, 81606389504, 81687217920, 81762994560, 81833719424, 81899392512, 81960013824,
  82015583360, 82066101120, 82111567104, 82151981312, 82187343744, 82217654400, 82242913280, 82263120384, 82278275712, 82288379264,
  82293431040, 82293431040, 82288379264, 82278275712, 82263120384, 82242913280, 82217654400, 82187343744, 82151981312, 82111567104,
  82066101120, 82015583360, 81960013824, 81899392512, 81833719424, 81762994560, 81687217920, 81606389504, 81520509312, 81429577344,
  81333593600, 81232558080, 81126470784, 81015331712, 80899140864, 80777898240, 80651603840, 80520257664, 80383859712, 80242409984,
  80095908480, 79944355200, 79787750144, 79626093312, 79459384704, 79287624320, 79110812160, 78928948224, 78742032512, 78550065024,
  78353045760, 78150974720, 77943851904, 77731677312, 77514450944, 77292172800, 77064842880, 76832461184, 76595027712, 76352542464,
  76105005440, 75852416640, 75594776064, 75332083712, 75064339584, 74791543680, 74513696000, 74230796544, 73942845312, 73649842304,
  73351787520, 73048680960, 72740522624, 72427312512, 72109050624, 71785736960, 71457371520, 71123954304, 70785485312, 70441964544,
  70093392000, 69739767680, 69381091584, 69017363712, 68648584064, 68274752640, 67895869440, 67511934464, 67122947712, 66728909184,
  66329818880, 65925676800, 65516482944, 65102237312, 64682939904, 64258590720, 63829189760, 63394737024, 62955232512, 62510676224,
  62061068160, 61606408320, 61146696704, 60681933312, 60212118144, 59737251200, 59257332480, 58772361984, 58282339712, 57787265664,
  57287139840, 56781962240, 56271732864, 55756451712, 55236118784, 54710734080, 54180297600, 53644809344, 53104269312, 52558677504,
  52008033920, 51452338560, 50891591424, 50325792512, 49754941824, 49179039360, 48598085120, 48012079104, 47421021312, 46824911744,
  46223750400, 45617537280, 45006272384, 44389955712, 43768587264, 43142167040, 42510695040, 41874171264, 41232595712, 40585968384,
  39934289280, 39277558400, 38615775744, 37948941312, 37277055104, 36600117120, 35918127360, 35231085824, 34538992512, 33841847424,
  33139650560, 32432401920, 31720101504, 31002749312, 30280345344, 29552889600, 28820382080, 28082822784, 27340211712, 26592548864,
  25839834240, 25082067840, 24319249664, 23551379712, 22778457984, 22000484480, 21217459200, 20429382144, 19636253312, 18838072704,
  18034840320, 17226556160, 16413220224, 15594832512, 14771393024, 13942901760, 13109358720, 12270763904, 11427117312, 10578418944,
  9724668800, 8865866880, 8002013184, 7133107712, 6259150464, 5380141440, 4496080640, 3606968064, 2712803712, 1813587584,
  909319680, 0]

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
[0, 131046940, 261372187, 390975865, 519858106, 648019048, 775458836, 902177620, 1028175557, 1153452807,
  1278009536, 1401845914, 1524962115, 1647358318, 1769034703, 1889991461, 2010228793, 2129746903, 2248545996, 2366626277,
  2483987952, 2600631227, 2716556308, 2831763401, 2946252715, 3060024458, 3173078835, 3285416051, 3397036306, 3507939798,
  3618126721, 3727597267, 3836351624, 3944389974, 4051712495, 4158319361, 4264210740, 4369386794, 4473847679, 4577593545,
  4680624538, 4782940797, 4884542454, 4985429630, 5085602440, 5185060987, 5283805366, 5381835663, 5479151952, 5575754296,
  5671642746, 5766817342, 5861278112, 5955025070, 6048058217, 6140377541, 6231983016, 6322874600, 6413052234, 6502515845,
  6591265341, 6679300613, 6766621534, 6853227958, 6939119720, 7024296633, 7108758490, 7192505062, 7275536097, 7357851320,
  7439450431, 7520333105, 7600498989, 7679947703, 7758678840, 7836691961, 7913986598, 7990562252, 8066418388, 8141554437,
  8215969793, 8289663811, 8362635807, 8434885054, 8506410780, 8577212169, 8647288355, 8716638421, 8785261396, 8853156252,
  8920321899, 8986757184, 9052460884, 9117431704, 9181668269, 9245169119, 9307932704, 9369957372, 9431241362, 9491782793,
  9551579648, 9610629757, 9668930776, 9726480150, 9783280003, 9839332502, 9894639695, 9949203468, 10003025755, 10056108451,
  10108454135, 10160064025, 10210939948, 10261083693, 10310497012, 10359181620, 10407139194, 10454371375, 10500879765, 10546665883,
  10591731258, 10636077380, 10679705701, 10722617636, 10764814562, 10806297770, 10847068560, 10887128196, 10926477901, 10965118861,
  11003052173, 11040278945, 11076800246, 11112617106, 11147730516, 11182141426, 11215850746, 11248859347, 11281168005, 11312777510,
  11343688611, 11373902015, 11403418388, 11432238354, 11460363169, 11487794607, 11514533033, 11540578882, 11565932430, 11590593910,
  11614563627, 11637841722, 11660428290, 11682324112, 11703529182, 11724043449, 11743866814, 11762999127, 11781440191, 11799189759,
  11816247664, 11832613554, 11848287027, 11863267626, 11877554980, 11891148522, 11904047630, 11916251769, 11927760202, 11938572575,
  11948688176, 11958106083, 11966825309, 11974844805, 11982163457, 11988780245, 11994693918, 11999903157, 12004406571, 12008202696,
  12011290167, 12013667368, 12015332603, 12016284097, 12016520254, 12016039268, 12014838842, 12012917010, 12010271616, 12006900237,
  12002800667, 11997970253, 11992406636, 11986106903, 11979068326, 11971287976, 11962762788, 11953489596, 11943465074, 11932685723,
  11921147928, 11908847919, 11895781766, 11881945388, 11867334485, 11851944761, 11835771526, 11818809882, 11801054710, 11782500656,
  11763142113, 11742973212, 11721987793, 11700179395, 11677541225, 11654066226, 11629746842, 11604575099, 11578542568, 11551640321,
  11523858877, 11495188149, 11465617367, 11435135034, 11403728732, 11371385055, 11338089452, 11303826026, 11268577291, 11232323806,
  11195043727, 11156712143, 11117299358, 11077410924, 11037054765, 10996217500, 10954880146, 10913050644, 10870726114, 10827997250,
  10784689753, 10740883908, 10696576704, 10651765087, 10606445963, 10560616193, 10514272596, 10467411945, 10420025065, 10372114544,
  10323677014, 10274709057, 10225207207, 10175167943, 10124581503, 10073450460, 10021771133, 9969539796, 9916752641, 9863399346,
  9809482470, 9754998049, 9699942027, 9644310296, 9588098681, 9531302938, 9473918752, 9415934808, 9357353579, 9298170527,
  9238381034, 9177980399, 9116963840, 9055414265, 8993400051, 8930739859, 8867443302, 8803490101, 8738874756, 8673607054,
  8607665907, 8541045521, 8473835013, 8405933191, 8337333874, 8268030786, 8198017490, 8127287430, 8055833928, 7983667282,
  7910763330, 7837114950, 7762714825, 7687573511, 7611665328, 7534982485, 7457535691, 7379298008, 7300318629, 7220550695,
  7139965950, 7058555389, 6976309735, 6893219491, 6809295767, 6724507651, 6638844863, 6552296861, 6464852766, 6376523888,
  6287276214, 6197097888, 6105976721, 6013934455, 5920941939, 5826933791, 5731950560, 5635965772, 5538942313, 5440906043,
  5341796800, 5241650010, 5140391276, 5038041800, 4934572790, 4829963423, 4724197790, 4617251617, 4509099426, 4399722321,
  4289096667, 4177197964, 4064002488, 3949477929, 3833620249, 3716374118, 3597707707, 3477587458, 3355977637, 3232840049,
  3108134914, 2981818678, 2853845915, 2724167286, 2592741344, 2459496227, 2324370135, 2187296040, 2048200421, 1907002588,
  1763614115, 1617936441, 1469864006, 1319265715, 1166000604, 1009906569, 850794026, 688440453, 522574190, 352863458,
  178887792, 0]

private def eVec130 : List Nat :=
[0, 14922444, 29739697, 44451262, 59056657, 73555413, 87947075, 102231202, 116407365, 130475147,
  144434146, 158283972, 172024246, 185654603, 199174690, 212584165, 225882697, 239069970, 252145676, 265109519,
  277961216, 290700492, 303327087, 315840747, 328241233, 340528312, 352701764, 364761379, 376706956, 388538305,
  400255245, 411857604, 423345220, 434717940, 445975621, 457118128, 468145335, 479057125, 489853390, 500534031,
  511098954, 521548078, 531881327, 542098634, 552199939, 562185192, 572054348, 581807372, 591444233, 600964911,
  610369392, 619657668, 628829739, 637885612, 646825299, 655648822, 664356206, 672947485, 681422699, 689781892,
  698025118, 706152433, 714163903, 722059596, 729839588, 737503961, 745052801, 752486201, 759804259, 767007077,
  774094765, 781067435, 787925206, 794668202, 801296551, 807810386, 814209846, 820495074, 826666215, 832723423,
  838666852, 844496665, 850213025, 855816101, 861306067, 866683100, 871947379, 877099092, 882138426, 887065573,
  891880731, 896584099, 901175880, 905656281, 910025513, 914283789, 918431326, 922468344, 926395067, 930211721,
  933918535, 937515743, 941003579, 944382281, 947652690, 950815638, 953871952, 956822452, 959667952, 962409260,
  965047177, 967582498, 970016013, 972348505, 974580751, 976713522, 978747583, 980683694, 982522608, 984265072,
  985911830, 987463616, 988921161, 990285190, 991556424, 992735575, 993823351, 994820456, 995727588, 996545437,
  997274692, 997916033, 998470137, 998937675, 999319313, 999615711, 999827525, 999955406, 1000000000, 999961947,
  999841883, 999640438, 999358239, 998995907, 998554059, 998033306, 997434254, 996757507, 996003662, 995173311,
  994267045, 993285445, 992229093, 991098563, 989894425, 988617246, 987267588, 985846007, 984353059, 982789290,
  981155247, 979451470, 977678495, 975836854, 973927076, 971949684, 969905200, 967794138, 965617012, 963374329,
  961066594, 958694306, 956257963, 953758058, 951195078, 948569510, 945881835, 943132531, 940322071, 937450926,
  934519564, 931528446, 928478033, 925368781, 922201143, 918975567, 915692500, 912352383, 908955655, 905502752,
  901994107, 898430147, 894811298, 891137983, 887410620, 883629626, 879795412, 875908389, 871968961, 867977534,
  863934505, 859840273, 855695232, 851499771, 847254280, 842959142, 838614740, 834221453, 829779656, 825289723,
  820752025, 816166928, 811534797, 806855994, 802130878, 797359805, 792543129, 787681201, 782774368, 777822976,
  772827368, 767787884, 762704862, 757578636, 752409538, 747197899, 741944046, 736648303, 731310993, 725932435,
  720512947, 715052844, 709552438, 704052032, 698551626, 693051220, 687550814, 682050408, 676550002, 671049596,
  665549190, 660048784, 654548378, 649047972, 643547566, 638047160, 632546754, 627046348, 621545942, 616045536,
  610545130, 605044724, 599544318, 594043912, 588543506, 583043100, 577542694, 572042288, 566541882, 561041476,
  555541070, 550040664, 544540258, 539039852, 533539446, 528039040, 522538634, 517038228, 511537822, 506037416,
  500537010, 495036604, 489536198, 484035792, 478535386, 473034980, 467534574, 462034168, 456533762, 451033356,
  445532950, 440032544, 434532138, 429031732, 423531326, 418030920, 412530514, 407030108, 401529702, 396029296,
  390528890, 385028484, 379528078, 374027672, 368527266, 363026860, 357526454, 352026048, 346525641, 341025234,
  335524827, 330024420, 324524013, 319023606, 313523199, 308022792, 302522385, 297021978, 291521571, 286021164,
  280520757, 275020350, 269519943, 264019536, 258519129, 253018722, 247518315, 242017908, 236517501, 231017094,
  225516687, 220016280, 214515873, 209015466, 203515059, 198014652, 192514245, 187013838, 181513431, 176013024,
  170512617, 165012210, 159511803, 154011396, 148510989, 143010582, 137510175, 132009768, 126509361, 121008954,
  115508547, 110008140, 104507733, 99007326, 93506919, 88006512, 82506105, 77005698, 71505291, 66004884,
  60504477, 55004070, 49503663, 44003256, 38502849, 33002442, 27502035, 22001628, 16501221, 11000814,
  5500407, 0]

private def u130 : List Nat :=
[0, 131046941, 261372188, 390975866, 519858107, 648019049, 775458837, 902177621, 1028175558, 1153452808,
  1278009537, 1401845915, 1524962116, 1647358319, 1769034704, 1889991462, 2010228794, 2129746904, 2248545997, 2366626278,
  2483987953, 2600631228, 2716556309, 2831763402, 2946252716, 3060024459, 3173078836, 3285416052, 3397036307, 3507939799,
  3618126722, 3727597268, 3836351625, 3944389975, 4051712496, 4158319362, 4264210741, 4369386795, 4473847680, 4577593546,
  4680624539, 4782940798, 4884542455, 4985429631, 5085602441, 5185060988, 5283805367, 5381835664, 5479151953, 5575754297,
  5671642747, 5766817343, 5861278113, 5955025071, 6048058218, 6140377542, 6231983017, 6322874601, 6413052235, 6502515846,
  6591265342, 6679300614, 6766621535, 6853227959, 6939119721, 7024296634, 7108758491, 7192505063, 7275536098, 7357851321,
  7439450432, 7520333106, 7600498990, 7679947704, 7758678841, 7836691962, 7913986599, 7990562253, 8066418389, 8141554438,
  8215969794, 8289663812, 8362635808, 8434885055, 8506410781, 8577212170, 8647288356, 8716638422, 8785261397, 8853156253,
  8920321900, 8986757185, 9052460885, 9117431705, 9181668270, 9245169120, 9307932705, 9369957373, 9431241363, 9491782794,
  9551579649, 9610629758, 9668930777, 9726480151, 9783280004, 9839332503, 9894639696, 9949203469, 10003025756, 10056108452,
  10108454136, 10160064026, 10210939949, 10261083694, 10310497013, 10359181621, 10407139195, 10454371376, 10500879766, 10546665884,
  10591731259, 10636077381, 10679705702, 10722617637, 10764814563, 10806297771, 10847068561, 10887128197, 10926477902, 10965118862,
  11003052174, 11040278946, 11076800247, 11112617107, 11147730517, 11182141427, 11215850747, 11248859348, 11281168006, 11312777511,
  11343688612, 11373902016, 11403418389, 11432238355, 11460363170, 11487794608, 11514533034, 11540578883, 11565932431, 11590593911,
  11614563628, 11637841723, 11660428291, 11682324113, 11703529183, 11724043450, 11743866815, 11762999128, 11781440192, 11799189760,
  11816247665, 11832613555, 11848287028, 11863267627, 11877554981, 11891148523, 11904047631, 11916251770, 11927760203, 11938572576,
  11948688177, 11958106084, 11966825310, 11974844806, 11982163458, 11988780246, 11994693919, 11999903158, 12004406572, 12008202697,
  12011290168, 12013667369, 12015332604, 12016284098, 12016520255, 12016039269, 12014838843, 12012917011, 12010271617, 12006900238,
  12002800668, 11997970254, 11992406637, 11986106904, 11979068327, 11971287977, 11962762789, 11953489597, 11943465075, 11932685724,
  11921147929, 11908847920, 11895781767, 11881945389, 11867334486, 11851944762, 11835771527, 11818809883, 11801054711, 11782500657,
  11763142114, 11742973213, 11721987794, 11700179396, 11677541226, 11654066227, 11629746843, 11604575100, 11578542569, 11551640322,
  11523858878, 11495188150, 11465617368, 11435135035, 11403728733, 11371385056, 11338089453, 11303826027, 11268577292, 11232323807,
  11195043728, 11156712144, 11117299359, 11077410925, 11037054766, 10996217501, 10954880147, 10913050645, 10870726115, 10827997251,
  10784689754, 10740883909, 10696576705, 10651765088, 10606445964, 10560616194, 10514272597, 10467411946, 10420025066, 10372114545,
  10323677015, 10274709058, 10225207208, 10175167944, 10124581504, 10073450461, 10021771134, 9969539797, 9916752642, 9863399347,
  9809482471, 9754998050, 9699942028, 9644310297, 9588098682, 9531302939, 9473918753, 9415934809, 9357353580, 9298170528,
  9238381035, 9177980400, 9116963841, 9055414266, 8993400052, 8930739860, 8867443303, 8803490102, 8738874757, 8673607055,
  8607665908, 8541045522, 8473835014, 8405933192, 8337333875, 8268030787, 8198017491, 8127287431, 8055833929, 7983667283,
  7910763331, 7837114951, 7762714826, 7687573512, 7611665329, 7534982486, 7457535692, 7379298009, 7300318630, 7220550696,
  7139965951, 7058555390, 6976309736, 6893219492, 6809295768, 6724507652, 6638844864, 6552296862, 6464852767, 6376523889,
  6287276215, 6197097889, 6105976722, 6013934456, 5920941940, 5826933792, 5731950561, 5635965773, 5538942314, 5440906044,
  5341796801, 5241650011, 5140391277, 5038041801, 4934572791, 4829963424, 4724197791, 4617251618, 4509099427, 4399722322,
  4289096668, 4177197965, 4064002489, 3949477930, 3833620250, 3716374119, 3597707708, 3477587459, 3355977638, 3232840050,
  3108134915, 2981818679, 2853845916, 2724167287, 2592741345, 2459496228, 2324370136, 2187296041, 2048200422, 1907002589,
  1763614116, 1617936442, 1469864007, 1319265716, 1166000605, 1009906570, 850794027, 688440454, 522574191, 352863459,
  178887793, 0]

private def c172_out : List Nat :=
[0, 109056246, 217512495, 325367997, 432621965, 539273578, 645321974, 750766252, 855605468, 959838630,
  1063464698, 1166482579, 1268891123, 1370689117, 1471875283, 1572448266, 1672406629, 1771748843, 1870473272, 1968578151,
  2066064847, 2162934710, 2259189071, 2354829244, 2449856883, 2544273791, 2638081211, 2731280368, 2823872446, 2915858635,
  3007240108, 3098018020, 3188193507, 3277767664, 3366741592, 3455116375, 3542893079, 3630072752, 3716656399, 3802644979,
  3888039487, 3972840954, 4057050285, 4140668339, 4223696068, 4306134376, 4387984179, 4469246512, 4549922197, 4630012009,
  4709516734, 4788437195, 4866774141, 4944528301, 5021700386, 5098291089, 5174301084, 5249731055, 5324581669, 5398853543,
  5472547274, 5545663472, 5618202728, 5690165675, 5761552864, 5832364733, 5902601764, 5972264418, 6041353683, 6109869525,
  6177812380, 6245182661, 6311980763, 6378207059, 6443861903, 6508945628, 6573458546, 6637400914, 6700773003, 6763575062,
  6825807319, 6887469980, 6948563230, 7009087197, 7069042021, 7128427821, 7187244694, 7245492714, 7303171893, 7360282261,
  7416823821, 7472796556, 7528200422, 7583035353, 7637301259, 7690998023, 7744125465, 7796683420, 7848671697, 7900090080,
  7950938326, 8001216166, 8050923815, 8100061884, 8148629925, 8196627550, 8244054255, 8290909506, 8337192830, 8382903634,
  8428041294, 8472605708, 8516596187, 8560012009, 8602852420, 8645116633, 8686803828, 8727913150, 8768443809, 8808394879,
  8847765398, 8886554368, 8924760857, 8962383789, 8999422049, 9035874591, 9071740218, 9107018027, 9141706847, 9175805349,
  9209312159, 9242225859, 9274544982, 9306268135, 9337393753, 9367920220, 9397845868, 9427168977, 9455887900, 9484000804,
  9511505796, 9538400924, 9564684373, 9590354170, 9615407972, 9639843686, 9663659077, 9686851708, 9709419304, 9731359256,
  9752669174, 9773346250, 9793387815, 9812791049, 9831553027, 9849670747, 9867141084, 9883960783, 9900126497, 9915634762,
  9930481991, 9944664479, 9958178355, 9971019747, 9983184483, 9994668230, 10005466485, 10015574562, 10024987581, 10033700458,
  10041707885, 10049004320, 10055583965, 10061440815, 10066568481, 10070960251, 10074609061, 10077507460, 10079647570, 10081021042,
  10081619001, 10081432008, 10080449913, 10078661803, 10076055882, 10072619313, 10068338032, 10063196465, 10057177179, 10050260357,
  10042422157, 10034199593, 10025590959, 10016594524, 10007208548, 9997492870, 9987474736, 9977059725, 9966246033, 9955027573,
  9943406769, 9931381762, 9918950671, 9906111597, 9892858232, 9879193027, 9865114021, 9850619233, 9835706661, 9820369759,
  9804601898, 9788410120, 9771801552, 9754755583, 9737265354, 9719347412, 9700994866, 9682210255, 9663015268, 9643374130,
  9623279697, 9602734461, 9581745849, 9560301656, 9538399452, 9516036769, 9493211129, 9469920012, 9446165973, 9421946462,
  9397253726, 9372085109, 9346443199, 9320325307, 9293739354, 9266671957, 9239104130, 9211043811, 9182488117, 9153527741,
  9123988379, 9093950314, 9063410531, 9032365975, 9000813547, 8968750106, 8936172467, 8903077401, 8869455729, 8835310036,
  8800636950, 8765433050, 8729694865, 8693418873, 8656595307, 8619226737, 8581309477, 8542839798, 8503813887, 8464221419,
  8424064949, 8383340508, 8342044036, 8300171421, 8257718484, 8214680976, 8171054577, 8126827968, 8082003617, 8036576981,
  7990543436, 7943898277, 7896636717, 7848841657, 7800581470, 7751674812, 7702131289, 7651930616, 7601067287, 7549551084,
  7497360911, 7444490969, 7391030368, 7336877909, 7282027404, 7226472570, 7170206962, 7113224017, 7055517050, 6997096350,
  6937937747, 6878034110, 6817378115, 6755980308, 6693815000, 6630874391, 6567169180, 6502672418, 6437433289, 6371404923,
  6304559053, 6236886662, 6168378461, 6099024942, 6028837202, 5957784317, 5885855992, 5813041672, 5739330463, 5664733660,
  5589217235, 5512769315, 5435377694, 5357064097, 5277799355, 5197518067, 5116260761, 5034000944, 4950701479, 4866388203,
  4781000932, 4694575065, 4607036180, 4518405451, 4428654057, 4337761145, 4245710772, 4152478631, 4058039209, 3962373570,
  3865458039, 3767268074, 3667779903, 3566961166, 3464807774, 3361264340, 3256298973, 3149878049, 3041965762, 2932523840,
  2821512417, 2708887846, 2594604599, 2478613225, 2360872151, 2241309373, 2119862935, 1996465629, 1871043729, 1743516309,
  1613794668, 1481779919, 1347366112, 1210421674, 1070805043, 928353349, 782875984, 634148995, 481898572, 325789355,
  165393716, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 361 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 231 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 66319674 66833780 1000000 tailC_130_1024 231 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 132795970917 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    132795970917 * 514106 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 361, (runPrimalTours 361 130 1024 40 (gsInitList180 361)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 361) (b := 130) (epsP := 1024) (s_sub_b := 231) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 66319674) (bp := 66833780) (p := 514106) (q := 1000000)
    (D := 1000000000) (A := 132795970917) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 361 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 189) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 361 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 361 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 109056243 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 361 W14_D_FIN W14_EPS_172 (runCone 361 w14OuterCone c172_out) = 109056243 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 109056243 D24 (25793687 * 25793687) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 361 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 361 361 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 361 361 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 361, (gsSchedUQ24_180 361 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 361 w14OuterStages = (runPrimalTours 361 172 W14_EPS_172 14 (runPrimalTours 361 130 W14_EPS_PRE 40 (gsInitList180 361))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 361 w14OuterStages = (runPrimalTours 361 172 44000 14 (runPrimalTours 361 130 1024 40 (gsInitList180 361))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 361 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 361) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 361) (le_refl 361)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 361) (le_refl 361)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 109056243 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 361 W14_D_FIN W14_EPS_172
            (runCone 361 w14OuterCone (gsSchedUQ24_180 361 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 361 W14_D_FIN W14_EPS_172 (runCone 361 w14OuterCone c172_out) := hmono_n
      _ = 109056243 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((109056243 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((25793687 * 25793687 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
