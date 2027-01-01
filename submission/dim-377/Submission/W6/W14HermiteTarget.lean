import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 377` Hermite Multiplier (`gamma = 29651926 / 1000000 = 29.651926`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x15` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `113733418` (`gamma_exact = 29.651716 <= 29.651926`).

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
def W14_GAMMA_NUM : Nat := 29651926
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 15 W14_EPS_172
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
[0, 949733888, 1894416000, 2834046336, 3768624896, 4698151680, 5622626688, 6542049920, 7456421376, 8365741056,
  9270008960, 10169225088, 11063389440, 11952502016, 12836562816, 13715571840, 14589529088, 15458434560, 16322288256, 17181090176,
  18034840320, 18883538688, 19727185280, 20565780096, 21399323136, 22227814400, 23051253888, 23869641600, 24682977536, 25491261696,
  26294494080, 27092674688, 27885803520, 28673880576, 29456905856, 30234879360, 31007801088, 31775671040, 32538489216, 33296255616,
  34048970240, 34796633088, 35539244160, 36276803456, 37009310976, 37736766720, 38459170688, 39176522880, 39888823296, 40596071936,
  41298268800, 41995413888, 42687507200, 43374548736, 44056538496, 44733476480, 45405362688, 46072197120, 46733979776, 47390710656,
  48042389760, 48689017088, 49330592640, 49967116416, 50598588416, 51225008640, 51846377088, 52462693760, 53073958656, 53680171776,
  54281333120, 54877442688, 55468500480, 56054506496, 56635460736, 57211363200, 57782213888, 58348012800, 58908759936, 59464455296,
  60015098880, 60560690688, 61101230720, 61636718976, 62167155456, 62692540160, 63212873088, 63728154240, 64238383616, 64743561216,
  65243687040, 65738761088, 66228783360, 66713753856, 67193672576, 67668539520, 68138354688, 68603118080, 69062829696, 69517489536,
  69967097600, 70411653888, 70851158400, 71285611136, 71715012096, 72139361280, 72558658688, 72972904320, 73382098176, 73786240256,
  74185330560, 74579369088, 74968355840, 75352290816, 75731174016, 76105005440, 76473785088, 76837512960, 77196189056, 77549813376,
  77898385920, 78241906688, 78580375680, 78913792896, 79242158336, 79565472000, 79883733888, 80196944000, 80505102336, 80808208896,
  81106263680, 81399266688, 81687217920, 81970117376, 82247965056, 82520760960, 82788505088, 83051197440, 83308838016, 83561426816,
  83808963840, 84051449088, 84288882560, 84521264256, 84748594176, 84970872320, 85188098688, 85400273280, 85607396096, 85809467136,
  86006486400, 86198453888, 86385369600, 86567233536, 86744045696, 86915806080, 87082514688, 87244171520, 87400776576, 87552329856,
  87698831360, 87840281088, 87976679040, 88108025216, 88234319616, 88355562240, 88471753088, 88582892160, 88688979456, 88790014976,
  88885998720, 88976930688, 89062810880, 89143639296, 89219415936, 89290140800, 89355813888, 89416435200, 89472004736, 89522522496,
  89567988480, 89608402688, 89643765120, 89674075776, 89699334656, 89719541760, 89734697088, 89744800640, 89749852416, 89749852416,
  89744800640, 89734697088, 89719541760, 89699334656, 89674075776, 89643765120, 89608402688, 89567988480, 89522522496, 89472004736,
  89416435200, 89355813888, 89290140800, 89219415936, 89143639296, 89062810880, 88976930688, 88885998720, 88790014976, 88688979456,
  88582892160, 88471753088, 88355562240, 88234319616, 88108025216, 87976679040, 87840281088, 87698831360, 87552329856, 87400776576,
  87244171520, 87082514688, 86915806080, 86744045696, 86567233536, 86385369600, 86198453888, 86006486400, 85809467136, 85607396096,
  85400273280, 85188098688, 84970872320, 84748594176, 84521264256, 84288882560, 84051449088, 83808963840, 83561426816, 83308838016,
  83051197440, 82788505088, 82520760960, 82247965056, 81970117376, 81687217920, 81399266688, 81106263680, 80808208896, 80505102336,
  80196944000, 79883733888, 79565472000, 79242158336, 78913792896, 78580375680, 78241906688, 77898385920, 77549813376, 77196189056,
  76837512960, 76473785088, 76105005440, 75731174016, 75352290816, 74968355840, 74579369088, 74185330560, 73786240256, 73382098176,
  72972904320, 72558658688, 72139361280, 71715012096, 71285611136, 70851158400, 70411653888, 69967097600, 69517489536, 69062829696,
  68603118080, 68138354688, 67668539520, 67193672576, 66713753856, 66228783360, 65738761088, 65243687040, 64743561216, 64238383616,
  63728154240, 63212873088, 62692540160, 62167155456, 61636718976, 61101230720, 60560690688, 60015098880, 59464455296, 58908759936,
  58348012800, 57782213888, 57211363200, 56635460736, 56054506496, 55468500480, 54877442688, 54281333120, 53680171776, 53073958656,
  52462693760, 51846377088, 51225008640, 50598588416, 49967116416, 49330592640, 48689017088, 48042389760, 47390710656, 46733979776,
  46072197120, 45405362688, 44733476480, 44056538496, 43374548736, 42687507200, 41995413888, 41298268800, 40596071936, 39888823296,
  39176522880, 38459170688, 37736766720, 37009310976, 36276803456, 35539244160, 34796633088, 34048970240, 33296255616, 32538489216,
  31775671040, 31007801088, 30234879360, 29456905856, 28673880576, 27885803520, 27092674688, 26294494080, 25491261696, 24682977536,
  23869641600, 23051253888, 22227814400, 21399323136, 20565780096, 19727185280, 18883538688, 18034840320, 17181090176, 16322288256,
  15458434560, 14589529088, 13715571840, 12836562816, 11952502016, 11063389440, 10169225088, 9270008960, 8365741056, 7456421376,
  6542049920, 5622626688, 4698151680, 3768624896, 2834046336, 1894416000, 949733888, 0]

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
[0, 136781781, 272841105, 408177937, 542792255, 676684048, 809853319, 942300082, 1074024361, 1205026193,
  1335305624, 1464862711, 1593697521, 1721810129, 1849200620, 1975869088, 2101815635, 2227040371, 2351543414, 2475324888,
  2598384925, 2720723663, 2842341247, 2963237828, 3083413561, 3202868607, 3321603132, 3439617306, 3556911303, 3673485302,
  3789339483, 3904474037, 4018889165, 4132585071, 4245561960, 4357820037, 4469359508, 4580180579, 4690283456, 4799668345,
  4908335455, 5016284994, 5123517167, 5230032179, 5335830230, 5440911518, 5545276237, 5648924579, 5751856732, 5854072878,
  5955573195, 6056357857, 6156427032, 6255780882, 6354419563, 6452343225, 6549552014, 6646046069, 6741825522, 6836890494,
  6931241100, 7024877443, 7117799619, 7210007712, 7301501797, 7392281937, 7482348183, 7571700575, 7660339141, 7748263895,
  7835474838, 7921971958, 8007755229, 8092824609, 8177180040, 8260821447, 8343748739, 8425961807, 8507460524, 8588244744,
  8668314302, 8747669011, 8826308664, 8904233032, 8981441863, 9057934882, 9133711789, 9208772259, 9283115939, 9356742449,
  9429651382, 9501842299, 9573314733, 9644068183, 9714102115, 9783415960, 9852009112, 9919880926, 9987030718, 10053457761,
  10119161283, 10184140468, 10248394450, 10311922312, 10374723083, 10436795735, 10498139178, 10558752259, 10618633755, 10677782371,
  10736196732, 10793875378, 10850816759, 10907019223, 10962481009, 11017200236, 11071174887, 11124402792, 11176881607, 11228608777,
  11279586426, 11329816721, 11379301710, 11428043279, 11476043362, 11523303854, 11569827334, 11615615020, 11660668739, 11704990280,
  11748581395, 11791443799, 11833579169, 11874989146, 11915675332, 11955639246, 11994882417, 12033406335, 12071212452, 12108302183,
  12144676905, 12180337909, 12215286496, 12249523928, 12283051429, 12315870185, 12347981293, 12379385861, 12410084958, 12440079614,
  12469370820, 12497959526, 12525846642, 12553033039, 12579519493, 12605306794, 12630395691, 12654786891, 12678481060, 12701478822,
  12723781433, 12745390667, 12766306889, 12786530534, 12806061878, 12824901154, 12843048667, 12860504558, 12877268922, 12893342540,
  12908725406, 12923417469, 12937418630, 12950728739, 12963347599, 12975274963, 12986510664, 12997054350, 13006905619, 13016064014,
  13024529164, 13032300502, 13039377406, 13045759342, 13051445571, 13056435740, 13060729138, 13064324841, 13067221863, 13069419155,
  13070915603, 13071710187, 13071801656, 13071188691, 13069869901, 13067843822, 13065109089, 13061664086, 13057507117, 13052636407,
  13047050360, 13040747170, 13033724540, 13025980504, 13017512906, 13008319323, 12998397549, 12987744931, 12976359110, 12964237173,
  12951376392, 12937773838, 12923426446, 12908331050, 12892484324, 12875882769, 12858522770, 12840400557, 12821512200, 12801853618,
  12781420511, 12760208583, 12738213144, 12715429296, 12691851920, 12667475662, 12642294915, 12616303810, 12589496187, 12561865585,
  12533405212, 12504108009, 12473966421, 12442972474, 12411117739, 12378393288, 12344789640, 12310296708, 12274903722, 12238599185,
  12201370679, 12163204798, 12124086991, 12084001361, 12042930422, 12000854733, 11957752450, 11913598662, 11868363673, 11822653035,
  11776474672, 11729815203, 11682655645, 11635003939, 11586857205, 11538306137, 11489176436, 11439548387, 11389418979, 11338785158,
  11287643830, 11235991856, 11183826055, 11131143200, 11077934116, 11024201391, 10969941657, 10915151496, 10859827442, 10803965974,
  10747557331, 10690604084, 10633102553, 10575049012, 10516439653, 10457264154, 10397525074, 10337218449, 10276340223, 10214886288,
  10152852469, 10090234522, 10027028132, 9963221984, 9898818551, 9833813295, 9768201598, 9701978759, 9635139996, 9567768217,
  9499931799, 9431449403, 9362330642, 9292555237, 9222117688, 9151027782, 9079264431, 9006821841, 8933789129, 8860065103,
  8785643582, 8710518290, 8634682790, 8558130526, 8480854820, 8402865970, 8324139814, 8244669230, 8164446901, 8083483383,
  8001752996, 7919247949, 7835978951, 7751919064, 7667117481, 7581527343, 7495120394, 7407887629, 7319819771, 7230907323,
  7141161395, 7050551075, 6959066083, 6866695877, 6773429578, 6679278496, 6584208618, 6488208088, 6391264717, 6293400247,
  6194585527, 6094755175, 5993949740, 5892142748, 5789297085, 5685438611, 5580507164, 5474538170, 5367457232, 5259285552,
  5149994338, 5039562767, 4927974930, 4815206553, 4701232158, 4586032849, 4469584991, 4351864084, 4232846404, 4112499641,
  3990819757, 3867751422, 3743262807, 3617320354, 3489888329, 3360928537, 3230401198, 3098262758, 2964467791, 2828966958,
  2691718812, 2552651491, 2411703195, 2268806896, 2123889073, 1976869036, 1827658359, 1676158481, 1522263842, 1365843347,
  1206756032, 1044839793, 879905046, 711729269, 540040802, 364507866, 184709996, 0]

private def eVec130 : List Nat :=
[0, 13994721, 27899119, 41712686, 55434929, 69065368, 82603535, 96048974, 109401242, 122659911,
  135824560, 148894784, 161870189, 174750391, 187535020, 200223714, 212816127, 225311919, 237710763, 250012345,
  262216358, 274322507, 286330507, 298240085, 310050974, 321762922, 333375682, 344889020, 356302710, 367616535,
  378830289, 389943772, 400956797, 411869182, 422680756, 433391357, 444000829, 454509027, 464915812, 475221055,
  485424634, 495526436, 505526353, 515424288, 525220149, 534913853, 544505324, 553994493, 563381297, 572665683,
  581847602, 590927013, 599903881, 608778179, 617549886, 626218985, 634785469, 643249336, 651610588, 659869235,
  668025294, 676078785, 684029735, 691878178, 699624152, 707267700, 714808872, 722247723, 729584311, 736818703,
  743950967, 750981180, 757909420, 764735772, 771460326, 778083175, 784604419, 791024160, 797342506, 803559568,
  809675463, 815690312, 821604238, 827417370, 833129840, 838741786, 844253347, 849664668, 854975896, 860187183,
  865298684, 870310558, 875222966, 880036074, 884750052, 889365070, 893881304, 898298934, 902618139, 906839106,
  910962021, 914987075, 918914462, 922744377, 926477020, 930112592, 933651298, 937093345, 940438941, 943688300,
  946841635, 949899163, 952861103, 955727678, 958499110, 961175625, 963757452, 966244821, 968637963, 970937114,
  973142996, 975256327, 977277818, 979208176, 981048102, 982798292, 984459436, 986032219, 987517320, 988915415,
  990227172, 991453255, 992594324, 993651032, 994624029, 995513959, 996321459, 997047165, 997691706, 998255706,
  998739784, 999144555, 999470630, 999718614, 999889106, 999982705, 1000000000, 999941579, 999808025, 999599915,
  999317822, 998962317, 998533963, 998033321, 997460948, 996817394, 996103207, 995318931, 994465105, 993542264,
  992550939, 991491656, 990364938, 989171305, 987911270, 986585345, 985194036, 983737846, 982217275, 980632818,
  978984965, 977274206, 975501023, 973665897, 971769304, 969811717, 967793606, 965715436, 963577668, 961380762,
  959125172, 956811349, 954439743, 952010796, 949524951, 946982644, 944384310, 941730381, 939021284, 936257442,
  933439278, 930567209, 927641650, 924663012, 921631704, 918548130, 915412693, 912225792, 908987823, 905699178,
  902360247, 898971417, 895533072, 892045593, 888509357, 884924741, 881292115, 877611849, 873884310, 870109862,
  866288865, 862421677, 858508653, 854550147, 850546507, 846498082, 842405216, 838268250, 834087524, 829863374,
  825596135, 821286137, 816933710, 812539181, 808102872, 803625106, 799106202, 794546475, 789946240, 785305808,
  780625489, 775905589, 771146413, 766348263, 761511439, 756636238, 751722956, 746771885, 741783316, 736757538,
  731694837, 726595496, 721459798, 716288023, 711080447, 705837346, 700558994, 695245662, 689897619, 684549576,
  679201533, 673853490, 668505447, 663157404, 657809361, 652461318, 647113275, 641765232, 636417189, 631069146,
  625721103, 620373060, 615025017, 609676974, 604328931, 598980888, 593632845, 588284802, 582936759, 577588716,
  572240673, 566892630, 561544587, 556196544, 550848501, 545500458, 540152415, 534804372, 529456329, 524108286,
  518760243, 513412200, 508064157, 502716114, 497368071, 492020028, 486671985, 481323942, 475975899, 470627856,
  465279813, 459931770, 454583727, 449235684, 443887641, 438539598, 433191555, 427843512, 422495469, 417147426,
  411799383, 406451340, 401103297, 395755254, 390407211, 385059168, 379711124, 374363080, 369015036, 363666992,
  358318948, 352970904, 347622860, 342274816, 336926772, 331578728, 326230684, 320882640, 315534596, 310186552,
  304838508, 299490464, 294142420, 288794376, 283446332, 278098288, 272750244, 267402200, 262054156, 256706112,
  251358068, 246010024, 240661980, 235313936, 229965892, 224617848, 219269804, 213921760, 208573716, 203225672,
  197877628, 192529584, 187181540, 181833496, 176485452, 171137408, 165789364, 160441320, 155093276, 149745232,
  144397188, 139049144, 133701100, 128353056, 123005012, 117656968, 112308924, 106960880, 101612836, 96264792,
  90916748, 85568704, 80220660, 74872616, 69524572, 64176528, 58828484, 53480440, 48132396, 42784352,
  37436308, 32088264, 26740220, 21392176, 16044132, 10696088, 5348044, 0]

private def u130 : List Nat :=
[0, 136781782, 272841106, 408177938, 542792256, 676684049, 809853320, 942300083, 1074024362, 1205026194,
  1335305625, 1464862712, 1593697522, 1721810130, 1849200621, 1975869089, 2101815636, 2227040372, 2351543415, 2475324890,
  2598384927, 2720723665, 2842341249, 2963237830, 3083413563, 3202868609, 3321603134, 3439617308, 3556911305, 3673485304,
  3789339485, 3904474039, 4018889167, 4132585073, 4245561962, 4357820039, 4469359510, 4580180581, 4690283458, 4799668347,
  4908335457, 5016284996, 5123517170, 5230032182, 5335830233, 5440911521, 5545276240, 5648924582, 5751856735, 5854072881,
  5955573198, 6056357860, 6156427035, 6255780885, 6354419566, 6452343228, 6549552017, 6646046072, 6741825525, 6836890497,
  6931241103, 7024877446, 7117799622, 7210007715, 7301501800, 7392281940, 7482348186, 7571700578, 7660339144, 7748263898,
  7835474841, 7921971962, 8007755233, 8092824613, 8177180044, 8260821451, 8343748743, 8425961811, 8507460528, 8588244748,
  8668314306, 8747669015, 8826308668, 8904233036, 8981441867, 9057934886, 9133711793, 9208772263, 9283115943, 9356742453,
  9429651386, 9501842303, 9573314737, 9644068187, 9714102119, 9783415964, 9852009116, 9919880930, 9987030722, 10053457765,
  10119161287, 10184140472, 10248394454, 10311922316, 10374723087, 10436795739, 10498139182, 10558752263, 10618633759, 10677782375,
  10736196736, 10793875382, 10850816763, 10907019227, 10962481013, 11017200240, 11071174891, 11124402796, 11176881611, 11228608781,
  11279586430, 11329816725, 11379301714, 11428043283, 11476043366, 11523303858, 11569827338, 11615615024, 11660668743, 11704990284,
  11748581399, 11791443803, 11833579173, 11874989150, 11915675336, 11955639250, 11994882421, 12033406339, 12071212456, 12108302187,
  12144676909, 12180337913, 12215286500, 12249523932, 12283051433, 12315870189, 12347981297, 12379385865, 12410084962, 12440079618,
  12469370824, 12497959530, 12525846646, 12553033043, 12579519497, 12605306798, 12630395695, 12654786895, 12678481064, 12701478826,
  12723781437, 12745390671, 12766306893, 12786530538, 12806061882, 12824901158, 12843048671, 12860504562, 12877268926, 12893342544,
  12908725410, 12923417473, 12937418634, 12950728743, 12963347603, 12975274967, 12986510668, 12997054354, 13006905623, 13016064018,
  13024529168, 13032300506, 13039377410, 13045759346, 13051445575, 13056435744, 13060729142, 13064324845, 13067221867, 13069419159,
  13070915607, 13071710191, 13071801660, 13071188695, 13069869905, 13067843826, 13065109093, 13061664090, 13057507121, 13052636411,
  13047050364, 13040747174, 13033724544, 13025980508, 13017512910, 13008319327, 12998397553, 12987744935, 12976359114, 12964237177,
  12951376396, 12937773842, 12923426450, 12908331054, 12892484328, 12875882773, 12858522774, 12840400561, 12821512204, 12801853622,
  12781420515, 12760208587, 12738213148, 12715429300, 12691851924, 12667475666, 12642294919, 12616303814, 12589496191, 12561865589,
  12533405216, 12504108013, 12473966425, 12442972478, 12411117743, 12378393292, 12344789644, 12310296711, 12274903725, 12238599188,
  12201370682, 12163204801, 12124086994, 12084001364, 12042930425, 12000854736, 11957752453, 11913598665, 11868363676, 11822653038,
  11776474675, 11729815206, 11682655648, 11635003942, 11586857208, 11538306140, 11489176439, 11439548390, 11389418982, 11338785161,
  11287643833, 11235991859, 11183826058, 11131143203, 11077934119, 11024201394, 10969941660, 10915151499, 10859827445, 10803965977,
  10747557334, 10690604087, 10633102556, 10575049015, 10516439656, 10457264157, 10397525077, 10337218452, 10276340226, 10214886291,
  10152852472, 10090234525, 10027028135, 9963221987, 9898818553, 9833813297, 9768201600, 9701978761, 9635139998, 9567768219,
  9499931801, 9431449405, 9362330644, 9292555239, 9222117690, 9151027784, 9079264433, 9006821843, 8933789131, 8860065105,
  8785643584, 8710518292, 8634682792, 8558130528, 8480854822, 8402865972, 8324139816, 8244669232, 8164446903, 8083483385,
  8001752998, 7919247951, 7835978953, 7751919066, 7667117483, 7581527345, 7495120396, 7407887631, 7319819773, 7230907325,
  7141161397, 7050551077, 6959066085, 6866695879, 6773429580, 6679278498, 6584208620, 6488208090, 6391264719, 6293400249,
  6194585529, 6094755176, 5993949741, 5892142749, 5789297086, 5685438612, 5580507165, 5474538171, 5367457233, 5259285553,
  5149994339, 5039562768, 4927974931, 4815206554, 4701232159, 4586032850, 4469584992, 4351864085, 4232846405, 4112499642,
  3990819758, 3867751423, 3743262808, 3617320355, 3489888330, 3360928538, 3230401199, 3098262759, 2964467792, 2828966959,
  2691718813, 2552651492, 2411703196, 2268806897, 2123889074, 1976869037, 1827658360, 1676158482, 1522263843, 1365843348,
  1206756033, 1044839794, 879905047, 711729270, 540040803, 364507867, 184709997, 0]

private def c172_m0 : List Nat :=
[0, 113733429, 226875246, 339425088, 451382575, 562747308, 673518868, 783696816, 893280694, 1002270022,
  1110664297, 1218462994, 1325665562, 1432271426, 1538279985, 1643690610, 1748502644, 1852715399, 1956328158, 2059340169,
  2161750647, 2263558769, 2364763675, 2465364463, 2565360188, 2664749859, 2763532436, 2861706826, 2959271879, 3056226382,
  3152569056, 3248298547, 3343413419, 3437912142, 3531793079, 3625054466, 3717697670, 3809724041, 3901134910, 3991931591,
  4082115738, 4171689154, 4260653082, 4349008747, 4436757333, 4523900030, 4610438011, 4696372430, 4781704425, 4866435089,
  4950565524, 5034096814, 5117030025, 5199366206, 5281106360, 5362251447, 5442802462, 5522760436, 5602126273, 5680900834,
  5759085069, 5836679884, 5913686193, 5990105033, 6065937225, 6141183544, 6215844775, 6289921742, 6363415194, 6436325860,
  6508654451, 6580401660, 6651568161, 6722154638, 6792161758, 6861590137, 6930440374, 6998713078, 7066408840, 7133528292,
  7200071986, 7266040360, 7331433896, 7396253056, 7460498826, 7524171174, 7587270534, 7649797320, 7711751927, 7773134728,
  7833946077, 7894186307, 7953855730, 8012954603, 8071483197, 8129441760, 8186830521, 8243649687, 8299899442, 8355579913,
  8410691241, 8465233545, 8519206922, 8572611446, 8625447130, 8677714002, 8729412067, 8780541306, 8831101676, 8881093111,
  8930515521, 8979368789, 9027652735, 9075367194, 9122511975, 9169086862, 9215091612, 9260525956, 9305390108, 9349684680,
  9393409224, 9436563352, 9479146560, 9521158314, 9562598141, 9603465448, 9643759611, 9683480528, 9722627510, 9761199835,
  9799196749, 9836617465, 9873461163, 9909726988, 9945414150, 9980521723, 10015048745, 10048994218, 10082357209, 10115136643,
  10147331405, 10178940450, 10209962580, 10240396892, 10270242214, 10299497218, 10328160531, 10356230733, 10383706358, 10410586013,
  10436868133, 10462551102, 10487633253, 10512112864, 10535988289, 10559257695, 10581919189, 10603970819, 10625410770, 10646237069,
  10666447373, 10686039589, 10705011482, 10723360614, 10741084712, 10758181165, 10774647584, 10790481161, 10805679228, 10820238964,
  10834157443, 10847431664, 10860058502, 10872034702, 10883356917, 10894021683, 10904025413, 10913364402, 10922034779, 10930032672,
  10937353909, 10943994157, 10949948913, 10955213491, 10959783011, 10963652389, 10966816317, 10969269252, 10971005398, 10972018749,
  10972302916, 10971851187, 10970656498, 10968711398, 10966008008, 10962537980, 10958292439, 10953261946, 10947436352, 10940804743,
  10933355322, 10925075253, 10915950473, 10905965407, 10895102622, 10883342300, 10870660601, 10857594537, 10844142403, 10830302468,
  10816072992, 10801513814, 10786652180, 10771393669, 10755736478, 10739674518, 10723210214, 10706341707, 10689067117, 10671384543,
  10653287678, 10634778973, 10615856467, 10596518179, 10576762107, 10556581705, 10535970344, 10514935066, 10493482998, 10471593529,
  10449259800, 10426498358, 10403302312, 10379674201, 10355635715, 10331151078, 10306213145, 10280824409, 10254992297, 10228704604,
  10201958901, 10174752718, 10147083578, 10118948961, 10090351422, 10061288412, 10031752177, 10001740061, 9971254651, 9940293260,
  9908863807, 9876952911, 9844541584, 9811637766, 9778238572, 9744434696, 9710051834, 9675170269, 9639786987, 9603898931,
  9567503004, 9530596064, 9493174926, 9455236360, 9416771189, 9377781996, 9338265410, 9298218010, 9257636326, 9216516834,
  9174849769, 9132637699, 9089876939, 9046563760, 9002694349, 8958258381, 8913258411, 8867690470, 8821550499, 8774834385,
  8727537948, 8679656940, 8631187041, 8582116932, 8532449081, 8482178945, 8431301900, 8379813241, 8327708181, 8275069622,
  8221965935, 8168215777, 8113828754, 8058784582, 8003077754, 7946718051, 7889684379, 7831970938, 7773666838, 7714670879,
  7654976875, 7594578541, 7533469433, 7471642988, 7409092521, 7345828321, 7281826218, 7217079082, 7151579588, 7085338282,
  7018329474, 6950545365, 6881996654, 6812656393, 6742573764, 6671701898, 6600012528, 6527496638, 6454144938, 6379947919,
  6304916679, 6229020294, 6152248469, 6074590649, 5996035940, 5916595638, 5836235713, 5754944293, 5672709173, 5589552077,
  5505443836, 5420319049, 5334218244, 5247114927, 5158971963, 5069815187, 4979584416, 4888315049, 4795932664, 4702458435,
  4607863541, 4512127129, 4415233257, 4317157617, 4217874695, 4117365557, 4015606527, 3912573062, 3808241391, 3702579155,
  3595582264, 3487195330, 3377386463, 3266122039, 3153366252, 3039080830, 2923225908, 2805757838, 2686631092, 2565796218,
  2443211644, 2318805366, 2192515428, 2064274622, 1934009222, 1801638302, 1667073161, 1530214913, 1390957606, 1249169668,
  1104709538, 957414345, 807093481, 653522992, 496429069, 335476353, 170237215, 0]

private def c172_out : List Nat :=
[0, 113733422, 226875232, 339425067, 451382547, 562747273, 673518826, 783696768, 893280640, 1002269961,
  1110664230, 1218462920, 1325665481, 1432271339, 1538279892, 1643690511, 1748502539, 1852715288, 1956328041, 2059340046,
  2161750518, 2263558634, 2364763534, 2465364316, 2565360035, 2664749700, 2763532271, 2861706655, 2959271702, 3056226200,
  3152568869, 3248298355, 3343413222, 3437911939, 3531792871, 3625054253, 3717697452, 3809723818, 3901134682, 3991931358,
  4082115500, 4171688911, 4260652834, 4349008495, 4436757077, 4523899770, 4610437746, 4696372161, 4781704152, 4866434812,
  4950565243, 5034096529, 5117029736, 5199365913, 5281106063, 5362251146, 5442802157, 5522760127, 5602125961, 5680900518,
  5759084750, 5836679561, 5913685867, 5990104703, 6065936891, 6141183206, 6215844434, 6289921398, 6363414847, 6436325510,
  6508654098, 6580401304, 6651567802, 6722154277, 6792161394, 6861589771, 6930440005, 6998712706, 7066408465, 7133527915,
  7200071607, 7266039979, 7331433513, 7396252670, 7460498438, 7524170783, 7587270140, 7649796924, 7711751529, 7773134328,
  7833945675, 7894185903, 7953855324, 8012954195, 8071482787, 8129441349, 8186830109, 8243649273, 8299899026, 8355579495,
  8410690822, 8465233125, 8519206501, 8572611023, 8625446705, 8677713575, 8729411638, 8780540876, 8831101245, 8881092679,
  8930515087, 8979368354, 9027652299, 9075366757, 9122511537, 9169086423, 9215091172, 9260525515, 9305389667, 9349684238,
  9393408782, 9436562910, 9479146117, 9521157871, 9562597698, 9603465004, 9643759166, 9683480083, 9722627064, 9761199388,
  9799196302, 9836617018, 9873460715, 9909726539, 9945413701, 9980521274, 10015048296, 10048993769, 10082356760, 10115136194,
  10147330957, 10178940002, 10209962132, 10240396444, 10270241766, 10299496770, 10328160083, 10356230286, 10383705912, 10410585568,
  10436867688, 10462550658, 10487632809, 10512112420, 10535987846, 10559257252, 10581918746, 10603970376, 10625410328, 10646236627,
  10666446932, 10686039149, 10705011043, 10723360176, 10741084275, 10758180729, 10774647149, 10790480728, 10805678796, 10820238533,
  10834157013, 10847431235, 10860058074, 10872034275, 10883356492, 10894021260, 10904024991, 10913363982, 10922034361, 10930032256,
  10937353495, 10943993745, 10949948503, 10955213083, 10959782605, 10963651985, 10966815914, 10969268851, 10971004998, 10972018351,
  10972302520, 10971850793, 10970656106, 10968711008, 10966007620, 10962537594, 10958292055, 10953261564, 10947435972, 10940804365,
  10933354946, 10925074879, 10915950101, 10905965037, 10895102254, 10883341934, 10870660237, 10857594175, 10844142043, 10830302111,
  10816072638, 10801513462, 10786651830, 10771393321, 10755736132, 10739674174, 10723209872, 10706341367, 10689066779, 10671384207,
  10653287344, 10634778641, 10615856138, 10596517852, 10576761782, 10556581383, 10535970024, 10514934749, 10493482684, 10471593217,
  10449259490, 10426498051, 10403302007, 10379673898, 10355635414, 10331150779, 10306212849, 10280824115, 10254992006, 10228704316,
  10201958615, 10174752434, 10147083296, 10118948682, 10090351145, 10061288137, 10031751904, 10001739790, 9971254383, 9940292994,
  9908863543, 9876952649, 9844541324, 9811637508, 9778238317, 9744434443, 9710051583, 9675170020, 9639786740, 9603898686,
  9567502761, 9530595823, 9493174687, 9455236123, 9416770954, 9377781763, 9338265179, 9298217781, 9257636099, 9216516609,
  9174849546, 9132637478, 9089876720, 9046563543, 9002694135, 8958258169, 8913258201, 8867690262, 8821550293, 8774834181,
  8727537746, 8679656741, 8631186844, 8582116737, 8532448888, 8482178754, 8431301711, 8379813054, 8327707997, 8275069440,
  8221965755, 8168215599, 8113828578, 8058784408, 8003077582, 7946717881, 7889684211, 7831970772, 7773666674, 7714670718,
  7654976716, 7594578384, 7533469279, 7471642836, 7409092371, 7345828173, 7281826072, 7217078938, 7151579446, 7085338142,
  7018329336, 6950545229, 6881996520, 6812656261, 6742573634, 6671701770, 6600012402, 6527496514, 6454144816, 6379947799,
  6304916562, 6229020179, 6152248356, 6074590538, 5996035831, 5916595531, 5836235608, 5754944190, 5672709072, 5589551978,
  5505443739, 5420318954, 5334218151, 5247114836, 5158971874, 5069815100, 4979584331, 4888314966, 4795932583, 4702458356,
  4607863464, 4512127054, 4415233184, 4317157546, 4217874627, 4117365491, 4015606463, 3912573000, 3808241331, 3702579097,
  3595582208, 3487195276, 3377386411, 3266121989, 3153366204, 3039080784, 2923225864, 2805757796, 2686631052, 2565796180,
  2443211608, 2318805333, 2192515397, 2064274593, 1934009195, 1801638277, 1667073138, 1530214892, 1390957587, 1249169651,
  1104709523, 957414332, 807093470, 653522983, 496429063, 335476349, 170237213, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 377 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 247 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 70216248 70760560 1000000 tailC_130_1024 247 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 143047419206 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    143047419206 * 544312 ^ 40 ≤ 4 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 377, (runPrimalTours 377 130 1024 40 (gsInitList180 377)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 377) (b := 130) (epsP := 1024) (s_sub_b := 247) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 70216248) (bp := 70760560) (p := 544312) (q := 1000000)
    (D := 1000000000) (A := 143047419206) (B := 4) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 377 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 205) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 377 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 205) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 377 172 44000 15 u130 = c172_out := by
  have ha0 : runPrimalTours 377 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 377 172 44000 15 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 377 172 44000 t u130) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 377 172 44000 14 1 u130).trans
        ((congrArg (runPrimalTours 377 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 377 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 377 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 113733418 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 377 W14_D_FIN W14_EPS_172 (runCone 377 w14OuterCone c172_out) = 113733418 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 113733418 D24 (29651926 * 29651926) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 377 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 377 377 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 377 377 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 377, (gsSchedUQ24_180 377 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 377 w14OuterStages = (runPrimalTours 377 172 W14_EPS_172 15 (runPrimalTours 377 130 W14_EPS_PRE 40 (gsInitList180 377))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 377 w14OuterStages = (runPrimalTours 377 172 44000 15 (runPrimalTours 377 130 1024 40 (gsInitList180 377))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 377 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 377) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 377) (le_refl 377)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 377) (le_refl 377)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 113733418 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 377 W14_D_FIN W14_EPS_172
            (runCone 377 w14OuterCone (gsSchedUQ24_180 377 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 377 W14_D_FIN W14_EPS_172 (runCone 377 w14OuterCone c172_out) := hmono_n
      _ = 113733418 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((113733418 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((29651926 * 29651926 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
