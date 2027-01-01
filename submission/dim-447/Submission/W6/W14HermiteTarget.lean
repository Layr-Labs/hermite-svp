import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 447` Hermite Multiplier (`gamma = 539698 / 10000 = 53.969800`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `133828355` (`gamma_exact = 53.968243 <= 53.969800`).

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
def W14_GAMMA_NUM : Nat := 539698
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 22 W14_EPS_172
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
[0, 1126546048, 2248040320, 3364482816, 4475873536, 5582212480, 6683499648, 7779735040, 8870918656, 9957050496,
  11038130560, 12114158848, 13185135360, 14251060096, 15311933056, 16367754240, 17418523648, 18464241280, 19504907136, 20540521216,
  21571083520, 22596594048, 23617052800, 24632459776, 25642814976, 26648118400, 27648370048, 28643569920, 29633718016, 30618814336,
  31598858880, 32573851648, 33543792640, 34508681856, 35468519296, 36423304960, 37373038848, 38317720960, 39257351296, 40191929856,
  41121456640, 42045931648, 42965354880, 43879726336, 44789046016, 45693313920, 46592530048, 47486694400, 48375806976, 49259867776,
  50138876800, 51012834048, 51881739520, 52745593216, 53604395136, 54458145280, 55306843648, 56150490240, 56989085056, 57822628096,
  58651119360, 59474558848, 60292946560, 61106282496, 61914566656, 62717799040, 63515979648, 64309108480, 65097185536, 65880210816,
  66658184320, 67431106048, 68198976000, 68961794176, 69719560576, 70472275200, 71219938048, 71962549120, 72700108416, 73432615936,
  74160071680, 74882475648, 75599827840, 76312128256, 77019376896, 77721573760, 78418718848, 79110812160, 79797853696, 80479843456,
  81156781440, 81828667648, 82495502080, 83157284736, 83814015616, 84465694720, 85112322048, 85753897600, 86390421376, 87021893376,
  87648313600, 88269682048, 88885998720, 89497263616, 90103476736, 90704638080, 91300747648, 91891805440, 92477811456, 93058765696,
  93634668160, 94205518848, 94771317760, 95332064896, 95887760256, 96438403840, 96983995648, 97524535680, 98060023936, 98590460416,
  99115845120, 99636178048, 100151459200, 100661688576, 101166866176, 101666992000, 102162066048, 102652088320, 103137058816, 103616977536,
  104091844480, 104561659648, 105026423040, 105486134656, 105940794496, 106390402560, 106834958848, 107274463360, 107708916096, 108138317056,
  108562666240, 108981963648, 109396209280, 109805403136, 110209545216, 110608635520, 111002674048, 111391660800, 111775595776, 112154478976,
  112528310400, 112897090048, 113260817920, 113619494016, 113973118336, 114321690880, 114665211648, 115003680640, 115337097856, 115665463296,
  115988776960, 116307038848, 116620248960, 116928407296, 117231513856, 117529568640, 117822571648, 118110522880, 118393422336, 118671270016,
  118944065920, 119211810048, 119474502400, 119732142976, 119984731776, 120232268800, 120474754048, 120712187520, 120944569216, 121171899136,
  121394177280, 121611403648, 121823578240, 122030701056, 122232772096, 122429791360, 122621758848, 122808674560, 122990538496, 123167350656,
  123339111040, 123505819648, 123667476480, 123824081536, 123975634816, 124122136320, 124263586048, 124399984000, 124531330176, 124657624576,
  124778867200, 124895058048, 125006197120, 125112284416, 125213319936, 125309303680, 125400235648, 125486115840, 125566944256, 125642720896,
  125713445760, 125779118848, 125839740160, 125895309696, 125945827456, 125991293440, 126031707648, 126067070080, 126097380736, 126122639616,
  126142846720, 126158002048, 126168105600, 126173157376, 126173157376, 126168105600, 126158002048, 126142846720, 126122639616, 126097380736,
  126067070080, 126031707648, 125991293440, 125945827456, 125895309696, 125839740160, 125779118848, 125713445760, 125642720896, 125566944256,
  125486115840, 125400235648, 125309303680, 125213319936, 125112284416, 125006197120, 124895058048, 124778867200, 124657624576, 124531330176,
  124399984000, 124263586048, 124122136320, 123975634816, 123824081536, 123667476480, 123505819648, 123339111040, 123167350656, 122990538496,
  122808674560, 122621758848, 122429791360, 122232772096, 122030701056, 121823578240, 121611403648, 121394177280, 121171899136, 120944569216,
  120712187520, 120474754048, 120232268800, 119984731776, 119732142976, 119474502400, 119211810048, 118944065920, 118671270016, 118393422336,
  118110522880, 117822571648, 117529568640, 117231513856, 116928407296, 116620248960, 116307038848, 115988776960, 115665463296, 115337097856,
  115003680640, 114665211648, 114321690880, 113973118336, 113619494016, 113260817920, 112897090048, 112528310400, 112154478976, 111775595776,
  111391660800, 111002674048, 110608635520, 110209545216, 109805403136, 109396209280, 108981963648, 108562666240, 108138317056, 107708916096,
  107274463360, 106834958848, 106390402560, 105940794496, 105486134656, 105026423040, 104561659648, 104091844480, 103616977536, 103137058816,
  102652088320, 102162066048, 101666992000, 101166866176, 100661688576, 100151459200, 99636178048, 99115845120, 98590460416, 98060023936,
  97524535680, 96983995648, 96438403840, 95887760256, 95332064896, 94771317760, 94205518848, 93634668160, 93058765696, 92477811456,
  91891805440, 91300747648, 90704638080, 90103476736, 89497263616, 88885998720, 88269682048, 87648313600, 87021893376, 86390421376,
  85753897600, 85112322048, 84465694720, 83814015616, 83157284736, 82495502080, 81828667648, 81156781440, 80479843456, 79797853696,
  79110812160, 78418718848, 77721573760, 77019376896, 76312128256, 75599827840, 74882475648, 74160071680, 73432615936, 72700108416,
  71962549120, 71219938048, 70472275200, 69719560576, 68961794176, 68198976000, 67431106048, 66658184320, 65880210816, 65097185536,
  64309108480, 63515979648, 62717799040, 61914566656, 61106282496, 60292946560, 59474558848, 58651119360, 57822628096, 56989085056,
  56150490240, 55306843648, 54458145280, 53604395136, 52745593216, 51881739520, 51012834048, 50138876800, 49259867776, 48375806976,
  47486694400, 46592530048, 45693313920, 44789046016, 43879726336, 42965354880, 42045931648, 41121456640, 40191929856, 39257351296,
  38317720960, 37373038848, 36423304960, 35468519296, 34508681856, 33543792640, 32573851648, 31598858880, 30618814336, 29633718016,
  28643569920, 27648370048, 26648118400, 25642814976, 24632459776, 23617052800, 22596594048, 21571083520, 20540521216, 19504907136,
  18464241280, 17418523648, 16367754240, 15311933056, 14251060096, 13185135360, 12114158848, 11038130560, 9957050496, 8870918656,
  7779735040, 6683499648, 5582212480, 4475873536, 3364482816, 2248040320, 1126546048, 0]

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
[0, 161715696, 322712152, 482989406, 642547498, 801386467, 959506354, 1116907198, 1273589039, 1429551917,
  1584795872, 1739320943, 1893127168, 2046214587, 2198583237, 2350233155, 2501164377, 2651376939, 2800870874, 2949646216,
  3097702996, 3245041244, 3391660989, 3537562257, 3682745072, 3827209457, 3970955432, 4113983015, 4256292221, 4397883062,
  4538755547, 4678909682, 4818345470, 4957062910, 5095061997, 5232342721, 5368905070, 5504749026, 5639874566, 5774281662,
  5907970282, 6040940386, 6173191930, 6304724862, 6435539125, 6565634654, 6695011377, 6823669214, 6951608076, 7078827867,
  7205328480, 7331109800, 7456171700, 7580514042, 7704136678, 7827039447, 7949222174, 8070684670, 8191426731, 8311448137,
  8430748650, 8549328049, 8667186132, 8784322715, 8900737629, 9016430722, 9131401857, 9245650919, 9359177802, 9471982415,
  9584064682, 9695424540, 9806061942, 9915976852, 10025169247, 10133639118, 10241386467, 10348411308, 10454713665, 10560293575,
  10665151084, 10769286249, 10872699137, 10975389823, 11077358392, 11178604938, 11279129563, 11378932377, 11478013498, 11576373050,
  11674011165, 11770927981, 11867123643, 11962598301, 12057352112, 12151385236, 12244697839, 12337290091, 12429162166, 12520314242,
  12610746501, 12700459133, 12789452339, 12877726323, 12965281289, 13052117444, 13138234992, 13223634141, 13308315096, 13392278062,
  13475523249, 13558050865, 13639861116, 13720954206, 13801330335, 13880989701, 13959932498, 14038158918, 14115669148, 14192463372,
  14268541767, 14343904507, 14418551759, 14492483686, 14565700445, 14638202185, 14709989052, 14781061185, 14851418715, 14921061765,
  14989990448, 15058204869, 15125705122, 15192491293, 15258563456, 15323921674, 15388565998, 15452496468, 15515713112, 15578215944,
  15640004965, 15701080163, 15761441512, 15821088970, 15880022478, 15938241963, 15995747333, 16052538479, 16108615274, 16163977572,
  16218625207, 16272557994, 16325775725, 16378278171, 16430065080, 16481136177, 16531491162, 16581129709, 16630051466, 16678256054,
  16725743064, 16772512059, 16818562570, 16863894098, 16908506108, 16952398031, 16995569261, 17038019153, 17079747023, 17120752143,
  17161033743, 17200591005, 17239423064, 17277529004, 17314907853, 17351558582, 17387480103, 17422671262, 17457130836, 17490857529,
  17523849967, 17556106691, 17587626149, 17618406691, 17648446555, 17677743860, 17706296588, 17734102571, 17761159464, 17787464712,
  17813020438, 17837828810, 17861891877, 17885211524, 17907789684, 17929628253, 17950729810, 17971095574, 17990727371, 18009626990,
  18027796183, 18045236665, 18061950113, 18077938167, 18093202430, 18107744422, 18121565671, 18134667667, 18147051862, 18158719671,
  18169672471, 18179911553, 18189438217, 18198253727, 18206359306, 18213756140, 18220445326, 18226427972, 18231705147, 18236277881,
  18240147164, 18243313947, 18245779141, 18247543615, 18248608147, 18248973526, 18248640500, 18247609778, 18245882025, 18243457864,
  18240338553, 18236525865, 18232020164, 18226821887, 18220931309, 18214348663, 18207074254, 18199108223, 18190450665, 18181102360,
  18171063304, 18160333445, 18148912683, 18136800870, 18123997808, 18110503250, 18096317028, 18081438792, 18065868139, 18049604612,
  18032647839, 18014997255, 17996652237, 17977612250, 17957876557, 17937444804, 17916316279, 17894490059, 17871965159, 17848740529,
  17824815055, 17800187716, 17774857263, 17748822375, 17722081662, 17694633661, 17666477006, 17637610081, 17608031190, 17577738558,
  17546730589, 17515005476, 17482560924, 17449394965, 17415505445, 17380889940, 17345546244, 17309471704, 17272663961, 17235120102,
  17196837399, 17157812923, 17118043608, 17077526290, 17036257641, 16994234164, 16951452243, 16907908108, 16863597829, 16818517324,
  16772662295, 16726028444, 16678611083, 16630405313, 16581406015, 16531607835, 16481005166, 16429592139, 16377362594, 16324310069,
  16270427773, 16215708648, 16160145138, 16103729268, 16046452611, 15988306238, 15929280668, 15869365813, 15808550905, 15746824446,
  15684174018, 15620586214, 15556046485, 15490538933, 15424046072, 15356548461, 15288024256, 15218448546, 15147791635, 15076659075,
  15005058789, 14932977398, 14860395918, 14787322290, 14713753633, 14639780643, 14565229019, 14490179048, 14414627717, 14338571974,
  14262008724, 14184934828, 14107347105, 14029242328, 13950611322, 13871456675, 13791775019, 13711562936, 13630816959, 13549533569,
  13467703003, 13385327834, 13302404381, 13218928918, 13134897637, 13050300215, 12965139213, 12879410666, 12793110518, 12706234661,
  12618778920, 12530739051, 12442110739, 12352882669, 12263057314, 12172630136, 12081596516, 11989951755, 11897691070, 11804897368,
  11711639027, 11617734709, 11523194026, 11427996699, 11332137228, 11235625400, 11138440127, 11040575615, 10942120981, 10842975033,
  10743131590, 10642584376, 10541326954, 10439352767, 10336655139, 10233244367, 10129096288, 10024203781, 9918559530, 9812174090,
  9705021781, 9597094812, 9488403892, 9378922083, 9268698578, 9157686518, 9045857647, 8933202960, 8819713179, 8705378808,
  8590210957, 8474178715, 8357271801, 8239479673, 8120791452, 8001218448, 7880726648, 7759304196, 7636938903, 7513652510,
  7389415868, 7264163594, 7137936237, 7010707323, 6882439738, 6753159341, 6622805972, 6491415055, 6358912195, 6225318593,
  6090605457, 5954751964, 5817742205, 5679551906, 5540155589, 5399534358, 5257664578, 5114521749, 4970082147, 4824313461,
  4677211655, 4528721398, 4378810861, 4227446486, 4074592539, 3920210825, 3764261564, 3606701202, 3447484312, 3286561557,
  3123891489, 2959402246, 2793032028, 2624713807, 2454374062, 2281932103, 2107299504, 1930377704, 1751061143, 1569218726,
  1384709489, 1197371328, 1007014658, 813416959, 616306569, 415351711, 210131918, 0]

private def eVec130 : List Nat :=
[0, 10925330, 21801602, 32628455, 43405535, 54132488, 64808968, 75434631, 86009139, 96532156,
  107003351, 117422397, 127788973, 138102758, 148363440, 158570707, 168724253, 178823775, 188868976, 198859560,
  208795239, 218675724, 228500735, 238269992, 247983220, 257640150, 267240515, 276784051, 286270501, 295699608,
  305071121, 314384793, 323640380, 332837643, 341976345, 351056254, 360077141, 369038781, 377940953, 386783440,
  395566027, 404288503, 412950664, 421552304, 430093225, 438573231, 446992130, 455349731, 463645851, 471880307,
  480052921, 488163517, 496211924, 504197974, 512121502, 519982347, 527780349, 535515356, 543187215, 550795778,
  558340899, 565822441, 573240270, 580594259, 587884285, 595110234, 602271995, 609369464, 616402539, 623371129,
  630275143, 637114499, 643889117, 650598924, 657243852, 663823837, 670338820, 676788747, 683173569, 689493240,
  695747721, 701936975, 708060972, 714119685, 720113090, 726041169, 731903907, 737701296, 743433327, 749099999,
  754701313, 760237275, 765707894, 771113183, 776453158, 781727840, 786937253, 792081423, 797160382, 802174164,
  807122805, 812006348, 816824835, 821578313, 826266834, 830890450, 835449218, 839943196, 844372448, 848737039,
  853037035, 857272509, 861443533, 865550183, 869592539, 873570682, 877484695, 881334666, 885120683, 888842837,
  892501222, 896095934, 899627072, 903094735, 906499028, 909840055, 913117922, 916332740, 919484619, 922573673,
  925600017, 928563768, 931465046, 934303971, 937080666, 939795256, 942447868, 945038628, 947567668, 950035119,
  952441113, 954785786, 957069273, 959291713, 961453245, 963554010, 965594149, 967573807, 969493128, 971352259,
  973151348, 974890543, 976569995, 978189855, 979750275, 981251411, 982693415, 984076446, 985400659, 986666214,
  987873268, 989021984, 990112522, 991145045, 992119715, 993036697, 993896155, 994698257, 995443169, 996131057,
  996762092, 997336441, 997854276, 998315766, 998721083, 999070399, 999363887, 999601721, 999784074, 999911121,
  999983038, 1000000000, 999962184, 999869767, 999722926, 999521839, 999266686, 998957643, 998594892, 998178612,
  997709214, 997187108, 996612698, 995986387, 995308575, 994579657, 993800026, 992970073, 992090185, 991160746,
  990182137, 989154736, 988078918, 986955056, 985783521, 984564677, 983298889, 981986519, 980627925, 979223461,
  977773482, 976278337, 974738373, 973153936, 971525367, 969853006, 968137190, 966378253, 964576527, 962732341,
  960846021, 958917892, 956948275, 954937489, 952885852, 950793677, 948661275, 946488958, 944277031, 942025799,
  939735565, 937406629, 935039288, 932633838, 930190572, 927709780, 925191752, 922636774, 920045131, 917417103,
  914752971, 912053014, 909317505, 906546720, 903740928, 900900400, 898025403, 895116202, 892173059, 889196237,
  886185994, 883142587, 880066271, 876957300, 873815924, 870642393, 867436955, 864199854, 860931334, 857631637,
  854301004, 850939670, 847547874, 844125849, 840673828, 837192041, 833680717, 830140085, 826570368, 822971791,
  819344576, 815688943, 812005111, 808293297, 804553715, 800786580, 796992103, 793170496, 789321965, 785446719,
  781544963, 777616902, 773662736, 769682668, 765676896, 761645618, 757589030, 753507327, 749400703, 745269349,
  741113454, 736933209, 732728799, 728500412, 724248231, 719972440, 715673220, 711350752, 707005213, 702636783,
  698245636, 693831948, 689395891, 684937639, 680457361, 675955228, 671431406, 666886064, 662319367, 657731478,
  653122561, 648492778, 643842289, 639171254, 634479830, 629768175, 625036443, 620284790, 615513369, 610741948,
  605970527, 601199106, 596427685, 591656264, 586884843, 582113422, 577342001, 572570580, 567799159, 563027738,
  558256317, 553484896, 548713475, 543942054, 539170633, 534399212, 529627791, 524856370, 520084949, 515313528,
  510542107, 505770686, 500999265, 496227844, 491456423, 486685002, 481913581, 477142160, 472370739, 467599318,
  462827897, 458056476, 453285055, 448513634, 443742213, 438970792, 434199371, 429427950, 424656529, 419885108,
  415113687, 410342266, 405570845, 400799424, 396028003, 391256582, 386485161, 381713740, 376942319, 372170898,
  367399477, 362628056, 357856635, 353085214, 348313793, 343542372, 338770951, 333999530, 329228109, 324456688,
  319685267, 314913846, 310142425, 305371004, 300599583, 295828162, 291056741, 286285320, 281513898, 276742476,
  271971054, 267199632, 262428210, 257656788, 252885366, 248113944, 243342522, 238571100, 233799678, 229028256,
  224256834, 219485412, 214713990, 209942568, 205171146, 200399724, 195628302, 190856880, 186085458, 181314036,
  176542614, 171771192, 166999770, 162228348, 157456926, 152685504, 147914082, 143142660, 138371238, 133599816,
  128828394, 124056972, 119285550, 114514128, 109742706, 104971284, 100199862, 95428440, 90657018, 85885596,
  81114174, 76342752, 71571330, 66799908, 62028486, 57257064, 52485642, 47714220, 42942798, 38171376,
  33399954, 28628532, 23857110, 19085688, 14314266, 9542844, 4771422, 0]

private def u130 : List Nat :=
[0, 161715697, 322712153, 482989407, 642547499, 801386468, 959506355, 1116907199, 1273589040, 1429551918,
  1584795873, 1739320944, 1893127169, 2046214588, 2198583238, 2350233156, 2501164378, 2651376940, 2800870875, 2949646217,
  3097702997, 3245041245, 3391660990, 3537562258, 3682745073, 3827209458, 3970955433, 4113983016, 4256292222, 4397883063,
  4538755548, 4678909683, 4818345471, 4957062911, 5095061998, 5232342722, 5368905071, 5504749027, 5639874567, 5774281663,
  5907970283, 6040940387, 6173191931, 6304724863, 6435539126, 6565634655, 6695011378, 6823669215, 6951608077, 7078827868,
  7205328481, 7331109801, 7456171701, 7580514044, 7704136680, 7827039449, 7949222176, 8070684672, 8191426733, 8311448139,
  8430748652, 8549328051, 8667186134, 8784322717, 8900737631, 9016430724, 9131401859, 9245650921, 9359177804, 9471982417,
  9584064684, 9695424542, 9806061944, 9915976854, 10025169249, 10133639120, 10241386469, 10348411310, 10454713667, 10560293577,
  10665151086, 10769286251, 10872699139, 10975389825, 11077358394, 11178604940, 11279129565, 11378932379, 11478013500, 11576373052,
  11674011167, 11770927983, 11867123645, 11962598303, 12057352114, 12151385238, 12244697841, 12337290093, 12429162168, 12520314244,
  12610746503, 12700459135, 12789452341, 12877726325, 12965281291, 13052117446, 13138234994, 13223634143, 13308315098, 13392278064,
  13475523251, 13558050867, 13639861118, 13720954208, 13801330337, 13880989703, 13959932500, 14038158920, 14115669150, 14192463374,
  14268541769, 14343904509, 14418551761, 14492483688, 14565700447, 14638202187, 14709989054, 14781061187, 14851418717, 14921061767,
  14989990450, 15058204871, 15125705124, 15192491295, 15258563458, 15323921676, 15388566000, 15452496470, 15515713114, 15578215946,
  15640004967, 15701080165, 15761441514, 15821088972, 15880022480, 15938241965, 15995747335, 16052538481, 16108615276, 16163977574,
  16218625209, 16272557996, 16325775727, 16378278173, 16430065082, 16481136179, 16531491164, 16581129711, 16630051468, 16678256056,
  16725743066, 16772512061, 16818562572, 16863894100, 16908506110, 16952398033, 16995569263, 17038019155, 17079747025, 17120752145,
  17161033745, 17200591007, 17239423066, 17277529006, 17314907855, 17351558584, 17387480105, 17422671264, 17457130838, 17490857531,
  17523849969, 17556106693, 17587626151, 17618406693, 17648446557, 17677743862, 17706296590, 17734102573, 17761159466, 17787464714,
  17813020440, 17837828812, 17861891879, 17885211526, 17907789686, 17929628255, 17950729812, 17971095576, 17990727373, 18009626992,
  18027796185, 18045236667, 18061950115, 18077938169, 18093202432, 18107744424, 18121565673, 18134667669, 18147051864, 18158719673,
  18169672473, 18179911555, 18189438219, 18198253729, 18206359308, 18213756142, 18220445328, 18226427974, 18231705149, 18236277883,
  18240147166, 18243313949, 18245779143, 18247543617, 18248608149, 18248973528, 18248640502, 18247609780, 18245882027, 18243457866,
  18240338555, 18236525867, 18232020166, 18226821889, 18220931311, 18214348665, 18207074256, 18199108225, 18190450667, 18181102362,
  18171063306, 18160333447, 18148912685, 18136800872, 18123997810, 18110503252, 18096317030, 18081438794, 18065868141, 18049604614,
  18032647841, 18014997257, 17996652239, 17977612252, 17957876559, 17937444806, 17916316281, 17894490061, 17871965161, 17848740531,
  17824815057, 17800187718, 17774857265, 17748822377, 17722081664, 17694633663, 17666477008, 17637610083, 17608031192, 17577738560,
  17546730591, 17515005478, 17482560926, 17449394967, 17415505447, 17380889942, 17345546246, 17309471706, 17272663963, 17235120104,
  17196837401, 17157812925, 17118043610, 17077526292, 17036257643, 16994234166, 16951452245, 16907908110, 16863597831, 16818517326,
  16772662297, 16726028446, 16678611085, 16630405315, 16581406017, 16531607837, 16481005168, 16429592141, 16377362596, 16324310071,
  16270427775, 16215708650, 16160145140, 16103729270, 16046452613, 15988306240, 15929280670, 15869365815, 15808550907, 15746824448,
  15684174020, 15620586216, 15556046487, 15490538935, 15424046074, 15356548463, 15288024258, 15218448548, 15147791637, 15076659077,
  15005058791, 14932977400, 14860395920, 14787322292, 14713753635, 14639780645, 14565229021, 14490179050, 14414627719, 14338571976,
  14262008726, 14184934830, 14107347107, 14029242330, 13950611324, 13871456677, 13791775021, 13711562938, 13630816961, 13549533571,
  13467703005, 13385327836, 13302404383, 13218928919, 13134897638, 13050300216, 12965139214, 12879410667, 12793110519, 12706234662,
  12618778921, 12530739052, 12442110740, 12352882670, 12263057315, 12172630137, 12081596517, 11989951756, 11897691071, 11804897369,
  11711639028, 11617734710, 11523194027, 11427996700, 11332137229, 11235625401, 11138440128, 11040575616, 10942120982, 10842975034,
  10743131591, 10642584377, 10541326955, 10439352768, 10336655140, 10233244368, 10129096289, 10024203782, 9918559531, 9812174091,
  9705021782, 9597094813, 9488403893, 9378922084, 9268698579, 9157686519, 9045857648, 8933202961, 8819713180, 8705378809,
  8590210958, 8474178716, 8357271802, 8239479674, 8120791453, 8001218449, 7880726649, 7759304197, 7636938904, 7513652511,
  7389415869, 7264163595, 7137936238, 7010707324, 6882439739, 6753159342, 6622805973, 6491415056, 6358912196, 6225318594,
  6090605458, 5954751965, 5817742206, 5679551907, 5540155590, 5399534359, 5257664579, 5114521750, 4970082148, 4824313462,
  4677211656, 4528721399, 4378810862, 4227446487, 4074592540, 3920210826, 3764261565, 3606701203, 3447484313, 3286561558,
  3123891490, 2959402247, 2793032029, 2624713808, 2454374063, 2281932104, 2107299505, 1930377705, 1751061144, 1569218727,
  1384709490, 1197371329, 1007014659, 813416960, 616306570, 415351712, 210131919, 0]

private def c172_m0 : List Nat :=
[0, 133829435, 267068721, 399717982, 531777341, 663246921, 794126844, 924417230, 1054118199, 1183229870,
  1311752359, 1439685782, 1567030253, 1693785884, 1819952785, 1945531064, 2070520827, 2194922181, 2318735234, 2441960093,
  2564596862, 2686645640, 2808106523, 2928979604, 3049264972, 3168962711, 3288072905, 3406595633, 3524530970, 3641878985,
  3758639742, 3874813302, 3990399718, 4105399039, 4219811310, 4333636568, 4446874844, 4559526165, 4671590551, 4783068014,
  4893958562, 5004262194, 5113978905, 5223108684, 5331651510, 5439607356, 5546976186, 5653757956, 5759952615, 5865560101,
  5970580345, 6075013268, 6178858782, 6282116789, 6384787181, 6486869840, 6588364637, 6689271434, 6789590082, 6889320419,
  6988462272, 7087015455, 7184979770, 7282355007, 7379140942, 7475337338, 7570943943, 7665960491, 7760386702, 7854222279,
  7947466911, 8040120269, 8132182008, 8223651766, 8314529162, 8404813797, 8494505252, 8583603088, 8672106847, 8760016049,
  8847330191, 8934048748, 9020171169, 9105696880, 9190625279, 9274955737, 9358687597, 9441820171, 9524352742, 9606284559,
  9687614835, 9768342749, 9848467440, 9927988006, 10006903502, 10085212937, 10162915272, 10240009413, 10316494210, 10392368451,
  10467630856, 10542280071, 10616314660, 10689733093, 10762533734, 10834714818, 10906277712, 10977223766, 11047554312, 11117270663,
  11186374474, 11254867547, 11322751125, 11390026435, 11456694659, 11522756988, 11588214594, 11653068632, 11717320240, 11780970511,
  11844020547, 11906471432, 11968324232, 12029579995, 12090239725, 12150304382, 12209774961, 12268652493, 12326937883, 12384631990,
  12441735766, 12498250116, 12554175955, 12609514318, 12664266027, 12718431858, 12772012596, 12825009065, 12877422012, 12929252168,
  12980500244, 13031166932, 13081252907, 13130758853, 13179685436, 13228033273, 13275802962, 13322995113, 13369610316, 13415649205,
  13461112331, 13506000132, 13550313089, 13594051665, 13637216846, 13679808599, 13721827360, 13763273542, 13804147540, 13844449727,
  13884180458, 13923340065, 13961928860, 13999947100, 14037395056, 14074272977, 14110581091, 14146319605, 14181488703, 14216088513,
  14250119175, 14283580809, 14316473511, 14348797355, 14380552354, 14411738537, 14442355908, 14472404449, 14501884117, 14530794846,
  14559136545, 14586909098, 14614112325, 14640746060, 14666810113, 14692304268, 14717228282, 14741581886, 14765365294, 14788579117,
  14811222909, 14833296281, 14854798728, 14875729717, 14896088775, 14915875309, 14935088695, 14953728831, 14971795028, 14989286564,
  15006202686, 15022542606, 15038305504, 15053490525, 15068096879, 15082123640, 15095569847, 15108434501, 15120716670, 15132415278,
  15143529211, 15154057422, 15163998715, 15173352186, 15182116664, 15190290820, 15197873282, 15204862630, 15211257397, 15217056191,
  15222257446, 15226859547, 15230860826, 15234259561, 15237054107, 15239242631, 15240823239, 15241793980, 15242153039, 15241898442,
  15241027848, 15239539162, 15237430150, 15234698374, 15231341561, 15227357100, 15222742602, 15217495259, 15211612402, 15205091211,
  15197928760, 15190122048, 15181667950, 15172563211, 15162804485, 15152388306, 15141311088, 15129569127, 15117158551, 15104075488,
  15090315766, 15075875052, 15060748843, 15044932453, 15028421002, 15011209406, 14993292357, 14974664313, 14955319477, 14935251843,
  14914455023, 14892922304, 14870646622, 14847620526, 14823836138, 14799285109, 14773958565, 14747847066, 14720940463, 14693227843,
  14664697408, 14635336323, 14605130524, 14574064436, 14542120627, 14509279278, 14475516550, 14441369457, 14406836294, 14371915330,
  14336604825, 14300964618, 14265021955, 14228682415, 14191944195, 14154801206, 14117255873, 14079306337, 14040950718, 14002187115,
  13963009221, 13923419487, 13883415952, 13842996635, 13802159534, 13760898103, 13719205713, 13677089407, 13634556310, 13591585812,
  13548171054, 13504328584, 13460051509, 13415342369, 13370222854, 13324657188, 13278638226, 13232168461, 13185255320, 13137886599,
  13090059867, 13041772655, 12993022486, 12943806840, 12894128272, 12843984233, 12793366969, 12742273824, 12690707386, 12638664966,
  12586154484, 12533162559, 12479670203, 12425685356, 12371205134, 12316320229, 12260856338, 12204893744, 12148429433, 12091460348,
  12033983392, 11975995423, 11917493256, 11858473661, 11798927461, 11738857239, 11678259624, 11617131195, 11555468482, 11493267961,
  11430519867, 11367226768, 11303384979, 11238990771, 11174040332, 11108523335, 11042442336, 10975793366, 10908572366, 10840775223,
  10772397757, 10703435721, 10633884793, 10563733655, 10492984775, 10421633610, 10349675536, 10277105848, 10203919760, 10130200172,
  10056015456, 9981184269, 9905716217, 9829591016, 9752803159, 9675362427, 9597247726, 9518453256, 9439068127, 9358991139,
  9278216106, 9196736743, 9114546607, 9031639133, 8948007637, 8863662408, 8778579276, 8692751111, 8606170588, 8518848253,
  8430758416, 8341893278, 8252263538, 8161842248, 8070678590, 7978725695, 7885955296, 7792358377, 7697925648, 7602647600,
  7506535331, 7409557917, 7311705063, 7212966214, 7113330476, 7012809145, 6911368191, 6808995742, 6705679593, 6601441468,
  6496252198, 6390046382, 6282864548, 6174680202, 6065456209, 5955218404, 5843906604, 5731556208, 5618092794, 5503537536,
  5387861613, 5271044172, 5153069271, 5033912602, 4913548651, 4791958484, 4669118425, 4545003931, 4419591231, 4292847966,
  4164770046, 4035302083, 3904412187, 3772066734, 3638229918, 3502863467, 3365927516, 3227378417, 3087170642, 2945254739,
  2801589136, 2656101830, 2508730863, 2359409028, 2208062599, 2054610650, 1898964480, 1741025203, 1580686867, 1417817900,
  1252276741, 1083900519, 912498626, 737847108, 559672156, 377638411, 191318244, 0]

private def c172_out : List Nat :=
[0, 133828357, 267066572, 399714768, 531773069, 663241597, 794120474, 924409821, 1054109758, 1183220403,
  1311741874, 1439674285, 1567017751, 1693772384, 1819938293, 1945515587, 2070504372, 2194904754, 2318716842, 2441940743,
  2564576560, 2686624393, 2808084338, 2928956488, 3049240932, 3168937754, 3288047038, 3406568863, 3524503303, 3641850428,
  3758610303, 3874782987, 3990368534, 4105366993, 4219778409, 4333602818, 4446840253, 4559490740, 4671554298, 4783030941,
  4893920675, 5004223501, 5113939413, 5223068399, 5331610440, 5439565508, 5546933567, 5653714573, 5759908474, 5865515210,
  5970534711, 6074966898, 6178811682, 6282068966, 6384738642, 6486820593, 6588314689, 6689220792, 6789538753, 6889268410,
  6988409589, 7086962106, 7184925762, 7282300347, 7379085637, 7475281395, 7570887369, 7665903293, 7760328886, 7854163853,
  7947407882, 8040060644, 8132121794, 8223590970, 8314467791, 8404751857, 8494442751, 8583540033, 8672043245, 8759951907,
  8847265516, 8933983547, 9020105449, 9105630647, 9190558540, 9274888499, 9358619867, 9441751957, 9524284050, 9606215396,
  9687545209, 9768272666, 9848396907, 9927917030, 10006832090, 10085141096, 10162843008, 10239936733, 10316421121, 10392294960,
  10467556970, 10542205797, 10616240005, 10689658063, 10762458336, 10834639059, 10906201599, 10977147306, 11047477511, 11117193528,
  11186297011, 11254789763, 11322673027, 11389948029, 11456615952, 11522677986, 11588135304, 11652989060, 11717240392, 11780890393,
  11843940166, 11906390794, 11968243343, 12029498861, 12090158352, 12150222776, 12209693129, 12268570441, 12326855616, 12384549515,
  12441653088, 12498167241, 12554092889, 12609431067, 12664182597, 12718348254, 12771928824, 12824925130, 12877337921, 12929167926,
  12980415856, 13031082404, 13081168244, 13130674060, 13179600519, 13227948237, 13275717813, 13322909856, 13369524957, 13415563748,
  13461026782, 13505914496, 13550227372, 13593965871, 13637130980, 13679722667, 13721741366, 13763187492, 13804061439, 13844363580,
  13884094269, 13923253839, 13961842602, 13999860815, 14037308749, 14074186653, 14110494755, 14146233261, 14181402356, 14216002168,
  14250032837, 14283494482, 14316387200, 14348711064, 14380466088, 14411652301, 14442269706, 14472318286, 14501797997, 14530708774,
  14559050525, 14586823134, 14614026421, 14640660221, 14666724343, 14692218571, 14717142662, 14741496347, 14765279841, 14788493755,
  14811137641, 14833211111, 14854713661, 14875644757, 14896003926, 14915790575, 14935004080, 14953644339, 14971710663, 14989202330,
  15006118586, 15022458644, 15038221684, 15053406851, 15068013355, 15082040270, 15095486635, 15108351450, 15120633784, 15132332561,
  15143446666, 15153975053, 15163916526, 15173270180, 15182034845, 15190209192, 15197791848, 15204781393, 15211176361, 15216975359,
  15222176822, 15226779134, 15230780628, 15234179582, 15236974350, 15239163099, 15240743936, 15241714909, 15242074203, 15241819845,
  15240949493, 15239461053, 15237352290, 15234620766, 15231264208, 15227280005, 15222665768, 15217418689, 15211536100, 15205015180,
  15197853003, 15190046568, 15181592750, 15172488294, 15162729854, 15152313964, 15141237038, 15129495372, 15117085094, 15104002332,
  15090242914, 15075802507, 15060676607, 15044860530, 15028349395, 15011138118, 14993221390, 14974593670, 14955249160, 14935181856,
  14914385368, 14892852984, 14870577640, 14847551885, 14823767840, 14799217157, 14773890961, 14747779813, 14720873564, 14693161300,
  14664631224, 14635270500, 14605065065, 14573999344, 14542055904, 14509214927, 14475452573, 14441305854, 14406773066, 14371852477,
  14336542347, 14300902515, 14264960226, 14228621060, 14191883214, 14154740599, 14117195641, 14079246480, 14040891235, 14002128006,
  13962950486, 13923361126, 13883357966, 13842939023, 13802102296, 13760841240, 13719149224, 13677033292, 13634500570, 13591530446,
  13548116062, 13504273966, 13459997265, 13415288499, 13370169358, 13324604066, 13278585479, 13232116088, 13185203322, 13137834975,
  13090008617, 13041721779, 12992971984, 12943756713, 12894078519, 12843934854, 12793317964, 12742225193, 12690659129, 12638617083,
  12586106976, 12533115425, 12479623443, 12425638970, 12371159122, 12316274591, 12260811074, 12204848854, 12148384917, 12091416206,
  12033939624, 11975952029, 11917450236, 11858431015, 11798885189, 11738815341, 11678218100, 11617090045, 11555427706, 11493227559,
  11430479839, 11367187114, 11303345699, 11238951865, 11174001800, 11108485177, 11042404552, 10975755956, 10908535330, 10840738561,
  10772361469, 10703399807, 10633849254, 10563698490, 10492949984, 10421599193, 10349641493, 10277072179, 10203886465, 10130167251,
  10055982910, 9981152097, 9905684419, 9829559592, 9752772109, 9675331751, 9597217424, 9518423328, 9439038573, 9358961960,
  9278187301, 9196708313, 9114518551, 9031611451, 8947980329, 8863635474, 8778552716, 8692724925, 8606144776, 8518822815,
  8430733352, 8341868588, 8252239222, 8161818306, 8070655022, 7978702501, 7885932476, 7792335931, 7697903576, 7602625903,
  7506514009, 7409536969, 7311684489, 7212946015, 7113310651, 7012789694, 6911349114, 6808977039, 6705661264, 6601423513,
  6496234617, 6390029175, 6282847715, 6174663743, 6065440124, 5955202693, 5843891267, 5731541245, 5618078205, 5503523321,
  5387847772, 5271030705, 5153056178, 5033899883, 4913536307, 4791946514, 4669106829, 4544992709, 4419580384, 4292837493,
  4164759947, 4035292358, 3904402836, 3772057757, 3638221315, 3502855238, 3365919661, 3227370936, 3087163535, 2945248006,
  2801582777, 2656095845, 2508725252, 2359403791, 2208057736, 2054606161, 1898960365, 1741021462, 1580683500, 1417814907,
  1252274122, 1083898274, 912496755, 737845611, 559671034, 377637663, 191317870, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 447 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 317 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 84072138 84723860 1000000 tailC_130_1024 317 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 192063106135 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    192063106135 * 651722 ^ 60 ≤ 2 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 447, (runPrimalTours 447 130 1024 60 (gsInitList180 447)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 447) (b := 130) (epsP := 1024) (s_sub_b := 317) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 84072138) (bp := 84723860) (p := 651722) (q := 1000000)
    (D := 1000000000) (A := 192063106135) (B := 2) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 447 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 275) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 447 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 275) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 447 172 44000 22 u130 = c172_out := by
  have ha0 : runPrimalTours 447 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 447 172 44000 22 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 447 172 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 447 172 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 447 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 447 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 447 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 133828355 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 447 W14_D_FIN W14_EPS_172 (runCone 447 w14OuterCone c172_out) = 133828355 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 133828355 D24 (539698 * 539698) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 447 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 447 447 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 447 447 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 447, (gsSchedUQ24_180 447 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 447 w14OuterStages = (runPrimalTours 447 172 W14_EPS_172 22 (runPrimalTours 447 130 W14_EPS_PRE 60 (gsInitList180 447))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 447 w14OuterStages = (runPrimalTours 447 172 44000 22 (runPrimalTours 447 130 1024 60 (gsInitList180 447))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 447 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 447) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 447) (le_refl 447)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 447) (le_refl 447)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 133828355 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 447 W14_D_FIN W14_EPS_172
            (runCone 447 w14OuterCone (gsSchedUQ24_180 447 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 447 W14_D_FIN W14_EPS_172 (runCone 447 w14OuterCone c172_out) := hmono_n
      _ = 133828355 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((133828355 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((539698 * 539698 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
