import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 343` Hermite Multiplier (`gamma = 21895331 / 1000000 = 21.895331`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `103558151` (`gamma_exact = 21.895331 <= 21.895331`).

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
def W14_GAMMA_NUM : Nat := 21895331
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 863853696, 1722655616, 2576405760, 3425104128, 4268750720, 5107345536, 5940888576, 6769379840, 7592819328,
  8411207040, 9224542976, 10032827136, 10836059520, 11634240128, 12427368960, 13215446016, 13998471296, 14776444800, 15549366528,
  16317236480, 17080054656, 17837821056, 18590535680, 19338198528, 20080809600, 20818368896, 21550876416, 22278332160, 23000736128,
  23718088320, 24430388736, 25137637376, 25839834240, 26536979328, 27229072640, 27916114176, 28598103936, 29275041920, 29946928128,
  30613762560, 31275545216, 31932276096, 32583955200, 33230582528, 33872158080, 34508681856, 35140153856, 35766574080, 36387942528,
  37004259200, 37615524096, 38221737216, 38822898560, 39419008128, 40010065920, 40596071936, 41177026176, 41752928640, 42323779328,
  42889578240, 43450325376, 44006020736, 44556664320, 45102256128, 45642796160, 46178284416, 46708720896, 47234105600, 47754438528,
  48269719680, 48779949056, 49285126656, 49785252480, 50280326528, 50770348800, 51255319296, 51735238016, 52210104960, 52679920128,
  53144683520, 53604395136, 54059054976, 54508663040, 54953219328, 55392723840, 55827176576, 56256577536, 56680926720, 57100224128,
  57514469760, 57923663616, 58327805696, 58726896000, 59120934528, 59509921280, 59893856256, 60272739456, 60646570880, 61015350528,
  61379078400, 61737754496, 62091378816, 62439951360, 62783472128, 63121941120, 63455358336, 63783723776, 64107037440, 64425299328,
  64738509440, 65046667776, 65349774336, 65647829120, 65940832128, 66228783360, 66511682816, 66789530496, 67062326400, 67330070528,
  67592762880, 67850403456, 68102992256, 68350529280, 68593014528, 68830448000, 69062829696, 69290159616, 69512437760, 69729664128,
  69941838720, 70148961536, 70351032576, 70548051840, 70740019328, 70926935040, 71108798976, 71285611136, 71457371520, 71624080128,
  71785736960, 71942342016, 72093895296, 72240396800, 72381846528, 72518244480, 72649590656, 72775885056, 72897127680, 73013318528,
  73124457600, 73230544896, 73331580416, 73427564160, 73518496128, 73604376320, 73685204736, 73760981376, 73831706240, 73897379328,
  73958000640, 74013570176, 74064087936, 74109553920, 74149968128, 74185330560, 74215641216, 74240900096, 74261107200, 74276262528,
  74286366080, 74291417856, 74291417856, 74286366080, 74276262528, 74261107200, 74240900096, 74215641216, 74185330560, 74149968128,
  74109553920, 74064087936, 74013570176, 73958000640, 73897379328, 73831706240, 73760981376, 73685204736, 73604376320, 73518496128,
  73427564160, 73331580416, 73230544896, 73124457600, 73013318528, 72897127680, 72775885056, 72649590656, 72518244480, 72381846528,
  72240396800, 72093895296, 71942342016, 71785736960, 71624080128, 71457371520, 71285611136, 71108798976, 70926935040, 70740019328,
  70548051840, 70351032576, 70148961536, 69941838720, 69729664128, 69512437760, 69290159616, 69062829696, 68830448000, 68593014528,
  68350529280, 68102992256, 67850403456, 67592762880, 67330070528, 67062326400, 66789530496, 66511682816, 66228783360, 65940832128,
  65647829120, 65349774336, 65046667776, 64738509440, 64425299328, 64107037440, 63783723776, 63455358336, 63121941120, 62783472128,
  62439951360, 62091378816, 61737754496, 61379078400, 61015350528, 60646570880, 60272739456, 59893856256, 59509921280, 59120934528,
  58726896000, 58327805696, 57923663616, 57514469760, 57100224128, 56680926720, 56256577536, 55827176576, 55392723840, 54953219328,
  54508663040, 54059054976, 53604395136, 53144683520, 52679920128, 52210104960, 51735238016, 51255319296, 50770348800, 50280326528,
  49785252480, 49285126656, 48779949056, 48269719680, 47754438528, 47234105600, 46708720896, 46178284416, 45642796160, 45102256128,
  44556664320, 44006020736, 43450325376, 42889578240, 42323779328, 41752928640, 41177026176, 40596071936, 40010065920, 39419008128,
  38822898560, 38221737216, 37615524096, 37004259200, 36387942528, 35766574080, 35140153856, 34508681856, 33872158080, 33230582528,
  32583955200, 31932276096, 31275545216, 30613762560, 29946928128, 29275041920, 28598103936, 27916114176, 27229072640, 26536979328,
  25839834240, 25137637376, 24430388736, 23718088320, 23000736128, 22278332160, 21550876416, 20818368896, 20080809600, 19338198528,
  18590535680, 17837821056, 17080054656, 16317236480, 15549366528, 14776444800, 13998471296, 13215446016, 12427368960, 11634240128,
  10836059520, 10032827136, 9224542976, 8411207040, 7592819328, 6769379840, 5940888576, 5107345536, 4268750720, 3425104128,
  2576405760, 1722655616, 863853696, 0]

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
[0, 124635808, 248553010, 371751813, 494232422, 615995042, 737039883, 857367153, 976977058, 1095869801,
  1214045584, 1331504604, 1448247055, 1564273129, 1679583013, 1794176891, 1908054940, 2021217334, 2133664240, 2245395821,
  2356412234, 2466713628, 2576300149, 2685171936, 2793329120, 2900771824, 3007500161, 3113514236, 3218814143, 3323399968,
  3427271785, 3530429656, 3632873633, 3734603757, 3835620055, 3935922541, 4035511216, 4134386068, 4232547071, 4329994183,
  4426727345, 4522746484, 4618051508, 4712642308, 4806518757, 4899680709, 4992127998, 5083860439, 5174877824, 5265179924,
  5354766487, 5443637238, 5531791877, 5619230078, 5705951489, 5791955731, 5877242395, 5961811044, 6045661209, 6128792391,
  6211204055, 6292895632, 6373866516, 6454116062, 6533643586, 6612448360, 6690529614, 6767886530, 6844518243, 6920423837,
  6995602340, 7070052723, 7143773898, 7216764711, 7289023939, 7360550286, 7431342378, 7501398756, 7570717868, 7639298064,
  7707137582, 7774234540, 7840586922, 7906192559, 7971049106, 8035154008, 8098509388, 8161117414, 8222980135, 8284099436,
  8344477250, 8404115473, 8463016684, 8521182102, 8578613552, 8635312825, 8691281672, 8746521808, 8801034910, 8854822618,
  8907886535, 8960228181, 9011849084, 9062750733, 9112934582, 9162402045, 9211154499, 9259193235, 9306519553, 9353134716,
  9399039949, 9444236437, 9488725277, 9532507577, 9575584406, 9617956794, 9659625731, 9700592168, 9740857016, 9780421144,
  9819285330, 9857450363, 9894916991, 9931685923, 9967757823, 10003133316, 10037813659, 10071800625, 10105094578, 10137695955,
  10169605031, 10200822039, 10231347284, 10261180907, 10290323003, 10318774352, 10346534950, 10373604745, 10399983637, 10425671478,
  10450668070, 10474973165, 10498586597, 10521508015, 10543737016, 10565273143, 10586116024, 10606265093, 10625719729, 10644479396,
  10662543357, 10679911258, 10696582387, 10712555821, 10727830575, 10742405599, 10756279779, 10769452094, 10781921295, 10793686061,
  10804745002, 10815096655, 10824739654, 10833672383, 10841893146, 10849400167, 10856191852, 10862266393, 10867621495, 10872255190,
  10876165324, 10879349473, 10881805431, 10883530545, 10884522456, 10884778251, 10884295202, 10883070380, 10881100719, 10878383055,
  10874914060, 10870690237, 10865707970, 10859963489, 10853452864, 10846172013, 10838116638, 10829282441, 10819664734, 10809258618,
  10798058974, 10786060448, 10773257433, 10759644060, 10745214169, 10729961298, 10713878656, 10696959185, 10679195329, 10660579113,
  10641102110, 10620755391, 10599529475, 10577414274, 10554399020, 10530472215, 10505621441, 10479833291, 10453093216, 10425385318,
  10396692111, 10366994154, 10336269603, 10304493547, 10271636290, 10238303384, 10204502752, 10170221015, 10135439189, 10100165215,
  10064396212, 10028222876, 9991470906, 9954220589, 9916468912, 9878212823, 9839449226, 9800174984, 9760386914, 9720081791,
  9679250439, 9637895446, 9596013444, 9553601015, 9510654692, 9467170956, 9423140044, 9378564529, 9333440730, 9287764921,
  9241533294, 9194735526, 9147374178, 9099445284, 9050944790, 9001868587, 8952212500, 8901972285, 8851143627, 8799715211,
  8747689510, 8695061986, 8641828020, 8587982912, 8533521881, 8478527833, 8423069146, 8366964482, 8310223453, 8252825780,
  8194765963, 8136053788, 8076668168, 8016603310, 7955948330, 7894602036, 7832558247, 7769810687, 7706352918, 7642178385,
  7577280411, 7511669293, 7445320868, 7378228015, 7310383418, 7241797632, 7172444976, 7102317661, 7031426395, 6959744240,
  6887320389, 6814107983, 6740078766, 6665223733, 6589533606, 6512998889, 6435630692, 6357398104, 6278290843, 6198298369,
  6117409801, 6035636451, 5952944305, 5869321506, 5784755866, 5699269127, 5612832139, 5525379519, 5436951815, 5347522555,
  5257054624, 5165573881, 5073020166, 4979428903, 4884725697, 4788931749, 4692018267, 4593964428, 4494754322, 4394363676,
  4292767013, 4189945436, 4085875310, 3980532135, 3873892187, 3765923155, 3656621003, 3545930400, 3433819517, 3320254796,
  3205200503, 3088618443, 2970468836, 2850708127, 2729290891, 2606167789, 2481297375, 2354607785, 2226037221, 2095518654,
  1962978563, 1828336257, 1691503312, 1552381166, 1410864259, 1266821496, 1120111912, 970573405, 818016389, 662218343,
  502907607, 339752403, 172332264, 0]

private def eVec130 : List Nat :=
[0, 16117994, 32110527, 47977100, 63717229, 79330443, 94816289, 110174325, 125404126, 140505280,
  155477389, 170320068, 185032947, 199615669, 214067888, 228389275, 242579511, 256638290, 270565318, 284360315,
  298023013, 311553153, 324950492, 338214795, 351345840, 364343417, 377207326, 389937379, 402533397, 414995213,
  427322671, 439515625, 451573937, 463497483, 475286145, 486939818, 498458405, 509841818, 521089979, 532202820,
  543180280, 554022310, 564728867, 575299917, 585735437, 596035408, 606199825, 616228685, 626121998, 635879779,
  645502051, 654988848, 664340206, 673556173, 682636802, 691582153, 700392296, 709067304, 717607259, 726012250,
  734282371, 742417725, 750418419, 758284567, 766016291, 773613716, 781076976, 788406208, 795601557, 802663174,
  809591213, 816385837, 823047211, 829575508, 835970904, 842233583, 848363731, 854361540, 860227209, 865960939,
  871562936, 877033413, 882372585, 887580672, 892657900, 897604496, 902421467, 907109809, 911670512, 916104557,
  920412919, 924596564, 928656453, 932593536, 936408759, 940103059, 943677367, 947132604, 950469687, 953689526,
  956793021, 959781068, 962654555, 965414363, 968061366, 970596433, 973020424, 975334194, 977538590, 979634455,
  981622622, 983503920, 985279172, 986949193, 988514792, 989976773, 991335933, 992593063, 993748947, 994804365,
  995760089, 996616886, 997375517, 998036738, 998601297, 999069938, 999443398, 999722411, 999907703, 999999994,
  1000000000, 999908431, 999725991, 999453379, 999091289, 998640409, 998101423, 997475007, 996761834, 995962573,
  995077884, 994108426, 993054850, 991917803, 990697927, 989395860, 988012234, 986547675, 985002808, 983378249,
  981674611, 979892503, 978032528, 976095286, 974081371, 971991372, 969825874, 967585459, 965270703, 962882178,
  960420451, 957886085, 955279639, 952601667, 949852720, 947033344, 944144080, 941185465, 938158035, 935062317,
  931898837, 928668116, 925370672, 922007018, 918577663, 915083112, 911523867, 907900426, 904213283, 900462926,
  896649844, 892774518, 888837427, 884839046, 880779847, 876660297, 872480860, 868241999, 863944168, 859587823,
  855173413, 850701384, 846172181, 841586243, 836944006, 832245903, 827492364, 822683816, 817820682, 812903381,
  807932330, 802907943, 797830630, 792700798, 787518852, 782285191, 777000214, 771664315, 766277887, 760841317,
  755354992, 749819295, 744234604, 738601298, 732919750, 727238202, 721556654, 715875106, 710193558, 704512010,
  698830462, 693148914, 687467366, 681785818, 676104270, 670422722, 664741174, 659059626, 653378078, 647696530,
  642014982, 636333434, 630651886, 624970338, 619288790, 613607242, 607925694, 602244146, 596562598, 590881050,
  585199502, 579517954, 573836406, 568154858, 562473310, 556791762, 551110214, 545428666, 539747118, 534065570,
  528384022, 522702474, 517020926, 511339378, 505657830, 499976282, 494294734, 488613186, 482931638, 477250090,
  471568542, 465886994, 460205446, 454523898, 448842350, 443160802, 437479254, 431797706, 426116158, 420434610,
  414753062, 409071514, 403389966, 397708418, 392026870, 386345322, 380663774, 374982226, 369300678, 363619130,
  357937582, 352256034, 346574486, 340892938, 335211390, 329529842, 323848293, 318166744, 312485195, 306803646,
  301122097, 295440548, 289758999, 284077450, 278395901, 272714352, 267032803, 261351254, 255669705, 249988156,
  244306607, 238625058, 232943509, 227261960, 221580411, 215898862, 210217313, 204535764, 198854215, 193172666,
  187491117, 181809568, 176128019, 170446470, 164764921, 159083372, 153401823, 147720274, 142038725, 136357176,
  130675627, 124994078, 119312529, 113630980, 107949431, 102267882, 96586333, 90904784, 85223235, 79541686,
  73860137, 68178588, 62497039, 56815490, 51133941, 45452392, 39770843, 34089294, 28407745, 22726196,
  17044647, 11363098, 5681549, 0]

private def u130 : List Nat :=
[0, 124635809, 248553011, 371751814, 494232423, 615995043, 737039884, 857367154, 976977059, 1095869802,
  1214045585, 1331504605, 1448247056, 1564273130, 1679583014, 1794176892, 1908054941, 2021217335, 2133664241, 2245395822,
  2356412235, 2466713629, 2576300150, 2685171937, 2793329121, 2900771825, 3007500162, 3113514237, 3218814144, 3323399969,
  3427271786, 3530429657, 3632873634, 3734603758, 3835620056, 3935922542, 4035511217, 4134386069, 4232547072, 4329994184,
  4426727346, 4522746485, 4618051509, 4712642309, 4806518758, 4899680710, 4992127999, 5083860440, 5174877825, 5265179925,
  5354766488, 5443637239, 5531791878, 5619230079, 5705951490, 5791955732, 5877242396, 5961811045, 6045661210, 6128792392,
  6211204056, 6292895633, 6373866517, 6454116063, 6533643587, 6612448361, 6690529615, 6767886531, 6844518244, 6920423838,
  6995602341, 7070052724, 7143773899, 7216764712, 7289023940, 7360550287, 7431342379, 7501398757, 7570717869, 7639298065,
  7707137583, 7774234541, 7840586923, 7906192560, 7971049107, 8035154009, 8098509389, 8161117415, 8222980136, 8284099437,
  8344477251, 8404115474, 8463016685, 8521182103, 8578613553, 8635312826, 8691281673, 8746521809, 8801034911, 8854822619,
  8907886536, 8960228182, 9011849085, 9062750734, 9112934583, 9162402046, 9211154500, 9259193236, 9306519554, 9353134717,
  9399039950, 9444236438, 9488725278, 9532507578, 9575584407, 9617956795, 9659625732, 9700592169, 9740857017, 9780421145,
  9819285331, 9857450364, 9894916992, 9931685924, 9967757824, 10003133317, 10037813660, 10071800626, 10105094579, 10137695956,
  10169605032, 10200822040, 10231347285, 10261180908, 10290323004, 10318774353, 10346534951, 10373604746, 10399983638, 10425671479,
  10450668071, 10474973166, 10498586598, 10521508016, 10543737017, 10565273144, 10586116025, 10606265094, 10625719730, 10644479397,
  10662543358, 10679911259, 10696582388, 10712555822, 10727830576, 10742405600, 10756279780, 10769452095, 10781921296, 10793686062,
  10804745003, 10815096656, 10824739655, 10833672384, 10841893147, 10849400168, 10856191853, 10862266394, 10867621496, 10872255191,
  10876165325, 10879349474, 10881805432, 10883530546, 10884522457, 10884778252, 10884295203, 10883070381, 10881100720, 10878383056,
  10874914061, 10870690238, 10865707971, 10859963490, 10853452865, 10846172014, 10838116639, 10829282442, 10819664735, 10809258619,
  10798058975, 10786060449, 10773257434, 10759644061, 10745214170, 10729961299, 10713878657, 10696959186, 10679195330, 10660579114,
  10641102111, 10620755392, 10599529476, 10577414275, 10554399021, 10530472216, 10505621442, 10479833292, 10453093217, 10425385319,
  10396692112, 10366994155, 10336269604, 10304493548, 10271636291, 10238303385, 10204502753, 10170221016, 10135439190, 10100165216,
  10064396213, 10028222877, 9991470907, 9954220590, 9916468913, 9878212824, 9839449227, 9800174985, 9760386915, 9720081792,
  9679250440, 9637895447, 9596013445, 9553601016, 9510654693, 9467170957, 9423140045, 9378564530, 9333440731, 9287764922,
  9241533295, 9194735527, 9147374179, 9099445285, 9050944791, 9001868588, 8952212501, 8901972286, 8851143628, 8799715212,
  8747689511, 8695061987, 8641828021, 8587982913, 8533521882, 8478527834, 8423069147, 8366964483, 8310223454, 8252825781,
  8194765964, 8136053789, 8076668169, 8016603311, 7955948331, 7894602037, 7832558248, 7769810688, 7706352919, 7642178386,
  7577280412, 7511669294, 7445320869, 7378228016, 7310383419, 7241797633, 7172444977, 7102317662, 7031426396, 6959744241,
  6887320390, 6814107984, 6740078767, 6665223734, 6589533607, 6512998890, 6435630693, 6357398105, 6278290844, 6198298370,
  6117409802, 6035636452, 5952944306, 5869321507, 5784755867, 5699269128, 5612832140, 5525379520, 5436951816, 5347522556,
  5257054625, 5165573882, 5073020167, 4979428904, 4884725698, 4788931750, 4692018268, 4593964429, 4494754323, 4394363677,
  4292767014, 4189945437, 4085875311, 3980532136, 3873892188, 3765923156, 3656621004, 3545930401, 3433819518, 3320254797,
  3205200504, 3088618444, 2970468837, 2850708128, 2729290892, 2606167790, 2481297376, 2354607786, 2226037222, 2095518655,
  1962978564, 1828336258, 1691503313, 1552381167, 1410864260, 1266821497, 1120111913, 970573406, 818016390, 662218344,
  502907608, 339752404, 172332265, 0]

private def c172_m0 : List Nat :=
[0, 103558152, 206498121, 308821257, 410528891, 511622337, 612103249, 711973430, 811234123, 909886554,
  1007931906, 1105371369, 1202206115, 1298437300, 1394066061, 1489093491, 1583520692, 1677348748, 1770578725, 1863211672,
  1955248592, 2046690445, 2137538227, 2227792967, 2317455571, 2406526899, 2495007901, 2582899483, 2670202560, 2756918167,
  2843047126, 2928590212, 3013548211, 3097921946, 3181712166, 3264919600, 3347544959, 3429588936, 3511052205, 3591935450,
  3672239338, 3751964485, 3831111490, 3909680962, 3987673492, 4065089713, 4141930176, 4218195319, 4293885624, 4369001552,
  4443544091, 4517513207, 4590909335, 4663732890, 4735984266, 4807663836, 4878771954, 4949308953, 5019275145, 5088670787,
  5157496150, 5225751483, 5293437014, 5360552949, 5427099474, 5493076715, 5558484813, 5623323887, 5687594034, 5751295328,
  5814427782, 5876991424, 5938986259, 6000412268, 6061269409, 6121557615, 6181276795, 6240426834, 6299007551, 6357018781,
  6414460333, 6471331990, 6527633511, 6583364626, 6638525549, 6693116892, 6747138207, 6800589106, 6853469085, 6905777610,
  6957514208, 7008678286, 7059269220, 7109286908, 7158730661, 7207599757, 7255893443, 7303610931, 7350751400, 7397313996,
  7443297929, 7488702274, 7533526068, 7577768313, 7621428076, 7664504282, 7706995817, 7748901634, 7790220536, 7830951620,
  7871093714, 7910645491, 7949605576, 7987972551, 8025744949, 8062921377, 8099500270, 8135480012, 8170858935, 8205635318,
  8239807516, 8273373694, 8306331961, 8338680364, 8370417088, 8401540160, 8432047237, 8461936226, 8491204892, 8519850798,
  8547871669, 8575264896, 8602028089, 8628158440, 8653653280, 8678509789, 8702725042, 8726296037, 8749219649, 8771492623,
  8793111612, 8814073152, 8834373656, 8854009419, 8872976570, 8891271237, 8908889248, 8925826270, 8942077800, 8957639153,
  8972505447, 8986671599, 9000132301, 9012882011, 9024914931, 9036225056, 9046805997, 9056651042, 9065753128, 9074104803,
  9081698188, 9088524935, 9094576169, 9099842451, 9104313631, 9107978797, 9110826151, 9112842857, 9114014851, 9114326560,
  9113760550, 9112297003, 9109912079, 9107142790, 9103987431, 9100444271, 9096511570, 9092249167, 9087684308, 9082722572,
  9077362156, 9071596971, 9065429442, 9058857710, 9051879895, 9044494096, 9036694006, 9028482076, 9019856345, 9010814832,
  9001355535, 8991471908, 8981157322, 8970418819, 8959263526, 8947670832, 8935633878, 8923169211, 8910269940, 8896938604,
  8883196893, 8869009031, 8854367873, 8839275912, 8823740575, 8807749657, 8791300729, 8774391321, 8757018956, 8739181114,
  8720880350, 8702114115, 8682874655, 8663159314, 8642970679, 8622306063, 8601173385, 8579559264, 8557444712, 8534837669,
  8511735250, 8488228149, 8464142062, 8439557272, 8414470765, 8388879484, 8362780331, 8336170166, 8309045803, 8281404012,
  8253235616, 8224543198, 8195323387, 8165572762, 8135287853, 8104465136, 8073094846, 8041179551, 8008715566, 7975699162,
  7942126526, 7907987333, 7873284138, 7838012972, 7802169776, 7765750437, 7728750775, 7691166542, 7652993418, 7614220084,
  7574849008, 7534875647, 7494295377, 7453103493, 7411295208, 7368953424, 7326146512, 7282693129, 7238602881, 7193855484,
  7148445431, 7102382503, 7055645606, 7008228940, 6960221615, 6911522431, 6862125202, 6812023643, 6761211310, 6709681640,
  6657427948, 6604460523, 6550755195, 6496304834, 6441102115, 6385157583, 6328445550, 6270958216, 6212706280, 6153662794,
  6093876940, 6033301849, 5971909254, 5909690139, 5846635214, 5782734970, 5718000505, 5652400895, 5585925845, 5518564800,
  5450306866, 5381163339, 5311100189, 5240105544, 5168167199, 5095306878, 5021495412, 4946667400, 4870863370, 4794056828,
  4716210638, 4637350637, 4557416641, 4476444049, 4394358439, 4311180985, 4226882866, 4141443229, 4054846132, 3967067267,
  3878081120, 3787868757, 3696406502, 3603669812, 3509634916, 3414269455, 3317569339, 3219479180, 3119967088, 3018999439,
  2916540427, 2812551780, 2706993633, 2599822338, 2490992367, 2380454268, 2268166469, 2154056966, 2038063803, 1920119772,
  1800151147, 1678077002, 1553808636, 1427247163, 1298286631, 1166795468, 1032632113, 895633695, 755609606, 612335892,
  465538744, 314882803, 159940440, 0]

private def c172_out : List Nat :=
[0, 103558152, 206498121, 308821256, 410528890, 511622336, 612103248, 711973428, 811234121, 909886551,
  1007931902, 1105371364, 1202206110, 1298437295, 1394066055, 1489093485, 1583520686, 1677348742, 1770578719, 1863211665,
  1955248585, 2046690438, 2137538219, 2227792959, 2317455563, 2406526890, 2495007892, 2582899474, 2670202550, 2756918157,
  2843047115, 2928590201, 3013548199, 3097921934, 3181712153, 3264919587, 3347544946, 3429588923, 3511052191, 3591935436,
  3672239324, 3751964471, 3831111476, 3909680948, 3987673478, 4065089698, 4141930161, 4218195304, 4293885608, 4369001536,
  4443544074, 4517513190, 4590909318, 4663732873, 4735984249, 4807663819, 4878771937, 4949308936, 5019275128, 5088670770,
  5157496133, 5225751466, 5293436997, 5360552932, 5427099456, 5493076697, 5558484795, 5623323869, 5687594016, 5751295310,
  5814427764, 5876991406, 5938986241, 6000412250, 6061269391, 6121557597, 6181276777, 6240426816, 6299007533, 6357018762,
  6414460314, 6471331971, 6527633491, 6583364606, 6638525529, 6693116872, 6747138187, 6800589086, 6853469065, 6905777590,
  6957514188, 7008678266, 7059269200, 7109286888, 7158730641, 7207599737, 7255893422, 7303610910, 7350751379, 7397313975,
  7443297908, 7488702253, 7533526047, 7577768292, 7621428055, 7664504261, 7706995796, 7748901613, 7790220515, 7830951599,
  7871093693, 7910645469, 7949605554, 7987972529, 8025744927, 8062921355, 8099500248, 8135479990, 8170858913, 8205635296,
  8239807494, 8273373672, 8306331939, 8338680342, 8370417066, 8401540138, 8432047215, 8461936204, 8491204870, 8519850776,
  8547871647, 8575264874, 8602028067, 8628158418, 8653653258, 8678509767, 8702725020, 8726296015, 8749219627, 8771492601,
  8793111590, 8814073130, 8834373634, 8854009397, 8872976548, 8891271215, 8908889226, 8925826248, 8942077778, 8957639131,
  8972505425, 8986671577, 9000132279, 9012881989, 9024914909, 9036225034, 9046805975, 9056651020, 9065753106, 9074104781,
  9081698166, 9088524913, 9094576147, 9099842429, 9104313609, 9107978775, 9110826129, 9112842835, 9114014830, 9114326539,
  9113760529, 9112296982, 9109912058, 9107142769, 9103987410, 9100444251, 9096511550, 9092249147, 9087684288, 9082722552,
  9077362136, 9071596951, 9065429422, 9058857690, 9051879875, 9044494076, 9036693986, 9028482056, 9019856326, 9010814813,
  9001355516, 8991471890, 8981157304, 8970418802, 8959263509, 8947670815, 8935633861, 8923169195, 8910269924, 8896938588,
  8883196877, 8869009015, 8854367858, 8839275897, 8823740561, 8807749644, 8791300716, 8774391308, 8757018943, 8739181102,
  8720880338, 8702114103, 8682874643, 8663159302, 8642970668, 8622306052, 8601173374, 8579559253, 8557444701, 8534837658,
  8511735240, 8488228139, 8464142052, 8439557262, 8414470755, 8388879474, 8362780322, 8336170157, 8309045794, 8281404003,
  8253235607, 8224543189, 8195323378, 8165572753, 8135287844, 8104465127, 8073094837, 8041179542, 8008715557, 7975699153,
  7942126518, 7907987325, 7873284130, 7838012964, 7802169768, 7765750429, 7728750767, 7691166535, 7652993411, 7614220077,
  7574849001, 7534875640, 7494295370, 7453103486, 7411295202, 7368953418, 7326146506, 7282693123, 7238602875, 7193855478,
  7148445425, 7102382497, 7055645600, 7008228934, 6960221609, 6911522425, 6862125196, 6812023637, 6761211305, 6709681635,
  6657427943, 6604460518, 6550755190, 6496304829, 6441102110, 6385157579, 6328445546, 6270958212, 6212706276, 6153662790,
  6093876936, 6033301845, 5971909250, 5909690135, 5846635210, 5782734966, 5718000501, 5652400891, 5585925841, 5518564796,
  5450306862, 5381163335, 5311100185, 5240105540, 5168167195, 5095306874, 5021495408, 4946667396, 4870863366, 4794056824,
  4716210635, 4637350634, 4557416638, 4476444046, 4394358436, 4311180982, 4226882863, 4141443226, 4054846129, 3967067264,
  3878081118, 3787868755, 3696406500, 3603669810, 3509634914, 3414269453, 3317569337, 3219479178, 3119967086, 3018999437,
  2916540425, 2812551778, 2706993631, 2599822336, 2490992365, 2380454266, 2268166467, 2154056965, 2038063802, 1920119771,
  1800151146, 1678077001, 1553808635, 1427247162, 1298286630, 1166795467, 1032632112, 895633694, 755609605, 612335891,
  465538744, 314882803, 159940440, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 343 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 213 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 61568475 62045750 1000000 tailC_130_1024 213 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 121713538333 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    121713538333 * 477275 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 343, (runPrimalTours 343 130 1024 40 (gsInitList180 343)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 343) (b := 130) (epsP := 1024) (s_sub_b := 213) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 61568475) (bp := 62045750) (p := 477275) (q := 1000000)
    (D := 1000000000) (A := 121713538333) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 343 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 171) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 343 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 171) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 343 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 343 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 343 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 343 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 343 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 343 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem h_c5_closing_val :
    gsClosingVal 343 W14_D_FIN W14_EPS_172 (runCone 343 w14OuterCone c172_out) = 103558151 := by
  change gsClosingVal 343 172 44000 c172_out = 103558151
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 103558151 D24 (21895331 * 21895331) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 343 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 343 343 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 343 343 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 343, (gsSchedUQ24_180 343 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 343 w14OuterStages = (runPrimalTours 343 172 W14_EPS_172 16 (runPrimalTours 343 130 W14_EPS_PRE 40 (gsInitList180 343))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 343 w14OuterStages = (runPrimalTours 343 172 44000 16 (runPrimalTours 343 130 1024 40 (gsInitList180 343))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 343 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 343) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 343) (le_refl 343)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 343) (le_refl 343)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 103558151 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 343 W14_D_FIN W14_EPS_172
            (runCone 343 w14OuterCone (gsSchedUQ24_180 343 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 343 W14_D_FIN W14_EPS_172 (runCone 343 w14OuterCone c172_out) := hmono_n
      _ = 103558151 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((103558151 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((21895331 * 21895331 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
