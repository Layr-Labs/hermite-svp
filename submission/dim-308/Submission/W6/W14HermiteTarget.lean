import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 308` Hermite Multiplier (`gamma = 16092361 / 1000000 = 16.092361`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `93225747` (`gamma_exact = 16.092346 <= 16.092361`).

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
def W14_GAMMA_NUM : Nat := 16092361
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 11 W14_EPS_172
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
[0, 775447616, 1545843456, 2311187520, 3071479808, 3826720320, 4576909056, 5322046016, 6062131200, 6797164608,
  7527146240, 8252076096, 8971954176, 9686780480, 10396555008, 11101277760, 11800948736, 12495567936, 13185135360, 13869651008,
  14549114880, 15223526976, 15892887296, 16557195840, 17216452608, 17870657600, 18519810816, 19163912256, 19802961920, 20436959808,
  21065905920, 21689800256, 22308642816, 22922433600, 23531172608, 24134859840, 24733495296, 25327078976, 25915610880, 26499091008,
  27077519360, 27650895936, 28219220736, 28782493760, 29340715008, 29893884480, 30442002176, 30985068096, 31523082240, 32056044608,
  32583955200, 33106814016, 33624621056, 34137376320, 34645079808, 35147731520, 35645331456, 36137879616, 36625376000, 37107820608,
  37585213440, 38057554496, 38524843776, 38987081280, 39444267008, 39896400960, 40343483136, 40785513536, 41222492160, 41654419008,
  42081294080, 42503117376, 42919888896, 43331608640, 43738276608, 44139892800, 44536457216, 44927969856, 45314430720, 45695839808,
  46072197120, 46443502656, 46809756416, 47170958400, 47527108608, 47878207040, 48224253696, 48565248576, 48901191680, 49232083008,
  49557922560, 49878710336, 50194446336, 50505130560, 50810763008, 51111343680, 51406872576, 51697349696, 51982775040, 52263148608,
  52538470400, 52808740416, 53073958656, 53334125120, 53589239808, 53839302720, 54084313856, 54324273216, 54559180800, 54789036608,
  55013840640, 55233592896, 55448293376, 55657942080, 55862539008, 56062084160, 56256577536, 56446019136, 56630408960, 56809747008,
  56984033280, 57153267776, 57317450496, 57476581440, 57630660608, 57779688000, 57923663616, 58062587456, 58196459520, 58325279808,
  58449048320, 58567765056, 58681430016, 58790043200, 58893604608, 58992114240, 59085572096, 59173978176, 59257332480, 59335635008,
  59408885760, 59477084736, 59540231936, 59598327360, 59651371008, 59699362880, 59742302976, 59780191296, 59813027840, 59840812608,
  59863545600, 59881226816, 59893856256, 59901433920, 59903959808, 59901433920, 59893856256, 59881226816, 59863545600, 59840812608,
  59813027840, 59780191296, 59742302976, 59699362880, 59651371008, 59598327360, 59540231936, 59477084736, 59408885760, 59335635008,
  59257332480, 59173978176, 59085572096, 58992114240, 58893604608, 58790043200, 58681430016, 58567765056, 58449048320, 58325279808,
  58196459520, 58062587456, 57923663616, 57779688000, 57630660608, 57476581440, 57317450496, 57153267776, 56984033280, 56809747008,
  56630408960, 56446019136, 56256577536, 56062084160, 55862539008, 55657942080, 55448293376, 55233592896, 55013840640, 54789036608,
  54559180800, 54324273216, 54084313856, 53839302720, 53589239808, 53334125120, 53073958656, 52808740416, 52538470400, 52263148608,
  51982775040, 51697349696, 51406872576, 51111343680, 50810763008, 50505130560, 50194446336, 49878710336, 49557922560, 49232083008,
  48901191680, 48565248576, 48224253696, 47878207040, 47527108608, 47170958400, 46809756416, 46443502656, 46072197120, 45695839808,
  45314430720, 44927969856, 44536457216, 44139892800, 43738276608, 43331608640, 42919888896, 42503117376, 42081294080, 41654419008,
  41222492160, 40785513536, 40343483136, 39896400960, 39444267008, 38987081280, 38524843776, 38057554496, 37585213440, 37107820608,
  36625376000, 36137879616, 35645331456, 35147731520, 34645079808, 34137376320, 33624621056, 33106814016, 32583955200, 32056044608,
  31523082240, 30985068096, 30442002176, 29893884480, 29340715008, 28782493760, 28219220736, 27650895936, 27077519360, 26499091008,
  25915610880, 25327078976, 24733495296, 24134859840, 23531172608, 22922433600, 22308642816, 21689800256, 21065905920, 20436959808,
  19802961920, 19163912256, 18519810816, 17870657600, 17216452608, 16557195840, 15892887296, 15223526976, 14549114880, 13869651008,
  13185135360, 12495567936, 11800948736, 11101277760, 10396555008, 9686780480, 8971954176, 8252076096, 7527146240, 6797164608,
  6062131200, 5322046016, 4576909056, 3826720320, 3071479808, 2311187520, 1545843456, 775447616, 0]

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
[0, 112367644, 224021465, 334961437, 445187518, 554699649, 663497757, 771581750, 878951519, 985606937,
  1091547858, 1196774117, 1301285527, 1405081881, 1508162950, 1610528482, 1712178202, 1813111810, 1913328981, 2012829362,
  2111612573, 2209678207, 2307025825, 2403654959, 2499565110, 2594755743, 2689226289, 2782976142, 2876004657, 2968311150,
  3059894894, 3150755117, 3240891003, 3330301686, 3418986249, 3506943721, 3594173074, 3680673218, 3766443000, 3851481197,
  3935786514, 4019357576, 4102192923, 4184291005, 4265650170, 4346268657, 4426144585, 4505275936, 4583660542, 4661296058,
  4738179929, 4814314279, 4889701275, 4964342965, 5038241235, 5111398018, 5183815211, 5255495392, 5326439779, 5396650199,
  5466128441, 5534876257, 5602895362, 5670187433, 5736754111, 5802596998, 5867717613, 5932117485, 5995798104, 6058760922,
  6121007354, 6182538777, 6243356482, 6303461769, 6362855902, 6421540104, 6479515561, 6536783370, 6593344639, 6649200437,
  6704351794, 6758799701, 6812545107, 6865588924, 6917932022, 6969575177, 7020519179, 7070764777, 7120312678, 7169163548,
  7217318011, 7264777323, 7311543258, 7357616181, 7402996527, 7447684572, 7491680549, 7534984763, 7577597355, 7619518420,
  7660748738, 7701288305, 7741137069, 7780294931, 7818761741, 7856537302, 7893621367, 7930013769, 7965714156, 8000722126,
  8035037222, 8068659073, 8101587112, 8133820717, 8165359353, 8196202283, 8226349153, 8255799251, 8284551655, 8312605378,
  8339959371, 8366612520, 8392563805, 8417811975, 8442355711, 8466193622, 8489324244, 8511746212, 8533457910, 8554457642,
  8574743633, 8594314287, 8613167798, 8631301869, 8648714534, 8665403637, 8681366755, 8696601682, 8711105765, 8724876645,
  8737911409, 8750207329, 8761761476, 8772570785, 8782632090, 8791942065, 8800497211, 8808293913, 8815328401, 8821596745,
  8827094863, 8831818457, 8835763230, 8838924492, 8841297345, 8842876670, 8843657113, 8843633067, 8842798663, 8841147741,
  8838673839, 8835370166, 8831229664, 8826244777, 8820407531, 8813709497, 8806141747, 8797694800, 8788358569, 8778122284,
  8766974448, 8754902643, 8741893463, 8727932357, 8713003428, 8697089190, 8680170202, 8662224620, 8643227533, 8623149245,
  8602595308, 8581573646, 8560070878, 8538068021, 8515573016, 8492582983, 8469188616, 8445215616, 8420744268, 8395771561,
  8370294441, 8344309814, 8317814541, 8290805441, 8263279287, 8235226904, 8206650880, 8177547847, 8147914387, 8117747034,
  8087042267, 8055790324, 8023993778, 7991648948, 7958752108, 7925299450, 7891280652, 7856698273, 7821548349, 7785826824,
  7749529590, 7712652472, 7675191226, 7637141537, 7598492090, 7559245358, 7519396803, 7478941807, 7437875669, 7396193607,
  7353978529, 7311298812, 7267973117, 7224011057, 7179392353, 7134111505, 7088178300, 7041571650, 6994285761, 6946409750,
  6897842425, 6848577605, 6798609014, 6747930215, 6696534652, 6644415647, 6591583498, 6538014043, 6483700160, 6428634532,
  6372827715, 6316254029, 6258905683, 6200793386, 6141890200, 6082245318, 6021811881, 5960561633, 5898485569, 5835574412,
  5771818665, 5707229438, 5641775819, 5575447528, 5508234023, 5440124425, 5371130044, 5301216867, 5230373038, 5158586368,
  5085878599, 5012220580, 4937546929, 4861898195, 4785247904, 4707558942, 4628857169, 4549082423, 4468270130, 4386345893,
  4303330914, 4219196401, 4133921531, 4047490395, 3959878719, 3871061025, 3781018417, 3689727260, 3597163054, 3503302075,
  3408112013, 3311588830, 3213677196, 3114345282, 3013559530, 2911284206, 2807481115, 2702110477, 2595128738, 2486490472,
  2376146340, 2264054895, 2150144275, 2034352680, 1916613082, 1796851960, 1674988624, 1550934648, 1424591471, 1295853533,
  1164589739, 1030659125, 893899587, 754121541, 611102465, 464570699, 314194464, 159553295, 0]

private def eVec130 : List Nat :=
[0, 19088232, 37992341, 56711750, 75245898, 93594246, 111756273, 129731479, 147519380, 165119513,
  182531431, 199754707, 216788930, 233633708, 250288664, 266753441, 283027697, 299111105, 315003359, 330704163,
  346213242, 361530333, 376655191, 391587584, 406327297, 420874127, 435227888, 449388408, 463355528, 477129102,
  490709002, 504095107, 517287315, 530285535, 543089687, 555699707, 568115541, 580337148, 592364500, 604197580,
  615836383, 627280915, 638531195, 649587251, 660449124, 671116865, 681590536, 691870208, 701955965, 711847900,
  721546115, 731052101, 740367337, 749493289, 758431413, 767183156, 775749949, 784133217, 792334370, 800354809,
  808195926, 815859098, 823345695, 830657076, 837794587, 844759567, 851553342, 858177230, 864632537, 870920560,
  877042586, 882999892, 888793745, 894425402, 899896111, 905207110, 910359628, 915354883, 920194086, 924878436,
  929409125, 933787335, 938014238, 942091000, 946018774, 949798706, 953431935, 956919588, 960262785, 963462638,
  966520249, 969436712, 972213113, 974850530, 977350031, 979712677, 981939522, 984031609, 985989976, 987815650,
  989509654, 991072999, 992506690, 993811725, 994989095, 996039779, 996964754, 997764986, 998441435, 998995052,
  999426784, 999737566, 999928331, 1000000000, 999953490, 999789711, 999509563, 999113943, 998603739, 997979831,
  997243095, 996394399, 995434603, 994364563, 993185126, 991897135, 990501423, 988998819, 987390147, 985676221,
  983857852, 981935842, 979910990, 977784085, 975555914, 973227255, 970798881, 968271559, 965646050, 962923110,
  960103488, 957187928, 954177167, 951071939, 947872969, 944580979, 941196684, 937720795, 934154016, 930497045,
  926750578, 922915302, 918991900, 914981051, 910883427, 906699695, 902430518, 898076554, 893638453, 889116865,
  884512430, 879825786, 875057565, 870208396, 865278900, 860269696, 855181396, 850014610, 844769940, 839447986,
  834049343, 828574600, 823024343, 817399153, 811699605, 805926273, 800079723, 794160519, 788169219, 782106379,
  776043539, 769980699, 763917859, 757855019, 751792179, 745729339, 739666499, 733603659, 727540819, 721477979,
  715415139, 709352299, 703289459, 697226619, 691163779, 685100939, 679038099, 672975259, 666912419, 660849579,
  654786739, 648723899, 642661059, 636598219, 630535379, 624472539, 618409699, 612346859, 606284019, 600221179,
  594158339, 588095499, 582032659, 575969819, 569906979, 563844139, 557781299, 551718459, 545655619, 539592779,
  533529939, 527467099, 521404259, 515341419, 509278579, 503215739, 497152899, 491090059, 485027219, 478964379,
  472901539, 466838699, 460775859, 454713019, 448650179, 442587339, 436524499, 430461659, 424398819, 418335979,
  412273139, 406210299, 400147459, 394084619, 388021779, 381958939, 375896099, 369833259, 363770419, 357707579,
  351644739, 345581899, 339519059, 333456219, 327393379, 321330539, 315267699, 309204859, 303142019, 297079179,
  291016339, 284953499, 278890659, 272827819, 266764979, 260702139, 254639299, 248576459, 242513619, 236450779,
  230387939, 224325099, 218262259, 212199419, 206136579, 200073739, 194010899, 187948059, 181885219, 175822379,
  169759539, 163696699, 157633859, 151571019, 145508179, 139445339, 133382499, 127319659, 121256819, 115193979,
  109131138, 103068297, 97005456, 90942615, 84879774, 78816933, 72754092, 66691251, 60628410, 54565569,
  48502728, 42439887, 36377046, 30314205, 24251364, 18188523, 12125682, 6062841, 0]

private def u130 : List Nat :=
[0, 112367645, 224021466, 334961438, 445187519, 554699650, 663497758, 771581751, 878951520, 985606938,
  1091547859, 1196774118, 1301285528, 1405081882, 1508162951, 1610528483, 1712178203, 1813111811, 1913328982, 2012829363,
  2111612574, 2209678208, 2307025826, 2403654960, 2499565111, 2594755744, 2689226290, 2782976143, 2876004658, 2968311151,
  3059894895, 3150755118, 3240891004, 3330301687, 3418986250, 3506943722, 3594173075, 3680673219, 3766443001, 3851481198,
  3935786515, 4019357577, 4102192924, 4184291006, 4265650171, 4346268658, 4426144586, 4505275937, 4583660543, 4661296059,
  4738179930, 4814314280, 4889701276, 4964342966, 5038241236, 5111398019, 5183815212, 5255495393, 5326439780, 5396650200,
  5466128442, 5534876258, 5602895363, 5670187434, 5736754112, 5802596999, 5867717614, 5932117486, 5995798105, 6058760923,
  6121007355, 6182538778, 6243356483, 6303461770, 6362855903, 6421540105, 6479515562, 6536783371, 6593344640, 6649200438,
  6704351795, 6758799702, 6812545108, 6865588925, 6917932023, 6969575178, 7020519180, 7070764778, 7120312679, 7169163549,
  7217318012, 7264777324, 7311543259, 7357616182, 7402996528, 7447684573, 7491680550, 7534984764, 7577597356, 7619518421,
  7660748739, 7701288306, 7741137070, 7780294932, 7818761742, 7856537303, 7893621368, 7930013770, 7965714157, 8000722127,
  8035037223, 8068659074, 8101587113, 8133820718, 8165359354, 8196202284, 8226349154, 8255799252, 8284551656, 8312605379,
  8339959372, 8366612521, 8392563806, 8417811976, 8442355712, 8466193623, 8489324245, 8511746213, 8533457911, 8554457643,
  8574743634, 8594314288, 8613167799, 8631301870, 8648714535, 8665403638, 8681366756, 8696601683, 8711105766, 8724876646,
  8737911410, 8750207330, 8761761477, 8772570786, 8782632091, 8791942066, 8800497212, 8808293914, 8815328402, 8821596746,
  8827094864, 8831818458, 8835763231, 8838924493, 8841297346, 8842876671, 8843657114, 8843633068, 8842798664, 8841147742,
  8838673840, 8835370167, 8831229665, 8826244778, 8820407532, 8813709498, 8806141748, 8797694801, 8788358570, 8778122285,
  8766974449, 8754902644, 8741893464, 8727932358, 8713003429, 8697089191, 8680170203, 8662224621, 8643227534, 8623149246,
  8602595309, 8581573647, 8560070879, 8538068022, 8515573017, 8492582984, 8469188617, 8445215617, 8420744269, 8395771562,
  8370294442, 8344309815, 8317814542, 8290805442, 8263279288, 8235226905, 8206650881, 8177547848, 8147914388, 8117747035,
  8087042268, 8055790325, 8023993779, 7991648949, 7958752109, 7925299451, 7891280653, 7856698274, 7821548350, 7785826825,
  7749529591, 7712652473, 7675191227, 7637141538, 7598492091, 7559245359, 7519396804, 7478941808, 7437875670, 7396193608,
  7353978530, 7311298813, 7267973118, 7224011058, 7179392354, 7134111506, 7088178301, 7041571651, 6994285762, 6946409751,
  6897842426, 6848577606, 6798609015, 6747930216, 6696534653, 6644415648, 6591583499, 6538014044, 6483700161, 6428634533,
  6372827716, 6316254030, 6258905684, 6200793387, 6141890201, 6082245319, 6021811882, 5960561634, 5898485570, 5835574413,
  5771818666, 5707229439, 5641775820, 5575447529, 5508234024, 5440124426, 5371130045, 5301216868, 5230373039, 5158586369,
  5085878600, 5012220581, 4937546930, 4861898196, 4785247905, 4707558943, 4628857170, 4549082424, 4468270131, 4386345894,
  4303330915, 4219196402, 4133921532, 4047490396, 3959878720, 3871061026, 3781018418, 3689727261, 3597163055, 3503302076,
  3408112014, 3311588831, 3213677197, 3114345283, 3013559531, 2911284207, 2807481116, 2702110478, 2595128739, 2486490473,
  2376146341, 2264054896, 2150144276, 2034352681, 1916613083, 1796851961, 1674988625, 1550934649, 1424591472, 1295853534,
  1164589740, 1030659126, 893899588, 754121542, 611102466, 464570700, 314194465, 159553296, 0]

private def c172_out : List Nat :=
[0, 93225748, 185870113, 277933770, 369417404, 460321680, 550647216, 640394610, 729564471, 818157389,
  906173998, 993614849, 1080480380, 1166771073, 1252487390, 1337630317, 1422199822, 1506196339, 1589620283, 1672472047,
  1754752006, 1836460513, 1917597901, 1998164482, 2078160513, 2157586264, 2236441985, 2314727904, 2392444228, 2469591141,
  2546168770, 2622177256, 2697616719, 2772487255, 2846788937, 2920521779, 2993685809, 3066281032, 3138307429, 3209764958,
  3280653552, 3350973120, 3420723547, 3489904652, 3558516270, 3626558210, 3694030256, 3760932165, 3827263668, 3893024980,
  3958216711, 4022838415, 4086889703, 4150370071, 4213278985, 4275615972, 4337380438, 4398571761, 4459189838, 4519233980,
  4578703465, 4637597539, 4695915415, 4753656273, 4810819258, 4867403580, 4923408313, 4978832495, 5033675128, 5087935280,
  5141611875, 5194703798, 5247210003, 5299129294, 5350460766, 5401203249, 5451355414, 5500915888, 5549883251, 5598256037,
  5646032853, 5693212134, 5739792264, 5785771576, 5831148348, 5875920934, 5920087501, 5963646156, 6006594947, 6048932059,
  6090655519, 6131762984, 6172252362, 6212121417, 6251367711, 6289988971, 6327982586, 6365346167, 6402076906, 6438172135,
  6473629033, 6508444674, 6542616057, 6576140057, 6609013419, 6641232797, 6672794725, 6703695617, 6733931768, 6763499308,
  6792394364, 6820612764, 6848150175, 6875002093, 6901163834, 6926630517, 6951397058, 6975458148, 6998808246, 7021441554,
  7043352067, 7064533397, 7084978831, 7104681305, 7123633368, 7141827141, 7159254276, 7175905898, 7191772568, 7206844137,
  7221109691, 7234557433, 7247174527, 7258946910, 7269859007, 7279893385, 7289030226, 7297245690, 7305076789, 7312521819,
  7319579048, 7326246736, 7332584722, 7338620251, 7344258903, 7349498875, 7354334078, 7358766938, 7362795595, 7366418168,
  7369632757, 7372433055, 7374821513, 7376796171, 7378355046, 7379496137, 7380212899, 7380498701, 7380360587, 7379805683,
  7378813377, 7377376811, 7375512533, 7373213650, 7370482702, 7367341379, 7363753905, 7359713136, 7355221563, 7350286615,
  7344896086, 7339047546, 7332738526, 7325966549, 7318729096, 7311028720, 7302862873, 7294223801, 7285108848, 7275520602,
  7265456374, 7254924085, 7243910352, 7232396188, 7220389533, 7207887503, 7194980790, 7181495091, 7167510689, 7153024570,
  7138033677, 7122534913, 7106525136, 7090001161, 7072959758, 7055391750, 7037299720, 7018680297, 6999530060, 6979845539,
  6959623210, 6938853308, 6917538401, 6895674804, 6873258788, 6850286541, 6826747736, 6802644929, 6777974151, 6752731343,
  6726912392, 6700513118, 6673529274, 6645956539, 6617783593, 6589012905, 6559639932, 6529660050, 6499068554, 6467860658,
  6436119262, 6403912739, 6371059744, 6337569884, 6303422875, 6268613210, 6233150670, 6197014161, 6160197883, 6122790946,
  6084692151, 6045895310, 6006394140, 5966182196, 5925252915, 5883599611, 5841232575, 5798127635, 5754277662, 5709675331,
  5664331188, 5618219543, 5571332597, 5523681049, 5475237951, 5426052486, 5376077783, 5325285577, 5273666850, 5221212313,
  5167912458, 5113778382, 5058779160, 5002904498, 4946143842, 4888486296, 4829943157, 4770480395, 4710086138, 4648748181,
  4586488248, 4523277170, 4459049546, 4393845904, 4327639750, 4260393949, 4192134336, 4122800728, 4052428524, 3980943302,
  3908366236, 3834668505, 3759829256, 3683832547, 3606654070, 3528268312, 3448656337, 3367794470, 3285658168, 3202223661,
  3117458588, 3031358860, 2943869089, 2854957385, 2764590124, 2672731500, 2579343241, 2484385482, 2387814575, 2289584992,
  2189647281, 2087959870, 1984450756, 1879057981, 1771714338, 1662346101, 1550872344, 1437204366, 1321243281, 1202883137,
  1081992363, 958429396, 832031366, 702607665, 569934339, 433737580, 293682027, 149340052, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 308 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 178 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 51149403 51545910 1000000 tailC_130_1024 178 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 101585101935 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    101585101935 * 396507 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 308, (runPrimalTours 308 130 1024 40 (gsInitList180 308)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 308) (b := 130) (epsP := 1024) (s_sub_b := 178) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 51149403) (bp := 51545910) (p := 396507) (q := 1000000)
    (D := 1000000000) (A := 101585101935) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 308 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 136) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 308 W14_D_FIN W14_EPS_172 (runCone 308 w14OuterCone c172_out) = 93225747 := by
  change gsClosingVal 308 172 44000 c172_out = 93225747
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 93225747 D24 (16092361 * 16092361) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 308 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 308 308 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 308 308 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 308, (gsSchedUQ24_180 308 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 308 w14OuterStages = (runPrimalTours 308 172 W14_EPS_172 11 (runPrimalTours 308 130 W14_EPS_PRE 40 (gsInitList180 308))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 308 w14OuterStages = (runPrimalTours 308 172 44000 11 (runPrimalTours 308 130 1024 40 (gsInitList180 308))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 308 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 308) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 308) (le_refl 308)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 308) (le_refl 308)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 93225747 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 308 W14_D_FIN W14_EPS_172
            (runCone 308 w14OuterCone (gsSchedUQ24_180 308 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 308 W14_D_FIN W14_EPS_172 (runCone 308 w14OuterCone c172_out) := hmono_n
      _ = 93225747 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((93225747 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((16092361 * 16092361 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
