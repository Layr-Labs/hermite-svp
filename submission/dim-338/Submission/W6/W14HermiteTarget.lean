import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 338` Hermite Multiplier (`gamma = 20898462 / 1000000 = 20.898462`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `101994587` (`gamma_exact = 20.898462 <= 20.898462`).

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
def W14_GAMMA_NUM : Nat := 20898462
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 851224256, 1697396736, 2538517440, 3374586368, 4205603520, 5031568896, 5852482496, 6668344320, 7479154368,
  8284912640, 9085619136, 9881273856, 10671876800, 11457427968, 12237927360, 13013374976, 13783770816, 14549114880, 15309407168,
  16064647680, 16814836416, 17559973376, 18300058560, 19035091968, 19765073600, 20490003456, 21209881536, 21924707840, 22634482368,
  23339205120, 24038876096, 24733495296, 25423062720, 26107578368, 26787042240, 27461454336, 28130814656, 28795123200, 29454379968,
  30108584960, 30757738176, 31401839616, 32040889280, 32674887168, 33303833280, 33927727616, 34546570176, 35160360960, 35769099968,
  36372787200, 36971422656, 37565006336, 38153538240, 38737018368, 39315446720, 39888823296, 40457148096, 41020421120, 41578642368,
  42131811840, 42679929536, 43222995456, 43761009600, 44293971968, 44821882560, 45344741376, 45862548416, 46375303680, 46883007168,
  47385658880, 47883258816, 48375806976, 48863303360, 49345747968, 49823140800, 50295481856, 50762771136, 51225008640, 51682194368,
  52134328320, 52581410496, 53023440896, 53460419520, 53892346368, 54319221440, 54741044736, 55157816256, 55569536000, 55976203968,
  56377820160, 56774384576, 57165897216, 57552358080, 57933767168, 58310124480, 58681430016, 59047683776, 59408885760, 59765035968,
  60116134400, 60462181056, 60803175936, 61139119040, 61470010368, 61795849920, 62116637696, 62432373696, 62743057920, 63048690368,
  63349271040, 63644799936, 63935277056, 64220702400, 64501075968, 64776397760, 65046667776, 65311886016, 65572052480, 65827167168,
  66077230080, 66322241216, 66562200576, 66797108160, 67026963968, 67251768000, 67471520256, 67686220736, 67895869440, 68100466368,
  68300011520, 68494504896, 68683946496, 68868336320, 69047674368, 69221960640, 69391195136, 69555377856, 69714508800, 69868587968,
  70017615360, 70161590976, 70300514816, 70434386880, 70563207168, 70686975680, 70805692416, 70919357376, 71027970560, 71131531968,
  71230041600, 71323499456, 71411905536, 71495259840, 71573562368, 71646813120, 71715012096, 71778159296, 71836254720, 71889298368,
  71937290240, 71980230336, 72018118656, 72050955200, 72078739968, 72101472960, 72119154176, 72131783616, 72139361280, 72141887168,
  72139361280, 72131783616, 72119154176, 72101472960, 72078739968, 72050955200, 72018118656, 71980230336, 71937290240, 71889298368,
  71836254720, 71778159296, 71715012096, 71646813120, 71573562368, 71495259840, 71411905536, 71323499456, 71230041600, 71131531968,
  71027970560, 70919357376, 70805692416, 70686975680, 70563207168, 70434386880, 70300514816, 70161590976, 70017615360, 69868587968,
  69714508800, 69555377856, 69391195136, 69221960640, 69047674368, 68868336320, 68683946496, 68494504896, 68300011520, 68100466368,
  67895869440, 67686220736, 67471520256, 67251768000, 67026963968, 66797108160, 66562200576, 66322241216, 66077230080, 65827167168,
  65572052480, 65311886016, 65046667776, 64776397760, 64501075968, 64220702400, 63935277056, 63644799936, 63349271040, 63048690368,
  62743057920, 62432373696, 62116637696, 61795849920, 61470010368, 61139119040, 60803175936, 60462181056, 60116134400, 59765035968,
  59408885760, 59047683776, 58681430016, 58310124480, 57933767168, 57552358080, 57165897216, 56774384576, 56377820160, 55976203968,
  55569536000, 55157816256, 54741044736, 54319221440, 53892346368, 53460419520, 53023440896, 52581410496, 52134328320, 51682194368,
  51225008640, 50762771136, 50295481856, 49823140800, 49345747968, 48863303360, 48375806976, 47883258816, 47385658880, 46883007168,
  46375303680, 45862548416, 45344741376, 44821882560, 44293971968, 43761009600, 43222995456, 42679929536, 42131811840, 41578642368,
  41020421120, 40457148096, 39888823296, 39315446720, 38737018368, 38153538240, 37565006336, 36971422656, 36372787200, 35769099968,
  35160360960, 34546570176, 33927727616, 33303833280, 32674887168, 32040889280, 31401839616, 30757738176, 30108584960, 29454379968,
  28795123200, 28130814656, 27461454336, 26787042240, 26107578368, 25423062720, 24733495296, 24038876096, 23339205120, 22634482368,
  21924707840, 21209881536, 20490003456, 19765073600, 19035091968, 18300058560, 17559973376, 16814836416, 16064647680, 15309407168,
  14549114880, 13783770816, 13013374976, 12237927360, 11457427968, 10671876800, 9881273856, 9085619136, 8284912640, 7479154368,
  6668344320, 5852482496, 5031568896, 4205603520, 3374586368, 2538517440, 1697396736, 851224256, 0]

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
[0, 122867312, 245017053, 366449429, 487164643, 607162896, 726444386, 845009308, 962857852, 1079990207,
  1196406555, 1312107074, 1427091938, 1541361315, 1654915367, 1767754250, 1879878114, 1991287105, 2101981363, 2211961018,
  2321226193, 2429777001, 2537613546, 2644735924, 2751144219, 2856838506, 2961818848, 3066085296, 3169637890, 3272476658,
  3374601614, 3476012759, 3576710081, 3676693555, 3775963137, 3874518770, 3972360379, 4069487873, 4165901144, 4261600063,
  4356584486, 4450854246, 4544409157, 4637249012, 4729373582, 4820782616, 4911475838, 5001452948, 5090713620, 5179257502,
  5267084214, 5354193349, 5440584468, 5526257104, 5611210756, 5695444890, 5778958937, 5861752291, 5943824308, 6025174302,
  6105801547, 6185705271, 6264884658, 6343338842, 6421066906, 6498067879, 6574340733, 6649884378, 6724697661, 6798779360,
  6872128178, 6944742741, 7016621590, 7087763173, 7158165839, 7227827827, 7296747256, 7364922109, 7432350216, 7499029233,
  7564956606, 7630134457, 7694564954, 7758250145, 7821191917, 7883392202, 7944852896, 8005576578, 8065564466, 8124818387,
  8183340130, 8241131447, 8298194053, 8354529625, 8410139804, 8465026192, 8519190309, 8572633682, 8625357802, 8677364121,
  8728654054, 8779228978, 8829090184, 8878238973, 8926676607, 8974404310, 9021423268, 9067734578, 9113339348, 9158238648,
  9202433507, 9245924915, 9288713823, 9330801141, 9372187740, 9412874396, 9452861899, 9492150998, 9530742400, 9568636771,
  9605834735, 9642337549, 9678146985, 9713263409, 9747687256, 9781418803, 9814458281, 9846805996, 9878462089, 9909426656,
  9939700476, 9969283545, 9998175811, 10026377174, 10053887486, 10080706549, 10106834115, 10132270018, 10157013907, 10181065378,
  10204423975, 10227089327, 10249060867, 10270337973, 10290920111, 10310806542, 10329996913, 10348490513, 10366286418, 10383383642,
  10399781136, 10415477786, 10430472572, 10444764243, 10458351480, 10471232892, 10483407015, 10494872485, 10505627684, 10515670918,
  10525000410, 10533614565, 10541511577, 10548689149, 10555145315, 10560877920, 10565884540, 10570162968, 10573710552, 10576524934,
  10578603199, 10579942620, 10580540269, 10580393079, 10579497886, 10577851362, 10575450010, 10572290213, 10568368202, 10563680047,
  10558221667, 10551988762, 10544977036, 10537181799, 10528598153, 10519220979, 10509044923, 10498064379, 10486273476, 10473666055,
  10460235655, 10445975484, 10430878484, 10414937098, 10398143353, 10380488821, 10361964573, 10342561128, 10322268398, 10301075614,
  10278971279, 10255942975, 10231977296, 10207059691, 10181174263, 10154303527, 10126428040, 10097525959, 10067572374, 10036537587,
  10005027152, 9973048991, 9940589725, 9907630369, 9874178866, 9840232334, 9805881469, 9770951970, 9735524123, 9699594917,
  9663161299, 9626220173, 9588768401, 9550802802, 9512320149, 9473311268, 9433778745, 9393719213, 9353129254, 9312005402,
  9270344136, 9228135695, 9185382651, 9142081322, 9098227983, 9053818826, 9008843529, 8963304651, 8917198228, 8870520204,
  8823266471, 8775432854, 8727015110, 8678008922, 8628402976, 8578199745, 8527394692, 8475983197, 8423960560, 8371322000,
  8318150423, 8264514207, 8210232013, 8155313454, 8099738251, 8043500904, 7986611200, 7929048051, 7870805663, 7811973154,
  7752449330, 7692228011, 7631302921, 7569667623, 7507315561, 7444240057, 7380451409, 7315925455, 7250655073, 7184632947,
  7117869631, 7050339446, 6982034602, 6912965806, 6843106121, 6772504740, 6701114804, 6628908058, 6555875496, 6482007840,
  6407295594, 6331749868, 6255339750, 6178054960, 6099884956, 6020818859, 5940867980, 5859998304, 5778197976, 5695454807,
  5611790539, 5527176022, 5441545873, 5354940640, 5267333851, 5178688390, 5089030118, 4998298874, 4906530082, 4813649346,
  4719677868, 4624586856, 4528355488, 4430967853, 4332399678, 4232625486, 4131626379, 4029378723, 3925858019, 3821040541,
  3714893980, 3607414298, 3498546165, 3388257753, 3276515502, 3163283679, 3048524089, 2932196953, 2814258715, 2694663950,
  2573363319, 2450315376, 2325448257, 2198700163, 2070004067, 1939286446, 1806466611, 1671456136, 1534156461, 1394462024,
  1252241731, 1107354618, 959638581, 808904036, 654928461, 497440196, 336107462, 170509794, 0]

private def eVec130 : List Nat :=
[0, 16484409, 32836831, 49056761, 65143713, 81097211, 96916799, 112602034, 128152486, 143567742,
  158847404, 173991084, 188998413, 203869033, 218602599, 233198781, 247657261, 261977736, 276159913, 290203514,
  304108272, 317873933, 331500254, 344987007, 358333972, 371540943, 384607725, 397534133, 410319995, 422965150,
  435469445, 447832741, 460054907, 472135825, 484075384, 495873486, 507530041, 519044969, 530418201, 541649675,
  552739340, 563687155, 574493085, 585157108, 595679207, 606059375, 616297615, 626393937, 636348358, 646160905,
  655831613, 665360524, 674747688, 683993163, 693097013, 702059312, 710880139, 719559581, 728097732, 736494693,
  744750572, 752865483, 760839547, 768672892, 776365651, 783917965, 791329980, 798601848, 805733727, 812725782,
  819578183, 826291105, 832864729, 839299242, 845594836, 851751708, 857770061, 863650102, 869392043, 874996103,
  880462503, 885792302, 890986551, 896046293, 900972563, 905766387, 910428783, 914960764, 919363332, 923637482,
  927784203, 931804474, 935699269, 939469553, 943116282, 946640409, 950042875, 953324618, 956486564, 959529636,
  962454749, 965262809, 967954718, 970531368, 972993646, 975342432, 977578599, 979703013, 981716534, 983620015,
  985414303, 987100236, 988678650, 990150370, 991516218, 992777008, 993933549, 994986641, 995937081, 996785658,
  997533157, 998180354, 998728021, 999176924, 999527823, 999781470, 999938615, 1000000000, 999966361, 999838430,
  999616931, 999302584, 998896104, 998398199, 997809573, 997130923, 996362943, 995506318, 994561731, 993529859,
  992411373, 991206939, 989917218, 988542867, 987084537, 985542873, 983918516, 982212103, 980424265, 978555628,
  976606813, 974578438, 972471115, 970285450, 968022046, 965681502, 963264410, 960771360, 958202936, 955559718,
  952842280, 950051195, 947187027, 944250341, 941241693, 938161637, 935010722, 931789493, 928498492, 925138254,
  921709313, 918212198, 914647431, 911015534, 907317024, 903552412, 899722207, 895826914, 891867033, 887843062,
  883755492, 879604814, 875391513, 871116070, 866778964, 862380669, 857921655, 853402390, 848823337, 844184956,
  839487703, 834732032, 829918391, 825047227, 820118982, 815134095, 810093002, 804996135, 799843923, 794636792,
  789375165, 784059460, 778690093, 773267478, 767792024, 762264138, 756684222, 751052677, 745369900, 739636286,
  733902672, 728169058, 722435444, 716701830, 710968216, 705234602, 699500988, 693767374, 688033760, 682300146,
  676566532, 670832918, 665099304, 659365690, 653632076, 647898462, 642164848, 636431234, 630697620, 624964006,
  619230392, 613496778, 607763164, 602029550, 596295936, 590562322, 584828708, 579095094, 573361480, 567627866,
  561894252, 556160638, 550427024, 544693410, 538959796, 533226182, 527492568, 521758954, 516025340, 510291726,
  504558112, 498824498, 493090884, 487357270, 481623656, 475890042, 470156428, 464422814, 458689200, 452955585,
  447221970, 441488355, 435754740, 430021125, 424287510, 418553895, 412820280, 407086665, 401353050, 395619435,
  389885820, 384152205, 378418590, 372684975, 366951360, 361217745, 355484130, 349750515, 344016900, 338283285,
  332549670, 326816055, 321082440, 315348825, 309615210, 303881595, 298147980, 292414365, 286680750, 280947135,
  275213520, 269479905, 263746290, 258012675, 252279060, 246545445, 240811830, 235078215, 229344600, 223610985,
  217877370, 212143755, 206410140, 200676525, 194942910, 189209295, 183475680, 177742065, 172008450, 166274835,
  160541220, 154807605, 149073990, 143340375, 137606760, 131873145, 126139530, 120405915, 114672300, 108938685,
  103205070, 97471455, 91737840, 86004225, 80270610, 74536995, 68803380, 63069765, 57336150, 51602535,
  45868920, 40135305, 34401690, 28668075, 22934460, 17200845, 11467230, 5733615, 0]

private def u130 : List Nat :=
[0, 122867313, 245017054, 366449430, 487164644, 607162897, 726444387, 845009309, 962857853, 1079990208,
  1196406556, 1312107075, 1427091939, 1541361316, 1654915368, 1767754251, 1879878115, 1991287106, 2101981364, 2211961019,
  2321226194, 2429777002, 2537613547, 2644735925, 2751144220, 2856838507, 2961818849, 3066085297, 3169637891, 3272476659,
  3374601615, 3476012760, 3576710082, 3676693556, 3775963138, 3874518771, 3972360380, 4069487874, 4165901145, 4261600064,
  4356584487, 4450854247, 4544409158, 4637249013, 4729373583, 4820782617, 4911475839, 5001452949, 5090713621, 5179257503,
  5267084215, 5354193350, 5440584469, 5526257105, 5611210757, 5695444891, 5778958938, 5861752292, 5943824309, 6025174303,
  6105801548, 6185705272, 6264884659, 6343338843, 6421066907, 6498067880, 6574340734, 6649884379, 6724697662, 6798779361,
  6872128179, 6944742742, 7016621591, 7087763174, 7158165840, 7227827828, 7296747257, 7364922110, 7432350217, 7499029234,
  7564956607, 7630134458, 7694564955, 7758250146, 7821191918, 7883392203, 7944852897, 8005576579, 8065564467, 8124818388,
  8183340131, 8241131448, 8298194054, 8354529626, 8410139805, 8465026193, 8519190310, 8572633683, 8625357803, 8677364122,
  8728654055, 8779228979, 8829090185, 8878238974, 8926676608, 8974404311, 9021423269, 9067734579, 9113339349, 9158238649,
  9202433508, 9245924916, 9288713824, 9330801142, 9372187741, 9412874397, 9452861900, 9492150999, 9530742401, 9568636772,
  9605834736, 9642337550, 9678146986, 9713263410, 9747687257, 9781418804, 9814458282, 9846805997, 9878462090, 9909426657,
  9939700477, 9969283546, 9998175812, 10026377175, 10053887487, 10080706550, 10106834116, 10132270019, 10157013908, 10181065379,
  10204423976, 10227089328, 10249060868, 10270337974, 10290920112, 10310806543, 10329996914, 10348490514, 10366286419, 10383383643,
  10399781137, 10415477787, 10430472573, 10444764244, 10458351481, 10471232893, 10483407016, 10494872486, 10505627685, 10515670919,
  10525000411, 10533614566, 10541511578, 10548689150, 10555145316, 10560877921, 10565884541, 10570162969, 10573710553, 10576524935,
  10578603200, 10579942621, 10580540270, 10580393080, 10579497887, 10577851363, 10575450011, 10572290214, 10568368203, 10563680048,
  10558221668, 10551988763, 10544977037, 10537181800, 10528598154, 10519220980, 10509044924, 10498064380, 10486273477, 10473666056,
  10460235656, 10445975485, 10430878485, 10414937099, 10398143354, 10380488822, 10361964574, 10342561129, 10322268399, 10301075615,
  10278971280, 10255942976, 10231977297, 10207059692, 10181174264, 10154303528, 10126428041, 10097525960, 10067572375, 10036537588,
  10005027153, 9973048992, 9940589726, 9907630370, 9874178867, 9840232335, 9805881470, 9770951971, 9735524124, 9699594918,
  9663161300, 9626220174, 9588768402, 9550802803, 9512320150, 9473311269, 9433778746, 9393719214, 9353129255, 9312005403,
  9270344137, 9228135696, 9185382652, 9142081323, 9098227984, 9053818827, 9008843530, 8963304652, 8917198229, 8870520205,
  8823266472, 8775432855, 8727015111, 8678008923, 8628402977, 8578199746, 8527394693, 8475983198, 8423960561, 8371322001,
  8318150424, 8264514208, 8210232014, 8155313455, 8099738252, 8043500905, 7986611201, 7929048052, 7870805664, 7811973155,
  7752449331, 7692228012, 7631302922, 7569667624, 7507315562, 7444240058, 7380451410, 7315925456, 7250655074, 7184632948,
  7117869632, 7050339447, 6982034603, 6912965807, 6843106122, 6772504741, 6701114805, 6628908059, 6555875497, 6482007841,
  6407295595, 6331749869, 6255339751, 6178054961, 6099884957, 6020818860, 5940867981, 5859998305, 5778197977, 5695454808,
  5611790540, 5527176023, 5441545874, 5354940641, 5267333852, 5178688391, 5089030119, 4998298875, 4906530083, 4813649347,
  4719677869, 4624586857, 4528355489, 4430967854, 4332399679, 4232625487, 4131626380, 4029378724, 3925858020, 3821040542,
  3714893981, 3607414299, 3498546166, 3388257754, 3276515503, 3163283680, 3048524090, 2932196954, 2814258716, 2694663951,
  2573363320, 2450315377, 2325448258, 2198700164, 2070004068, 1939286447, 1806466612, 1671456137, 1534156462, 1394462025,
  1252241732, 1107354619, 959638582, 808904037, 654928462, 497440197, 336107463, 170509795, 0]

private def c172_out : List Nat :=
[0, 101994588, 203378445, 304152814, 404318921, 503877948, 602831087, 701179509, 798924370, 896066807,
  992607913, 1088548790, 1183890522, 1278634175, 1372780798, 1466331394, 1559286923, 1651648380, 1743416796, 1834593076,
  1925178080, 2015172758, 2104578016, 2193394768, 2281624051, 2369266686, 2456323448, 2542795122, 2628682533, 2713986428,
  2798707538, 2882846573, 2966404226, 3049381171, 3131778092, 3213595656, 3294834479, 3375495160, 3455578308, 3535084514,
  3614014410, 3692368549, 3770147368, 3847351348, 3923980952, 4000037166, 4075519958, 4150429762, 4224766993, 4298532045,
  4371725291, 4444347085, 4516397760, 4587877628, 4658786946, 4729125985, 4798894994, 4868094201, 4936723812, 5004784012,
  5072274928, 5139196702, 5205549452, 5271333275, 5336548244, 5401194373, 5465271690, 5528780200, 5591719885, 5654090701,
  5715892582, 5777125438, 5837789152, 5897883544, 5957408449, 6016363676, 6074749009, 6132564205, 6189808995, 6246483594,
  6302588613, 6358123604, 6413088179, 6467481834, 6521304035, 6574554309, 6627232063, 6679336673, 6730868037, 6781825466,
  6832208238, 6882015599, 6931246762, 6979900907, 7027977179, 7075474788, 7122392808, 7168730278, 7214486198, 7259659637,
  7304249519, 7348254729, 7391674221, 7434506799, 7476751558, 7518407328, 7559472780, 7599946541, 7639827191, 7679113264,
  7717803367, 7755895935, 7793389352, 7830281951, 7866572010, 7902257883, 7937337737, 7971809679, 8005671757, 8038922157,
  8071558904, 8103579657, 8134982322, 8165764664, 8195924245, 8225458792, 8254365694, 8282642562, 8310286589, 8337295105,
  8363665290, 8389394218, 8414478888, 8438916175, 8462702824, 8485835489, 8508310705, 8530124884, 8551274323, 8571755150,
  8591563493, 8610695180, 8629145878, 8646911084, 8663986112, 8680366082, 8696045910, 8711020288, 8725283673, 8738830269,
  8751654070, 8763748687, 8775107408, 8785723169, 8795588519, 8804695579, 8813036001, 8820600910, 8827380867, 8833365723,
  8838544564, 8842905594, 8846435976, 8849121646, 8850947030, 8851894695, 8851944823, 8851073574, 8849817960, 8848176277,
  8846146793, 8843727768, 8840979041, 8837927858, 8834479797, 8830633056, 8826381547, 8821727694, 8816669638, 8811205498,
  8805333375, 8799046960, 8792348705, 8785236650, 8777708812, 8769763190, 8761393239, 8752592329, 8743367502, 8733725885,
  8723646867, 8713123589, 8702172598, 8690787003, 8678969342, 8666741306, 8654067119, 8640939637, 8627361352, 8613339691,
  8598862449, 8583927196, 8568531464, 8552672775, 8536348609, 8519561520, 8502308960, 8484583175, 8466381509, 8447706550,
  8428555609, 8408936607, 8388836161, 8368235285, 8347141917, 8325553174, 8303559748, 8280987336, 8257916222, 8234343390,
  8210265785, 8185680308, 8160583818, 8134973130, 8108845015, 8082190294, 8055011552, 8027305416, 7999068467, 7970297233,
  7940988192, 7911131577, 7880729957, 7849779647, 7818276918, 7786217958, 7753592440, 7720402920, 7686645430, 7652315909,
  7617410245, 7581924259, 7545853702, 7509194254, 7471934595, 7434077195, 7395617510, 7356550916, 7316872708, 7276578099,
  7235749990, 7194456754, 7152517046, 7109940474, 7066706752, 7022810374, 6978261121, 6933037899, 6887134908, 6840641258,
  6793455750, 6745572196, 6696984313, 6647685656, 6597669662, 6546929645, 6495475896, 6443284243, 6390347557, 6336658513,
  6282227657, 6227029300, 6171055642, 6114317381, 6056787570, 5998515392, 5939453976, 5879575057, 5818869617, 5757328367,
  5694941799, 5631721010, 5567635076, 5502673702, 5436826333, 5370082074, 5302452222, 5233902747, 5164421777, 5093997107,
  5022650461, 4950352670, 4877038333, 4802747978, 4727455112, 4651122598, 4573776273, 4495355952, 4415897035, 4335325101,
  4253661322, 4170876879, 4086950917, 4001867495, 3915602305, 3828129834, 3739431146, 3649482566, 3558259551, 3465738331,
  3371886545, 3276700104, 3180123620, 3082125204, 2982671230, 2881725894, 2779250922, 2675206450, 2569548830, 2462232534,
  2353208110, 2242433987, 2129838160, 2015358672, 1898928317, 1780473368, 1659912899, 1537158209, 1412110411, 1284663554,
  1154686067, 1022036387, 886551644, 748041230, 606281191, 460997719, 311855453, 158426765, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 338 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 208 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 60176952 60643440 1000000 tailC_130_1024 208 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 118723433995 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    118723433995 * 466488 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 338, (runPrimalTours 338 130 1024 40 (gsInitList180 338)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 338) (b := 130) (epsP := 1024) (s_sub_b := 208) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 60176952) (bp := 60643440) (p := 466488) (q := 1000000)
    (D := 1000000000) (A := 118723433995) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 338 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 166) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 338 W14_D_FIN W14_EPS_172 (runCone 338 w14OuterCone c172_out) = 101994587 := by
  change gsClosingVal 338 172 44000 c172_out = 101994587
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 101994587 D24 (20898462 * 20898462) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 338 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 338 338 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 338 338 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 338, (gsSchedUQ24_180 338 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 338 w14OuterStages = (runPrimalTours 338 172 W14_EPS_172 13 (runPrimalTours 338 130 W14_EPS_PRE 40 (gsInitList180 338))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 338 w14OuterStages = (runPrimalTours 338 172 44000 13 (runPrimalTours 338 130 1024 40 (gsInitList180 338))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 338 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 338) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 338) (le_refl 338)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 338) (le_refl 338)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 101994587 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 338 W14_D_FIN W14_EPS_172
            (runCone 338 w14OuterCone (gsSchedUQ24_180 338 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 338 W14_D_FIN W14_EPS_172 (runCone 338 w14OuterCone c172_out) := hmono_n
      _ = 101994587 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((101994587 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((20898462 * 20898462 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
