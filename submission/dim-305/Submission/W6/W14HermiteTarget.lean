import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 305` Hermite Multiplier (`gamma = 15698778 / 1000000 = 15.698778`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x10` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `92394892` (`gamma_exact = 15.698770 <= 15.698778`).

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
def W14_GAMMA_NUM : Nat := 15698778
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 10 W14_EPS_172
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
[0, 767869952, 1530688128, 2288454528, 3041169152, 3788832000, 4531443072, 5269002368, 6001509888, 6728965632,
  7451369600, 8168721792, 8881022208, 9588270848, 10290467712, 10987612800, 11679706112, 12366747648, 13048737408, 13725675392,
  14397561600, 15064396032, 15726178688, 16382909568, 17034588672, 17681216000, 18322791552, 18959315328, 19590787328, 20217207552,
  20838576000, 21454892672, 22066157568, 22672370688, 23273532032, 23869641600, 24460699392, 25046705408, 25627659648, 26203562112,
  26774412800, 27340211712, 27900958848, 28456654208, 29007297792, 29552889600, 30093429632, 30628917888, 31159354368, 31684739072,
  32205072000, 32720353152, 33230582528, 33735760128, 34235885952, 34730960000, 35220982272, 35705952768, 36185871488, 36660738432,
  37130553600, 37595316992, 38055028608, 38509688448, 38959296512, 39403852800, 39843357312, 40277810048, 40707211008, 41131560192,
  41550857600, 41965103232, 42374297088, 42778439168, 43177529472, 43571568000, 43960554752, 44344489728, 44723372928, 45097204352,
  45465984000, 45829711872, 46188387968, 46542012288, 46890584832, 47234105600, 47572574592, 47905991808, 48234357248, 48557670912,
  48875932800, 49189142912, 49497301248, 49800407808, 50098462592, 50391465600, 50679416832, 50962316288, 51240163968, 51512959872,
  51780704000, 52043396352, 52301036928, 52553625728, 52801162752, 53043648000, 53281081472, 53513463168, 53740793088, 53963071232,
  54180297600, 54392472192, 54599595008, 54801666048, 54998685312, 55190652800, 55377568512, 55559432448, 55736244608, 55908004992,
  56074713600, 56236370432, 56392975488, 56544528768, 56691030272, 56832480000, 56968877952, 57100224128, 57226518528, 57347761152,
  57463952000, 57575091072, 57681178368, 57782213888, 57878197632, 57969129600, 58055009792, 58135838208, 58211614848, 58282339712,
  58348012800, 58408634112, 58464203648, 58514721408, 58560187392, 58600601600, 58635964032, 58666274688, 58691533568, 58711740672,
  58726896000, 58736999552, 58742051328, 58742051328, 58736999552, 58726896000, 58711740672, 58691533568, 58666274688, 58635964032,
  58600601600, 58560187392, 58514721408, 58464203648, 58408634112, 58348012800, 58282339712, 58211614848, 58135838208, 58055009792,
  57969129600, 57878197632, 57782213888, 57681178368, 57575091072, 57463952000, 57347761152, 57226518528, 57100224128, 56968877952,
  56832480000, 56691030272, 56544528768, 56392975488, 56236370432, 56074713600, 55908004992, 55736244608, 55559432448, 55377568512,
  55190652800, 54998685312, 54801666048, 54599595008, 54392472192, 54180297600, 53963071232, 53740793088, 53513463168, 53281081472,
  53043648000, 52801162752, 52553625728, 52301036928, 52043396352, 51780704000, 51512959872, 51240163968, 50962316288, 50679416832,
  50391465600, 50098462592, 49800407808, 49497301248, 49189142912, 48875932800, 48557670912, 48234357248, 47905991808, 47572574592,
  47234105600, 46890584832, 46542012288, 46188387968, 45829711872, 45465984000, 45097204352, 44723372928, 44344489728, 43960554752,
  43571568000, 43177529472, 42778439168, 42374297088, 41965103232, 41550857600, 41131560192, 40707211008, 40277810048, 39843357312,
  39403852800, 38959296512, 38509688448, 38055028608, 37595316992, 37130553600, 36660738432, 36185871488, 35705952768, 35220982272,
  34730960000, 34235885952, 33735760128, 33230582528, 32720353152, 32205072000, 31684739072, 31159354368, 30628917888, 30093429632,
  29552889600, 29007297792, 28456654208, 27900958848, 27340211712, 26774412800, 26203562112, 25627659648, 25046705408, 24460699392,
  23869641600, 23273532032, 22672370688, 22066157568, 21454892672, 20838576000, 20217207552, 19590787328, 18959315328, 18322791552,
  17681216000, 17034588672, 16382909568, 15726178688, 15064396032, 14397561600, 13725675392, 13048737408, 12366747648, 11679706112,
  10987612800, 10290467712, 9588270848, 8881022208, 8168721792, 7451369600, 6728965632, 6001509888, 5269002368, 4531443072,
  3788832000, 3041169152, 2288454528, 1530688128, 767869952, 0]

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
[0, 111324315, 221934681, 331831023, 441013250, 549481253, 657234905, 764274061, 870598554, 976208198,
  1081102786, 1185282089, 1288745856, 1391493811, 1493525654, 1594841059, 1695439674, 1795321119, 1894484987, 1992930839,
  2090658208, 2187666593, 2283955460, 2379524240, 2474372327, 2568499077, 2661903804, 2754585782, 2846544239, 2937778359,
  3028287276, 3118070073, 3207125779, 3295453366, 3383051744, 3469919760, 3556056191, 3641459742, 3726129038, 3810062619,
  3893258935, 3975716334, 4057433055, 4138407217, 4218636803, 4298119643, 4376853393, 4454835498, 4532068082, 4608553312,
  4684293236, 4759289740, 4833544758, 4907060185, 4979838600, 5051881221, 5123189875, 5193766351, 5263612401, 5332729740,
  5401120045, 5468784957, 5535726078, 5601944928, 5667443034, 5732221887, 5796282939, 5859627605, 5922257262, 5984173201,
  6045376723, 6105869090, 6165651526, 6224725217, 6283091260, 6340750763, 6397704796, 6453954388, 6509500529, 6564344170,
  6618486221, 6671927553, 6724668942, 6776711178, 6828055010, 6878701145, 6928650249, 6977902946, 7026460493, 7074324662,
  7121495819, 7167974399, 7213760679, 7258854890, 7303257338, 7346968164, 7389987463, 7432316016, 7473953818, 7514900817,
  7555156913, 7594721958, 7633595754, 7671778053, 7709268689, 7746067311, 7782173515, 7817586845, 7852306930, 7886333203,
  7919665042, 7952301913, 7984243077, 8015488181, 8046036514, 8075887152, 8105039109, 8133491336, 8161242719, 8188292238,
  8214638642, 8240280612, 8265216757, 8289445613, 8312965816, 8335775748, 8357873715, 8379257940, 8399926828, 8419878573,
  8439110878, 8457621777, 8475409115, 8492470468, 8508803629, 8524405946, 8539275061, 8553408059, 8566802213, 8579454595,
  8591362138, 8602521677, 8612929886, 8622583267, 8631478203, 8639610925, 8646977503, 8653573856, 8659395684, 8664438691,
  8668698187, 8672169274, 8674846833, 8676725510, 8677799699, 8678063529, 8677510841, 8676135174, 8673929736, 8670887469,
  8667000816, 8662261804, 8656662005, 8650192490, 8642843778, 8634605781, 8625467730, 8615418128, 8604444557, 8592533611,
  8579670739, 8565840044, 8551024041, 8535203287, 8518355939, 8500457087, 8481477033, 8462021331, 8442097903, 8421693370,
  8400788747, 8379391977, 8357500178, 8335204046, 8312329280, 8288956166, 8265081693, 8240702807, 8215816414, 8190419375,
  8164508509, 8138080589, 8111126441, 8083648651, 8055643852, 8027108626, 7998039507, 7968432974, 7938279266, 7907580955,
  7876334359, 7844535753, 7812181329, 7779260765, 7745776620, 7711724930, 7677101639, 7641902639, 7606123755, 7569760744,
  7532809289, 7495258076, 7457109578, 7418359258, 7379002496, 7339034592, 7298450765, 7257333921, 7215752438, 7173524977,
  7130661151, 7087140681, 7042958067, 6998123096, 6952614680, 6906427025, 6859649249, 6812180158, 6764013572, 6715143215,
  6665562650, 6615265321, 6564244550, 6512510635, 6460039414, 6406823765, 6352856372, 6298147789, 6242672337, 6186422225,
  6129408162, 6071603210, 6013056562, 5953721359, 5893569346, 5832591517, 5770778594, 5708121081, 5644630088, 5580274703,
  5515044646, 5448929375, 5381918011, 5314021865, 5245206922, 5175461327, 5104772891, 5033163356, 4960603572, 4887028156,
  4812477656, 4736925600, 4660334872, 4582731333, 4504054822, 4424340763, 4343514760, 4261598015, 4178561736, 4094385100,
  4009052198, 3922538756, 3834819297, 3745874923, 3655682000, 3564216029, 3471453284, 3377361456, 3281936507, 3185123107,
  3086889428, 2987201910, 2886024820, 2783319963, 2679047560, 2573164055, 2465624023, 2356378125, 2245384915, 2132572529,
  2017879168, 1901237805, 1782574917, 1661809815, 1538854073, 1413609131, 1285969427, 1155803867, 1022971487, 887310183,
  748630371, 606709529, 461275997, 311997996, 158455061, 0]

private def eVec130 : List Nat :=
[0, 19393080, 38595106, 57605483, 76423640, 95049026, 113481106, 131719370, 149763324, 167612493,
  185266422, 202724675, 219986831, 237052492, 253921274, 270592811, 287066756, 303342777, 319420561, 335299810,
  350980241, 366461591, 381743609, 396826061, 411708730, 426391411, 440873917, 455156073, 469237721, 483118716,
  496798928, 510278239, 523556546, 536633759, 549509803, 562184613, 574658140, 586930346, 599001205, 610870705,
  622538844, 634005633, 645271096, 656335267, 667198192, 677859927, 688320540, 698580111, 708640186, 718502300,
  728167975, 737638722, 746916041, 756001419, 764896334, 773602250, 782120621, 790452890, 798600488, 806564836,
  814347343, 821949409, 829372421, 836617757, 843686783, 850580855, 857301320, 863849512, 870226758, 876434372,
  882473658, 888345912, 894052419, 899594453, 904973279, 910190154, 915246323, 920143021, 924881477, 929462906,
  933888518, 938159510, 942277071, 946242383, 950056617, 953720933, 957236487, 960604421, 963825872, 966901966,
  969833822, 972622548, 975269246, 977775009, 980140921, 982368057, 984457484, 986410263, 988227445, 989910071,
  991459178, 992875793, 994160934, 995315613, 996340833, 997237591, 998006875, 998649665, 999166933, 999559647,
  999828763, 999975233, 1000000000, 999904000, 999688162, 999353408, 998900653, 998330805, 997644763, 996843423,
  995927670, 994898385, 993756441, 992502706, 991138038, 989663291, 988079312, 986386941, 984587013, 982680353,
  980667784, 978550120, 976328169, 974002734, 971574610, 969044588, 966413451, 963681978, 960850940, 957921102,
  954893226, 951768064, 948546366, 945228874, 941816324, 938309449, 934708974, 931015618, 927230096, 923353117,
  919385385, 915327598, 911180448, 906944622, 902620804, 898209670, 893711891, 889128134, 884459061, 879705327,
  874867584, 869946478, 864942650, 859856737, 854689370, 849441176, 844112776, 838704788, 833217823, 827652490,
  822009390, 816289122, 810492280, 804619453, 798671226, 792648177, 786550884, 780453591, 774356298, 768259005,
  762161712, 756064419, 749967126, 743869833, 737772540, 731675247, 725577954, 719480661, 713383368, 707286075,
  701188782, 695091489, 688994196, 682896903, 676799610, 670702317, 664605024, 658507731, 652410438, 646313145,
  640215852, 634118559, 628021266, 621923973, 615826680, 609729387, 603632094, 597534801, 591437508, 585340215,
  579242922, 573145629, 567048336, 560951043, 554853750, 548756457, 542659164, 536561871, 530464578, 524367284,
  518269990, 512172696, 506075402, 499978108, 493880814, 487783520, 481686226, 475588932, 469491638, 463394344,
  457297050, 451199756, 445102462, 439005168, 432907874, 426810580, 420713286, 414615992, 408518698, 402421404,
  396324110, 390226816, 384129522, 378032228, 371934934, 365837640, 359740346, 353643052, 347545758, 341448464,
  335351170, 329253876, 323156582, 317059288, 310961994, 304864700, 298767406, 292670112, 286572818, 280475524,
  274378230, 268280936, 262183642, 256086348, 249989054, 243891760, 237794466, 231697172, 225599878, 219502584,
  213405290, 207307996, 201210702, 195113408, 189016114, 182918820, 176821526, 170724232, 164626938, 158529644,
  152432350, 146335056, 140237762, 134140468, 128043174, 121945880, 115848586, 109751292, 103653998, 97556704,
  91459410, 85362116, 79264822, 73167528, 67070234, 60972940, 54875646, 48778352, 42681058, 36583764,
  30486470, 24389176, 18291882, 12194588, 6097294, 0]

private def u130 : List Nat :=
[0, 111324316, 221934682, 331831024, 441013251, 549481254, 657234906, 764274062, 870598555, 976208199,
  1081102787, 1185282090, 1288745857, 1391493812, 1493525655, 1594841060, 1695439675, 1795321120, 1894484988, 1992930840,
  2090658209, 2187666594, 2283955461, 2379524241, 2474372328, 2568499078, 2661903805, 2754585783, 2846544240, 2937778360,
  3028287277, 3118070074, 3207125780, 3295453367, 3383051745, 3469919761, 3556056192, 3641459743, 3726129039, 3810062620,
  3893258936, 3975716335, 4057433056, 4138407218, 4218636804, 4298119644, 4376853394, 4454835499, 4532068083, 4608553313,
  4684293237, 4759289741, 4833544759, 4907060186, 4979838601, 5051881222, 5123189876, 5193766352, 5263612402, 5332729741,
  5401120046, 5468784958, 5535726079, 5601944929, 5667443035, 5732221888, 5796282940, 5859627606, 5922257263, 5984173202,
  6045376724, 6105869091, 6165651527, 6224725218, 6283091261, 6340750764, 6397704797, 6453954389, 6509500530, 6564344171,
  6618486222, 6671927554, 6724668943, 6776711179, 6828055011, 6878701146, 6928650250, 6977902947, 7026460494, 7074324663,
  7121495820, 7167974400, 7213760680, 7258854891, 7303257339, 7346968165, 7389987464, 7432316017, 7473953819, 7514900818,
  7555156914, 7594721959, 7633595755, 7671778054, 7709268690, 7746067312, 7782173516, 7817586846, 7852306931, 7886333204,
  7919665043, 7952301914, 7984243078, 8015488182, 8046036515, 8075887153, 8105039110, 8133491337, 8161242720, 8188292239,
  8214638643, 8240280613, 8265216758, 8289445614, 8312965817, 8335775749, 8357873716, 8379257941, 8399926829, 8419878574,
  8439110879, 8457621778, 8475409116, 8492470469, 8508803630, 8524405947, 8539275062, 8553408060, 8566802214, 8579454596,
  8591362139, 8602521678, 8612929887, 8622583268, 8631478204, 8639610926, 8646977504, 8653573857, 8659395685, 8664438692,
  8668698188, 8672169275, 8674846834, 8676725511, 8677799700, 8678063530, 8677510842, 8676135175, 8673929737, 8670887470,
  8667000817, 8662261805, 8656662006, 8650192491, 8642843779, 8634605782, 8625467731, 8615418129, 8604444558, 8592533612,
  8579670740, 8565840045, 8551024042, 8535203288, 8518355940, 8500457088, 8481477034, 8462021332, 8442097904, 8421693371,
  8400788748, 8379391978, 8357500179, 8335204047, 8312329281, 8288956167, 8265081694, 8240702808, 8215816415, 8190419376,
  8164508510, 8138080590, 8111126442, 8083648652, 8055643853, 8027108627, 7998039508, 7968432975, 7938279267, 7907580956,
  7876334360, 7844535754, 7812181330, 7779260766, 7745776621, 7711724931, 7677101640, 7641902640, 7606123756, 7569760745,
  7532809290, 7495258077, 7457109579, 7418359259, 7379002497, 7339034593, 7298450766, 7257333922, 7215752439, 7173524978,
  7130661152, 7087140682, 7042958068, 6998123097, 6952614681, 6906427026, 6859649250, 6812180159, 6764013573, 6715143216,
  6665562651, 6615265322, 6564244551, 6512510636, 6460039415, 6406823766, 6352856373, 6298147790, 6242672338, 6186422226,
  6129408163, 6071603211, 6013056563, 5953721360, 5893569347, 5832591518, 5770778595, 5708121082, 5644630089, 5580274704,
  5515044647, 5448929376, 5381918012, 5314021866, 5245206923, 5175461328, 5104772892, 5033163357, 4960603573, 4887028157,
  4812477657, 4736925601, 4660334873, 4582731334, 4504054823, 4424340764, 4343514761, 4261598016, 4178561737, 4094385101,
  4009052199, 3922538757, 3834819298, 3745874924, 3655682001, 3564216030, 3471453285, 3377361457, 3281936508, 3185123108,
  3086889429, 2987201911, 2886024821, 2783319964, 2679047561, 2573164056, 2465624024, 2356378126, 2245384916, 2132572530,
  2017879169, 1901237806, 1782574918, 1661809816, 1538854074, 1413609132, 1285969428, 1155803868, 1022971488, 887310184,
  748630372, 606709530, 461275998, 311997997, 158455062, 0]

private def c172_out : List Nat :=
[0, 92394893, 184210429, 275447225, 366105878, 456186998, 545691176, 634619045, 722971156, 810747947,
  897949900, 984577476, 1070631663, 1156112427, 1241020203, 1325355406, 1409118430, 1492309648, 1574929414, 1656978061,
  1738455901, 1819363191, 1899700202, 1979467183, 2058664362, 2137291945, 2215350117, 2292839005, 2369758751, 2446109473,
  2521891268, 2597104209, 2671748310, 2745823599, 2819330081, 2892267738, 2964636526, 3036436379, 3107667206, 3178328892,
  3248421256, 3317944133, 3386897332, 3455280637, 3523093805, 3590336567, 3657009138, 3723112128, 3788645091, 3853607638,
  3917999264, 3981819437, 4045067683, 4107743408, 4169845989, 4231375325, 4292330725, 4352711468, 4412516801, 4471745936,
  4530398052, 4588472295, 4645967876, 4702883868, 4759219309, 4814973201, 4870144611, 4924732464, 4978735646, 5032153110,
  5084983659, 5137226390, 5188880131, 5239943554, 5290415286, 5340293908, 5389577953, 5438266028, 5486356568, 5533847957,
  5580738527, 5627026557, 5672710402, 5717788227, 5762258140, 5806118189, 5849366560, 5892001278, 5934020002, 5975420638,
  6016200951, 6056358503, 6095891021, 6134795894, 6173070733, 6210712731, 6247719218, 6284087374, 6319814273, 6354896914,
  6389332172, 6423116792, 6456247428, 6488720615, 6520532765, 6551680175, 6582158973, 6611965287, 6641094945, 6669543614,
  6697306791, 6724379790, 6750757731, 6776435530, 6801407878, 6825669234, 6849213800, 6872035572, 6894128160, 6915484852,
  6936098584, 6955961905, 6975066936, 6993405329, 7010968209, 7027746137, 7043728964, 7058905776, 7073264776, 7086793128,
  7099476769, 7111300124, 7122245760, 7132293859, 7141420581, 7150162938, 7158519226, 7166487713, 7174066659, 7181315903,
  7188262690, 7194812600, 7200963830, 7206710291, 7212054409, 7216994323, 7221528154, 7225654001, 7229365557, 7232665273,
  7235551189, 7238021322, 7240073671, 7241701691, 7242898751, 7243671895, 7244028249, 7243947201, 7243421893, 7242468873,
  7241081248, 7239261558, 7237031493, 7234355277, 7231225766, 7227645451, 7223621761, 7219142490, 7214205208, 7208807446,
  7202946727, 7196620532, 7189831414, 7182576825, 7174849011, 7166645316, 7157968328, 7148815358, 7139194327, 7129091852,
  7118488946, 7107393549, 7095802777, 7083807322, 7071232881, 7058159737, 7044584876, 7030505241, 7015917735, 7000819216,
  6985206499, 6969076354, 6952419604, 6935238832, 6917530667, 6899291688, 6880518425, 6861207354, 6841348710, 6820945061,
  6799992722, 6778487964, 6756426975, 6733799428, 6710607879, 6686848359, 6662516809, 6637609116, 6612121100, 6586048514,
  6559387036, 6532125348, 6504265918, 6475804203, 6446735579, 6417055341, 6386758703, 6355928565, 6324633300, 6292691563,
  6260112961, 6226877210, 6192978803, 6158427521, 6123202270, 6087297250, 6050801571, 6013614034, 5975728451, 5937138538,
  5897837852, 5857819828, 5817077782, 5775622003, 5733428321, 5690489606, 5646798533, 5602365648, 5557165261, 5511189573,
  5464449283, 5416917443, 5368643235, 5319579790, 5269698841, 5218991372, 5167448093, 5115059496, 5061836678, 5007748714,
  4952785310, 4896935911, 4840189623, 4782557742, 4724006238, 4664523239, 4604096540, 4542747865, 4480448045, 4417131679,
  4352839295, 4287544399, 4221209856, 4153861501, 4085439151, 4015978205, 3945404241, 3873738433, 3800951960, 3727023969,
  3651938518, 3575671299, 3498196799, 3419496082, 3339545473, 3258320429, 3175797180, 3091943365, 3006754895, 2920176382,
  2832175936, 2742719933, 2651772567, 2559295566, 2465249065, 2369589416, 2272271091, 2173244638, 2072468485, 1969870629,
  1865389112, 1758956727, 1650499748, 1539937249, 1427180529, 1312130702, 1194681816, 1074702299, 952050590, 826563818,
  698051375, 566289307, 431003806, 291859511, 148428794, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 305 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 175 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 50182290 50571300 1000000 tailC_130_1024 175 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 99948418266 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    99948418266 * 389010 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 305, (runPrimalTours 305 130 1024 40 (gsInitList180 305)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 305) (b := 130) (epsP := 1024) (s_sub_b := 175) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 50182290) (bp := 50571300) (p := 389010) (q := 1000000)
    (D := 1000000000) (A := 99948418266) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 305 172 44000 10 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 133) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 305 W14_D_FIN W14_EPS_172 (runCone 305 w14OuterCone c172_out) = 92394892 := by
  change gsClosingVal 305 172 44000 c172_out = 92394892
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 92394892 D24 (15698778 * 15698778) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 305 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 305 305 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 305 305 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 305, (gsSchedUQ24_180 305 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 305 w14OuterStages = (runPrimalTours 305 172 W14_EPS_172 10 (runPrimalTours 305 130 W14_EPS_PRE 40 (gsInitList180 305))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 305 w14OuterStages = (runPrimalTours 305 172 44000 10 (runPrimalTours 305 130 1024 40 (gsInitList180 305))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 305 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 305) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 305) (le_refl 305)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 305) (le_refl 305)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 92394892 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 305 W14_D_FIN W14_EPS_172
            (runCone 305 w14OuterCone (gsSchedUQ24_180 305 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 305 W14_D_FIN W14_EPS_172 (runCone 305 w14OuterCone c172_out) := hmono_n
      _ = 92394892 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((92394892 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((15698778 * 15698778 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
