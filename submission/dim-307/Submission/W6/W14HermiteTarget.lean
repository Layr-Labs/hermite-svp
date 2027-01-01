import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 307` Hermite Multiplier (`gamma = 15959719 / 1000000 = 15.959719`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x10` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `92948032` (`gamma_exact = 15.959707 <= 15.959719`).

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
def W14_GAMMA_NUM : Nat := 15959719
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
[0, 772921728, 1540791680, 2303609856, 3061376256, 3814090880, 4561753728, 5304364800, 6041924096, 6774431616,
  7501887360, 8224291328, 8941643520, 9653943936, 10361192576, 11063389440, 11760534528, 12452627840, 13139669376, 13821659136,
  14498597120, 15170483328, 15837317760, 16499100416, 17155831296, 17807510400, 18454137728, 19095713280, 19732237056, 20363709056,
  20990129280, 21611497728, 22227814400, 22839079296, 23445292416, 24046453760, 24642563328, 25233621120, 25819627136, 26400581376,
  26976483840, 27547334528, 28113133440, 28673880576, 29229575936, 29780219520, 30325811328, 30866351360, 31401839616, 31932276096,
  32457660800, 32977993728, 33493274880, 34003504256, 34508681856, 35008807680, 35503881728, 35993904000, 36478874496, 36958793216,
  37433660160, 37903475328, 38368238720, 38827950336, 39282610176, 39732218240, 40176774528, 40616279040, 41050731776, 41480132736,
  41904481920, 42323779328, 42738024960, 43147218816, 43551360896, 43950451200, 44344489728, 44733476480, 45117411456, 45496294656,
  45870126080, 46238905728, 46602633600, 46961309696, 47314934016, 47663506560, 48007027328, 48345496320, 48678913536, 49007278976,
  49330592640, 49648854528, 49962064640, 50270222976, 50573329536, 50871384320, 51164387328, 51452338560, 51735238016, 52013085696,
  52285881600, 52553625728, 52816318080, 53073958656, 53326547456, 53574084480, 53816569728, 54054003200, 54286384896, 54513714816,
  54735992960, 54953219328, 55165393920, 55372516736, 55574587776, 55771607040, 55963574528, 56150490240, 56332354176, 56509166336,
  56680926720, 56847635328, 57009292160, 57165897216, 57317450496, 57463952000, 57605401728, 57741799680, 57873145856, 57999440256,
  58120682880, 58236873728, 58348012800, 58454100096, 58555135616, 58651119360, 58742051328, 58827931520, 58908759936, 58984536576,
  59055261440, 59120934528, 59181555840, 59237125376, 59287643136, 59333109120, 59373523328, 59408885760, 59439196416, 59464455296,
  59484662400, 59499817728, 59509921280, 59514973056, 59514973056, 59509921280, 59499817728, 59484662400, 59464455296, 59439196416,
  59408885760, 59373523328, 59333109120, 59287643136, 59237125376, 59181555840, 59120934528, 59055261440, 58984536576, 58908759936,
  58827931520, 58742051328, 58651119360, 58555135616, 58454100096, 58348012800, 58236873728, 58120682880, 57999440256, 57873145856,
  57741799680, 57605401728, 57463952000, 57317450496, 57165897216, 57009292160, 56847635328, 56680926720, 56509166336, 56332354176,
  56150490240, 55963574528, 55771607040, 55574587776, 55372516736, 55165393920, 54953219328, 54735992960, 54513714816, 54286384896,
  54054003200, 53816569728, 53574084480, 53326547456, 53073958656, 52816318080, 52553625728, 52285881600, 52013085696, 51735238016,
  51452338560, 51164387328, 50871384320, 50573329536, 50270222976, 49962064640, 49648854528, 49330592640, 49007278976, 48678913536,
  48345496320, 48007027328, 47663506560, 47314934016, 46961309696, 46602633600, 46238905728, 45870126080, 45496294656, 45117411456,
  44733476480, 44344489728, 43950451200, 43551360896, 43147218816, 42738024960, 42323779328, 41904481920, 41480132736, 41050731776,
  40616279040, 40176774528, 39732218240, 39282610176, 38827950336, 38368238720, 37903475328, 37433660160, 36958793216, 36478874496,
  35993904000, 35503881728, 35008807680, 34508681856, 34003504256, 33493274880, 32977993728, 32457660800, 31932276096, 31401839616,
  30866351360, 30325811328, 29780219520, 29229575936, 28673880576, 28113133440, 27547334528, 26976483840, 26400581376, 25819627136,
  25233621120, 24642563328, 24046453760, 23445292416, 22839079296, 22227814400, 21611497728, 20990129280, 20363709056, 19732237056,
  19095713280, 18454137728, 17807510400, 17155831296, 16499100416, 15837317760, 15170483328, 14498597120, 13821659136, 13139669376,
  12452627840, 11760534528, 11063389440, 10361192576, 9653943936, 8941643520, 8224291328, 7501887360, 6774431616, 6041924096,
  5304364800, 4561753728, 3814090880, 3061376256, 2303609856, 1540791680, 772921728, 0]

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
[0, 112019839, 223325830, 333917929, 443796079, 552960206, 661410217, 769146005, 876167441, 982474381,
  1088066658, 1192944086, 1297106458, 1400553545, 1503285096, 1605300835, 1706600462, 1807183651, 1907050050, 2006199280,
  2104630932, 2202344568, 2299339721, 2395615890, 2491172542, 2586009107, 2680124978, 2773519512, 2866192023, 2958141785,
  3049368027, 3139869931, 3229646632, 3318697213, 3407020703, 3494616074, 3581482237, 3667618037, 3753022253, 3837693588,
  3921630668, 4004832034, 4087296134, 4169021317, 4250005823, 4330247769, 4409745139, 4488495763, 4566497297, 4643747187,
  4720247555, 4796000569, 4871008277, 4945272566, 5018795368, 5091578579, 5163624778, 5234935183, 5305511621, 5375355881,
  5444469715, 5512854838, 5580512928, 5647445624, 5713654529, 5779141163, 5843907053, 5907953690, 5971282527, 6033894978,
  6095792419, 6156976142, 6217447448, 6277207599, 6336257820, 6394599295, 6452233122, 6509160409, 6565382226, 6620899602,
  6675713527, 6729824952, 6783234787, 6835943903, 6887953076, 6939263096, 6989874712, 7039788631, 7089005519, 7137526000,
  7185351331, 7232483285, 7278922226, 7324668590, 7369722654, 7414084649, 7457754881, 7500733491, 7543020575, 7584616912,
  7625522498, 7665737281, 7705261161, 7744093990, 7782235570, 7819685653, 7856444073, 7892510479, 7927884467, 7962565581,
  7996553450, 8029847507, 8062447130, 8094351785, 8125560734, 8156073622, 8185889739, 8215008161, 8243427902, 8271147914,
  8298167081, 8324484384, 8350098572, 8375008326, 8399212255, 8422708896, 8445496883, 8467574599, 8488940350, 8509592359,
  8529529032, 8548748561, 8567248650, 8585027333, 8602082455, 8618411592, 8634012537, 8648882639, 8663019538, 8676420320,
  8689082258, 8701002424, 8712177751, 8722605075, 8732281068, 8741202233, 8749364954, 8756765460, 8763399822, 8769263959,
  8774353571, 8778664362, 8782191642, 8784930513, 8786875856, 8788022318, 8788364291, 8787895905, 8786611001, 8784503118,
  8781565464, 8777790981, 8773172112, 8767700884, 8761368869, 8754167138, 8746086210, 8737115997, 8727245731, 8716463913,
  8704758127, 8692114965, 8678519877, 8663956967, 8648408748, 8631855779, 8614276215, 8595645147, 8575932877, 8555744959,
  8535089315, 8513952566, 8492315727, 8470186741, 8447562726, 8424534378, 8400927396, 8376822066, 8352215377, 8327104276,
  8301485667, 8275356413, 8248713331, 8221553195, 8193866831, 8165656826, 8136919811, 8107652370, 8077851035, 8047512286,
  8016626362, 7985195835, 7953217023, 7920686201, 7887599561, 7853946781, 7819730420, 7784946514, 7749591007, 7713659791,
  7677148691, 7640053464, 7602369793, 7564086364, 7525205651, 7485723115, 7445634137, 7404934017, 7363617974, 7321768914,
  7279455215, 7236495538, 7192899497, 7148646811, 7103731981, 7058164794, 7011924162, 6965004292, 6917494300, 6869292993,
  6820394192, 6770791620, 6720478839, 6669449294, 6617696307, 6565230176, 6512026739, 6458078874, 6403379265, 6347938466,
  6291730798, 6234748471, 6177002193, 6118465026, 6059186162, 5999118743, 5938234514, 5876524469, 5813979330, 5750589601,
  5686366392, 5621278792, 5555316519, 5488469033, 5420725453, 5352097091, 5282549932, 5212072121, 5140651469, 5068309718,
  4995017718, 4920710086, 4845427370, 4769143098, 4691820155, 4613484400, 4534075673, 4453629398, 4372071180, 4289422219,
  4205653724, 4120744873, 4034679755, 3947434097, 3858982422, 3769305832, 3678380693, 3586182506, 3492687546, 3397863502,
  3301706338, 3204160723, 3105194828, 3004775094, 2902865788, 2799428715, 2694424096, 2587808375, 2479536127, 2369558013,
  2257832587, 2144287985, 2028862408, 1911488829, 1792093725, 1670596407, 1546908449, 1420931291, 1292559371, 1161661595,
  1028096999, 891703479, 752291451, 609638393, 463472645, 313462428, 159187277, 0]

private def eVec130 : List Nat :=
[0, 19188964, 38191540, 57007144, 75635212, 94075202, 112326588, 130388865, 148261549, 165944171,
  183436282, 200737452, 217847268, 234765334, 251491272, 268024722, 284365340, 300512799, 316466788, 332227013,
  347793195, 363165071, 378342395, 393324934, 408112472, 422704806, 437101750, 451303130, 465308787, 479118578,
  492732371, 506150048, 519371507, 532396656, 545225418, 557857729, 570293534, 582532796, 594575486, 606421590,
  618071102, 629524032, 640780399, 651840234, 662703579, 673370486, 683841021, 694115257, 704193279, 714075183,
  723762477, 733256658, 742559212, 751671613, 760595323, 769331794, 777882466, 786248769, 794432120, 802433928,
  810255588, 817898486, 825363997, 832653486, 839768307, 846709804, 853479309, 860078146, 866507628, 872769056,
  878863725, 884792917, 890557904, 896159950, 901600308, 906880222, 912000927, 916963646, 921769595, 926419980,
  930915998, 935258836, 939449672, 943489676, 947380008, 951121819, 954716252, 958164440, 961467508, 964626574,
  967642743, 970517116, 973250783, 975844827, 978300321, 980618332, 982799917, 984846126, 986757999, 988536570,
  990182865, 991697901, 993082687, 994338226, 995465512, 996465532, 997339264, 998087679, 998711743, 999212410,
  999590632, 999847349, 999983496, 1000000000, 999897782, 999677756, 999340827, 998887894, 998319850, 997637581,
  996841965, 995933874, 994914173, 993783721, 992543369, 991193963, 989736342, 988171339, 986499779, 984722482,
  982840261, 980853924, 978764271, 976572097, 974278191, 971883335, 969388306, 966793874, 964100804, 961309855,
  958421780, 955437326, 952357233, 949182239, 945913073, 942550458, 939095115, 935547757, 931909090, 928179818,
  924360638, 920452241, 916455313, 912370535, 908198584, 903940130, 899595838, 895166368, 890652376, 886054512,
  881373421, 876609743, 871764114, 866837163, 861829517, 856741796, 851574617, 846328590, 841004321, 835602414,
  830123464, 824568065, 818936805, 813230267, 807449030, 801593669, 795664754, 789662851, 783588522, 777514193,
  771439864, 765365535, 759291206, 753216877, 747142548, 741068219, 734993890, 728919561, 722845232, 716770903,
  710696574, 704622245, 698547916, 692473587, 686399258, 680324929, 674250600, 668176271, 662101942, 656027613,
  649953284, 643878955, 637804626, 631730297, 625655968, 619581639, 613507310, 607432981, 601358652, 595284323,
  589209994, 583135665, 577061336, 570987007, 564912678, 558838349, 552764020, 546689691, 540615362, 534541033,
  528466704, 522392375, 516318046, 510243717, 504169388, 498095059, 492020730, 485946400, 479872070, 473797740,
  467723410, 461649080, 455574750, 449500420, 443426090, 437351760, 431277430, 425203100, 419128770, 413054440,
  406980110, 400905780, 394831450, 388757120, 382682790, 376608460, 370534130, 364459800, 358385470, 352311140,
  346236810, 340162480, 334088150, 328013820, 321939490, 315865160, 309790830, 303716500, 297642170, 291567840,
  285493510, 279419180, 273344850, 267270520, 261196190, 255121860, 249047530, 242973200, 236898870, 230824540,
  224750210, 218675880, 212601550, 206527220, 200452890, 194378560, 188304230, 182229900, 176155570, 170081240,
  164006910, 157932580, 151858250, 145783920, 139709590, 133635260, 127560930, 121486600, 115412270, 109337940,
  103263610, 97189280, 91114950, 85040620, 78966290, 72891960, 66817630, 60743300, 54668970, 48594640,
  42520310, 36445980, 30371650, 24297320, 18222990, 12148660, 6074330, 0]

private def u130 : List Nat :=
[0, 112019840, 223325831, 333917930, 443796080, 552960207, 661410218, 769146006, 876167442, 982474382,
  1088066659, 1192944087, 1297106459, 1400553546, 1503285097, 1605300836, 1706600463, 1807183652, 1907050051, 2006199281,
  2104630933, 2202344569, 2299339722, 2395615891, 2491172543, 2586009108, 2680124979, 2773519513, 2866192024, 2958141786,
  3049368028, 3139869932, 3229646633, 3318697214, 3407020704, 3494616075, 3581482238, 3667618038, 3753022254, 3837693589,
  3921630669, 4004832035, 4087296135, 4169021318, 4250005824, 4330247770, 4409745140, 4488495764, 4566497298, 4643747188,
  4720247556, 4796000570, 4871008278, 4945272567, 5018795369, 5091578580, 5163624779, 5234935184, 5305511622, 5375355882,
  5444469716, 5512854839, 5580512929, 5647445625, 5713654530, 5779141164, 5843907054, 5907953691, 5971282528, 6033894979,
  6095792420, 6156976143, 6217447449, 6277207600, 6336257821, 6394599296, 6452233123, 6509160410, 6565382227, 6620899603,
  6675713528, 6729824953, 6783234788, 6835943904, 6887953077, 6939263097, 6989874713, 7039788632, 7089005520, 7137526001,
  7185351332, 7232483286, 7278922227, 7324668591, 7369722655, 7414084650, 7457754882, 7500733492, 7543020576, 7584616913,
  7625522499, 7665737282, 7705261162, 7744093991, 7782235571, 7819685654, 7856444074, 7892510480, 7927884468, 7962565582,
  7996553451, 8029847508, 8062447131, 8094351786, 8125560735, 8156073623, 8185889740, 8215008162, 8243427903, 8271147915,
  8298167082, 8324484385, 8350098573, 8375008327, 8399212256, 8422708897, 8445496884, 8467574600, 8488940351, 8509592360,
  8529529033, 8548748562, 8567248651, 8585027334, 8602082456, 8618411593, 8634012538, 8648882640, 8663019539, 8676420321,
  8689082259, 8701002425, 8712177752, 8722605076, 8732281069, 8741202234, 8749364955, 8756765461, 8763399823, 8769263960,
  8774353572, 8778664363, 8782191643, 8784930514, 8786875857, 8788022319, 8788364292, 8787895906, 8786611002, 8784503119,
  8781565465, 8777790982, 8773172113, 8767700885, 8761368870, 8754167139, 8746086211, 8737115998, 8727245732, 8716463914,
  8704758128, 8692114966, 8678519878, 8663956968, 8648408749, 8631855780, 8614276216, 8595645148, 8575932878, 8555744960,
  8535089316, 8513952567, 8492315728, 8470186742, 8447562727, 8424534379, 8400927397, 8376822067, 8352215378, 8327104277,
  8301485668, 8275356414, 8248713332, 8221553196, 8193866832, 8165656827, 8136919812, 8107652371, 8077851036, 8047512287,
  8016626363, 7985195836, 7953217024, 7920686202, 7887599562, 7853946782, 7819730421, 7784946515, 7749591008, 7713659792,
  7677148692, 7640053465, 7602369794, 7564086365, 7525205652, 7485723116, 7445634138, 7404934018, 7363617975, 7321768915,
  7279455216, 7236495539, 7192899498, 7148646812, 7103731982, 7058164795, 7011924163, 6965004293, 6917494301, 6869292994,
  6820394193, 6770791621, 6720478840, 6669449295, 6617696308, 6565230177, 6512026740, 6458078875, 6403379266, 6347938467,
  6291730799, 6234748472, 6177002194, 6118465027, 6059186163, 5999118744, 5938234515, 5876524470, 5813979331, 5750589602,
  5686366393, 5621278793, 5555316520, 5488469034, 5420725454, 5352097092, 5282549933, 5212072122, 5140651470, 5068309719,
  4995017719, 4920710087, 4845427371, 4769143099, 4691820156, 4613484401, 4534075674, 4453629399, 4372071181, 4289422220,
  4205653725, 4120744874, 4034679756, 3947434098, 3858982423, 3769305833, 3678380694, 3586182507, 3492687547, 3397863503,
  3301706339, 3204160724, 3105194829, 3004775095, 2902865789, 2799428716, 2694424097, 2587808376, 2479536128, 2369558014,
  2257832588, 2144287986, 2028862409, 1911488830, 1792093726, 1670596408, 1546908450, 1420931292, 1292559372, 1161661596,
  1028097000, 891703480, 752291452, 609638394, 463472646, 313462429, 159187278, 0]

private def c172_out : List Nat :=
[0, 92948034, 185315360, 277102663, 368310608, 458939813, 548990875, 638464404, 727360991, 815681269,
  903425789, 990594989, 1077189351, 1163209336, 1248655932, 1333529105, 1417829290, 1501556902, 1584712335, 1667295962,
  1749308137, 1830749193, 1911619442, 1991919141, 2071648561, 2150807951, 2229397539, 2307417531, 2384868112, 2461749409,
  2538061564, 2613804695, 2688978899, 2763584249, 2837620759, 2911088457, 2983987348, 3056317413, 3128078610, 3199270872,
  3269894108, 3339948203, 3409432976, 3478348262, 3546693870, 3614469584, 3681675161, 3748310332, 3814375312, 3879870711,
  3944796083, 4009151039, 4072935074, 4136147655, 4198788309, 4260856443, 4322351433, 4383273177, 4443620986, 4503394138,
  4562591879, 4621213423, 4679257948, 4736724600, 4793612589, 4849920990, 4905648840, 4960795140, 5015358959, 5069339221,
  5122734811, 5175544684, 5227767642, 5279402782, 5330448932, 5380904764, 5430768905, 5480039935, 5528716389, 5576796872,
  5624279820, 5671163617, 5717446596, 5763127035, 5808203288, 5852673522, 5896535844, 5939788302, 5982429081, 6024456208,
  6065867340, 6106660385, 6146833107, 6186383068, 6225307995, 6263605277, 6301272525, 6338306931, 6374705827, 6410466392,
  6445585700, 6480060750, 6513888417, 6547065446, 6579588490, 6611454085, 6642658644, 6673198462, 6703069669, 6732268391,
  6760790457, 6788631534, 6815787119, 6842252527, 6868022876, 6893093083, 6917457840, 6941111605, 6964048580, 6986262760,
  7007747756, 7028496856, 7048502997, 7067758726, 7086256166, 7103986968, 7120942257, 7137112594, 7152487829, 7167057049,
  7180808458, 7193729219, 7205805268, 7217021031, 7227359076, 7236799584, 7245318714, 7253453480, 7261202176, 7268563071,
  7275534425, 7282176077, 7288515273, 7294457592, 7300001231, 7305140101, 7309876627, 7314208950, 7318135190, 7321653446,
  7324757411, 7327449536, 7329727860, 7331590402, 7333035160, 7334055588, 7334645057, 7334810609, 7334559371, 7333870732,
  7332737833, 7331177221, 7329182005, 7326754724, 7323917067, 7320633259, 7316896156, 7312708250, 7308076968, 7302990105,
  7297445231, 7291439878, 7284971568, 7278037781, 7270641072, 7262778891, 7254443485, 7245632198, 7236347618, 7226587057,
  7216358434, 7205648368, 7194437871, 7182734883, 7170536519, 7157933473, 7144751441, 7131070706, 7116888253, 7102201027,
  7087005929, 7071299818, 7055079509, 7038341773, 7021077431, 7003289068, 6984973312, 6966126742, 6946745888, 6926827226,
  6906360990, 6885349750, 6863789820, 6841677471, 6819008890, 6795773752, 6771974612, 6747607501, 6722668359, 6697153074,
  6671057467, 6644377289, 6617108220, 6589238941, 6560771920, 6531702614, 6502026399, 6471738570, 6440834340, 6409396610,
  6377493753, 6344944425, 6311758232, 6277914889, 6243408890, 6208250017, 6172417174, 6135904562, 6098801291, 6061006162,
  6022512987, 5983315483, 5943407205, 5902781590, 5861431953, 5819368583, 5776567310, 5733021004, 5688722339, 5643681862,
  5597873884, 5551290605, 5503942724, 5455803293, 5406921494, 5357250458, 5306761918, 5255446857, 5203295987, 5150299798,
  5096469388, 5041773833, 4986202838, 4929745848, 4872391969, 4814152497, 4754993402, 4694902812, 4633868521, 4571912254,
  4509004843, 4445080885, 4380180909, 4314278422, 4247336287, 4179380341, 4110350400, 4040281863, 3969100308, 3896826909,
  3823432845, 3748897263, 3673204220, 3596329409, 3518247317, 3438939008, 3358380807, 3276548172, 3193417331, 3108955924,
  3023159862, 2935973758, 2847365721, 2757302127, 2665747170, 2572662578, 2478008485, 2381741244, 2283815327, 2184181283,
  2082797539, 1979592091, 1874502983, 1767463007, 1658398437, 1547228347, 1433864036, 1318206617, 1200150140, 1079563032,
  956303731, 830209368, 701089333, 568719674, 432826581, 293074694, 149036385, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 307 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 177 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 50828322 51222340 1000000 tailC_130_1024 177 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 101037390297 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    101037390297 * 394018 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 307, (runPrimalTours 307 130 1024 40 (gsInitList180 307)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 307) (b := 130) (epsP := 1024) (s_sub_b := 177) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 50828322) (bp := 51222340) (p := 394018) (q := 1000000)
    (D := 1000000000) (A := 101037390297) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 307 172 44000 10 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 135) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 307 W14_D_FIN W14_EPS_172 (runCone 307 w14OuterCone c172_out) = 92948032 := by
  change gsClosingVal 307 172 44000 c172_out = 92948032
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 92948032 D24 (15959719 * 15959719) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 307 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 307 307 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 307 307 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 307, (gsSchedUQ24_180 307 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 307 w14OuterStages = (runPrimalTours 307 172 W14_EPS_172 10 (runPrimalTours 307 130 W14_EPS_PRE 40 (gsInitList180 307))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 307 w14OuterStages = (runPrimalTours 307 172 44000 10 (runPrimalTours 307 130 1024 40 (gsInitList180 307))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 307 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 307) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 307) (le_refl 307)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 307) (le_refl 307)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 92948032 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 307 W14_D_FIN W14_EPS_172
            (runCone 307 w14OuterCone (gsSchedUQ24_180 307 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 307 W14_D_FIN W14_EPS_172 (runCone 307 w14OuterCone c172_out) := hmono_n
      _ = 92948032 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((92948032 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((15959719 * 15959719 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
