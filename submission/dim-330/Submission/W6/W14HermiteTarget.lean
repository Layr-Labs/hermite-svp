import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 330` Hermite Multiplier (`gamma = 19438239 / 1000000 = 19.438239`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `99563419` (`gamma_exact = 19.437829 <= 19.438239`).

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
def W14_GAMMA_NUM : Nat := 19438239
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 12 W14_EPS_172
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
[0, 831017152, 1656982528, 2477896128, 3293757952, 4104568000, 4910326272, 5711032768, 6506687488, 7297290432,
  8082841600, 8863340992, 9638788608, 10409184448, 11174528512, 11934820800, 12690061312, 13440250048, 14185387008, 14925472192,
  15660505600, 16390487232, 17115417088, 17835295168, 18550121472, 19259896000, 19964618752, 20664289728, 21358908928, 22048476352,
  22732992000, 23412455872, 24086867968, 24756228288, 25420536832, 26079793600, 26733998592, 27383151808, 28027253248, 28666302912,
  29300300800, 29929246912, 30553141248, 31171983808, 31785774592, 32394513600, 32998200832, 33596836288, 34190419968, 34778951872,
  35362432000, 35940860352, 36514236928, 37082561728, 37645834752, 38204056000, 38757225472, 39305343168, 39848409088, 40386423232,
  40919385600, 41447296192, 41970155008, 42487962048, 43000717312, 43508420800, 44011072512, 44508672448, 45001220608, 45488716992,
  45971161600, 46448554432, 46920895488, 47388184768, 47850422272, 48307608000, 48759741952, 49206824128, 49648854528, 50085833152,
  50517760000, 50944635072, 51366458368, 51783229888, 52194949632, 52601617600, 53003233792, 53399798208, 53791310848, 54177771712,
  54559180800, 54935538112, 55306843648, 55673097408, 56034299392, 56390449600, 56741548032, 57087594688, 57428589568, 57764532672,
  58095424000, 58421263552, 58742051328, 59057787328, 59368471552, 59674104000, 59974684672, 60270213568, 60560690688, 60846116032,
  61126489600, 61401811392, 61672081408, 61937299648, 62197466112, 62452580800, 62702643712, 62947654848, 63187614208, 63422521792,
  63652377600, 63877181632, 64096933888, 64311634368, 64521283072, 64725880000, 64925425152, 65119918528, 65309360128, 65493749952,
  65673088000, 65847374272, 66016608768, 66180791488, 66339922432, 66494001600, 66643028992, 66787004608, 66925928448, 67059800512,
  67188620800, 67312389312, 67431106048, 67544771008, 67653384192, 67756945600, 67855455232, 67948913088, 68037319168, 68120673472,
  68198976000, 68272226752, 68340425728, 68403572928, 68461668352, 68514712000, 68562703872, 68605643968, 68643532288, 68676368832,
  68704153600, 68726886592, 68744567808, 68757197248, 68764774912, 68767300800, 68764774912, 68757197248, 68744567808, 68726886592,
  68704153600, 68676368832, 68643532288, 68605643968, 68562703872, 68514712000, 68461668352, 68403572928, 68340425728, 68272226752,
  68198976000, 68120673472, 68037319168, 67948913088, 67855455232, 67756945600, 67653384192, 67544771008, 67431106048, 67312389312,
  67188620800, 67059800512, 66925928448, 66787004608, 66643028992, 66494001600, 66339922432, 66180791488, 66016608768, 65847374272,
  65673088000, 65493749952, 65309360128, 65119918528, 64925425152, 64725880000, 64521283072, 64311634368, 64096933888, 63877181632,
  63652377600, 63422521792, 63187614208, 62947654848, 62702643712, 62452580800, 62197466112, 61937299648, 61672081408, 61401811392,
  61126489600, 60846116032, 60560690688, 60270213568, 59974684672, 59674104000, 59368471552, 59057787328, 58742051328, 58421263552,
  58095424000, 57764532672, 57428589568, 57087594688, 56741548032, 56390449600, 56034299392, 55673097408, 55306843648, 54935538112,
  54559180800, 54177771712, 53791310848, 53399798208, 53003233792, 52601617600, 52194949632, 51783229888, 51366458368, 50944635072,
  50517760000, 50085833152, 49648854528, 49206824128, 48759741952, 48307608000, 47850422272, 47388184768, 46920895488, 46448554432,
  45971161600, 45488716992, 45001220608, 44508672448, 44011072512, 43508420800, 43000717312, 42487962048, 41970155008, 41447296192,
  40919385600, 40386423232, 39848409088, 39305343168, 38757225472, 38204056000, 37645834752, 37082561728, 36514236928, 35940860352,
  35362432000, 34778951872, 34190419968, 33596836288, 32998200832, 32394513600, 31785774592, 31171983808, 30553141248, 29929246912,
  29300300800, 28666302912, 28027253248, 27383151808, 26733998592, 26079793600, 25420536832, 24756228288, 24086867968, 23412455872,
  22732992000, 22048476352, 21358908928, 20664289728, 19964618752, 19259896000, 18550121472, 17835295168, 17115417088, 16390487232,
  15660505600, 14925472192, 14185387008, 13440250048, 12690061312, 11934820800, 11174528512, 10409184448, 9638788608, 8863340992,
  8082841600, 7297290432, 6506687488, 5711032768, 4910326272, 4104568000, 3293757952, 2477896128, 1656982528, 831017152,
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
[0, 120050106, 239384205, 358002475, 475905090, 593092218, 709564021, 825320655, 940362270, 1054689012,
  1168301021, 1281198427, 1393381353, 1504849912, 1615604208, 1725644337, 1834970383, 1943582421, 2051480514, 2158664713,
  2265135058, 2370891577, 2475934284, 2580263180, 2683878253, 2786779478, 2888966811, 2990440195, 3091199555, 3191244800,
  3290575822, 3389192492, 3487094666, 3584282177, 3680754839, 3776512445, 3871554766, 3965881551, 4059492524, 4152387385,
  4244565808, 4336027441, 4426771905, 4516798791, 4606107661, 4694698048, 4782569451, 4869721336, 4956153134, 5041864239,
  5126854007, 5211121752, 5294666748, 5377488224, 5459585362, 5540957297, 5621603112, 5701521836, 5780712441, 5859173838,
  5936904872, 6013904322, 6090170891, 6165703205, 6240499805, 6314559139, 6387879556, 6460459295, 6532296475, 6603389079,
  6673734937, 6743331705, 6812176829, 6880272431, 6947620679, 7014223621, 7080083144, 7145201180, 7209579625, 7273221058,
  7336126697, 7398298369, 7459737863, 7520446931, 7580427288, 7639680612, 7698208542, 7756012681, 7813094549, 7869455673,
  7925097544, 7980021614, 8034229299, 8087721974, 8140500931, 8192567471, 8243922856, 8294568311, 8344505020, 8393734081,
  8442256602, 8490073653, 8537186263, 8583595422, 8629302081, 8674307150, 8718611500, 8762215907, 8805121161, 8847328011,
  8888837164, 8929649286, 8969765001, 9009185566, 9047912753, 9085946928, 9123288526, 9159937824, 9195895053, 9231160519,
  9265734363, 9299616681, 9332808252, 9365309072, 9397119089, 9428238203, 9458666266, 9488403080, 9517448397, 9545802051,
  9573463691, 9600432913, 9626709261, 9652292364, 9677181655, 9701376512, 9724876401, 9747680583, 9769788705, 9791200056,
  9811913712, 9831928687, 9851243932, 9869858333, 9887770870, 9904980292, 9921485280, 9937284443, 9952376317, 9966759538,
  9980432488, 9993393473, 10005640716, 10017172622, 10027987385, 10038082708, 10047456625, 10056106981, 10064031352, 10071227531,
  10077692867, 10083425000, 10088421016, 10092678188, 10096193588, 10098964149, 10100986707, 10102257934, 10102774333, 10102532287,
  10101528027, 10099757623, 10097216994, 10093901840, 10089807865, 10084930379, 10079264484, 10072805061, 10065546757, 10057483964,
  10048610812, 10038921142, 10028408493, 10017066073, 10004886824, 9991863189, 9977987195, 9963250414, 9947643917, 9931158223,
  9913783244, 9895508212, 9876321628, 9856211075, 9835163147, 9813163293, 9790195617, 9766242632, 9741284896, 9715300566,
  9688264732, 9660147696, 9631555012, 9602494602, 9572953087, 9542911482, 9512377730, 9481348949, 9449915835, 9417904087,
  9385393991, 9352382536, 9318866669, 9284843294, 9250309273, 9215261425, 9179696523, 9143605393, 9106990622, 9069848841,
  9032176634, 8993970533, 8955227018, 8915936328, 8876101035, 8835717457, 8794781869, 8753290463, 8711232917, 8668611790,
  8625423118, 8581662845, 8537326863, 8492410997, 8446911004, 8400822567, 8354134372, 8306848893, 8258961591, 8210467847,
  8161362961, 8111642152, 8061388326, 8010669861, 7959305418, 7907304610, 7854647158, 7801327562, 7747355609, 7692710211,
  7637385574, 7581470816, 7524864743, 7467561176, 7409553838, 7350836291, 7291401980, 7231244227, 7170373330, 7108765127,
  7046412496, 6983308121, 6919462556, 6854850122, 6789463029, 6723311985, 6656370051, 6588686421, 6520214236, 6450925241,
  6380810430, 6309860525, 6238066030, 6165438055, 6091945689, 6017578650, 5942326398, 5866178052, 5789144924, 5711192999,
  5632310422, 5552485004, 5471738487, 5390041721, 5307329323, 5223641841, 5138952803, 5053225094, 4966484573, 4878671080,
  4789820039, 4699857054, 4608803327, 4516630066, 4423316449, 4328846565, 4233196141, 4136339700, 4038258344, 3938928439,
  3838325486, 3736425760, 3633196950, 3528635020, 3422684639, 3315313978, 3206489478, 3096175406, 2984333567, 2870924182,
  2755903695, 2639226681, 2520843801, 2400713609, 2278764241, 2154933898, 2029155553, 1901355683, 1771453599, 1639360875,
  1504978951, 1368202265, 1228899723, 1086930361, 942132075, 794315281, 643257457, 488686943, 330271960, 167592043,
  0]

private def eVec130 : List Nat :=
[0, 17107248, 34071023, 50890809, 67566108, 84096437, 100481329, 116720335, 132813017, 148758957,
  164557749, 180209004, 195712347, 211067415, 226273864, 241331361, 256239586, 270998237, 285607021, 300065660,
  314373890, 328531460, 342538129, 356393672, 370097874, 383650535, 397051463, 410300482, 423397425, 436342138,
  449134478, 461774312, 474261520, 486595991, 498777627, 510806338, 522682046, 534404684, 545974193, 557390524,
  568653641, 579763514, 590720124, 601523462, 612173526, 622670327, 633013880, 643204213, 653241360, 663125365,
  672856280, 682434165, 691859088, 701131125, 710250362, 719216889, 728030806, 736692221, 745201247, 753558007,
  761762629, 769815249, 777716010, 785465062, 793062561, 800508669, 807803557, 814947399, 821940377, 828782681,
  835474503, 842016043, 848407509, 854650053, 860744821, 866692951, 872495571, 878153799, 883668746, 889041514,
  894273198, 899364882, 904317643, 909132550, 913810664, 918353036, 922760711, 927034725, 931176105, 935185874,
  939065042, 942814614, 946435587, 949928951, 953295687, 956536770, 959653164, 962645831, 965515721, 968263780,
  970890943, 973398142, 975786298, 978056328, 980209141, 982245638, 984166713, 985973255, 987666144, 989246256,
  990714456, 992071607, 993318563, 994456170, 995485271, 996406700, 997221285, 997929848, 998533205, 999032164,
  999427530, 999720098, 999910660, 1000000000, 999988897, 999878123, 999668446, 999360626, 998955417, 998453570,
  997855827, 997162927, 996375600, 995494574, 994520569, 993454300, 992296478, 991047806, 989708983, 988280703,
  986763654, 985158519, 983465975, 981686695, 979821345, 977870588, 975835082, 973715477, 971512421, 969226555,
  966858518, 964408940, 961878449, 959267667, 956577213, 953807698, 950959731, 948033916, 945030852, 941951132,
  938795346, 935564079, 932257913, 928877422, 925423180, 921895753, 918295704, 914623591, 910879970, 907065390,
  903180397, 899225533, 895201334, 891108336, 886947065, 882718049, 878421808, 874058859, 869629715, 865134886,
  860574876, 855950187, 851261317, 846508759, 841693004, 836814537, 831873841, 826871394, 821807671, 816683145,
  811498282, 806253546, 800949399, 795586297, 790164694, 784685039, 779147780, 773553359, 767902216, 762194788,
  756431507, 750612804, 744794101, 738975398, 733156695, 727337992, 721519289, 715700586, 709881883, 704063180,
  698244477, 692425774, 686607071, 680788368, 674969664, 669150960, 663332256, 657513552, 651694848, 645876144,
  640057440, 634238736, 628420032, 622601328, 616782624, 610963920, 605145216, 599326512, 593507808, 587689104,
  581870400, 576051696, 570232992, 564414288, 558595584, 552776880, 546958176, 541139472, 535320768, 529502064,
  523683360, 517864656, 512045952, 506227248, 500408544, 494589840, 488771136, 482952432, 477133728, 471315024,
  465496320, 459677616, 453858912, 448040208, 442221504, 436402800, 430584096, 424765392, 418946688, 413127984,
  407309280, 401490576, 395671872, 389853168, 384034464, 378215760, 372397056, 366578352, 360759648, 354940944,
  349122240, 343303536, 337484832, 331666128, 325847424, 320028720, 314210016, 308391312, 302572608, 296753904,
  290935200, 285116496, 279297792, 273479088, 267660384, 261841680, 256022976, 250204272, 244385568, 238566864,
  232748160, 226929456, 221110752, 215292048, 209473344, 203654640, 197835936, 192017232, 186198528, 180379824,
  174561120, 168742416, 162923712, 157105008, 151286304, 145467600, 139648896, 133830192, 128011488, 122192784,
  116374080, 110555376, 104736672, 98917968, 93099264, 87280560, 81461856, 75643152, 69824448, 64005744,
  58187040, 52368336, 46549632, 40730928, 34912224, 29093520, 23274816, 17456112, 11637408, 5818704,
  0]

private def u130 : List Nat :=
[0, 120050107, 239384206, 358002476, 475905091, 593092219, 709564022, 825320656, 940362271, 1054689013,
  1168301022, 1281198428, 1393381354, 1504849913, 1615604209, 1725644338, 1834970384, 1943582422, 2051480515, 2158664714,
  2265135059, 2370891578, 2475934285, 2580263181, 2683878254, 2786779479, 2888966812, 2990440196, 3091199556, 3191244801,
  3290575823, 3389192493, 3487094667, 3584282178, 3680754840, 3776512446, 3871554767, 3965881552, 4059492525, 4152387386,
  4244565809, 4336027442, 4426771906, 4516798792, 4606107662, 4694698049, 4782569452, 4869721337, 4956153135, 5041864240,
  5126854008, 5211121753, 5294666749, 5377488225, 5459585363, 5540957298, 5621603113, 5701521837, 5780712442, 5859173839,
  5936904873, 6013904323, 6090170892, 6165703206, 6240499806, 6314559140, 6387879557, 6460459296, 6532296476, 6603389080,
  6673734938, 6743331706, 6812176830, 6880272432, 6947620680, 7014223622, 7080083145, 7145201181, 7209579626, 7273221059,
  7336126698, 7398298370, 7459737864, 7520446932, 7580427289, 7639680613, 7698208543, 7756012682, 7813094550, 7869455674,
  7925097545, 7980021615, 8034229300, 8087721975, 8140500932, 8192567472, 8243922857, 8294568312, 8344505021, 8393734082,
  8442256603, 8490073654, 8537186264, 8583595423, 8629302082, 8674307151, 8718611501, 8762215908, 8805121162, 8847328012,
  8888837165, 8929649287, 8969765002, 9009185567, 9047912754, 9085946929, 9123288527, 9159937825, 9195895054, 9231160520,
  9265734364, 9299616682, 9332808253, 9365309073, 9397119090, 9428238204, 9458666267, 9488403081, 9517448398, 9545802052,
  9573463692, 9600432914, 9626709262, 9652292365, 9677181656, 9701376513, 9724876402, 9747680584, 9769788706, 9791200057,
  9811913713, 9831928688, 9851243933, 9869858334, 9887770871, 9904980293, 9921485281, 9937284444, 9952376318, 9966759539,
  9980432489, 9993393474, 10005640717, 10017172623, 10027987386, 10038082709, 10047456626, 10056106982, 10064031353, 10071227532,
  10077692868, 10083425001, 10088421017, 10092678189, 10096193589, 10098964150, 10100986708, 10102257935, 10102774334, 10102532288,
  10101528028, 10099757624, 10097216995, 10093901841, 10089807866, 10084930380, 10079264485, 10072805062, 10065546758, 10057483965,
  10048610813, 10038921143, 10028408494, 10017066074, 10004886825, 9991863190, 9977987196, 9963250415, 9947643918, 9931158224,
  9913783245, 9895508213, 9876321629, 9856211076, 9835163148, 9813163294, 9790195618, 9766242633, 9741284897, 9715300567,
  9688264733, 9660147697, 9631555013, 9602494603, 9572953088, 9542911483, 9512377731, 9481348950, 9449915836, 9417904088,
  9385393992, 9352382537, 9318866670, 9284843295, 9250309274, 9215261426, 9179696524, 9143605394, 9106990623, 9069848842,
  9032176635, 8993970534, 8955227019, 8915936329, 8876101036, 8835717458, 8794781870, 8753290464, 8711232918, 8668611791,
  8625423119, 8581662846, 8537326864, 8492410998, 8446911005, 8400822568, 8354134373, 8306848894, 8258961592, 8210467848,
  8161362962, 8111642153, 8061388327, 8010669862, 7959305419, 7907304611, 7854647159, 7801327563, 7747355610, 7692710212,
  7637385575, 7581470817, 7524864744, 7467561177, 7409553839, 7350836292, 7291401981, 7231244228, 7170373331, 7108765128,
  7046412497, 6983308122, 6919462557, 6854850123, 6789463030, 6723311986, 6656370052, 6588686422, 6520214237, 6450925242,
  6380810431, 6309860526, 6238066031, 6165438056, 6091945690, 6017578651, 5942326399, 5866178053, 5789144925, 5711193000,
  5632310423, 5552485005, 5471738488, 5390041722, 5307329324, 5223641842, 5138952804, 5053225095, 4966484574, 4878671081,
  4789820040, 4699857055, 4608803328, 4516630067, 4423316450, 4328846566, 4233196142, 4136339701, 4038258345, 3938928440,
  3838325487, 3736425761, 3633196951, 3528635021, 3422684640, 3315313979, 3206489479, 3096175407, 2984333568, 2870924183,
  2755903696, 2639226682, 2520843802, 2400713610, 2278764242, 2154933899, 2029155554, 1901355684, 1771453600, 1639360876,
  1504978952, 1368202266, 1228899724, 1086930362, 942132076, 794315282, 643257458, 488686944, 330271961, 167592044,
  0]

private def c172_out : List Nat :=
[0, 99563420, 198525510, 296887371, 394650087, 491814724, 588382330, 684353910, 779730423, 874512864,
  968702264, 1062299527, 1155305514, 1247721175, 1339547416, 1430785152, 1521435418, 1611499036, 1700976781, 1789869439,
  1878177833, 1965902712, 2053044805, 2139604823, 2225583459, 2310981387, 2395799291, 2480037838, 2563697645, 2646779309,
  2729283440, 2811210629, 2892561509, 2973336631, 3053536433, 3133161397, 3212211984, 3290689182, 3368592957, 3445923745,
  3522681959, 3598867994, 3674482223, 3749525000, 3823996658, 3897897509, 3971227811, 4043987833, 4116177825, 4187798015,
  4258848609, 4329329793, 4399241693, 4468584450, 4537358183, 4605562989, 4673198942, 4740266055, 4806764356, 4872693850,
  4938054518, 5002846318, 5067069183, 5130723022, 5193807720, 5256323096, 5318268984, 5379645195, 5440451511, 5500687690,
  5560353463, 5619449045, 5677975047, 5735931021, 5793316579, 5850131217, 5906374401, 5962045658, 6017144395, 6071669988,
  6125622335, 6179000747, 6231804502, 6284032846, 6335684992, 6386760120, 6437257375, 6487175967, 6536514970, 6585273423,
  6633450326, 6681044748, 6728055613, 6774481806, 6820322281, 6865575842, 6910241584, 6954318337, 6997804772, 7040699516,
  7083001149, 7124708205, 7165819291, 7206332842, 7246247242, 7285560824, 7324271866, 7362378722, 7399879559, 7436772484,
  7473055545, 7508726928, 7543784658, 7578226394, 7612050042, 7645253367, 7677833931, 7709789461, 7741117346, 7771815197,
  7801880206, 7831309705, 7860100873, 7888250784, 7915756437, 7942614707, 7968822339, 7994375987, 8019272186, 8043507348,
  8067077770, 8089979580, 8112208906, 8133761576, 8154633257, 8174819445, 8194315456, 8213116409, 8231217220, 8248612580,
  8265296948, 8281264526, 8296509310, 8311024910, 8324804614, 8337841358, 8350127691, 8361655734, 8372417139, 8382403031,
  8391603971, 8400009810, 8407609634, 8414391646, 8420343010, 8425449663, 8429696030, 8433064678, 8435535789, 8437085523,
  8438250892, 8439030192, 8439421691, 8439423649, 8439095905, 8438465704, 8437438626, 8436012868, 8434182341, 8431949471,
  8429312398, 8426269241, 8422818100, 8418952668, 8414675396, 8409984324, 8404877469, 8399352830, 8393403862, 8387023934,
  8380220090, 8372999456, 8365341420, 8357239124, 8348709116, 8339744503, 8330347825, 8320540772, 8310287568, 8299581069,
  8288423766, 8276823088, 8264766829, 8252252559, 8239277809, 8225840102, 8211936919, 8197570813, 8182739236, 8167434434,
  8151653751, 8135399775, 8118669817, 8101471798, 8083792335, 8065612441, 8046940056, 8027772296, 8008199853, 7988048424,
  7967398292, 7946246443, 7924589820, 7902425326, 7879749819, 7856560114, 7832852981, 7808619243, 7783861483, 7758576330,
  7732760363, 7706410112, 7679522053, 7652086421, 7624105784, 7595576457, 7566494711, 7536856734, 7506652199, 7475883662,
  7444547154, 7412638616, 7380153935, 7347088931, 7313439357, 7279200892, 7244362216, 7208925798, 7172887095, 7136241483,
  7098984257, 7061110631, 7022703505, 6983831252, 6944312527, 6904156937, 6863344198, 6821868803, 6779740533, 6736938294,
  6693456286, 6649383619, 6604619094, 6559156523, 6512989623, 6466111949, 6418516938, 6370197904, 6321165138, 6271394468,
  6220878765, 6169610704, 6117600831, 6064823456, 6011270780, 5956953502, 5901844674, 5845993478, 5789353045, 5731895108,
  5673610651, 5614490384, 5554524799, 5493724993, 5432060041, 5369519649, 5306093263, 5241769987, 5176561118, 5110432626,
  5043372639, 4975368952, 4906443289, 4836566481, 4765673127, 4693803755, 4620931871, 4547020340, 4472094997, 4396095659,
  4319057725, 4240906773, 4161663977, 4081300516, 3999795537, 3917133098, 3833288891, 3748237403, 3661959698, 3574432101,
  3485630069, 3395529832, 3304099029, 3211333571, 3117178070, 3021600636, 2924567645, 2826043291, 2725989302, 2624365813,
  2521129176, 2416233863, 2309630422, 2201277281, 2091102437, 1979043932, 1865034559, 1749000592, 1630861105, 1510527397,
  1387900582, 1262874708, 1135318203, 1005089506, 872025746, 735936315, 596597259, 453734770, 307013487, 156005782,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 330 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 200 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 57883977 58332690 1000000 tailC_130_1024 200 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 114015957678 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    114015957678 * 448713 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 330, (runPrimalTours 330 130 1024 40 (gsInitList180 330)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 330) (b := 130) (epsP := 1024) (s_sub_b := 200) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 57883977) (bp := 58332690) (p := 448713) (q := 1000000)
    (D := 1000000000) (A := 114015957678) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 330 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 158) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 330 W14_D_FIN W14_EPS_172 (runCone 330 w14OuterCone c172_out) = 99563419 := by
  change gsClosingVal 330 172 44000 c172_out = 99563419
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 99563419 D24 (19438239 * 19438239) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 330 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 330 330 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 330 330 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 330, (gsSchedUQ24_180 330 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 330 w14OuterStages = (runPrimalTours 330 172 W14_EPS_172 12 (runPrimalTours 330 130 W14_EPS_PRE 40 (gsInitList180 330))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 330 w14OuterStages = (runPrimalTours 330 172 44000 12 (runPrimalTours 330 130 1024 40 (gsInitList180 330))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 330 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 330) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 330) (le_refl 330)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 330) (le_refl 330)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 99563419 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 330 W14_D_FIN W14_EPS_172
            (runCone 330 w14OuterCone (gsSchedUQ24_180 330 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 330 W14_D_FIN W14_EPS_172 (runCone 330 w14OuterCone c172_out) := hmono_n
      _ = 99563419 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((99563419 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((19438239 * 19438239 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
