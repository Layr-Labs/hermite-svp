import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 293` Hermite Multiplier (`gamma = 14245257 / 1000000 = 14.245257`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x9` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `89134796` (`gamma_exact = 14.245256 <= 14.245257`).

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
def W14_GAMMA_NUM : Nat := 14245257
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 9 W14_EPS_172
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
[0, 737559296, 1470066816, 2197522560, 2919926528, 3637278720, 4349579136, 5056827776, 5759024640, 6456169728,
  7148263040, 7835304576, 8517294336, 9194232320, 9866118528, 10532952960, 11194735616, 11851466496, 12503145600, 13149772928,
  13791348480, 14427872256, 15059344256, 15685764480, 16307132928, 16923449600, 17534714496, 18140927616, 18742088960, 19338198528,
  19929256320, 20515262336, 21096216576, 21672119040, 22242969728, 22808768640, 23369515776, 23925211136, 24475854720, 25021446528,
  25561986560, 26097474816, 26627911296, 27153296000, 27673628928, 28188910080, 28699139456, 29204317056, 29704442880, 30199516928,
  30689539200, 31174509696, 31654428416, 32129295360, 32599110528, 33063873920, 33523585536, 33978245376, 34427853440, 34872409728,
  35311914240, 35746366976, 36175767936, 36600117120, 37019414528, 37433660160, 37842854016, 38246996096, 38646086400, 39040124928,
  39429111680, 39813046656, 40191929856, 40565761280, 40934540928, 41298268800, 41656944896, 42010569216, 42359141760, 42702662528,
  43041131520, 43374548736, 43702914176, 44026227840, 44344489728, 44657699840, 44965858176, 45268964736, 45567019520, 45860022528,
  46147973760, 46430873216, 46708720896, 46981516800, 47249260928, 47511953280, 47769593856, 48022182656, 48269719680, 48512204928,
  48749638400, 48982020096, 49209350016, 49431628160, 49648854528, 49861029120, 50068151936, 50270222976, 50467242240, 50659209728,
  50846125440, 51027989376, 51204801536, 51376561920, 51543270528, 51704927360, 51861532416, 52013085696, 52159587200, 52301036928,
  52437434880, 52568781056, 52695075456, 52816318080, 52932508928, 53043648000, 53149735296, 53250770816, 53346754560, 53437686528,
  53523566720, 53604395136, 53680171776, 53750896640, 53816569728, 53877191040, 53932760576, 53983278336, 54028744320, 54069158528,
  54104520960, 54134831616, 54160090496, 54180297600, 54195452928, 54205556480, 54210608256, 54210608256, 54205556480, 54195452928,
  54180297600, 54160090496, 54134831616, 54104520960, 54069158528, 54028744320, 53983278336, 53932760576, 53877191040, 53816569728,
  53750896640, 53680171776, 53604395136, 53523566720, 53437686528, 53346754560, 53250770816, 53149735296, 53043648000, 52932508928,
  52816318080, 52695075456, 52568781056, 52437434880, 52301036928, 52159587200, 52013085696, 51861532416, 51704927360, 51543270528,
  51376561920, 51204801536, 51027989376, 50846125440, 50659209728, 50467242240, 50270222976, 50068151936, 49861029120, 49648854528,
  49431628160, 49209350016, 48982020096, 48749638400, 48512204928, 48269719680, 48022182656, 47769593856, 47511953280, 47249260928,
  46981516800, 46708720896, 46430873216, 46147973760, 45860022528, 45567019520, 45268964736, 44965858176, 44657699840, 44344489728,
  44026227840, 43702914176, 43374548736, 43041131520, 42702662528, 42359141760, 42010569216, 41656944896, 41298268800, 40934540928,
  40565761280, 40191929856, 39813046656, 39429111680, 39040124928, 38646086400, 38246996096, 37842854016, 37433660160, 37019414528,
  36600117120, 36175767936, 35746366976, 35311914240, 34872409728, 34427853440, 33978245376, 33523585536, 33063873920, 32599110528,
  32129295360, 31654428416, 31174509696, 30689539200, 30199516928, 29704442880, 29204317056, 28699139456, 28188910080, 27673628928,
  27153296000, 26627911296, 26097474816, 25561986560, 25021446528, 24475854720, 23925211136, 23369515776, 22808768640, 22242969728,
  21672119040, 21096216576, 20515262336, 19929256320, 19338198528, 18742088960, 18140927616, 17534714496, 16923449600, 16307132928,
  15685764480, 15059344256, 14427872256, 13791348480, 13149772928, 12503145600, 11851466496, 11194735616, 10532952960, 9866118528,
  9194232320, 8517294336, 7835304576, 7148263040, 6456169728, 5759024640, 5056827776, 4349579136, 3637278720, 2919926528,
  2197522560, 1470066816, 737559296, 0]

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
[0, 107146405, 213576698, 319290553, 424287618, 528567513, 632129831, 734974133, 837099952, 938506787,
  1039194104, 1139161334, 1238407871, 1336933071, 1434736248, 1531816676, 1628173583, 1723806153, 1818713520, 1912894767,
  2006348923, 2099074960, 2191071788, 2282338254, 2372873136, 2462675137, 2551742883, 2640074915, 2727669681, 2814525530,
  2900640701, 2986013313, 3070641349, 3154522639, 3237654839, 3320035395, 3401666429, 3482550109, 3562688483, 3642083438,
  3720736906, 3798650783, 3875827648, 3952268719, 4027975823, 4102950749, 4177195249, 4250711038, 4323499793, 4395563155,
  4466902726, 4537520026, 4607416582, 4676593885, 4745053387, 4812796503, 4879824610, 4946138999, 5011740971, 5076631788,
  5140812674, 5204284815, 5267049308, 5329107261, 5390459744, 5451107786, 5511052377, 5570294468, 5628834969, 5686674751,
  5743814590, 5800255276, 5855997558, 5911042143, 5965389697, 6019040844, 6071996841, 6124259460, 6175829067, 6226706097,
  6276890827, 6326383488, 6375184386, 6423293662, 6470711412, 6517438415, 6563474667, 6608820116, 6653474662, 6697438157,
  6740710403, 6783291152, 6825180238, 6866377310, 6906881964, 6946693744, 6985812279, 7024237002, 7061967291, 7099002612,
  7135342226, 7170985780, 7205932563, 7240181651, 7273732058, 7306582735, 7338732568, 7370180537, 7400925391, 7430965811,
  7460300406, 7488927712, 7516846365, 7544054747, 7570551164, 7596333839, 7621401177, 7645751372, 7669382127, 7692291476,
  7714477264, 7735937067, 7756668678, 7776669445, 7795937010, 7814468458, 7832261062, 7849311894, 7865617887, 7881175876,
  7895982535, 7910034366, 7923327752, 7935858924, 7947623952, 7958618755, 7968839033, 7978280490, 7986938436, 7994807973,
  8001883982, 8008161109, 8013633748, 8018296028, 8022141790, 8025164573, 8027357585, 8028713768, 8029225565, 8028885003,
  8027683654, 8025612589, 8022662327, 8018822780, 8014083179, 8008432027, 8001856906, 7994344410, 7985879988, 7976447743,
  7966030190, 7954607886, 7942158988, 7928658586, 7914076982, 7899019730, 7883494752, 7867488669, 7850982496, 7833984176,
  7816490827, 7798593145, 7780116829, 7761142165, 7741666142, 7721685706, 7701197763, 7680199174, 7658686758, 7636657288,
  7614101590, 7591022250, 7567415901, 7543279125, 7518608456, 7493400373, 7467645115, 7441345254, 7414497108, 7387096952,
  7359140978, 7330618864, 7301533169, 7271879929, 7241655088, 7210854538, 7179474104, 7147509543, 7114956538, 7081803775,
  7048053727, 7013701857, 6978743545, 6943174091, 6906988714, 6870270320, 6833087287, 6795258276, 6756792900, 6717670880,
  6677886716, 6637450195, 6596340229, 6554551024, 6512171698, 6469101057, 6425332921, 6380861014, 6335678899, 6289780020,
  6243157699, 6195822234, 6147749463, 6098932264, 6049363321, 5999053188, 5947976186, 5896124525, 5843508912, 5790102410,
  5735954212, 5681017459, 5625263896, 5568684517, 5511270044, 5453010981, 5393918438, 5333961503, 5273129896, 5211413075,
  5148800161, 5085302465, 5020885972, 4955538827, 4889248841, 4822037756, 4753876422, 4684699456, 4614547406, 4543393800,
  4471201522, 4397996433, 4323718372, 4248402763, 4171975210, 4094456915, 4015819086, 3936040900, 3855106448, 3772991456,
  3689670447, 3605124523, 3519330050, 3432262529, 3343898234, 3254204856, 3163178357, 3070763407, 2976928178, 2881639110,
  2784860470, 2686554063, 2586680110, 2485195055, 2382053473, 2277206025, 2170611265, 2062197329, 1951902418, 1839659505,
  1725395067, 1609028415, 1490471123, 1369624631, 1246383377, 1120616267, 992182337, 860919483, 726638121, 589115729,
  448080647, 303201096, 154056611, 0]

private def eVec130 : List Nat :=
[0, 20703169, 41182804, 61438239, 81468836, 101273975, 120853063, 140205527, 159330817, 178228404,
  196897783, 215338468, 233549995, 251531919, 269283818, 286805288, 304095946, 321155428, 337983390, 354579505,
  370943467, 387074988, 402973797, 418639641, 434072286, 449271515, 464237127, 478968940, 493466786, 507730515,
  521759993, 535555102, 549115739, 562441817, 575533265, 588390026, 601013904, 613406691, 625570166, 637506091,
  649216217, 660702281, 671966007, 683009105, 693833272, 704440192, 714831537, 725008964, 734974119, 744728635,
  754274132, 763612218, 772744489, 781672527, 790397905, 798922180, 807246899, 815373599, 823303801, 831039017,
  838580748, 845930482, 853089695, 860059853, 866842411, 873438811, 879850485, 886078855, 892125330, 897991310,
  903678183, 909187327, 914520109, 919677885, 924662002, 929473796, 934114592, 938585705, 942888442, 947024096,
  950993953, 954799289, 958441370, 961921450, 965240776, 968400585, 971402104, 974246550, 976935132, 979469048,
  981849489, 984077634, 986154656, 988081717, 989859970, 991490561, 992974624, 994313287, 995507669, 996558880,
  997468020, 998236183, 998864452, 999353905, 999705609, 999920624, 1000000000, 999944782, 999756004, 999434695,
  998981873, 998398551, 997685731, 996844411, 995875578, 994780214, 993559292, 992213777, 990744629, 989152798,
  987439227, 985604854, 983650607, 981577409, 979386175, 977077812, 974653222, 972113298, 969458929, 966690993,
  963810365, 960817912, 957714494, 954500964, 951178170, 947746952, 944208143, 940562572, 936811060, 932954422,
  928993466, 924928995, 920761805, 916492687, 912122424, 907651794, 903081569, 898412517, 893645395, 888780961,
  883819960, 878763138, 873611229, 868364967, 863025077, 857592279, 852067287, 846450812, 840743556, 834946218,
  829059491, 823084062, 817020614, 810869824, 804632364, 798394904, 792157444, 785919984, 779682524, 773445064,
  767207604, 760970144, 754732684, 748495224, 742257764, 736020304, 729782844, 723545384, 717307924, 711070464,
  704833004, 698595544, 692358084, 686120624, 679883164, 673645704, 667408244, 661170784, 654933324, 648695864,
  642458404, 636220944, 629983484, 623746024, 617508564, 611271104, 605033644, 598796184, 592558724, 586321264,
  580083804, 573846344, 567608884, 561371424, 555133964, 548896504, 542659044, 536421584, 530184124, 523946664,
  517709204, 511471744, 505234284, 498996824, 492759364, 486521904, 480284444, 474046984, 467809524, 461572064,
  455334604, 449097144, 442859684, 436622224, 430384764, 424147304, 417909844, 411672384, 405434924, 399197464,
  392960004, 386722544, 380485084, 374247624, 368010164, 361772704, 355535244, 349297784, 343060324, 336822864,
  330585404, 324347944, 318110484, 311873024, 305635564, 299398104, 293160644, 286923184, 280685724, 274448264,
  268210804, 261973344, 255735884, 249498424, 243260964, 237023504, 230786044, 224548584, 218311124, 212073664,
  205836204, 199598744, 193361284, 187123824, 180886364, 174648904, 168411444, 162173984, 155936524, 149699064,
  143461603, 137224142, 130986681, 124749220, 118511759, 112274298, 106036837, 99799376, 93561915, 87324454,
  81086993, 74849532, 68612071, 62374610, 56137149, 49899688, 43662227, 37424766, 31187305, 24949844,
  18712383, 12474922, 6237461, 0]

private def u130 : List Nat :=
[0, 107146406, 213576699, 319290554, 424287619, 528567514, 632129832, 734974134, 837099953, 938506788,
  1039194105, 1139161335, 1238407872, 1336933072, 1434736249, 1531816677, 1628173584, 1723806154, 1818713521, 1912894768,
  2006348924, 2099074961, 2191071789, 2282338255, 2372873137, 2462675138, 2551742884, 2640074916, 2727669682, 2814525531,
  2900640702, 2986013314, 3070641350, 3154522640, 3237654840, 3320035396, 3401666430, 3482550110, 3562688484, 3642083439,
  3720736907, 3798650784, 3875827649, 3952268720, 4027975824, 4102950750, 4177195250, 4250711039, 4323499794, 4395563156,
  4466902727, 4537520027, 4607416583, 4676593886, 4745053388, 4812796504, 4879824611, 4946139000, 5011740972, 5076631789,
  5140812675, 5204284816, 5267049309, 5329107262, 5390459745, 5451107787, 5511052378, 5570294469, 5628834970, 5686674752,
  5743814591, 5800255277, 5855997559, 5911042144, 5965389698, 6019040845, 6071996842, 6124259461, 6175829068, 6226706098,
  6276890828, 6326383489, 6375184387, 6423293663, 6470711413, 6517438416, 6563474668, 6608820117, 6653474663, 6697438158,
  6740710404, 6783291153, 6825180239, 6866377311, 6906881965, 6946693745, 6985812280, 7024237003, 7061967292, 7099002613,
  7135342227, 7170985781, 7205932564, 7240181652, 7273732059, 7306582736, 7338732569, 7370180538, 7400925392, 7430965812,
  7460300407, 7488927713, 7516846366, 7544054748, 7570551165, 7596333840, 7621401178, 7645751373, 7669382128, 7692291477,
  7714477265, 7735937068, 7756668679, 7776669446, 7795937011, 7814468459, 7832261063, 7849311895, 7865617888, 7881175877,
  7895982536, 7910034367, 7923327753, 7935858925, 7947623953, 7958618756, 7968839034, 7978280491, 7986938437, 7994807974,
  8001883983, 8008161110, 8013633749, 8018296029, 8022141791, 8025164574, 8027357586, 8028713769, 8029225566, 8028885004,
  8027683655, 8025612590, 8022662328, 8018822781, 8014083180, 8008432028, 8001856907, 7994344411, 7985879989, 7976447744,
  7966030191, 7954607887, 7942158989, 7928658587, 7914076983, 7899019731, 7883494753, 7867488670, 7850982497, 7833984177,
  7816490828, 7798593146, 7780116830, 7761142166, 7741666143, 7721685707, 7701197764, 7680199175, 7658686759, 7636657289,
  7614101591, 7591022251, 7567415902, 7543279126, 7518608457, 7493400374, 7467645116, 7441345255, 7414497109, 7387096953,
  7359140979, 7330618865, 7301533170, 7271879930, 7241655089, 7210854539, 7179474105, 7147509544, 7114956539, 7081803776,
  7048053728, 7013701858, 6978743546, 6943174092, 6906988715, 6870270321, 6833087288, 6795258277, 6756792901, 6717670881,
  6677886717, 6637450196, 6596340230, 6554551025, 6512171699, 6469101058, 6425332922, 6380861015, 6335678900, 6289780021,
  6243157700, 6195822235, 6147749464, 6098932265, 6049363322, 5999053189, 5947976187, 5896124526, 5843508913, 5790102411,
  5735954213, 5681017460, 5625263897, 5568684518, 5511270045, 5453010982, 5393918439, 5333961504, 5273129897, 5211413076,
  5148800162, 5085302466, 5020885973, 4955538828, 4889248842, 4822037757, 4753876423, 4684699457, 4614547407, 4543393801,
  4471201523, 4397996434, 4323718373, 4248402764, 4171975211, 4094456916, 4015819087, 3936040901, 3855106449, 3772991457,
  3689670448, 3605124524, 3519330051, 3432262530, 3343898235, 3254204857, 3163178358, 3070763408, 2976928179, 2881639111,
  2784860471, 2686554064, 2586680111, 2485195056, 2382053474, 2277206026, 2170611266, 2062197330, 1951902419, 1839659506,
  1725395068, 1609028416, 1490471124, 1369624632, 1246383378, 1120616268, 992182338, 860919484, 726638122, 589115730,
  448080648, 303201097, 154056612, 0]

private def c172_out : List Nat :=
[0, 89134798, 177696608, 265685845, 353102903, 439948155, 526221955, 611924636, 697056510, 781617834,
  865608879, 949029894, 1031881106, 1114162723, 1195874929, 1277017851, 1357591631, 1437596387, 1517032216, 1595899191,
  1674197326, 1751926649, 1829087165, 1905678855, 1981701677, 2057155564, 2132040425, 2206356145, 2280102543, 2353279454,
  2425886687, 2497924025, 2569391227, 2640288023, 2710614627, 2780371651, 2849558647, 2918175227, 2986220887, 3053695093,
  3120597372, 3186927131, 3252683746, 3317867115, 3382476549, 3446511326, 3509970692, 3572853860, 3635160010, 3696888287,
  3758037901, 3818607926, 3878597400, 3938005325, 3996830769, 4055072656, 4112729871, 4169801368, 4226285950, 4282182714,
  4337490489, 4392207946, 4446333711, 4499866366, 4552804444, 4605146552, 4656891125, 4708036547, 4758581150, 4808523213,
  4857861091, 4906592949, 4954716896, 5002230979, 5049133383, 5095422135, 5141094892, 5186149561, 5230583907, 5274395492,
  5317582043, 5360140949, 5402069822, 5443365853, 5484026373, 5524048562, 5563429494, 5602166168, 5640255459, 5677694112,
  5714478781, 5750606001, 5786072184, 5820873627, 5855006458, 5888466805, 5921250496, 5953353198, 5984770407, 6015497439,
  6045529413, 6074861245, 6103487626, 6131403015, 6158601614, 6185077418, 6210824039, 6235834764, 6260102529, 6283619883,
  6306378947, 6328371373, 6349588286, 6370020247, 6389657106, 6408487951, 6426500984, 6443683369, 6460021042, 6475498430,
  6490098099, 6503800231, 6516580985, 6528977375, 6540987695, 6552610214, 6563843192, 6574746468, 6585347288, 6595551231,
  6605356494, 6614756988, 6623755138, 6632349085, 6640536949, 6648316829, 6655682418, 6662636167, 6669176115, 6675300281,
  6681006663, 6686288715, 6691139808, 6695566984, 6699577370, 6703150355, 6706279080, 6708980092, 6711246500, 6713080843,
  6714504811, 6715482627, 6716007148, 6716080866, 6715711208, 6714885969, 6713602720, 6711858991, 6709652305, 6706980142,
  6703845057, 6700244500, 6696170718, 6691621055, 6686598099, 6681099162, 6675132163, 6668683721, 6661734848, 6654293484,
  6646356744, 6638015322, 6629094914, 6619675803, 6609754974, 6599329372, 6588395898, 6576951411, 6564992727, 6552516615,
  6539513898, 6525987159, 6511933027, 6497348081, 6482228851, 6466571813, 6450367202, 6433617586, 6416319280, 6398468555,
  6380061598, 6361088084, 6341550568, 6321445081, 6300767564, 6279513904, 6257679921, 6235261367, 6212253922, 6188646267,
  6164440870, 6139633188, 6114218597, 6088192392, 6061549786, 6034373681, 6006732448, 5978444744, 5949520175, 5919938456,
  5889694082, 5858796833, 5827225615, 5794974628, 5762132982, 5728599477, 5694367926, 5659432046, 5623785392, 5587421401,
  5550333388, 5512531642, 5473991993, 5434707311, 5394670271, 5353891418, 5312345064, 5270023409, 5226937152, 5183059345,
  5138439170, 5093029758, 5046802842, 4999749406, 4951860160, 4903125595, 4853556809, 4803122878, 4751813507, 4699618141,
  4646525886, 4592548038, 4537650567, 4481821601, 4425048934, 4367354291, 4308708504, 4249046170, 4188407819, 4126766956,
  4064086445, 4000392123, 3935623806, 3869816893, 3802896962, 3734885187, 3665752747, 3595478789, 3524047371, 3451434185,
  3377613717, 3302567033, 3226270457, 3148699446, 3069830229, 2989630447, 2908096010, 2825171530, 2740825117, 2655023147,
  2567729814, 2478906846, 2388514378, 2296508762, 2202844469, 2107472049, 2010349929, 1911406105, 1810578621, 1707800269,
  1602997323, 1496088857, 1386986170, 1275590376, 1161795523, 1045470039, 926472363, 804639624, 679781213, 551673178,
  420041709, 284551446, 144774761, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 293 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 163 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 46198899 46557030 1000000 tailC_130_1024 163 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 93548109560 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    93548109560 * 358131 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 293, (runPrimalTours 293 130 1024 40 (gsInitList180 293)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 293) (b := 130) (epsP := 1024) (s_sub_b := 163) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 46198899) (bp := 46557030) (p := 358131) (q := 1000000)
    (D := 1000000000) (A := 93548109560) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 293 172 44000 9 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 121) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 293 W14_D_FIN W14_EPS_172 (runCone 293 w14OuterCone c172_out) = 89134796 := by
  change gsClosingVal 293 172 44000 c172_out = 89134796
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 89134796 D24 (14245257 * 14245257) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 293 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 293 293 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 293 293 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 293, (gsSchedUQ24_180 293 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 293 w14OuterStages = (runPrimalTours 293 172 W14_EPS_172 9 (runPrimalTours 293 130 W14_EPS_PRE 40 (gsInitList180 293))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 293 w14OuterStages = (runPrimalTours 293 172 44000 9 (runPrimalTours 293 130 1024 40 (gsInitList180 293))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 293 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 293) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 293) (le_refl 293)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 293) (le_refl 293)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 89134796 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 293 W14_D_FIN W14_EPS_172
            (runCone 293 w14OuterCone (gsSchedUQ24_180 293 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 293 W14_D_FIN W14_EPS_172 (runCone 293 w14OuterCone c172_out) := hmono_n
      _ = 89134796 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((89134796 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((14245257 * 14245257 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
