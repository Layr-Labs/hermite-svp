import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 432` Hermite Multiplier (`gamma = 474263 / 10000 = 47.426300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `129492291` (`gamma_exact = 47.426019 <= 47.426300`).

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
def W14_GAMMA_NUM : Nat := 474263
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 21 W14_EPS_172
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
[0, 1088657728, 2172263680, 3250817856, 4324320256, 5392770880, 6456169728, 7514516800, 8567812096, 9616055616,
  10659247360, 11697387328, 12730475520, 13758511936, 14781496576, 15799429440, 16812310528, 17820139840, 18822917376, 19820643136,
  20813317120, 21800939328, 22783509760, 23761028416, 24733495296, 25700910400, 26663273728, 27620585280, 28572845056, 29520053056,
  30462209280, 31399313728, 32331366400, 33258367296, 34180316416, 35097213760, 36009059328, 36915853120, 37817595136, 38714285376,
  39605923840, 40492510528, 41374045440, 42250528576, 43121959936, 43988339520, 44849667328, 45705943360, 46557167616, 47403340096,
  48244460800, 49080529728, 49911546880, 50737512256, 51558425856, 52374287680, 53185097728, 53990856000, 54791562496, 55587217216,
  56377820160, 57163371328, 57943870720, 58719318336, 59489714176, 60255058240, 61015350528, 61770591040, 62520779776, 63265916736,
  64006001920, 64741035328, 65471016960, 66195946816, 66915824896, 67630651200, 68340425728, 69045148480, 69744819456, 70439438656,
  71129006080, 71813521728, 72492985600, 73167397696, 73836758016, 74501066560, 75160323328, 75814528320, 76463681536, 77107782976,
  77746832640, 78380830528, 79009776640, 79633670976, 80252513536, 80866304320, 81475043328, 82078730560, 82677366016, 83270949696,
  83859481600, 84442961728, 85021390080, 85594766656, 86163091456, 86726364480, 87284585728, 87837755200, 88385872896, 88928938816,
  89466952960, 89999915328, 90527825920, 91050684736, 91568491776, 92081247040, 92588950528, 93091602240, 93589202176, 94081750336,
  94569246720, 95051691328, 95529084160, 96001425216, 96468714496, 96930952000, 97388137728, 97840271680, 98287353856, 98729384256,
  99166362880, 99598289728, 100025164800, 100446988096, 100863759616, 101275479360, 101682147328, 102083763520, 102480327936, 102871840576,
  103258301440, 103639710528, 104016067840, 104387373376, 104753627136, 105114829120, 105470979328, 105822077760, 106168124416, 106509119296,
  106845062400, 107175953728, 107501793280, 107822581056, 108138317056, 108449001280, 108754633728, 109055214400, 109350743296, 109641220416,
  109926645760, 110207019328, 110482341120, 110752611136, 111017829376, 111277995840, 111533110528, 111783173440, 112028184576, 112268143936,
  112503051520, 112732907328, 112957711360, 113177463616, 113392164096, 113601812800, 113806409728, 114005954880, 114200448256, 114389889856,
  114574279680, 114753617728, 114927904000, 115097138496, 115261321216, 115420452160, 115574531328, 115723558720, 115867534336, 116006458176,
  116140330240, 116269150528, 116392919040, 116511635776, 116625300736, 116733913920, 116837475328, 116935984960, 117029442816, 117117848896,
  117201203200, 117279505728, 117352756480, 117420955456, 117484102656, 117542198080, 117595241728, 117643233600, 117686173696, 117724062016,
  117756898560, 117784683328, 117807416320, 117825097536, 117837726976, 117845304640, 117847830528, 117845304640, 117837726976, 117825097536,
  117807416320, 117784683328, 117756898560, 117724062016, 117686173696, 117643233600, 117595241728, 117542198080, 117484102656, 117420955456,
  117352756480, 117279505728, 117201203200, 117117848896, 117029442816, 116935984960, 116837475328, 116733913920, 116625300736, 116511635776,
  116392919040, 116269150528, 116140330240, 116006458176, 115867534336, 115723558720, 115574531328, 115420452160, 115261321216, 115097138496,
  114927904000, 114753617728, 114574279680, 114389889856, 114200448256, 114005954880, 113806409728, 113601812800, 113392164096, 113177463616,
  112957711360, 112732907328, 112503051520, 112268143936, 112028184576, 111783173440, 111533110528, 111277995840, 111017829376, 110752611136,
  110482341120, 110207019328, 109926645760, 109641220416, 109350743296, 109055214400, 108754633728, 108449001280, 108138317056, 107822581056,
  107501793280, 107175953728, 106845062400, 106509119296, 106168124416, 105822077760, 105470979328, 105114829120, 104753627136, 104387373376,
  104016067840, 103639710528, 103258301440, 102871840576, 102480327936, 102083763520, 101682147328, 101275479360, 100863759616, 100446988096,
  100025164800, 99598289728, 99166362880, 98729384256, 98287353856, 97840271680, 97388137728, 96930952000, 96468714496, 96001425216,
  95529084160, 95051691328, 94569246720, 94081750336, 93589202176, 93091602240, 92588950528, 92081247040, 91568491776, 91050684736,
  90527825920, 89999915328, 89466952960, 88928938816, 88385872896, 87837755200, 87284585728, 86726364480, 86163091456, 85594766656,
  85021390080, 84442961728, 83859481600, 83270949696, 82677366016, 82078730560, 81475043328, 80866304320, 80252513536, 79633670976,
  79009776640, 78380830528, 77746832640, 77107782976, 76463681536, 75814528320, 75160323328, 74501066560, 73836758016, 73167397696,
  72492985600, 71813521728, 71129006080, 70439438656, 69744819456, 69045148480, 68340425728, 67630651200, 66915824896, 66195946816,
  65471016960, 64741035328, 64006001920, 63265916736, 62520779776, 61770591040, 61015350528, 60255058240, 59489714176, 58719318336,
  57943870720, 57163371328, 56377820160, 55587217216, 54791562496, 53990856000, 53185097728, 52374287680, 51558425856, 50737512256,
  49911546880, 49080529728, 48244460800, 47403340096, 46557167616, 45705943360, 44849667328, 43988339520, 43121959936, 42250528576,
  41374045440, 40492510528, 39605923840, 38714285376, 37817595136, 36915853120, 36009059328, 35097213760, 34180316416, 33258367296,
  32331366400, 31399313728, 30462209280, 29520053056, 28572845056, 27620585280, 26663273728, 25700910400, 24733495296, 23761028416,
  22783509760, 21800939328, 20813317120, 19820643136, 18822917376, 17820139840, 16812310528, 15799429440, 14781496576, 13758511936,
  12730475520, 11697387328, 10659247360, 9616055616, 8567812096, 7514516800, 6456169728, 5392770880, 4324320256, 3250817856,
  2172263680, 1088657728, 0]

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
[0, 156371577, 312024493, 466958783, 621174480, 774671615, 927450218, 1079510317, 1230851939, 1381475109,
  1531379849, 1680566179, 1829034117, 1976783677, 2123814872, 2270127712, 2415722202, 2560598345, 2704756139, 2848195580,
  2990916659, 3132919363, 3274203673, 3414769568, 3554617019, 3693745993, 3832156452, 3969848350, 4106821637, 4243076255,
  4378612139, 4513429217, 4647527408, 4780906625, 4913566771, 5045507739, 5176729413, 5307231667, 5437014364, 5566077355,
  5694420478, 5822043559, 5948946410, 6075128826, 6200590587, 6325331454, 6449351207, 6572649645, 6695226583, 6817081852,
  6938215300, 7058626790, 7178316206, 7297283443, 7415528410, 7533051031, 7649851244, 7765929000, 7881284264, 7995917014,
  8109827240, 8223014944, 8335480139, 8447222851, 8558243115, 8668540979, 8778116499, 8886969741, 8995100781, 9102509705,
  9209196606, 9315161586, 9420404755, 9524926230, 9628726136, 9731804605, 9834161775, 9935797791, 10036712804, 10136906969,
  10236380447, 10335133404, 10433166010, 10530478440, 10627070871, 10722943485, 10818096471, 10912530032, 11006244370, 11099239691,
  11191516200, 11283074103, 11373913606, 11464034916, 11553438237, 11642123779, 11730091750, 11817342356, 11903875800, 11989692283,
  12074792003, 12159175155, 12242841930, 12325792515, 12408027093, 12489545842, 12570348936, 12650436543, 12729808825, 12808465938,
  12886408032, 12963635253, 13040147741, 13115945626, 13191029031, 13265398069, 13339052844, 13411993452, 13484219977, 13555732494,
  13626531066, 13696615744, 13765986568, 13834643566, 13902586752, 13969816127, 14036331679, 14102133383, 14167221195, 14231595058,
  14295254897, 14358200621, 14420432122, 14481949271, 14542751924, 14602839914, 14662213055, 14720871140, 14778813940, 14836041204,
  14892552656, 14948347996, 15003426898, 15057789010, 15111433953, 15164361318, 15216570667, 15268061533, 15318833415, 15368885779,
  15418218056, 15466829640, 15514719887, 15561888111, 15608333586, 15654055541, 15699053158, 15743325572, 15786871866, 15829691069,
  15871782153, 15913144029, 15953775542, 15993675471, 16032842519, 16071275312, 16108972391, 16145932204, 16182153100, 16217633318,
  16252370977, 16286364060, 16319610397, 16352107644, 16383853247, 16414849328, 16445098055, 16474601476, 16503361478, 16531379993,
  16558658917, 16585200829, 16611006947, 16636079098, 16660419071, 16684028618, 16706909454, 16729063257, 16750491666, 16771196284,
  16791178631, 16810440234, 16828982584, 16846807133, 16863915297, 16880308451, 16895987887, 16910954906, 16925210770, 16938756704,
  16951593892, 16963723432, 16975146432, 16985863962, 16995877051, 17005186689, 17013793827, 17021699375, 17028904204, 17035409090,
  17041214823, 17046322152, 17050731784, 17054444385, 17057460579, 17059781623, 17061409289, 17062343943, 17062586020, 17062135797,
  17060993505, 17059159450, 17056633773, 17053416570, 17049508620, 17044909919, 17039620415, 17033640008, 17026968550, 17019605843,
  17011551639, 17002805772, 16993367891, 16983237592, 16972414419, 16960898001, 16948687771, 16935783107, 16922183475, 16907888136,
  16892896737, 16877208567, 16860822702, 16843738156, 16825953880, 16807468760, 16788281776, 16768391677, 16747797144, 16726496786,
  16704489139, 16681772839, 16658346268, 16634207732, 16609355454, 16583787839, 16557503081, 16530498883, 16502773279, 16474324114,
  16445148964, 16415245622, 16384611437, 16353244049, 16321140544, 16288298195, 16254714074, 16220385114, 16185308151, 16149479857,
  16112896735, 16075555168, 16037451387, 15998581462, 15958941312, 15918526637, 15877333141, 15835356134, 15792590718, 15749031774,
  15704673949, 15659511635, 15613538962, 15566749771, 15519137601, 15470695660, 15421416890, 15371293734, 15320318219, 15268481917,
  15215775899, 15162190684, 15107716184, 15052341631, 14996055526, 14938845452, 14880698003, 14821598628, 14761531431, 14700478925,
  14638421668, 14575337817, 14511202462, 14445985905, 14380293700, 14314133769, 14247492733, 14180351607, 14112718334, 14044590032,
  13976057397, 13906946128, 13837336511, 13767225535, 13696610147, 13625487251, 13553853709, 13481706340, 13409041917, 13335851266,
  13262136974, 13187895672, 13113123944, 13037818322, 12961975286, 12885585075, 12808650261, 12731167162, 12653132053, 12574541126,
  12495384059, 12415663411, 12335375218, 12254515424, 12173079921, 12091064534, 12008465020, 11925277062, 11841489346, 11757104346,
  11672117523, 11586524258, 11500319851, 11413499521, 11326146174, 11238328188, 11149864224, 11060763895, 10971006922, 10880587805,
  10789516331, 10697771412, 10605347254, 10512332975, 10418627381, 10324224293, 10229117434, 10133300366, 10036766534, 9939509260,
  9841538842, 9742831118, 9643378966, 9543175070, 9442229984, 9340518029, 9238031415, 9134780850, 9030739395, 8925956244,
  8820384538, 8713996022, 8606781690, 8498732264, 8389838248, 8280110752, 8169518865, 8058052305, 7945700532, 7832452665,
  7718320016, 7603268570, 7487286472, 7370361533, 7252515495, 7133719208, 7013907289, 6893120286, 6771331727, 6648504497,
  6524664455, 6399751441, 6273800879, 6146738373, 6018585125, 5889312343, 5758899205, 5627329800, 5494579855, 5360623893,
  5225443016, 5089013590, 4951311116, 4812311869, 4671983538, 4530322087, 4387272185, 4242802003, 4096877982, 3949464389,
  3800523029, 3650014123, 3497894115, 3344117580, 3188635179, 3031405466, 2872356577, 2711426713, 2548548847, 2383649456,
  2216647851, 2047455606, 1875974161, 1702097954, 1525695891, 1346627008, 1164729201, 979812886, 791655541, 599985506,
  404471002, 204691564, 0]

private def eVec130 : List Nat :=
[0, 11469819, 22884426, 34243429, 45546440, 56793079, 67982967, 79115732, 90191006, 101208426,
  112167635, 123068278, 133910005, 144692474, 155415344, 166078279, 176680950, 187223031, 197704199, 208124138,
  218482537, 228779085, 239013482, 249185426, 259294625, 269340787, 279323627, 289242864, 299098220, 308889423,
  318616205, 328278300, 337875450, 347407399, 356873895, 366274691, 375609545, 384878216, 394080470, 403216077,
  412284810, 421286447, 430220768, 439087560, 447886611, 456617716, 465280675, 473875295, 482401391, 490858785,
  499247306, 507566787, 515817072, 523998008, 532109450, 540151259, 548123301, 556025452, 563857589, 571619599,
  579311373, 586932808, 594483806, 601964278, 609374136, 616713300, 623981696, 631179254, 638305910, 645361603,
  652346282, 659259895, 666102400, 672873757, 679573931, 686202894, 692760620, 699247089, 705662284, 712006196,
  718278815, 724480141, 730610174, 736668921, 742656391, 748572598, 754417560, 760191300, 765893842, 771525218,
  777085459, 782574603, 787992691, 793339767, 798615879, 803821079, 808955420, 814018961, 819011764, 823933893,
  828785415, 833566402, 838276928, 842917069, 847486906, 851986522, 856416003, 860775437, 865064915, 869284533,
  873434387, 877514576, 881525202, 885466371, 889338189, 893140766, 896874215, 900538649, 904134186, 907660944,
  911119045, 914508612, 917829771, 921082650, 924267379, 927384089, 930432915, 933413992, 936327458, 939173453,
  941952119, 944663598, 947308037, 949885581, 952396380, 954840583, 957218343, 959529813, 961775149, 963954506,
  966068044, 968115920, 970098298, 972015338, 973867206, 975654065, 977376083, 979033427, 980626266, 982154771,
  983619113, 985019464, 986355999, 987628892, 988838319, 989984457, 991067484, 992087580, 993044923, 993939696,
  994772081, 995542259, 996250415, 996896733, 997481398, 998004598, 998466518, 998867347, 999207272, 999486484,
  999705172, 999863526, 999961738, 1000000000, 999978504, 999897709, 999758072, 999560046, 999304080, 998990618,
  998620105, 998192977, 997709672, 997170621, 996576252, 995926992, 995223263, 994465483, 993654069, 992789433,
  991871984, 990902129, 989880270, 988806809, 987682141, 986506661, 985280759, 984004824, 982679239, 981304388,
  979880649, 978408399, 976888009, 975319852, 973704293, 972041698, 970332429, 968576844, 966775300, 964928151,
  963035746, 961098435, 959116563, 957090472, 955020503, 952906993, 950750277, 948550688, 946308554, 944024205,
  941697964, 939330153, 936921092, 934471099, 931980489, 929449573, 926878662, 924268064, 921618084, 918929024,
  916201186, 913434868, 910630366, 907787972, 904907980, 901990678, 899036353, 896045290, 893017771, 889954078,
  886854487, 883719276, 880548719, 877343086, 874102649, 870827674, 867518428, 864175174, 860798174, 857387687,
  853943971, 850467281, 846957871, 843415993, 839841897, 836235830, 832598039, 828928767, 825228256, 821496747,
  817734478, 813941687, 810118607, 806265471, 802382512, 798469957, 794528036, 790556973, 786556994, 782528320,
  778471172, 774385769, 770272328, 766131066, 761962196, 757765931, 753542481, 749292055, 745014862, 740711106,
  736380992, 732024723, 727642501, 723234524, 718800991, 714342098, 709858041, 705349013, 700815206, 696256811,
  691674017, 687067012, 682435981, 677781110, 673102582, 668400579, 663675282, 658926869, 654155519, 649361408,
  644544712, 639705603, 634844254, 629960837, 625077420, 620194003, 615310586, 610427169, 605543752, 600660335,
  595776918, 590893501, 586010084, 581126667, 576243250, 571359833, 566476416, 561592999, 556709582, 551826165,
  546942748, 542059331, 537175914, 532292497, 527409080, 522525663, 517642246, 512758829, 507875412, 502991995,
  498108578, 493225161, 488341744, 483458327, 478574910, 473691493, 468808076, 463924659, 459041242, 454157825,
  449274408, 444390991, 439507574, 434624157, 429740740, 424857323, 419973906, 415090489, 410207072, 405323655,
  400440238, 395556821, 390673404, 385789987, 380906570, 376023153, 371139736, 366256319, 361372902, 356489485,
  351606068, 346722651, 341839234, 336955817, 332072400, 327188983, 322305566, 317422149, 312538732, 307655315,
  302771898, 297888481, 293005064, 288121647, 283238230, 278354813, 273471396, 268587979, 263704562, 258821145,
  253937728, 249054311, 244170894, 239287477, 234404060, 229520643, 224637226, 219753809, 214870392, 209986974,
  205103556, 200220138, 195336720, 190453302, 185569884, 180686466, 175803048, 170919630, 166036212, 161152794,
  156269376, 151385958, 146502540, 141619122, 136735704, 131852286, 126968868, 122085450, 117202032, 112318614,
  107435196, 102551778, 97668360, 92784942, 87901524, 83018106, 78134688, 73251270, 68367852, 63484434,
  58601016, 53717598, 48834180, 43950762, 39067344, 34183926, 29300508, 24417090, 19533672, 14650254,
  9766836, 4883418, 0]

private def u130 : List Nat :=
[0, 156371578, 312024494, 466958784, 621174481, 774671616, 927450219, 1079510318, 1230851940, 1381475110,
  1531379850, 1680566180, 1829034118, 1976783678, 2123814873, 2270127713, 2415722203, 2560598346, 2704756140, 2848195581,
  2990916660, 3132919364, 3274203674, 3414769569, 3554617020, 3693745994, 3832156453, 3969848351, 4106821638, 4243076256,
  4378612140, 4513429218, 4647527409, 4780906626, 4913566772, 5045507740, 5176729414, 5307231668, 5437014365, 5566077356,
  5694420479, 5822043560, 5948946411, 6075128827, 6200590588, 6325331455, 6449351208, 6572649646, 6695226584, 6817081853,
  6938215301, 7058626791, 7178316207, 7297283444, 7415528411, 7533051032, 7649851245, 7765929001, 7881284265, 7995917015,
  8109827241, 8223014945, 8335480140, 8447222852, 8558243116, 8668540980, 8778116500, 8886969742, 8995100782, 9102509706,
  9209196607, 9315161587, 9420404756, 9524926231, 9628726137, 9731804606, 9834161776, 9935797792, 10036712805, 10136906970,
  10236380448, 10335133405, 10433166011, 10530478441, 10627070872, 10722943486, 10818096472, 10912530033, 11006244371, 11099239692,
  11191516201, 11283074104, 11373913607, 11464034917, 11553438238, 11642123780, 11730091751, 11817342357, 11903875801, 11989692284,
  12074792004, 12159175156, 12242841931, 12325792516, 12408027094, 12489545843, 12570348937, 12650436544, 12729808826, 12808465939,
  12886408033, 12963635254, 13040147742, 13115945627, 13191029032, 13265398070, 13339052845, 13411993453, 13484219978, 13555732495,
  13626531067, 13696615745, 13765986569, 13834643567, 13902586753, 13969816128, 14036331680, 14102133384, 14167221196, 14231595059,
  14295254898, 14358200622, 14420432123, 14481949272, 14542751925, 14602839915, 14662213056, 14720871141, 14778813941, 14836041205,
  14892552657, 14948347997, 15003426899, 15057789011, 15111433954, 15164361319, 15216570668, 15268061534, 15318833416, 15368885780,
  15418218057, 15466829641, 15514719888, 15561888112, 15608333587, 15654055542, 15699053159, 15743325573, 15786871867, 15829691070,
  15871782154, 15913144030, 15953775543, 15993675472, 16032842520, 16071275313, 16108972392, 16145932205, 16182153101, 16217633319,
  16252370978, 16286364061, 16319610398, 16352107645, 16383853248, 16414849329, 16445098056, 16474601477, 16503361479, 16531379994,
  16558658918, 16585200830, 16611006948, 16636079099, 16660419072, 16684028619, 16706909455, 16729063258, 16750491667, 16771196285,
  16791178632, 16810440235, 16828982585, 16846807134, 16863915298, 16880308452, 16895987888, 16910954907, 16925210771, 16938756705,
  16951593893, 16963723433, 16975146433, 16985863963, 16995877052, 17005186690, 17013793828, 17021699376, 17028904205, 17035409091,
  17041214824, 17046322153, 17050731785, 17054444386, 17057460580, 17059781624, 17061409290, 17062343944, 17062586021, 17062135798,
  17060993506, 17059159451, 17056633774, 17053416571, 17049508621, 17044909920, 17039620416, 17033640009, 17026968551, 17019605844,
  17011551640, 17002805773, 16993367892, 16983237593, 16972414420, 16960898002, 16948687772, 16935783108, 16922183476, 16907888137,
  16892896738, 16877208568, 16860822703, 16843738157, 16825953881, 16807468761, 16788281777, 16768391678, 16747797145, 16726496787,
  16704489140, 16681772840, 16658346269, 16634207733, 16609355455, 16583787840, 16557503082, 16530498884, 16502773280, 16474324115,
  16445148965, 16415245623, 16384611438, 16353244050, 16321140545, 16288298196, 16254714075, 16220385115, 16185308152, 16149479858,
  16112896736, 16075555169, 16037451388, 15998581463, 15958941313, 15918526638, 15877333142, 15835356135, 15792590719, 15749031775,
  15704673950, 15659511636, 15613538963, 15566749772, 15519137602, 15470695661, 15421416891, 15371293735, 15320318220, 15268481918,
  15215775900, 15162190685, 15107716185, 15052341632, 14996055527, 14938845453, 14880698004, 14821598629, 14761531432, 14700478926,
  14638421669, 14575337818, 14511202463, 14445985906, 14380293701, 14314133770, 14247492734, 14180351608, 14112718335, 14044590033,
  13976057398, 13906946129, 13837336512, 13767225536, 13696610148, 13625487252, 13553853710, 13481706341, 13409041918, 13335851267,
  13262136975, 13187895673, 13113123945, 13037818323, 12961975287, 12885585076, 12808650262, 12731167163, 12653132054, 12574541127,
  12495384060, 12415663412, 12335375219, 12254515425, 12173079922, 12091064535, 12008465021, 11925277063, 11841489347, 11757104347,
  11672117524, 11586524259, 11500319852, 11413499522, 11326146175, 11238328189, 11149864225, 11060763896, 10971006923, 10880587806,
  10789516332, 10697771413, 10605347255, 10512332976, 10418627382, 10324224294, 10229117435, 10133300367, 10036766535, 9939509261,
  9841538843, 9742831119, 9643378967, 9543175071, 9442229985, 9340518030, 9238031416, 9134780851, 9030739396, 8925956245,
  8820384539, 8713996023, 8606781691, 8498732265, 8389838249, 8280110753, 8169518866, 8058052306, 7945700533, 7832452666,
  7718320017, 7603268571, 7487286473, 7370361534, 7252515496, 7133719209, 7013907290, 6893120287, 6771331728, 6648504498,
  6524664456, 6399751442, 6273800880, 6146738374, 6018585126, 5889312344, 5758899206, 5627329801, 5494579856, 5360623894,
  5225443017, 5089013591, 4951311117, 4812311870, 4671983539, 4530322088, 4387272186, 4242802004, 4096877983, 3949464390,
  3800523030, 3650014124, 3497894116, 3344117581, 3188635180, 3031405467, 2872356578, 2711426714, 2548548848, 2383649457,
  2216647852, 2047455607, 1875974162, 1702097955, 1525695892, 1346627009, 1164729202, 979812887, 791655542, 599985507,
  404471003, 204691565, 0]

private def c172_m0 : List Nat :=
[0, 129492779, 258397152, 386713229, 514441115, 641580914, 768132726, 894096647, 1019472769, 1144261182,
  1268461970, 1392075216, 1515101000, 1637539396, 1759390474, 1880654298, 2001330928, 2121420418, 2240922817, 2359838169,
  2478166512, 2595907877, 2713062291, 2829629773, 2945610336, 3061003988, 3175810728, 3290030551, 3403663444, 3516709389,
  3629168357, 3741040313, 3852325213, 3963023005, 4073133628, 4182657013, 4291593080, 4399941742, 4507702900, 4614876447,
  4721462265, 4827460225, 4932870189, 5037692007, 5141925518, 5245570548, 5348626912, 5451094412, 5552972838, 5654261965,
  5754961557, 5855071361, 5954591112, 6053520529, 6151859316, 6249607162, 6346763738, 6443328699, 6539301682, 6634682307,
  6729470174, 6823664865, 6917265941, 7010272943, 7102685392, 7194502785, 7285724596, 7376350275, 7466379247, 7555810911,
  7644644637, 7732879769, 7820515619, 7907551469, 7993986568, 8079820131, 8165051335, 8249679319, 8333703182, 8417121979,
  8499934719, 8582140361, 8663737813, 8744725925, 8825103484, 8904869211, 8984021752, 9062559670, 9140481436, 9217785413,
  9294469837, 9370536075, 9445985476, 9520819372, 9595039077, 9668646245, 9741642678, 9814029620, 9885808297, 9956979891,
  10027545594, 10097506577, 10166863996, 10235618987, 10303772645, 10371326071, 10438280349, 10504636545, 10570395707, 10635558840,
  10700126903, 10764100891, 10827481835, 10890270640, 10952468166, 11014075363, 11075093137, 11135522403, 11195364197, 11254619340,
  11313288607, 11371372784, 11428872695, 11485789087, 11542122691, 11597874218, 11653044360, 11707633791, 11761643196, 11815073241,
  11867924543, 11920197700, 11971893321, 12023011997, 12073554361, 12123520965, 12172912247, 12221728688, 12269970750, 12317639420,
  12364734665, 12411256920, 12457206599, 12502584096, 12547389786, 12591624021, 12635287135, 12678379439, 12720901191, 12762852661,
  12804234099, 12845045733, 12885287769, 12924960392, 12964063729, 13002597921, 13040563087, 13077959323, 13114786704, 13151045242,
  13186734966, 13221855881, 13256407968, 13290391185, 13323805465, 13356650717, 13388926825, 13420633609, 13451770904, 13482338519,
  13512336238, 13541763818, 13570620990, 13598907968, 13626625364, 13653772730, 13680349678, 13706355704, 13731790274, 13756652915,
  13780943034, 13804660007, 13827803733, 13850373521, 13872368651, 13893788368, 13914631885, 13934898382, 13954587004, 13973696961,
  13992227328, 14010177142, 14027545405, 14044331185, 14060533406, 14076150954, 14091182782, 14105627694, 14119484786, 14132752886,
  14145430667, 14157516755, 14169009731, 14179908128, 14190210553, 14199915441, 14209021177, 14217526093, 14225428467, 14232726654,
  14239418820, 14245503072, 14250977459, 14255840166, 14260089219, 14263722275, 14266737242, 14269131885, 14270903765, 14272050609,
  14272569807, 14272458970, 14271715289, 14270336096, 14268318571, 14265659787, 14262356744, 14258406317, 14253805250, 14248550197,
  14242637694, 14236064153, 14228825870, 14220918974, 14212339592, 14203083553, 14193146523, 14182524000, 14171211298, 14159203536,
  14146495631, 14133082274, 14118957923, 14104116781, 14088552843, 14072259720, 14055230700, 14037458719, 14018936325, 13999655640,
  13979608316, 13958785478, 13937177686, 13914774791, 13891565880, 13867539157, 13842681784, 13816979698, 13790417325, 13762977232,
  13734639601, 13705380592, 13675737218, 13645707774, 13615290530, 13584483744, 13553347256, 13521908312, 13490072491, 13457837990,
  13425198720, 13392157106, 13358711289, 13324859389, 13290599505, 13255925330, 13220839315, 13185339500, 13149423902, 13113090520,
  13076332809, 13039144138, 13001531551, 12963502173, 12925035394, 12886124355, 12846785604, 12807012248, 12766806827, 12726191031,
  12685129084, 12643613842, 12601647796, 12559238375, 12516373373, 12473050360, 12429266867, 12385020417, 12340308491, 12295133642,
  12249493322, 12203379777, 12156790351, 12109727632, 12062188931, 12014182168, 11965693962, 11916705325, 11867224197, 11817247694,
  11766866508, 11715906336, 11664447461, 11612486869, 11560021503, 11507048266, 11453564016, 11399565568, 11345049692, 11290007211,
  11234440708, 11178346812, 11121722102, 11064563108, 11006866306, 10948621931, 10889832551, 10830494481, 10770603992, 10710157272,
  10649143994, 10587566714, 10525421463, 10462704182, 10399410758, 10335537011, 10271078694, 10206031485, 10140384066, 10074138905,
  10007291459, 9939837104, 9871771135, 9803088766, 9733872897, 9664191900, 9593864432, 9522900099, 9451278617, 9378994479,
  9306057466, 9232446484, 9158155733, 9083274323, 9007701055, 8931429741, 8854454097, 8776767680, 8698363925, 8619236148,
  8539394638, 8458815225, 8377490779, 8295413975, 8212595359, 8129009241, 8044647822, 7959521801, 7873604230, 7786944291,
  7699495115, 7611228435, 7522135235, 7432206225, 7341431896, 7249823346, 7157349651, 7064000516, 6969765386, 6874633367,
  6778615755, 6681678520, 6583809790, 6484997360, 6385262954, 6284577403, 6182875306, 6080197191, 5976516564, 5871796290,
  5766062204, 5659254123, 5551407446, 5442447751, 5332396212, 5221224008, 5108910286, 4995439104, 4880786154, 4764925923,
  4647839475, 4529503135, 4409892360, 4288983379, 4166743833, 4043169632, 3918205388, 3791819211, 3663977477, 3534644380,
  3403781648, 3271349416, 3137304036, 3001599980, 2864187796, 2725025912, 2584042325, 2441175077, 2296356961, 2149514251,
  2000566021, 1849423570, 1695988012, 1540153395, 1381788147, 1220750707, 1056878204, 889980030, 719832231, 546160999,
  368630973, 186814525, 0]

private def c172_out : List Nat :=
[0, 129492292, 258396182, 386711778, 514439187, 641578512, 768129853, 894093306, 1019468964, 1144256915,
  1268457245, 1392070036, 1515095368, 1637533316, 1759383949, 1880647331, 2001323522, 2121412577, 2240914544, 2359829467,
  2478157384, 2595898327, 2713052322, 2829619388, 2945599539, 3060992781, 3175799115, 3290018535, 3403651029, 3516696577,
  3629155152, 3741026718, 3852311232, 3963008641, 4073118885, 4182641894, 4291577589, 4399925881, 4507686673, 4614859857,
  4721445315, 4827442919, 4932852530, 5037673999, 5141907163, 5245551850, 5348607875, 5451075039, 5552953132, 5654241930,
  5754941196, 5855050678, 5954570110, 6053499211, 6151837686, 6249585222, 6346741492, 6443306150, 6539278834, 6634659163,
  6729446737, 6823641139, 6917241929, 7010248649, 7102660819, 7194477936, 7285699475, 7376324885, 7466353591, 7555784992,
  7644618459, 7732853335, 7820488933, 7907524534, 7993959388, 8079792709, 8165023674, 8249651423, 8333675054, 8417093622,
  8499906136, 8582111556, 8663708789, 8744696685, 8825074032, 8904839550, 8983991885, 9062529601, 9140451168, 9217754949,
  9294439180, 9370505228, 9445954443, 9520788156, 9595007681, 9668614672, 9741610932, 9813997704, 9885776214, 9956947645,
  10027513187, 10097474013, 10166831277, 10235586117, 10303739626, 10371292907, 10438247043, 10504603100, 10570362126, 10635525125,
  10700093058, 10764066919, 10827447739, 10890236422, 10952433829, 11014040910, 11075058571, 11135487727, 11195329413, 11254584451,
  11313253616, 11371337694, 11428837508, 11485753807, 11542087320, 11597838758, 11653008814, 11707598162, 11761607486, 11815037453,
  11867888680, 11920161764, 11971857315, 12022975924, 12073518224, 12123484766, 12172875988, 12221692372, 12269934379, 12317602997,
  12364698192, 12411220400, 12457170034, 12502547489, 12547353138, 12591587336, 12635250414, 12678342685, 12720864407, 12762815849,
  12804197261, 12845008871, 12885250885, 12924923489, 12964026809, 13002560986, 13040526139, 13077922365, 13114749738, 13151008271,
  13186697992, 13221818906, 13256370994, 13290354214, 13323768499, 13356613758, 13388889876, 13420596672, 13451733981, 13482301612,
  13512299348, 13541726948, 13570584142, 13598871144, 13626588566, 13653735960, 13680312938, 13706318996, 13731753600, 13756616277,
  13780906434, 13804623447, 13827767214, 13850337046, 13872332221, 13893751985, 13914595552, 13934862100, 13954550775, 13973660787,
  13992191211, 14010141084, 14027509408, 14044295250, 14060497535, 14076115149, 14091147045, 14105592026, 14119449189, 14132717362,
  14145395217, 14157481381, 14168974435, 14179872912, 14190175419, 14199880391, 14208986212, 14217491214, 14225393676, 14232691953,
  14239384210, 14245468556, 14250943037, 14255805840, 14260054991, 14263688147, 14266703215, 14269097960, 14270869944, 14272016894,
  14272536199, 14272425471, 14271681901, 14270302820, 14268285408, 14265626739, 14262323813, 14258373504, 14253772557, 14248517625,
  14242605244, 14236031827, 14228793669, 14220886899, 14212307645, 14203051735, 14193114836, 14182492445, 14171179876, 14159172249,
  14146464480, 14133051261, 14118927049, 14104086048, 14088522252, 14072229272, 14055200396, 14037428560, 14018906313, 13999625777,
  13979578603, 13958755916, 13937148277, 13914745536, 13891536780, 13867510213, 13842652998, 13816951071, 13790388858, 13762948927,
  13734611459, 13705352613, 13675709403, 13645680123, 13615263042, 13584456420, 13553320096, 13521881316, 13490045659, 13457811322,
  13425172216, 13392130766, 13358685113, 13324833377, 13290573657, 13255899646, 13220813795, 13185314143, 13149398709, 13113065491,
  13076307943, 13039119436, 13001507012, 12963477798, 12925011183, 12886100308, 12846761720, 12806988528, 12766783271, 12726167638,
  12685105854, 12643590775, 12601624893, 12559215635, 12516350796, 12473027946, 12429244617, 12384998331, 12340286568, 12295111883,
  12249471726, 12203358344, 12156769081, 12109706525, 12062167988, 12014161389, 11965673347, 11916684874, 11867203910, 11817227570,
  11766846548, 11715886540, 11664427829, 11612467400, 11560002198, 11507029124, 11453545037, 11399546752, 11345031040, 11289988722,
  11234422383, 11178328651, 11121704105, 11064545275, 11006848637, 10948604425, 10889815209, 10830477303, 10770586978, 10710140421,
  10649127307, 10587550191, 10525405104, 10462687986, 10399394725, 10335521142, 10271062988, 10206015943, 10140368688, 10074123691,
  10007276409, 9939822218, 9871756413, 9803074207, 9733858501, 9664177668, 9593850364, 9522886195, 9451264876, 9378980901,
  9306044052, 9232433233, 9158142645, 9083261398, 9007688293, 8931417142, 8854441662, 8776755408, 8698351817, 8619224204,
  8539382858, 8458803609, 8377479326, 8295402685, 8212584232, 8128998278, 8044637023, 7959511166, 7873593759, 7786933984,
  7699484972, 7611218456, 7522125419, 7432196573, 7341422408, 7249814022, 7157340491, 7063991520, 6969756554, 6874624699,
  6778607251, 6681670180, 6583801614, 6484989347, 6385255104, 6284569716, 6182867782, 6080189830, 5976509367, 5871789256,
  5766055334, 5659247417, 5551400904, 5442441373, 5332389998, 5221217958, 5108904400, 4995433381, 4880780594, 4764920526,
  4647834241, 4529498064, 4409887453, 4288978636, 4166739253, 4043165215, 3918201135, 3791815122, 3663973552, 3534640619,
  3403778051, 3271345982, 3137300765, 3001596872, 2864184852, 2725023132, 2584039708, 2441172624, 2296354672, 2149512126,
  2000564060, 1849421773, 1695986378, 1540151925, 1381786841, 1220749564, 1056877225, 889979214, 719831579, 546160510,
  368630647, 186814362, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 432 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 302 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 81496008 82127760 1000000 tailC_130_1024 302 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 181013823515 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    181013823515 * 631752 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 432, (runPrimalTours 432 130 1024 60 (gsInitList180 432)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 432) (b := 130) (epsP := 1024) (s_sub_b := 302) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 81496008) (bp := 82127760) (p := 631752) (q := 1000000)
    (D := 1000000000) (A := 181013823515) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 432 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 260) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 432 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 260) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 432 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 432 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 432 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 432 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 432 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 432 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 432 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 432 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 129492291 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 432 W14_D_FIN W14_EPS_172 (runCone 432 w14OuterCone c172_out) = 129492291 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 129492291 D24 (474263 * 474263) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 432 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 432 432 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 432 432 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 432, (gsSchedUQ24_180 432 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 432 w14OuterStages = (runPrimalTours 432 172 W14_EPS_172 21 (runPrimalTours 432 130 W14_EPS_PRE 60 (gsInitList180 432))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 432 w14OuterStages = (runPrimalTours 432 172 44000 21 (runPrimalTours 432 130 1024 60 (gsInitList180 432))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 432 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 432) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 432) (le_refl 432)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 432) (le_refl 432)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 129492291 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 432 W14_D_FIN W14_EPS_172
            (runCone 432 w14OuterCone (gsSchedUQ24_180 432 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 432 W14_D_FIN W14_EPS_172 (runCone 432 w14OuterCone c172_out) := hmono_n
      _ = 129492291 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((129492291 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((474263 * 474263 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
