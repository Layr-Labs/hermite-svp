import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 501` Hermite Multiplier (`gamma = 865233 / 10000 = 86.523300`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `149665974` (`gamma_exact = 86.521558 <= 86.523300`).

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
def W14_GAMMA_NUM : Nat := 865233
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
  , .primal 172 24 W14_EPS_172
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
[0, 1262944000, 2520836224, 3773676672, 5021465344, 6264202240, 7501887360, 8734520704, 9962102272, 11184632064,
  12402110080, 13614536320, 14821910784, 16024233472, 17221504384, 18413723520, 19600890880, 20783006464, 21960070272, 23132082304,
  24299042560, 25460951040, 26617807744, 27769612672, 28916365824, 30058067200, 31194716800, 32326314624, 33452860672, 34574354944,
  35690797440, 36802188160, 37908527104, 39009814272, 40106049664, 41197233280, 42283365120, 43364445184, 44440473472, 45511449984,
  46577374720, 47638247680, 48694068864, 49744838272, 50790555904, 51831221760, 52866835840, 53897398144, 54922908672, 55943367424,
  56958774400, 57969129600, 58974433024, 59974684672, 60969884544, 61960032640, 62945128960, 63925173504, 64900166272, 65870107264,
  66834996480, 67794833920, 68749619584, 69699353472, 70644035584, 71583665920, 72518244480, 73447771264, 74372246272, 75291669504,
  76206040960, 77115360640, 78019628544, 78918844672, 79813009024, 80702121600, 81586182400, 82465191424, 83339148672, 84208054144,
  85071907840, 85930709760, 86784459904, 87633158272, 88476804864, 89315399680, 90148942720, 90977433984, 91800873472, 92619261184,
  93432597120, 94240881280, 95044113664, 95842294272, 96635423104, 97423500160, 98206525440, 98984498944, 99757420672, 100525290624,
  101288108800, 102045875200, 102798589824, 103546252672, 104288863744, 105026423040, 105758930560, 106486386304, 107208790272, 107926142464,
  108638442880, 109345691520, 110047888384, 110745033472, 111437126784, 112124168320, 112806158080, 113483096064, 114154982272, 114821816704,
  115483599360, 116140330240, 116792009344, 117438636672, 118080212224, 118716736000, 119348208000, 119974628224, 120595996672, 121212313344,
  121823578240, 122429791360, 123030952704, 123627062272, 124218120064, 124804126080, 125385080320, 125960982784, 126531833472, 127097632384,
  127658379520, 128214074880, 128764718464, 129310310272, 129850850304, 130386338560, 130916775040, 131442159744, 131962492672, 132477773824,
  132988003200, 133493180800, 133993306624, 134488380672, 134978402944, 135463373440, 135943292160, 136418159104, 136887974272, 137352737664,
  137812449280, 138267109120, 138716717184, 139161273472, 139600777984, 140035230720, 140464631680, 140888980864, 141308278272, 141722523904,
  142131717760, 142535859840, 142934950144, 143328988672, 143717975424, 144101910400, 144480793600, 144854625024, 145223404672, 145587132544,
  145945808640, 146299432960, 146648005504, 146991526272, 147329995264, 147663412480, 147991777920, 148315091584, 148633353472, 148946563584,
  149254721920, 149557828480, 149855883264, 150148886272, 150436837504, 150719736960, 150997584640, 151270380544, 151538124672, 151800817024,
  152058457600, 152311046400, 152558583424, 152801068672, 153038502144, 153270883840, 153498213760, 153720491904, 153937718272, 154149892864,
  154357015680, 154559086720, 154756105984, 154948073472, 155134989184, 155316853120, 155493665280, 155665425664, 155832134272, 155993791104,
  156150396160, 156301949440, 156448450944, 156589900672, 156726298624, 156857644800, 156983939200, 157105181824, 157221372672, 157332511744,
  157438599040, 157539634560, 157635618304, 157726550272, 157812430464, 157893258880, 157969035520, 158039760384, 158105433472, 158166054784,
  158221624320, 158272142080, 158317608064, 158358022272, 158393384704, 158423695360, 158448954240, 158469161344, 158484316672, 158494420224,
  158499472000, 158499472000, 158494420224, 158484316672, 158469161344, 158448954240, 158423695360, 158393384704, 158358022272, 158317608064,
  158272142080, 158221624320, 158166054784, 158105433472, 158039760384, 157969035520, 157893258880, 157812430464, 157726550272, 157635618304,
  157539634560, 157438599040, 157332511744, 157221372672, 157105181824, 156983939200, 156857644800, 156726298624, 156589900672, 156448450944,
  156301949440, 156150396160, 155993791104, 155832134272, 155665425664, 155493665280, 155316853120, 155134989184, 154948073472, 154756105984,
  154559086720, 154357015680, 154149892864, 153937718272, 153720491904, 153498213760, 153270883840, 153038502144, 152801068672, 152558583424,
  152311046400, 152058457600, 151800817024, 151538124672, 151270380544, 150997584640, 150719736960, 150436837504, 150148886272, 149855883264,
  149557828480, 149254721920, 148946563584, 148633353472, 148315091584, 147991777920, 147663412480, 147329995264, 146991526272, 146648005504,
  146299432960, 145945808640, 145587132544, 145223404672, 144854625024, 144480793600, 144101910400, 143717975424, 143328988672, 142934950144,
  142535859840, 142131717760, 141722523904, 141308278272, 140888980864, 140464631680, 140035230720, 139600777984, 139161273472, 138716717184,
  138267109120, 137812449280, 137352737664, 136887974272, 136418159104, 135943292160, 135463373440, 134978402944, 134488380672, 133993306624,
  133493180800, 132988003200, 132477773824, 131962492672, 131442159744, 130916775040, 130386338560, 129850850304, 129310310272, 128764718464,
  128214074880, 127658379520, 127097632384, 126531833472, 125960982784, 125385080320, 124804126080, 124218120064, 123627062272, 123030952704,
  122429791360, 121823578240, 121212313344, 120595996672, 119974628224, 119348208000, 118716736000, 118080212224, 117438636672, 116792009344,
  116140330240, 115483599360, 114821816704, 114154982272, 113483096064, 112806158080, 112124168320, 111437126784, 110745033472, 110047888384,
  109345691520, 108638442880, 107926142464, 107208790272, 106486386304, 105758930560, 105026423040, 104288863744, 103546252672, 102798589824,
  102045875200, 101288108800, 100525290624, 99757420672, 98984498944, 98206525440, 97423500160, 96635423104, 95842294272, 95044113664,
  94240881280, 93432597120, 92619261184, 91800873472, 90977433984, 90148942720, 89315399680, 88476804864, 87633158272, 86784459904,
  85930709760, 85071907840, 84208054144, 83339148672, 82465191424, 81586182400, 80702121600, 79813009024, 78918844672, 78019628544,
  77115360640, 76206040960, 75291669504, 74372246272, 73447771264, 72518244480, 71583665920, 70644035584, 69699353472, 68749619584,
  67794833920, 66834996480, 65870107264, 64900166272, 63925173504, 62945128960, 61960032640, 60969884544, 59974684672, 58974433024,
  57969129600, 56958774400, 55943367424, 54922908672, 53897398144, 52866835840, 51831221760, 50790555904, 49744838272, 48694068864,
  47638247680, 46577374720, 45511449984, 44440473472, 43364445184, 42283365120, 41197233280, 40106049664, 39009814272, 37908527104,
  36802188160, 35690797440, 34574354944, 33452860672, 32326314624, 31194716800, 30058067200, 28916365824, 27769612672, 26617807744,
  25460951040, 24299042560, 23132082304, 21960070272, 20783006464, 19600890880, 18413723520, 17221504384, 16024233472, 14821910784,
  13614536320, 12402110080, 11184632064, 9962102272, 8734520704, 7501887360, 6264202240, 5021465344, 3773676672, 2520836224,
  1262944000, 0]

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

private def tailC_171_44000 : List Nat :=
[50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983,
  49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834,
  48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652,
  47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646,
  46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553,
  45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610,
  44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092,
  42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552,
  41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523,
  39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290,
  37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725,
  35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760,
  33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114,
  30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643,
  26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115,
  21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384,
  14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 181019762, 361319842, 540900219, 719760872, 897901780, 1075322923, 1252024282, 1428005838, 1603267573,
  1777809470, 1951631514, 2124733689, 2297115981, 2468778378, 2639720867, 2809943438, 2979446081, 3148228788, 3316291552,
  3483634367, 3650257229, 3816160135, 3981343083, 4145806073, 4309549106, 4472572184, 4634875311, 4796458493, 4957321738,
  5117465054, 5276888451, 5435591940, 5593575535, 5750839251, 5907383103, 6063207110, 6218311290, 6372695664, 6526360254,
  6679305083, 6831530176, 6983035558, 7133821257, 7283887300, 7433233718, 7581860540, 7729767799, 7876955527, 8023423757,
  8169172524, 8314201864, 8458511812, 8602102405, 8744973681, 8887125678, 9028558434, 9169271989, 9309266382, 9448541652,
  9587097839, 9724934984, 9862053126, 9998452305, 10134132560, 10269093931, 10403336457, 10536860176, 10669665126, 10801751344,
  10933118867, 11063767729, 11193697965, 11322909608, 11451402689, 11579177238, 11706233283, 11832570851, 11958189967, 12083090653,
  12207272929, 12330736813, 12453482319, 12575509460, 12696818246, 12817408682, 12937280771, 13056434511, 13174869898, 13292586923,
  13409585573, 13525865829, 13641427669, 13756271066, 13870395986, 13983802391, 14096490235, 14208459468, 14319710032, 14430241862,
  14540054886, 14649149023, 14757524186, 14865180278, 14972117192, 15078334812, 15183833012, 15288611655, 15392670592, 15496009661,
  15598628688, 15700527485, 15801705847, 15902163554, 16001900367, 16100916066, 16199210450, 16296783334, 16393634549, 16489763943,
  16585171379, 16679856741, 16773819924, 16867060837, 16959579404, 17051375563, 17142449265, 17232800475, 17322429171, 17411335343,
  17499518993, 17586980134, 17673718792, 17759735002, 17845028811, 17929600277, 18013449465, 18096576451, 18178981321, 18260664168,
  18341625094, 18421864209, 18501381630, 18580177482, 18658251897, 18735605013, 18812236975, 18888147934, 18963338045, 19037807469,
  19111556372, 19184584924, 19256893300, 19328481677, 19399350237, 19469499169, 19538928676, 19607638960, 19675630227, 19742902682,
  19809456531, 19875291980, 19940409236, 20004808503, 20068489991, 20131453908, 20193700460, 20255229850, 20316042279, 20376137945,
  20435517043, 20494179764, 20552126295, 20609356819, 20665871514, 20721670554, 20776754107, 20831122335, 20884775394, 20937713434,
  20989936601, 21041445035, 21092238866, 21142318217, 21191683201, 21240333922, 21288270476, 21335492947, 21382001410, 21427795928,
  21472876552, 21517243322, 21560896266, 21603835398, 21646060719, 21687572217, 21728369867, 21768453625, 21807823434, 21846479219,
  21884420889, 21921648336, 21958161431, 21993960030, 22029043966, 22063413053, 22097067084, 22130005830, 22162229040, 22193736438,
  22224527724, 22254602572, 22283960630, 22312601518, 22340524829, 22367730124, 22394216936, 22419984764, 22445033074, 22469361297,
  22492968827, 22515855020, 22538019190, 22559460611, 22580178511, 22600172074, 22619440434, 22637982674, 22655797823, 22672884853,
  22689242675, 22704870134, 22719766009, 22733929003, 22747357742, 22760050767, 22772006526, 22783223368, 22793699532, 22803433137,
  22812422166, 22820664449, 22828157642, 22834899191, 22840891218, 22846135891, 22850635258, 22854391206, 22857405667, 22859680537,
  22861218395, 22862020459, 22862088556, 22861424475, 22860029968, 22857906750, 22855056498, 22851480853, 22847181417, 22842159710,
  22836417259, 22829955555, 22822776050, 22814880160, 22806269260, 22796944642, 22786907607, 22776159417, 22764701296, 22752534430,
  22739659916, 22726078862, 22711792338, 22696801373, 22681106957, 22664710041, 22647611535, 22629812310, 22611313142, 22592114821,
  22572218096, 22551623674, 22530332221, 22508344361, 22485661351, 22462284963, 22438215563, 22413453586, 22387999309, 22361852963,
  22335014854, 22307485123, 22279263866, 22250351862, 22220749107, 22190455549, 22159471088, 22127795576, 22095428815, 22062370557,
  22028620636, 21994178701, 21959044348, 21923217121, 21886696649, 21849482365, 21811573647, 21772969961, 21733670568, 21693675115,
  21652982891, 21611592972, 21569504372, 21526716042, 21483226868, 21439035830, 21394141677, 21348543090, 21302238678, 21255226977,
  21207506623, 21159075998, 21109933408, 21060077076, 21009505407, 20958216595, 20906208343, 20853478685, 20800025466, 20745846262,
  20690938866, 20635300627, 20578929185, 20521821626, 20463975223, 20405387048, 20346054034, 20285973017, 20225140669, 20163553493,
  20101207872, 20038100037, 19974226058, 19909581854, 19844163125, 19777965575, 19710984514, 19643215044, 19574652046, 19505290166,
  19435123798, 19364147071, 19292353826, 19219737602, 19146291607, 19072008783, 18996881573, 18920902004, 18844061648, 18766351576,
  18687762307, 18608283753, 18527905145, 18446614986, 18364400858, 18281249355, 18197145926, 18112074674, 18026018114, 17938956803,
  17850868898, 17761729489, 17671508878, 17580812619, 17489648634, 17398003544, 17305858364, 17213221037, 17120088681, 17026551992,
  16932436669, 16837822998, 16742707968, 16647088526, 16550961576, 16454323980, 16357172557, 16259504080, 16161309375, 16062591029,
  15963345673, 15863569891, 15763260215, 15662413125, 15561018860, 15459079992, 15356592839, 15253553676, 15149958695, 15045797574,
  14941072872, 14835780625, 14729916777, 14623477220, 14516457779, 14408854211, 14300662199, 14191870429, 14082481374, 13972490497,
  13861893178, 13750684717, 13638860333, 13526502932, 13413680892, 13300212874, 13186108491, 13071347464, 12955924293, 12839848765,
  12723099792, 12605671580, 12487653247, 12368943599, 12249536456, 12129425542, 12008604420, 11887066534, 11764805206, 11641830734,
  11518118956, 11393662750, 11268454800, 11142505660, 11015789651, 10888298983, 10760044363, 10630998854, 10501211649, 10370635889,
  10239243319, 10107024933, 9973971453, 9840073383, 9705341833, 9569745892, 9433275278, 9295919451, 9157667530, 9018530827,
  8878475327, 8737489175, 8595560182, 8452710090, 8308909749, 8164093776, 8018302719, 7871510106, 7723678822, 7574834726,
  7424917658, 7273963042, 7121896482, 6968739180, 6814462344, 6659045152, 6502471693, 6344717694, 6185757678, 6025572747,
  5864139267, 5701432739, 5537429437, 5372097052, 5205431546, 5037377589, 4867903353, 4696975278, 4524557631, 4350612217,
  4175099257, 3997975195, 3819194606, 3638708151, 3456474384, 3272421441, 3086487523, 2898605603, 2708702158, 2516696499,
  2322500200, 2126014701, 1927134440, 1725728323, 1521655386, 1314753525, 1104833156, 891671757, 674997668, 454479110,
  229695618, 0]

private def eVec130 : List Nat :=
[0, 9322076, 18611024, 27866570, 37088441, 46276369, 55430086, 64549326, 73633828, 82683331,
  91697578, 100676315, 109619287, 118526247, 127396945, 136231137, 145028580, 153789034, 162512262, 171198028,
  179846100, 188456248, 197028244, 205561864, 214056883, 222513083, 230930246, 239308157, 247646603, 255945374,
  264204262, 272423063, 280601573, 288739593, 296836925, 304893374, 312908746, 320882853, 328815505, 336706519,
  344555710, 352362898, 360127907, 367850559, 375530682, 383168106, 390762662, 398314185, 405822510, 413287478,
  420708929, 428086707, 435420659, 442710633, 449956480, 457158054, 464315210, 471427806, 478495702, 485518761,
  492496849, 499429831, 506317579, 513159964, 519956860, 526708144, 533413694, 540073391, 546687118, 553254762,
  559776209, 566251350, 572680077, 579062283, 585397866, 591686724, 597928758, 604123871, 610271968, 616372956,
  622426745, 628433245, 634392372, 640304040, 646168167, 651984672, 657753479, 663474510, 669147691, 674772952,
  680350220, 685879429, 691360512, 696793405, 702178046, 707514375, 712802334, 718041865, 723232916, 728375433,
  733469365, 738514664, 743511283, 748459176, 753358302, 758208617, 763010083, 767762662, 772466318, 777121016,
  781726725, 786283413, 790791051, 795249613, 799659072, 804019407, 808330599, 812592631, 816805491, 820969170,
  825083661, 829148961, 833165069, 837131987, 841049722, 844918280, 848737674, 852507916, 856229022, 859901013,
  863523909, 867097736, 870622518, 874098286, 877525072, 880902909, 884231834, 887511886, 890743106, 893925537,
  897059224, 900144216, 903180563, 906168316, 909107530, 911998260, 914840565, 917634505, 920380142, 923077540,
  925726765, 928327885, 930880969, 933386088, 935843315, 938252726, 940614396, 942928403, 945194828, 947413752,
  949585257, 951709428, 953786351, 955816112, 957798802, 959734510, 961623328, 963465349, 965260667, 967009378,
  968711579, 970367368, 971976844, 973540109, 975057265, 976528413, 977953659, 979333108, 980666866, 981955041,
  983197741, 984395076, 985547156, 986654093, 987716000, 988732990, 989705176, 990632676, 991515604, 992354077,
  993148215, 993898134, 994603955, 995265798, 995883784, 996458035, 996988672, 997475820, 997919602, 998320143,
  998677567, 998992001, 999263571, 999492404, 999678628, 999822370, 999923760, 999982927, 1000000000, 999975110,
  999908388, 999799964, 999649971, 999458540, 999225804, 998951897, 998636951, 998281100, 997884478, 997447220,
  996969461, 996451335, 995892979, 995294528, 994656117, 993977885, 993259966, 992502497, 991705617, 990869462,
  989994170, 989079879, 988126726, 987134850, 986104388, 985035481, 983928265, 982782881, 981599466, 980378160,
  979119102, 977822431, 976488287, 975116808, 973708283, 972262996, 970781230, 969263266, 967709381, 966119853,
  964494956, 962834960, 961140138, 959410755, 957647080, 955849374, 954017900, 952152917, 950254684, 948323456,
  946359487, 944363029, 942334331, 940273642, 938181208, 936057273, 933902079, 931715867, 929498876, 927251341,
  924973499, 922665581, 920327820, 917960446, 915563685, 913137764, 910682908, 908199338, 905687276, 903146941,
  900578550, 897982320, 895358463, 892707194, 890028722, 887323258, 884591007, 881832178, 879046974, 876235597,
  873398250, 870535132, 867646442, 864732375, 861793127, 858828893, 855839864, 852826230, 849788182, 846725906,
  843639590, 840529418, 837395574, 834238240, 831057596, 827853822, 824627096, 821377594, 818105491, 814810962,
  811494179, 808155313, 804794533, 801412010, 798007909, 794582396, 791135637, 787667795, 784179032, 780669509,
  777139386, 773588821, 770017971, 766426992, 762816040, 759185268, 755534828, 751864872, 748175549, 744467009,
  740739400, 736992868, 733227559, 729443617, 725641185, 721820407, 717981422, 714124372, 710249394, 706356627,
  702446208, 698518272, 694572955, 690610389, 686630708, 682634044, 678620526, 674590285, 670543449, 666480146,
  662400502, 658304643, 654192695, 650064780, 645921022, 641761542, 637586461, 633395900, 629189977, 624968811,
  620732519, 616481217, 612215020, 607934044, 603638401, 599328206, 595003569, 590664602, 586311414, 581944117,
  577562817, 573167622, 568758641, 564349660, 559940679, 555531698, 551122717, 546713736, 542304755, 537895774,
  533486793, 529077812, 524668831, 520259850, 515850869, 511441888, 507032907, 502623926, 498214945, 493805964,
  489396983, 484988002, 480579021, 476170040, 471761059, 467352078, 462943097, 458534116, 454125135, 449716154,
  445307173, 440898192, 436489211, 432080230, 427671249, 423262268, 418853287, 414444306, 410035325, 405626344,
  401217362, 396808380, 392399398, 387990416, 383581434, 379172452, 374763470, 370354488, 365945506, 361536524,
  357127542, 352718560, 348309578, 343900596, 339491614, 335082632, 330673650, 326264668, 321855686, 317446704,
  313037722, 308628740, 304219758, 299810776, 295401794, 290992812, 286583830, 282174848, 277765866, 273356884,
  268947902, 264538920, 260129938, 255720956, 251311974, 246902992, 242494010, 238085028, 233676046, 229267064,
  224858082, 220449100, 216040118, 211631136, 207222154, 202813172, 198404190, 193995208, 189586226, 185177244,
  180768262, 176359280, 171950298, 167541316, 163132334, 158723352, 154314370, 149905388, 145496406, 141087424,
  136678442, 132269460, 127860478, 123451496, 119042514, 114633532, 110224550, 105815568, 101406586, 96997604,
  92588622, 88179640, 83770658, 79361676, 74952694, 70543712, 66134730, 61725748, 57316766, 52907784,
  48498802, 44089820, 39680838, 35271856, 30862874, 26453892, 22044910, 17635928, 13226946, 8817964,
  4408982, 0]

private def u130 : List Nat :=
[0, 181019763, 361319843, 540900220, 719760873, 897901781, 1075322924, 1252024283, 1428005839, 1603267574,
  1777809471, 1951631515, 2124733690, 2297115982, 2468778379, 2639720868, 2809943439, 2979446082, 3148228789, 3316291553,
  3483634368, 3650257230, 3816160136, 3981343084, 4145806074, 4309549107, 4472572185, 4634875312, 4796458494, 4957321739,
  5117465055, 5276888452, 5435591941, 5593575536, 5750839252, 5907383104, 6063207111, 6218311291, 6372695665, 6526360255,
  6679305084, 6831530177, 6983035559, 7133821258, 7283887301, 7433233719, 7581860541, 7729767800, 7876955528, 8023423758,
  8169172525, 8314201865, 8458511813, 8602102406, 8744973682, 8887125679, 9028558435, 9169271990, 9309266383, 9448541653,
  9587097840, 9724934985, 9862053127, 9998452306, 10134132561, 10269093932, 10403336458, 10536860177, 10669665127, 10801751345,
  10933118868, 11063767730, 11193697966, 11322909609, 11451402690, 11579177239, 11706233284, 11832570852, 11958189968, 12083090654,
  12207272930, 12330736814, 12453482320, 12575509461, 12696818247, 12817408683, 12937280772, 13056434512, 13174869899, 13292586924,
  13409585574, 13525865830, 13641427670, 13756271067, 13870395987, 13983802392, 14096490236, 14208459469, 14319710033, 14430241863,
  14540054887, 14649149024, 14757524187, 14865180279, 14972117193, 15078334813, 15183833013, 15288611656, 15392670593, 15496009662,
  15598628689, 15700527486, 15801705848, 15902163555, 16001900368, 16100916067, 16199210451, 16296783335, 16393634550, 16489763944,
  16585171380, 16679856742, 16773819925, 16867060838, 16959579405, 17051375564, 17142449266, 17232800476, 17322429172, 17411335344,
  17499518994, 17586980135, 17673718793, 17759735003, 17845028812, 17929600278, 18013449466, 18096576452, 18178981322, 18260664169,
  18341625095, 18421864210, 18501381631, 18580177483, 18658251898, 18735605014, 18812236976, 18888147935, 18963338046, 19037807470,
  19111556373, 19184584925, 19256893301, 19328481678, 19399350238, 19469499170, 19538928677, 19607638961, 19675630228, 19742902683,
  19809456532, 19875291981, 19940409237, 20004808504, 20068489992, 20131453909, 20193700461, 20255229851, 20316042280, 20376137946,
  20435517044, 20494179765, 20552126296, 20609356820, 20665871515, 20721670555, 20776754108, 20831122336, 20884775395, 20937713435,
  20989936602, 21041445036, 21092238867, 21142318218, 21191683202, 21240333923, 21288270477, 21335492948, 21382001411, 21427795929,
  21472876553, 21517243323, 21560896267, 21603835399, 21646060720, 21687572218, 21728369868, 21768453626, 21807823435, 21846479220,
  21884420890, 21921648337, 21958161432, 21993960031, 22029043967, 22063413054, 22097067085, 22130005831, 22162229041, 22193736439,
  22224527725, 22254602573, 22283960631, 22312601519, 22340524830, 22367730125, 22394216937, 22419984765, 22445033075, 22469361298,
  22492968828, 22515855021, 22538019191, 22559460612, 22580178512, 22600172075, 22619440435, 22637982675, 22655797824, 22672884854,
  22689242676, 22704870135, 22719766010, 22733929004, 22747357743, 22760050768, 22772006527, 22783223369, 22793699533, 22803433138,
  22812422167, 22820664450, 22828157643, 22834899192, 22840891219, 22846135892, 22850635259, 22854391207, 22857405668, 22859680538,
  22861218396, 22862020460, 22862088557, 22861424476, 22860029969, 22857906751, 22855056499, 22851480854, 22847181418, 22842159711,
  22836417260, 22829955556, 22822776051, 22814880161, 22806269261, 22796944643, 22786907608, 22776159418, 22764701297, 22752534431,
  22739659917, 22726078863, 22711792339, 22696801374, 22681106958, 22664710042, 22647611536, 22629812311, 22611313143, 22592114822,
  22572218097, 22551623675, 22530332222, 22508344362, 22485661352, 22462284964, 22438215564, 22413453587, 22387999310, 22361852964,
  22335014855, 22307485124, 22279263867, 22250351863, 22220749108, 22190455550, 22159471089, 22127795577, 22095428816, 22062370558,
  22028620637, 21994178702, 21959044349, 21923217122, 21886696650, 21849482366, 21811573648, 21772969962, 21733670569, 21693675116,
  21652982892, 21611592973, 21569504373, 21526716043, 21483226869, 21439035831, 21394141678, 21348543091, 21302238679, 21255226978,
  21207506624, 21159075999, 21109933409, 21060077077, 21009505408, 20958216596, 20906208344, 20853478686, 20800025467, 20745846263,
  20690938867, 20635300628, 20578929186, 20521821627, 20463975224, 20405387049, 20346054035, 20285973018, 20225140670, 20163553494,
  20101207873, 20038100038, 19974226059, 19909581855, 19844163126, 19777965576, 19710984515, 19643215045, 19574652047, 19505290167,
  19435123799, 19364147072, 19292353827, 19219737603, 19146291608, 19072008784, 18996881574, 18920902005, 18844061649, 18766351577,
  18687762308, 18608283754, 18527905146, 18446614987, 18364400859, 18281249356, 18197145927, 18112074675, 18026018115, 17938956804,
  17850868899, 17761729490, 17671508879, 17580812620, 17489648635, 17398003545, 17305858365, 17213221038, 17120088682, 17026551993,
  16932436670, 16837822999, 16742707969, 16647088527, 16550961577, 16454323981, 16357172558, 16259504081, 16161309376, 16062591030,
  15963345674, 15863569892, 15763260216, 15662413126, 15561018861, 15459079993, 15356592840, 15253553677, 15149958696, 15045797575,
  14941072873, 14835780626, 14729916778, 14623477221, 14516457780, 14408854212, 14300662200, 14191870430, 14082481375, 13972490498,
  13861893179, 13750684718, 13638860334, 13526502933, 13413680893, 13300212875, 13186108492, 13071347465, 12955924294, 12839848766,
  12723099793, 12605671581, 12487653248, 12368943600, 12249536457, 12129425543, 12008604421, 11887066535, 11764805207, 11641830735,
  11518118957, 11393662751, 11268454801, 11142505661, 11015789652, 10888298984, 10760044364, 10630998855, 10501211650, 10370635890,
  10239243320, 10107024934, 9973971454, 9840073384, 9705341834, 9569745893, 9433275279, 9295919452, 9157667531, 9018530828,
  8878475328, 8737489176, 8595560183, 8452710091, 8308909750, 8164093777, 8018302720, 7871510107, 7723678823, 7574834727,
  7424917659, 7273963043, 7121896483, 6968739181, 6814462345, 6659045153, 6502471694, 6344717695, 6185757679, 6025572748,
  5864139268, 5701432740, 5537429438, 5372097053, 5205431547, 5037377590, 4867903354, 4696975279, 4524557632, 4350612218,
  4175099258, 3997975196, 3819194607, 3638708152, 3456474385, 3272421442, 3086487524, 2898605604, 2708702159, 2516696500,
  2322500201, 2126014702, 1927134441, 1725728324, 1521655387, 1314753526, 1104833157, 891671758, 674997669, 454479111,
  229695619, 0]

private def c171_out : List Nat :=
[0, 152735644, 304862998, 456381953, 607292408, 757594270, 907287454, 1056371882, 1204847485, 1352714199,
  1499971968, 1646620743, 1792660481, 1938091147, 2082912711, 2227125150, 2370728447, 2513722592, 2656107580, 2797883414,
  2939050101, 3079607653, 3219556089, 3358895431, 3497625708, 3635746952, 3773259201, 3910162496, 4046456884, 4182142415,
  4317219144, 4451687130, 4585546436, 4718797128, 4851439276, 4983472954, 5114898239, 5245715211, 5375923953, 5505524554,
  5634517102, 5762901689, 5890678409, 6017847358, 6144408635, 6270362341, 6395708579, 6520447454, 6644579072, 6768103541,
  6891020970, 7013331470, 7135035153, 7256132132, 7376622521, 7496506434, 7615783986, 7734455293, 7852520471, 7969979636,
  8086832904, 8203080391, 8318722213, 8433758485, 8548189323, 8662014840, 8775235151, 8887850367, 8999860600, 9111265960,
  9222066556, 9332262496, 9441853885, 9550840830, 9659223441, 9767001826, 9874176090, 9980746335, 10086712661, 10192075163,
  10296833935, 10400989065, 10504540642, 10607488750, 10709833469, 10811574875, 10912713039, 11013248028, 11113179903, 11212508721,
  11311234534, 11409357388, 11506877324, 11603794378, 11700108579, 11795819950, 11890928508, 11985434264, 12079337224, 12172637387,
  12265334746, 12357429284, 12448920979, 12539809799, 12630095705, 12719778650, 12808858577, 12897335422, 12985209110, 13072479557,
  13159146671, 13245210348, 13330670475, 13415526928, 13499779574, 13583428266, 13666472848, 13748913150, 13830748990, 13911980174,
  13992606495, 14072627732, 14152043651, 14230854003, 14309058524, 14386656936, 14463648945, 14540034240, 14615812493, 14690983359,
  14765546476, 14839501463, 14912847918, 14985585422, 15057713534, 15129231791, 15200139710, 15270436783, 15340122478, 15409196238,
  15477657479, 15545505591, 15612739935, 15679359841, 15745364609, 15810753505, 15875525761, 15939680573, 16003217096, 16066134446,
  16128431695, 16190107868, 16251161941, 16311592837, 16371399421, 16430580496, 16489134796, 16547060981, 16604357627, 16661023217,
  16717056126, 16772454599, 16827220088, 16881354027, 16934857831, 16987733257, 17039982212, 17091606037, 17142606057, 17192983553,
  17242739813, 17291876106, 17340393682, 17388293774, 17435577570, 17482246266, 17528301039, 17573743048, 17618573433, 17662793289,
  17706403667, 17749405651, 17791800362, 17833588794, 17874771893, 17915350699, 17955326204, 17994699409, 18033471437, 18071643194,
  18109215540, 18146189344, 18182565513, 18218344878, 18253528251, 18288116424, 18322110170, 18355510244, 18388317410, 18420532413,
  18452155949, 18483188694, 18513631335, 18543484540, 18572749018, 18601425396, 18629514188, 18657015949, 18683931215, 18710261050,
  18736005491, 18761165045, 18785740199, 18809731418, 18833139147, 18855963810, 18878205810, 18899865528, 18920943290, 18941439434,
  18961354278, 18980688117, 18999441224, 19017613850, 19035206188, 19052218444, 19068650801, 19084503421, 19099776440, 19114469935,
  19128583997, 19142118693, 19155074065, 19167450132, 19179246889, 19190464304, 19201102322, 19211160821, 19220639694, 19229538809,
  19237858007, 19245597103, 19252755884, 19259334625, 19265333997, 19270753608, 19275593124, 19279852094, 19283530038, 19286626536,
  19289141047, 19291072999, 19292422345, 19293188445, 19293370629, 19292968192, 19291980397, 19290406471, 19288245609, 19285497069,
  19282159972, 19278233403, 19273716410, 19268608107, 19262907464, 19256613411, 19249724947, 19242240919, 19234160469, 19225482469,
  19216205633, 19206328629, 19195850079, 19184768558, 19173082713, 19160791019, 19147891900, 19134383726, 19120264815, 19105533558,
  19090188159, 19074226762, 19057647451, 19040448448, 19022627814, 19004183240, 18985112666, 18965413891, 18945084509, 18924122279,
  18902524621, 18880289178, 18857413170, 18833893958, 18809728750, 18784914648, 18759448679, 18733327743, 18706548610, 18679107959,
  18651002349, 18622228216, 18592781877, 18562659482, 18531857180, 18500370818, 18468196081, 18435328483, 18401763354, 18367495827,
  18332520832, 18296833073, 18260427018, 18223296878, 18185436656, 18146839968, 18107500106, 18067410006, 18026562217, 17984948856,
  17942561569, 17899391471, 17855429111, 17810664323, 17765086172, 17718682836, 17671441447, 17623347901, 17574386578, 17524539985,
  17473788233, 17422107387, 17370040472, 17317585756, 17264741499, 17211567540, 17158091125, 17104217832, 17049945859, 16995269118,
  16940190033, 16884706745, 16828817373, 16772520018, 16715808372, 16658684885, 16601147598, 16543194528, 16484823674, 16426028491,
  16366802349, 16307152290, 16247085441, 16186581191, 16125632681, 16064256458, 16002445631, 15940202738, 15877549470, 15814450051,
  15750897337, 15686893820, 15622446927, 15557544453, 15492183968, 15426363004, 15360079083, 15293329685, 15226117364, 15158439572,
  15090288555, 15021661657, 14952561466, 14882985293, 14812941059, 14742415381, 14671389273, 14599870673, 14527856698, 14455438040,
  14382440396, 14308944050, 14234945986, 14160443149, 14085432440, 14009910718, 13933874798, 13857321451, 13780241498, 13702637524,
  13624506157, 13545843976, 13466647510, 13386913237, 13306631390, 13225804538, 13144428997, 13062501036, 12980016844, 12896966094,
  12813351342, 12729168620, 12644413867, 12559082971, 12473171753, 12386675964, 12299591284, 12211906394, 12123623762, 12034738845,
  11945247019, 11855143579, 11764423738, 11673170397, 11581451929, 11489086989, 11396085185, 11302426231, 11208104621, 11113130136,
  11017481682, 10921153459, 10824234577, 10726623837, 10628315051, 10529301936, 10429578047, 10329136821, 10227971572, 10126092591,
  10023475707, 9920113789, 9815999513, 9711143425, 9605519836, 9499120946, 9391957454, 9284002411, 9175305001, 9065818354,
  8955514203, 8844383531, 8732417049, 8619605249, 8505959228, 8391448062, 8276061456, 8159788855, 8042619364, 7924564280,
  7805589574, 7685683373, 7564833471, 7443061593, 7320338570, 7196599001, 7071883414, 6946165316, 6819407570, 6691636013,
  6562790461, 6432906312, 6301909146, 6169820135, 6036610460, 5902259266, 5766750612, 5630060190, 5492162487, 5353038567,
  5212664755, 5071016509, 4928070057, 4783793039, 4638181366, 4491179650, 4342756002, 4192876796, 4041506228, 3888606024,
  3734136320, 3578053468, 3420311940, 3260862285, 3099662930, 2936641871, 2771737152, 2604881565, 2436001384, 2265015683,
  2091835761, 1916362731, 1738490642, 1558087923, 1375013011, 1189103036, 1000167390, 807982119, 612273415, 412705917,
  208851997, 0]

private def c172_m0 : List Nat :=
[0, 149666699, 298739232, 447217564, 595101666, 742391515, 889087095, 1035188396, 1180695414, 1325608149,
  1469926609, 1613650806, 1756780758, 1899316487, 2041258021, 2182605393, 2323358642, 2463517812, 2603082950, 2742054108,
  2880431343, 3018214715, 3155404288, 3292000131, 3428002315, 3563410916, 3698226012, 3832447686, 3966076023, 4099111111,
  4231553042, 4363401910, 4494657812, 4625320848, 4755391120, 4884868733, 5013753792, 5142046409, 5269746695, 5396854762,
  5523370724, 5649294697, 5774626799, 5899367148, 6023515864, 6147073068, 6270038882, 6392413428, 6514196830, 6635389212,
  6755990699, 6876001416, 6995421487, 7114251037, 7232490192, 7350139076, 7467197814, 7583666529, 7699545345, 7814834384,
  7929533768, 8043643618, 8157164054, 8270095194, 8382437156, 8494190055, 8605354004, 8715929116, 8825915501, 8935313266,
  9044122518, 9152343363, 9259975911, 9367020268, 9473476537, 9579344818, 9684625207, 9789317797, 9893422676, 9996939929,
  10099869640, 10202211888, 10303966748, 10405134289, 10505714575, 10605707666, 10705113617, 10803932476, 10902164287, 10999809088,
  11096866911, 11193337782, 11289221720, 11384518739, 11479228845, 11573352039, 11666888315, 11759837661, 11852200058, 11943975478,
  12035163885, 12125765235, 12215779477, 12305206549, 12394046382, 12482298897, 12569964006, 12657041611, 12743531604, 12829433868,
  12914748273, 12999474681, 13083612943, 13167162897, 13250124370, 13332497176, 13414281118, 13495475985, 13576081553, 13656097585,
  13735523829, 13814360019, 13892605875, 13970261101, 14047325384, 14123798397, 14199679794, 14274969213, 14349666273, 14423770575,
  14497281700, 14570199210, 14642522646, 14714251528, 14785385354, 14855923597, 14925865708, 14995211112, 15063959207, 15132109364,
  15199660926, 15266613206, 15332965486, 15398717015, 15463867007, 15528414639, 15592359051, 15655699341, 15718434565, 15780563731,
  15842085800, 15902999678, 15963304215, 16022998199, 16082080351, 16140549316, 16198403658, 16255641847, 16312262248, 16368263095,
  16423645756, 16478411580, 16532561898, 16586098025, 16639021614, 16691334468, 16743037831, 16794132928, 16844620943, 16894503065,
  16943780468, 16992454306, 17040525716, 17087995792, 17134865636, 17181136332, 17226808946, 17271884526, 17316364076, 17360248556,
  17403538961, 17446236321, 17488341542, 17529855483, 17570779095, 17611113284, 17650858965, 17690017173, 17728588730, 17766574411,
  17803975001, 17840791325, 17877024130, 17912674147, 17947742086, 17982228640, 18016134483, 18049460299, 18082206755, 18114374468,
  18145964035, 18176976067, 18207411154, 18237269928, 18266552942, 18295260633, 18323393483, 18350951954, 18377937033, 18404348687,
  18430187350, 18455453437, 18480147342, 18504269439, 18527820081, 18550799602, 18573208313, 18595046472, 18616314349, 18637012193,
  18657140232, 18676698673, 18695687701, 18714107443, 18731958039, 18749239609, 18765952249, 18782096034, 18797670976, 18812677104,
  18827114422, 18840982912, 18854282532, 18867013214, 18879174868, 18890767378, 18901790564, 18912244261, 18922128278, 18931442398,
  18940186379, 18948359952, 18955963331, 18962997128, 18969460895, 18975354244, 18980676670, 18985427640, 18989606681, 18993213199,
  18996246571, 18998706696, 19000592883, 19001904411, 19002640526, 19002800441, 19002383336, 19001388356, 18999814711, 18997661475,
  18994927687, 18991612347, 18987714524, 18983233142, 18978167086, 18972515310, 18966276618, 18959450105, 18952034601, 18944028777,
  18935431260, 18926240631, 18916455423, 18906074243, 18895095526, 18883517656, 18871338966, 18858557734, 18845172315, 18831180875,
  18816581521, 18801372301, 18785551401, 18769116847, 18752066296, 18734397656, 18716108691, 18697196964, 18677660201, 18657495791,
  18636701346, 18615274057, 18593211256, 18570510122, 18547167730, 18523181078, 18498547042, 18473262366, 18447323704, 18420727591,
  18393470440, 18365548547, 18336958041, 18307695049, 18277755399, 18247134759, 18215828625, 18183832312, 18151140939, 18117749423,
  18083652455, 18048844493, 18013319740, 17977072191, 17940095456, 17902382824, 17863927231, 17824721225, 17784756928, 17744025992,
  17702519541, 17660228137, 17617141630, 17573249107, 17528538771, 17482997785, 17436612086, 17389366100, 17341242394, 17292221150,
  17242278527, 17191951539, 17141238482, 17090137624, 17038647225, 16986827124, 16934704567, 16882185132, 16829267017, 16775944134,
  16722218907, 16668089477, 16613553963, 16558610466, 16503252677, 16447483048, 16391299619, 16334700407, 16277683411, 16220242086,
  16162369802, 16104073601, 16045360610, 15986210218, 15926615566, 15866593201, 15806136232, 15745247197, 15683947787, 15622202226,
  15560003370, 15497353711, 15434260676, 15370712060, 15306705433, 15242238327, 15177308264, 15111912724, 15046054261, 14979730327,
  14912933168, 14845660128, 14777913795, 14709691480, 14641001104, 14571829284, 14502157034, 14431992292, 14361332175, 14290267375,
  14218623589, 14146481101, 14073836895, 14000687916, 13927031065, 13852863201, 13778181139, 13702981650, 13627255555, 13551005439,
  13474227930, 13396919607, 13319076999, 13240696584, 13161768595, 13082295601, 13002273917, 12921699814, 12840569480, 12758872588,
  12676611694, 12593782830, 12510381935, 12426404897, 12341847537, 12256705606, 12170974784, 12084643751, 11997714977, 11910183918,
  11822045950, 11733296368, 11643930385, 11554030902, 11463666292, 11372655210, 11281007264, 11188702168, 11095734416, 11002113789,
  10907819193, 10812844828, 10717279804, 10621022922, 10524067994, 10426408737, 10328038706, 10228951338, 10129139947, 10028614824,
  9927351797, 9825343737, 9722583319, 9619081089, 9514811358, 9409766326, 9303956691, 9197355506, 9090011954, 8981879164,
  8872928871, 8763152057, 8652539433, 8541081491, 8428789328, 8315632020, 8201599272, 8086680529, 7970864896, 7854163670,
  7736542821, 7617990477, 7498494433, 7378076413, 7256707248, 7134321537, 7010959808, 6886595568, 6761191680, 6634773981,
  6507282286, 6378751995, 6249108687, 6118373534, 5986517717, 5853520381, 5719365585, 5584029021, 5447485176, 5309715114,
  5170695160, 5030400771, 4888808177, 4745885017, 4601627202, 4455979344, 4308909554, 4160384206, 4010367496, 3858821150,
  3705705304, 3550976310, 3394588640, 3236492842, 3076647345, 2914980144, 2751429282, 2585927553, 2418401230, 2248769387,
  2076943323, 1902824151, 1726305920, 1547257059, 1365536005, 1180979888, 993398100, 802566687, 608211841, 409998201,
  207498139, 0]

private def c172_out : List Nat :=
[0, 149665976, 298737789, 447215404, 595098793, 742387933, 889082807, 1035183406, 1180689725, 1325601765,
  1469919533, 1613643042, 1756772309, 1899307357, 2041248214, 2182594913, 2323347493, 2463505997, 2603070473, 2742040972,
  2880417552, 3018200273, 3155389199, 3291984398, 3427985942, 3563393907, 3698208371, 3832429416, 3966057128, 4099091595,
  4231532908, 4363381162, 4494636454, 4625298884, 4755368554, 4884845569, 5013730034, 5142022061, 5269721760, 5396829244,
  5523344628, 5649268026, 5774599557, 5899339339, 6023487492, 6147044137, 6270009395, 6392383390, 6514166245, 6635358084,
  6755959032, 6875969213, 6995388752, 7114217775, 7232456406, 7350104770, 7467162992, 7583631195, 7699509503, 7814798038,
  7929496922, 8043606276, 8157126220, 8270056872, 8382398350, 8494150769, 8605314242, 8715888882, 8825874798, 8935272099,
  9044080891, 9152301280, 9259933376, 9366977284, 9473433109, 9579300949, 9684580901, 9789273058, 9893377509, 9996894338,
  10099823629, 10202165461, 10303919908, 10405087040, 10505666922, 10605659613, 10705065167, 10803883634, 10902115057, 10999759474,
  11096816916, 11193287410, 11289170976, 11384467626, 11479177368, 11573300201, 11666836120, 11759785114, 11852147162, 11943922237,
  12035110303, 12125711316, 12215725224, 12305151967, 12393991475, 12482243669, 12569908461, 12656985753, 12743475437, 12829377395,
  12914691498, 12999417608, 13083555576, 13167105240, 13250066427, 13332438951, 13414222615, 13495417208, 13576022505, 13656038270,
  13735464251, 13814300182, 13892545783, 13970200757, 14047264793, 14123737562, 14199618720, 14274907903, 14349604731, 14423708805,
  14497219706, 14570136996, 14642460216, 14714188885, 14785322502, 14855860540, 14925802450, 14995147656, 15063895557, 15132045524,
  15199596900, 15266548998, 15332901099, 15398652452, 15463802272, 15528349737, 15592293985, 15655634115, 15718369183, 15780498197,
  15842020117, 15902933850, 15963238246, 16022932092, 16082014110, 16140482945, 16198337160, 16255575226, 16312195507, 16368196238,
  16423578786, 16478344501, 16532494714, 16586030739, 16638954230, 16691266990, 16742970262, 16794065272, 16844553203, 16894435245,
  16943712570, 16992386334, 17040457674, 17087927683, 17134797463, 17181068098, 17226740654, 17271816180, 17316295679, 17360180111,
  17403470471, 17446167790, 17488272973, 17529786880, 17570710461, 17611044622, 17650790277, 17689948463, 17728520001, 17766505666,
  17803906243, 17840722557, 17876955355, 17912605368, 17947673306, 17982159862, 18016065710, 18049391534, 18082138001, 18114305727,
  18145895311, 18176907362, 18207342471, 18237201270, 18266484312, 18295192034, 18323324917, 18350883424, 18377868541, 18404280236,
  18430118943, 18455385077, 18480079032, 18504201181, 18527751878, 18550731456, 18573140227, 18594978448, 18616246390, 18636944302,
  18657072412, 18676630926, 18695620029, 18714039849, 18731890526, 18749172179, 18765884905, 18782028778, 18797603811, 18812610032,
  18827047446, 18840916034, 18854215753, 18866946538, 18879108297, 18890700914, 18901724210, 18912178018, 18922062149, 18931376385,
  18940120484, 18948294177, 18955897679, 18962931601, 18969395495, 18975288973, 18980611531, 18985362635, 18989541812, 18993148469,
  18996181982, 18998642249, 19000528581, 19001840256, 19002576520, 19002736586, 19002319634, 19001324809, 18999751321, 18997598244,
  18994864617, 18991549440, 18987651782, 18983170567, 18978104680, 18972453075, 18966214556, 18959388219, 18951972892, 18943967247,
  18935369911, 18926179464, 18916394441, 18906013447, 18895034918, 18883457239, 18871278741, 18858497703, 18845112480, 18831121237,
  18816522082, 18801313063, 18785492366, 18769058016, 18752007672, 18734339240, 18716050485, 18697138969, 18677602419, 18657438224,
  18636643996, 18615216926, 18593154345, 18570453433, 18547111264, 18523124837, 18498491028, 18473206580, 18447268148, 18420672267,
  18393415350, 18365493692, 18336903422, 18307640668, 18277701258, 18247080859, 18215774968, 18183778899, 18151087772, 18117696503,
  18083599784, 18048792072, 18013267571, 17977020275, 17940043795, 17902331419, 17863876083, 17824670336, 17784706300, 17743975625,
  17702469438, 17660178298, 17617092057, 17573199801, 17528489734, 17482949019, 17436563592, 17389317879, 17341194447, 17292173478,
  17242231132, 17191904421, 17141191641, 17090091060, 17038600938, 16986781114, 16934658834, 16882139677, 16829221839, 16775899233,
  16722174283, 16668045130, 16613509893, 16558566673, 16503209162, 16447439811, 16391256659, 16334657725, 16277641006, 16220199958,
  16162327951, 16104032027, 16045319313, 15986169198, 15926574823, 15866552735, 15806096043, 15745207286, 15683908153, 15622162869,
  15559964290, 15497314908, 15434222150, 15370673811, 15306667461, 15242200632, 15177270846, 15111875583, 15046017398, 14979693741,
  14912896859, 14845624096, 14777878040, 14709656002, 14640965903, 14571794360, 14502122387, 14431957922, 14361298082, 14290233560,
  14218590052, 14146447841, 14073803912, 14000655210, 13926998636, 13852831049, 13778149264, 13702950052, 13627224234, 13550974395,
  13474197163, 13396889117, 13319046786, 13240666648, 13161738936, 13082266220, 13002244814, 12921670989, 12840540932, 12758844318,
  12676583701, 12593755114, 12510354496, 12426377735, 12341820652, 12256678998, 12170948453, 12084617698, 11997689201, 11910158419,
  11822020728, 11733271423, 11643905717, 11554006511, 11463642178, 11372631373, 11280983704, 11188678885, 11095711410, 11002091060,
  10907796741, 10812822653, 10717257906, 10621001301, 10524046650, 10426387670, 10328017916, 10228930825, 10129119712, 10028594866,
  9927332117, 9825324334, 9722564193, 9619062240, 9514792786, 9409748031, 9303938674, 9197337766, 9089994491, 8981861979,
  8872911963, 8763135426, 8652523079, 8541065414, 8428773528, 8315616497, 8201584026, 8086665560, 7970850205, 7854149256,
  7736528685, 7617976619, 7498480852, 7378063109, 7256694221, 7134308787, 7010947335, 6886583372, 6761179761, 6634762339,
  6507270922, 6378740909, 6249097878, 6118363003, 5986507463, 5853510404, 5719355885, 5584019598, 5447476030, 5309706245,
  5170686568, 5030392457, 4888800140, 4745877257, 4601619719, 4455972139, 4308902626, 4160377555, 4010361122, 3858815053,
  3705699484, 3550970767, 3394583374, 3236487854, 3076642634, 2914975710, 2751425126, 2585923674, 2418397628, 2248766062,
  2076940275, 1902821380, 1726303426, 1547254842, 1365534065, 1180978225, 993396714, 802565579, 608211010, 409997647,
  207497862, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 501 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 371 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 91922949 92635530 1000000 tailC_130_1024 371 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 234350782562 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    234350782562 * 712581 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 501, (runPrimalTours 501 130 1024 80 (gsInitList180 501)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 501) (b := 130) (epsP := 1024) (s_sub_b := 371) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 91922949) (bp := 92635530) (p := 712581) (q := 1000000)
    (D := 1000000000) (A := 234350782562) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 501 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 330) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 501 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 329) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 501 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 329) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 501 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 501 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 501 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 501 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 501 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 501 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 501 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 501 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 149665974 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 501 W14_D_FIN W14_EPS_172 (runCone 501 w14OuterCone c172_out) = 149665974 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 149665974 D24 (865233 * 865233) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 501 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 501 501 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 501 501 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 501, (gsSchedUQ24_180 501 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 501 w14OuterStages = (runPrimalTours 501 172 W14_EPS_172 24 (runPrimalTours 501 171 W14_EPS_172 5 (runPrimalTours 501 130 W14_EPS_PRE 80 (gsInitList180 501)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 501 w14OuterStages = (runPrimalTours 501 172 44000 24 (runPrimalTours 501 171 44000 5 (runPrimalTours 501 130 1024 80 (gsInitList180 501)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 501, (runPrimalTours 501 171 44000 5 (runPrimalTours 501 130 1024 80 (gsInitList180 501))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 501 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 501) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 501) (le_refl 501)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 501) (le_refl 501)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 149665974 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 501 W14_D_FIN W14_EPS_172
            (runCone 501 w14OuterCone (gsSchedUQ24_180 501 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 501 W14_D_FIN W14_EPS_172 (runCone 501 w14OuterCone c172_out) := hmono_n
      _ = 149665974 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((149665974 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((865233 * 865233 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
