import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 498` Hermite Multiplier (`gamma = 842717 / 10000 = 84.271700`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `148781410` (`gamma_exact = 84.270473 <= 84.271700`).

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
def W14_GAMMA_NUM : Nat := 842717
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1255366336, 2505680896, 3750943680, 4991154688, 6226313920, 7456421376, 8681477056, 9901480960, 11116433088,
  12326333440, 13531182016, 14730978816, 15925723840, 17115417088, 18300058560, 19479648256, 20654186176, 21823672320, 22988106688,
  24147489280, 25301820096, 26451099136, 27595326400, 28734501888, 29868625600, 30997697536, 32121717696, 33240686080, 34354602688,
  35463467520, 36567280576, 37666041856, 38759751360, 39848409088, 40932015040, 42010569216, 43084071616, 44152522240, 45215921088,
  46274268160, 47327563456, 48375806976, 49418998720, 50457138688, 51490226880, 52518263296, 53541247936, 54559180800, 55572061888,
  56579891200, 57582668736, 58580394496, 59573068480, 60560690688, 61543261120, 62520779776, 63493246656, 64460661760, 65423025088,
  66380336640, 67332596416, 68279804416, 69221960640, 70159065088, 71091117760, 72018118656, 72940067776, 73856965120, 74768810688,
  75675604480, 76577346496, 77474036736, 78365675200, 79252261888, 80133796800, 81010279936, 81881711296, 82748090880, 83609418688,
  84465694720, 85316918976, 86163091456, 87004212160, 87840281088, 88671298240, 89497263616, 90318177216, 91134039040, 91944849088,
  92750607360, 93551313856, 94346968576, 95137571520, 95923122688, 96703622080, 97479069696, 98249465536, 99014809600, 99775101888,
  100530342400, 101280531136, 102025668096, 102765753280, 103500786688, 104230768320, 104955698176, 105675576256, 106390402560, 107100177088,
  107804899840, 108504570816, 109199190016, 109888757440, 110573273088, 111252736960, 111927149056, 112596509376, 113260817920, 113920074688,
  114574279680, 115223432896, 115867534336, 116506584000, 117140581888, 117769528000, 118393422336, 119012264896, 119626055680, 120234794688,
  120838481920, 121437117376, 122030701056, 122619232960, 123202713088, 123781141440, 124354518016, 124922842816, 125486115840, 126044337088,
  126597506560, 127145624256, 127688690176, 128226704320, 128759666688, 129287577280, 129810436096, 130328243136, 130840998400, 131348701888,
  131851353600, 132348953536, 132841501696, 133328998080, 133811442688, 134288835520, 134761176576, 135228465856, 135690703360, 136147889088,
  136600023040, 137047105216, 137489135616, 137926114240, 138358041088, 138784916160, 139206739456, 139623510976, 140035230720, 140441898688,
  140843514880, 141240079296, 141631591936, 142018052800, 142399461888, 142775819200, 143147124736, 143513378496, 143874580480, 144230730688,
  144581829120, 144927875776, 145268870656, 145604813760, 145935705088, 146261544640, 146582332416, 146898068416, 147208752640, 147514385088,
  147814965760, 148110494656, 148400971776, 148686397120, 148966770688, 149242092480, 149512362496, 149777580736, 150037747200, 150292861888,
  150542924800, 150787935936, 151027895296, 151262802880, 151492658688, 151717462720, 151937214976, 152151915456, 152361564160, 152566161088,
  152765706240, 152960199616, 153149641216, 153334031040, 153513369088, 153687655360, 153856889856, 154021072576, 154180203520, 154334282688,
  154483310080, 154627285696, 154766209536, 154900081600, 155028901888, 155152670400, 155271387136, 155385052096, 155493665280, 155597226688,
  155695736320, 155789194176, 155877600256, 155960954560, 156039257088, 156112507840, 156180706816, 156243854016, 156301949440, 156354993088,
  156402984960, 156445925056, 156483813376, 156516649920, 156544434688, 156567167680, 156584848896, 156597478336, 156605056000, 156607581888,
  156605056000, 156597478336, 156584848896, 156567167680, 156544434688, 156516649920, 156483813376, 156445925056, 156402984960, 156354993088,
  156301949440, 156243854016, 156180706816, 156112507840, 156039257088, 155960954560, 155877600256, 155789194176, 155695736320, 155597226688,
  155493665280, 155385052096, 155271387136, 155152670400, 155028901888, 154900081600, 154766209536, 154627285696, 154483310080, 154334282688,
  154180203520, 154021072576, 153856889856, 153687655360, 153513369088, 153334031040, 153149641216, 152960199616, 152765706240, 152566161088,
  152361564160, 152151915456, 151937214976, 151717462720, 151492658688, 151262802880, 151027895296, 150787935936, 150542924800, 150292861888,
  150037747200, 149777580736, 149512362496, 149242092480, 148966770688, 148686397120, 148400971776, 148110494656, 147814965760, 147514385088,
  147208752640, 146898068416, 146582332416, 146261544640, 145935705088, 145604813760, 145268870656, 144927875776, 144581829120, 144230730688,
  143874580480, 143513378496, 143147124736, 142775819200, 142399461888, 142018052800, 141631591936, 141240079296, 140843514880, 140441898688,
  140035230720, 139623510976, 139206739456, 138784916160, 138358041088, 137926114240, 137489135616, 137047105216, 136600023040, 136147889088,
  135690703360, 135228465856, 134761176576, 134288835520, 133811442688, 133328998080, 132841501696, 132348953536, 131851353600, 131348701888,
  130840998400, 130328243136, 129810436096, 129287577280, 128759666688, 128226704320, 127688690176, 127145624256, 126597506560, 126044337088,
  125486115840, 124922842816, 124354518016, 123781141440, 123202713088, 122619232960, 122030701056, 121437117376, 120838481920, 120234794688,
  119626055680, 119012264896, 118393422336, 117769528000, 117140581888, 116506584000, 115867534336, 115223432896, 114574279680, 113920074688,
  113260817920, 112596509376, 111927149056, 111252736960, 110573273088, 109888757440, 109199190016, 108504570816, 107804899840, 107100177088,
  106390402560, 105675576256, 104955698176, 104230768320, 103500786688, 102765753280, 102025668096, 101280531136, 100530342400, 99775101888,
  99014809600, 98249465536, 97479069696, 96703622080, 95923122688, 95137571520, 94346968576, 93551313856, 92750607360, 91944849088,
  91134039040, 90318177216, 89497263616, 88671298240, 87840281088, 87004212160, 86163091456, 85316918976, 84465694720, 83609418688,
  82748090880, 81881711296, 81010279936, 80133796800, 79252261888, 78365675200, 77474036736, 76577346496, 75675604480, 74768810688,
  73856965120, 72940067776, 72018118656, 71091117760, 70159065088, 69221960640, 68279804416, 67332596416, 66380336640, 65423025088,
  64460661760, 63493246656, 62520779776, 61543261120, 60560690688, 59573068480, 58580394496, 57582668736, 56579891200, 55572061888,
  54559180800, 53541247936, 52518263296, 51490226880, 50457138688, 49418998720, 48375806976, 47327563456, 46274268160, 45215921088,
  44152522240, 43084071616, 42010569216, 40932015040, 39848409088, 38759751360, 37666041856, 36567280576, 35463467520, 34354602688,
  33240686080, 32121717696, 30997697536, 29868625600, 28734501888, 27595326400, 26451099136, 25301820096, 24147489280, 22988106688,
  21823672320, 20654186176, 19479648256, 18300058560, 17115417088, 15925723840, 14730978816, 13531182016, 12326333440, 11116433088,
  9901480960, 8681477056, 7456421376, 6226313920, 4991154688, 3750943680, 2505680896, 1255366336, 0]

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
[0, 179946798, 359173851, 537681139, 715468643, 892536344, 1068884224, 1244512266, 1419420455, 1593608775,
  1767077212, 1939825754, 2111854388, 2283163104, 2453751892, 2623620744, 2792769653, 2961198613, 3128907620, 3295896671,
  3462165764, 3627714899, 3792544077, 3956653300, 4120042572, 4282711899, 4444661289, 4605890750, 4766400292, 4926189926,
  5085259666, 5243609527, 5401239524, 5558149676, 5714340001, 5869810520, 6024561255, 6178592229, 6331903467, 6484494994,
  6636366838, 6787519026, 6937951589, 7087664556, 7236657960, 7384931833, 7532486208, 7679321120, 7825436605, 7970832698,
  8115509436, 8259466857, 8402704999, 8545223900, 8687023600, 8828104138, 8968465553, 9108107885, 9247031175, 9385235462,
  9522720786, 9659487186, 9795534702, 9930863373, 10065473237, 10199364332, 10332536695, 10464990363, 10596725370, 10727741751,
  10858039539, 10987618765, 11116479459, 11244621649, 11372045362, 11498750623, 11624737454, 11750005875, 11874555904, 11998387555,
  12121500841, 12243895772, 12365572353, 12486530587, 12606770472, 12726292004, 12845095174, 12963179969, 13080546370, 13197194355,
  13313123897, 13428334962, 13542827512, 13656601501, 13769656879, 13881993588, 13993611563, 14104510732, 14214691014, 14324152322,
  14432894559, 14540917618, 14648221383, 14754805728, 14860670516, 14965815598, 15070240812, 15173945984, 15276930926, 15379195433,
  15480739285, 15581562243, 15681664087, 15781044616, 15879703645, 15977641005, 16074856544, 16171350125, 16267121632, 16362170960,
  16456498018, 16550102730, 16642985034, 16735144881, 16826582236, 16917297077, 17007289394, 17096559189, 17185106475, 17272931278,
  17360033633, 17446413587, 17532071198, 17617006531, 17701219662, 17784710677, 17867479669, 17949526740, 18030852000, 18111455566,
  18191337563, 18270498123, 18348937384, 18426655491, 18503652595, 18579928851, 18655484420, 18730319468, 18804434165, 18877828686,
  18950503208, 19022457913, 19093692990, 19164208642, 19234005071, 19303082483, 19371441083, 19439081077, 19506002671, 19572206072,
  19637691484, 19702459117, 19766509179, 19829841876, 19892457411, 19954355985, 20015537796, 20076003039, 20135751905, 20194784581,
  20253101250, 20310702090, 20367587275, 20423756973, 20479211346, 20533950550, 20587974735, 20641284047, 20693878626, 20745758602,
  20796924098, 20847375227, 20897112093, 20946134792, 20994443408, 21042038016, 21088918679, 21135085448, 21180538363, 21225277452,
  21269302729, 21312614195, 21355211838, 21397095633, 21438265536, 21478721490, 21518463420, 21557491235, 21595804827, 21633404067,
  21670288811, 21706458892, 21741914124, 21776654300, 21810679191, 21843988546, 21876582089, 21908459520, 21939620513, 21970064716,
  21999791749, 22028801205, 22057092645, 22084665602, 22111519575, 22137654030, 22163068398, 22187762073, 22211734411, 22234984726,
  22257512292, 22279316338, 22300396046, 22320750551, 22340378936, 22359280230, 22377453405, 22394897372, 22411610976, 22427592996,
  22442842135, 22457357019, 22471136189, 22484178093, 22496481080, 22508043389, 22518863139, 22528938313, 22538266741, 22546846079,
  22554673773, 22561751945, 22568082763, 22573668275, 22578510368, 22582610974, 22585971989, 22588595992, 22590484201, 22591638443,
  22592060507, 22591752145, 22590715072, 22588950966, 22586461466, 22583248175, 22579312613, 22574656307, 22569280748, 22563187388,
  22556377643, 22548852888, 22540614415, 22531663525, 22522001480, 22511629505, 22500548784, 22488760415, 22476265506, 22463065127,
  22449160307, 22434552036, 22419241265, 22403228904, 22386515824, 22369102801, 22350990625, 22332180045, 22312671768, 22292466460,
  22271564745, 22249967880, 22227677637, 22204694382, 22181018550, 22156650418, 22131590217, 22105838253, 22079394667, 22052259555,
  22024433696, 21995917086, 21966709673, 21936811357, 21906221990, 21874941374, 21842969261, 21810305485, 21776949695, 21742901487,
  21708160405, 21672726078, 21636597939, 21599775366, 21562257825, 21524044577, 21485135269, 21445529190, 21405225416, 21364222961,
  21322520776, 21280117747, 21237012854, 21193204846, 21148692404, 21103474137, 21057548581, 21010914372, 20963569892, 20915513447,
  20866743260, 20817257736, 20767055069, 20716132962, 20664489449, 20612122375, 20559029316, 20505208065, 20450655971, 20395370674,
  20339349260, 20282589002, 20225086972, 20166840103, 20107845231, 20048099028, 19987597997, 19926338521, 19864316831, 19801528997,
  19737970938, 19673638354, 19608526949, 19542632033, 19475948708, 19408471855, 19340196120, 19271115897, 19201225315, 19130518215,
  19058988136, 18986628286, 18913431607, 18839390542, 18764497118, 18688742907, 18612118980, 18534615856, 18456223447, 18376930985,
  18296726971, 18215598988, 18133533630, 18050516346, 17966531240, 17881560825, 17795585659, 17708583899, 17620530635, 17531396169,
  17441786055, 17351708215, 17261149270, 17170090235, 17078539053, 16986492842, 16894042298, 16801013120, 16707485594, 16613456709,
  16518923412, 16423882607, 16328331156, 16232265878, 16135683546, 16038574986, 15940942785, 15842783574, 15744093937, 15644870406,
  15545109461, 15444801341, 15343948618, 15242547610, 15140594592, 15038085756, 14935010780, 14831372223, 14727166121, 14622388418,
  14517035006, 14411101710, 14304584287, 14197478420, 14089772795, 13981469886, 13872565154, 13763053980, 13652931664, 13542193425,
  13430922169, 13319186274, 13206804401, 13093786163, 12980111281, 12865774255, 12750784872, 12635122044, 12518779977, 12401847789,
  12284224286, 12165903289, 12046878520, 11927143543, 11806691802, 11685516619, 11563628292, 11441002659, 11317632598, 11193510793,
  11068647798, 10943017934, 10816613411, 10689444936, 10561485572, 10432784512, 10303294897, 10172988472, 10041856231, 9909888896,
  9777076971, 9643431566, 9508921770, 9373537301, 9237267619, 9100101843, 8962051285, 8823081930, 8683181923, 8542339075,
  8400575128, 8257860932, 8114131104, 7969426192, 7823719724, 7676974585, 7529216634, 7380385711, 7230517240, 7079536825,
  6927465668, 6774274977, 6619943930, 6464456616, 6307788762, 6149914891, 5990816105, 5830468770, 5668848387, 5505931231,
  5341684991, 5176105630, 5009137819, 4840749728, 4670907798, 4499576296, 4326717027, 4152290212, 3976252295, 3798557851,
  3619157541, 3438009919, 3255043121, 3070195348, 2883399573, 2694582273, 2503662759, 2310552605, 2115153251, 1917359135,
  1717039163, 1514052371, 1308236655, 1099402431, 887327177, 671739233, 452306820, 228609473, 0]

private def eVec130 : List Nat :=
[0, 9399283, 18764744, 28096104, 37393088, 46655422, 55882833, 65075055, 74231820, 83352864,
  92437928, 101486752, 110499080, 119474660, 128413240, 137314572, 146178410, 155004512, 163792636, 172542546,
  181254005, 189926781, 198560643, 207155364, 215710719, 224226486, 232702443, 241138375, 249534066, 257889304,
  266203880, 274477586, 282710217, 290901572, 299051451, 307159658, 315225997, 323250277, 331232309, 339171906,
  347068884, 354923061, 362734257, 370502296, 378227003, 385908208, 393545739, 401139432, 408689120, 416194643,
  423655841, 431072557, 438444636, 445771926, 453054277, 460291543, 467483577, 474630238, 481731386, 488786882,
  495796592, 502760382, 509678121, 516549681, 523374936, 530153763, 536886039, 543571647, 550210468, 556802388,
  563347296, 569845080, 576295634, 582698851, 589054629, 595362865, 601623462, 607836322, 614001352, 620118457,
  626187549, 632208539, 638181341, 644105871, 649982048, 655809791, 661589024, 667319671, 673001658, 678634914,
  684219369, 689754957, 695241612, 700679270, 706067870, 711407354, 716697663, 721938742, 727130537, 732272998,
  737366074, 742409717, 747403883, 752348525, 757243604, 762089077, 766884907, 771631057, 776327493, 780974181,
  785571090, 790118190, 794615456, 799062864, 803460396, 807808035, 812105768, 816353586, 820551481, 824699450,
  828797493, 832845611, 836843810, 840792098, 844690486, 848538988, 852337619, 856086400, 859785352, 863434500,
  867033870, 870583492, 874083398, 877533623, 880934203, 884285178, 887586589, 890838480, 894040898, 897193890,
  900297508, 903351803, 906356832, 909312649, 912219316, 915076892, 917885440, 920645026, 923355716, 926017578,
  928630683, 931195103, 933710913, 936178188, 938597005, 940967445, 943289586, 945563513, 947789308, 949967059,
  952096850, 954178772, 956212915, 958199369, 960138229, 962029587, 963873540, 965670186, 967419621, 969121947,
  970777263, 972385673, 973947278, 975462185, 976930498, 978352325, 979727773, 981056952, 982339971, 983576941,
  984767976, 985913188, 987012690, 988066599, 989075031, 990038101, 990955929, 991828632, 992656331, 993439146,
  994177197, 994870608, 995519500, 996123997, 996684224, 997200306, 997672368, 998100536, 998484937, 998825700,
  999122952, 999376822, 999587440, 999754936, 999879441, 999961085, 1000000000, 999996319, 999950173, 999861698,
  999731025, 999558289, 999343624, 999087166, 998789050, 998449411, 998068386, 997646110, 997182722, 996678358,
  996133155, 995547251, 994920785, 994253895, 993546718, 992799395, 992012065, 991184866, 990317939, 989411422,
  988465457, 987480184, 986455742, 985392272, 984289915, 983148812, 981969104, 980750932, 979494437, 978199761,
  976867044, 975496580, 974088658, 972643568, 971161594, 969643021, 968088130, 966497201, 964870510, 963208333,
  961510943, 959778611, 958011605, 956210192, 954374637, 952505203, 950602149, 948665735, 946696218, 944693851,
  942658888, 940591580, 938492174, 936360919, 934198059, 932003836, 929778494, 927522270, 925235402, 922918127,
  920570678, 918193286, 915786183, 913349598, 910883755, 908388882, 905865201, 903312933, 900732300, 898123518,
  895486804, 892822374, 890130440, 887411214, 884664905, 881891724, 879091875, 876265564, 873412995, 870534369,
  867629888, 864699749, 861744151, 858763289, 855757358, 852726550, 849671056, 846591068, 843486772, 840358356,
  837206006, 834029905, 830830237, 827607182, 824360921, 821091632, 817799492, 814484677, 811147362, 807787719,
  804405920, 801002136, 797576535, 794129286, 790660556, 787170508, 783659308, 780127118, 776574099, 773000412,
  769406216, 765791668, 762156926, 758502143, 754827475, 751133075, 747419094, 743685683, 739932991, 736161166,
  732370357, 728560708, 724732366, 720885473, 717020172, 713136605, 709234912, 705315233, 701377707, 697422470,
  693449658, 689459408, 685451852, 681427125, 677385358, 673326682, 669251228, 665159124, 661050498, 656925478,
  652784190, 648626759, 644453309, 640263963, 636058843, 631838072, 627601769, 623350053, 619083044, 614800859,
  610503614, 606191426, 601864409, 597522678, 593166346, 588795525, 584410326, 580010860, 575597238, 571169567,
  566741896, 562314225, 557886554, 553458883, 549031212, 544603541, 540175870, 535748199, 531320528, 526892857,
  522465186, 518037515, 513609844, 509182173, 504754502, 500326831, 495899160, 491471489, 487043818, 482616147,
  478188476, 473760805, 469333134, 464905463, 460477792, 456050121, 451622450, 447194779, 442767108, 438339437,
  433911766, 429484095, 425056424, 420628753, 416201082, 411773411, 407345740, 402918069, 398490398, 394062727,
  389635056, 385207385, 380779714, 376352043, 371924372, 367496701, 363069030, 358641359, 354213688, 349786017,
  345358346, 340930675, 336503004, 332075333, 327647662, 323219991, 318792320, 314364649, 309936978, 305509307,
  301081636, 296653965, 292226294, 287798623, 283370952, 278943281, 274515610, 270087939, 265660268, 261232597,
  256804926, 252377255, 247949584, 243521913, 239094242, 234666571, 230238900, 225811229, 221383558, 216955887,
  212528216, 208100545, 203672874, 199245203, 194817532, 190389861, 185962190, 181534519, 177106848, 172679177,
  168251506, 163823835, 159396164, 154968493, 150540822, 146113151, 141685480, 137257809, 132830138, 128402467,
  123974796, 119547125, 115119454, 110691783, 106264112, 101836441, 97408770, 92981099, 88553428, 84125757,
  79698086, 75270415, 70842744, 66415073, 61987402, 57559731, 53132060, 48704389, 44276718, 39849047,
  35421376, 30993704, 26566032, 22138360, 17710688, 13283016, 8855344, 4427672, 0]

private def u130 : List Nat :=
[0, 179946799, 359173852, 537681140, 715468644, 892536345, 1068884225, 1244512267, 1419420456, 1593608776,
  1767077213, 1939825755, 2111854389, 2283163105, 2453751893, 2623620745, 2792769654, 2961198614, 3128907621, 3295896672,
  3462165765, 3627714900, 3792544078, 3956653301, 4120042573, 4282711900, 4444661290, 4605890751, 4766400293, 4926189927,
  5085259667, 5243609528, 5401239525, 5558149677, 5714340002, 5869810521, 6024561256, 6178592230, 6331903468, 6484494995,
  6636366839, 6787519027, 6937951590, 7087664557, 7236657961, 7384931834, 7532486209, 7679321121, 7825436606, 7970832699,
  8115509437, 8259466858, 8402705000, 8545223901, 8687023601, 8828104139, 8968465554, 9108107886, 9247031176, 9385235463,
  9522720787, 9659487187, 9795534703, 9930863374, 10065473238, 10199364333, 10332536696, 10464990364, 10596725371, 10727741752,
  10858039540, 10987618766, 11116479460, 11244621650, 11372045363, 11498750624, 11624737455, 11750005876, 11874555905, 11998387556,
  12121500842, 12243895773, 12365572354, 12486530588, 12606770473, 12726292005, 12845095175, 12963179970, 13080546371, 13197194356,
  13313123898, 13428334963, 13542827513, 13656601502, 13769656880, 13881993589, 13993611564, 14104510733, 14214691015, 14324152323,
  14432894560, 14540917619, 14648221384, 14754805729, 14860670517, 14965815599, 15070240813, 15173945985, 15276930927, 15379195434,
  15480739286, 15581562244, 15681664088, 15781044617, 15879703646, 15977641006, 16074856545, 16171350126, 16267121633, 16362170961,
  16456498019, 16550102731, 16642985035, 16735144882, 16826582237, 16917297078, 17007289395, 17096559190, 17185106476, 17272931279,
  17360033634, 17446413588, 17532071199, 17617006532, 17701219663, 17784710678, 17867479670, 17949526741, 18030852001, 18111455567,
  18191337564, 18270498124, 18348937385, 18426655492, 18503652596, 18579928852, 18655484421, 18730319469, 18804434166, 18877828687,
  18950503209, 19022457914, 19093692991, 19164208643, 19234005072, 19303082484, 19371441084, 19439081078, 19506002672, 19572206073,
  19637691485, 19702459118, 19766509180, 19829841877, 19892457412, 19954355986, 20015537797, 20076003040, 20135751906, 20194784582,
  20253101251, 20310702091, 20367587276, 20423756974, 20479211347, 20533950551, 20587974736, 20641284048, 20693878627, 20745758603,
  20796924099, 20847375228, 20897112094, 20946134793, 20994443409, 21042038017, 21088918680, 21135085449, 21180538364, 21225277453,
  21269302730, 21312614196, 21355211839, 21397095634, 21438265537, 21478721491, 21518463421, 21557491236, 21595804828, 21633404068,
  21670288812, 21706458893, 21741914125, 21776654301, 21810679192, 21843988547, 21876582090, 21908459521, 21939620514, 21970064717,
  21999791750, 22028801206, 22057092646, 22084665603, 22111519576, 22137654031, 22163068399, 22187762074, 22211734412, 22234984727,
  22257512293, 22279316339, 22300396047, 22320750552, 22340378937, 22359280231, 22377453406, 22394897373, 22411610977, 22427592997,
  22442842136, 22457357020, 22471136190, 22484178094, 22496481081, 22508043390, 22518863140, 22528938314, 22538266742, 22546846080,
  22554673774, 22561751946, 22568082764, 22573668276, 22578510369, 22582610975, 22585971990, 22588595993, 22590484202, 22591638444,
  22592060508, 22591752146, 22590715073, 22588950967, 22586461467, 22583248176, 22579312614, 22574656308, 22569280749, 22563187389,
  22556377644, 22548852889, 22540614416, 22531663526, 22522001481, 22511629506, 22500548785, 22488760416, 22476265507, 22463065128,
  22449160308, 22434552037, 22419241266, 22403228905, 22386515825, 22369102802, 22350990626, 22332180046, 22312671769, 22292466461,
  22271564746, 22249967881, 22227677638, 22204694383, 22181018551, 22156650419, 22131590218, 22105838254, 22079394668, 22052259556,
  22024433697, 21995917087, 21966709674, 21936811358, 21906221991, 21874941375, 21842969262, 21810305486, 21776949696, 21742901488,
  21708160406, 21672726079, 21636597940, 21599775367, 21562257826, 21524044578, 21485135270, 21445529191, 21405225417, 21364222962,
  21322520777, 21280117748, 21237012855, 21193204847, 21148692405, 21103474138, 21057548582, 21010914373, 20963569893, 20915513448,
  20866743261, 20817257737, 20767055070, 20716132963, 20664489450, 20612122376, 20559029317, 20505208066, 20450655972, 20395370675,
  20339349261, 20282589003, 20225086973, 20166840104, 20107845232, 20048099029, 19987597998, 19926338522, 19864316832, 19801528998,
  19737970939, 19673638355, 19608526950, 19542632034, 19475948709, 19408471856, 19340196121, 19271115898, 19201225316, 19130518216,
  19058988137, 18986628287, 18913431608, 18839390543, 18764497119, 18688742908, 18612118981, 18534615857, 18456223448, 18376930986,
  18296726972, 18215598989, 18133533631, 18050516347, 17966531241, 17881560826, 17795585660, 17708583900, 17620530636, 17531396170,
  17441786056, 17351708216, 17261149271, 17170090236, 17078539054, 16986492843, 16894042299, 16801013121, 16707485595, 16613456710,
  16518923413, 16423882608, 16328331157, 16232265879, 16135683547, 16038574987, 15940942786, 15842783575, 15744093938, 15644870407,
  15545109462, 15444801342, 15343948619, 15242547611, 15140594593, 15038085757, 14935010781, 14831372224, 14727166122, 14622388419,
  14517035007, 14411101711, 14304584288, 14197478421, 14089772796, 13981469887, 13872565155, 13763053981, 13652931665, 13542193426,
  13430922170, 13319186275, 13206804402, 13093786164, 12980111282, 12865774256, 12750784873, 12635122045, 12518779978, 12401847790,
  12284224287, 12165903290, 12046878521, 11927143544, 11806691803, 11685516620, 11563628293, 11441002660, 11317632599, 11193510794,
  11068647799, 10943017935, 10816613412, 10689444937, 10561485573, 10432784513, 10303294898, 10172988473, 10041856232, 9909888897,
  9777076972, 9643431567, 9508921771, 9373537302, 9237267620, 9100101844, 8962051286, 8823081931, 8683181924, 8542339076,
  8400575129, 8257860933, 8114131105, 7969426193, 7823719725, 7676974586, 7529216635, 7380385712, 7230517241, 7079536826,
  6927465669, 6774274978, 6619943931, 6464456617, 6307788763, 6149914892, 5990816106, 5830468771, 5668848388, 5505931232,
  5341684992, 5176105631, 5009137820, 4840749729, 4670907799, 4499576297, 4326717028, 4152290213, 3976252296, 3798557852,
  3619157542, 3438009920, 3255043122, 3070195349, 2883399574, 2694582274, 2503662760, 2310552606, 2115153252, 1917359136,
  1717039164, 1514052372, 1308236656, 1099402432, 887327178, 671739234, 452306821, 228609474, 0]

private def c171_out : List Nat :=
[0, 151752918, 302897706, 453434279, 603362558, 752682473, 901393961, 1049496965, 1196991435, 1343877329,
  1490154611, 1635823251, 1780883225, 1925334516, 2069177113, 2212411012, 2355036214, 2497052725, 2638460558, 2779259731,
  2919450266, 3059032190, 3198005536, 3336370341, 3474126645, 3611274495, 3747813941, 3883745037, 4019067841, 4153782415,
  4287888825, 4421387141, 4554277436, 4686559787, 4818234272, 4949300974, 5079759981, 5209611381, 5338855265, 5467491726,
  5595520861, 5722942767, 5849757544, 5975965295, 6101566123, 6226560135, 6350947437, 6474728139, 6597902350, 6720470182,
  6842431746, 6963787156, 7084536526, 7204679969, 7324217601, 7443149537, 7561475892, 7679196782, 7796312321, 7912822625,
  8028727808, 8144027985, 8258723269, 8372813773, 8486299608, 8599180885, 8711457714, 8823130202, 8934198456, 9044662581,
  9154522682, 9263778870, 9372431251, 9480479929, 9587925006, 9694766580, 9801004746, 9906639596, 10011671218, 10116099700,
  10219925125, 10323147573, 10425767118, 10527783831, 10629197777, 10730009017, 10830217607, 10929823598, 11028827035, 11127227958,
  11225026402, 11322222395, 11418815959, 11514807111, 11610195860, 11704982212, 11799166164, 11892747708, 11985726828, 12078103499,
  12169877688, 12261049356, 12351618455, 12441584928, 12530948708, 12619709720, 12707867880, 12795423093, 12882375256, 12968724253,
  13054469961, 13139612245, 13224150957, 13308085940, 13391417023, 13474144023, 13556266746, 13637784983, 13718698513, 13799007100,
  13878710494, 13957808431, 14036300631, 14114186799, 14191466623, 14268139775, 14344205909, 14419664661, 14494515649, 14568758471,
  14642392706, 14715417912, 14787833627, 14859639365, 14930834617, 15001418850, 15071391507, 15140752003, 15209499726, 15277634036,
  15345154263, 15412059705, 15478349628, 15544023262, 15609079802, 15673518403, 15737338180, 15800538203, 15863117496, 15925075035,
  15986409741, 16047120479, 16107206050, 16166665187, 16225496550, 16283698713, 16341270158, 16398209260, 16454514262, 16510186614,
  16565227749, 16619639079, 16673422360, 16726579496, 16779111827, 16831020676, 16882307322, 16932973051, 16983019130, 17032446808,
  17081257315, 17129451838, 17177031571, 17223997689, 17270351349, 17316093689, 17361225803, 17405748739, 17449663581, 17492971447,
  17535673329, 17577770173, 17619263016, 17660152848, 17700440669, 17740127600, 17779214546, 17817702364, 17855591922, 17892884126,
  17929579805, 17965679768, 18001184807, 18036095693, 18070413179, 18104138028, 18137270984, 18169812740, 18201763971, 18233125363,
  18263897581, 18294081334, 18323677247, 18352685832, 18381107643, 18408943214, 18436193608, 18462858860, 18488939477, 18514435943,
  18539348722, 18563678257, 18587424971, 18610589266, 18633171521, 18655172060, 18676591221, 18697429320, 18717686650, 18737363484,
  18756460071, 18774976602, 18792913282, 18810270293, 18827047795, 18843245923, 18858864753, 18873904374, 18888364852, 18902246228,
  18915548520, 18928271721, 18940415798, 18951980694, 18962966287, 18973372468, 18983199104, 18992446035, 19001113074, 19009200007,
  19016707108, 19023635047, 19029983430, 19035751922, 19040940072, 19045547398, 19049573478, 19053017771, 19055879703, 19058159226,
  19059855700, 19060968452, 19061496777, 19061439937, 19060797158, 19059567633, 19057750619, 19055345236, 19052350569, 19048765663,
  19044589633, 19039821447, 19034460033, 19028504390, 19021953364, 19014806095, 19007061454, 18998718155, 18989774864, 18980230203,
  18970082745, 18959331137, 18947973852, 18936009313, 18923435890, 18910251898, 18896455730, 18882045587, 18867019612, 18851375888,
  18835112636, 18818227917, 18800719420, 18782585086, 18763822711, 18744429889, 18724404378, 18703743597, 18682445187, 18660506368,
  18637924501, 18614696792, 18590820342, 18566292177, 18541109197, 18515268171, 18488765776, 18461598571, 18433762990, 18405255351,
  18376071802, 18346208492, 18315661266, 18284425809, 18252497633, 18219872068, 18186544247, 18152509099, 18117761326, 18082295395,
  18046105518, 18009185696, 17971529544, 17933130353, 17893981059, 17854074210, 17813401922, 17771955840, 17729727079, 17686706187,
  17642882997, 17598246574, 17552785094, 17506485688, 17459334253, 17411315167, 17362410937, 17312601673, 17261863439, 17210739135,
  17159227030, 17107325384, 17055094036, 17002560232, 16949629551, 16896300190, 16842566060, 16788429586, 16733888909, 16678942149,
  16623587405, 16567818370, 16511637495, 16455042819, 16398032361, 16340604119, 16282751547, 16224468016, 16165760568, 16106636330,
  16047074691, 15987068792, 15926635180, 15865766964, 15804466683, 15742756027, 15680599220, 15617989117, 15554928211, 15491423929,
  15427464066, 15363046193, 15298167840, 15232826530, 15167019743, 15100750034, 15034014854, 14966806449, 14899122163, 14830964583,
  14762331022, 14693229399, 14623646333, 14553562836, 14482986848, 14411915484, 14340439438, 14268384406, 14195830671, 14122775219,
  14049214993, 13975146895, 13900567785, 13825474477, 13749863741, 13673726400, 13597065037, 13519876281, 13442156711, 13363902857,
  13285111195, 13205771960, 13125887720, 13045454790, 12964469441, 12882927860, 12800819722, 12718147582, 12634907471, 12551095330,
  12466707046, 12381738439, 12296185261, 12210043192, 12123300913, 12035960892, 11948018586, 11859469371, 11770308542, 11680531312,
  11590220583, 11499444726, 11408022398, 11315963205, 11223246863, 11129867865, 11035835992, 10941130150, 10845744539, 10749768269,
  10653100140, 10555733966, 10457663462, 10358882184, 10259383569, 10159160932, 10058224562, 9956550289, 9854130983, 9750959319,
  9647045842, 9542364864, 9436908585, 9330687704, 9223675273, 9115920474, 9007376438, 8898014898, 8787826838, 8676802968,
  8564933779, 8452230369, 8338661814, 8224217819, 8108887829, 7992660950, 7875548478, 7757516383, 7638552793, 7518645503,
  7397816237, 7276035826, 7153238869, 7029465894, 6904690407, 6778875273, 6652046327, 6524143386, 6395201849, 6265147294,
  6134000895, 6001733831, 5868325249, 5733759207, 5598011397, 5461056305, 5322874997, 5183443797, 5042738162, 4900734321,
  4757399915, 4612730854, 4466671750, 4319190713, 4170254119, 4019826162, 3867868570, 3714341478, 3559201238, 3402402322,
  3243895278, 3083638534, 2921560086, 2757597978, 2591685002, 2423747432, 2253704342, 2081467031, 1906936613, 1730007136,
  1550547028, 1368414728, 1183447365, 995454331, 804211672, 609445579, 410820693, 207909385, 0]

private def c172_m0 : List Nat :=
[0, 148782044, 296969836, 444563359, 591562604, 737967566, 883778246, 1028994651, 1173616794, 1317644691,
  1461078366, 1603917847, 1746163166, 1887814363, 2028871481, 2169334567, 2309203674, 2448478858, 2587160180, 2725247704,
  2862741498, 2999641633, 3135948185, 3271661233, 3406780859, 3541307149, 3675240191, 3808580076, 3941326898, 4073480755,
  4205041746, 4336009974, 4466385543, 4596168559, 4725359134, 4853957378, 4981963403, 5109377324, 5236199256, 5362429317,
  5488067626, 5613114302, 5737569467, 5861433242, 5984705750, 6107387115, 6229477460, 6350976911, 6471885592, 6592203627,
  6711931142, 6831068262, 6949615112, 7067571816, 7184938498, 7301715281, 7417902288, 7533499641, 7648507460, 7762925865,
  7876754975, 7989994907, 8102645776, 8214707696, 8326180779, 8437065136, 8547360874, 8657068099, 8766186918, 8874717440,
  8982659771, 9090014015, 9196780271, 9302958636, 9408549202, 9513552058, 9617967289, 9721794978, 9825035204, 9927688042,
  10029753562, 10131231828, 10232122899, 10332426830, 10432143670, 10531273463, 10629816246, 10727772051, 10825140905, 10921922827,
  11018117830, 11113725921, 11208747100, 11303181362, 11397028694, 11490289077, 11582962483, 11675048877, 11766548215, 11857460445,
  11947785506, 12037523328, 12126673833, 12215236932, 12303212527, 12390600511, 12477400766, 12563613163, 12649237563, 12734273818,
  12818721765, 12902581231, 12985852032, 13068533968, 13150626830, 13232130393, 13313044421, 13393368661, 13473102848, 13552246701,
  13630799924, 13708762205, 13786133217, 13862912613, 13939100032, 14014695092, 14089697395, 14164106521, 14237922032, 14311143470,
  14383770355, 14455802183, 14527238430, 14598078545, 14668321953, 14737968052, 14807016214, 14875465782, 14943316068, 15010566354,
  15077215889, 15143263888, 15208709528, 15273551948, 15337790247, 15401423480, 15464450656, 15526870734, 15588682622, 15649885170,
  15710477165, 15770457328, 15829824305, 15888576659, 15946712861, 16004231275, 16061130135, 16117410809, 16173074647, 16228122980,
  16282557122, 16336378727, 16389589597, 16442190976, 16494184090, 16545570122, 16596350262, 16646525683, 16696097539, 16745066968,
  16793435063, 16841202927, 16888371643, 16934942277, 16980915877, 17026293448, 17071075949, 17115264375, 17158859757, 17201863000,
  17244274964, 17286096600, 17327328813, 17367972518, 17408028750, 17447498331, 17486382037, 17524680653, 17562395003, 17599525834,
  17636073877, 17672039843, 17707424424, 17742228294, 17776452138, 17810096622, 17843162363, 17875649959, 17907560020, 17938893136,
  17969649940, 17999830984, 18029436706, 18058467587, 18086924089, 18114807199, 18142116884, 18168853579, 18195017698, 18220609636,
  18245629766, 18270078442, 18293955996, 18317262741, 18339998934, 18362164845, 18383760724, 18404786798, 18425243275, 18445130339,
  18464448116, 18483196749, 18501376356, 18518987033, 18536028855, 18552501835, 18568406000, 18583741356, 18598507884, 18612705542,
  18626334263, 18639393956, 18651884506, 18663805732, 18675157469, 18685939526, 18696151686, 18705793707, 18714865321, 18723366741,
  18731298579, 18738660388, 18745451778, 18751672246, 18757321259, 18762398343, 18766902904, 18770834320, 18774192488, 18776976719,
  18779186291, 18780820450, 18781878410, 18782359350, 18782262415, 18781586815, 18780331625, 18778495882, 18776078588, 18773078811,
  18769495475, 18765327466, 18760573737, 18755233092, 18749304627, 18742787171, 18735679395, 18727979926, 18719687345, 18710800185,
  18701317054, 18691236386, 18680556565, 18669275924, 18657392742, 18644905372, 18631811981, 18618110677, 18603799507, 18588876657,
  18573340153, 18557187653, 18540417064, 18523026150, 18505012474, 18486373762, 18467107404, 18447211011, 18426681774, 18405517025,
  18383713944, 18361269605, 18338181006, 18314445023, 18290058400, 18265017792, 18239319733, 18212960636, 18185936797, 18158244345,
  18129879408, 18100837813, 18071115228, 18040707149, 18009608891, 17977815574, 17945322113, 17912123201, 17878213295, 17843586598,
  17808237105, 17772158427, 17735343852, 17697786316, 17659478367, 17620412127, 17580579248, 17539970855, 17498577508, 17456389059,
  17413394594, 17369582316, 17324939389, 17279451749, 17233103822, 17185878175, 17137754990, 17088710426, 17039281497, 16989466499,
  16939263700, 16888671360, 16837749318, 16786524820, 16734903444, 16682883388, 16630458564, 16577631396, 16524400025, 16470762570,
  16416717132, 16362257403, 16307385833, 16252100463, 16196399310, 16140280373, 16083737107, 16026762882, 15969364740, 15911549808,
  15853297475, 15794600882, 15735476576, 15675917666, 15615926690, 15555525339, 15494677837, 15433377040, 15371625440, 15309430464,
  15246779907, 15183671339, 15120102292, 15056070288, 14991572807, 14926612403, 14861186528, 14795287428, 14728912447, 14662064173,
  14594739917, 14526947600, 14458673839, 14389899648, 14320632965, 14250870907, 14180704166, 14109958439, 14038714010, 13966967863,
  13894716943, 13821958151, 13748688346, 13674904343, 13600602913, 13525774877, 13450422820, 13374543370, 13298133106, 13221188557,
  13143706201, 13065676271, 12987101336, 12907977712, 12828301668, 12748069393, 12667270560, 12585907725, 12503976920, 12421474084,
  12338395105, 12254735804, 12170491932, 12085659169, 12000226196, 11914195481, 11827562481, 11740322572, 11652471049, 11564003125,
  11475001701, 11385535150, 11295422127, 11204672240, 11113265203, 11021195510, 10928472942, 10835076405, 10741000099, 10646333134,
  10550974311, 10454917442, 10358156244, 10260684272, 10162494963, 10063581631, 9963954567, 9863589600, 9762479599, 9660617240,
  9558013069, 9454641397, 9350494424, 9245582849, 9139879723, 9033434230, 8926199500, 8818147266, 8709268511, 8599553946,
  8488994063, 8377599959, 8265340710, 8152206021, 8038185337, 7923267763, 7807464596, 7690741807, 7573087523, 7454489538,
  7334969577, 7214498471, 7093010819, 6970547149, 6847080968, 6722575139, 6597055499, 6470461864, 6342829632, 6214084383,
  6084247289, 5953289531, 5821190254, 5687933517, 5553495012, 5417849226, 5280977223, 5142855328, 5003458999, 4862764464,
  4720739363, 4577379607, 4432629808, 4286458077, 4138830788, 3989712137, 3839063850, 3686846063, 3533015128, 3377525517,
  3220327779, 3061380341, 2900611199, 2737958397, 2573354727, 2406726463, 2237992679, 2067064674, 1893843561, 1718223389,
  1540072587, 1359249592, 1175591534, 988907805, 798974451, 605517664, 408202083, 206600080, 0]

private def c172_out : List Nat :=
[0, 148781412, 296968575, 444561473, 591560096, 737964439, 883774503, 1028990295, 1173611828, 1317639119,
  1461072191, 1603911072, 1746155795, 1887806398, 2028862925, 2169325424, 2309193947, 2448468550, 2587149294, 2725236243,
  2862729466, 2999629034, 3135935022, 3271647509, 3406766578, 3541292314, 3675224805, 3808564142, 3941310420, 4073463736,
  4205024190, 4335991884, 4466366922, 4596149411, 4725339462, 4853937185, 4981942693, 5109356100, 5236177522, 5362407076,
  5488044881, 5613091057, 5737545725, 5861409007, 5984681026, 6107361905, 6229451768, 6350950739, 6471858944, 6592176507,
  6711903553, 6831040208, 6949586596, 7067542841, 7184909068, 7301685399, 7417871958, 7533468866, 7648476244, 7762894212,
  7876722888, 7989962389, 8102612831, 8214674328, 8326146991, 8437030931, 8547326256, 8657033071, 8766151484, 8874681603,
  8982623535, 9089977383, 9196743247, 9302921223, 9408511404, 9513513878, 9617928730, 9721756044, 9824995899, 9927648370,
  10029713526, 10131191431, 10232082145, 10332385723, 10432102213, 10531231659, 10629774099, 10727729565, 10825098083, 10921879672,
  11018074346, 11113682111, 11208702968, 11303136911, 11396983928, 11490243999, 11582917097, 11675003186, 11766502222, 11857414154,
  11947738920, 12037476451, 12126626668, 12215189483, 12303164798, 12390552505, 12477352486, 12563564613, 12649188747, 12734224738,
  12818672425, 12902531635, 12985802183, 13068483870, 13150576486, 13232079807, 13312993595, 13393317599, 13473051554, 13552195178,
  13630748176, 13708710235, 13786081028, 13862860209, 13939047416, 14014642268, 14089644365, 14164053289, 14237868602, 14311089845,
  14383716538, 14455748178, 14527184239, 14598024172, 14668267401, 14737913325, 14806961315, 14875410714, 14943260835, 15010510959,
  15077160336, 15143208179, 15208653667, 15273495938, 15337734091, 15401367182, 15464394219, 15526814162, 15588625918, 15649828337,
  15710420206, 15770400247, 15829767105, 15888519343, 15946655432, 16004173736, 16061072490, 16117353061, 16173016799, 16228065035,
  16282499083, 16336320597, 16389531380, 16442132675, 16494125708, 16545511662, 16596291727, 16646467075, 16696038862, 16745008225,
  16793376257, 16841144060, 16888312718, 16934883297, 16980856846, 17026234368, 17071016823, 17115205206, 17158800548, 17201803754,
  17244215684, 17286037288, 17327269472, 17367913150, 17407969359, 17447438920, 17486322608, 17524621208, 17562335545, 17599466366,
  17636014402, 17671980363, 17707364942, 17742168813, 17776392660, 17810037150, 17843102899, 17875590506, 17907500580, 17938833712,
  17969590534, 17999771598, 18029377343, 18058408249, 18086864779, 18114747919, 18142057637, 18168794367, 18194958524, 18220550501,
  18245570673, 18270019393, 18293896994, 18317203788, 18339940032, 18362105997, 18383701932, 18404728065, 18425184602, 18445071728,
  18464389570, 18483138270, 18501317946, 18518928695, 18535970590, 18552443645, 18568347888, 18583683324, 18598449935, 18612647677,
  18626276484, 18639336266, 18651826906, 18663748224, 18675100055, 18685882208, 18696094467, 18705736589, 18714808305, 18723309830,
  18731241775, 18738603692, 18745395193, 18751615774, 18757264901, 18762342101, 18766846781, 18770778317, 18774136607, 18776920962,
  18779130660, 18780764947, 18781823036, 18782304107, 18782207305, 18781531840, 18780276786, 18778441182, 18776024028, 18773024393,
  18769441201, 18765273337, 18760519755, 18755179259, 18749250944, 18742733640, 18735626018, 18727926705, 18719634281, 18710747280,
  18701264309, 18691183803, 18680504146, 18669223671, 18657340656, 18644853455, 18631760235, 18618059103, 18603748107, 18588825432,
  18573289105, 18557136783, 18540366374, 18522975642, 18504962149, 18486323622, 18467057450, 18447161244, 18426632196, 18405467638,
  18383664749, 18361220603, 18338132199, 18314396412, 18290009987, 18264969577, 18239271718, 18212912823, 18185889187, 18158196940,
  18129832209, 18100790822, 18071068446, 18040660577, 18009562531, 17977769427, 17945276180, 17912077483, 17878167794, 17843541315,
  17808192041, 17772113584, 17735299231, 17697741918, 17659434194, 17620368180, 17580535528, 17539927363, 17498534246, 17456346028,
  17413351795, 17369539750, 17324897057, 17279409653, 17233061963, 17185836554, 17137713608, 17088669285, 17039240597, 16989425839,
  16939223281, 16888631181, 16837709379, 16786485121, 16734863986, 16682844171, 16630419587, 16577592659, 16524361528, 16470724314,
  16416679116, 16362219627, 16307348298, 16252063169, 16196362257, 16140243561, 16083700536, 16026726551, 15969328650, 15911513958,
  15853261865, 15794565512, 15735441447, 15675882777, 15615892042, 15555490932, 15494643671, 15433343115, 15371591755, 15309397020,
  15246746704, 15183638377, 15120069570, 15056037806, 14991540566, 14926580403, 14861154769, 14795255910, 14728881170, 14662033137,
  14594709122, 14526917045, 14458643525, 14389869574, 14320603132, 14250841315, 14180674815, 14109929329, 14038685140, 13966939234,
  13894688554, 13821930003, 13748660439, 13674876677, 13600575487, 13525747692, 13450395875, 13374516665, 13298106641, 13221162333,
  13143680217, 13065650528, 12987075834, 12907952450, 12828276647, 12748044613, 12667246021, 12585883427, 12503952862, 12421450267,
  12338371529, 12254712468, 12170468837, 12085636314, 12000203581, 11914173106, 11827540346, 11740300677, 11652449394, 11563981711,
  11474980528, 11385514217, 11295401435, 11204651788, 11113244992, 11021175540, 10928453213, 10835056917, 10740980852, 10646314128,
  10550955546, 10454898918, 10358137960, 10260666229, 10162477160, 10063564069, 9963937245, 9863572518, 9762462758, 9660600640,
  9557996710, 9454625278, 9350478545, 9245567210, 9139864325, 9033419072, 8926184582, 8818132588, 8709254074, 8599539750,
  8488980107, 8377586244, 8265327235, 8152192786, 8038172342, 7923255009, 7807452083, 7690729534, 7573075490, 7454477746,
  7334958026, 7214487161, 7092999750, 6970536321, 6847070380, 6722564792, 6597045392, 6470451997, 6342820006, 6214074997,
  6084238144, 5953280626, 5821181590, 5687925094, 5553486830, 5417841285, 5280969523, 5142847869, 5003451780, 4862757485,
  4720732625, 4577373110, 4432623552, 4286452061, 4138825013, 3989706602, 3839058556, 3686841010, 3533010316, 3377520946,
  3220323448, 3061376250, 2900607349, 2737954787, 2573351357, 2406723333, 2237989789, 2067062024, 1893841152, 1718221221,
  1540070659, 1359247905, 1175590088, 988906600, 798973487, 605516941, 408201601, 206599839, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 498 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 368 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 91538400 92248000 1000000 tailC_130_1024 368 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 231895421116 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    231895421116 * 709600 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 498, (runPrimalTours 498 130 1024 80 (gsInitList180 498)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 498) (b := 130) (epsP := 1024) (s_sub_b := 368) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 91538400) (bp := 92248000) (p := 709600) (q := 1000000)
    (D := 1000000000) (A := 231895421116) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 498 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 327) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 498 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 326) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 498 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 326) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 498 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 498 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 498 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 498 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 498 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 498 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 498 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 498 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 148781410 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 498 W14_D_FIN W14_EPS_172 (runCone 498 w14OuterCone c172_out) = 148781410 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 148781410 D24 (842717 * 842717) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 498 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 498 498 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 498 498 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 498, (gsSchedUQ24_180 498 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 498 w14OuterStages = (runPrimalTours 498 172 W14_EPS_172 23 (runPrimalTours 498 171 W14_EPS_172 5 (runPrimalTours 498 130 W14_EPS_PRE 80 (gsInitList180 498)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 498 w14OuterStages = (runPrimalTours 498 172 44000 23 (runPrimalTours 498 171 44000 5 (runPrimalTours 498 130 1024 80 (gsInitList180 498)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 498, (runPrimalTours 498 171 44000 5 (runPrimalTours 498 130 1024 80 (gsInitList180 498))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 498 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 498) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 498) (le_refl 498)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 498) (le_refl 498)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 148781410 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 498 W14_D_FIN W14_EPS_172
            (runCone 498 w14OuterCone (gsSchedUQ24_180 498 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 498 W14_D_FIN W14_EPS_172 (runCone 498 w14OuterCone c172_out) := hmono_n
      _ = 148781410 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((148781410 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((842717 * 842717 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
