import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 491` Hermite Multiplier (`gamma = 792431 / 10000 = 79.243100`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `146717234` (`gamma_exact = 79.242622 <= 79.243100`).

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
def W14_GAMMA_NUM : Nat := 792431
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1237685120, 2470318464, 3697900032, 4920429824, 6137907840, 7350334080, 8557708544, 9760031232, 10957302144,
  12149521280, 13336688640, 14518804224, 15695868032, 16867880064, 18034840320, 19196748800, 20353605504, 21505410432, 22652163584,
  23793864960, 24930514560, 26062112384, 27188658432, 28310152704, 29426595200, 30537985920, 31644324864, 32745612032, 33841847424,
  34933031040, 36019162880, 37100242944, 38176271232, 39247247744, 40313172480, 41374045440, 42429866624, 43480636032, 44526353664,
  45567019520, 46602633600, 47633195904, 48658706432, 49679165184, 50694572160, 51704927360, 52710230784, 53710482432, 54705682304,
  55695830400, 56680926720, 57660971264, 58635964032, 59605905024, 60570794240, 61530631680, 62485417344, 63435151232, 64379833344,
  65319463680, 66254042240, 67183569024, 68108044032, 69027467264, 69941838720, 70851158400, 71755426304, 72654642432, 73548806784,
  74437919360, 75321980160, 76200989184, 77074946432, 77943851904, 78807705600, 79666507520, 80520257664, 81368956032, 82212602624,
  83051197440, 83884740480, 84713231744, 85536671232, 86355058944, 87168394880, 87976679040, 88779911424, 89578092032, 90371220864,
  91159297920, 91942323200, 92720296704, 93493218432, 94261088384, 95023906560, 95781672960, 96534387584, 97282050432, 98024661504,
  98762220800, 99494728320, 100222184064, 100944588032, 101661940224, 102374240640, 103081489280, 103783686144, 104480831232, 105172924544,
  105859966080, 106541955840, 107218893824, 107890780032, 108557614464, 109219397120, 109876128000, 110527807104, 111174434432, 111816009984,
  112452533760, 113084005760, 113710425984, 114331794432, 114948111104, 115559376000, 116165589120, 116766750464, 117362860032, 117953917824,
  118539923840, 119120878080, 119696780544, 120267631232, 120833430144, 121394177280, 121949872640, 122500516224, 123046108032, 123586648064,
  124122136320, 124652572800, 125177957504, 125698290432, 126213571584, 126723800960, 127228978560, 127729104384, 128224178432, 128714200704,
  129199171200, 129679089920, 130153956864, 130623772032, 131088535424, 131548247040, 132002906880, 132452514944, 132897071232, 133336575744,
  133771028480, 134200429440, 134624778624, 135044076032, 135458321664, 135867515520, 136271657600, 136670747904, 137064786432, 137453773184,
  137837708160, 138216591360, 138590422784, 138959202432, 139322930304, 139681606400, 140035230720, 140383803264, 140727324032, 141065793024,
  141399210240, 141727575680, 142050889344, 142369151232, 142682361344, 142990519680, 143293626240, 143591681024, 143884684032, 144172635264,
  144455534720, 144733382400, 145006178304, 145273922432, 145536614784, 145794255360, 146046844160, 146294381184, 146536866432, 146774299904,
  147006681600, 147234011520, 147456289664, 147673516032, 147885690624, 148092813440, 148294884480, 148491903744, 148683871232, 148870786944,
  149052650880, 149229463040, 149401223424, 149567932032, 149729588864, 149886193920, 150037747200, 150184248704, 150325698432, 150462096384,
  150593442560, 150719736960, 150840979584, 150957170432, 151068309504, 151174396800, 151275432320, 151371416064, 151462348032, 151548228224,
  151629056640, 151704833280, 151775558144, 151841231232, 151901852544, 151957422080, 152007939840, 152053405824, 152093820032, 152129182464,
  152159493120, 152184752000, 152204959104, 152220114432, 152230217984, 152235269760, 152235269760, 152230217984, 152220114432, 152204959104,
  152184752000, 152159493120, 152129182464, 152093820032, 152053405824, 152007939840, 151957422080, 151901852544, 151841231232, 151775558144,
  151704833280, 151629056640, 151548228224, 151462348032, 151371416064, 151275432320, 151174396800, 151068309504, 150957170432, 150840979584,
  150719736960, 150593442560, 150462096384, 150325698432, 150184248704, 150037747200, 149886193920, 149729588864, 149567932032, 149401223424,
  149229463040, 149052650880, 148870786944, 148683871232, 148491903744, 148294884480, 148092813440, 147885690624, 147673516032, 147456289664,
  147234011520, 147006681600, 146774299904, 146536866432, 146294381184, 146046844160, 145794255360, 145536614784, 145273922432, 145006178304,
  144733382400, 144455534720, 144172635264, 143884684032, 143591681024, 143293626240, 142990519680, 142682361344, 142369151232, 142050889344,
  141727575680, 141399210240, 141065793024, 140727324032, 140383803264, 140035230720, 139681606400, 139322930304, 138959202432, 138590422784,
  138216591360, 137837708160, 137453773184, 137064786432, 136670747904, 136271657600, 135867515520, 135458321664, 135044076032, 134624778624,
  134200429440, 133771028480, 133336575744, 132897071232, 132452514944, 132002906880, 131548247040, 131088535424, 130623772032, 130153956864,
  129679089920, 129199171200, 128714200704, 128224178432, 127729104384, 127228978560, 126723800960, 126213571584, 125698290432, 125177957504,
  124652572800, 124122136320, 123586648064, 123046108032, 122500516224, 121949872640, 121394177280, 120833430144, 120267631232, 119696780544,
  119120878080, 118539923840, 117953917824, 117362860032, 116766750464, 116165589120, 115559376000, 114948111104, 114331794432, 113710425984,
  113084005760, 112452533760, 111816009984, 111174434432, 110527807104, 109876128000, 109219397120, 108557614464, 107890780032, 107218893824,
  106541955840, 105859966080, 105172924544, 104480831232, 103783686144, 103081489280, 102374240640, 101661940224, 100944588032, 100222184064,
  99494728320, 98762220800, 98024661504, 97282050432, 96534387584, 95781672960, 95023906560, 94261088384, 93493218432, 92720296704,
  91942323200, 91159297920, 90371220864, 89578092032, 88779911424, 87976679040, 87168394880, 86355058944, 85536671232, 84713231744,
  83884740480, 83051197440, 82212602624, 81368956032, 80520257664, 79666507520, 78807705600, 77943851904, 77074946432, 76200989184,
  75321980160, 74437919360, 73548806784, 72654642432, 71755426304, 70851158400, 69941838720, 69027467264, 68108044032, 67183569024,
  66254042240, 65319463680, 64379833344, 63435151232, 62485417344, 61530631680, 60570794240, 59605905024, 58635964032, 57660971264,
  56680926720, 55695830400, 54705682304, 53710482432, 52710230784, 51704927360, 50694572160, 49679165184, 48658706432, 47633195904,
  46602633600, 45567019520, 44526353664, 43480636032, 42429866624, 41374045440, 40313172480, 39247247744, 38176271232, 37100242944,
  36019162880, 34933031040, 33841847424, 32745612032, 31644324864, 30537985920, 29426595200, 28310152704, 27188658432, 26062112384,
  24930514560, 23793864960, 22652163584, 21505410432, 20353605504, 19196748800, 18034840320, 16867880064, 15695868032, 14518804224,
  13336688640, 12149521280, 10957302144, 9760031232, 8557708544, 7350334080, 6137907840, 4920429824, 3697900032, 2470318464,
  1237685120, 0]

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
[0, 177442837, 354165805, 530168891, 705452081, 880015363, 1053858727, 1226982163, 1399385663, 1571069220,
  1742032828, 1912276483, 2081800182, 2250603923, 2418687706, 2586051532, 2752695403, 2918619324, 3083823300, 3248307338,
  3412071447, 3575115637, 3737439919, 3899044307, 4059928816, 4220093462, 4379538262, 4538263235, 4696268402, 4853553785,
  5010119407, 5165965293, 5321091468, 5475497960, 5629184796, 5782152007, 5934399622, 6085927674, 6236736195, 6386825218,
  6536194778, 6684844911, 6832775652, 6979987038, 7126479107, 7272251897, 7417305446, 7561639794, 7705254980, 7848151043,
  7990328023, 8131785961, 8272524896, 8412544868, 8551845916, 8690428080, 8828291399, 8965435911, 9101861654, 9237568665,
  9372556981, 9506826636, 9640377665, 9773210101, 9905323975, 10036719317, 10167396155, 10297354516, 10426594425, 10555115904,
  10682918973, 10810003650, 10936369950, 11062017885, 11186947464, 11311158693, 11434651575, 11557426108, 11679482288, 11800820106,
  11921439549, 12041340599, 12160523233, 12278987423, 12396733136, 12513760334, 12630068971, 12745658997, 12860530354, 12974682977,
  13088116794, 13200831725, 13312827681, 13424104566, 13534662273, 13644500686, 13753619679, 13862019115, 13969698845, 14076658708,
  14182898528, 14288418118, 14393217273, 14497295773, 14600653379, 14703289872, 14805205049, 14906398726, 15006870734, 15106620921,
  15205649150, 15303955305, 15401539281, 15498400987, 15594540347, 15689957299, 15784651794, 15878623797, 15971873286, 16064400251,
  16156204694, 16247286628, 16337646079, 16427283082, 16516197685, 16604389944, 16691859925, 16778607704, 16864633367, 16949937007,
  17034518726, 17118378634, 17201516848, 17283933493, 17365628701, 17446602611, 17526855367, 17606387119, 17685198023, 17763288241,
  17840657938, 17917307284, 17993236453, 18068445623, 18142934976, 18216704701, 18289755001, 18362086079, 18433698139, 18504591387,
  18574766029, 18644222271, 18712960320, 18780980380, 18848282661, 18914867371, 18980734716, 19045884899, 19110318121, 19174034580,
  19237034471, 19299317985, 19360885309, 19421736626, 19481872114, 19541291947, 19599996293, 19657985314, 19715259166, 19771818000,
  19827661961, 19882791188, 19937205812, 19990905956, 20043891733, 20096163247, 20147720594, 20198563859, 20248693115, 20298108426,
  20346809843, 20394797407, 20442071145, 20488631071, 20534477185, 20579609476, 20624027919, 20667732470, 20710723072, 20752999651,
  20794562114, 20835410354, 20875544242, 20914963634, 20953668363, 20991658243, 21028933068, 21065492608, 21101336611, 21136464802,
  21170876881, 21204572522, 21237551373, 21269813055, 21301357159, 21332183247, 21362290852, 21391679473, 21420348577, 21448297594,
  21475525918, 21502032904, 21527817867, 21552880081, 21577218775, 21600833131, 21623722284, 21645885317, 21667321260, 21688029083,
  21708007698, 21727255951, 21745772619, 21763556406, 21780605938, 21796919756, 21812496308, 21827333943, 21841430901, 21854785299,
  21867395121, 21879258197, 21890372183, 21900734525, 21910347345, 21919212811, 21927332971, 21934709712, 21941344966, 21947240629,
  21952399280, 21956822138, 21960511028, 21963467740, 21965694027, 21967191602, 21967962144, 21968007292, 21967328649, 21965927735,
  21963806077, 21960965166, 21957406455, 21953131358, 21948141252, 21942437427, 21936021185, 21928893788, 21921056461, 21912510389,
  21903256669, 21893296409, 21882630678, 21871260506, 21859186883, 21846410760, 21832933047, 21818754615, 21803876241, 21788298714,
  21772022782, 21755049153, 21737378493, 21719011426, 21699949209, 21680193615, 21659745008, 21638603824, 21616770340, 21594244788,
  21571027473, 21547118536, 21522518072, 21497226861, 21471244899, 21444572134, 21417208466, 21389153747, 21360407779, 21330970314,
  21300841186, 21270020044, 21238506484, 21206300051, 21173400372, 21139806881, 21105518957, 21070536064, 21034857465, 20998482806,
  20961411375, 20923642249, 20885174443, 20846006907, 20806138527, 20765568282, 20724294922, 20682317128, 20639633509, 20596242602,
  20552143041, 20507333209, 20461811412, 20415575873, 20368624998, 20320956979, 20272569520, 20223460655, 20173628229, 20123069818,
  20071783215, 20019765769, 19967015120, 19913528355, 19859302745, 19804335363, 19748623142, 19692162918, 19634951363, 19576984980,
  19518260153, 19458773111, 19398519926, 19337496515, 19275698580, 19213121823, 19149761555, 19085612878, 19020670674, 18954929588,
  18888384013, 18821028080, 18752855629, 18683860198, 18614034996, 18543372965, 18471866549, 18399507773, 18326288210, 18252198931,
  18177230455, 18101372694, 18024614880, 17946945515, 17868352181, 17788821471, 17708338835, 17626888377, 17544452610, 17461012093,
  17376544981, 17291026365, 17204426547, 17117351081, 17029807889, 16941783592, 16853259206, 16764242672, 16674731109, 16584815213,
  16494320683, 16403327806, 16311833569, 16219834920, 16127328763, 16034311961, 15940781331, 15846733648, 15752159736, 15657062183,
  15561437620, 15465282631, 15368593748, 15271367452, 15173593980, 15075275905, 14976409545, 14876991176, 14777016988, 14676476660,
  14575372751, 14473701297, 14371458243, 14268639480, 14165240832, 14061258057, 13956686838, 13851515861, 13745747600, 13639377516,
  13532400990, 13424813322, 13316609731, 13207873123, 13098671876, 12988824652, 12878341063, 12767200830, 12655398452, 12542943717,
  12429815537, 12316008119, 12201610579, 12086521725, 11970735376, 11854245256, 11737044927, 11619127834, 11500487299, 11381133621,
  11261042636, 11140207223, 11018620066, 10896291720, 10773196504, 10649326629, 10524692803, 10399268088, 10273101677, 10146146710,
  10018374933, 9889777340, 9760344653, 9630067376, 9498956619, 9366981471, 9234131650, 9100396616, 8965765488, 8830249578,
  8693814872, 8556449513, 8418141313, 8278912014, 8138732466, 7997537286, 7855367022, 7712195202, 7567984711, 7422761408,
  7276465133, 7129131310, 6980685544, 6831149035, 6680492993, 6528696594, 6375743928, 6221610722, 6066271499, 5909707361,
  5751894674, 5592808939, 5432426431, 5270714839, 5107670127, 4943236964, 4777383521, 4610076240, 4441279386, 4270954766,
  4099062599, 3925559330, 3750399534, 3573533872, 3394920898, 3214488748, 3032175624, 2847914497, 2661631845, 2473246979,
  2282671473, 2089806767, 1894547300, 1696761977, 1496309833, 1293028766, 1086729190, 877188584, 664135288, 447237524,
  226074825, 0]

private def eVec130 : List Nat :=
[0, 9584082, 19132648, 28645412, 38122085, 47562386, 56966034, 66332752, 75662263, 84954297,
  94208583, 103424855, 112602849, 121742304, 130842962, 139904566, 148926863, 157909605, 166852543, 175755432,
  184618031, 193440100, 202221403, 210961707, 219660780, 228318394, 236934325, 245508348, 254040244, 262529796,
  270976790, 279381012, 287742255, 296060312, 304334979, 312566055, 320753341, 328896642, 336995766, 345050521,
  353060719, 361026177, 368946711, 376822141, 384652291, 392436986, 400176054, 407869325, 415516634, 423117815,
  430672707, 438181152, 445642992, 453058074, 460426247, 467747361, 475021270, 482247831, 489426901, 496558343,
  503642020, 510677798, 517665544, 524605132, 531496433, 538339323, 545133682, 551879388, 558576327, 565224382,
  571823441, 578373395, 584874136, 591325559, 597727560, 604080040, 610382900, 616636043, 622839376, 628992807,
  635096247, 641149609, 647152808, 653105761, 659008388, 664860610, 670662351, 676413537, 682114097, 687763960,
  693363058, 698911327, 704408702, 709855123, 715250529, 720594864, 725888072, 731130100, 736320896, 741460412,
  746548599, 751585413, 756570810, 761504749, 766387190, 771218097, 775997437, 780725183, 785401308, 790025791,
  794598614, 799119761, 803589220, 808006984, 812373046, 816687404, 820950059, 825161015, 829320280, 833427861,
  837483774, 841488032, 845440656, 849341664, 853191083, 856988938, 860735258, 864430076, 868073425, 871665344,
  875205870, 878695047, 882132918, 885519530, 888854931, 892139174, 895372311, 898554399, 901685494, 904765657,
  907794951, 910773438, 913701185, 916578261, 919404735, 922180680, 924906169, 927581278, 930206084, 932780668,
  935305109, 937779491, 940203899, 942578418, 944903136, 947178144, 949403531, 951579390, 953705815, 955782902,
  957810748, 959789452, 961719112, 963599830, 965431709, 967214853, 968949366, 970635355, 972272928, 973862194,
  975403262, 976896244, 978341252, 979738399, 981087801, 982389572, 983643830, 984850693, 986010278, 987122705,
  988188096, 989206572, 990178255, 991103268, 991981736, 992813784, 993599539, 994339125, 995032672, 995680307,
  996282160, 996838360, 997349038, 997814324, 998234352, 998609252, 998939159, 999224207, 999464528, 999660260,
  999811536, 999918494, 999981270, 1000000000, 999974823, 999905877, 999793300, 999637232, 999437811, 999195179,
  998909474, 998580839, 998209414, 997795340, 997338760, 996839815, 996298649, 995715404, 995090223, 994423249,
  993714627, 992964500, 992173012, 991340309, 990466534, 989551833, 988596350, 987600231, 986563621, 985486667,
  984369513, 983212306, 982015191, 980778315, 979501985, 978186502, 976832169, 975439284, 974008144, 972539043,
  971032273, 969488124, 967906883, 966288837, 964634267, 962943454, 961216679, 959454216, 957656342, 955823327,
  953955443, 952052957, 950116137, 948145245, 946140545, 944102295, 942030755, 939926180, 937788824, 935618940,
  933416777, 931182585, 928916609, 926619094, 924290282, 921930415, 919539731, 917118467, 914666858, 912185139,
  909673540, 907132291, 904561620, 901961755, 899332918, 896675334, 893989223, 891274805, 888532297, 885761916,
  882963875, 880138389, 877285667, 874405920, 871499355, 868566178, 865606595, 862620808, 859609018, 856571427,
  853508233, 850419631, 847305819, 844166989, 841003334, 837815046, 834602313, 831365323, 828104264, 824819321,
  821510676, 818178513, 814823013, 811444354, 808042715, 804618273, 801171203, 797701679, 794209875, 790695961,
  787160107, 783602482, 780023254, 776422589, 772800652, 769157606, 765493614, 761808837, 758103434, 754377565,
  750631387, 746865056, 743078727, 739272554, 735446689, 731601285, 727736491, 723852456, 719949329, 716027256,
  712086384, 708126856, 704148816, 700152407, 696137770, 692105046, 688054372, 683985888, 679899730, 675796034,
  671674936, 667536569, 663381066, 659208558, 655019177, 650813052, 646590313, 642351086, 638095500, 633823678,
  629535748, 625231831, 620912052, 616576533, 612225394, 607858755, 603476737, 599079456, 594667032, 590239579,
  585797214, 581340051, 576868205, 572396359, 567924513, 563452667, 558980821, 554508975, 550037129, 545565283,
  541093437, 536621591, 532149745, 527677899, 523206053, 518734207, 514262361, 509790515, 505318669, 500846823,
  496374977, 491903131, 487431285, 482959439, 478487593, 474015747, 469543901, 465072055, 460600209, 456128363,
  451656517, 447184671, 442712825, 438240979, 433769133, 429297287, 424825441, 420353595, 415881749, 411409903,
  406938057, 402466211, 397994365, 393522519, 389050673, 384578827, 380106981, 375635135, 371163289, 366691443,
  362219597, 357747751, 353275905, 348804059, 344332213, 339860367, 335388521, 330916675, 326444829, 321972983,
  317501137, 313029290, 308557443, 304085596, 299613749, 295141902, 290670055, 286198208, 281726361, 277254514,
  272782667, 268310820, 263838973, 259367126, 254895279, 250423432, 245951585, 241479738, 237007891, 232536044,
  228064197, 223592350, 219120503, 214648656, 210176809, 205704962, 201233115, 196761268, 192289421, 187817574,
  183345727, 178873880, 174402033, 169930186, 165458339, 160986492, 156514645, 152042798, 147570951, 143099104,
  138627257, 134155410, 129683563, 125211716, 120739869, 116268022, 111796175, 107324328, 102852481, 98380634,
  93908787, 89436940, 84965093, 80493246, 76021399, 71549552, 67077705, 62605858, 58134011, 53662164,
  49190317, 44718470, 40246623, 35774776, 31302929, 26831082, 22359235, 17887388, 13415541, 8943694,
  4471847, 0]

private def u130 : List Nat :=
[0, 177442838, 354165806, 530168892, 705452082, 880015364, 1053858728, 1226982164, 1399385664, 1571069221,
  1742032829, 1912276484, 2081800183, 2250603924, 2418687707, 2586051533, 2752695404, 2918619325, 3083823301, 3248307339,
  3412071448, 3575115638, 3737439920, 3899044308, 4059928817, 4220093463, 4379538263, 4538263236, 4696268403, 4853553786,
  5010119408, 5165965294, 5321091469, 5475497961, 5629184797, 5782152008, 5934399623, 6085927675, 6236736196, 6386825219,
  6536194779, 6684844912, 6832775653, 6979987039, 7126479108, 7272251898, 7417305447, 7561639795, 7705254981, 7848151044,
  7990328024, 8131785962, 8272524897, 8412544869, 8551845917, 8690428081, 8828291400, 8965435912, 9101861655, 9237568666,
  9372556982, 9506826637, 9640377666, 9773210102, 9905323976, 10036719318, 10167396156, 10297354517, 10426594426, 10555115905,
  10682918974, 10810003651, 10936369951, 11062017886, 11186947465, 11311158694, 11434651576, 11557426109, 11679482289, 11800820107,
  11921439550, 12041340600, 12160523234, 12278987424, 12396733137, 12513760335, 12630068972, 12745658998, 12860530355, 12974682978,
  13088116795, 13200831726, 13312827682, 13424104567, 13534662274, 13644500687, 13753619680, 13862019116, 13969698846, 14076658709,
  14182898529, 14288418119, 14393217274, 14497295774, 14600653380, 14703289873, 14805205050, 14906398727, 15006870735, 15106620922,
  15205649151, 15303955306, 15401539282, 15498400988, 15594540348, 15689957300, 15784651795, 15878623798, 15971873287, 16064400252,
  16156204695, 16247286629, 16337646080, 16427283083, 16516197686, 16604389945, 16691859926, 16778607705, 16864633368, 16949937008,
  17034518727, 17118378635, 17201516849, 17283933494, 17365628702, 17446602612, 17526855368, 17606387120, 17685198024, 17763288242,
  17840657939, 17917307285, 17993236454, 18068445624, 18142934977, 18216704702, 18289755002, 18362086080, 18433698140, 18504591388,
  18574766030, 18644222272, 18712960321, 18780980381, 18848282662, 18914867372, 18980734717, 19045884900, 19110318122, 19174034581,
  19237034472, 19299317986, 19360885310, 19421736627, 19481872115, 19541291948, 19599996294, 19657985315, 19715259167, 19771818001,
  19827661962, 19882791189, 19937205813, 19990905957, 20043891734, 20096163248, 20147720595, 20198563860, 20248693116, 20298108427,
  20346809844, 20394797408, 20442071146, 20488631072, 20534477186, 20579609477, 20624027920, 20667732471, 20710723073, 20752999652,
  20794562115, 20835410355, 20875544243, 20914963635, 20953668364, 20991658244, 21028933069, 21065492609, 21101336612, 21136464803,
  21170876882, 21204572523, 21237551374, 21269813056, 21301357160, 21332183248, 21362290853, 21391679474, 21420348578, 21448297595,
  21475525919, 21502032905, 21527817868, 21552880082, 21577218776, 21600833132, 21623722285, 21645885318, 21667321261, 21688029084,
  21708007699, 21727255952, 21745772620, 21763556407, 21780605939, 21796919757, 21812496309, 21827333944, 21841430902, 21854785300,
  21867395122, 21879258198, 21890372184, 21900734526, 21910347346, 21919212812, 21927332972, 21934709713, 21941344967, 21947240630,
  21952399281, 21956822139, 21960511029, 21963467741, 21965694028, 21967191603, 21967962145, 21968007293, 21967328650, 21965927736,
  21963806078, 21960965167, 21957406456, 21953131359, 21948141253, 21942437428, 21936021186, 21928893789, 21921056462, 21912510390,
  21903256670, 21893296410, 21882630679, 21871260507, 21859186884, 21846410761, 21832933048, 21818754616, 21803876242, 21788298715,
  21772022783, 21755049154, 21737378494, 21719011427, 21699949210, 21680193616, 21659745009, 21638603825, 21616770341, 21594244789,
  21571027474, 21547118537, 21522518073, 21497226862, 21471244900, 21444572135, 21417208467, 21389153748, 21360407780, 21330970315,
  21300841187, 21270020045, 21238506485, 21206300052, 21173400373, 21139806882, 21105518958, 21070536065, 21034857466, 20998482807,
  20961411376, 20923642250, 20885174444, 20846006908, 20806138528, 20765568283, 20724294923, 20682317129, 20639633510, 20596242603,
  20552143042, 20507333210, 20461811413, 20415575874, 20368624999, 20320956980, 20272569521, 20223460656, 20173628230, 20123069819,
  20071783216, 20019765770, 19967015121, 19913528356, 19859302746, 19804335364, 19748623143, 19692162919, 19634951364, 19576984981,
  19518260154, 19458773112, 19398519927, 19337496516, 19275698581, 19213121824, 19149761556, 19085612879, 19020670675, 18954929589,
  18888384014, 18821028081, 18752855630, 18683860199, 18614034997, 18543372966, 18471866550, 18399507774, 18326288211, 18252198932,
  18177230456, 18101372695, 18024614881, 17946945516, 17868352182, 17788821472, 17708338836, 17626888378, 17544452611, 17461012094,
  17376544982, 17291026366, 17204426548, 17117351082, 17029807890, 16941783593, 16853259207, 16764242673, 16674731110, 16584815214,
  16494320684, 16403327807, 16311833570, 16219834921, 16127328764, 16034311962, 15940781332, 15846733649, 15752159737, 15657062184,
  15561437621, 15465282632, 15368593749, 15271367453, 15173593981, 15075275906, 14976409546, 14876991177, 14777016989, 14676476661,
  14575372752, 14473701298, 14371458244, 14268639481, 14165240833, 14061258058, 13956686839, 13851515862, 13745747601, 13639377517,
  13532400991, 13424813323, 13316609732, 13207873124, 13098671877, 12988824653, 12878341064, 12767200831, 12655398453, 12542943718,
  12429815538, 12316008120, 12201610580, 12086521726, 11970735377, 11854245257, 11737044928, 11619127835, 11500487300, 11381133622,
  11261042637, 11140207224, 11018620067, 10896291721, 10773196505, 10649326630, 10524692804, 10399268089, 10273101678, 10146146711,
  10018374934, 9889777341, 9760344654, 9630067377, 9498956620, 9366981472, 9234131651, 9100396617, 8965765489, 8830249579,
  8693814873, 8556449514, 8418141314, 8278912015, 8138732467, 7997537287, 7855367023, 7712195203, 7567984712, 7422761409,
  7276465134, 7129131311, 6980685545, 6831149036, 6680492994, 6528696595, 6375743929, 6221610723, 6066271500, 5909707362,
  5751894675, 5592808940, 5432426432, 5270714840, 5107670128, 4943236965, 4777383522, 4610076241, 4441279387, 4270954767,
  4099062600, 3925559331, 3750399535, 3573533873, 3394920899, 3214488749, 3032175625, 2847914498, 2661631846, 2473246980,
  2282671474, 2089806768, 1894547301, 1696761978, 1496309834, 1293028767, 1086729191, 877188585, 664135289, 447237525,
  226074826, 0]

private def c171_out : List Nat :=
[0, 149466959, 298326393, 446578265, 594222544, 741259206, 887688232, 1033509611, 1178723337, 1323329412,
  1467327841, 1610718635, 1753501810, 1895677389, 2037245397, 2178205866, 2318558832, 2458304334, 2597442418, 2735973132,
  2873896530, 3011212668, 3147921608, 3284023413, 3419518153, 3554405899, 3688686727, 3822360714, 3955427941, 4087888495,
  4219742463, 4350989934, 4481631000, 4611665756, 4741094298, 4869916725, 4998133138, 5125743639, 5252748332, 5379147323,
  5504940720, 5630128630, 5754711163, 5878688430, 6002060543, 6124827613, 6246989753, 6368547077, 6489499698, 6609847729,
  6729591284, 6848730476, 6967265419, 7085196226, 7202523009, 7319245880, 7435364950, 7550880329, 7665792125, 7780100446,
  7893805398, 8006907086, 8119405613, 8231301083, 8342593604, 8453283280, 8563370214, 8672854505, 8781736250, 8890015542,
  8997692471, 9104767123, 9211239584, 9317109935, 9422378254, 9527044613, 9631109081, 9734571721, 9837432592, 9939691748,
  10041349238, 10142405105, 10242859387, 10342712116, 10441963319, 10540613016, 10638661221, 10736107942, 10832953181, 10929196935,
  11024839193, 11119879937, 11214319140, 11308156767, 11401392777, 11494027119, 11586059734, 11677490554, 11768319501, 11858546488,
  11948171420, 12037194190, 12125614681, 12213432766, 12300648309, 12387261161, 12473271161, 12558678136, 12643481902, 12727682262,
  12811279004, 12894271906, 12976660729, 13058445222, 13139625117, 13220200133, 13300169972, 13379534321, 13458292849, 13536445207,
  13613991030, 13690929933, 13767261512, 13842985343, 13918100983, 13992607967, 14066505807, 14139793991, 14212471985, 14284539229,
  14355995136, 14426839091, 14497070453, 14566688548, 14635692674, 14704082093, 14771856034, 14839013688, 14905554209, 14971476709,
  15036780256, 15101463872, 15165526531, 15228967151, 15291784594, 15353977660, 15415545080, 15476485510, 15536797524, 15596479600,
  15655530111, 15713947298, 15771732607, 15828887465, 15885413281, 15941311806, 15996584939, 16051234017, 16105260357, 16158665234,
  16211449930, 16263615708, 16315163812, 16366095469, 16416411860, 16466114176, 16515203588, 16563681248, 16611548291, 16658805806,
  16705454837, 16751496464, 16796931801, 16841761836, 16885987511, 16929609859, 16972629866, 17015048529, 17056866964, 17098086072,
  17138706707, 17178729732, 17218156050, 17256986486, 17295221846, 17332862917, 17369910468, 17406365247, 17442228013, 17477499507,
  17512180418, 17546271418, 17579773189, 17612686392, 17645011733, 17676749834, 17707901202, 17738466389, 17768445926, 17797840870,
  17826651255, 17854877583, 17882520335, 17909579973, 17936056936, 17961951643, 17987264492, 18011995860, 18036146068, 18059715450,
  18082704319, 18105112965, 18126941657, 18148190641, 18168860106, 18188950253, 18208461261, 18227393286, 18245746462, 18263520860,
  18280716567, 18297333645, 18313372133, 18328832046, 18343713373, 18358016079, 18371740104, 18384885322, 18397451623, 18409438870,
  18420846900, 18431675523, 18441924523, 18451594170, 18460685132, 18469197012, 18477129473, 18484482060, 18491254289, 18497445736,
  18503055855, 18508084071, 18512530333, 18516393999, 18519674393, 18522370807, 18524482499, 18526008695, 18526948584, 18527301421,
  18527066323, 18526242372, 18524828612, 18522824154, 18520227964, 18517038968, 18513256162, 18508878390, 18503904789, 18498334228,
  18492165418, 18485397024, 18478027664, 18470055909, 18461480404, 18452299620, 18442511977, 18432115843, 18421109531, 18409491431,
  18397259742, 18384412605, 18370948101, 18356864448, 18342159705, 18326831559, 18310877949, 18294296669, 18277085310, 18259241628,
  18240763040, 18221647185, 18201891281, 18181492686, 18160448605, 18138756137, 18116412305, 18093414007, 18069758011, 18045440992,
  18020459506, 17994809986, 17968488747, 17941491936, 17913815698, 17885455878, 17856408158, 17826668049, 17796230879, 17765091779,
  17733245675, 17700687268, 17667411024, 17633411151, 17598681649, 17563216132, 17527007888, 17490049853, 17452334571, 17413854158,
  17374600256, 17334563979, 17293735872, 17252105767, 17209662727, 17166394927, 17122289496, 17077332329, 17031507802, 16984798421,
  16937184294, 16888641483, 16839712603, 16790395922, 16740689700, 16690653776, 16640315395, 16589580137, 16538446199, 16486907492,
  16434966442, 16382621189, 16329869852, 16276710532, 16223136920, 16169151468, 16114752216, 16059937181, 16004704362, 15949047214,
  15892959106, 15836447082, 15779518268, 15722152052, 15664341576, 15606103388, 15547430595, 15488325737, 15428810504, 15368849120,
  15308434441, 15247568958, 15186260100, 15124495661, 15062273211, 14999590281, 14936444394, 14872833031, 14808758745, 14744218988,
  14679206006, 14613717143, 14547754987, 14481316849, 14414410650, 14347023007, 14279134934, 14210754369, 14141878429, 14072597806,
  14002738197, 13932379885, 13861519856, 13790155053, 13718282379, 13645898692, 13573000807, 13499585495, 13425643577, 13351177637,
  13276184304, 13200660157, 13124601726, 13048005487, 12970861675, 12893172858, 12814935351, 12736145425, 12656799268, 12576886553,
  12496409836, 12415365148, 12333748430, 12251555569, 12168782385, 12085424631, 12001477986, 11916931130, 11831786532, 11746039649,
  11659685857, 11572720451, 11485138645, 11397023339, 11308442906, 11219216001, 11129352231, 11038831312, 10947647737, 10855811287,
  10763300868, 10670110680, 10576329833, 10481857128, 10386686377, 10290811297, 10194225443, 10096922252, 9998895038, 9900154092,
  9800675242, 9700451359, 9599475118, 9497757065, 9395271510, 9292010655, 9187985197, 9083168189, 8977608814, 8871260201,
  8764094085, 8656101448, 8547273001, 8437599236, 8327091250, 8215718118, 8103469546, 7990334980, 7876303524, 7761386475,
  7645549803, 7528781636, 7411069769, 7292435926, 7172850938, 7052249404, 6930671852, 6808091788, 6684472077, 6559838554,
  6434131036, 6307384922, 6179525790, 6050574814, 5920503173, 5789290014, 5656919395, 5523367008, 5388607340, 5252621455,
  5115385678, 4976875466, 4837067049, 4695928066, 4553454428, 4409590747, 4264305133, 4117563962, 3969331428, 3819569259,
  3668237590, 3515292773, 3360689280, 3204377659, 3046316338, 2886433314, 2724666629, 2560949077, 2395206930, 2227359264,
  2057317376, 1884982381, 1710248327, 1532983643, 1353046766, 1170274826, 984477215, 795429979, 602859310, 406429847,
  205713962, 0]

private def c172_m0 : List Nat :=
[0, 146717693, 292841141, 438370368, 583305402, 727646275, 871393026, 1014545699, 1157104342, 1299069006,
  1440439748, 1581216629, 1721399712, 1860989066, 1999984763, 2138386878, 2276195490, 2413410681, 2550032536, 2686061144,
  2821496596, 2956338986, 3090588412, 3224244973, 3357308772, 3489779913, 3621658502, 3752944650, 3883638468, 4013740069,
  4143249566, 4272167076, 4400492715, 4528226603, 4655368859, 4781919605, 4907878962, 5033247053, 5158024001, 5282209931,
  5405804967, 5528809234, 5651222857, 5773045961, 5894278670, 6014921110, 6134973405, 6254435679, 6373308055, 6491590656,
  6609283603, 6726387018, 6842901020, 6958825728, 7074161258, 7188907727, 7303065248, 7416633933, 7529613892, 7642005233,
  7753808062, 7865022486, 7975648614, 8085686552, 8195136403, 8303998268, 8412272242, 8519958418, 8627056885, 8733567728,
  8839491030, 8944826871, 9049575324, 9153736460, 9257310343, 9360297032, 9462696582, 9564509042, 9665734455, 9766372860,
  9866424288, 9965888765, 10064766311, 10163056939, 10260760656, 10357877462, 10454407351, 10550350312, 10645706325, 10740475362,
  10834657388, 10928252358, 11021260221, 11113680916, 11205514373, 11296760514, 11387419250, 11477490483, 11566974106, 11655870000,
  11744178037, 11831898079, 11919029976, 12005573566, 12091528676, 12176895121, 12261672703, 12345861212, 12429460423, 12512470099,
  12594889989, 12676719826, 12757959330, 12838608205, 12918666139, 12998132804, 13077007855, 13155290929, 13232981646, 13310079606,
  13386584390, 13462495560, 13537812658, 13612535203, 13686662693, 13760194602, 13833130380, 13905469452, 13977211216, 14048355044,
  14118900278, 14188846232, 14258192187, 14326937392, 14395081061, 14462622372, 14529560464, 14595894436, 14661623342, 14726746192,
  14791261946, 14855169510, 14918467735, 14981155408, 15043231250, 15104693907, 15165541942, 15225773825, 15285387921, 15344382464,
  15402758822, 15460518344, 15517662362, 15574192190, 15630109482, 15685416040, 15740113108, 15794201911, 15847683633, 15900559464,
  15952830576, 16004498125, 16055563247, 16106027036, 16155890594, 16205155005, 16253821335, 16301890632, 16349363901, 16396242100,
  16442526226, 16488217308, 16533316252, 16577823917, 16621741255, 16665069170, 16707808578, 16749960514, 16791525800, 16832505211,
  16872899533, 16912709589, 16951936128, 16990579879, 17028641554, 17066121845, 17103021425, 17139340980, 17175081176, 17210242629,
  17244825938, 17278831712, 17312260542, 17345113061, 17377389820, 17409091258, 17440217856, 17470770075, 17500748903, 17530154307,
  17558986721, 17587246560, 17614934218, 17642050069, 17668594466, 17694567742, 17719970210, 17744802126, 17769063761, 17792755364,
  17815877163, 17838429365, 17860412155, 17881825659, 17902670019, 17922945354, 17942651760, 17961789311, 17980358020, 17998357916,
  18015789003, 18032651263, 18048944653, 18064669106, 18079824532, 18094410815, 18108427775, 18121875246, 18134753038, 18147060934,
  18158798691, 18169966041, 18180563198, 18190590773, 18200048320, 18208935449, 18217251656, 18224996408, 18232169232, 18238769534,
  18244796691, 18250250600, 18255130573, 18259435888, 18263165790, 18266319493, 18268896176, 18270894985, 18272315130, 18273155685,
  18273415688, 18273094140, 18272190109, 18270702520, 18268630258, 18265972277, 18262727380, 18258894664, 18254472957, 18249460931,
  18243857212, 18237660381, 18230868972, 18223481592, 18215496676, 18206912608, 18197727720, 18187940291, 18177548675, 18166551038,
  18154945488, 18142730073, 18129902978, 18116462230, 18102405486, 18087730653, 18072435496, 18056517577, 18039974623, 18022804023,
  18005003388, 17986569910, 17967500920, 17947793598, 17927445018, 17906452180, 17884811958, 17862521096, 17839576249, 17815973952,
  17791710617, 17766782541, 17741185852, 17714916678, 17687970847, 17660344026, 17632031711, 17603029218, 17573331666, 17542933970,
  17511830823, 17480016683, 17447485752, 17414232025, 17380249114, 17345530306, 17310068537, 17273856356, 17236885884, 17199148773,
  17160636148, 17121338570, 17081245890, 17040347194, 16998630686, 16956083529, 16912691659, 16868439503, 16823309627, 16777282213,
  16730333421, 16683000264, 16635281038, 16587174011, 16538677443, 16489851173, 16440722447, 16391196843, 16341272559, 16290943507,
  16240212111, 16189076512, 16137534829, 16085585163, 16033221205, 15980445407, 15927255809, 15873650428, 15819627263, 15765179769,
  15710301316, 15654998946, 15599279786, 15543123225, 15486522404, 15429493870, 15372030732, 15314135528, 15255829949, 15197078219,
  15137873194, 15078217366, 15018118162, 14957563377, 14896550581, 14835077306, 14773141074, 14710739365, 14647874733, 14584544630,
  14520741302, 14456462093, 14391709591, 14326481107, 14260784562, 14194606573, 14127928154, 14060757243, 13993090957, 13925019988,
  13856370033, 13787221376, 13717571001, 13647415853, 13576752833, 13505578800, 13433890569, 13361684911, 13288952647, 13215696362,
  13141912684, 13067598192, 12992749415, 12917362831, 12841428673, 12764949510, 12687921658, 12610341386, 12532204883, 12453501822,
  12374234759, 12294399726, 12213992662, 12133009455, 12051445926, 11969297826, 11886560835, 11803223633, 11719288690, 11634751462,
  11549607325, 11463851574, 11377479422, 11290573770, 11203202991, 11115185740, 11026531625, 10937220360, 10847246439, 10756619643,
  10665318878, 10573338344, 10480767151, 10387504100, 10293543003, 10198877577, 10103501377, 10007407840, 9910590280, 9813058988,
  9714789793, 9615775564, 9516008977, 9415500578, 9314224678, 9212173477, 9109357673, 9005750319, 8901400598, 8796261640,
  8690305178, 8583522195, 8475903402, 8367439291, 8258140959, 8147977482, 8036938565, 7925013653, 7812191851, 7698484456,
  7583857438, 7468298925, 7351796712, 7234372523, 7115997189, 6996605309, 6876237411, 6754867002, 6632456945, 6509033077,
  6384535213, 6258998753, 6132349276, 6004607954, 5875745968, 5745742463, 5614581498, 5482238765, 5348688751, 5213912520,
  5077886397, 4940585839, 4801987076, 4662057747, 4520793763, 4378139736, 4234063777, 4088532260, 3941509381, 3792956866,
  3642834851, 3491099688, 3337705849, 3182603883, 3025752217, 2867078847, 2706521817, 2544013919, 2379481427, 2212843415,
  2044011182, 1872885841, 1699361441, 1523306411, 1344579188, 1163016902, 978428945, 790591363, 599230348, 404010539,
  204504308, 0]

private def c172_out : List Nat :=
[0, 146717237, 292840232, 438369008, 583303592, 727644018, 871390325, 1014542556, 1157100759, 1299064986,
  1440435293, 1581211741, 1721394394, 1860983320, 1999978592, 2138380284, 2276188475, 2413403247, 2550024686, 2686052880,
  2821487921, 2956329902, 3090578921, 3224235078, 3357298476, 3489769218, 3621647410, 3752933164, 3883626591, 4013727803,
  4143236914, 4272154040, 4400479298, 4528212807, 4655354687, 4781905059, 4907864045, 5033231767, 5158008349, 5282193915,
  5405788590, 5528792498, 5651205765, 5773028515, 5894260873, 6014902964, 6134954913, 6254416843, 6373288878, 6491571140,
  6609263752, 6726366834, 6842880505, 6958804884, 7074140089, 7188886235, 7303043435, 7416611802, 7529591445, 7641982473,
  7753784992, 7864999108, 7975624931, 8085662566, 8195112118, 8303973685, 8412247364, 8519933248, 8627031426, 8733541982,
  8839465000, 8944800559, 9049548733, 9153709592, 9257283201, 9360269619, 9462668900, 9564481094, 9665706244, 9766344388,
  9866395557, 9965859778, 10064737070, 10163027447, 10260730916, 10357847476, 10454377122, 10550319842, 10645675617, 10740444419,
  10834626212, 10928220952, 11021228587, 11113649057, 11205482292, 11296728213, 11387386731, 11477457749, 11566941159, 11655836844,
  11744144674, 11831864511, 11918996206, 12005539597, 12091494510, 12176860761, 12261638151, 12345826470, 12429425494, 12512434986,
  12594854694, 12676684352, 12757923680, 12838572381, 12918630144, 12998096640, 13076971524, 13155254434, 13232944989, 13310042790,
  13386547418, 13462458434, 13537775380, 13612497776, 13686625119, 13760156884, 13833092520, 13905431453, 13977173080, 14048316774,
  14118861876, 14188807700, 14258153528, 14326898608, 14395042155, 14462583346, 14529521321, 14595855178, 14661583972, 14726706712,
  14791222358, 14855129817, 14918427939, 14981115512, 15043191256, 15104653817, 15165501759, 15225733552, 15285347559, 15344342016,
  15402718291, 15460477732, 15517621671, 15574151422, 15630068639, 15685375125, 15740072123, 15794160859, 15847642516, 15900518284,
  15952789336, 16004456826, 16055521892, 16105985627, 16155849134, 16205113496, 16253779779, 16301849031, 16349322256, 16396200415,
  16442484502, 16488175548, 16533274457, 16577782090, 16621699397, 16665027284, 16707766666, 16749918578, 16791483842, 16832463233,
  16872857537, 16912667577, 16951894102, 16990537841, 17028599505, 17066079787, 17102979361, 17139298911, 17175039104, 17210200556,
  17244783866, 17278789643, 17312218478, 17345071004, 17377347772, 17409049220, 17440175830, 17470728063, 17500706907, 17530112328,
  17558944761, 17587204621, 17614892302, 17642008177, 17668552600, 17694525904, 17719928401, 17744760348, 17769022016, 17792713654,
  17815835490, 17838387730, 17860370559, 17881784105, 17902628508, 17922903887, 17942610339, 17961747938, 17980316697, 17998316644,
  18015747784, 18032610098, 18048903543, 18064628054, 18079783539, 18094369882, 18108386903, 18121834437, 18134712293, 18147020255,
  18158758080, 18169925499, 18180522727, 18190550375, 18200007995, 18208895199, 18217211483, 18224956313, 18232129216, 18238729599,
  18244756838, 18250210831, 18255090889, 18259396290, 18263126280, 18266280072, 18268856846, 18270855747, 18272275985, 18273116634,
  18273376733, 18273055282, 18272151350, 18270663861, 18268591700, 18265933821, 18262689028, 18258856416, 18254434815, 18249422896,
  18243819286, 18237622565, 18230831267, 18223443999, 18215459196, 18206875242, 18197690470, 18187903158, 18177511660, 18166514143,
  18154908714, 18142693421, 18129866450, 18116425826, 18102369208, 18087694502, 18072399473, 18056481683, 18039938859, 18022768390,
  18004967887, 17986534542, 17967465687, 17947758501, 17927410058, 17906417357, 17884777273, 17862486551, 17839541845, 17815939690,
  17791676498, 17766748566, 17741152022, 17714882994, 17687937310, 17660310637, 17631998471, 17602996128, 17573298727, 17542901184,
  17511798190, 17479984204, 17447453428, 17414199858, 17380217104, 17345498454, 17310036844, 17273824823, 17236854512, 17199117563,
  17160605101, 17121307687, 17081215172, 17040316642, 16998600300, 16956053310, 16912661609, 16868409622, 16823279916, 16777252673,
  16730304053, 16682971068, 16635252014, 16587145159, 16538648763, 16489822665, 16440694110, 16391168678, 16341244566, 16290915685,
  16240184461, 16189049034, 16137507523, 16085558028, 16033194242, 15980418616, 15927229190, 15873623981, 15819600988, 15765153666,
  15710275384, 15654973186, 15599254198, 15543097808, 15486497158, 15429468796, 15372005829, 15314110797, 15255805390, 15197053832,
  15137848979, 15078193322, 15018094290, 14957539677, 14896527053, 14835053949, 14773117888, 14710716351, 14647851891, 14584521960,
  14520718804, 14456439767, 14391687437, 14326459125, 14260762752, 14194584935, 14127906688, 14060735949, 13993069835, 13924999038,
  13856349255, 13787200769, 13717550566, 13647395589, 13576732741, 13505558880, 13433870821, 13361665334, 13288933242, 13215677128,
  13141893621, 13067579300, 12992730695, 12917344282, 12841410296, 12764931305, 12687903624, 12610323524, 12532187193, 12453484304,
  12374217413, 12294382551, 12213975659, 12132992624, 12051429266, 11969281338, 11886544519, 11803207489, 11719272717, 11634735660,
  11549591694, 11463836114, 11377464134, 11290558654, 11203188047, 11115170968, 11026517024, 10937205931, 10847232182, 10756605558,
  10665304965, 10573324603, 10480753582, 10387490703, 10293529778, 10198864524, 10103488496, 10007395131, 9910577743, 9813046623,
  9714777599, 9615763542, 9515997127, 9415488900, 9314213171, 9212162141, 9109346509, 9005739327, 8901389778, 8796250991,
  8690294701, 8583511890, 8475893269, 8367429330, 8258131170, 8147967864, 8036929118, 7925004378, 7812182748, 7698475525,
  7583848679, 7468290338, 7351788297, 7234364280, 7115989118, 6996597410, 6876229684, 6754859446, 6632449561, 6509025864,
  6384528172, 6258991884, 6132342578, 6004601428, 5875739613, 5745736280, 5614575487, 5482232926, 5348683084, 5213907025,
  5077881074, 4940580688, 4801982097, 4662052940, 4520789128, 4378135273, 4234059485, 4088528140, 3941505432, 3792953089,
  3642831246, 3491096255, 3337702588, 3182600793, 3025749298, 2867076100, 2706519241, 2544011514, 2379479193, 2212841352,
  2044009290, 1872884121, 1699359893, 1523305035, 1344577984, 1163015870, 978428085, 790590675, 599229832, 404010195,
  204504136, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 491 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 361 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 90619533 91322010 1000000 tailC_130_1024 361 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 226217555073 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    226217555073 * 702477 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 491, (runPrimalTours 491 130 1024 80 (gsInitList180 491)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 491) (b := 130) (epsP := 1024) (s_sub_b := 361) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 90619533) (bp := 91322010) (p := 702477) (q := 1000000)
    (D := 1000000000) (A := 226217555073) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 491 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 320) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 491 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 319) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 491 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 319) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 491 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 491 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 491 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 491 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 491 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 491 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 491 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 491 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 146717234 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 491 W14_D_FIN W14_EPS_172 (runCone 491 w14OuterCone c172_out) = 146717234 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 146717234 D24 (792431 * 792431) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 491 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 491 491 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 491 491 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 491, (gsSchedUQ24_180 491 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 491 w14OuterStages = (runPrimalTours 491 172 W14_EPS_172 22 (runPrimalTours 491 171 W14_EPS_172 5 (runPrimalTours 491 130 W14_EPS_PRE 80 (gsInitList180 491)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 491 w14OuterStages = (runPrimalTours 491 172 44000 22 (runPrimalTours 491 171 44000 5 (runPrimalTours 491 130 1024 80 (gsInitList180 491)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 491, (runPrimalTours 491 171 44000 5 (runPrimalTours 491 130 1024 80 (gsInitList180 491))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 491 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 491) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 491) (le_refl 491)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 491) (le_refl 491)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 146717234 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 491 W14_D_FIN W14_EPS_172
            (runCone 491 w14OuterCone (gsSchedUQ24_180 491 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 491 W14_D_FIN W14_EPS_172 (runCone 491 w14OuterCone c172_out) := hmono_n
      _ = 146717234 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((146717234 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((792431 * 792431 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
