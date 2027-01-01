import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 443` Hermite Multiplier (`gamma = 521363 / 10000 = 52.136300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `132668917` (`gamma_exact = 52.135278 <= 52.136300`).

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
def W14_GAMMA_NUM : Nat := 521363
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
[0, 1116442496, 2227833216, 3334172160, 4435459328, 5531694720, 6622878336, 7709010176, 8790090240, 9866118528,
  10937095040, 12003019776, 13063892736, 14119713920, 15170483328, 16216200960, 17256866816, 18292480896, 19323043200, 20348553728,
  21369012480, 22384419456, 23394774656, 24400078080, 25400329728, 26395529600, 27385677696, 28370774016, 29350818560, 30325811328,
  31295752320, 32260641536, 33220478976, 34175264640, 35124998528, 36069680640, 37009310976, 37943889536, 38873416320, 39797891328,
  40717314560, 41631686016, 42541005696, 43445273600, 44344489728, 45238654080, 46127766656, 47011827456, 47890836480, 48764793728,
  49633699200, 50497552896, 51356354816, 52210104960, 53058803328, 53902449920, 54741044736, 55574587776, 56403079040, 57226518528,
  58044906240, 58858242176, 59666526336, 60469758720, 61267939328, 62061068160, 62849145216, 63632170496, 64410144000, 65183065728,
  65950935680, 66713753856, 67471520256, 68224234880, 68971897728, 69714508800, 70452068096, 71184575616, 71912031360, 72634435328,
  73351787520, 74064087936, 74771336576, 75473533440, 76170678528, 76862771840, 77549813376, 78231803136, 78908741120, 79580627328,
  80247461760, 80909244416, 81565975296, 82217654400, 82864281728, 83505857280, 84142381056, 84773853056, 85400273280, 86021641728,
  86637958400, 87249223296, 87855436416, 88456597760, 89052707328, 89643765120, 90229771136, 90810725376, 91386627840, 91957478528,
  92523277440, 93084024576, 93639719936, 94190363520, 94735955328, 95276495360, 95811983616, 96342420096, 96867804800, 97388137728,
  97903418880, 98413648256, 98918825856, 99418951680, 99914025728, 100404048000, 100889018496, 101368937216, 101843804160, 102313619328,
  102778382720, 103238094336, 103692754176, 104142362240, 104586918528, 105026423040, 105460875776, 105890276736, 106314625920, 106733923328,
  107148168960, 107557362816, 107961504896, 108360595200, 108754633728, 109143620480, 109527555456, 109906438656, 110280270080, 110649049728,
  111012777600, 111371453696, 111725078016, 112073650560, 112417171328, 112755640320, 113089057536, 113417422976, 113740736640, 114058998528,
  114372208640, 114680366976, 114983473536, 115281528320, 115574531328, 115862482560, 116145382016, 116423229696, 116696025600, 116963769728,
  117226462080, 117484102656, 117736691456, 117984228480, 118226713728, 118464147200, 118696528896, 118923858816, 119146136960, 119363363328,
  119575537920, 119782660736, 119984731776, 120181751040, 120373718528, 120560634240, 120742498176, 120919310336, 121091070720, 121257779328,
  121419436160, 121576041216, 121727594496, 121874096000, 122015545728, 122151943680, 122283289856, 122409584256, 122530826880, 122647017728,
  122758156800, 122864244096, 122965279616, 123061263360, 123152195328, 123238075520, 123318903936, 123394680576, 123465405440, 123531078528,
  123591699840, 123647269376, 123697787136, 123743253120, 123783667328, 123819029760, 123849340416, 123874599296, 123894806400, 123909961728,
  123920065280, 123925117056, 123925117056, 123920065280, 123909961728, 123894806400, 123874599296, 123849340416, 123819029760, 123783667328,
  123743253120, 123697787136, 123647269376, 123591699840, 123531078528, 123465405440, 123394680576, 123318903936, 123238075520, 123152195328,
  123061263360, 122965279616, 122864244096, 122758156800, 122647017728, 122530826880, 122409584256, 122283289856, 122151943680, 122015545728,
  121874096000, 121727594496, 121576041216, 121419436160, 121257779328, 121091070720, 120919310336, 120742498176, 120560634240, 120373718528,
  120181751040, 119984731776, 119782660736, 119575537920, 119363363328, 119146136960, 118923858816, 118696528896, 118464147200, 118226713728,
  117984228480, 117736691456, 117484102656, 117226462080, 116963769728, 116696025600, 116423229696, 116145382016, 115862482560, 115574531328,
  115281528320, 114983473536, 114680366976, 114372208640, 114058998528, 113740736640, 113417422976, 113089057536, 112755640320, 112417171328,
  112073650560, 111725078016, 111371453696, 111012777600, 110649049728, 110280270080, 109906438656, 109527555456, 109143620480, 108754633728,
  108360595200, 107961504896, 107557362816, 107148168960, 106733923328, 106314625920, 105890276736, 105460875776, 105026423040, 104586918528,
  104142362240, 103692754176, 103238094336, 102778382720, 102313619328, 101843804160, 101368937216, 100889018496, 100404048000, 99914025728,
  99418951680, 98918825856, 98413648256, 97903418880, 97388137728, 96867804800, 96342420096, 95811983616, 95276495360, 94735955328,
  94190363520, 93639719936, 93084024576, 92523277440, 91957478528, 91386627840, 90810725376, 90229771136, 89643765120, 89052707328,
  88456597760, 87855436416, 87249223296, 86637958400, 86021641728, 85400273280, 84773853056, 84142381056, 83505857280, 82864281728,
  82217654400, 81565975296, 80909244416, 80247461760, 79580627328, 78908741120, 78231803136, 77549813376, 76862771840, 76170678528,
  75473533440, 74771336576, 74064087936, 73351787520, 72634435328, 71912031360, 71184575616, 70452068096, 69714508800, 68971897728,
  68224234880, 67471520256, 66713753856, 65950935680, 65183065728, 64410144000, 63632170496, 62849145216, 62061068160, 61267939328,
  60469758720, 59666526336, 58858242176, 58044906240, 57226518528, 56403079040, 55574587776, 54741044736, 53902449920, 53058803328,
  52210104960, 51356354816, 50497552896, 49633699200, 48764793728, 47890836480, 47011827456, 46127766656, 45238654080, 44344489728,
  43445273600, 42541005696, 41631686016, 40717314560, 39797891328, 38873416320, 37943889536, 37009310976, 36069680640, 35124998528,
  34175264640, 33220478976, 32260641536, 31295752320, 30325811328, 29350818560, 28370774016, 27385677696, 26395529600, 25400329728,
  24400078080, 23394774656, 22384419456, 21369012480, 20348553728, 19323043200, 18292480896, 17256866816, 16216200960, 15170483328,
  14119713920, 13063892736, 12003019776, 10937095040, 9866118528, 8790090240, 7709010176, 6622878336, 5531694720, 4435459328,
  3334172160, 2227833216, 1116442496, 0]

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
[0, 160289415, 319859748, 478711038, 636843325, 794256649, 950951049, 1106926565, 1262183236, 1416721100,
  1570540195, 1723640559, 1876022227, 2027685235, 2178629616, 2328855404, 2478362630, 2627151324, 2775221515, 2922573229,
  3069206490, 3215121321, 3360317742, 3504795771, 3648555423, 3791596710, 3933919641, 4075524222, 4216410456, 4356578342,
  4496027874, 4634759044, 4772771839, 4910066241, 5046642227, 5182499769, 5317638834, 5452059384, 5585761374, 5718744752,
  5851009461, 5982555436, 6113382605, 6243490888, 6372880196, 6501550433, 6629501492, 6756733257, 6883245603, 7009038391,
  7134111473, 7258464688, 7382097861, 7505010803, 7627203310, 7748675162, 7869426120, 7989455965, 8108764494, 8227351523,
  8345216883, 8462360422, 8578782003, 8694481511, 8809458839, 8923713897, 9037246609, 9150056913, 9262144760, 9373510115,
  9484152956, 9594073273, 9703271068, 9811746354, 9919499157, 10026529513, 10132837468, 10238423079, 10343286412, 10447427544,
  10550846559, 10653543551, 10755518622, 10856771882, 10957303448, 11057113446, 11156202006, 11254569268, 11352215376, 11449140480,
  11545344736, 11640828306, 11735591355, 11829634053, 11922956574, 12015559096, 12107441801, 12198604879, 12289048531, 12378772961,
  12467778373, 12556064973, 12643632967, 12730482562, 12816613963, 12902027375, 12986723008, 13070701070, 13153961767, 13236505302,
  13318331877, 13399441689, 13479834932, 13559511798, 13638472474, 13716717143, 13794245984, 13871059169, 13947156867, 14022539240,
  14097206445, 14171158631, 14244395944, 14316918523, 14388726499, 14459819995, 14530199124, 14599863990, 14668814689, 14737051306,
  14804573915, 14871382578, 14937477347, 15002858263, 15067525353, 15131478631, 15194718097, 15257243740, 15319055535, 15380153438,
  15440537392, 15500207323, 15559163138, 15617404730, 15674931970, 15731744714, 15787842795, 15843226027, 15897894204, 15951847096,
  16005084451, 16057605994, 16109411425, 16160500418, 16210872621, 16260527655, 16309465111, 16357684551, 16405185508, 16451967481,
  16498029937, 16543372306, 16587993982, 16631894320, 16675072636, 16717528202, 16759260248, 16800267956, 16840550461, 16880106846,
  16918936141, 16957037316, 16994409283, 17031050888, 17066960908, 17102138047, 17136580931, 17170288101, 17203258005, 17235488992,
  17266979302, 17297727052, 17327730226, 17356986654, 17385493993, 17413249687, 17440255859, 17466514677, 17492028189, 17516798282,
  17540826888, 17564115903, 17586667906, 17608484116, 17629566358, 17649916422, 17669536061, 17688426989, 17706590883, 17724029383,
  17740744092, 17756736530, 17772008225, 17786560666, 17800395307, 17813513562, 17825916808, 17837606335, 17848583445, 17858849400,
  17868405425, 17877252705, 17885392337, 17892825429, 17899553050, 17905576230, 17910895959, 17915513188, 17919428828, 17922643748,
  17925158726, 17926974551, 17928091971, 17928511694, 17928234386, 17927260671, 17925591806, 17923229564, 17920174309, 17916426477,
  17911986345, 17906854145, 17901030182, 17894514597, 17887307485, 17879409626, 17870821016, 17861541603, 17851571287, 17840909920,
  17829557304, 17817513191, 17804777415, 17791349625, 17777229418, 17762416337, 17746910010, 17730709871, 17713815299, 17696225758,
  17677940511, 17658959204, 17639281125, 17618905351, 17597830897, 17576056713, 17553581685, 17530404792, 17506524785, 17481940343,
  17456650076, 17430652521, 17403946312, 17376529833, 17348401388, 17319559201, 17290001678, 17259727011, 17228732904, 17197017391,
  17164578317, 17131413258, 17097520007, 17062895913, 17027538616, 16991445203, 16954612946, 16917038916, 16878720047, 16839653175,
  16799834972, 16759261941, 16717930466, 16675836777, 16632976944, 16589346885, 16544942302, 16499758897, 16453791982, 16407036657,
  16359487805, 16311140071, 16261987848, 16212025267, 16161246168, 16109644089, 16057212239, 16003943560, 15949830496, 15894865072,
  15839038861, 15782342934, 15724767810, 15666303401, 15606938939, 15546662926, 15485462944, 15423325586, 15360236302, 15296179196,
  15231136781, 15165089616, 15098015857, 15029890593, 14960684127, 14891002013, 14820852173, 14750221228, 14679090194, 14607467012,
  14535348801, 14462826257, 14389725079, 14316125554, 14242024669, 14167419372, 14092306567, 14016683117, 13940545839, 13863891508,
  13786710948, 13709006747, 13630775537, 13552013900, 13472718369, 13392885425, 13312505305, 13231580582, 13150107575, 13068082558,
  12985501723, 12902354747, 12818644190, 12734366088, 12649516386, 12564090975, 12478085680, 12391496257, 12304318390, 12216540766,
  12128165857, 12039189125, 11949605951, 11859411635, 11768601396, 11677258140, 11585450245, 11492996373, 11399906136, 11306159255,
  11211750229, 11116688846, 11020954018, 10924539952, 10827535764, 10729840262, 10631447265, 10532350497, 10432543520, 10332019779,
  10230772597, 10128812271, 10026114638, 9922672577, 9818478772, 9713543778, 9607841914, 9501365391, 9394124917, 9286093554,
  9177320495, 9067758881, 8957380456, 8846176215, 8734136880, 8621252955, 8507535550, 8392953754, 8277497285, 8161155603,
  8043917827, 7925795269, 7806753915, 7686781908, 7565867060, 7444031113, 7321244917, 7197443089, 7072666177, 6946887709,
  6820070570, 6692240619, 6563337696, 6433397225, 6302344811, 6170201655, 6036938965, 5902535918, 5766976604, 5630236750,
  5492290879, 5353120094, 5212700760, 5071008377, 4928019221, 4783700981, 4638049621, 4491009810, 4342549719, 4192635790,
  4041232289, 3888301021, 3733802206, 3577692289, 3419925845, 3260453535, 3099233913, 2936195115, 2771275343, 2604407568,
  2435518268, 2264526754, 2091344601, 1915873247, 1738007132, 1557615161, 1374556369, 1188668654, 999762430, 807615176,
  611955232, 412450820, 208681473, 0]

private def eVec130 : List Nat :=
[0, 11065492, 22080381, 33044297, 43956879, 54817765, 65626603, 76383040, 87086731, 97737333,
  108334509, 118877926, 129367253, 139802167, 150182346, 160507473, 170777237, 180991329, 191149445, 201251285,
  211296553, 221284957, 231216210, 241090029, 250906133, 260664248, 270364102, 280005427, 289587960, 299111442,
  308575617, 317980233, 327325043, 336609803, 345834273, 354998217, 364101403, 373143603, 382124591, 391044147,
  399902054, 408698098, 417432071, 426103766, 434712980, 443259516, 451743179, 460163776, 468521121, 476815029,
  485045320, 493211816, 501314345, 509352736, 517326823, 525236442, 533081434, 540861645, 548576929, 556227144,
  563812156, 571331834, 578786056, 586174704, 593497667, 600754837, 607946115, 615071405, 622130616, 629123666,
  636050473, 642910963, 649705069, 656432724, 663093870, 669688453, 676216422, 682677733, 689072345, 695400223,
  701661335, 707855654, 713983158, 720043829, 726037652, 731964617, 737824720, 743617959, 749344335, 755003854,
  760596528, 766122370, 771581398, 776973632, 782299098, 787557825, 792749844, 797875191, 802933905, 807926028,
  812851605, 817710686, 822503321, 827229568, 831889483, 836483127, 841010566, 845471866, 849867096, 854196331,
  858459645, 862657117, 866788828, 870854862, 874855305, 878790246, 882659777, 886463990, 890202983, 893876854,
  897485705, 901029637, 904508758, 907923175, 911272998, 914558338, 917779311, 920936032, 924028620, 927057195,
  930021878, 932922796, 935760072, 938533835, 941244216, 943891344, 946475353, 948996379, 951454557, 953850025,
  956182924, 958453394, 960661579, 962807622, 964891669, 966913868, 968874367, 970773316, 972610866, 974387171,
  976102383, 977756658, 979350152, 980883024, 982355431, 983767534, 985119494, 986411472, 987643632, 988816139,
  989929156, 990982852, 991977392, 992912945, 993789680, 994607767, 995367376, 996068680, 996711850, 997297060,
  997824484, 998294297, 998706675, 999061792, 999359827, 999600957, 999785361, 999913216, 999984702, 1000000000,
  999959290, 999862753, 999710571, 999502926, 999240001, 998921978, 998549282, 998122334, 997641550, 997107344,
  996520128, 995880310, 995188293, 994444480, 993649269, 992803055, 991906231, 990959186, 989962306, 988915975,
  987820573, 986676477, 985484063, 984243701, 982955761, 981620608, 980238606, 978810115, 977335493, 975815094,
  974249271, 972638373, 970982747, 969282737, 967538684, 965750927, 963919803, 962045644, 960128783, 958169547,
  956168262, 954125252, 952040838, 949915338, 947749068, 945542342, 943295472, 941008765, 938682529, 936317067,
  933912681, 931469671, 928988334, 926468964, 923911854, 921317295, 918685574, 916016977, 913311789, 910570290,
  907792759, 904979475, 902130712, 899246742, 896327837, 893374266, 890386294, 887364188, 884308208, 881218617,
  878095672, 874939630, 871750745, 868529271, 865275457, 861989554, 858671806, 855322461, 851941759, 848529944,
  845087253, 841613925, 838110195, 834576298, 831012464, 827418925, 823795909, 820143642, 816462350, 812752256,
  809013582, 805246547, 801451369, 797628266, 793777451, 789899138, 785993539, 782060863, 778101319, 774115113,
  770102451, 766063535, 761998568, 757907751, 753791282, 749649358, 745482176, 741289929, 737072811, 732831012,
  728564723, 724274131, 719959425, 715620789, 711258407, 706872462, 702463136, 698030608, 693575057, 689096659,
  684595591, 680072027, 675526140, 670958102, 666368083, 661756251, 657122776, 652467823, 647791558, 643094145,
  638375745, 633636522, 628876634, 624096241, 619295501, 614494761, 609694021, 604893281, 600092541, 595291801,
  590491061, 585690321, 580889581, 576088841, 571288101, 566487361, 561686621, 556885881, 552085141, 547284401,
  542483661, 537682921, 532882181, 528081441, 523280701, 518479961, 513679221, 508878481, 504077741, 499277001,
  494476261, 489675521, 484874781, 480074041, 475273301, 470472561, 465671821, 460871081, 456070341, 451269601,
  446468861, 441668121, 436867381, 432066641, 427265901, 422465161, 417664421, 412863681, 408062941, 403262201,
  398461461, 393660721, 388859981, 384059241, 379258501, 374457761, 369657021, 364856281, 360055541, 355254801,
  350454061, 345653321, 340852581, 336051841, 331251101, 326450361, 321649621, 316848881, 312048141, 307247401,
  302446661, 297645921, 292845181, 288044441, 283243701, 278442961, 273642221, 268841481, 264040741, 259240001,
  254439261, 249638521, 244837781, 240037041, 235236301, 230435561, 225634821, 220834081, 216033341, 211232601,
  206431861, 201631121, 196830381, 192029640, 187228899, 182428158, 177627417, 172826676, 168025935, 163225194,
  158424453, 153623712, 148822971, 144022230, 139221489, 134420748, 129620007, 124819266, 120018525, 115217784,
  110417043, 105616302, 100815561, 96014820, 91214079, 86413338, 81612597, 76811856, 72011115, 67210374,
  62409633, 57608892, 52808151, 48007410, 43206669, 38405928, 33605187, 28804446, 24003705, 19202964,
  14402223, 9601482, 4800741, 0]

private def u130 : List Nat :=
[0, 160289416, 319859749, 478711039, 636843326, 794256650, 950951050, 1106926566, 1262183237, 1416721101,
  1570540196, 1723640560, 1876022228, 2027685236, 2178629617, 2328855405, 2478362631, 2627151325, 2775221516, 2922573230,
  3069206491, 3215121322, 3360317743, 3504795772, 3648555424, 3791596711, 3933919642, 4075524223, 4216410457, 4356578343,
  4496027875, 4634759045, 4772771840, 4910066242, 5046642228, 5182499770, 5317638835, 5452059385, 5585761375, 5718744753,
  5851009462, 5982555437, 6113382606, 6243490889, 6372880197, 6501550434, 6629501493, 6756733258, 6883245604, 7009038392,
  7134111474, 7258464689, 7382097862, 7505010804, 7627203311, 7748675163, 7869426121, 7989455966, 8108764495, 8227351524,
  8345216884, 8462360423, 8578782004, 8694481512, 8809458840, 8923713898, 9037246610, 9150056914, 9262144761, 9373510116,
  9484152957, 9594073274, 9703271069, 9811746355, 9919499158, 10026529514, 10132837469, 10238423080, 10343286413, 10447427545,
  10550846560, 10653543552, 10755518623, 10856771883, 10957303449, 11057113447, 11156202007, 11254569269, 11352215377, 11449140481,
  11545344737, 11640828307, 11735591356, 11829634054, 11922956575, 12015559097, 12107441802, 12198604880, 12289048532, 12378772962,
  12467778374, 12556064974, 12643632968, 12730482563, 12816613964, 12902027376, 12986723009, 13070701071, 13153961768, 13236505303,
  13318331878, 13399441690, 13479834933, 13559511799, 13638472475, 13716717144, 13794245985, 13871059170, 13947156868, 14022539241,
  14097206446, 14171158632, 14244395945, 14316918524, 14388726500, 14459819996, 14530199125, 14599863991, 14668814690, 14737051307,
  14804573916, 14871382579, 14937477348, 15002858264, 15067525354, 15131478632, 15194718098, 15257243741, 15319055536, 15380153439,
  15440537393, 15500207324, 15559163139, 15617404731, 15674931971, 15731744715, 15787842796, 15843226028, 15897894205, 15951847097,
  16005084452, 16057605995, 16109411426, 16160500419, 16210872622, 16260527656, 16309465112, 16357684552, 16405185509, 16451967482,
  16498029938, 16543372307, 16587993983, 16631894321, 16675072637, 16717528203, 16759260249, 16800267957, 16840550462, 16880106847,
  16918936142, 16957037317, 16994409284, 17031050889, 17066960909, 17102138048, 17136580932, 17170288102, 17203258006, 17235488993,
  17266979303, 17297727053, 17327730227, 17356986655, 17385493994, 17413249688, 17440255860, 17466514678, 17492028190, 17516798283,
  17540826889, 17564115904, 17586667907, 17608484117, 17629566359, 17649916423, 17669536062, 17688426990, 17706590884, 17724029384,
  17740744093, 17756736531, 17772008226, 17786560667, 17800395308, 17813513563, 17825916809, 17837606336, 17848583446, 17858849401,
  17868405426, 17877252706, 17885392338, 17892825430, 17899553051, 17905576231, 17910895960, 17915513189, 17919428829, 17922643749,
  17925158727, 17926974552, 17928091972, 17928511695, 17928234387, 17927260672, 17925591807, 17923229565, 17920174310, 17916426478,
  17911986346, 17906854146, 17901030183, 17894514598, 17887307486, 17879409627, 17870821017, 17861541604, 17851571288, 17840909921,
  17829557305, 17817513192, 17804777416, 17791349626, 17777229419, 17762416338, 17746910011, 17730709872, 17713815300, 17696225759,
  17677940512, 17658959205, 17639281126, 17618905352, 17597830898, 17576056714, 17553581686, 17530404793, 17506524786, 17481940344,
  17456650077, 17430652522, 17403946313, 17376529834, 17348401389, 17319559202, 17290001679, 17259727012, 17228732905, 17197017392,
  17164578318, 17131413259, 17097520008, 17062895914, 17027538617, 16991445204, 16954612947, 16917038917, 16878720048, 16839653176,
  16799834973, 16759261942, 16717930467, 16675836778, 16632976945, 16589346886, 16544942303, 16499758898, 16453791983, 16407036658,
  16359487806, 16311140072, 16261987849, 16212025268, 16161246169, 16109644090, 16057212240, 16003943561, 15949830497, 15894865073,
  15839038862, 15782342935, 15724767811, 15666303402, 15606938940, 15546662927, 15485462945, 15423325587, 15360236303, 15296179197,
  15231136782, 15165089617, 15098015858, 15029890594, 14960684128, 14891002014, 14820852174, 14750221229, 14679090195, 14607467013,
  14535348802, 14462826258, 14389725080, 14316125555, 14242024670, 14167419373, 14092306568, 14016683118, 13940545840, 13863891509,
  13786710949, 13709006748, 13630775538, 13552013901, 13472718370, 13392885426, 13312505306, 13231580583, 13150107576, 13068082559,
  12985501724, 12902354748, 12818644191, 12734366089, 12649516387, 12564090976, 12478085681, 12391496258, 12304318391, 12216540767,
  12128165858, 12039189126, 11949605952, 11859411636, 11768601397, 11677258141, 11585450246, 11492996374, 11399906137, 11306159256,
  11211750230, 11116688847, 11020954019, 10924539953, 10827535765, 10729840263, 10631447266, 10532350498, 10432543521, 10332019780,
  10230772598, 10128812272, 10026114639, 9922672578, 9818478773, 9713543779, 9607841915, 9501365392, 9394124918, 9286093555,
  9177320496, 9067758882, 8957380457, 8846176216, 8734136881, 8621252956, 8507535551, 8392953755, 8277497286, 8161155604,
  8043917828, 7925795270, 7806753916, 7686781909, 7565867061, 7444031114, 7321244918, 7197443090, 7072666178, 6946887710,
  6820070571, 6692240620, 6563337697, 6433397226, 6302344812, 6170201656, 6036938966, 5902535919, 5766976605, 5630236751,
  5492290880, 5353120095, 5212700761, 5071008378, 4928019222, 4783700982, 4638049622, 4491009811, 4342549720, 4192635791,
  4041232290, 3888301022, 3733802207, 3577692290, 3419925846, 3260453536, 3099233914, 2936195116, 2771275344, 2604407569,
  2435518269, 2264526755, 2091344602, 1915873248, 1738007133, 1557615162, 1374556370, 1188668655, 999762431, 807615177,
  611955233, 412450821, 208681474, 0]

private def c172_m0 : List Nat :=
[0, 132669798, 264749940, 396240546, 527141736, 657453629, 787176342, 916309990, 1044854687, 1172810546,
  1300177676, 1426956185, 1553146179, 1678747765, 1803761052, 1928186146, 2052023150, 2175272165, 2297933286, 2420006606,
  2541492214, 2662390195, 2782700632, 2902423604, 3021559186, 3140107447, 3258068452, 3375442261, 3492228927, 3608428500,
  3724041023, 3839066535, 3953505066, 4067356643, 4180621286, 4293299008, 4405389816, 4516893709, 4627810683, 4738140725,
  4847883816, 4957039928, 5065609025, 5173591064, 5280985992, 5387793749, 5494014265, 5599647461, 5704693249, 5809151531,
  5913022200, 6016305137, 6119000214, 6221107292, 6322626222, 6423556842, 6523898979, 6623652448, 6722817050, 6821392575,
  6919378799, 7016775485, 7113582381, 7209799222, 7305425727, 7400461599, 7494906527, 7588760183, 7682022221, 7774692279,
  7866769976, 7958254913, 8049146671, 8139444812, 8229148877, 8318258386, 8406772837, 8494691703, 8582014435, 8668740458,
  8754869170, 8840399942, 8925332117, 9009665008, 9093397897, 9176530033, 9259060630, 9340988865, 9422313878, 9503034768,
  9583150589, 9662660350, 9741563012, 9819857481, 9897542607, 9974617178, 10051079915, 10126929463, 10202164386, 10276783154,
  10350784132, 10424165554, 10496928787, 10569075181, 10640606068, 10711522762, 10781826916, 10851520333, 10920604257, 10989079913,
  11056948485, 11124211163, 11190869119, 11256923508, 11322375468, 11387226092, 11451476482, 11515127722, 11578180878, 11640636998,
  11702497086, 11763762103, 11824433043, 11884510937, 11943996689, 12002891160, 12061195301, 12118910016, 12176036221, 12232574952,
  12288527030, 12343893230, 12398674338, 12452871178, 12506484498, 12559515027, 12611963477, 12663830540, 12715116891, 12765823214,
  12815950175, 12865498391, 12914468460, 12962860992, 13010676577, 13057915848, 13104579357, 13150667542, 13196180884, 13241119846,
  13285485414, 13329277555, 13372496704, 13415143275, 13457217663, 13498720241, 13539651363, 13580011362, 13619800550, 13659019184,
  13697667535, 13735745852, 13773254363, 13810193274, 13846562771, 13882362980, 13917594042, 13952256077, 13986349181, 14019873427,
  14052828830, 14085215417, 14117033193, 14148282140, 14178962215, 14209073351, 14238615458, 14267588420, 14295992056, 14323826201,
  14351090665, 14377785231, 14403909657, 14429463673, 14454447495, 14478861733, 14502705940, 14525979727, 14548682590, 14570813996,
  14592373472, 14613360424, 14633774229, 14653614785, 14672881402, 14691573359, 14709689902, 14727230244, 14744193565, 14760579009,
  14776385787, 14791612973, 14806259606, 14820324686, 14833807282, 14846706318, 14859020679, 14870749319, 14881891041, 14892444942,
  14902409851, 14911784439, 14920567332, 14928757112, 14936352312, 14943351539, 14949753228, 14955555763, 14960757477, 14965356648,
  14969351631, 14972740592, 14975521638, 14977692817, 14979252315, 14980198158, 14980528003, 14980239758, 14979331187, 14977799853,
  14975643482, 14972859464, 14969445409, 14965398510, 14960716098, 14955395352, 14949433347, 14942827081, 14935573430, 14927669138,
  14919110859, 14909895128, 14900018359, 14889476846, 14878266719, 14866384106, 14853824834, 14840584571, 14826658813, 14812042875,
  14796731877, 14780720734, 14764004139, 14746576549, 14728432167, 14709564988, 14689968623, 14669636359, 14648561133, 14626735494,
  14604151563, 14580800992, 14556674906, 14531763865, 14506057721, 14479545560, 14452215585, 14424054960, 14395049621, 14365183994,
  14334440646, 14302799759, 14270237493, 14237290862, 14203958162, 14170237661, 14136127619, 14101687875, 14066945675, 14031806597,
  13996268839, 13960326313, 13923981443, 13887232370, 13850077213, 13812514073, 13774536641, 13736147369, 13697344297, 13658125442,
  13618488803, 13578427835, 13537935907, 13497020063, 13455687429, 13413917393, 13371703098, 13329061090, 13285984478, 13242475800,
  13198556747, 13154191543, 13109373044, 13064103742, 13018391064, 12972222805, 12925596535, 12878509786, 12830960080, 12782944897,
  12734466791, 12685523214, 12636106412, 12586213729, 12535847753, 12485005795, 12433695776, 12381904313, 12329612420, 12276828035,
  12223548275, 12169863832, 12115600403, 12060838272, 12005574423, 11949805800, 11893529306, 11836741799, 11779440094, 11721620962,
  11663275224, 11604405465, 11545008312, 11485080346, 11424618095, 11363618036, 11302070404, 11239977767, 11177336440, 11114142694,
  11050392717, 10986076182, 10921195645, 10855747138, 10789726600, 10723129919, 10655952915, 10588191341, 10519840876, 10450890200,
  10381341783, 10311191080, 10240433469, 10169064244, 10097078618, 10024559492, 9951575239, 9877944514, 9803676925, 9728752186,
  9653164791, 9576924521, 9500010282, 9422416274, 9344231607, 9265355082, 9185780511, 9105501611, 9024511937, 8942804926,
  8860373892, 8777229126, 8693346456, 8608718753, 8523338692, 8437216819, 8350327445, 8262662770, 8174233492, 8085012664,
  7995049469, 7904297036, 7812727100, 7720330643, 7627098376, 7533020791, 7438108985, 7342332033, 7245679641, 7148141255,
  7049705979, 6950385110, 6850144618, 6748972631, 6646856944, 6543819281, 6439830473, 6334825119, 6228843747, 6121859864,
  6013836333, 5904798991, 5794687653, 5683537719, 5571274768, 5457919972, 5343444512, 5227827533, 5111053094, 4993096887,
  4873933399, 4753543694, 4631904097, 4508990065, 4384777828, 4259235025, 4132357567, 4004090066, 3874400632, 3743255641,
  3610619287, 3476453298, 3340717809, 3203369172, 3064361859, 2923646418, 2781181277, 2636894433, 2490723928, 2342602556,
  2192456589, 2040205103, 1885759396, 1729020581, 1569882707, 1408214203, 1243873506, 1076697746, 906496315, 733045259,
  556070770, 375237487, 190117782, 0]

private def c172_out : List Nat :=
[0, 132668920, 264748189, 396237928, 527138257, 657449294, 787171157, 916303960, 1044847818, 1172802843,
  1300169144, 1426946830, 1553136007, 1678736781, 1803749261, 1928173554, 2052009763, 2175257988, 2297918325, 2419990867,
  2541475703, 2662372917, 2782682593, 2902404810, 3021539642, 3140087159, 3258047425, 3375420501, 3492206440, 3608405291,
  3724017098, 3839041899, 3953479726, 4067330605, 4180594555, 4293271590, 4405361716, 4516864934, 4627781238, 4738110616,
  4847853048, 4957008507, 5065576957, 5173558355, 5280952648, 5387759776, 5493979668, 5599612246, 5704657422, 5809115098,
  5912985166, 6016267508, 6118961996, 6221068491, 6322586843, 6423516891, 6523858462, 6623611370, 6722775418, 6821350395,
  6919336076, 7016732225, 7113538590, 7209754906, 7305380891, 7400416249, 7494860669, 7588713823, 7681975365, 7774644932,
  7866722144, 7958206602, 8049097887, 8139395561, 8229099165, 8318208218, 8406722219, 8494640641, 8581962935, 8668688525,
  8754816810, 8840347161, 8925278921, 9009611402, 9093343887, 9176475624, 9259005828, 9340933676, 9422258308, 9502978822,
  9583094273, 9662603670, 9741505973, 9819800089, 9897484868, 9974559098, 10051021499, 10126870717, 10202105316, 10276723766,
  10350724431, 10424105545, 10496868477, 10569014575, 10640545172, 10711461581, 10781765456, 10851458599, 10920542254, 10989017647,
  11056885961, 11124148386, 11190806095, 11256860242, 11322311965, 11387162357, 11451412521, 11515063540, 11578116480, 11640572389,
  11702432271, 11763697087, 11824367831, 11884445533, 11943931099, 12002825389, 12061129353, 12118843897, 12175969936, 12232508505,
  12288460426, 12343826474, 12398607434, 12452804131, 12506417312, 12559447708, 12611896029, 12663762968, 12715049199, 12765755406,
  12815882256, 12865430365, 12914400332, 12962792766, 13010608258, 13057847440, 13104510864, 13150598969, 13196112235, 13241051125,
  13285416625, 13329208703, 13372427793, 13415074310, 13457148647, 13498651179, 13539582259, 13579942220, 13619731374, 13658949978,
  13697598303, 13735676597, 13773185089, 13810123986, 13846493472, 13882293674, 13917524734, 13952186770, 13986279879, 14019804134,
  14052759549, 14085146152, 14116963948, 14148212918, 14178893020, 14209004187, 14238546328, 14267519328, 14295923006, 14323757197,
  14351021710, 14377716329, 14403840811, 14429394887, 14454378772, 14478793076, 14502637353, 14525911214, 14548614154, 14570745641,
  14592305201, 14613292240, 14633706135, 14653546785, 14672813499, 14691505556, 14709622203, 14727162652, 14744126082, 14760511639,
  14776318533, 14791545839, 14806192594, 14820257800, 14833740524, 14846639691, 14858954187, 14870682965, 14881824828, 14892378873,
  14902343928, 14911718665, 14920501711, 14928691647, 14936287006, 14943286395, 14949688249, 14955490952, 14960692836, 14965292180,
  14969287339, 14972676478, 14975457705, 14977629068, 14979188753, 14980134786, 14980464824, 14980176774, 14979268401, 14977737267,
  14975581099, 14972797286, 14969383440, 14965336752, 14960654553, 14955334023, 14949372236, 14942766191, 14935512764, 14927608698,
  14919050648, 14909835149, 14899958614, 14889417338, 14878207450, 14866325078, 14853766050, 14840526033, 14826600524, 14811984837,
  14796674092, 14780663205, 14763946868, 14746519538, 14728375419, 14709508505, 14689912407, 14669580413, 14648505459, 14626680094,
  14604096439, 14580746146, 14556620340, 14531709582, 14506003723, 14479491849, 14452162163, 14424001830, 14394996785, 14365131454,
  14334388404, 14302747817, 14270185853, 14237239524, 14203907126, 14170186927, 14136077187, 14101637745, 14066895847, 14031757071,
  13996219615, 13960277390, 13923932822, 13887184051, 13850029196, 13812466358, 13774489228, 13736100258, 13697297488, 13658078935,
  13618442598, 13578381932, 13537890306, 13496974764, 13455642432, 13413872698, 13371658705, 13329016999, 13285940689, 13242432313,
  13198513562, 13154148660, 13109330463, 13064061463, 13018349087, 12972181130, 12925555162, 12878468715, 12830919311, 12782904430,
  12734426626, 12685483351, 12636066851, 12586174470, 12535808796, 12484967140, 12433657423, 12381866262, 12329574671, 12276790588,
  12223511130, 12169826989, 12115563862, 12060802033, 12005538486, 11949770165, 11893493973, 11836706768, 11779405365, 11721586535,
  11663241099, 11604371641, 11544974790, 11485047126, 11424585177, 11363585420, 11302038090, 11239945755, 11177304730, 11114111286,
  11050361611, 10986045378, 10921165143, 10855716938, 10789696702, 10723100323, 10655923621, 10588162349, 10519812186, 10450861812,
  10381313697, 10311163296, 10240405987, 10169037064, 10097051740, 10024532916, 9951548965, 9877918542, 9803651255, 9728726818,
  9653139725, 9576899757, 9499985820, 9422392114, 9344207749, 9265331526, 9185757257, 9105478659, 9024489287, 8942782578,
  8860351846, 8777207382, 8693325014, 8608697613, 8523317854, 8437196283, 8350307211, 8262642838, 8174213862, 8084993336,
  7995030443, 7904278312, 7812708678, 7720312523, 7627080558, 7533003275, 7438091771, 7342315121, 7245663031, 7148124947,
  7049689973, 6950369406, 6850129216, 6748957531, 6646842146, 6543804785, 6439816279, 6334811227, 6228830157, 6121846576,
  6013823347, 5904786307, 5794675271, 5683525639, 5571262990, 5457908496, 5343433338, 5227816661, 5111042524, 4993086619,
  4873923433, 4753534030, 4631894735, 4508981005, 4384769070, 4259226569, 4132349413, 4004082214, 3874393082, 3743248393,
  3610612341, 3476446654, 3340711467, 3203363132, 3064356121, 2923640982, 2781176143, 2636889601, 2490719398, 2342598328,
  2192452663, 2040201479, 1885756074, 1729017561, 1569879989, 1408211787, 1243871392, 1076695934, 906494805, 733044051,
  556069864, 375236883, 190117480, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 443 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 313 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 83403789 84050330 1000000 tailC_130_1024 313 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 189087689380 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    189087689380 * 646541 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 443, (runPrimalTours 443 130 1024 60 (gsInitList180 443)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 443) (b := 130) (epsP := 1024) (s_sub_b := 313) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 83403789) (bp := 84050330) (p := 646541) (q := 1000000)
    (D := 1000000000) (A := 189087689380) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 443 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 271) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 443 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 271) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 443 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 443 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 443 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 443 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 443 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 443 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 443 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 443 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 132668917 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 443 W14_D_FIN W14_EPS_172 (runCone 443 w14OuterCone c172_out) = 132668917 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 132668917 D24 (521363 * 521363) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 443 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 443 443 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 443 443 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 443, (gsSchedUQ24_180 443 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 443 w14OuterStages = (runPrimalTours 443 172 W14_EPS_172 21 (runPrimalTours 443 130 W14_EPS_PRE 60 (gsInitList180 443))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 443 w14OuterStages = (runPrimalTours 443 172 44000 21 (runPrimalTours 443 130 1024 60 (gsInitList180 443))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 443 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 443) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 443) (le_refl 443)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 443) (le_refl 443)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 132668917 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 443 W14_D_FIN W14_EPS_172
            (runCone 443 w14OuterCone (gsSchedUQ24_180 443 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 443 W14_D_FIN W14_EPS_172 (runCone 443 w14OuterCone c172_out) := hmono_n
      _ = 132668917 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((132668917 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((521363 * 521363 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
