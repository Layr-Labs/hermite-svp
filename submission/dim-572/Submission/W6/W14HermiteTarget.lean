import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 572` Hermite Multiplier (`gamma = 1607386 / 10000 = 160.738600`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x2 -> 170x6 -> 171x2 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `170449096` (`gamma_exact = 160.738514 <= 160.738600`).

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
def W14_GAMMA_NUM : Nat := 1607386
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 6 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 21 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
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
[0, 1442282048, 2879512320, 4311690816, 5738817536, 7160892480, 8577915648, 9989887040, 11396806656, 12798674496,
  14195490560, 15587254848, 16973967360, 18355628096, 19732237056, 21103794240, 22470299648, 23831753280, 25188155136, 26539505216,
  27885803520, 29227050048, 30563244800, 31894387776, 33220478976, 34541518400, 35857506048, 37168441920, 38474326016, 39775158336,
  41070938880, 42361667648, 43647344640, 44927969856, 46203543296, 47474064960, 48739534848, 49999952960, 51255319296, 52505633856,
  53750896640, 54991107648, 56226266880, 57456374336, 58681430016, 59901433920, 61116386048, 62326286400, 63531134976, 64730931776,
  65925676800, 67115370048, 68300011520, 69479601216, 70654139136, 71823625280, 72988059648, 74147442240, 75301773056, 76451052096,
  77595279360, 78734454848, 79868578560, 80997650496, 82121670656, 83240639040, 84354555648, 85463420480, 86567233536, 87665994816,
  88759704320, 89848362048, 90931968000, 92010522176, 93084024576, 94152475200, 95215874048, 96274221120, 97327516416, 98375759936,
  99418951680, 100457091648, 101490179840, 102518216256, 103541200896, 104559133760, 105572014848, 106579844160, 107582621696, 108580347456,
  109573021440, 110560643648, 111543214080, 112520732736, 113493199616, 114460614720, 115422978048, 116380289600, 117332549376, 118279757376,
  119221913600, 120159018048, 121091070720, 122018071616, 122940020736, 123856918080, 124768763648, 125675557440, 126577299456, 127473989696,
  128365628160, 129252214848, 130133749760, 131010232896, 131881664256, 132748043840, 133609371648, 134465647680, 135316871936, 136163044416,
  137004165120, 137840234048, 138671251200, 139497216576, 140318130176, 141133992000, 141944802048, 142750560320, 143551266816, 144346921536,
  145137524480, 145923075648, 146703575040, 147479022656, 148249418496, 149014762560, 149775054848, 150530295360, 151280484096, 152025621056,
  152765706240, 153500739648, 154230721280, 154955651136, 155675529216, 156390355520, 157100130048, 157804852800, 158504523776, 159199142976,
  159888710400, 160573226048, 161252689920, 161927102016, 162596462336, 163260770880, 163920027648, 164574232640, 165223385856, 165867487296,
  166506536960, 167140534848, 167769480960, 168393375296, 169012217856, 169626008640, 170234747648, 170838434880, 171437070336, 172030654016,
  172619185920, 173202666048, 173781094400, 174354470976, 174922795776, 175486068800, 176044290048, 176597459520, 177145577216, 177688643136,
  178226657280, 178759619648, 179287530240, 179810389056, 180328196096, 180840951360, 181348654848, 181851306560, 182348906496, 182841454656,
  183328951040, 183811395648, 184288788480, 184761129536, 185228418816, 185690656320, 186147842048, 186599976000, 187047058176, 187489088576,
  187926067200, 188357994048, 188784869120, 189206692416, 189623463936, 190035183680, 190441851648, 190843467840, 191240032256, 191631544896,
  192018005760, 192399414848, 192775772160, 193147077696, 193513331456, 193874533440, 194230683648, 194581782080, 194927828736, 195268823616,
  195604766720, 195935658048, 196261497600, 196582285376, 196898021376, 197208705600, 197514338048, 197814918720, 198110447616, 198400924736,
  198686350080, 198966723648, 199242045440, 199512315456, 199777533696, 200037700160, 200292814848, 200542877760, 200787888896, 201027848256,
  201262755840, 201492611648, 201717415680, 201937167936, 202151868416, 202361517120, 202566114048, 202765659200, 202960152576, 203149594176,
  203333984000, 203513322048, 203687608320, 203856842816, 204021025536, 204180156480, 204334235648, 204483263040, 204627238656, 204766162496,
  204900034560, 205028854848, 205152623360, 205271340096, 205385005056, 205493618240, 205597179648, 205695689280, 205789147136, 205877553216,
  205960907520, 206039210048, 206112460800, 206180659776, 206243806976, 206301902400, 206354946048, 206402937920, 206445878016, 206483766336,
  206516602880, 206544387648, 206567120640, 206584801856, 206597431296, 206605008960, 206607534848, 206605008960, 206597431296, 206584801856,
  206567120640, 206544387648, 206516602880, 206483766336, 206445878016, 206402937920, 206354946048, 206301902400, 206243806976, 206180659776,
  206112460800, 206039210048, 205960907520, 205877553216, 205789147136, 205695689280, 205597179648, 205493618240, 205385005056, 205271340096,
  205152623360, 205028854848, 204900034560, 204766162496, 204627238656, 204483263040, 204334235648, 204180156480, 204021025536, 203856842816,
  203687608320, 203513322048, 203333984000, 203149594176, 202960152576, 202765659200, 202566114048, 202361517120, 202151868416, 201937167936,
  201717415680, 201492611648, 201262755840, 201027848256, 200787888896, 200542877760, 200292814848, 200037700160, 199777533696, 199512315456,
  199242045440, 198966723648, 198686350080, 198400924736, 198110447616, 197814918720, 197514338048, 197208705600, 196898021376, 196582285376,
  196261497600, 195935658048, 195604766720, 195268823616, 194927828736, 194581782080, 194230683648, 193874533440, 193513331456, 193147077696,
  192775772160, 192399414848, 192018005760, 191631544896, 191240032256, 190843467840, 190441851648, 190035183680, 189623463936, 189206692416,
  188784869120, 188357994048, 187926067200, 187489088576, 187047058176, 186599976000, 186147842048, 185690656320, 185228418816, 184761129536,
  184288788480, 183811395648, 183328951040, 182841454656, 182348906496, 181851306560, 181348654848, 180840951360, 180328196096, 179810389056,
  179287530240, 178759619648, 178226657280, 177688643136, 177145577216, 176597459520, 176044290048, 175486068800, 174922795776, 174354470976,
  173781094400, 173202666048, 172619185920, 172030654016, 171437070336, 170838434880, 170234747648, 169626008640, 169012217856, 168393375296,
  167769480960, 167140534848, 166506536960, 165867487296, 165223385856, 164574232640, 163920027648, 163260770880, 162596462336, 161927102016,
  161252689920, 160573226048, 159888710400, 159199142976, 158504523776, 157804852800, 157100130048, 156390355520, 155675529216, 154955651136,
  154230721280, 153500739648, 152765706240, 152025621056, 151280484096, 150530295360, 149775054848, 149014762560, 148249418496, 147479022656,
  146703575040, 145923075648, 145137524480, 144346921536, 143551266816, 142750560320, 141944802048, 141133992000, 140318130176, 139497216576,
  138671251200, 137840234048, 137004165120, 136163044416, 135316871936, 134465647680, 133609371648, 132748043840, 131881664256, 131010232896,
  130133749760, 129252214848, 128365628160, 127473989696, 126577299456, 125675557440, 124768763648, 123856918080, 122940020736, 122018071616,
  121091070720, 120159018048, 119221913600, 118279757376, 117332549376, 116380289600, 115422978048, 114460614720, 113493199616, 112520732736,
  111543214080, 110560643648, 109573021440, 108580347456, 107582621696, 106579844160, 105572014848, 104559133760, 103541200896, 102518216256,
  101490179840, 100457091648, 99418951680, 98375759936, 97327516416, 96274221120, 95215874048, 94152475200, 93084024576, 92010522176,
  90931968000, 89848362048, 88759704320, 87665994816, 86567233536, 85463420480, 84354555648, 83240639040, 82121670656, 80997650496,
  79868578560, 78734454848, 77595279360, 76451052096, 75301773056, 74147442240, 72988059648, 71823625280, 70654139136, 69479601216,
  68300011520, 67115370048, 65925676800, 64730931776, 63531134976, 62326286400, 61116386048, 59901433920, 58681430016, 57456374336,
  56226266880, 54991107648, 53750896640, 52505633856, 51255319296, 49999952960, 48739534848, 47474064960, 46203543296, 44927969856,
  43647344640, 42361667648, 41070938880, 39775158336, 38474326016, 37168441920, 35857506048, 34541518400, 33220478976, 31894387776,
  30563244800, 29227050048, 27885803520, 26539505216, 25188155136, 23831753280, 22470299648, 21103794240, 19732237056, 18355628096,
  16973967360, 15587254848, 14195490560, 12798674496, 11396806656, 9989887040, 8577915648, 7160892480, 5738817536, 4311690816,
  2879512320, 1442282048, 0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 206414560, 412109563, 617085014, 821340917, 1024877277, 1227694098, 1429791385, 1631169144, 1831827380,
  2031766099, 2230985306, 2429485009, 2627265213, 2824325926, 3020667154, 3216288904, 3411191184, 3605374001, 3798837363,
  3991581277, 4183605752, 4374910795, 4565496414, 4755362617, 4944509413, 5132936809, 5320644813, 5507633434, 5693902679,
  5879452557, 6064283075, 6248394240, 6431786060, 6614458543, 6796411695, 6977645522, 7158160031, 7337955228, 7517031118,
  7695387706, 7873024996, 8049942992, 8226141697, 8401621114, 8576381244, 8750422089, 8923743648, 9096345920, 9268228903,
  9439392594, 9609836988, 9779562080, 9948567862, 10116854326, 10284421462, 10451269257, 10617397698, 10782806770, 10947496456,
  11111466739, 11274717600, 11437249020, 11599060979, 11760153455, 11920526427, 12080179874, 12239113773, 12397328101, 12554822837,
  12711597957, 12867653440, 13022989263, 13177605404, 13331501842, 13484678556, 13637135525, 13788872729, 13939890149, 14090187766,
  14239765562, 14388623520, 14536761625, 14684179861, 14830878214, 14976856672, 15122115222, 15266653854, 15410472558, 15553571326,
  15695950151, 15837609027, 15978547950, 16118766917, 16258265926, 16397044977, 16535104071, 16672443210, 16809062398, 16944961641,
  17080140947, 17214600324, 17348339782, 17481359332, 17613658988, 17745238765, 17876098678, 18006238746, 18135658987, 18264359422,
  18392340073, 18519600963, 18646142117, 18771963560, 18897065320, 19021447424, 19145109903, 19268052786, 19390276106, 19511779895,
  19632564186, 19752629014, 19871974415, 19990600424, 20108507078, 20225694415, 20342162473, 20457911290, 20572940906, 20687251360,
  20800842691, 20913714939, 21025868145, 21137302348, 21248017588, 21358013904, 21467291336, 21575849923, 21683689703, 21790810714,
  21897212993, 22002896577, 22107861500, 22212107797, 22315635501, 22418444643, 22520535253, 22621907359, 22722560988, 22822496165,
  22921712912, 23020211249, 23117991194, 23215052761, 23311395963, 23407020810, 23501927307, 23596115457, 23689585258, 23782336706,
  23874369792, 23965684503, 24056280820, 24146158721, 24235318179, 24323759160, 24411481626, 24498485531, 24584770825, 24670337450,
  24755185341, 24839314426, 24922724624, 25005415848, 25087388001, 25168640976, 25249174657, 25328988918, 25408083622, 25486458620,
  25564113750, 25641048838, 25717263696, 25792758119, 25867531887, 25941584761, 26014916521, 26087526966, 26159415911, 26230583187,
  26301028642, 26370752139, 26439753562, 26508032806, 26575589780, 26642424408, 26708536628, 26773926391, 26838593662, 26902538419,
  26965760652, 27028260363, 27090037565, 27151092284, 27211424555, 27271034425, 27329921952, 27388087201, 27445530248, 27502251179,
  27558250087, 27613527074, 27668082250, 27721915732, 27775027645, 27827418121, 27879087298, 27930035321, 27980262341, 28029768513,
  28078553998, 28126618962, 28173963575, 28220588012, 28266492450, 28311677071, 28356142064, 28399887632, 28442913977, 28485221305,
  28526809821, 28567679731, 28607831241, 28647264558, 28685979886, 28723977435, 28761257413, 28797820026, 28833665477, 28868793967,
  28903205694, 28936900853, 28969879635, 29002142227, 29033688812, 29064519568, 29094634669, 29124034283, 29152718572, 29180687692,
  29207941793, 29234481021, 29260305516, 29285415408, 29309810820, 29333491865, 29356458647, 29378711262, 29400249794, 29421074318,
  29441184897, 29460581582, 29479264413, 29497233418, 29514488611, 29531029993, 29546857552, 29561971263, 29576371082, 29590056952,
  29603028798, 29615286529, 29626830037, 29637659193, 29647773853, 29657173850, 29665858998, 29673829090, 29681083897, 29687623168,
  29693446627, 29698553974, 29702944883, 29706619002, 29709575951, 29711815323, 29713336679, 29714139552, 29714223441, 29713587812,
  29712232096, 29710155687, 29707357941, 29703838172, 29699595654, 29694629615, 29688939239, 29682523660, 29675381961, 29667513171,
  29658916262, 29649590145, 29639533665, 29628745601, 29617224656, 29604969456, 29591978542, 29578250362, 29563783265, 29548575490,
  29532625156, 29515930246, 29498488590, 29480297844, 29461355454, 29441663542, 29421224276, 29400039704, 29378111713, 29355442235,
  29332033166, 29307887085, 29283005210, 29257389368, 29231041348, 29203962902, 29176155745, 29147621554, 29118361970, 29088378595,
  29057672949, 29026246559, 28994100916, 28961237472, 28927657643, 28893362804, 28858354247, 28822633273, 28786201144, 28749059084,
  28711208279, 28672649826, 28633384833, 28593414370, 28552739466, 28511361111, 28469280256, 28426497811, 28383014647, 28338831540,
  28293949280, 28248368616, 28202090255, 28155114863, 28107443064, 28059076115, 28010015788, 27960262449, 27909816533, 27858678317,
  27806848032, 27754325984, 27701112314, 27647207118, 27592611175, 27537324481, 27481346984, 27424678584, 27367319133, 27309268433,
  27250526236, 27191092376, 27130966502, 27070148210, 27008637044, 26946432633, 26883534410, 26819941753, 26755654128, 26690670796,
  26624991404, 26558615241, 26491541383, 26423768844, 26355296575, 26286123462, 26216248485, 26145670393, 26074387867, 26002399516,
  25929703876, 25856299583, 25782185019, 25707358490, 25631818219, 25555562611, 25478589860, 25400897669, 25322484072, 25243346914,
  25163483771, 25082892436, 25001570257, 24919514876, 24836723378, 24753193036, 24668920922, 24583903969, 24498139013, 24411622726,
  24324351611, 24236322051, 24147530277, 24057972359, 23967644216, 23876541548, 23784660059, 23691995059, 23598541650, 23504294713,
  23409248894, 23313398587, 23216737921, 23119260737, 23020960574, 22921830640, 22821863877, 22721052728, 22619389220, 22516864925,
  22413470914, 22309197706, 22204035213, 22097972666, 21990998568, 21883100501, 21774265059, 21664477691, 21553722500, 21441982001,
  21329236751, 21215464907, 21100641559, 20984737009, 20868356811, 20751508887, 20634179858, 20516350739, 20398029473, 20279213178,
  20159992550, 20040193288, 19919895678, 19799096709, 19677793328, 19555982439, 19433660904, 19310825542, 19187473126, 19063594482,
  18939192197, 18814262902, 18688803181, 18562809566, 18436278537, 18309200333, 18181577526, 18053406434, 17924683332, 17795404412,
  17665559352, 17535150711, 17404174525, 17272626738, 17140503242, 17007799862, 16874512355, 16740636404, 16606160695, 16471087701,
  16335412885, 16199131627, 16062239227, 15924730904, 15786689564, 15648183585, 15509031628, 15369243306, 15228798340, 15087691230,
  14945931763, 14803498851, 14660386700, 14516684428, 14372290841, 14227199759, 14081404906, 13934899845, 13787678020, 13639732753,
  13491074342, 13341678625, 13191538480, 13040646591, 12889013512, 12736613564, 12583438957, 12429500398, 12274770950, 12119299806,
  11963040107, 11805963598, 11648061273, 11489323854, 11329741845, 11169326356, 11008046476, 10845891923, 10682852157, 10518916297,
  10354095655, 10188356216, 10021686125, 9854073193, 9685539162, 9516054882, 9345554970, 9174079974, 9001603422, 8828088199,
  8653560164, 8477959157, 8301320602, 8123570103, 7944728862, 7764768087, 7583666956, 7401409558, 7217971620, 7033327665,
  6847458795, 6660341376, 6471950909, 6282263668, 6091247344, 5898897899, 5705160003, 5510001828, 5313389814, 5115288228,
  4915658875, 4714461976, 4511653975, 4307189447, 4101019053, 3893101347, 3683364465, 3471746608, 3258180749, 3042593365,
  2824903767, 2605023529, 2382854091, 2158289891, 1931199835, 1701442959, 1468857159, 1233252851, 994407513, 752049485,
  505846988, 255379557, 0]

private def eVec130 : List Nat :=
[0, 7792426, 15563769, 23313839, 31042447, 38749405, 46434528, 54097631, 61738529, 69357040,
  76952982, 84526176, 92076442, 99603603, 107107482, 114587903, 122044692, 129477677, 136886686, 144271548,
  151632094, 158968156, 166279566, 173566160, 180827773, 188064242, 195275404, 202461100, 209621169, 216755454,
  223863797, 230946042, 238002035, 245031623, 252034653, 259010974, 265960438, 272882895, 279778198, 286646201,
  293486759, 300299730, 307084970, 313842338, 320571696, 327272903, 333945823, 340590320, 347206258, 353793504,
  360351926, 366881392, 373381772, 379852937, 386294760, 392707114, 399089874, 405442916, 411766118, 418059358,
  424322516, 430555473, 436758110, 442930313, 449071964, 455182952, 461263162, 467312484, 473330807, 479318023,
  485274024, 491198705, 497091960, 502953685, 508783779, 514582141, 520348670, 526083269, 531785841, 537456289,
  543094520, 548700441, 554273960, 559814986, 565323430, 570799205, 576242224, 581652403, 587029657, 592373904,
  597685062, 602963053, 608207797, 613419218, 618597239, 623741786, 628852786, 633930166, 638973857, 643983789,
  648959894, 653902105, 658810358, 663684587, 668524730, 673330726, 678102514, 682840035, 687543233, 692212050,
  696846431, 701446323, 706011673, 710542429, 715038543, 719499964, 723926645, 728318541, 732675606, 736997796,
  741285069, 745537383, 749754698, 753936976, 758084179, 762196270, 766273213, 770314976, 774321524, 778292827,
  782228853, 786129574, 789994961, 793824987, 797619626, 801378854, 805102647, 808790983, 812443840, 816061198,
  819643038, 823189342, 826700094, 830175278, 833614878, 837018882, 840387277, 843720052, 847017196, 850278700,
  853504557, 856694758, 859849298, 862968172, 866051376, 869098906, 872110762, 875086941, 878027444, 880932272,
  883801428, 886634913, 889432733, 892194891, 894921395, 897612251, 900267466, 902887050, 905471012, 908019363,
  910532115, 913009279, 915450871, 917856902, 920227390, 922562350, 924861799, 927125754, 929354236, 931547262,
  933704854, 935827032, 937913820, 939965239, 941981314, 943962069, 945907531, 947817727, 949692687, 951532442,
  953337025, 955106472, 956840816, 958540097, 960204353, 961833625, 963427955, 964987385, 966511961, 968001729,
  969456737, 970877033, 972262667, 973613691, 974930157, 976212120, 977459634, 978672756, 979851543, 980996055,
  982106350, 983182490, 984224536, 985232552, 986206602, 987146750, 988053064, 988925609, 989764455, 990569670,
  991341324, 992079488, 992784234, 993455634, 994093762, 994698693, 995270501, 995809263, 996315054, 996787954,
  997228040, 997635391, 998010086, 998352208, 998661835, 998939052, 999183939, 999396580, 999577059, 999725461,
  999841870, 999926372, 999979053, 1000000000, 999989300, 999947042, 999873313, 999768202, 999631799, 999464193,
  999265475, 999035736, 998775066, 998483558, 998161303, 997808395, 997424925, 997010987, 996566676, 996092083,
  995587305, 995052436, 994487570, 993892804, 993268232, 992613951, 991930057, 991216646, 990473815, 989701662,
  988900283, 988069776, 987210239, 986321769, 985404466, 984458426, 983483750, 982480535, 981448880, 980388885,
  979300649, 978184272, 977039852, 975867489, 974667284, 973439336, 972183745, 970900612, 969590036, 968252118,
  966886958, 965494657, 964075316, 962629034, 961155913, 959656053, 958129556, 956576521, 954997049, 953391242,
  951759200, 950101025, 948416816, 946706674, 944970701, 943208998, 941421665, 939608802, 937770511, 935906892,
  934018046, 932104074, 930165076, 928201152, 926212402, 924199019, 922161191, 920099107, 918012952, 915902912,
  913769172, 911611912, 909431314, 907227558, 905000822, 902751282, 900479115, 898184493, 895867590, 893528576,
  891167623, 888784899, 886380572, 883954807, 881507769, 879039623, 876550530, 874040652, 871510148, 868959177,
  866387897, 863796464, 861185033, 858553757, 855902790, 853232282, 850542385, 847833247, 845105016, 842357839,
  839591862, 836807230, 834004086, 831182572, 828342830, 825484999, 822609220, 819715630, 816804366, 813875564,
  810929359, 807965886, 804985275, 801987660, 798973172, 795941940, 792894092, 789829758, 786749063, 783652133,
  780539094, 777410069, 774265181, 771104552, 767928303, 764736555, 761529427, 758307036, 755069501, 751816938,
  748549462, 745267189, 741970231, 738658703, 735332715, 731992380, 728637807, 725269107, 721886387, 718489757,
  715079321, 711655188, 708217462, 704766247, 701301649, 697823768, 694332709, 690828571, 687311456, 683781464,
  680238693, 676683242, 673115209, 669534689, 665941780, 662336576, 658719173, 655089663, 651448140, 647794697,
  644129425, 640452415, 636763758, 633063542, 629351858, 625628793, 621894434, 618148869, 614392184, 610624464,
  606845795, 603056260, 599255942, 595444926, 591623293, 587791125, 583948503, 580095508, 576232218, 572358714,
  568475074, 564581376, 560677697, 556764114, 552840703, 548907540, 544964700, 541012258, 537050286, 533078859,
  529098049, 525107929, 521108569, 517100042, 513091515, 509082988, 505074461, 501065934, 497057407, 493048880,
  489040353, 485031826, 481023299, 477014772, 473006245, 468997718, 464989191, 460980664, 456972137, 452963610,
  448955083, 444946556, 440938029, 436929502, 432920975, 428912448, 424903921, 420895394, 416886867, 412878340,
  408869813, 404861286, 400852759, 396844232, 392835705, 388827178, 384818651, 380810124, 376801597, 372793070,
  368784543, 364776016, 360767489, 356758962, 352750435, 348741908, 344733381, 340724854, 336716327, 332707800,
  328699273, 324690746, 320682219, 316673692, 312665165, 308656638, 304648111, 300639584, 296631057, 292622530,
  288614003, 284605476, 280596949, 276588422, 272579895, 268571368, 264562841, 260554314, 256545787, 252537260,
  248528733, 244520206, 240511679, 236503152, 232494624, 228486096, 224477568, 220469040, 216460512, 212451984,
  208443456, 204434928, 200426400, 196417872, 192409344, 188400816, 184392288, 180383760, 176375232, 172366704,
  168358176, 164349648, 160341120, 156332592, 152324064, 148315536, 144307008, 140298480, 136289952, 132281424,
  128272896, 124264368, 120255840, 116247312, 112238784, 108230256, 104221728, 100213200, 96204672, 92196144,
  88187616, 84179088, 80170560, 76162032, 72153504, 68144976, 64136448, 60127920, 56119392, 52110864,
  48102336, 44093808, 40085280, 36076752, 32068224, 28059696, 24051168, 20042640, 16034112, 12025584,
  8017056, 4008528, 0]

private def u130 : List Nat :=
[0, 206414561, 412109564, 617085015, 821340918, 1024877278, 1227694099, 1429791386, 1631169145, 1831827381,
  2031766100, 2230985307, 2429485010, 2627265214, 2824325927, 3020667155, 3216288905, 3411191185, 3605374002, 3798837364,
  3991581278, 4183605753, 4374910796, 4565496415, 4755362618, 4944509414, 5132936810, 5320644814, 5507633435, 5693902680,
  5879452558, 6064283076, 6248394241, 6431786061, 6614458544, 6796411696, 6977645523, 7158160032, 7337955229, 7517031119,
  7695387707, 7873024997, 8049942993, 8226141698, 8401621115, 8576381245, 8750422090, 8923743649, 9096345921, 9268228904,
  9439392595, 9609836989, 9779562081, 9948567863, 10116854327, 10284421463, 10451269258, 10617397699, 10782806771, 10947496457,
  11111466740, 11274717601, 11437249021, 11599060980, 11760153456, 11920526428, 12080179875, 12239113774, 12397328102, 12554822838,
  12711597958, 12867653441, 13022989264, 13177605406, 13331501844, 13484678558, 13637135527, 13788872731, 13939890151, 14090187768,
  14239765564, 14388623522, 14536761627, 14684179863, 14830878216, 14976856674, 15122115224, 15266653856, 15410472560, 15553571328,
  15695950153, 15837609029, 15978547952, 16118766919, 16258265928, 16397044979, 16535104073, 16672443212, 16809062400, 16944961643,
  17080140949, 17214600326, 17348339784, 17481359334, 17613658990, 17745238767, 17876098680, 18006238748, 18135658989, 18264359424,
  18392340075, 18519600965, 18646142119, 18771963562, 18897065322, 19021447426, 19145109905, 19268052788, 19390276108, 19511779897,
  19632564188, 19752629016, 19871974417, 19990600426, 20108507080, 20225694417, 20342162475, 20457911292, 20572940908, 20687251362,
  20800842693, 20913714941, 21025868147, 21137302350, 21248017590, 21358013906, 21467291338, 21575849925, 21683689705, 21790810716,
  21897212995, 22002896579, 22107861502, 22212107799, 22315635503, 22418444645, 22520535255, 22621907361, 22722560990, 22822496167,
  22921712914, 23020211251, 23117991196, 23215052763, 23311395965, 23407020812, 23501927309, 23596115459, 23689585260, 23782336708,
  23874369794, 23965684505, 24056280822, 24146158723, 24235318181, 24323759162, 24411481628, 24498485533, 24584770827, 24670337452,
  24755185343, 24839314428, 24922724626, 25005415850, 25087388003, 25168640978, 25249174659, 25328988920, 25408083624, 25486458622,
  25564113752, 25641048840, 25717263698, 25792758121, 25867531889, 25941584763, 26014916523, 26087526968, 26159415913, 26230583189,
  26301028644, 26370752141, 26439753564, 26508032808, 26575589782, 26642424410, 26708536630, 26773926393, 26838593664, 26902538421,
  26965760654, 27028260365, 27090037567, 27151092286, 27211424557, 27271034427, 27329921954, 27388087203, 27445530250, 27502251181,
  27558250089, 27613527076, 27668082252, 27721915734, 27775027647, 27827418123, 27879087300, 27930035323, 27980262343, 28029768515,
  28078554000, 28126618964, 28173963577, 28220588014, 28266492452, 28311677073, 28356142066, 28399887634, 28442913979, 28485221307,
  28526809823, 28567679733, 28607831243, 28647264560, 28685979888, 28723977437, 28761257415, 28797820028, 28833665479, 28868793969,
  28903205696, 28936900855, 28969879637, 29002142229, 29033688814, 29064519570, 29094634671, 29124034285, 29152718574, 29180687694,
  29207941795, 29234481023, 29260305518, 29285415410, 29309810822, 29333491867, 29356458649, 29378711264, 29400249796, 29421074320,
  29441184899, 29460581584, 29479264415, 29497233420, 29514488613, 29531029995, 29546857554, 29561971265, 29576371084, 29590056954,
  29603028800, 29615286531, 29626830039, 29637659195, 29647773855, 29657173852, 29665859000, 29673829092, 29681083899, 29687623170,
  29693446629, 29698553976, 29702944885, 29706619004, 29709575953, 29711815325, 29713336681, 29714139554, 29714223443, 29713587814,
  29712232098, 29710155689, 29707357943, 29703838174, 29699595656, 29694629617, 29688939241, 29682523662, 29675381963, 29667513173,
  29658916264, 29649590147, 29639533667, 29628745603, 29617224658, 29604969458, 29591978544, 29578250364, 29563783267, 29548575492,
  29532625158, 29515930248, 29498488592, 29480297846, 29461355456, 29441663544, 29421224278, 29400039706, 29378111715, 29355442237,
  29332033168, 29307887087, 29283005212, 29257389370, 29231041350, 29203962904, 29176155747, 29147621556, 29118361972, 29088378597,
  29057672951, 29026246561, 28994100918, 28961237474, 28927657645, 28893362806, 28858354249, 28822633275, 28786201146, 28749059086,
  28711208281, 28672649828, 28633384835, 28593414372, 28552739468, 28511361113, 28469280258, 28426497813, 28383014649, 28338831542,
  28293949282, 28248368618, 28202090257, 28155114865, 28107443066, 28059076117, 28010015790, 27960262451, 27909816535, 27858678319,
  27806848034, 27754325986, 27701112316, 27647207120, 27592611177, 27537324483, 27481346986, 27424678586, 27367319135, 27309268435,
  27250526238, 27191092378, 27130966504, 27070148212, 27008637046, 26946432635, 26883534412, 26819941755, 26755654130, 26690670798,
  26624991406, 26558615243, 26491541385, 26423768846, 26355296577, 26286123464, 26216248487, 26145670395, 26074387869, 26002399518,
  25929703878, 25856299585, 25782185021, 25707358492, 25631818221, 25555562613, 25478589862, 25400897671, 25322484074, 25243346916,
  25163483773, 25082892438, 25001570259, 24919514878, 24836723380, 24753193038, 24668920924, 24583903971, 24498139015, 24411622728,
  24324351613, 24236322053, 24147530279, 24057972361, 23967644218, 23876541550, 23784660061, 23691995061, 23598541652, 23504294715,
  23409248896, 23313398589, 23216737923, 23119260739, 23020960576, 22921830642, 22821863879, 22721052730, 22619389222, 22516864927,
  22413470916, 22309197708, 22204035215, 22097972668, 21990998570, 21883100503, 21774265061, 21664477693, 21553722502, 21441982003,
  21329236753, 21215464909, 21100641561, 20984737011, 20868356813, 20751508889, 20634179860, 20516350741, 20398029474, 20279213179,
  20159992551, 20040193289, 19919895679, 19799096710, 19677793329, 19555982440, 19433660905, 19310825543, 19187473127, 19063594483,
  18939192198, 18814262903, 18688803182, 18562809567, 18436278538, 18309200334, 18181577527, 18053406435, 17924683333, 17795404413,
  17665559353, 17535150712, 17404174526, 17272626739, 17140503243, 17007799863, 16874512356, 16740636405, 16606160696, 16471087702,
  16335412886, 16199131628, 16062239228, 15924730905, 15786689565, 15648183586, 15509031629, 15369243307, 15228798341, 15087691231,
  14945931764, 14803498852, 14660386701, 14516684429, 14372290842, 14227199760, 14081404907, 13934899846, 13787678021, 13639732754,
  13491074343, 13341678626, 13191538481, 13040646592, 12889013513, 12736613565, 12583438958, 12429500399, 12274770951, 12119299807,
  11963040108, 11805963599, 11648061274, 11489323855, 11329741846, 11169326357, 11008046477, 10845891924, 10682852158, 10518916298,
  10354095656, 10188356217, 10021686126, 9854073194, 9685539163, 9516054883, 9345554971, 9174079975, 9001603423, 8828088200,
  8653560165, 8477959158, 8301320603, 8123570104, 7944728863, 7764768088, 7583666957, 7401409559, 7217971621, 7033327666,
  6847458796, 6660341377, 6471950910, 6282263669, 6091247345, 5898897900, 5705160004, 5510001829, 5313389815, 5115288229,
  4915658876, 4714461977, 4511653976, 4307189448, 4101019054, 3893101348, 3683364466, 3471746609, 3258180750, 3042593366,
  2824903768, 2605023530, 2382854092, 2158289892, 1931199836, 1701442960, 1468857160, 1233252852, 994407514, 752049486,
  505846989, 255379558, 0]

private def c169_out : List Nat :=
[0, 189903736, 379163556, 567779131, 755750134, 943076239, 1129757121, 1315792458, 1501181929, 1685925215,
  1870021999, 2053471966, 2236274802, 2418430195, 2599937835, 2780797415, 2961008628, 3140571170, 3319484739, 3497749035,
  3675363760, 3852328617, 4028643312, 4204307552, 4379321047, 4553683509, 4727394652, 4900454191, 5072861844, 5244617330,
  5415720371, 5586170691, 5755968015, 5925112070, 6093602585, 6261439292, 6428621923, 6595150213, 6761023898, 6926242717,
  7090806410, 7254714718, 7417967385, 7580564155, 7742504775, 7903788993, 8064416559, 8224387224, 8383700741, 8542356863,
  8700355346, 8857695946, 9014378421, 9170402531, 9325768035, 9480474695, 9634522272, 9787910530, 9940639233, 10092708146,
  10244117035, 10394865666, 10544953806, 10694381223, 10843147684, 10991252958, 11138696813, 11285479019, 11431599344, 11577057558,
  11721853429, 11865986726, 12009457218, 12152264673, 12294408858, 12435889541, 12576706488, 12716859465, 12856348236, 12995172565,
  13133332214, 13270826944, 13407656514, 13543820682, 13679319205, 13814151836, 13948318327, 14081818427, 14214651884, 14346818442,
  14478317842, 14609149822, 14739314117, 14868810458, 14997638572, 15125798183, 15253289009, 15380110764, 15506263157, 15631745891,
  15756558663, 15880701164, 16004173079, 16126974085, 16249103851, 16370562037, 16491348295, 16611462266, 16730903602, 16849671966,
  16967767033, 17085188487, 17201936022, 17318009342, 17433408164, 17548132211, 17662181217, 17775554924, 17888253084, 18000275456,
  18111621810, 18222291922, 18332285578, 18441602571, 18550242703, 18658205781, 18765491622, 18872100049, 18978030892, 19083283988,
  19187859180, 19291756318, 19394975258, 19497515861, 19599377995, 19700561533, 19801066354, 19900892341, 20000039382, 20098507371,
  20196296206, 20293405789, 20389836027, 20485586830, 20580658111, 20675049789, 20768761784, 20861794020, 20954146428, 21045818946,
  21136811514, 21227124075, 21316756574, 21405708955, 21493981166, 21581573155, 21668484870, 21754716263, 21840267287, 21925137895,
  22009328039, 22092837670, 22175666739, 22257815197, 22339282993, 22420070075, 22500176390, 22579601883, 22658346496, 22736410171,
  22813792846, 22890494457, 22966514937, 23041854218, 23116512229, 23190488894, 23263784134, 23336397865, 23408329999, 23479580443,
  23550149099, 23620035864, 23689240627, 23757763274, 23825603682, 23892761723, 23959237262, 24025030156, 24090140255, 24154567401,
  24218311428, 24281372160, 24343749413, 24405442992, 24466452693, 24526778301, 24586419592, 24645376328, 24703648260, 24761235127,
  24818136655, 24874352558, 24929882534, 24984726268, 25038883428, 25092353668, 25145136626, 25197231921, 25248639155, 25299357911,
  25349387755, 25398728230, 25447378859, 25495339143, 25542608558, 25589186556, 25635072564, 25680265981, 25724766179, 25768572499,
  25811684251, 25854100712, 25895821123, 25936844688, 25977170571, 26016797894, 26055725732, 26093953114, 26131479015, 26168302354,
  26204421988, 26239836706, 26274545223, 26308546171, 26341838089, 26374419406, 26406288426, 26437447058, 26467897554, 26497642315,
  26526683169, 26555021922, 26582660333, 26609600165, 26635843161, 26661391040, 26686245502, 26710408198, 26733880785, 26756664898,
  26778762150, 26800174133, 26820902392, 26840948422, 26860313751, 26878999941, 26897008423, 26914340578, 26930997877, 26946981741,
  26962293599, 26976934999, 26990907268, 27004211684, 27016849530, 27028822128, 27040130718, 27050776518, 27060760726, 27070084518,
  27078749047, 27086755474, 27094104940, 27100798531, 27106837313, 27112222360, 27116954723, 27121035495, 27124465683, 27127246175,
  27129377901, 27130861770, 27131699220, 27131890649, 27131436930, 27130338912, 27128597420, 27126213256, 27123187199, 27119520005,
  27115212406, 27110265076, 27104678699, 27098453936, 27091591423, 27084091772, 27075955572, 27067183348, 27057775640, 27047732960,
  27037055798, 27025744616, 27013799814, 27001221803, 26988010970, 26974167674, 26959692248, 26944584999, 26928846207, 26912476124,
  26895474934, 26877842834, 26859579994, 26840686555, 26821162629, 26801008299, 26780224139, 26758811123, 26736769148, 26714098166,
  26690798011, 26666868485, 26642309448, 26617120638, 26591301759, 26564853044, 26537774126, 26510064603, 26481724039, 26452751963,
  26423147866, 26392911205, 26362041499, 26330538127, 26298400431, 26265627712, 26232219338, 26198174529, 26163492464, 26128172388,
  26092213394, 26055614869, 26018375927, 25980495521, 25941972555, 25902805886, 25862994321, 25822536740, 25781431846, 25739678290,
  25697274666, 25654219515, 25610511451, 25566148897, 25521130213, 25475453697, 25429117787, 25382120756, 25334460501, 25286135172,
  25237142771, 25187481095, 25137148104, 25086141416, 25034458871, 24982097883, 24929056005, 24875330636, 24820919065, 24765818504,
  24710026036, 24653538613, 24596353090, 24538466203, 24479874561, 24420574652, 24360562794, 24299835302, 24238388186, 24176217290,
  24113318283, 24049686650, 23985317675, 23920206433, 23854347772, 23787736299, 23720366362, 23652232095, 23583327242, 23513645217,
  23443179074, 23371921474, 23299864640, 23227000319, 23153319720, 23078813477, 23003471502, 22927282928, 22850235989, 22772317861,
  22693514470, 22613810205, 22533187564, 22451626618, 22369103345, 22286190531, 22202948015, 22119403043, 22035461193, 21951120663,
  21866375365, 21781227723, 21695675878, 21609717949, 21523352037, 21436571833, 21349379789, 21261773945, 21173752318, 21085312907,
  20996449167, 20907154468, 20817435852, 20727300446, 20636727639, 20545710572, 20454265792, 20362386408, 20270074958, 20177353133,
  20084185157, 19990563886, 19896491812, 19801976362, 19707005331, 19611576289, 19515686768, 19419334290, 19322516335, 19225235457,
  19127489108, 19029269534, 18930574079, 18831405331, 18731760601, 18631647810, 18531053575, 18429958910, 18328371753, 18226289221,
  18123802006, 18020735805, 17917170902, 17813104281, 17708532887, 17603453621, 17497863342, 17391758865, 17285136961, 17177988451,
  17070315920, 16962115995, 16853385257, 16744120234, 16634317404, 16523967000, 16413071591, 16301627492, 16189630974, 16077078225,
  15963958918, 15850275609, 15736024330, 15621201020, 15505801567, 15389821792, 15273257446, 15156104209, 15038350761, 14919999572,
  14801046098, 14681485715, 14561313718, 14440525320, 14319203422, 14197416397, 14074982900, 13951912539, 13828185028, 13703794861,
  13578751819, 13453034808, 13326638028, 13199650589, 13071971292, 12943593949, 12814512277, 12684719831, 12554210048, 12422976242,
  12291028704, 12158343262, 12024912787, 11890729954, 11755805309, 11620113163, 11483645716, 11346413666, 11208390066, 11069624099,
  10930068894, 10789696186, 10648496957, 10506461918, 10363581561, 10219866983, 10075287260, 9929832097, 9783490939, 9636252891,
  9488129250, 9339085986, 9189111227, 9038192768, 8886352333, 8733560753, 8579752627, 8424968483, 8269181828, 8112355525,
  7954515411, 7795601301, 7635648595, 7474582872, 7312425304, 7149147072, 6984727321, 6819150110, 6652391131, 6484424871,
  6315232394, 6144790025, 5973073221, 5800058212, 5625712637, 5450032407, 5272962134, 5094469929, 4914522166, 4733083041,
  4550114280, 4365576019, 4179424610, 3991614525, 3802096312, 3610828400, 3417738784, 3222765507, 3025841363, 2826892625,
  2625838367, 2422589888, 2217048301, 2009107655, 1798636379, 1585492910, 1369514378, 1150510175, 928256347, 702479086,
  472843031, 238920554, 0]

private def c170_out : List Nat :=
[0, 173251502, 345901774, 517950814, 689398618, 860245184, 1030490508, 1200134588, 1369177420, 1537619001,
  1705459327, 1872698393, 2039336196, 2205372730, 2370807990, 2535641971, 2699874666, 2863506067, 3026536167, 3188964957,
  3350792428, 3512018569, 3672643369, 3832666816, 3992088896, 4150909594, 4309128894, 4466746779, 4623763230, 4780178227,
  4935991748, 5091203769, 5245814265, 5399823209, 5553230571, 5706036320, 5858240423, 6009842844, 6160843545, 6311242486,
  6461039623, 6610234910, 6758828298, 6906819736, 7054209169, 7200996538, 7347181782, 7492764836, 7637745630, 7782124092,
  7925900144, 8069073705, 8211644690, 8353613007, 8494978561, 8635741252, 8775900973, 8915457612, 9054411050, 9192761164,
  9330507822, 9467650885, 9604190208, 9740125636, 9875457006, 10010184146, 10144306893, 10277825093, 10410738604, 10543047296,
  10674751047, 10805849745, 10936343284, 11066231569, 11195514511, 11324192030, 11452264053, 11579730515, 11706591359, 11832846534,
  11958495997, 12083539712, 12207977649, 12331809786, 12455036106, 12577656599, 12699671261, 12821080094, 12941883106, 13062080311,
  13181671728, 13300657384, 13419037310, 13536811542, 13653980121, 13770543094, 13886500512, 14001852430, 14116598908, 14230740011,
  14344275806, 14457206366, 14569531767, 14681252089, 14792367416, 14902877834, 15012783435, 15122084312, 15230780563, 15338872287,
  15446359588, 15553242570, 15659521344, 15765196020, 15870266711, 15974733532, 16078596600, 16181856034, 16284511954, 16386564483,
  16488013745, 16588859866, 16689102971, 16788743188, 16887780646, 16986215474, 17084047802, 17181277761, 17277905482, 17373931096,
  17469354735, 17564176530, 17658396612, 17752015112, 17845032161, 17937447889, 18029262425, 18120475898, 18211088436, 18301100165,
  18390511210, 18479321695, 18567531742, 18655141472, 18742151004, 18828560455, 18914369942, 18999579587, 19084189507, 19168199818,
  19251610632, 19334422057, 19416634199, 19498247159, 19579261035, 19659675923, 19739491916, 19818709102, 19897327564, 19975347380,
  20052768624, 20129591364, 20205815663, 20281441579, 20356469164, 20430898464, 20504729519, 20577962364, 20650597026, 20722633527,
  20794071882, 20864912100, 20935154184, 21004798129, 21073843923, 21142291545, 21210140965, 21277392147, 21344045045, 21410099604,
  21475555760, 21540413440, 21604672561, 21668333030, 21731394744, 21793857588, 21855721439, 21916986162, 21977651610, 22037717624,
  22097184034, 22156050655, 22214317291, 22271983731, 22329049753, 22385515118, 22441379575, 22496642855, 22551304676, 22605364739,
  22658822729, 22711678312, 22763931139, 22815580841, 22866627030, 22917069300, 22966907223, 23016140351, 23064768215, 23112790322,
  23160206156, 23207015177, 23253216819, 23298810489, 23343795567, 23388171402, 23431937315, 23475092594, 23517636495, 23559568236,
  23600887001, 23641591932, 23681682131, 23721156656, 23760014517, 23798254675, 23835876036, 23872877449, 23909257698, 23945015500,
  23980149495, 24014658239, 24048540193, 24081793709, 24114417008, 24146411516, 24177778641, 24208520133, 24238637893, 24268133256,
  24297007538, 24325262011, 24352897955, 24379916630, 24406319279, 24432107125, 24457281348, 24481843134, 24505793652, 24529134052,
  24551865466, 24573988979, 24595505633, 24616416504, 24636722703, 24656425214, 24675524975, 24694023016, 24711920320, 24729217879,
  24745916807, 24762018000, 24777522309, 24792430593, 24806743749, 24820462599, 24833587944, 24846120567, 24858061231, 24869410680,
  24880169669, 24890338933, 24899919157, 24908911007, 24917315160, 24925132273, 24932363046, 24939008096, 24945067925, 24950543078,
  24955434081, 24959741989, 24963466826, 24966609089, 24969169253, 24971147773, 24972545083, 24973361596, 24973597704, 24973253777,
  24972330129, 24970827089, 24968744962, 24966084031, 24962844559, 24959026786, 24954630892, 24949657072, 24944105498, 24937976319,
  24931269661, 24923985588, 24916124178, 24907685487, 24898669546, 24889076362, 24878905916, 24868158165, 24856833041, 24844930410,
  24832450153, 24819392124, 24805756153, 24791542041, 24776749563, 24761378983, 24745430966, 24728905105, 24711801054, 24694118348,
  24675856492, 24657015054, 24637593477, 24617591176, 24597008093, 24575843574, 24554096933, 24531767451, 24508854376, 24485356920,
  24461274263, 24436605648, 24411350182, 24385506934, 24359074936, 24332053288, 24304440943, 24276236816, 24247439890, 24218048996,
  24188063261, 24157481541, 24126302534, 24094524891, 24062147216, 24029168067, 23995586075, 23961399697, 23926607339, 23891207353,
  23855198038, 23818577768, 23781344728, 23743497043, 23705032778, 23665950136, 23626247160, 23585921519, 23544971134, 23503393783,
  23461187039, 23418348640, 23374875985, 23330766695, 23286017968, 23240627142, 23194591402, 23147907828, 23100573421, 23052585058,
  23003939485, 22954633354, 22904663199, 22854025429, 22802716334, 22750732037, 22698068659, 22644722017, 22590687766, 22535961389,
  22480538185, 22424413255, 22367581494, 22310037571, 22251775918, 22192790709, 22133075908, 22072625091, 22011431508, 21949488051,
  21886787223, 21823321093, 21759081255, 21694058772, 21628244136, 21561627120, 21494196726, 21425941061, 21356847181, 21286900902,
  21216086512, 21144386419, 21071780618, 20998245037, 20924321655, 20850008732, 20775366107, 20700421026, 20625079067, 20549338428,
  20473193021, 20396645270, 20319693316, 20242335278, 20164569257, 20086388944, 20007796791, 19928790838, 19849369102, 19769529582,
  19689265733, 19608570925, 19527452200, 19445916685, 19363943769, 19281526593, 19198681704, 19115402211, 19031690652, 18947568718,
  18863000633, 18777979253, 18692507070, 18606591511, 18520220371, 18433391220, 18346101590, 18258349003, 18170130939, 18081449952,
  17992303494, 17902683811, 17812588247, 17722019390, 17630974551, 17539461651, 17447467307, 17354972533, 17261985267, 17168502626,
  17074615302, 16980148992, 16885183980, 16789717250, 16693745747, 16597266372, 16500275984, 16402771398, 16304749385, 16206200766,
  16107128126, 16007528093, 15907397246, 15806732114, 15705529175, 15603778662, 15501483144, 15398638936, 15295242309, 15191289451,
  15086770035, 14981686617, 14876035229, 14769811810, 14663012248, 14555632364, 14447667909, 14339114563, 14229961006, 14120209708,
  14009856125, 13898895633, 13787323527, 13675135020, 13562413013, 13449225879, 13335392273, 13220921803, 13105794183, 12990003907,
  12873560756, 12756443636, 12638646747, 12520259199, 12401179793, 12281402341, 12160920560, 12039728005, 11917818113, 11795184198,
  11671836551, 11547751001, 11422920417, 11297337475, 11171012721, 11043920466, 10916052910, 10787420751, 10657997042, 10527830966,
  10396875652, 10265102835, 10132503497, 9999068349, 9864787883, 9729673196, 9593693364, 9456838092, 9319096825, 9180458668,
  9040934918, 8900491545, 8759116677, 8616798109, 8473557565, 8329365876, 8184157641, 8037973388, 7890786624, 7742560212,
  7593319989, 7443005770, 7291652955, 7139187123, 6985629446, 6830951105, 6675131245, 6518153925, 6359994837, 6200628468,
  6040035882, 5878193404, 5715076491, 5550661373, 5384915689, 5217835350, 5049364968, 4879472654, 4708124782, 4535285548,
  4360916678, 4184978308, 4007426790, 3828216596, 3647298274, 3464630253, 3280140528, 3093767142, 2905442889, 2715094042,
  2522639675, 2327991087, 2131049391, 1931708636, 1729837251, 1525293673, 1317915032, 1107510720, 893856783, 676679413,
  455643249, 230320663, 0]

private def c171_out : List Nat :=
[0, 172058308, 343520025, 514385158, 684653714, 854325699, 1023401119, 1191879979, 1359762285, 1527048042,
  1693737254, 1859829925, 2025326059, 2190225657, 2354528722, 2518235255, 2681345256, 2843858725, 3005775660, 3167096058,
  3327819916, 3487947228, 3647477989, 3806412191, 3964749826, 4122490883, 4279635351, 4436183216, 4592134463, 4747489075,
  4902247034, 5056408318, 5209972905, 5362940771, 5515311887, 5667086225, 5818263752, 5968844434, 6118828233, 6268215110,
  6417005021, 6565197920, 6712793758, 6859792482, 7006194036, 7151998360, 7297205390, 7441815058, 7585827293, 7729242018,
  7872059152, 8014278610, 8155900301, 8296924129, 8437349993, 8577177785, 8716407392, 8855038694, 8993071564, 9130505869,
  9267341467, 9403578208, 9539215934, 9674254477, 9808693679, 9942533389, 10075773469, 10208413792, 10340454240, 10471894702,
  10602735076, 10732975268, 10862615191, 10991654766, 11120093922, 11247932595, 11375170728, 11501808271, 11627845181, 11753281421,
  11878116962, 12002351780, 12125985858, 12249019185, 12371451756, 12493283571, 12614514636, 12735144963, 12855174569, 12974603479,
  13093431721, 13211659328, 13329286339, 13446312796, 13562738748, 13678564246, 13793789346, 13908414109, 14022438598, 14135862881,
  14248687031, 14360911122, 14472535233, 14583559446, 14693983847, 14803808524, 14913033570, 15021659078, 15129685146, 15237111872,
  15343939361, 15450167718, 15555797049, 15660827462, 15765259067, 15869091977, 15972326306, 16074962170, 16176999685, 16278438969,
  16379280142, 16479523323, 16579168634, 16678216197, 16776666134, 16874518568, 16971773622, 17068431419, 17164492083, 17259955737,
  17354822504, 17449092507, 17542765869, 17635842711, 17728323154, 17820207318, 17911495322, 18002187284, 18092283320, 18181783546,
  18270688075, 18358997018, 18446710486, 18533828586, 18620351428, 18706279123, 18791611780, 18876349505, 18960492401, 19044040568,
  19126994101, 19209353093, 19291117632, 19372287806, 19452863698, 19532845386, 19612232944, 19691026441, 19769225941, 19846831503,
  19923843181, 20000261023, 20076085072, 20151315365, 20225951934, 20299994803, 20373443991, 20446299510, 20518561366, 20590229559,
  20661304082, 20731784922, 20801672058, 20870965459, 20939665088, 21007770899, 21075282837, 21142200839, 21208524832, 21274254734,
  21339390453, 21403931888, 21467878928, 21531231450, 21593989322, 21656152402, 21717720533, 21778693550, 21839071273, 21898853511,
  21958040060, 22016630701, 22074625205, 22132023326, 22188824804, 22245029365, 22300636719, 22355646561, 22410058568, 22463872402,
  22517087705, 22569704103, 22621721202, 22673138590, 22723955833, 22774172479, 22823788052, 22872802056, 22921213969, 22969023247,
  23016229319, 23062831588, 23108829430, 23154222192, 23199009191, 23243189712, 23286763007, 23329728294, 23372084754, 23413831528,
  23454967718, 23495492380, 23535404524, 23574703111, 23613387049, 23651455188, 23688906315, 23725739149, 23761952334, 23797544431,
  23832513906, 23866859119, 23900578298, 23933672847, 23966144150, 23997993575, 24029222830, 24059833773, 24089827699, 24119205884,
  24147969563, 24176119976, 24203658346, 24230585877, 24256903755, 24282613123, 24307715131, 24332210911, 24356101577, 24379388224,
  24402071903, 24424153620, 24445634416, 24466515368, 24486797426, 24506481494, 24525568568, 24544059598, 24561955542, 24579257481,
  24595966279, 24612082755, 24627607735, 24642542086, 24656886598, 24670642042, 24683809169, 24696388713, 24708381388, 24719787918,
  24730609010, 24740845319, 24750497483, 24759566149, 24768051947, 24775955548, 24783277541, 24790018400, 24796178644, 24801758772,
  24806759809, 24811181756, 24815025084, 24818290242, 24820977659, 24823087743, 24824620883, 24825577446, 24825957777, 24825762167,
  24824990919, 24823644315, 24821722616, 24819226061, 24816154866, 24812509189, 24808289203, 24803495058, 24798126880, 24792184774,
  24785668783, 24778578965, 24770915354, 24762677960, 24753866770, 24744481745, 24734522823, 24723989916, 24712882870, 24701201548,
  24688945786, 24676115394, 24662710155, 24648729827, 24634174652, 24619045273, 24603341267, 24587062269, 24570207800, 24552777349,
  24534770467, 24516186584, 24497025098, 24477285933, 24456968422, 24436071864, 24414595527, 24392538644, 24369900416, 24346680009,
  24322876653, 24298489442, 24273517433, 24247959646, 24221815169, 24195082945, 24167761877, 24139850937, 24111348945, 24082255017,
  24052567999, 24022286578, 23991409398, 23959935054, 23927862095, 23895189143, 23861914648, 23828037008, 23793554569, 23758465622,
  23722768536, 23686461489, 23649542601, 23612009931, 23573861677, 23535095876, 23495710195, 23455702552, 23415070721, 23373812272,
  23331924941, 23289406125, 23246253444, 23202464095, 23158035417, 23112964594, 23067248706, 23020884757, 22973869626, 22926200061,
  22877872718, 22828884134, 22779230723, 22728908782, 22677914439, 22626243821, 22573892754, 22520856901, 22467131756, 22412712628,
  22357594630, 22301772670, 22245241432, 22187995364, 22130028657, 22071335293, 22011908868, 21951742653, 21890829567, 21829162137,
  21766732461, 21703532166, 21639552348, 21574783536, 21509215545, 21442837422, 21375637325, 21307602367, 21238718426, 21168969863,
  21098339168, 21026806432, 20954347702, 20881502903, 20808270303, 20734648162, 20660696319, 20586442019, 20511790842, 20436740985,
  20361286359, 20285429390, 20209168218, 20132500962, 20055425723, 19977936192, 19900034821, 19821719650, 19742988696, 19663839958,
  19584266891, 19504262864, 19423834921, 19342990188, 19261708053, 19179981658, 19097827551, 19015238839, 18932218062, 18848786910,
  18764909607, 18680579009, 18595797608, 18510572831, 18424892473, 18338754104, 18252155255, 18165093450, 18077566168, 17989575963,
  17901120287, 17812191386, 17722786604, 17632908529, 17542554472, 17451732354, 17360428792, 17268624800, 17176328316, 17083536457,
  16990339915, 16896564387, 16802290157, 16707514209, 16612233487, 16516444894, 16420145288, 16323331484, 16226000253, 16128142416,
  16029760557, 15930851305, 15831411240, 15731436890, 15630924732, 15529865001, 15428260265, 15326106839, 15223400994, 15120138918,
  15016310284, 14911917648, 14806957042, 14701424405, 14595315625, 14488626522, 14381352849, 14273490285, 14165027510, 14055966993,
  13946304191, 13836034481, 13725153157, 13613655432, 13501624207, 13389127855, 13275985031, 13162205343, 13047768505, 12932669011,
  12816916642, 12700490304, 12583384197, 12465687431, 12347298807, 12228212137, 12108421138, 11987919365, 11866700255, 11744757122,
  11622100257, 11498705488, 11374565686, 11249673526, 11124039554, 10997638081, 10870461307, 10742519930, 10613787003, 10484311709,
  10354047177, 10222965142, 10091056586, 9958312220, 9824722536, 9690298631, 9555009580, 9418845089, 9281794604, 9143847229,
  9005014261, 8865261670, 8724577584, 8582949798, 8440400036, 8296899129, 8152381676, 8006888205, 7860392222, 7712856592,
  7564307151, 7414683714, 7264021681, 7112246630, 6959379735, 6805392176, 6650263098, 6493976560, 6336508254, 6177832667,
  6017930863, 5856779167, 5694353036, 5530628700, 5365573798, 5199184241, 5031404641, 4862203108, 4691546018, 4519397565,
  4345719477, 4170471889, 3993611153, 3815091741, 3634864201, 3452886961, 3269088018, 3083405414, 2895771943, 2706113877,
  2514350292, 2320392485, 2124141571, 1925491598, 1724310995, 1520458199, 1313770340, 1104056810, 891093655, 674607067,
  454261685, 229629881, 0]

private def c172_m0 : List Nat :=
[0, 170452220, 340313390, 509583531, 678262666, 846350816, 1013848002, 1180754244, 1347069561, 1512793971,
  1677927492, 1842470141, 2006421933, 2169782884, 2332553007, 2494732314, 2656320817, 2817318525, 2977725447, 3137541591,
  3296766962, 3455401564, 3613445399, 3770898468, 3927760770, 4084032302, 4239713059, 4394803034, 4549302218, 4703210599,
  4856528163, 5009254894, 5161390773, 5312935778, 5463889885, 5614253066, 5764025292, 5913206528, 6061796738, 6209795881,
  6357203914, 6504020789, 6650246454, 6795880854, 6940923930, 7085375616, 7229235844, 7372504541, 7515181627, 7657267018,
  7798760625, 7939662352, 8079972098, 8219689755, 8358815207, 8497348333, 8635289003, 8772637079, 8909392414, 9045554853,
  9181124248, 9316100461, 9450483362, 9584272830, 9717468753, 9850071031, 9982079573, 10113494293, 10244315115, 10374541968,
  10504174790, 10633213526, 10761658126, 10889508549, 11016764760, 11143426730, 11269494436, 11394967863, 11519847000, 11644131842,
  11767822391, 11890918653, 12013420641, 12135328373, 12256641871, 12377361163, 12497486282, 12617017268, 12735954163, 12854297015,
  12972045876, 13089200803, 13205761856, 13321729099, 13437102601, 13551882433, 13666068671, 13779661393, 13892660682, 14005066623,
  14116879304, 14228098817, 14338725256, 14448758718, 14558199303, 14667047113, 14775302253, 14882964829, 14990034952, 15096512733,
  15202398284, 15307691719, 15412393154, 15516502707, 15620020496, 15722946641, 15825281263, 15927024484, 16028176427, 16128737215,
  16228706972, 16328085823, 16426873893, 16525071307, 16622678189, 16719694665, 16816120859, 16911956896, 17007202900, 17101858994,
  17195925301, 17289401942, 17382289038, 17474586709, 17566295074, 17657414250, 17747944352, 17837885494, 17927237788, 18016001344,
  18104176270, 18191762672, 18278760657, 18365170334, 18450991809, 18536225186, 18620870564, 18704928040, 18788397706, 18871279652,
  18953573961, 19035280718, 19116400001, 19196931885, 19276876440, 19356233730, 19435003815, 19513186749, 19590782581, 19667791355,
  19744213109, 19820047874, 19895295677, 19969956537, 20044030468, 20117517476, 20190417562, 20262730720, 20334456938, 20405596196,
  20476148467, 20546113715, 20615491896, 20684282959, 20752486842, 20820103477, 20887132784, 20953574674, 21019429050, 21084695805,
  21149374820, 21213465967, 21276969107, 21339884091, 21402210757, 21463948932, 21525098431, 21585659056, 21645630596, 21705012828,
  21763805514, 21822008403, 21879621228, 21936643709, 21993075550, 22048916440, 22104166050, 22158824034, 22212890031, 22266363659,
  22319244520, 22371532195, 22423226245, 22474326212, 22524831616, 22574741954, 22624056700, 22672775304, 22720897192, 22768421762,
  22815348385, 22861676404, 22907405131, 22952533849, 22997061806, 23040988217, 23084312260, 23127033074, 23169149757, 23210661365,
  23251566906, 23291865340, 23331555575, 23370636460, 23409106783, 23446965265, 23484210551, 23520841206, 23556855699, 23592252394,
  23627029527, 23661188465, 23694730557, 23727657135, 23759969513, 23791669345, 23822758434, 23853238023, 23883109338, 23912373562,
  23941031885, 23969085481, 23996535504, 24023383091, 24049629336, 24075275341, 24100322189, 24124770947, 24148622663, 24171878342,
  24194538943, 24216605461, 24238078927, 24258960246, 24279250277, 24298949972, 24318060236, 24336581984, 24354516252, 24371863862,
  24388625588, 24404802217, 24420394572, 24435403401, 24449829434, 24463673382, 24476935938, 24489617776, 24501719581, 24513242018,
  24524185705, 24534551240, 24544339232, 24553550272, 24562184993, 24570243947, 24577727572, 24584636349, 24590970740, 24596731732,
  24601919293, 24606533857, 24610575838, 24614045631, 24616943609, 24619270126, 24621025515, 24622210088, 24622824103, 24622867829,
  24622341516, 24621245393, 24619579665, 24617344518, 24614540079, 24611166489, 24607223866, 24602712308, 24597631888, 24591982620,
  24585764532, 24578977628, 24571621890, 24563697276, 24555203719, 24546141128, 24536509388, 24526308318, 24515537753, 24504197502,
  24492287349, 24479807052, 24466756341, 24453135431, 24438944933, 24424184400, 24408853444, 24392951560, 24376478215, 24359432935,
  24341815128, 24323624169, 24304859957, 24285521803, 24265608985, 24245120749, 24224056308, 24202414842, 24180195496, 24157397480,
  24134019868, 24110061699, 24085521973, 24060399759, 24034693981, 24008403525, 23981527344, 23954064242, 23926013315, 23897373392,
  23868143145, 23838321200, 23807906138, 23776896493, 23745290871, 23713087708, 23680285388, 23646882243, 23612876552, 23578266669,
  23543050760, 23507226934, 23470793237, 23433747856, 23396088816, 23357813776, 23318920642, 23279407179, 23239270950, 23198509680,
  23157120760, 23115101800, 23072449993, 23029162670, 22985237010, 22940670087, 22895458901, 22849600326, 22803091108, 22755927900,
  22708107237, 22659625532, 22610479081, 22560664013, 22510176456, 22459012237, 22407167024, 22354636314, 22301415421, 22247499464,
  22192883360, 22137561801, 22081529244, 22024779893, 21967307742, 21909106402, 21850169161, 21790488955, 21730058333, 21668869417,
  21606913858, 21544182781, 21480666747, 21416355607, 21351238447, 21285303471, 21218537842, 21150927497, 21082456861, 21013108502,
  20942862601, 20871695318, 20800143671, 20728205954, 20655880436, 20583165377, 20510120616, 20436773399, 20363029305, 20288886531,
  20214338988, 20139389101, 20064035011, 19988274838, 19912106681, 19835524233, 19758529945, 19681121856, 19603297985, 19525056330,
  19446390345, 19367293401, 19287772540, 19207834889, 19127459837, 19046640525, 18965393500, 18883711871, 18801598177, 18719074107,
  18636103886, 18552680370, 18468806051, 18384488356, 18299715080, 18214483793, 18128792027, 18042637304, 17956017104, 17868933982,
  17781385388, 17693363569, 17604865869, 17515894876, 17426447902, 17336532866, 17246136387, 17155239477, 17063850076, 16971965299,
  16879675840, 16786807395, 16693440247, 16599571381, 16505197742, 16410316231, 16314923707, 16219016985, 16122592836, 16025642082,
  15928167306, 15830165137, 15731632154, 15632564887, 15532959812, 15432807164, 15332109511, 15230863168, 15129064406, 15026709412,
  14923787861, 14820302308, 14716248784, 14611623230, 14506421533, 14400639513, 14294272922, 14187317440, 14079761748, 13971608314,
  13862852595, 13753489967, 13643515725, 13532925082, 13421800939, 13310211669, 13197975928, 13085103322, 12971573566, 12857381155,
  12742535869, 12627016614, 12510817589, 12394027906, 12276546364, 12158366776, 12039482859, 11919888168, 11799576140, 11678540090,
  11556790307, 11434302621, 11311069902, 11187084825, 11062357935, 10936863544, 10810593852, 10683559558, 10555733714, 10427165502,
  10297808053, 10167633100, 10036631627, 9904794344, 9772111742, 9638594919, 9504212951, 9368955543, 9232812140, 9095771848,
  8957845963, 8819000455, 8679223452, 8538502748, 8396860068, 8254266244, 8110655873, 7966069485, 7820480585, 7673852037,
  7526209678, 7377493324, 7227738374, 7076870406, 6924910594, 6771830117, 6617608122, 6462228667, 6305667444, 6147898939,
  5988904218, 5828659605, 5667140557, 5504323303, 5340175484, 5174693009, 5007820492, 4839526042, 4669776035, 4498534665,
  4325763660, 4151423155, 3975469502, 3797857172, 3618536715, 3437466558, 3254574697, 3069799176, 2883072787, 2694321804,
  2503465301, 2310414577, 2115070746, 1917327856, 1717054335, 1514108622, 1308327846, 1099521398, 887465326, 671885820,
  452447520, 228722798, 0]

private def c172_out : List Nat :=
[0, 170449191, 340307342, 509574476, 678250614, 846335779, 1013829991, 1180733270, 1347045635, 1512767105,
  1677897697, 1842437429, 2006386316, 2169744373, 2332511613, 2494688049, 2656273693, 2817268554, 2977672641, 3137485961,
  3296708520, 3455340322, 3613381370, 3770831664, 3927691203, 4083959985, 4239638004, 4394725253, 4549221723, 4703127403,
  4856442278, 5009166333, 5161299548, 5312841902, 5463793370, 5614153925, 5763923537, 5913102173, 6061689795, 6209686363,
  6357091834, 6503906160, 6650129289, 6795761166, 6940801731, 7085250920, 7229108664, 7372374890, 7515049518, 7657132465,
  7798623641, 7939522951, 8079830293, 8219545558, 8358668633, 8497199395, 8635137714, 8772483452, 8909236463, 9045396591,
  9180963689, 9315937619, 9450318250, 9584105462, 9717299143, 9849899193, 9981905520, 10113318039, 10244136673, 10374361353,
  10503992015, 10633028605, 10761471073, 10889319378, 11016573485, 11143233365, 11269298995, 11394770359, 11519647447, 11643930255,
  11767618783, 11890713039, 12013213035, 12135118789, 12256430323, 12377147665, 12497270849, 12616799913, 12735734900, 12854075859,
  12971822841, 13088975903, 13205535105, 13321500511, 13436872190, 13551650214, 13665834657, 13779425599, 13892423122, 14004827311,
  14116638255, 14227856044, 14338480773, 14448512540, 14557951444, 14666797588, 14775051076, 14882712014, 14989780513, 15096256684,
  15202140639, 15307432493, 15412132361, 15516240361, 15619756611, 15722681231, 15825014343, 15926756068, 16027906529, 16128465849,
  16228434153, 16327811565, 16426598210, 16524794212, 16622399697, 16719414790, 16815839616, 16911674299, 17006918962, 17101573730,
  17195638724, 17289114067, 17381999879, 17474296280, 17566003389, 17657121323, 17747650197, 17837590125, 17926941219, 18015703589,
  18103877344, 18191462589, 18278459430, 18364867977, 18450688336, 18535920611, 18620564901, 18704621303, 18788089909, 18870970808,
  18953264085, 19034969823, 19116088101, 19196618994, 19276562571, 19355918898, 19434688033, 19512870031, 19590464941, 19667472806,
  19743893665, 19819727549, 19894974484, 19969634490, 20043707580, 20117193761, 20190093033, 20262405390, 20334130821, 20405269306,
  20475820817, 20545785319, 20615162767, 20683953110, 20752156287, 20819772229, 20886800856, 20953242080, 21019095803, 21084361918,
  21149040307, 21213130841, 21276633381, 21339547778, 21401873871, 21463611486, 21524760438, 21585320529, 21645291548, 21704673271,
  21763465462, 21821667868, 21879280224, 21936302249, 21992733647, 22048574106, 22103823298, 22158480877, 22212546482, 22266019731,
  22318900225, 22371187546, 22422881255, 22473980893, 22524485981, 22574396015, 22623710470, 22672428796, 22720550418, 22768074734,
  22815001116, 22861328906, 22907057418, 22952185933, 22996713699, 23040639932, 23083963809, 23126684469, 23168801010, 23210312488,
  23251217912, 23291516241, 23331206383, 23370287187, 23408757441, 23446615866, 23483861108, 23520491730, 23556506202, 23591902889,
  23626680025, 23660838978, 23694381097, 23727307714, 23759620142, 23791320036, 23822409198, 23852888872, 23882760283, 23912024614,
  23940683056, 23968736781, 23996186944, 24023034683, 24049281091, 24074927269, 24099974302, 24124423256, 24148275178, 24171531073,
  24194191901, 24216258657, 24237732371, 24258613949, 24278904250, 24298604225, 24317714779, 24336236827, 24354171405, 24371519335,
  24388281392, 24404458361, 24420051066, 24435060255, 24449486658, 24463330986, 24476593931, 24489276167, 24501378380, 24512901235,
  24523845349, 24534211320, 24543999758, 24553211253, 24561846439, 24569905866, 24577389973, 24584299241, 24590634133, 24596395635,
  24601583714, 24606198805, 24610241322, 24613711659, 24616610191, 24618937270, 24620693230, 24621878383, 24622492985, 24622537308,
  24622011600, 24620916090, 24619250984, 24617016467, 24614212666, 24610839722, 24606897753, 24602386857, 24597307107, 24591658517,
  24585441115, 24578654905, 24571299869, 24563375964, 24554883124, 24545821258, 24536190251, 24525989921, 24515220104, 24503880609,
  24491971219, 24479491692, 24466441759, 24452821634, 24438631928, 24423872195, 24408542045, 24392640975, 24376168451, 24359123999,
  24341507027, 24323316910, 24304553548, 24285216250, 24265304295, 24244816929, 24223753365, 24202112782, 24179894326, 24157097206,
  24133720497, 24109763238, 24085224429, 24060103138, 24034398290, 24008108770, 23981233532, 23953771379, 23925721407, 23897082446,
  23867853167, 23838032196, 23807618114, 23776609455, 23745004826, 23712802661, 23680001345, 23646599211, 23612594537, 23577985677,
  23542770797, 23506948005, 23470515349, 23433471014, 23395813026, 23357539043, 23318646972, 23279134578, 23238999423, 23198239234,
  23156851400, 23114833532, 23072182822, 23028896601, 22984972049, 22940406240, 22895196173, 22849338723, 22802830634, 22755668560,
  22707849037, 22659368478, 22610223178, 22560409266, 22509922869, 22458759816, 22406915774, 22354386240, 22301166528, 22247251757,
  22192636844, 22137316481, 22081285125, 22024536979, 21967066038, 21908865913, 21849929892, 21790250911, 21729821519, 21668633837,
  21606679517, 21543949684, 21480434898, 21416125011, 21351009109, 21285075395, 21218311033, 21150701959, 21082232599, 21012885520,
  20942640904, 20871474910, 20799924552, 20727988124, 20655663895, 20582950125, 20509906653, 20436560725, 20362817920, 20288676435,
  20214130181, 20139181583, 20063828782, 19988069898, 19911903030, 19835321871, 19758328872, 19680922072, 19603099490, 19524859124,
  19446194428, 19367098773, 19287579201, 19207642839, 19127269076, 19046451053, 18965205317, 18883524977, 18801412572, 18718889791,
  18635920859, 18552498632, 18468625602, 18384309196, 18299537209, 18214307211, 18128616734, 18042463300, 17955844389, 17868762556,
  17781215251, 17693194721, 17604698310, 17515728606, 17426282921, 17336369174, 17245973984, 17155078363, 17063690251, 16971806763,
  16879518593, 16786651437, 16693285578, 16599418001, 16505045651, 16410165429, 16314774194, 16218868761, 16122445901, 16025496435,
  15928022948, 15830022068, 15731490374, 15632424396, 15532820610, 15432669250, 15331972886, 15230727832, 15128930359, 15026576654,
  14923656392, 14820172128, 14716119893, 14611495628, 14506295220, 14400514489, 14294149187, 14187194994, 14079640591, 13971488446,
  13862734016, 13753372677, 13643399724, 13532810370, 13421687516, 13310099535, 13197865083, 13084993766, 12971465299, 12857274177,
  12742430180, 12626912213, 12510714477, 12393926083, 12276445830, 12158267531, 12039384903, 11919791501, 11799480762, 11678446001,
  11556697507, 11434211110, 11310979680, 11186995891, 11062270290, 10936777188, 10810508785, 10683475780, 10555651225, 10427084302,
  10297728142, 10167554478, 10036554294, 9904718300, 9772036987, 9638521453, 9504140774, 9368884655, 9232742541, 9095703538,
  8957778942, 8818934723, 8679159009, 8538439594, 8396798203, 8254205668, 8110596586, 7966011486, 7820423875, 7673796616,
  7526155546, 7377440481, 7227686820, 7076820141, 6924861618, 6771782430, 6617561724, 6462183557, 6305623623, 6147856407,
  5988862974, 5828619650, 5667101891, 5504285926, 5340139396, 5174658210, 5007786982, 4839493821, 4669745103, 4498505022,
  4325735306, 4151396089, 3975443724, 3797832683, 3618513515, 3437444647, 3254554075, 3069779843, 2883054743, 2694305049,
  2503449835, 2310400400, 2115057857, 1917316256, 1717044024, 1514099599, 1308320112, 1099514953, 887460170, 671881953,
  452444942, 228721509, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 572 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 442 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99614316 100386520 1000000 tailC_130_1024 442 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 296094349597 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    296094349597 * 772204 ^ 100 ≤ 2 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 572, (runPrimalTours 572 130 1024 100 (gsInitList180 572)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 572) (b := 130) (epsP := 1024) (s_sub_b := 442) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99614316) (bp := 100386520) (p := 772204) (q := 1000000)
    (D := 1000000000) (A := 296094349597) (B := 2) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 572 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 403) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 572 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 402) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 572 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 401) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 572 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 400) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 572 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 400) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 572 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 572 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 572 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 572 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 572 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 572 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 572 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 572 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 170449096 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 572 W14_D_FIN W14_EPS_172 (runCone 572 w14OuterCone c172_out) = 170449096 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 170449096 D24 (1607386 * 1607386) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 572 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 572 572 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 572 572 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 572, (gsSchedUQ24_180 572 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 572 w14OuterStages = (runPrimalTours 572 172 W14_EPS_172 21 (runPrimalTours 572 171 W14_EPS_172 2 (runPrimalTours 572 170 W14_EPS_172 6 (runPrimalTours 572 169 W14_EPS_172 2 (runPrimalTours 572 130 W14_EPS_PRE 100 (gsInitList180 572)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 572 w14OuterStages = (runPrimalTours 572 172 44000 21 (runPrimalTours 572 171 44000 2 (runPrimalTours 572 170 44000 6 (runPrimalTours 572 169 44000 2 (runPrimalTours 572 130 1024 100 (gsInitList180 572)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 572, (runPrimalTours 572 169 44000 2 (runPrimalTours 572 130 1024 100 (gsInitList180 572))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 572, (runPrimalTours 572 170 44000 6 (runPrimalTours 572 169 44000 2 (runPrimalTours 572 130 1024 100 (gsInitList180 572)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 572, (runPrimalTours 572 171 44000 2 (runPrimalTours 572 170 44000 6 (runPrimalTours 572 169 44000 2 (runPrimalTours 572 130 1024 100 (gsInitList180 572))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 572 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 572) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 572) (le_refl 572)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 572) (le_refl 572)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 170449096 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 572 W14_D_FIN W14_EPS_172
            (runCone 572 w14OuterCone (gsSchedUQ24_180 572 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 572 W14_D_FIN W14_EPS_172 (runCone 572 w14OuterCone c172_out) := hmono_n
      _ = 170449096 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((170449096 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1607386 * 1607386 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
