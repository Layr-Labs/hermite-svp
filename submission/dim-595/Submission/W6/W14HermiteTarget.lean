import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 595` Hermite Multiplier (`gamma = 1964841 / 10000 = 196.484100`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x7 -> 171x4 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `177186873` (`gamma_exact = 196.483864 <= 196.484100`).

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
def W14_GAMMA_NUM : Nat := 1964841
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 19 W14_EPS_172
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
[0, 1500377472, 2995703168, 4485977088, 5971199232, 7451369600, 8926488192, 10396555008, 11861570048, 13321533312,
  14776444800, 16226304512, 17671112448, 19110868608, 20545572992, 21975225600, 23399826432, 24819375488, 26233872768, 27643318272,
  29047712000, 30447053952, 31841344128, 33230582528, 34614769152, 35993904000, 37367987072, 38737018368, 40100997888, 41459925632,
  42813801600, 44162625792, 45506398208, 46845118848, 48178787712, 49507404800, 50830970112, 52149483648, 53462945408, 54771355392,
  56074713600, 57373020032, 58666274688, 59954477568, 61237628672, 62515728000, 63788775552, 65056771328, 66319715328, 67577607552,
  68830448000, 70078236672, 71320973568, 72558658688, 73791292032, 75018873600, 76241403392, 77458881408, 78671307648, 79878682112,
  81081004800, 82278275712, 83470494848, 84657662208, 85839777792, 87016841600, 88188853632, 89355813888, 90517722368, 91674579072,
  92826384000, 93973137152, 95114838528, 96251488128, 97383085952, 98509632000, 99631126272, 100747568768, 101858959488, 102965298432,
  104066585600, 105162820992, 106254004608, 107340136448, 108421216512, 109497244800, 110568221312, 111634146048, 112695019008, 113750840192,
  114801609600, 115847327232, 116887993088, 117923607168, 118954169472, 119979680000, 121000138752, 122015545728, 123025900928, 124031204352,
  125031456000, 126026655872, 127016803968, 128001900288, 128981944832, 129956937600, 130926878592, 131891767808, 132851605248, 133806390912,
  134756124800, 135700806912, 136640437248, 137575015808, 138504542592, 139429017600, 140348440832, 141262812288, 142172131968, 143076399872,
  143975616000, 144869780352, 145758892928, 146642953728, 147521962752, 148395920000, 149264825472, 150128679168, 150987481088, 151841231232,
  152689929600, 153533576192, 154372171008, 155205714048, 156034205312, 156857644800, 157676032512, 158489368448, 159297652608, 160100884992,
  160899065600, 161692194432, 162480271488, 163263296768, 164041270272, 164814192000, 165582061952, 166344880128, 167102646528, 167855361152,
  168603024000, 169345635072, 170083194368, 170815701888, 171543157632, 172265561600, 172982913792, 173695214208, 174402462848, 175104659712,
  175801804800, 176493898112, 177180939648, 177862929408, 178539867392, 179211753600, 179878588032, 180540370688, 181197101568, 181848780672,
  182495408000, 183136983552, 183773507328, 184404979328, 185031399552, 185652768000, 186269084672, 186880349568, 187486562688, 188087724032,
  188683833600, 189274891392, 189860897408, 190441851648, 191017754112, 191588604800, 192154403712, 192715150848, 193270846208, 193821489792,
  194367081600, 194907621632, 195443109888, 195973546368, 196498931072, 197019264000, 197534545152, 198044774528, 198549952128, 199050077952,
  199545152000, 200035174272, 200520144768, 201000063488, 201474930432, 201944745600, 202409508992, 202869220608, 203323880448, 203773488512,
  204218044800, 204657549312, 205092002048, 205521403008, 205945752192, 206365049600, 206779295232, 207188489088, 207592631168, 207991721472,
  208385760000, 208774746752, 209158681728, 209537564928, 209911396352, 210280176000, 210643903872, 211002579968, 211356204288, 211704776832,
  212048297600, 212386766592, 212720183808, 213048549248, 213371862912, 213690124800, 214003334912, 214311493248, 214614599808, 214912654592,
  215205657600, 215493608832, 215776508288, 216054355968, 216327151872, 216594896000, 216857588352, 217115228928, 217367817728, 217615354752,
  217857840000, 218095273472, 218327655168, 218554985088, 218777263232, 218994489600, 219206664192, 219413787008, 219615858048, 219812877312,
  220004844800, 220191760512, 220373624448, 220550436608, 220722196992, 220888905600, 221050562432, 221207167488, 221358720768, 221505222272,
  221646672000, 221783069952, 221914416128, 222040710528, 222161953152, 222278144000, 222389283072, 222495370368, 222596405888, 222692389632,
  222783321600, 222869201792, 222950030208, 223025806848, 223096531712, 223162204800, 223222826112, 223278395648, 223328913408, 223374379392,
  223414793600, 223450156032, 223480466688, 223505725568, 223525932672, 223541088000, 223551191552, 223556243328, 223556243328, 223551191552,
  223541088000, 223525932672, 223505725568, 223480466688, 223450156032, 223414793600, 223374379392, 223328913408, 223278395648, 223222826112,
  223162204800, 223096531712, 223025806848, 222950030208, 222869201792, 222783321600, 222692389632, 222596405888, 222495370368, 222389283072,
  222278144000, 222161953152, 222040710528, 221914416128, 221783069952, 221646672000, 221505222272, 221358720768, 221207167488, 221050562432,
  220888905600, 220722196992, 220550436608, 220373624448, 220191760512, 220004844800, 219812877312, 219615858048, 219413787008, 219206664192,
  218994489600, 218777263232, 218554985088, 218327655168, 218095273472, 217857840000, 217615354752, 217367817728, 217115228928, 216857588352,
  216594896000, 216327151872, 216054355968, 215776508288, 215493608832, 215205657600, 214912654592, 214614599808, 214311493248, 214003334912,
  213690124800, 213371862912, 213048549248, 212720183808, 212386766592, 212048297600, 211704776832, 211356204288, 211002579968, 210643903872,
  210280176000, 209911396352, 209537564928, 209158681728, 208774746752, 208385760000, 207991721472, 207592631168, 207188489088, 206779295232,
  206365049600, 205945752192, 205521403008, 205092002048, 204657549312, 204218044800, 203773488512, 203323880448, 202869220608, 202409508992,
  201944745600, 201474930432, 201000063488, 200520144768, 200035174272, 199545152000, 199050077952, 198549952128, 198044774528, 197534545152,
  197019264000, 196498931072, 195973546368, 195443109888, 194907621632, 194367081600, 193821489792, 193270846208, 192715150848, 192154403712,
  191588604800, 191017754112, 190441851648, 189860897408, 189274891392, 188683833600, 188087724032, 187486562688, 186880349568, 186269084672,
  185652768000, 185031399552, 184404979328, 183773507328, 183136983552, 182495408000, 181848780672, 181197101568, 180540370688, 179878588032,
  179211753600, 178539867392, 177862929408, 177180939648, 176493898112, 175801804800, 175104659712, 174402462848, 173695214208, 172982913792,
  172265561600, 171543157632, 170815701888, 170083194368, 169345635072, 168603024000, 167855361152, 167102646528, 166344880128, 165582061952,
  164814192000, 164041270272, 163263296768, 162480271488, 161692194432, 160899065600, 160100884992, 159297652608, 158489368448, 157676032512,
  156857644800, 156034205312, 155205714048, 154372171008, 153533576192, 152689929600, 151841231232, 150987481088, 150128679168, 149264825472,
  148395920000, 147521962752, 146642953728, 145758892928, 144869780352, 143975616000, 143076399872, 142172131968, 141262812288, 140348440832,
  139429017600, 138504542592, 137575015808, 136640437248, 135700806912, 134756124800, 133806390912, 132851605248, 131891767808, 130926878592,
  129956937600, 128981944832, 128001900288, 127016803968, 126026655872, 125031456000, 124031204352, 123025900928, 122015545728, 121000138752,
  119979680000, 118954169472, 117923607168, 116887993088, 115847327232, 114801609600, 113750840192, 112695019008, 111634146048, 110568221312,
  109497244800, 108421216512, 107340136448, 106254004608, 105162820992, 104066585600, 102965298432, 101858959488, 100747568768, 99631126272,
  98509632000, 97383085952, 96251488128, 95114838528, 93973137152, 92826384000, 91674579072, 90517722368, 89355813888, 88188853632,
  87016841600, 85839777792, 84657662208, 83470494848, 82278275712, 81081004800, 79878682112, 78671307648, 77458881408, 76241403392,
  75018873600, 73791292032, 72558658688, 71320973568, 70078236672, 68830448000, 67577607552, 66319715328, 65056771328, 63788775552,
  62515728000, 61237628672, 59954477568, 58666274688, 57373020032, 56074713600, 54771355392, 53462945408, 52149483648, 50830970112,
  49507404800, 48178787712, 46845118848, 45506398208, 44162625792, 42813801600, 41459925632, 40100997888, 38737018368, 37367987072,
  35993904000, 34614769152, 33230582528, 31841344128, 30447053952, 29047712000, 27643318272, 26233872768, 24819375488, 23399826432,
  21975225600, 20545572992, 19110868608, 17671112448, 16226304512, 14776444800, 13321533312, 11861570048, 10396555008, 8926488192,
  7451369600, 5971199232, 4485977088, 2995703168, 1500377472, 0]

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
[0, 214651981, 428584388, 641797220, 854290475, 1066064151, 1277118247, 1487452763, 1697067697, 1905963049,
  2114138819, 2321595006, 2528331611, 2734348634, 2939646076, 3144223937, 3348082219, 3551220923, 3753640051, 3955339605,
  4156319588, 4356580001, 4556120848, 4754942132, 4953043856, 5150426023, 5347088638, 5543031705, 5738255229, 5932759214,
  6126543665, 6319608588, 6511953988, 6703579871, 6894486242, 7084673109, 7274140477, 7462888354, 7650916746, 7838225660,
  8024815104, 8210685085, 8395835611, 8580266689, 8763978328, 8946970535, 9129243318, 9310796685, 9491630645, 9671745205,
  9851140373, 10029816158, 10207772567, 10385009609, 10561527291, 10737325620, 10912404604, 11086764251, 11260404567, 11433325558,
  11605527231, 11777009592, 11947772646, 12117816398, 12287140852, 12455746012, 12623631881, 12790798462, 12957245756, 13122973765,
  13287982488, 13452271924, 13615842071, 13778692926, 13940824484, 14102236740, 14262929686, 14422903314, 14582157614, 14740692573,
  14898508178, 15055604414, 15211981264, 15367638711, 15522576736, 15676795320, 15830294443, 15983074083, 16135134219, 16286474830,
  16437095893, 16586997385, 16736179285, 16884641569, 17032384216, 17179407203, 17325710508, 17471294110, 17616157988, 17760302121,
  17903726489, 18046431073, 18188415854, 18329680814, 18470225936, 18610051205, 18749156605, 18887542122, 19025207744, 19162153458,
  19298379254, 19433885122, 19568671054, 19702737043, 19836083083, 19968709170, 20100615301, 20231801474, 20362267689, 20492013947,
  20621040250, 20749346602, 20876933010, 21003799480, 21129946021, 21255372643, 21380079357, 21504066177, 21627333118, 21749880195,
  21871707427, 21992814832, 22113202431, 22232870246, 22351818300, 22470046618, 22587555225, 22704344149, 22820413417, 22935763060,
  23050393107, 23164303591, 23277494544, 23389965999, 23501717991, 23612750556, 23723063729, 23832657547, 23941532048, 24049687270,
  24157123251, 24263840031, 24369837649, 24475116144, 24579675556, 24683515926, 24786637293, 24889039697, 24990723177, 25091687773,
  25191933524, 25291460468, 25390268643, 25488358086, 25585728834, 25682380921, 25778314382, 25873529250, 25968025556, 26061803330,
  26154862600, 26247203393, 26338825734, 26429729645, 26519915146, 26609382255, 26698130986, 26786161352, 26873473363, 26960067024,
  27045942338, 27131099303, 27215537915, 27299258165, 27382260040, 27464543521, 27546108587, 27626955209, 27707083354, 27786492984,
  27865184053, 27943156511, 28020410300, 28096945355, 28172761604, 28247858966, 28322237354, 28395896671, 28468836810, 28541057655,
  28612559080, 28683340948, 28753403110, 28822745404, 28891367656, 28959269678, 29026451265, 29092912197, 29158652235, 29223671160,
  29287968769, 29351544878, 29414399318, 29476531937, 29537942598, 29598631185, 29658597593, 29717841731, 29776363523, 29834162907,
  29891239834, 29947594269, 30003226190, 30058135587, 30112322462, 30165786828, 30218528711, 30270548146, 30321845181, 30372419872,
  30422272285, 30471402496, 30519810591, 30567496663, 30614460814, 30660703154, 30706223800, 30751022877, 30795100517, 30838456859,
  30881092046, 30923006230, 30964199566, 31004672215, 31044424343, 31083456120, 31121767721, 31159359323, 31196231108, 31232383265,
  31267815997, 31302529506, 31336523998, 31369799678, 31402356752, 31434195426, 31465315907, 31495718399, 31525403112, 31554370254,
  31582620031, 31610152646, 31636968300, 31663067191, 31688449514, 31713115460, 31737065216, 31760298965, 31782816885, 31804619150,
  31825705928, 31846077381, 31865733665, 31884674931, 31902901323, 31920412982, 31937210038, 31953292614, 31968660823, 31983314769,
  31997254548, 32010480244, 32022991932, 32034789675, 32045873524, 32056243519, 32065899688, 32074842046, 32083070592, 32090585315,
  32097386190, 32103473173, 32108846207, 32113505218, 32117450113, 32120680785, 32123197105, 32124998929, 32126086090, 32126458402,
  32126115658, 32125057629, 32123284064, 32120794687, 32117589198, 32113667271, 32109028554, 32103672668, 32097599204, 32090807724,
  32083297761, 32075068814, 32066120350, 32056451799, 32046062554, 32034951972, 32023119367, 32010564013, 31997285139, 31983281927,
  31968553512, 31953098977, 31936917351, 31920007606, 31902368653, 31883999337, 31864898437, 31845064656, 31824496620, 31803192870,
  31781151854, 31758371921, 31734851311, 31710588141, 31685580395, 31659825903, 31633322321, 31606067095, 31578062347, 31549310245,
  31519812837, 31489572010, 31458589696, 31426867791, 31394408874, 31361214163, 31327285485, 31292624629, 31257233347, 31221113354,
  31184266328, 31146693908, 31108397697, 31069379215, 31029639989, 30989181510, 30948005231, 30906112566, 30863504892, 30820183499,
  30776149689, 30731404724, 30685949829, 30639786189, 30592914900, 30545337072, 30497053773, 30448066033, 30398374842, 30347981151,
  30296885870, 30245089870, 30192593927, 30139398831, 30085505331, 30030914134, 29975625906, 29919641271, 29862961486, 29805588324,
  29747522149, 29688763397, 29629312345, 29569169224, 29508334341, 29446807836, 29384589804, 29321681025, 29258081495, 29193791162,
  29128809926, 29063137639, 28996774103, 28929719070, 28861972374, 28793533664, 28724402536, 28654578534, 28584061287, 28512850228,
  28440944735, 28368344274, 28295048107, 28221055880, 28146366881, 28070980187, 27994894812, 27918109708, 27840623759, 27762435946,
  27683545018, 27603949656, 27523648469, 27442639994, 27360922865, 27278495465, 27195356100, 27111502993, 27026934550, 26941648963,
  26855643936, 26768917503, 26681467509, 26593291530, 26504387359, 26414752345, 26324384128, 26233279795, 26141436617, 26048851667,
  25955521878, 25861444086, 25766614963, 25671031012, 25574688617, 25477584007, 25379713254, 25281072275, 25181656772, 25081462447,
  24980484611, 24878718366, 24776158594, 24672799940, 24568636797, 24463663296, 24357873277, 24251260278, 24143817508, 24035537909,
  23926413924, 23816437580, 23705600449, 23593893602, 23481307558, 23367832229, 23253456847, 23138169913, 23021959011, 22904810733,
  22786710529, 22667642503, 22547589168, 22426531083, 22304446403, 22181310219, 22057092833, 21932399799, 21807239039, 21681597174,
  21555455219, 21428821117, 21301691986, 21174158522, 21046046424, 20917435979, 20788324174, 20658707957, 20528584232, 20397949862,
  20266801664, 20135136413, 20002944933, 19870229812, 19736987681, 19603215124, 19468908673, 19334064808, 19198673768, 19062738125,
  18926254197, 18789218260, 18651626504, 18513468608, 18374747131, 18235458109, 18095597486, 17955161154, 17814144938, 17672544595,
  17530355808, 17387567263, 17244181434, 17100193782, 16955599688, 16810394452, 16664573293, 16518219117, 16371400302, 16223935510,
  16075834353, 15927076552, 15777656606, 15627584303, 15476838555, 15325413569, 15173398461, 15020692039, 14867288122, 14713180434,
  14558362537, 14402827876, 14246569773, 14089598526, 13931889973, 13773436992, 13614232267, 13454286352, 13293573568, 13132086125,
  12969834731, 12806792448, 12643008468, 12478435933, 12313046588, 12146831427, 11979781172, 11811886327, 11643158002, 11473565286,
  11303097897, 11131745295, 10959496599, 10786363121, 10612310846, 10437327919, 10261402151, 10084555284, 9906758168, 9727945420,
  9548157588, 9367368200, 9185540141, 9002699270, 8818785427, 8633834036, 8447770702, 8260616625, 8072343014, 7882929047,
  7692358813, 7500608039, 7307651248, 7113469542, 6918039287, 6721335984, 6523335908, 6324006748, 6123344468, 5921293737,
  5717822726, 5512897876, 5306483454, 5098541266, 4889031531, 4677910694, 4465133330, 4250650100, 4034419558, 3816369840,
  3596439147, 3374560452, 3150660232, 2924657798, 2696464724, 2465982450, 2233105414, 1997702523, 1759632811, 1518734175,
  1274817031, 1027658857, 776987993, 522472660, 263692393, 0]

private def eVec130 : List Nat :=
[0, 7395522, 14772583, 22131013, 29470643, 36791307, 44092836, 51375064, 58637827, 65880961,
  73104303, 80307690, 87490961, 94653958, 101796520, 108918489, 116019709, 123100023, 130159276, 137197315,
  144213986, 151209138, 158182618, 165134278, 172063969, 178971542, 185856850, 192719748, 199560091, 206377734,
  213172535, 219944353, 226693046, 233418474, 240120499, 246798984, 253453790, 260084784, 266691830, 273274794,
  279833544, 286367949, 292877878, 299363202, 305823792, 312259520, 318670261, 325055889, 331416280, 337751311,
  344060859, 350344803, 356603023, 362835401, 369041818, 375222156, 381376301, 387504137, 393605549, 399680427,
  405728656, 411750128, 417744731, 423712357, 429652899, 435566250, 441452304, 447310956, 453142104, 458945643,
  464721474, 470469495, 476189607, 481881711, 487545710, 493181508, 498789009, 504368119, 509918744, 515440793,
  520934173, 526398795, 531834569, 537241407, 542619223, 547967928, 553287440, 558577673, 563838545, 569069974,
  574271879, 579444180, 584586799, 589699657, 594782679, 599835790, 604858913, 609851978, 614814910, 619747640,
  624650097, 629522212, 634363917, 639175146, 643955834, 648705915, 653425326, 658114004, 662771890, 667398921,
  671995040, 676560189, 681094310, 685597347, 690069247, 694509955, 698919419, 703297588, 707644410, 711959838,
  716243823, 720496317, 724717274, 728906651, 733064402, 737190486, 741284860, 745347483, 749378317, 753377322,
  757344462, 761279699, 765182999, 769054326, 772893649, 776700933, 780476149, 784219267, 787930256, 791609089,
  795255739, 798870180, 802452387, 806002335, 809520002, 813005365, 816458404, 819879099, 823267430, 826623379,
  829946930, 833238065, 836496771, 839723033, 842916837, 846078172, 849207026, 852303388, 855367250, 858398602,
  861397437, 864363749, 867297532, 870198781, 873067492, 875903662, 878707289, 881478372, 884216910, 886922904,
  889596356, 892237268, 894845643, 897421485, 899964798, 902475590, 904953866, 907399633, 909812901, 912193677,
  914541973, 916857798, 919141164, 921392084, 923610571, 925796638, 927950300, 930071574, 932160474, 934217019,
  936241225, 938233112, 940192698, 942120005, 944015052, 945877860, 947708454, 949506854, 951273086, 953007173,
  954709140, 956379013, 958016820, 959622586, 961196339, 962738109, 964247925, 965725816, 967171812, 968585946,
  969968251, 971318762, 972637515, 973924547, 975179896, 976403603, 977595710, 978756257, 979885290, 980982853,
  982048992, 983083753, 984087187, 985059341, 986000267, 986910016, 987788641, 988636195, 989452733, 990238312,
  990992986, 991716815, 992409857, 993072171, 993703818, 994304859, 994875356, 995415372, 995924972, 996404219,
  996853180, 997271920, 997660507, 998019008, 998347492, 998646029, 998914687, 999153539, 999362655, 999542108,
  999691969, 999812313, 999903213, 999964744, 999996981, 1000000000, 999973877, 999918688, 999834512, 999721427,
  999579509, 999408840, 999209497, 998981561, 998725113, 998440233, 998127002, 997785502, 997415816, 997018025,
  996592214, 996138464, 995656860, 995147486, 994610426, 994045765, 993453589, 992833982, 992187030, 991512820,
  990811437, 990082968, 989327501, 988545122, 987735920, 986899980, 986037392, 985148243, 984232622, 983290618,
  982322319, 981327814, 980307192, 979260543, 978187956, 977089521, 975965328, 974815466, 973640026, 972439098,
  971212772, 969961140, 968684290, 967382315, 966055305, 964703350, 963326542, 961924972, 960498731, 959047911,
  957572601, 956072894, 954548882, 953000654, 951428304, 949831921, 948211598, 946567427, 944899498, 943207903,
  941492733, 939754081, 937992037, 936206693, 934398140, 932566470, 930711774, 928834144, 926933670, 925010444,
  923064557, 921096101, 919105165, 917091842, 915056223, 912998397, 910918456, 908816491, 906692670, 904547163,
  902380135, 900191753, 897982181, 895751581, 893500115, 891227945, 888935229, 886622125, 884288790, 881935380,
  879562049, 877168950, 874756236, 872324057, 869872563, 867401903, 864912224, 862403672, 859876392, 857330530,
  854766226, 852183624, 849582865, 846964087, 844327429, 841673030, 839001025, 836311549, 833604738, 830880725,
  828139642, 825381619, 822606789, 819815279, 817007218, 814182734, 811341952, 808484999, 805611998, 802723073,
  799818346, 796897940, 793961974, 791010569, 788043842, 785061913, 782064897, 779052912, 776026071, 772984490,
  769928282, 766857559, 763772432, 760673014, 757559413, 754431739, 751290100, 748134603, 744965355, 741782463,
  738586030, 735376160, 732152958, 728916526, 725666966, 722404378, 719128863, 715840520, 712539448, 709225745,
  705899508, 702560833, 699209817, 695846553, 692471137, 689083661, 685684219, 682272903, 678849803, 675415011,
  671968616, 668510708, 665041375, 661560705, 658068786, 654565704, 651051544, 647526392, 643990333, 640443450,
  636885827, 633317546, 629738690, 626149339, 622549575, 618939477, 615319125, 611688597, 608047973, 604397330,
  600736744, 597066293, 593386052, 589696097, 585996502, 582287341, 578568688, 574840616, 571103198, 567356505,
  563600608, 559835580, 556061488, 552278405, 548486398, 544685536, 540875887, 537057520, 533230500, 529394895,
  525550771, 521698193, 517837226, 513967935, 510090384, 506204635, 502310754, 498416873, 494522992, 490629111,
  486735230, 482841349, 478947468, 475053587, 471159706, 467265825, 463371944, 459478063, 455584182, 451690301,
  447796420, 443902539, 440008658, 436114777, 432220896, 428327015, 424433134, 420539253, 416645372, 412751491,
  408857610, 404963728, 401069846, 397175964, 393282082, 389388200, 385494318, 381600436, 377706554, 373812672,
  369918790, 366024908, 362131026, 358237144, 354343262, 350449380, 346555498, 342661616, 338767734, 334873852,
  330979970, 327086088, 323192206, 319298324, 315404442, 311510560, 307616678, 303722796, 299828914, 295935032,
  292041150, 288147268, 284253386, 280359504, 276465622, 272571740, 268677858, 264783976, 260890094, 256996212,
  253102330, 249208448, 245314566, 241420684, 237526802, 233632920, 229739038, 225845156, 221951274, 218057392,
  214163510, 210269628, 206375746, 202481864, 198587982, 194694100, 190800218, 186906336, 183012454, 179118572,
  175224690, 171330808, 167436926, 163543044, 159649162, 155755280, 151861398, 147967516, 144073634, 140179752,
  136285870, 132391988, 128498106, 124604224, 120710342, 116816460, 112922578, 109028696, 105134814, 101240932,
  97347050, 93453168, 89559286, 85665404, 81771522, 77877640, 73983758, 70089876, 66195994, 62302112,
  58408230, 54514348, 50620466, 46726584, 42832702, 38938820, 35044938, 31151056, 27257174, 23363292,
  19469410, 15575528, 11681646, 7787764, 3893882, 0]

private def u130 : List Nat :=
[0, 214651982, 428584389, 641797221, 854290476, 1066064152, 1277118248, 1487452764, 1697067698, 1905963050,
  2114138821, 2321595008, 2528331613, 2734348636, 2939646078, 3144223939, 3348082221, 3551220925, 3753640053, 3955339607,
  4156319591, 4356580004, 4556120851, 4754942135, 4953043859, 5150426026, 5347088641, 5543031708, 5738255232, 5932759217,
  6126543668, 6319608592, 6511953992, 6703579875, 6894486246, 7084673113, 7274140481, 7462888358, 7650916750, 7838225664,
  8024815108, 8210685090, 8395835616, 8580266694, 8763978333, 8946970540, 9129243323, 9310796690, 9491630650, 9671745210,
  9851140378, 10029816163, 10207772572, 10385009615, 10561527297, 10737325626, 10912404610, 11086764257, 11260404573, 11433325564,
  11605527237, 11777009598, 11947772652, 12117816404, 12287140859, 12455746019, 12623631888, 12790798469, 12957245763, 13122973772,
  13287982495, 13452271931, 13615842078, 13778692933, 13940824491, 14102236747, 14262929693, 14422903322, 14582157622, 14740692581,
  14898508186, 15055604422, 15211981272, 15367638719, 15522576744, 15676795328, 15830294451, 15983074091, 16135134227, 16286474838,
  16437095902, 16586997394, 16736179294, 16884641578, 17032384225, 17179407212, 17325710517, 17471294119, 17616157997, 17760302130,
  17903726498, 18046431082, 18188415863, 18329680823, 18470225946, 18610051215, 18749156615, 18887542132, 19025207754, 19162153468,
  19298379264, 19433885132, 19568671064, 19702737053, 19836083093, 19968709180, 20100615311, 20231801484, 20362267699, 20492013957,
  20621040261, 20749346613, 20876933021, 21003799491, 21129946032, 21255372654, 21380079368, 21504066188, 21627333129, 21749880206,
  21871707438, 21992814843, 22113202442, 22232870257, 22351818311, 22470046629, 22587555236, 22704344160, 22820413429, 22935763072,
  23050393119, 23164303603, 23277494556, 23389966011, 23501718003, 23612750568, 23723063741, 23832657559, 23941532060, 24049687282,
  24157123263, 24263840043, 24369837661, 24475116156, 24579675568, 24683515938, 24786637305, 24889039709, 24990723189, 25091687786,
  25191933537, 25291460481, 25390268656, 25488358099, 25585728847, 25682380934, 25778314395, 25873529263, 25968025569, 26061803343,
  26154862613, 26247203406, 26338825747, 26429729658, 26519915159, 26609382268, 26698130999, 26786161365, 26873473376, 26960067037,
  27045942351, 27131099316, 27215537928, 27299258178, 27382260053, 27464543534, 27546108600, 27626955223, 27707083368, 27786492998,
  27865184067, 27943156525, 28020410314, 28096945369, 28172761618, 28247858980, 28322237368, 28395896685, 28468836824, 28541057669,
  28612559094, 28683340962, 28753403124, 28822745418, 28891367670, 28959269692, 29026451279, 29092912211, 29158652249, 29223671174,
  29287968783, 29351544892, 29414399332, 29476531951, 29537942612, 29598631199, 29658597607, 29717841745, 29776363537, 29834162921,
  29891239848, 29947594283, 30003226204, 30058135601, 30112322476, 30165786842, 30218528725, 30270548160, 30321845195, 30372419886,
  30422272299, 30471402510, 30519810605, 30567496677, 30614460828, 30660703168, 30706223814, 30751022891, 30795100531, 30838456873,
  30881092060, 30923006244, 30964199580, 31004672229, 31044424357, 31083456134, 31121767735, 31159359337, 31196231122, 31232383279,
  31267816011, 31302529520, 31336524012, 31369799692, 31402356766, 31434195440, 31465315921, 31495718413, 31525403126, 31554370268,
  31582620045, 31610152660, 31636968314, 31663067205, 31688449528, 31713115474, 31737065230, 31760298979, 31782816899, 31804619164,
  31825705942, 31846077395, 31865733679, 31884674945, 31902901337, 31920412996, 31937210052, 31953292628, 31968660837, 31983314783,
  31997254562, 32010480258, 32022991946, 32034789689, 32045873538, 32056243533, 32065899702, 32074842060, 32083070606, 32090585329,
  32097386204, 32103473187, 32108846221, 32113505232, 32117450127, 32120680799, 32123197119, 32124998943, 32126086104, 32126458416,
  32126115672, 32125057643, 32123284078, 32120794701, 32117589212, 32113667285, 32109028568, 32103672682, 32097599218, 32090807738,
  32083297775, 32075068828, 32066120364, 32056451813, 32046062568, 32034951986, 32023119381, 32010564027, 31997285153, 31983281941,
  31968553526, 31953098991, 31936917365, 31920007620, 31902368667, 31883999351, 31864898451, 31845064670, 31824496633, 31803192883,
  31781151867, 31758371934, 31734851324, 31710588154, 31685580408, 31659825916, 31633322334, 31606067108, 31578062360, 31549310258,
  31519812850, 31489572023, 31458589709, 31426867804, 31394408887, 31361214176, 31327285498, 31292624642, 31257233360, 31221113367,
  31184266341, 31146693921, 31108397710, 31069379228, 31029640002, 30989181523, 30948005244, 30906112579, 30863504905, 30820183512,
  30776149701, 30731404736, 30685949841, 30639786201, 30592914912, 30545337084, 30497053785, 30448066045, 30398374854, 30347981163,
  30296885882, 30245089882, 30192593939, 30139398843, 30085505343, 30030914146, 29975625918, 29919641283, 29862961498, 29805588336,
  29747522161, 29688763409, 29629312357, 29569169236, 29508334353, 29446807847, 29384589815, 29321681036, 29258081506, 29193791173,
  29128809937, 29063137650, 28996774114, 28929719081, 28861972385, 28793533675, 28724402547, 28654578545, 28584061298, 28512850239,
  28440944746, 28368344285, 28295048118, 28221055891, 28146366892, 28070980198, 27994894823, 27918109719, 27840623769, 27762435956,
  27683545028, 27603949666, 27523648479, 27442640004, 27360922875, 27278495475, 27195356110, 27111503003, 27026934560, 26941648973,
  26855643946, 26768917513, 26681467519, 26593291540, 26504387369, 26414752355, 26324384138, 26233279805, 26141436627, 26048851676,
  25955521887, 25861444095, 25766614972, 25671031021, 25574688626, 25477584016, 25379713263, 25281072284, 25181656781, 25081462456,
  24980484620, 24878718375, 24776158603, 24672799949, 24568636806, 24463663305, 24357873286, 24251260287, 24143817516, 24035537917,
  23926413932, 23816437588, 23705600457, 23593893610, 23481307566, 23367832237, 23253456855, 23138169921, 23021959019, 22904810741,
  22786710537, 22667642511, 22547589176, 22426531091, 22304446411, 22181310227, 22057092841, 21932399806, 21807239046, 21681597181,
  21555455226, 21428821124, 21301691993, 21174158529, 21046046431, 20917435986, 20788324181, 20658707964, 20528584239, 20397949869,
  20266801671, 20135136420, 20002944940, 19870229819, 19736987688, 19603215130, 19468908679, 19334064814, 19198673774, 19062738131,
  18926254203, 18789218266, 18651626510, 18513468614, 18374747137, 18235458115, 18095597492, 17955161160, 17814144944, 17672544601,
  17530355814, 17387567269, 17244181440, 17100193788, 16955599693, 16810394457, 16664573298, 16518219122, 16371400307, 16223935515,
  16075834358, 15927076557, 15777656611, 15627584308, 15476838560, 15325413574, 15173398466, 15020692044, 14867288127, 14713180439,
  14558362542, 14402827881, 14246569777, 14089598530, 13931889977, 13773436996, 13614232271, 13454286356, 13293573572, 13132086129,
  12969834735, 12806792452, 12643008472, 12478435937, 12313046592, 12146831431, 11979781176, 11811886331, 11643158006, 11473565290,
  11303097900, 11131745298, 10959496602, 10786363124, 10612310849, 10437327922, 10261402154, 10084555287, 9906758171, 9727945423,
  9548157591, 9367368203, 9185540144, 9002699273, 8818785430, 8633834039, 8447770705, 8260616628, 8072343017, 7882929049,
  7692358815, 7500608041, 7307651250, 7113469544, 6918039289, 6721335986, 6523335910, 6324006750, 6123344470, 5921293739,
  5717822728, 5512897878, 5306483456, 5098541268, 4889031533, 4677910696, 4465133332, 4250650101, 4034419559, 3816369841,
  3596439148, 3374560453, 3150660233, 2924657799, 2696464725, 2465982451, 2233105415, 1997702524, 1759632812, 1518734176,
  1274817032, 1027658858, 776987994, 522472661, 263692394, 0]

private def c170_out : List Nat :=
[0, 181417733, 362229548, 542435413, 722035297, 901029170, 1079417003, 1257198767, 1434374435, 1610943980,
  1786907377, 1962264600, 2137015625, 2311160429, 2484698988, 2657631280, 2829957284, 3001676979, 3172790344, 3343297359,
  3513198004, 3682492260, 3851180109, 4019261532, 4186736512, 4353605030, 4519867069, 4685522612, 4850571642, 5015014141,
  5178850093, 5342079480, 5504702286, 5666718493, 5828128085, 5988931043, 6149127350, 6308716988, 6467699939, 6626076184,
  6783845704, 6941008478, 7097564487, 7253513709, 7408856122, 7563591704, 7717720431, 7871242278, 8024157220, 8176465231,
  8328166282, 8479260344, 8629747387, 8779627379, 8928900287, 9077566075, 9225624707, 9373076144, 9519920345, 9666157269,
  9811786870, 9956809102, 10101223915, 10245031258, 10388231077, 10530823315, 10672807912, 10814184805, 10954953928, 11095115213,
  11234668586, 11373613972, 11511951290, 11649680456, 11786801382, 11923313976, 12059218141, 12194513774, 12329200769, 12463279013,
  12596748388, 12729608771, 12861860031, 12993502032, 13124534629, 13254957672, 13384771001, 13513974448, 13642567836, 13770550998,
  13897923775, 14024686021, 14150837603, 14276378395, 14401308281, 14525627154, 14649334914, 14772431471, 14894916742, 15016790652,
  15138053134, 15258704129, 15378743585, 15498171457, 15616987709, 15735192310, 15852785237, 15969766473, 16086136007, 16201893836,
  16317039963, 16431574395, 16545497147, 16658808240, 16771507700, 16883595560, 16995071858, 17105936637, 17216189945, 17325831835,
  17434862365, 17543281597, 17651089597, 17758286436, 17864872190, 17970846937, 18076210761, 18180963749, 18285105992, 18388637583,
  18491558621, 18593869207, 18695569445, 18796659441, 18897139306, 18997009154, 19096269101, 19194919264, 19292959764, 19390390722,
  19487212263, 19583424513, 19679027600, 19774021653, 19868406804, 19962183185, 20055350930, 20147910173, 20239861051, 20331203699,
  20421938256, 20512064858, 20601583644, 20690494753, 20778798323, 20866494492, 20953583399, 21040065181, 21125939977, 21211207923,
  21295869155, 21379923810, 21463372021, 21546213922, 21628449645, 21710079321, 21791103078, 21871521043, 21951333342, 22030540102,
  22109141452, 22187137519, 22264528427, 22341314297, 22417495247, 22493071392, 22568042842, 22642409704, 22716172084, 22789330084,
  22861883802, 22933833330, 23005178757, 23075920165, 23146057633, 23215591234, 23284521035, 23352847099, 23420569482, 23487688234,
  23554203401, 23620115020, 23685423123, 23750127735, 23814228877, 23877726562, 23940620795, 24002911575, 24064598892, 24125682727,
  24186163055, 24246039840, 24305313039, 24363982599, 24422048458, 24479510543, 24536368774, 24592623058, 24648273292, 24703319364,
  24757761151, 24811598517, 24864831314, 24917459383, 24969482552, 25020900636, 25071713437, 25121920743, 25171522327, 25220517949,
  25268907354, 25316690270, 25363866410, 25410435471, 25456397132, 25501751055, 25546496883, 25590634241, 25634162734, 25677081946,
  25719391442, 25761090764, 25802179433, 25842656944, 25882522769, 25921776355, 25960417121, 25998444458, 26035857730, 26072656268,
  26108839374, 26144406314, 26179356321, 26213688590, 26247402276, 26280496494, 26312970313, 26344822757, 26376052799, 26406659357,
  26436641293, 26465997404, 26494726419, 26522826990, 26550297687, 26577136983, 26603343243, 26628914700, 26653852807, 26678158998,
  26701835051, 26724882894, 26747303887, 26769099373, 26790270650, 26810819023, 26830745778, 26850052184, 26868739489, 26886808899,
  26904261625, 26921098861, 26937321782, 26952931543, 26967929256, 26982315986, 26996092833, 27009260933, 27021821293, 27033774876,
  27045122735, 27055865876, 27066005315, 27075542189, 27084477419, 27092811877, 27100546445, 27107682044, 27114219517, 27120159688,
  27125503362, 27130251325, 27134404343, 27137963193, 27140928631, 27143301365, 27145082082, 27146271480, 27146870237, 27146879075,
  27146298631, 27145129429, 27143372034, 27141026993, 27138095382, 27134577245, 27130473100, 27125783441, 27120508744, 27114649463,
  27108206031, 27101178859, 27093568337, 27085374799, 27076598592, 27067240041, 27057299449, 27046777097, 27035673244, 27023988089,
  27011721846, 26998874705, 26985446834, 26971438377, 26956849416, 26941680049, 26925930349, 26909600364, 26892690119, 26875199614,
  26857128823, 26838477695, 26819246114, 26799433978, 26779041159, 26758067503, 26736512829, 26714376928, 26691660082, 26668362972,
  26644485208, 26620026459, 26594986278, 26569364187, 26543159768, 26516372483, 26489001761, 26461047560, 26432509242, 26403386137,
  26373677542, 26343382720, 26312500900, 26281031275, 26248973105, 26216325511, 26183087578, 26149258353, 26114836951, 26079822340,
  26044213449, 26008009276, 25971208667, 25933810763, 25895814436, 25857218396, 25818021309, 25778221795, 25737818424, 25696809842,
  25655194519, 25612970875, 25570137277, 25526692036, 25482633542, 25437959992, 25392669524, 25346760216, 25300230286, 25253077789,
  25205300407, 25156896075, 25107862584, 25058197519, 25007898632, 24956963333, 24905389257, 24853173614, 24800313755, 24746806877,
  24692650072, 24637840355, 24582374614, 24526249607, 24469461998, 24412008334, 24353885035, 24295088404, 24235614575, 24175459680,
  24114619549, 24053089848, 23990866072, 23927943531, 23864317337, 23799982397, 23734933391, 23669164763, 23602670697, 23535445169,
  23467481765, 23398773746, 23329314016, 23259095087, 23188109040, 23116347481, 23043801482, 22970461545, 22896317455, 22821358223,
  22745571967, 22668945754, 22591465409, 22513115231, 22433877638, 22353732635, 22272656160, 22191191884, 22109338067, 22027154548,
  21944668572, 21861785719, 21778504186, 21694817884, 21610729239, 21526236391, 21441337459, 21356030544, 21270309337, 21184176290,
  21097629443, 21010666813, 20923286399, 20835481656, 20747245953, 20658586334, 20569509925, 20479996114, 20390038043, 20299652260,
  20208831872, 20117579419, 20025916591, 19933807612, 19841245338, 19748232260, 19654775807, 19560863773, 19466493728, 19371663203,
  19276369721, 19180610763, 19084388882, 18987701530, 18890540953, 18792904495, 18694794744, 18596209011, 18497155217, 18397619979,
  18297584311, 18197056151, 18096032616, 17994604398, 17892597194, 17790091287, 17687083663, 17583571265, 17479550996, 17375019714,
  17269974234, 17164411327, 17058321814, 16951708279, 16844567351, 16736895609, 16628689583, 16519945749, 16410654342, 16300817930,
  16190432828, 16079495307, 15968001555, 15855941245, 15743316933, 15630124650, 15516360337, 15402019881, 15287099102, 15171593753,
  15055499513, 14938805062, 14821512869, 14703618391, 14585117004, 14466004003, 14346274602, 14226011701, 14105283673, 13983909173,
  13861897808, 13739229294, 13615898124, 13491914079, 13367256065, 13241918282, 13115989840, 12989369540, 12862051194, 12734028519,
  12605295070, 12475844284, 12345669475, 12214780934, 12083154489, 11950783011, 11817659175, 11683793527, 11549160377, 11413751926,
  11277578873, 11140614270, 11002907300, 10864411092, 10725097381, 10584957149, 10443981107, 10302159747, 10159504166, 10015983439,
  9871587272, 9726305111, 9580126060, 9433061416, 9285077149, 9136161387, 8986301925, 8835520487, 8683787904, 8531038775,
  8377313628, 8222585969, 8066818663, 7910037545, 7752182432, 7593288723, 7433281996, 7272183425, 7109964189, 6946603435,
  6782085221, 6616385239, 6449477976, 6281344496, 6111961124, 5941303317, 5769347305, 5596060727, 5421439494, 5245428218,
  5067995009, 4889106243, 4708726114, 4526816350, 4343337086, 4158244674, 3971493586, 3783034370, 3592825454, 3400794835,
  3206880555, 3011015407, 2813125665, 2613130404, 2410940921, 2206458331, 1999576682, 1790164403, 1578079931, 1363160396,
  1145215190, 924020359, 699302095, 470725037, 237861557, 0]

private def c171_out : List Nat :=
[0, 178611842, 356627209, 534046111, 710868556, 887094555, 1062724118, 1237757256, 1412193980, 1586034302,
  1759278234, 1931925789, 2103976979, 2275431817, 2446290317, 2616552492, 2786218355, 2955287920, 3123761201, 3291638212,
  3458918966, 3625603478, 3791691761, 3957183829, 4122079695, 4286379373, 4450082876, 4613190217, 4775701408, 4937616462,
  5098935390, 5259658203, 5419784913, 5579315529, 5738250061, 5896588518, 6054330908, 6211477238, 6368027515, 6523981745,
  6679339931, 6834102078, 6988268187, 7141838260, 7294812297, 7447190297, 7598972256, 7750158170, 7900748034, 8050741840,
  8200139578, 8348941238, 8497146807, 8644756270, 8791769609, 8938186806, 9084007839, 9229232684, 9373861315, 9517893703,
  9661329816, 9804169620, 9946413077, 10088060146, 10229110784, 10369564943, 10509422573, 10648683619, 10787348023, 10925415722,
  11062886650, 11199760737, 11336037906, 11471718078, 11606801167, 11741287082, 11875175728, 12008467002, 12141160797, 12273256998,
  12404755483, 12535656124, 12665958785, 12795663322, 12924769581, 13053277400, 13181186626, 13308497114, 13435208729, 13561321346,
  13686834852, 13811749142, 13936064119, 14059779695, 14182895787, 14305412323, 14427329236, 14548646467, 14669363964, 14789481683,
  14908999586, 15027917642, 15146235826, 15263954119, 15381072510, 15497590992, 15613509566, 15728828237, 15843547016, 15957665920,
  16071184972, 16184104199, 16296423635, 16408143318, 16519263292, 16629783605, 16739704309, 16849025462, 16957747124, 17065869361,
  17173392242, 17280315839, 17386640230, 17492365494, 17597491716, 17702018982, 17805947383, 17909277012, 18012007966, 18114140344,
  18215674249, 18316609784, 18416947056, 18516686178, 18615827260, 18714370416, 18812315761, 18909663413, 19006413490, 19102566113,
  19198121404, 19293079486, 19387440484, 19481204522, 19574371727, 19666942226, 19758916146, 19850293616, 19941074764, 20031259718,
  20120848608, 20209841562, 20298238708, 20386040175, 20473246090, 20559856581, 20645871773, 20731291793, 20816116765, 20900346813,
  20983982059, 21067022623, 21149468625, 21231320183, 21312577412, 21393240426, 21473309337, 21552784257, 21631665302, 21709952584,
  21787646213, 21864746295, 21941252933, 22017166226, 22092486269, 22167213154, 22241346972, 22314887808, 22387835744, 22460190856,
  22531953216, 22603122890, 22673699940, 22743684423, 22813076389, 22881875883, 22950082945, 23017697607, 23084719897, 23151149836,
  23216987437, 23282232709, 23346885653, 23410946265, 23474414532, 23537290435, 23599573945, 23661265026, 23722363634, 23782869715,
  23842783207, 23902104039, 23960832130, 24018967389, 24076509717, 24133459002, 24189815123, 24245577949, 24300747338, 24355323136,
  24409305176, 24462693280, 24515487257, 24567686904, 24619292003, 24670302324, 24720717623, 24770537640, 24819762101, 24868390716,
  24916423180, 24963859171, 25010698350, 25056940360, 25102584826, 25147631355, 25192079534, 25235928930, 25279179090, 25321829539,
  25363879779, 25405329289, 25446177523, 25486423911, 25526067856, 25565108732, 25603545886, 25641378634, 25678606262, 25715228021,
  25751243127, 25786650761, 25821450064, 25855640135, 25889220031, 25922188761, 25954545285, 25986288510, 26017417284, 26047930394,
  26077826558, 26107104419, 26135762537, 26163799377, 26191213297, 26218002524, 26244168454, 26269712464, 26294635913, 26318940502,
  26342628082, 26365699939, 26388157343, 26410001520, 26431233704, 26451855109, 26471866933, 26491270354, 26510066508, 26528256538,
  26545841568, 26562822705, 26579201037, 26594977607, 26610153415, 26624729495, 26638706917, 26652086623, 26664869511, 26677056570,
  26688648743, 26699646982, 26710052361, 26719865737, 26729087922, 26737719736, 26745762039, 26753215615, 26760081227, 26766359622,
  26772051526, 26777157646, 26781678702, 26785615392, 26788968367, 26791738257, 26793925704, 26795531330, 26796555801, 26796999701,
  26796863497, 26796147702, 26794852809, 26792979838, 26790528783, 26787500108, 26783894258, 26779711655, 26774952703, 26769617784,
  26763707258, 26757221467, 26750160694, 26742525238, 26734315375, 26725531360, 26716173427, 26706241786, 26695736590, 26684658007,
  26673006180, 26660781232, 26647983261, 26634612305, 26620668417, 26606151625, 26591061935, 26575399328, 26559163760, 26542355164,
  26524973446, 26507018449, 26488490029, 26469388018, 26449712220, 26429462415, 26408638354, 26387240276, 26365268818, 26342723552,
  26319604109, 26295910005, 26271640724, 26246795813, 26221374696, 26195376767, 26168801946, 26141649560, 26113918905, 26085609244,
  26056719806, 26027249786, 25997198346, 25966564712, 25935347973, 25903547182, 25871161355, 25838189576, 25804630782, 25770483873,
  25735747816, 25700421428, 25664503820, 25627993834, 25590890153, 25553191415, 25514896213, 25476003092, 25436510669, 25396417390,
  25355721649, 25314421788, 25272516095, 25230002934, 25186880480, 25143146848, 25098800094, 25053838411, 25008259833, 24962062024,
  24915242896, 24867800221, 24819731565, 24771034660, 24721706900, 24671745900, 24621148854, 24569913097, 24518035810, 24465514070,
  24412344876, 24358525104, 24304051498, 24248920711, 24193129277, 24136673606, 24079549991, 24021754557, 23963283428, 23904132426,
  23844297212, 23783773275, 23722555921, 23660640260, 23598021197, 23534693413, 23470651351, 23405889200, 23340400939, 23274180161,
  23207220134, 23139513772, 23071053600, 23001831714, 22931839736, 22861068760, 22789509312, 22717151203, 22643983478, 22569994291,
  22495170753, 22419498739, 22342962606, 22265544841, 22187225534, 22107980728, 22028349852, 21948331175, 21867922957, 21787185037,
  21706144661, 21624707408, 21542871474, 21460630772, 21377987726, 21294940477, 21211487145, 21127625829, 21043350222, 20958662775,
  20873561527, 20788044497, 20702109683, 20615750539, 20528960436, 20441746416, 20354115606, 20266047395, 20177534924, 20088594740,
  19999219952, 19909413099, 19819195870, 19728532490, 19637415815, 19545848337, 19453837483, 19361371048, 19268446602, 19175061677,
  19081213795, 18986900436, 18892124155, 18796882402, 18701167424, 18604976565, 18508312413, 18411172279, 18313564084, 18215474445,
  18116884376, 18017801815, 17918223879, 17818241261, 17717679657, 17616619350, 17515057325, 17412990527, 17310415857, 17207330174,
  17103730293, 16999612985, 16894969071, 16789801136, 16684105808, 16577879666, 16471119240, 16363821006, 16255975198, 16147584386,
  16038644884, 15929152963, 15819104810, 15708490100, 15597311388, 15485564705, 15373245991, 15260351134, 15146875955, 15032816205,
  14918167564, 14802918713, 14687072120, 14570623242, 14453567455, 14335900054, 14217616252, 14098798950, 13979516521, 13859587621,
  13739021856, 13617798941, 13495913370, 13373374925, 13250162510, 13126270326, 13001787483, 12876612782, 12750740035, 12624162959,
  12496875109, 12368869922, 12240140713, 12110697771, 11980516926, 11849591047, 11717912810, 11585492761, 11452305211, 11318342360,
  11183614907, 11048095904, 10911834533, 10774783925, 10636915813, 10498221180, 10358690737, 10218314976, 10077104994, 9935029867,
  9792079300, 9648242738, 9503509287, 9357890243, 9211351576, 9063881414, 8915467551, 8766131712, 8615844728, 8464541198,
  8312261650, 8158979591, 8004657884, 7849322366, 7692912853, 7535464744, 7376903617, 7217250646, 7056477010, 6894561856,
  6731489241, 6567234858, 6401773194, 6235085313, 6067147540, 5897935333, 5727424920, 5555583941, 5382408307, 5207842631,
  5031855022, 4854411856, 4675477327, 4495013163, 4312979498, 4129332685, 3944027196, 3757013580, 3568250264, 3377665244,
  3185196564, 2990777016, 2794332874, 2595783212, 2395039329, 2192002338, 1986566289, 1778599609, 1567960736, 1354486801,
  1137987194, 918237963, 694965298, 467833839, 236415958, 0]

private def c172_m0 : List Nat :=
[0, 177191271, 353790919, 529798967, 705215440, 880040361, 1054273756, 1227915648, 1400966063, 1573425026,
  1745292562, 1916568696, 2087253454, 2257346861, 2426848943, 2595759725, 2764079232, 2931807489, 3098944522, 3265490355,
  3431445013, 3596808521, 3761580903, 3925762182, 4089352382, 4252351525, 4414759635, 4576576733, 4737802840, 4898437977,
  5058482165, 5217935422, 5376797767, 5535069217, 5692749789, 5849839499, 6006338362, 6162246391, 6317563599, 6472289997,
  6626425595, 6779970401, 6932924423, 7085287666, 7237060135, 7388241831, 7538832756, 7688832908, 7838242285, 7987060881,
  8135288689, 8282925700, 8429971902, 8576427282, 8722291823, 8867565506, 9012248310, 9156340210, 9299841179, 9442751186,
  9585070198, 9726798178, 9867935086, 10008480877, 10148435505, 10287798917, 10426571059, 10564751870, 10702341286, 10839339238,
  10975745653, 11111560452, 11246783550, 11381414858, 11515454281, 11648901717, 11781757057, 11914020187, 12045690985, 12176769321,
  12307255058, 12437148048, 12566448136, 12695155175, 12823269026, 12950789559, 13077716653, 13204050196, 13329790089, 13454936239,
  13579488562, 13703446981, 13826811426, 13949581834, 14071758149, 14193340324, 14314328316, 14434722090, 14554521617, 14673726875,
  14792337847, 14910354523, 15027776899, 15144604976, 15260838761, 15376478266, 15491523509, 15605974513, 15719831305, 15833093918,
  15945762392, 16057836770, 16169317099, 16280203431, 16390495823, 16500194336, 16609299034, 16717809984, 16825727259, 16933050934,
  17039781088, 17145917803, 17251461164, 17356411260, 17460768182, 17564532024, 17667702884, 17770280861, 17872266058, 17973658579,
  18074458530, 18174666023, 18274281168, 18373304077, 18471734865, 18569573648, 18666820543, 18763475668, 18859539144, 18955011092,
  19049891633, 19144180890, 19237878987, 19330986048, 19423502197, 19515427559, 19606762260, 19697506424, 19787660176, 19877223641,
  19966196943, 20054580207, 20142373555, 20229577111, 20316190996, 20402215331, 20487650235, 20572495828, 20656752226, 20740419545,
  20823497899, 20905987399, 20987888156, 21069200278, 21149923871, 21230059041, 21309605898, 21388564548, 21466935094, 21544717637,
  21621912272, 21698519092, 21774538186, 21849969639, 21924813534, 21999069950, 22072738962, 22145820640, 22218315048, 22290222245,
  22361542286, 22432275220, 22502421091, 22571979937, 22640951789, 22709336674, 22777134611, 22844345613, 22910969688, 22977006835,
  23042457049, 23107320318, 23171596623, 23235285935, 23298388220, 23360903433, 23422831522, 23484172427, 23544926078, 23605092396,
  23664671293, 23723662671, 23782066423, 23839882430, 23897110564, 23953750687, 24009802649, 24065266288, 24120141431, 24174427894,
  24228125477, 24281233971, 24333753151, 24385682781, 24437022609, 24487772369, 24537931780, 24587500547, 24636478357, 24684864882,
  24732659778, 24779862681, 24826473211, 24872490969, 24917915536, 24962746474, 25006983324, 25050625606, 25093672818, 25136124434,
  25177979904, 25219238652, 25259900078, 25299963552, 25339428418, 25378293988, 25416559544, 25454224335, 25491287576, 25527748444,
  25563606078, 25598859577, 25633507996, 25667550344, 25700985581, 25733812614, 25766030293, 25797637406, 25828632673, 25859014741,
  25888782172, 25917933438, 25946466902, 25974380799, 26001676497, 26028355345, 26054418675, 26079867800, 26104704375, 26128930203,
  26152546527, 26175554573, 26197955524, 26219750570, 26240940884, 26261527621, 26281511919, 26300894871, 26319677579, 26337861127,
  26355446581, 26372434989, 26388827355, 26404624640, 26419827838, 26434437980, 26448455971, 26461882671, 26474719031, 26486965957,
  26498624363, 26509695285, 26520179545, 26530077919, 26539391191, 26548120186, 26556265652, 26563828318, 26570808896, 26577208078,
  26583026539, 26588264963, 26592924016, 26597004315, 26600506459, 26603431057, 26605778700, 26607550021, 26608745571, 26609365788,
  26609411154, 26608882131, 26607779706, 26606103847, 26603854987, 26601033542, 26597639905, 26593674450, 26589137531, 26584029481,
  26578350612, 26572101182, 26565281460, 26557891697, 26549932120, 26541402936, 26532304329, 26522636427, 26512399371, 26501593280,
  26490218250, 26478274356, 26465761611, 26452680043, 26439029656, 26424810433, 26410022331, 26394665283, 26378739198, 26362243961,
  26345179392, 26327545325, 26309341570, 26290567910, 26271224103, 26251309879, 26230825454, 26209771438, 26188147384, 26165952904,
  26143187494, 26119850620, 26095941809, 26071460468, 26046405973, 26020778223, 25994576528, 25967800167, 25940448385, 25912520396,
  25884015379, 25854932480, 25825270908, 25795029738, 25764208008, 25732804720, 25700818941, 25668249596, 25635095570, 25601355818,
  25567029142, 25532114639, 25496611138, 25460517310, 25423831782, 25386553135, 25348679902, 25310210691, 25271143936, 25231478022,
  25191211281, 25150341991, 25108868508, 25066788997, 25024101566, 24980804263, 24936895273, 24892372623, 24847233970, 24801477221,
  24755100141, 24708100292, 24660475401, 24612222858, 24563340273, 24513824839, 24463673886, 24412884595, 24361454039, 24309379218,
  24256657007, 24203284150, 24149257301, 24094572996, 24039227647, 23983217550, 23926538834, 23869187627, 23811159757, 23752450891,
  23693056525, 23632971975, 23572192359, 23510712594, 23448527372, 23385631151, 23322018134, 23257682315, 23192617305, 23126816393,
  23060272514, 22992978218, 22924925625, 22856106388, 22786511631, 22716131916, 22644957093, 22572976249, 22500177587, 22426548270,
  22352074235, 22276739908, 22200527856, 22123418261, 22045387283, 21966971940, 21888170527, 21808981314, 21729402560, 21649494104,
  21569283191, 21488675401, 21407668931, 21326257692, 21244444109, 21162226323, 21079602454, 20996570601, 20913124457, 20829266473,
  20744994689, 20660307122, 20575201771, 20489672091, 20403711451, 20317326895, 20230525549, 20143286801, 20055603793, 19967493073,
  19878947748, 19789970358, 19700582593, 19610748677, 19520461466, 19429723451, 19338542061, 19246905090, 19154810108, 19062254646,
  18969236227, 18875752332, 18781805514, 18687393225, 18592507711, 18497146316, 18401311628, 18305000958, 18208222227, 18110962052,
  18013201446, 17914948349, 17816199877, 17717046722, 17617314581, 17517083737, 17416351176, 17315113841, 17213368635, 17111112416,
  17008341999, 16905054154, 16801239704, 16696901232, 16592035367, 16486638688, 16380707725, 16274238954, 16167222610, 16059661261,
  15951551222, 15842888764, 15733670075, 15623884828, 15513535579, 15402618359, 15291129109, 15179063716, 15066418000, 14953187714,
  14839368536, 14724949148, 14609932018, 14494312603, 14378086279, 14261248341, 14143794003, 14025806165, 13907353200, 13788253763,
  13668517461, 13548124010, 13427067903, 13305358921, 13182975970, 13059913250, 12936259871, 12811914634, 12686871351, 12561123738,
  12434665352, 12307489628, 12179589882, 12050976403, 11921625021, 11791528606, 11660679833, 11529089248, 11396731161, 11263597773,
  11129699783, 10995010243, 10859578335, 10723357190, 10586318541, 10448453372, 10309752393, 10170206096, 10029825578, 9888579914,
  9746458810, 9603451711, 9459547723, 9314758142, 9169048938, 9022408239, 8874823840, 8726317465, 8576859945, 8426385879,
  8274935795, 8122483199, 7968990956, 7814484901, 7658904851, 7502286205, 7344554541, 7185731033, 7025786860, 6864701169,
  6702458018, 6539033099, 6374400899, 6208542482, 6041434173, 5873051429, 5703370480, 5532358965, 5360012795, 5186276582,
  5011118436, 4834504733, 4656399667, 4476764966, 4295560765, 4112743416, 3928267391, 3742083238, 3554149385, 3364393829,
  3172754612, 2979164527, 2783549848, 2585829649, 2385915229, 2183707702, 1979101116, 1771963899, 1562154490, 1349510018,
  1133839875, 914920107, 692476906, 466174911, 235586494, 0]

private def c172_out : List Nat :=
[0, 177187267, 353782924, 529786995, 705199504, 880020475, 1054249933, 1227887903, 1400934410, 1573389478,
  1745253133, 1916525401, 2087206306, 2257295875, 2426794133, 2595701105, 2764016816, 2931741292, 3098874558, 3265416639,
  3431367560, 3596727345, 3761496019, 3925673605, 4089260127, 4252255608, 4414660070, 4576473535, 4737696025, 4898327560,
  5058368160, 5217817845, 5376676633, 5534944542, 5692621589, 5849707789, 6006203158, 6162107709, 6317421454, 6472144405,
  6626276571, 6779817962, 6932768584, 7085128444, 7236897545, 7388075890, 7538663479, 7688660312, 7838066385, 7986881694,
  8135106231, 8282739988, 8429782952, 8576235110, 8722096446, 8867366941, 9012046573, 9156135317, 9299633147, 9442540032,
  9584855939, 9726580830, 9867714666, 10008257403, 10148208993, 10287569385, 10426338523, 10564516347, 10702102793, 10839097792,
  10975501271, 11111313151, 11246533348, 11381161772, 11515198328, 11648642914, 11781495422, 11913755737, 12045423737, 12176499293,
  12306982267, 12436872512, 12566169872, 12694874200, 12822985358, 12950503215, 13077427651, 13203758554, 13329495824, 13454639369,
  13579189105, 13703144954, 13826506847, 13949274721, 14071448520, 14193028196, 14314013707, 14434405018, 14554202100, 14673404930,
  14792013493, 14910027778, 15027447780, 15144273501, 15260504948, 15376142133, 15491185074, 15605633793, 15719488319, 15832748684,
  15945414928, 16057487093, 16168965228, 16279849384, 16390139618, 16499835990, 16608938565, 16717447411, 16825362600, 16932684206,
  17039412309, 17145546991, 17251088337, 17356036436, 17460391379, 17564153260, 17667322177, 17769898230, 17871881520, 17973272152,
  18074070232, 18174275872, 18273889182, 18372910274, 18471339263, 18569176264, 18666421395, 18763074775, 18859136523, 18954606761,
  19049485610, 19143773193, 19237469634, 19330575056, 19423089585, 19515013345, 19606346461, 19697089057, 19787241259, 19876803192,
  19965774980, 20054156747, 20141948617, 20229150712, 20315763153, 20401786062, 20487219558, 20572063760, 20656318785, 20739984748,
  20823061764, 20905549944, 20987449398, 21068760235, 21149482560, 21229616480, 21309162104, 21388119538, 21466488886, 21544270248,
  21621463719, 21698069393, 21774087358, 21849517699, 21924360499, 21998615838, 22072283790, 22145364425, 22217857807, 22289763996,
  22361083046, 22431815006, 22501959920, 22571517825, 22640488753, 22708872731, 22776669778, 22843879907, 22910503126, 22976539434,
  23041988826, 23106851290, 23171126806, 23234815346, 23297916875, 23360431349, 23422358716, 23483698916, 23544451878, 23604617524,
  23664195765, 23723186504, 23781589633, 23839405034, 23896632578, 23953272127, 24009323531, 24064786629, 24119661248, 24173947202,
  24227644293, 24280752311, 24333271031, 24385200217, 24436539617, 24487288965, 24537447980, 24587016367, 24635993813, 24684379990,
  24732174553, 24779377140, 24825987370, 24872004843, 24917429141, 24962259826, 25006496438, 25050138498, 25093185503, 25135636928,
  25177492222, 25218750810, 25259412091, 25299475436, 25338940188, 25377805659, 25416071132, 25453735855, 25490799043, 25527259873,
  25563117485, 25598370977, 25633019404, 25667061775, 25700497050, 25733324136, 25765541883, 25797149079, 25828144444, 25858526624,
  25888294182, 25917445589, 25945979209, 25973893277, 26001189160, 26027868208, 26053931752, 26079381106, 26104217924, 26128444009,
  26152060605, 26175068936, 26197470186, 26219265546, 26240456187, 26261043265, 26281027917, 26300411237, 26319194326, 26337378268,
  26354964129, 26371952958, 26388345759, 26404143491, 26419347149, 26433957764, 26447976241, 26461403440, 26474240312, 26486487762,
  26498146705, 26509218177, 26519702999, 26529601946, 26538915804, 26547645397, 26555791473, 26563354761, 26570335973, 26576735801,
  26582554920, 26587794014, 26592453748, 26596534741, 26600037590, 26602962904, 26605311274, 26607083333, 26608279633, 26608900612,
  26608946751, 26608418512, 26607316882, 26605641828, 26603393785, 26600573167, 26597180368, 26593215762, 26588679703, 26583572523,
  26577894535, 26571645996, 26564827176, 26557438324, 26549479669, 26540951417, 26531853753, 26522186803, 26511950709, 26501145590,
  26489771543, 26477828641, 26465316898, 26452236341, 26438586976, 26424368784, 26409581722, 26394225724, 26378300699, 26361806531,
  26344743040, 26327110061, 26308907403, 26290134849, 26270792157, 26250879058, 26230395766, 26209342893, 26187719991, 26165526672,
  26142762431, 26119426735, 26095519111, 26071038966, 26045985676, 26020359139, 25994158665, 25967383533, 25940032989, 25912106246,
  25883602484, 25854520848, 25824860548, 25794620658, 25763800216, 25732398224, 25700413749, 25667845716, 25634693010, 25600954585,
  25566629245, 25531716085, 25496213935, 25460121466, 25423437305, 25386160032, 25348288181, 25309820359, 25270755001, 25231090491,
  25190825161, 25149957291, 25108485234, 25066407157, 25023721167, 24980425312, 24936517777, 24891996589, 24846859405, 24801104133,
  24754728537, 24707730179, 24660106786, 24611855747, 24562974673, 24513460757, 24463311329, 24412523569, 24361094552, 24309021276,
  24256300616, 24202929317, 24148904033, 24094221299, 24038877527, 23982869014, 23926191888, 23868842277, 23810816009, 23752108752,
  23692716001, 23632633072, 23571855084, 23510376953, 23448193371, 23385298796, 23321687431, 23257353270, 23192289924, 23126490681,
  23059948478, 22992655863, 22924604957, 22855787413, 22786194355, 22715816344, 22644643231, 22572664102, 22499867161, 22426239571,
  22351767269, 22276434680, 22200224372, 22123116526, 22045087302, 21966673713, 21887874055, 21808686596, 21729109596, 21649202894,
  21568993736, 21488387700, 21407382984, 21325973500, 21244161672, 21161945641, 21079323526, 20996293428, 20912849038, 20828992808,
  20744722778, 20660036965, 20574933368, 20489405442, 20403446556, 20317063754, 20230264162, 20143027169, 20055345916, 19967236950,
  19878693380, 19789717744, 19700331733, 19610499571, 19520214114, 19429477854, 19338298218, 19246663001, 19154569773, 19062016066,
  18968999402, 18875517261, 18781572197, 18687161662, 18592277902, 18496918261, 18401085327, 18304776411, 18207999434, 18110741013,
  18012982162, 17914730819, 17815984101, 17716832700, 17617102313, 17516873224, 17416142417, 17314906837, 17213163385, 17110908920,
  17008140257, 16904854167, 16801041471, 16696704754, 16591840643, 16486445719, 16380516510, 16274049494, 16167034904, 16059475309,
  15951367024, 15842706320, 15733489385, 15623705892, 15513358397, 15402442932, 15290955436, 15178891797, 15066247836, 14953019304,
  14839201881, 14724784247, 14609768872, 14494151212, 14377926643, 14261090460, 14143637876, 14025651792, 13907200581, 13788102898,
  13668368351, 13547976654, 13426922301, 13305215073, 13182833876, 13059772910, 12936121285, 12811777802, 12686736273, 12560990415,
  12434533783, 12307359814, 12179461822, 12050850098, 11921500470, 11791405809, 11660558790, 11528969959, 11396613627, 11263481994,
  11129585758, 10994897972, 10859467819, 10723248428, 10586211534, 10448348119, 10309648894, 10170104351, 10029725587, 9888481677,
  9746362328, 9603356984, 9459454750, 9314666923, 9168959473, 9022320528, 8874737883, 8726233262, 8576777496, 8426305184,
  8274856854, 8122406013, 7968915524, 7814411224, 7658832928, 7502216036, 7344486127, 7185664373, 7025721955, 6864638018,
  6702396621, 6538973456, 6374343010, 6208486347, 6041379792, 5872998802, 5703319607, 5532309846, 5359965430, 5186230971,
  5011074580, 4834462631, 4656359320, 4476726373, 4295523926, 4112708331, 3928234060, 3742051661, 3554119563, 3364365761,
  3172728298, 2979139968, 2783527043, 2585808599, 2385895934, 2183690161, 1979085329, 1771949867, 1562142212, 1349499494,
  1133831105, 914913091, 692471644, 466171403, 235584740, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 595 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 465 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101621427 102409190 1000000 tailC_130_1024 465 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 317596958254 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    317596958254 * 787763 ^ 100 ≤ 14 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 14 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 595, (runPrimalTours 595 130 1024 100 (gsInitList180 595)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 595) (b := 130) (epsP := 1024) (s_sub_b := 465) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101621427) (bp := 102409190) (p := 787763) (q := 1000000)
    (D := 1000000000) (A := 317596958254) (B := 14) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 595 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 425) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 595 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 424) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 595 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 423) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 595 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 423) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 595 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 595 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 595 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 595 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 595 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 595 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 595 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 595 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 177186873 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 595 W14_D_FIN W14_EPS_172 (runCone 595 w14OuterCone c172_out) = 177186873 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 177186873 D24 (1964841 * 1964841) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 595 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 595 595 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 595 595 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 595, (gsSchedUQ24_180 595 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 595 w14OuterStages = (runPrimalTours 595 172 W14_EPS_172 19 (runPrimalTours 595 171 W14_EPS_172 4 (runPrimalTours 595 170 W14_EPS_172 7 (runPrimalTours 595 130 W14_EPS_PRE 100 (gsInitList180 595))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 595 w14OuterStages = (runPrimalTours 595 172 44000 19 (runPrimalTours 595 171 44000 4 (runPrimalTours 595 170 44000 7 (runPrimalTours 595 130 1024 100 (gsInitList180 595))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 595, (runPrimalTours 595 170 44000 7 (runPrimalTours 595 130 1024 100 (gsInitList180 595))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 595, (runPrimalTours 595 171 44000 4 (runPrimalTours 595 170 44000 7 (runPrimalTours 595 130 1024 100 (gsInitList180 595)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 595 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 595) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 595) (le_refl 595)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 595) (le_refl 595)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 177186873 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 595 W14_D_FIN W14_EPS_172
            (runCone 595 w14OuterCone (gsSchedUQ24_180 595 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 595 W14_D_FIN W14_EPS_172 (runCone 595 w14OuterCone c172_out) := hmono_n
      _ = 177186873 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((177186873 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1964841 * 1964841 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
