import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 515` Hermite Multiplier (`gamma = 978275 / 10000 = 97.827500`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x4 -> 171x3 -> 172x25` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `153786850` (`gamma_exact = 97.827457 <= 97.827500`).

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
def W14_GAMMA_NUM : Nat := 978275
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 4 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 25 W14_EPS_172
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
[0, 1298306432, 2591561088, 3879763968, 5162915072, 6441014400, 7714061952, 8982057728, 10245001728, 11502893952,
  12755734400, 14003523072, 15246259968, 16483945088, 17716578432, 18944160000, 20166689792, 21384167808, 22596594048, 23803968512,
  25006291200, 26203562112, 27395781248, 28582948608, 29765064192, 30942128000, 32114140032, 33281100288, 34443008768, 35599865472,
  36751670400, 37898423552, 39040124928, 40176774528, 41308372352, 42434918400, 43556412672, 44672855168, 45784245888, 46890584832,
  47991872000, 49088107392, 50179291008, 51265422848, 52346502912, 53422531200, 54493507712, 55559432448, 56620305408, 57676126592,
  58726896000, 59772613632, 60813279488, 61848893568, 62879455872, 63904966400, 64925425152, 65940832128, 66951187328, 67956490752,
  68956742400, 69951942272, 70942090368, 71927186688, 72907231232, 73882224000, 74852164992, 75817054208, 76776891648, 77731677312,
  78681411200, 79626093312, 80565723648, 81500302208, 82429828992, 83354304000, 84273727232, 85188098688, 86097418368, 87001686272,
  87900902400, 88795066752, 89684179328, 90568240128, 91447249152, 92321206400, 93190111872, 94053965568, 94912767488, 95766517632,
  96615216000, 97458862592, 98297457408, 99131000448, 99959491712, 100782931200, 101601318912, 102414654848, 103222939008, 104026171392,
  104824352000, 105617480832, 106405557888, 107188583168, 107966556672, 108739478400, 109507348352, 110270166528, 111027932928, 111780647552,
  112528310400, 113270921472, 114008480768, 114740988288, 115468444032, 116190848000, 116908200192, 117620500608, 118327749248, 119029946112,
  119727091200, 120419184512, 121106226048, 121788215808, 122465153792, 123137040000, 123803874432, 124465657088, 125122387968, 125774067072,
  126420694400, 127062269952, 127698793728, 128330265728, 128956685952, 129578054400, 130194371072, 130805635968, 131411849088, 132013010432,
  132609120000, 133200177792, 133786183808, 134367138048, 134943040512, 135513891200, 136079690112, 136640437248, 137196132608, 137746776192,
  138292368000, 138832908032, 139368396288, 139898832768, 140424217472, 140944550400, 141459831552, 141970060928, 142475238528, 142975364352,
  143470438400, 143960460672, 144445431168, 144925349888, 145400216832, 145870032000, 146334795392, 146794507008, 147249166848, 147698774912,
  148143331200, 148582835712, 149017288448, 149446689408, 149871038592, 150290336000, 150704581632, 151113775488, 151517917568, 151917007872,
  152311046400, 152700033152, 153083968128, 153462851328, 153836682752, 154205462400, 154569190272, 154927866368, 155281490688, 155630063232,
  155973584000, 156312052992, 156645470208, 156973835648, 157297149312, 157615411200, 157928621312, 158236779648, 158539886208, 158837940992,
  159130944000, 159418895232, 159701794688, 159979642368, 160252438272, 160520182400, 160782874752, 161040515328, 161293104128, 161540641152,
  161783126400, 162020559872, 162252941568, 162480271488, 162702549632, 162919776000, 163131950592, 163339073408, 163541144448, 163738163712,
  163930131200, 164117046912, 164298910848, 164475723008, 164647483392, 164814192000, 164975848832, 165132453888, 165284007168, 165430508672,
  165571958400, 165708356352, 165839702528, 165965996928, 166087239552, 166203430400, 166314569472, 166420656768, 166521692288, 166617676032,
  166708608000, 166794488192, 166875316608, 166951093248, 167021818112, 167087491200, 167148112512, 167203682048, 167254199808, 167299665792,
  167340080000, 167375442432, 167405753088, 167431011968, 167451219072, 167466374400, 167476477952, 167481529728, 167481529728, 167476477952,
  167466374400, 167451219072, 167431011968, 167405753088, 167375442432, 167340080000, 167299665792, 167254199808, 167203682048, 167148112512,
  167087491200, 167021818112, 166951093248, 166875316608, 166794488192, 166708608000, 166617676032, 166521692288, 166420656768, 166314569472,
  166203430400, 166087239552, 165965996928, 165839702528, 165708356352, 165571958400, 165430508672, 165284007168, 165132453888, 164975848832,
  164814192000, 164647483392, 164475723008, 164298910848, 164117046912, 163930131200, 163738163712, 163541144448, 163339073408, 163131950592,
  162919776000, 162702549632, 162480271488, 162252941568, 162020559872, 161783126400, 161540641152, 161293104128, 161040515328, 160782874752,
  160520182400, 160252438272, 159979642368, 159701794688, 159418895232, 159130944000, 158837940992, 158539886208, 158236779648, 157928621312,
  157615411200, 157297149312, 156973835648, 156645470208, 156312052992, 155973584000, 155630063232, 155281490688, 154927866368, 154569190272,
  154205462400, 153836682752, 153462851328, 153083968128, 152700033152, 152311046400, 151917007872, 151517917568, 151113775488, 150704581632,
  150290336000, 149871038592, 149446689408, 149017288448, 148582835712, 148143331200, 147698774912, 147249166848, 146794507008, 146334795392,
  145870032000, 145400216832, 144925349888, 144445431168, 143960460672, 143470438400, 142975364352, 142475238528, 141970060928, 141459831552,
  140944550400, 140424217472, 139898832768, 139368396288, 138832908032, 138292368000, 137746776192, 137196132608, 136640437248, 136079690112,
  135513891200, 134943040512, 134367138048, 133786183808, 133200177792, 132609120000, 132013010432, 131411849088, 130805635968, 130194371072,
  129578054400, 128956685952, 128330265728, 127698793728, 127062269952, 126420694400, 125774067072, 125122387968, 124465657088, 123803874432,
  123137040000, 122465153792, 121788215808, 121106226048, 120419184512, 119727091200, 119029946112, 118327749248, 117620500608, 116908200192,
  116190848000, 115468444032, 114740988288, 114008480768, 113270921472, 112528310400, 111780647552, 111027932928, 110270166528, 109507348352,
  108739478400, 107966556672, 107188583168, 106405557888, 105617480832, 104824352000, 104026171392, 103222939008, 102414654848, 101601318912,
  100782931200, 99959491712, 99131000448, 98297457408, 97458862592, 96615216000, 95766517632, 94912767488, 94053965568, 93190111872,
  92321206400, 91447249152, 90568240128, 89684179328, 88795066752, 87900902400, 87001686272, 86097418368, 85188098688, 84273727232,
  83354304000, 82429828992, 81500302208, 80565723648, 79626093312, 78681411200, 77731677312, 76776891648, 75817054208, 74852164992,
  73882224000, 72907231232, 71927186688, 70942090368, 69951942272, 68956742400, 67956490752, 66951187328, 65940832128, 64925425152,
  63904966400, 62879455872, 61848893568, 60813279488, 59772613632, 58726896000, 57676126592, 56620305408, 55559432448, 54493507712,
  53422531200, 52346502912, 51265422848, 50179291008, 49088107392, 47991872000, 46890584832, 45784245888, 44672855168, 43556412672,
  42434918400, 41308372352, 40176774528, 39040124928, 37898423552, 36751670400, 35599865472, 34443008768, 33281100288, 32114140032,
  30942128000, 29765064192, 28582948608, 27395781248, 26203562112, 25006291200, 23803968512, 22596594048, 21384167808, 20166689792,
  18944160000, 17716578432, 16483945088, 15246259968, 14003523072, 12755734400, 11502893952, 10245001728, 8982057728, 7714061952,
  6441014400, 5162915072, 3879763968, 2591561088, 1298306432, 0]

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
[0, 186025378, 371331370, 555917959, 739785126, 922932852, 1105361117, 1287069899, 1468059177, 1648328930,
  1827879135, 2006709769, 2184820811, 2362212238, 2538884027, 2714836156, 2890068603, 3064581347, 3238374367, 3411447642,
  3583801152, 3755434878, 3926348801, 4096542903, 4266017168, 4434771579, 4602806121, 4770120781, 4936715545, 5102590401,
  5267745339, 5432180349, 5595895423, 5758890554, 5921165736, 6082720965, 6243556238, 6403671553, 6563066910, 6721742310,
  6879697755, 7036933250, 7193448800, 7349244412, 7504320095, 7658675859, 7812311715, 7965227677, 8117423760, 8268899980,
  8419656354, 8569692901, 8719009642, 8867606599, 9015483795, 9162641255, 9309079004, 9454797070, 9599795480, 9744074265,
  9887633454, 10030473080, 10172593175, 10313993772, 10454674906, 10594636613, 10733878928, 10872401888, 11010205531, 11147289895,
  11283655018, 11419300940, 11554227700, 11688435337, 11821923891, 11954693403, 12086743912, 12218075458, 12348688080, 12478581818,
  12607756711, 12736212797, 12863950114, 12990968699, 13117268589, 13242849818, 13367712421, 13491856431, 13615281879, 13737988795,
  13859977207, 13981247142, 14101798625, 14221631678, 14340746321, 14459142572, 14576820446, 14693779955, 14810021108, 14925543911,
  15040348367, 15154434474, 15267802228, 15380451620, 15492382637, 15603595261, 15714089469, 15823865233, 15932922520, 16041261292,
  16148881503, 16255783103, 16361966034, 16467430231, 16572175622, 16676202127, 16779509657, 16882098116, 16983967397, 17085117384,
  17185547951, 17285258961, 17384250265, 17482521702, 17580073096, 17676904260, 17773014989, 17868405063, 17963074243, 18057022310,
  18150249061, 18242754312, 18334537894, 18425599655, 18515939458, 18605557187, 18694452737, 18782626017, 18870076951, 18956805477,
  19042811546, 19128095123, 19212656186, 19296494725, 19379610742, 19462004250, 19543675275, 19624623852, 19704850029, 19784353862,
  19863135417, 19941194770, 20018532007, 20095147221, 20171040514, 20246211996, 20320661784, 20394390003, 20467396785, 20539682269,
  20611246599, 20682089925, 20752212403, 20821614195, 20890295465, 20958256385, 21025497128, 21092017872, 21157818799, 21222900098,
  21287261972, 21350904624, 21413828258, 21476033080, 21537519296, 21598287112, 21658336735, 21717668369, 21776282224, 21834178508,
  21891357427, 21947819184, 22003563980, 22058592013, 22112903478, 22166498566, 22219377464, 22271540355, 22322987417, 22373718824,
  22423734744, 22473035339, 22521620765, 22569491173, 22616646708, 22663087509, 22708813707, 22753825425, 22798122776, 22841705864,
  22884574785, 22926729624, 22968170454, 23008897339, 23048910330, 23088209468, 23126794779, 23164666279, 23201823967, 23238267832,
  23273997849, 23309013974, 23343316150, 23376904303, 23409778340, 23441938154, 23473383616, 23504114582, 23534130885, 23563432339,
  23592018738, 23619889852, 23647045429, 23673485194, 23699208847, 23724216062, 23748506487, 23772079743, 23794935421, 23817073083,
  23838492262, 23859192457, 23879173135, 23898433726, 23916973624, 23934792184, 23951888721, 23968262509, 23983912777, 23998838707,
  24013039434, 24026514041, 24039261558, 24051280955, 24062571144, 24073130971, 24082959213, 24092054574, 24100415680, 24108041072,
  24114929198, 24121078407, 24126486939, 24131152911, 24135074307, 24138248957, 24140674517, 24142348433, 24143272827, 24143449867,
  24142881601, 24141569916, 24139516744, 24136723981, 24133194206, 24128928638, 24123929102, 24118197388, 24111735249, 24104544398,
  24096626514, 24087983236, 24078616167, 24068526827, 24057716743, 24046187406, 24033940269, 24020976746, 24007298214, 23992905963,
  23977801295, 23961985472, 23945459719, 23928225221, 23910283075, 23891634389, 23872280232, 23852221634, 23831459585, 23809995036,
  23787828897, 23764962039, 23741395239, 23717129286, 23692164928, 23666502873, 23640143787, 23613088294, 23585337651, 23556893631,
  23527756598, 23497926988, 23467405078, 23436191100, 23404285359, 23371687996, 23338399106, 23304419469, 23269749081, 23234387890,
  23198335796, 23161592651, 23124158257, 23086032366, 23047214812, 23007705244, 22967503258, 22926608399, 22885020294, 22842738377,
  22799762027, 22756090708, 22711723683, 22666660598, 22620900741, 22574443189, 22527286957, 22479430995, 22430874189, 22381615518,
  22331653732, 22280987512, 22229615467, 22177536134, 22124748147, 22071249889, 22017039666, 21962115701, 21906476400, 21850119955,
  21793044070, 21735246779, 21676725927, 21617479090, 21557504061, 21496798189, 21435359114, 21373183923, 21310269887, 21246614079,
  21182213432, 21117064782, 21051164801, 20984509992, 20917096739, 20848921271, 20779979660, 20710267823, 20639781462, 20568516279,
  20496467585, 20423630482, 20349999852, 20275570340, 20200336339, 20124291980, 20047431103, 19969747246, 19891233618, 19811883161,
  19731688319, 19650641117, 19568733128, 19485955423, 19402298521, 19317752334, 19232306094, 19145948303, 19058666543, 18970447407,
  18881276345, 18791137461, 18700013268, 18607884325, 18514728787, 18420521745, 18325233501, 18229469609, 18133237991, 18036525268,
  17939312456, 17841607496, 17743407507, 17644803185, 17545620229, 17445938926, 17345756263, 17245069188, 17143874605, 17042169377,
  16939950321, 16837214212, 16733951874, 16630165895, 16525852906, 16421009491, 16315632182, 16209717460, 16103255562, 15996249061,
  15888694275, 15780587480, 15671924866, 15562696112, 15452903777, 15342543897, 15231612417, 15120105228, 15008018154, 14895346953,
  14782087308, 14668227905, 14553771218, 14438712708, 14323047756, 14206771662, 14089879645, 13972454611, 13854564938, 13736029288,
  13616857273, 13497028614, 13376537810, 13255394649, 13133578043, 13011082199, 12887996233, 12764218953, 12639744178, 12514565632,
  12388676877, 12262071358, 12134742397, 12006700293, 11877920882, 11748397043, 11618121460, 11487104688, 11355321046, 11222762745,
  11089440493, 10955327352, 10820472515, 10684829122, 10548368919, 10411082900, 10272961787, 10133996084, 9994196901, 9853533327,
  9711995080, 9569571620, 9426252066, 9282047730, 9136924598, 8990870813, 8843874187, 8695956462, 8547088488, 8397204882,
  8246346192, 8094485946, 7941587029, 7787675300, 7632690599, 7476668350, 7319534158, 7161309223, 7001964755, 6841479930,
  6679838838, 6517017206, 6352989557, 6187736993, 6021235880, 5853461719, 5684390785, 5513990767, 5342257629, 5169136040,
  4994594171, 4818598464, 4641113184, 4462100138, 4281519545, 4099327850, 3915479628, 3729925540, 3542624140, 3353503564,
  3162502014, 2969552461, 2774581383, 2577508091, 2378244159, 2176691027, 1972743134, 1766269385, 1557128815, 1345159322,
  1130171320, 911942288, 690200566, 464614376, 234763251, 0]

private def eVec130 : List Nat :=
[0, 8977136, 17924149, 26840784, 35726787, 44581908, 53405896, 62198505, 70959489, 79688606,
  88385614, 97050275, 105682351, 114281609, 122847815, 131380739, 139880152, 148345828, 156777544, 165175077,
  173538208, 181866718, 190160393, 198419019, 206642384, 214830281, 222982502, 231098843, 239179101, 247223075,
  255230569, 263201386, 271135332, 279032216, 286891848, 294714042, 302498613, 310245378, 317954156, 325624769,
  333257041, 340850798, 348405868, 355922081, 363399271, 370837272, 378235920, 385595055, 392914519, 400194154,
  407433807, 414633324, 421792557, 428911356, 435989577, 443027075, 450023709, 456979340, 463893829, 470767044,
  477598849, 484389114, 491137711, 497844512, 504509393, 511132232, 517712907, 524251301, 530747296, 537200779,
  543611638, 549979762, 556305042, 562587373, 568826651, 575022772, 581175638, 587285150, 593351211, 599373728,
  605352607, 611287760, 617179097, 623026531, 628829979, 634589358, 640304587, 645975587, 651602281, 657184594,
  662722454, 668215788, 673664528, 679068605, 684427955, 689742512, 695012215, 700237003, 705416819, 710551604,
  715641305, 720685868, 725685240, 730639374, 735548220, 740411732, 745229866, 750002579, 754729829, 759411578,
  764047786, 768638419, 773183440, 777682818, 782136521, 786544520, 790906785, 795223292, 799494014, 803718928,
  807898014, 812031249, 816118616, 820160097, 824155677, 828105342, 832009078, 835866875, 839678722, 843444614,
  847164545, 850838515, 854466525, 858048579, 861584684, 865074849, 868519087, 871917412, 875269841, 878576393,
  881837090, 885051958, 888221021, 891344310, 894421855, 897453689, 900439849, 903380372, 906275299, 909124670,
  911928530, 914686925, 917399904, 920067515, 922689811, 925266846, 927798676, 930285357, 932726949, 935123514,
  937475113, 939781811, 942043675, 944260772, 946433172, 948560945, 950644163, 952682902, 954677236, 956627243,
  958533000, 960394588, 962212088, 963985583, 965715156, 967400892, 969042879, 970641205, 972195957, 973707226,
  975175104, 976599684, 977981059, 979319324, 980614575, 981866909, 983076423, 984243219, 985367394, 986449051,
  987488292, 988485219, 989439937, 990352550, 991223165, 992051887, 992838824, 993584085, 994287779, 994950015,
  995570904, 996150558, 996689088, 997186608, 997643230, 998059071, 998434243, 998768863, 999063046, 999316910,
  999530573, 999704151, 999837763, 999931529, 999985568, 1000000000, 999974946, 999910527, 999806864, 999664080,
  999482296, 999261637, 999002225, 998704183, 998367637, 997992710, 997579528, 997128215, 996638897, 996111701,
  995546751, 994944176, 994304100, 993626652, 992911959, 992160149, 991371348, 990545686, 989683290, 988784289,
  987848812, 986876987, 985868944, 984824811, 983744718, 982628795, 981477170, 980289975, 979067338, 977809390,
  976516261, 975188080, 973824979, 972427087, 970994535, 969527453, 968025972, 966490223, 964920468, 963316969,
  961679986, 960009777, 958306597, 956570700, 954802337, 953001759, 951169212, 949304943, 947409196, 945482214,
  943524235, 941535499, 939516243, 937466700, 935387105, 933277688, 931138679, 928970305, 926772792, 924546364,
  922291244, 920007653, 917695809, 915355930, 912988231, 910592927, 908170229, 905720349, 903243496, 900739876,
  898209697, 895653162, 893070474, 890461834, 887827442, 885167496, 882482192, 879771726, 877036291, 874276079,
  871491281, 868682086, 865848681, 862991253, 860109987, 857205066, 854276671, 851324984, 848350184, 845352448,
  842331953, 839288875, 836223385, 833135658, 830025864, 826894172, 823740752, 820565771, 817369394, 814151785,
  810913109, 807653527, 804373200, 801072288, 797750949, 794409340, 791047617, 787665935, 784264447, 780843305,
  777402662, 773942666, 770463467, 766965213, 763448050, 759912123, 756357576, 752784554, 749193198, 745583650,
  741956048, 738310532, 734647240, 730966309, 727267874, 723552070, 719819030, 716068887, 712301773, 708517818,
  704717152, 700899903, 697066199, 693216166, 689349930, 685467616, 681569347, 677655247, 673725436, 669780035,
  665819166, 661842946, 657851493, 653844926, 649823360, 645786910, 641735691, 637669816, 633589399, 629494552,
  625385384, 621262007, 617124529, 612973059, 608807706, 604628574, 600435772, 596229403, 592009572, 587776382,
  583529937, 579270339, 574997688, 570712084, 566413629, 562102419, 557778555, 553454691, 549130827, 544806963,
  540483099, 536159235, 531835371, 527511507, 523187643, 518863779, 514539915, 510216051, 505892187, 501568323,
  497244459, 492920595, 488596731, 484272867, 479949003, 475625139, 471301275, 466977411, 462653547, 458329683,
  454005819, 449681955, 445358091, 441034227, 436710363, 432386499, 428062635, 423738770, 419414905, 415091040,
  410767175, 406443310, 402119445, 397795580, 393471715, 389147850, 384823985, 380500120, 376176255, 371852390,
  367528525, 363204660, 358880795, 354556930, 350233065, 345909200, 341585335, 337261470, 332937605, 328613740,
  324289875, 319966010, 315642145, 311318280, 306994415, 302670550, 298346685, 294022820, 289698955, 285375090,
  281051225, 276727360, 272403495, 268079630, 263755765, 259431900, 255108035, 250784170, 246460305, 242136440,
  237812575, 233488710, 229164845, 224840980, 220517115, 216193250, 211869385, 207545520, 203221655, 198897790,
  194573925, 190250060, 185926195, 181602330, 177278465, 172954600, 168630735, 164306870, 159983005, 155659140,
  151335275, 147011410, 142687545, 138363680, 134039815, 129715950, 125392085, 121068220, 116744355, 112420490,
  108096625, 103772760, 99448895, 95125030, 90801165, 86477300, 82153435, 77829570, 73505705, 69181840,
  64857975, 60534110, 56210245, 51886380, 47562515, 43238650, 38914785, 34590920, 30267055, 25943190,
  21619325, 17295460, 12971595, 8647730, 4323865, 0]

private def u130 : List Nat :=
[0, 186025379, 371331371, 555917960, 739785127, 922932853, 1105361118, 1287069900, 1468059178, 1648328931,
  1827879136, 2006709770, 2184820812, 2362212239, 2538884028, 2714836157, 2890068604, 3064581348, 3238374368, 3411447643,
  3583801153, 3755434879, 3926348802, 4096542904, 4266017169, 4434771580, 4602806122, 4770120782, 4936715546, 5102590402,
  5267745340, 5432180350, 5595895424, 5758890555, 5921165737, 6082720966, 6243556239, 6403671554, 6563066911, 6721742311,
  6879697756, 7036933251, 7193448801, 7349244413, 7504320096, 7658675860, 7812311716, 7965227678, 8117423761, 8268899981,
  8419656355, 8569692902, 8719009643, 8867606600, 9015483796, 9162641256, 9309079005, 9454797071, 9599795481, 9744074266,
  9887633455, 10030473081, 10172593176, 10313993773, 10454674908, 10594636615, 10733878930, 10872401890, 11010205533, 11147289897,
  11283655020, 11419300942, 11554227702, 11688435339, 11821923893, 11954693405, 12086743914, 12218075460, 12348688082, 12478581820,
  12607756713, 12736212799, 12863950116, 12990968701, 13117268591, 13242849820, 13367712423, 13491856433, 13615281881, 13737988797,
  13859977209, 13981247144, 14101798627, 14221631680, 14340746323, 14459142574, 14576820448, 14693779957, 14810021110, 14925543913,
  15040348369, 15154434476, 15267802230, 15380451622, 15492382639, 15603595263, 15714089471, 15823865235, 15932922522, 16041261294,
  16148881505, 16255783105, 16361966036, 16467430233, 16572175624, 16676202129, 16779509659, 16882098118, 16983967399, 17085117386,
  17185547953, 17285258963, 17384250267, 17482521704, 17580073098, 17676904262, 17773014991, 17868405065, 17963074245, 18057022312,
  18150249063, 18242754314, 18334537896, 18425599657, 18515939460, 18605557189, 18694452739, 18782626019, 18870076953, 18956805479,
  19042811548, 19128095125, 19212656188, 19296494727, 19379610744, 19462004252, 19543675277, 19624623854, 19704850031, 19784353864,
  19863135419, 19941194772, 20018532009, 20095147223, 20171040516, 20246211998, 20320661786, 20394390005, 20467396787, 20539682271,
  20611246601, 20682089927, 20752212405, 20821614197, 20890295467, 20958256387, 21025497130, 21092017874, 21157818801, 21222900100,
  21287261974, 21350904626, 21413828260, 21476033082, 21537519298, 21598287114, 21658336737, 21717668371, 21776282226, 21834178510,
  21891357429, 21947819186, 22003563982, 22058592015, 22112903480, 22166498568, 22219377466, 22271540357, 22322987419, 22373718826,
  22423734746, 22473035341, 22521620767, 22569491175, 22616646710, 22663087511, 22708813709, 22753825427, 22798122778, 22841705866,
  22884574787, 22926729626, 22968170456, 23008897341, 23048910332, 23088209470, 23126794781, 23164666281, 23201823969, 23238267834,
  23273997851, 23309013976, 23343316152, 23376904305, 23409778342, 23441938156, 23473383618, 23504114584, 23534130887, 23563432341,
  23592018740, 23619889854, 23647045431, 23673485196, 23699208849, 23724216064, 23748506489, 23772079745, 23794935423, 23817073085,
  23838492264, 23859192459, 23879173137, 23898433728, 23916973626, 23934792186, 23951888723, 23968262511, 23983912779, 23998838709,
  24013039436, 24026514043, 24039261560, 24051280957, 24062571146, 24073130973, 24082959215, 24092054576, 24100415682, 24108041074,
  24114929200, 24121078409, 24126486941, 24131152913, 24135074309, 24138248959, 24140674519, 24142348435, 24143272829, 24143449869,
  24142881603, 24141569918, 24139516746, 24136723983, 24133194208, 24128928640, 24123929104, 24118197390, 24111735251, 24104544400,
  24096626516, 24087983238, 24078616169, 24068526829, 24057716745, 24046187408, 24033940271, 24020976748, 24007298216, 23992905965,
  23977801297, 23961985474, 23945459721, 23928225223, 23910283077, 23891634391, 23872280234, 23852221636, 23831459587, 23809995038,
  23787828899, 23764962041, 23741395241, 23717129288, 23692164930, 23666502875, 23640143789, 23613088296, 23585337653, 23556893633,
  23527756600, 23497926990, 23467405080, 23436191102, 23404285361, 23371687998, 23338399108, 23304419471, 23269749083, 23234387892,
  23198335798, 23161592653, 23124158259, 23086032368, 23047214814, 23007705246, 22967503260, 22926608401, 22885020296, 22842738379,
  22799762029, 22756090710, 22711723685, 22666660600, 22620900743, 22574443191, 22527286959, 22479430997, 22430874191, 22381615520,
  22331653734, 22280987514, 22229615469, 22177536136, 22124748149, 22071249891, 22017039668, 21962115703, 21906476402, 21850119957,
  21793044072, 21735246781, 21676725929, 21617479092, 21557504063, 21496798191, 21435359116, 21373183925, 21310269889, 21246614081,
  21182213434, 21117064784, 21051164803, 20984509994, 20917096741, 20848921273, 20779979662, 20710267825, 20639781464, 20568516281,
  20496467587, 20423630484, 20349999854, 20275570342, 20200336341, 20124291982, 20047431105, 19969747248, 19891233620, 19811883163,
  19731688321, 19650641119, 19568733130, 19485955425, 19402298523, 19317752336, 19232306096, 19145948305, 19058666545, 18970447409,
  18881276347, 18791137463, 18700013270, 18607884327, 18514728789, 18420521747, 18325233503, 18229469611, 18133237993, 18036525270,
  17939312458, 17841607498, 17743407509, 17644803187, 17545620231, 17445938928, 17345756265, 17245069190, 17143874607, 17042169379,
  16939950322, 16837214213, 16733951875, 16630165896, 16525852907, 16421009492, 16315632183, 16209717461, 16103255563, 15996249062,
  15888694276, 15780587481, 15671924867, 15562696113, 15452903778, 15342543898, 15231612418, 15120105229, 15008018155, 14895346954,
  14782087309, 14668227906, 14553771219, 14438712709, 14323047757, 14206771663, 14089879646, 13972454612, 13854564939, 13736029289,
  13616857274, 13497028615, 13376537811, 13255394650, 13133578044, 13011082200, 12887996234, 12764218954, 12639744179, 12514565633,
  12388676878, 12262071359, 12134742398, 12006700294, 11877920883, 11748397044, 11618121461, 11487104689, 11355321047, 11222762746,
  11089440494, 10955327353, 10820472516, 10684829123, 10548368920, 10411082901, 10272961788, 10133996085, 9994196902, 9853533328,
  9711995081, 9569571621, 9426252067, 9282047731, 9136924599, 8990870814, 8843874188, 8695956463, 8547088489, 8397204883,
  8246346193, 8094485947, 7941587030, 7787675301, 7632690600, 7476668351, 7319534159, 7161309224, 7001964756, 6841479931,
  6679838839, 6517017207, 6352989558, 6187736994, 6021235881, 5853461720, 5684390786, 5513990768, 5342257630, 5169136041,
  4994594172, 4818598465, 4641113185, 4462100139, 4281519546, 4099327851, 3915479629, 3729925541, 3542624141, 3353503565,
  3162502015, 2969552462, 2774581384, 2577508092, 2378244160, 2176691028, 1972743135, 1766269386, 1557128816, 1345159323,
  1130171321, 911942289, 690200567, 464614377, 234763252, 0]

private def c170_out : List Nat :=
[0, 160187019, 319754131, 478701100, 637027682, 794733628, 951818681, 1108282577, 1264125042, 1419345815,
  1573944645, 1727921295, 1881275540, 2034007168, 2186115975, 2337601768, 2488464364, 2638703589, 2788319279, 2937311280,
  3085679446, 3233423641, 3380543737, 3527039615, 3672911165, 3818158284, 3962780879, 4106778863, 4250152158, 4392900693,
  4535024405, 4676523238, 4817397143, 4957646079, 5097270012, 5236268915, 5374642767, 5512391554, 5649515268, 5786013907,
  5921887474, 6057135979, 6191759437, 6325757868, 6459131298, 6591879757, 6724003281, 6855501911, 6986375692, 7116624674,
  7246248911, 7375248462, 7503623391, 7631373763, 7758499649, 7885001125, 8010878269, 8136131163, 8260759890, 8384764538,
  8508145198, 8630901963, 8753034928, 8874544193, 8995429858, 9115692026, 9235330802, 9354346294, 9472738610, 9590507861,
  9707654159, 9824177617, 9940078350, 10055356473, 10170012103, 10284045357, 10397456353, 10510245210, 10622412046, 10733956979,
  10844880129, 10955181614, 11064861553, 11173920064, 11282357264, 11390173269, 11497368196, 11603942159, 11709895271, 11815227648,
  11919939409, 12024030671, 12127501548, 12230352153, 12332582596, 12434192984, 12535183421, 12635554008, 12735304845, 12834436029,
  12932947653, 13030839807, 13128112575, 13224766037, 13320800269, 13416215344, 13511011327, 13605188281, 13698746262, 13791685321,
  13884005504, 13975706850, 14066789394, 14157253163, 14247098181, 14336324464, 14424932023, 14512920860, 14600290970, 14687042341,
  14773174953, 14858688777, 14943583776, 15027859905, 15111517109, 15194555325, 15276974480, 15358774491, 15439955265, 15520516699,
  15600458680, 15679781083, 15758483772, 15836566599, 15914029404, 15990872014, 16067094243, 16142695893, 16217676751, 16292036590,
  16365775169, 16438892231, 16511387504, 16583260699, 16654511512, 16725139620, 16795144683, 16864526341, 16933284217, 17001417912,
  17068927008, 17135811066, 17202069624, 17267702196, 17332708273, 17397087320, 17460838776, 17523962051, 17586456529, 17648321562,
  17709556471, 17770160544, 17830133034, 17889473158, 17948180092, 18006252972, 18063690891, 18120492893, 18176657974, 18232185076,
  18287073082, 18341320813, 18394927022, 18447890384, 18500209493, 18551882846, 18602908832, 18653285709, 18703015014, 18752098264,
  18800537321, 18848334195, 18895490329, 18942007147, 18987886028, 19033128358, 19077735504, 19121708814, 19165049616, 19207759194,
  19249838838, 19291289820, 19332113392, 19372310787, 19411883193, 19450831750, 19489157635, 19526862059, 19563946105, 19600410808,
  19636257296, 19671486649, 19706099956, 19740098426, 19773483052, 19806254778, 19838414557, 19869963381, 19900902164, 19931231801,
  19960953166, 19990067113, 20018574478, 20046476106, 20073772822, 20100465400, 20126554595, 20152041172, 20176925876, 20201209494,
  20224892730, 20247976172, 20270460451, 20292346178, 20313634493, 20334325504, 20354419791, 20373917914, 20392820410, 20411127795,
  20428840563, 20445959188, 20462484121, 20478415757, 20493754503, 20508500745, 20522654845, 20536217144, 20549187959, 20561567549,
  20573356185, 20584554116, 20595161568, 20605178741, 20614605776, 20623442826, 20631690020, 20639347464, 20646415237, 20652893395,
  20658781967, 20664080957, 20668790303, 20672909957, 20676439845, 20679379866, 20681729892, 20683489768, 20684659827, 20685240802,
  20685232356, 20684634210, 20683445968, 20681667202, 20679297545, 20676336509, 20672783574, 20668638748, 20663901442, 20658571035,
  20652646873, 20646128267, 20639014495, 20631304799, 20622998486, 20614094724, 20604592646, 20594491345, 20583789983, 20572487574,
  20560583094, 20548075586, 20534963942, 20521247348, 20506924721, 20491994816, 20476456344, 20460307968, 20443548304, 20426176039,
  20408189689, 20389587716, 20370368529, 20350530484, 20330072011, 20308991351, 20287286684, 20264956129, 20241997945, 20218410228,
  20194190703, 20169337344, 20143847983, 20117720245, 20090951922, 20063540464, 20035483545, 20006778415, 19977422464, 19947412929,
  19916746939, 19885421547, 19853433681, 19820780135, 19787457613, 19753462697, 19718791846, 19683441399, 19647407527, 19610686399,
  19573273882, 19535165678, 19496357317, 19456844145, 19416621310, 19375683754, 19334026193, 19291643105, 19248528710, 19204677017,
  19160081647, 19114735895, 19068632699, 19021764605, 18974123727, 18925701704, 18876489642, 18826478076, 18775656822, 18724014925,
  18671540536, 18618220753, 18564041434, 18508986909, 18453039627, 18396179626, 18338382874, 18280198321, 18221624227, 18162720431,
  18103514179, 18043911050, 17983909241, 17923502663, 17862693741, 17801480616, 17739861408, 17677834216, 17615392733, 17552539410,
  17489272286, 17425589380, 17361488690, 17296963670, 17232007691, 17166627795, 17100831109, 17034597022, 16967918675, 16900812615,
  16833271951, 16765299222, 16696916117, 16628086861, 16558804310, 16489070956, 16418894226, 16348261915, 16277171593, 16205620792,
  16133607034, 16061127799, 15988185642, 15914778013, 15840897159, 15766540424, 15691710396, 15616404387, 15540630316, 15464374802,
  15387618857, 15310370421, 15232626609, 15154478115, 15075750635, 14996524452, 14916796551, 14836563877, 14755823331, 14674571772,
  14592806015, 14510522831, 14427713042, 14344379231, 14260518027, 14176126009, 14091199707, 14005735597, 13919723913, 13833167225,
  13746061847, 13658404050, 13570190021, 13481409435, 13392064847, 13302152288, 13211667699, 13120606967, 13028965912, 12936740286,
  12843925769, 12750511042, 12656498573, 12561883819, 12466662156, 12370828879, 12274379201, 12177396023, 12079947718, 11981852942,
  11883121301, 11783732510, 11683681064, 11582976743, 11481598453, 11379540393, 11276891675, 11173551098, 11069512475, 10964769523,
  10859315797, 10753144734, 10646249649, 10538640831, 10430294110, 10321202356, 10211358244, 10100772319, 9989418893, 9877290166,
  9764396837, 9650711958, 9536284711, 9421068227, 9305034239, 9188173731, 9070477413, 8951935776, 8832559918, 8712318915,
  8591202472, 8469200034, 8346300707, 8222515787, 8097811244, 7972175206, 7845595467, 7718093752, 7589640893, 7460171487,
  7329726063, 7198278128, 7065790545, 6932289151, 6797713762, 6662099777, 6525372774, 6387553927, 6248614415, 6108533385,
  5967294895, 5824874637, 5681247097, 5536393341, 5390289693, 5242911610, 5094235321, 4944228467, 4792886957, 4640155405,
  4486001920, 4330392878, 4173292473, 4014662433, 3854462892, 3692650203, 3529178838, 3363999346, 3197070154, 3028319258,
  2857684702, 2685099278, 2510489260, 2333773722, 2154863963, 1973661097, 1790059172, 1603926616, 1415121867, 1223482056,
  1028816573, 830901466, 629462925, 424165590, 214581833, 0]

private def c171_out : List Nat :=
[0, 155532731, 310465519, 464798200, 618530599, 771662534, 924193831, 1076124325, 1227453861, 1378182296,
  1528309497, 1677835340, 1826759710, 1975082500, 2122803610, 2269922950, 2416440436, 2562355992, 2707669549, 2852381046,
  2996490429, 3139997651, 3282902671, 3425205456, 3566905978, 3708004216, 3848500156, 3988393789, 4127685112, 4266374128,
  4404460845, 4541945278, 4678827447, 4815107378, 4950785102, 5085860654, 5220334074, 5354205407, 5487474703, 5620142015,
  5752207401, 5883670923, 6014532647, 6144792642, 6274450981, 6403507741, 6531963003, 6659816850, 6787069369, 6913720650,
  7039770786, 7165219872, 7290068005, 7414315289, 7537961827, 7661007724, 7783453088, 7905298028, 8026542655, 8147187082,
  8267231423, 8386675795, 8505520315, 8623765101, 8741410273, 8858455951, 8974902257, 9090749313, 9205997241, 9320646164,
  9434696205, 9548147487, 9661000134, 9773254269, 9884910014, 9995967491, 10106426823, 10216288130, 10325551533, 10434217150,
  10542285101, 10649755502, 10756628468, 10862904113, 10968582550, 11073663889, 11178148238, 11282035707, 11385326408, 11488020452,
  11590117945, 11691618990, 11792523688, 11892832136, 11992544427, 12091660651, 12190180896, 12288105246, 12385433781, 12482166576,
  12578303701, 12673845221, 12768791197, 12863141684, 12956896731, 13050056383, 13142620678, 13234589649, 13325963323, 13416741719,
  13506924852, 13596512729, 13685505352, 13773902716, 13861704809, 13948911611, 14035523095, 14121539224, 14206959954, 14291785233,
  14376014999, 14459649181, 14542687700, 14625130465, 14706977378, 14788228329, 14868883198, 14948941855, 15028404159, 15107269957,
  15185539085, 15263211366, 15340286611, 15416764618, 15492645171, 15567928043, 15642612990, 15716699755, 15790188067, 15863077638,
  15935368164, 16007059326, 16078150788, 16148642195, 16218533176, 16287823339, 16356512274, 16424599551, 16492084719, 16558967307,
  16625246819, 16690922738, 16755994521, 16820461601, 16884323384, 16947579248, 17010228543, 17072270588, 17133704672, 17194530050,
  17254745942, 17314351532, 17373345965, 17431728344, 17489497730, 17546653135, 17603193524, 17659117807, 17714424837, 17769113404,
  17823182230, 17876629963, 17929455166, 17981656309, 18033231754, 18084179733, 18134501658, 18184198922, 18233272900, 18281725309,
  18329558015, 18376772321, 18423369512, 18469350830, 18514717523, 18559470822, 18603611939, 18647142069, 18690062362, 18732373976,
  18774078050, 18815175706, 18855668046, 18895556130, 18934840970, 18973523616, 19011605151, 19049086533, 19085968674, 19122252577,
  19157939198, 19193029504, 19227524582, 19261425304, 19294732495, 19327446990, 19359569661, 19391101306, 19422042702, 19452394609,
  19482157766, 19511332894, 19539920725, 19567921971, 19595337295, 19622167341, 19648412763, 19674074197, 19699152321, 19723647730,
  19747560906, 19770892373, 19793642637, 19815812729, 19837402657, 19858412897, 19878843905, 19898696116, 19917969945, 19936665786,
  19954784012, 19972324975, 19989288972, 20005676312, 20021487283, 20036722151, 20051381161, 20065464536, 20078972439, 20091905049,
  20104262522, 20116044990, 20127252563, 20137885290, 20147943234, 20157426435, 20166334909, 20174668647, 20182427617, 20189611762,
  20196220999, 20202255181, 20207714174, 20212597820, 20216905935, 20220638308, 20223794701, 20226375362, 20228380938, 20229811012,
  20230665225, 20230943101, 20230644136, 20229767885, 20228313782, 20226281232, 20223670163, 20220479913, 20216709786, 20212359054,
  20207426957, 20201912699, 20195815450, 20189134446, 20181868786, 20174017531, 20165579707, 20156554405, 20146940573, 20136737119,
  20125943019, 20114557098, 20102578476, 20090006004, 20076838374, 20063074232, 20048712180, 20033750770, 20018188629, 20002024211,
  19985255918, 19967882101, 19949901055, 19931311153, 19912110578, 19892297453, 19871869841, 19850825945, 19829163806, 19806881095,
  19783975734, 19760445500, 19736287969, 19711500880, 19686081634, 19660027854, 19633336742, 19606005640, 19578031737, 19549412117,
  19520143787, 19490223629, 19459648396, 19428414747, 19396519224, 19363958244, 19330728107, 19296824945, 19262244889, 19226983768,
  19191037250, 19154400831, 19117069824, 19079039346, 19040304309, 19000859399, 18960699068, 18919817511, 18878208713, 18835866274,
  18792783468, 18748953217, 18704368052, 18659020075, 18612900914, 18566001670, 18518312875, 18469824347, 18420525136, 18370403404,
  18319446267, 18267639606, 18214967785, 18161413297, 18106956237, 18051572655, 17995803003, 17939645550, 17883098556, 17826221860,
  17769042708, 17711466679, 17653491969, 17595112491, 17536330669, 17477144644, 17417552535, 17357552443, 17297138060, 17236311837,
  17175071813, 17113416007, 17051342417, 16988844497, 16925915618, 16862562822, 16798793236, 16734586249, 16669935002, 16604856042,
  16539342478, 16473396849, 16407040844, 16340238688, 16272983237, 16205276983, 16137127353, 16068522142, 15999458920, 15929935219,
  15859948561, 15789496426, 15718581369, 15647200840, 15575347086, 15503017451, 15430214523, 15356935613, 15283188642, 15208960227,
  15134231382, 15059010045, 14983293333, 14907171939, 14830471559, 14753272476, 14675571675, 14597366101, 14518652655, 14439428196,
  14359689539, 14279433455, 14198650765, 14117344054, 14035509950, 13953145032, 13870245829, 13786808819, 13702824235, 13618294647,
  13533216369, 13447585672, 13361398743, 13274645257, 13187327769, 13099442310, 13010984820, 12921951187, 12832337232, 12742138706,
  12651351289, 12559963662, 12467978293, 12375390639, 12282196076, 12188389899, 12093967321, 11999011243, 11903590038, 11807522361,
  11710817820, 11613456129, 11515431782, 11416754561, 11317403370, 11217372410, 11116750791, 11015437314, 10913425791, 10810709939,
  10707283313, 10603139350, 10498271365, 10392689647, 10286370026, 10179305371, 10071488358, 9962929533, 9853603207, 9743501580,
  9632635351, 9520977571, 9408577424, 9295388040, 9181381152, 9066547743, 8950878524, 8834363987, 8717015229, 8598801326,
  8479711983, 8359736645, 8238864418, 8117106597, 7994429154, 7870820216, 7746267577, 7620792962, 7494367202, 7366924896,
  7238506572, 7109085737, 6978625254, 6847150960, 6714602671, 6581015786, 6446315883, 6310524136, 6173611724, 6035557794,
  5896346403, 5755953244, 5614352804, 5471526147, 5327449598, 5182098615, 5035449426, 4887469671, 4738155261, 4587450809,
  4435324424, 4281742482, 4126669177, 3970066236, 3811893795, 3652108206, 3490663941, 3327511549, 3162609457, 2995885661,
  2827278205, 2656719881, 2484136963, 2309448525, 2132565866, 1953390099, 1771815274, 1587709818, 1400932169, 1211319457,
  1018681074, 822793067, 623381626, 420111391, 212554734, 0]

private def c172_m0 : List Nat :=
[0, 153787557, 306982228, 459583867, 611592334, 763007500, 913829244, 1064057454, 1213692031, 1362732882,
  1511179922, 1659033075, 1806292270, 1952957445, 2099028545, 2244505521, 2389388331, 2533676939, 2677371317, 2820471443,
  2962977300, 3104888878, 3246206173, 3386929186, 3527057923, 3666592398, 3805532627, 3943878634, 4081630446, 4218788096,
  4355351624, 4491321072, 4626696488, 4761477925, 4895665439, 5029259090, 5162258942, 5294665064, 5426477528, 5557696408,
  5688321784, 5818353738, 5947792355, 6076637723, 6204889934, 6332549082, 6459615264, 6586088581, 6711969134, 6837257028,
  6961952369, 7086055268, 7209565836, 7332484185, 7454810429, 7576544685, 7697687069, 7818237700, 7938196699, 8057564186,
  8176340283, 8294525113, 8412118799, 8529121465, 8645533236, 8761354237, 8876584593, 8991224428, 9105273868, 9218733037,
  9331602060, 9443881061, 9555570163, 9666669488, 9777179159, 9887099296, 9996430019, 10105171446, 10213323695, 10320886881,
  10427861118, 10534246518, 10640043191, 10745251245, 10849870786, 10953901920, 11057344757, 11160199403, 11262465961, 11364144532,
  11465235211, 11565738091, 11665653261, 11764980805, 11863720807, 11961873347, 12059438498, 12156416331, 12252806909, 12348610293,
  12443826536, 12538455688, 12632497793, 12725952888, 12818821005, 12911102170, 13002796402, 13093903715, 13184424116, 13274357605,
  13363704176, 13452463818, 13540636511, 13628222227, 13715220930, 13801632577, 13887457115, 13972694484, 14057344615, 14141407428,
  14224882835, 14307770738, 14390071030, 14471783592, 14552908296, 14633445003, 14713393565, 14792753819, 14871525592, 14949708699,
  15027302941, 15104308109, 15180723978, 15256550311, 15331786857, 15406433349, 15480489507, 15553955035, 15626829621, 15699112937,
  15770804638, 15841904361, 15912411725, 15982326331, 16051647761, 16120375576, 16188509317, 16256048505, 16322992636, 16389341185,
  16455093602, 16520249312, 16584807713, 16648768177, 16712130046, 16774892634, 16837055222, 16898617059, 16959577359, 17019935300,
  17079690021, 17138840621, 17197386154, 17255325630, 17312658009, 17369382197, 17425497045, 17481001340, 17535893803, 17590173080,
  17643837734, 17696886235, 17749316948, 17801128107, 17852321080, 17902897217, 17952857849, 18002204289, 18050938192, 18099061361,
  18146575038, 18193480450, 18239778780, 18285471218, 18330558936, 18375043090, 18418924816, 18462205209, 18504885370, 18546966383,
  18588449314, 18629335211, 18669625078, 18709319875, 18748420598, 18786928276, 18824843815, 18862168075, 18898902006, 18935046514,
  18970602514, 19005571042, 19039952919, 19073748920, 19106959831, 19139586475, 19171629601, 19203089939, 19233968199, 19264265074,
  19293981238, 19323117376, 19351674154, 19379652189, 19407052079, 19433874434, 19460119844, 19485788942, 19510882279, 19535400294,
  19559343468, 19582712263, 19605507666, 19627729644, 19649378632, 19670455044, 19690959274, 19710891696, 19730252664, 19749042510,
  19767261547, 19784910032, 19801988235, 19818496405, 19834434771, 19849803539, 19864602894, 19878832963, 19892493887, 19905585785,
  19918108753, 19930062866, 19941448136, 19952264592, 19962512239, 19972191058, 19981301006, 19989842017, 19997814000, 20005216840,
  20012050356, 20018314383, 20024008730, 20029133180, 20033687491, 20037671394, 20041085104, 20043929231, 20046203329, 20047907009,
  20049039766, 20049601068, 20049590441, 20049007291, 20047850995, 20046121452, 20043817972, 20040939833, 20037486281, 20033456529,
  20028849757, 20023665110, 20017901798, 20011558896, 20004635441, 19997130435, 19989042946, 19980371898, 19971116176, 19961274735,
  19950846377, 19939830199, 19928225030, 19916029541, 19903242359, 19889862065, 19875887192, 19861316347, 19846147966, 19830380432,
  19814012078, 19797041182, 19779466099, 19761284995, 19742495978, 19723097095, 19703086532, 19682462315, 19661222101, 19639363798,
  19616885170, 19593783780, 19570057354, 19545703282, 19520719175, 19495102224, 19468849761, 19441958965, 19414426911, 19386250598,
  19357426900, 19327952563, 19297824240, 19267038466, 19235591654, 19203480100, 19170699933, 19137247280, 19103117970, 19068307670,
  19032811876, 18996625903, 18959744870, 18922163694, 18883877066, 18844879445, 18805165033, 18764727824, 18723561430, 18681659139,
  18639013887, 18595618222, 18551464266, 18506543671, 18460847562, 18414366499, 18367090333, 18319008151, 18270108157, 18220377513,
  18169802156, 18118366512, 18066053148, 18012842246, 17958709965, 17904193320, 17849290605, 17794000089, 17738320032, 17682310273,
  17625998058, 17569288966, 17512181194, 17454668653, 17396753768, 17338434680, 17279709509, 17220576354, 17161028908, 17101069622,
  17040696535, 16979907666, 16918701013, 16857070030, 16795008088, 16732522229, 16669619580, 16606279530, 16542495220, 16478283197,
  16413636570, 16348557878, 16283068811, 16217133592, 16150745078, 16083905761, 16016623068, 15948884794, 15880688510, 15812031746,
  15742912025, 15673326827, 15603278707, 15532765115, 15461778299, 15390315602, 15318379611, 15245967639, 15173087605, 15099726128,
  15025864220, 14951509821, 14876660046, 14801405589, 14725572146, 14649240000, 14572406136, 14495067499, 14417220990, 14338863468,
  14259991749, 14180602602, 14100686850, 14020247076, 13939279909, 13857781928, 13775749663, 13693179590, 13610061944, 13526399293,
  13442187952, 13357424192, 13272104200, 13186217651, 13099767100, 13012748578, 12925158026, 12836991331, 12748244313, 12658912724,
  12568992244, 12478471554, 12387353122, 12295632405, 12203304779, 12110365539, 12016809898, 11922720758, 11828166490, 11732965751,
  11637128147, 11540633394, 11443475985, 11345665701, 11247181448, 11148017426, 11048262745, 10947816205, 10846671619, 10744822704,
  10642263015, 10538985989, 10434984941, 10330270160, 10224817476, 10118619759, 10011669684, 9903977796, 9795518407, 9686283717,
  9576284425, 9465493583, 9353960373, 9241637926, 9128497975, 9014531504, 8899729223, 8784081623, 8667599802, 8550252836,
  8432030430, 8312922029, 8192916739, 8072025856, 7950215350, 7827473349, 7703787648, 7579179970, 7453621148, 7327045779,
  7199494393, 7070940495, 6941346949, 6810739592, 6679058240, 6546338292, 6412505326, 6277580516, 6141535041, 6004348048,
  5866003595, 5726477374, 5585743871, 5443784152, 5300574541, 5156090495, 5010308243, 4863195426, 4714747954, 4564910439,
  4413650991, 4260935986, 4106729618, 3950993615, 3793688112, 3634769461, 3474192133, 3311906678, 3147871523, 2982014664,
  2814274145, 2644582758, 2472866777, 2299045276, 2123029554, 1944720725, 1764012837, 1580774318, 1394863607, 1206117833,
  1014346388, 819325318, 620780814, 418377516, 211687796, 0]

private def c172_out : List Nat :=
[0, 153786852, 306980821, 459581761, 611589533, 763004007, 913825062, 1064052586, 1213686480, 1362726651,
  1511173015, 1659025495, 1806284021, 1952948530, 2099018967, 2244495284, 2389377438, 2533665394, 2677359123, 2820458603,
  2962963818, 3104874758, 3246191418, 3386913799, 3527041908, 3666575758, 3805515366, 3943860755, 4081611953, 4218768993,
  4355331914, 4491300759, 4626675576, 4761456416, 4895643337, 5029236399, 5162235666, 5294641206, 5426453091, 5557671397,
  5688296202, 5818327588, 5947765641, 6076610449, 6204862103, 6332520698, 6459586331, 6586059102, 6711939113, 6837226469,
  6961921275, 7086023643, 7209533683, 7332451508, 7454777233, 7576510973, 7697652845, 7818202968, 7938161462, 8057528448,
  8176304047, 8294488383, 8412081579, 8529083759, 8645495048, 8761315570, 8876545450, 8991184814, 9105233786, 9218692491,
  9331561054, 9443839598, 9555528247, 9666627123, 9777136349, 9887056045, 9996386330, 10105127323, 10213279142, 10320841902,
  10427815716, 10534200697, 10639996955, 10745204597, 10849823730, 10953854460, 11057296897, 11160151147, 11262417313, 11364095495,
  11465185789, 11565688287, 11665603079, 11764930249, 11863669881, 11961822054, 12059386842, 12156364315, 12252754538, 12348557570,
  12443773465, 12538402273, 12632444037, 12725898795, 12818766579, 12911047414, 13002741321, 13093848312, 13184368395, 13274301569,
  13363647830, 13452407165, 13540579554, 13628164970, 13715163377, 13801574731, 13887398981, 13972636065, 14057285914, 14141348449,
  14224823582, 14307711215, 14390011240, 14471723539, 14552847984, 14633384436, 14713332745, 14792692750, 14871464278, 14949647143,
  15027241148, 15104246082, 15180661720, 15256487826, 15331724148, 15406370421, 15480426363, 15553891679, 15626766056, 15699049167,
  15770740666, 15841840191, 15912347361, 15982261776, 16051583018, 16120310649, 16188444210, 16255983221, 16322927179, 16389275558,
  16455027809, 16520183356, 16584741598, 16648701906, 16712063623, 16774826062, 16836988504, 16898550199, 16959510360, 17019868166,
  17079622756, 17138773228, 17197318637, 17255257992, 17312590253, 17369314327, 17425429064, 17480933252, 17535825611, 17590104787,
  17643769344, 17696817751, 17749248373, 17801059445, 17852252334, 17902828390, 17952788944, 18002135310, 18050869142, 18098992243,
  18146505856, 18193411207, 18239709479, 18285401862, 18330489529, 18374973634, 18418855315, 18462135666, 18504815788, 18546896765,
  18588379663, 18629265530, 18669555371, 18709250145, 18748350847, 18786858508, 18824774032, 18862098280, 18898832202, 18934976704,
  18970532701, 19005501228, 19039883107, 19073679113, 19106890032, 19139516687, 19171559827, 19203020181, 19233898460, 19264195357,
  19293911546, 19323047712, 19351604520, 19379582588, 19406982513, 19433804906, 19460050356, 19485719497, 19510812880, 19535330943,
  19559274168, 19582643017, 19605438476, 19627660513, 19649309562, 19670386037, 19690890333, 19710822824, 19730183863, 19748973783,
  19767192896, 19784841459, 19801919742, 19818427995, 19834366446, 19849735302, 19864534747, 19878764908, 19892425926, 19905517921,
  19918040988, 19929995202, 19941380576, 19952197138, 19962444893, 19972123822, 19981233883, 19989775009, 19997747109, 20005150068,
  20011983705, 20018247855, 20023942327, 20029066905, 20033621346, 20037605381, 20041019225, 20043863488, 20046137724, 20047841544,
  20048974443, 20049535889, 20049525408, 20048942406, 20047786260, 20046056869, 20043753542, 20040875559, 20037422165, 20033392573,
  20028785963, 20023601480, 20017838334, 20011495599, 20004572313, 19997067478, 19988980162, 19980309289, 19971053744, 19961212481,
  19950784303, 19939768307, 19928163322, 19915968019, 19903181024, 19889800919, 19875826237, 19861255585, 19846087398, 19830320060,
  19813951903, 19796981207, 19779406325, 19761225424, 19742436611, 19723037934, 19703027578, 19682403570, 19661163567, 19639305476,
  19616827063, 19593725889, 19569999680, 19545645827, 19520661940, 19495045211, 19468792972, 19441902401, 19414370574, 19386194489,
  19357371021, 19327896915, 19297768824, 19266983284, 19235536708, 19203425391, 19170645463, 19137193050, 19103063981, 19068253924,
  19032758374, 18996572647, 18959691862, 18922110934, 18883824556, 18844827186, 18805113026, 18764676071, 18723509933, 18681607899,
  18638962905, 18595567500, 18551413805, 18506493472, 18460797626, 18414316828, 18367040928, 18318959014, 18270059288, 18220328914,
  18169753829, 18118318458, 18066005368, 18012794741, 17958662737, 17904146368, 17849243929, 17793953690, 17738273909, 17682264426,
  17625952487, 17569243671, 17512136175, 17454623910, 17396709301, 17338390489, 17279665594, 17220532715, 17160985545, 17101026535,
  17040653725, 16979865132, 16918658755, 16857028049, 16794966383, 16732480801, 16669578428, 16606238654, 16542454620, 16478242874,
  16413596523, 16348518107, 16283029316, 16217094374, 16150706137, 16083867096, 16016584680, 15948846683, 15880650675, 15811994187,
  15742874742, 15673289821, 15603241977, 15532728662, 15461742122, 15390279701, 15318343987, 15245932291, 15173052533, 15099691332,
  15025829700, 14951475577, 14876626079, 14801371898, 14725538731, 14649206861, 14572373274, 14495034913, 14417188681, 14338831436,
  14259959993, 14180571122, 14100655646, 14020216148, 13939249257, 13857751552, 13775719563, 13693149766, 13610032396, 13526370021,
  13442158956, 13357395472, 13272075757, 13186189484, 13099739209, 13012720963, 12925130687, 12836964268, 12748217526, 12658886214,
  12568966010, 12478445596, 12387327440, 12295606999, 12203279649, 12110340685, 12016785321, 11922696457, 11828142465, 11732942002,
  11637104674, 11540610197, 11443453064, 11345643056, 11247159079, 11147995333, 11048240928, 10947794665, 10846650356, 10744801717,
  10642242305, 10538965555, 10434964783, 10330250278, 10224797870, 10118600429, 10011650630, 9903959019, 9795499906, 9686265492,
  9576266476, 9465475910, 9353942976, 9241620805, 9128481130, 9014514935, 8899712930, 8784065606, 8667584061, 8550237371,
  8432015241, 8312907116, 8192902102, 8072011495, 7950201265, 7827459540, 7703774115, 7579166714, 7453608168, 7327033076,
  7199481966, 7070928344, 6941335075, 6810727994, 6679046918, 6546327246, 6412494556, 6277570022, 6141524823, 6004338106,
  5865993929, 5726467984, 5585734758, 5443775315, 5300565980, 5156082210, 5010300234, 4863187693, 4714740497, 4564903258,
  4413644086, 4260929357, 4106723265, 3950987538, 3793682311, 3634763936, 3474186885, 3311901706, 3147866827, 2982010245,
  2814270002, 2644578891, 2472863186, 2299041961, 2123026515, 1944717962, 1764010350, 1580772107, 1394861672, 1206116174,
  1014345005, 819324211, 620779984, 418376963, 211687520, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 515 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 385 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 93646518 94372460 1000000 tailC_130_1024 385 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 245970487284 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    245970487284 * 725942 ^ 80 ≤ 2 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 515, (runPrimalTours 515 130 1024 80 (gsInitList180 515)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 515) (b := 130) (epsP := 1024) (s_sub_b := 385) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 93646518) (bp := 94372460) (p := 725942) (q := 1000000)
    (D := 1000000000) (A := 245970487284) (B := 2) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 515 170 44000 4 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 345) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 515 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 344) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 515 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 343) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 515 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 343) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 515 172 44000 25 c171_out = c172_out := by
  have ha0 : runPrimalTours 515 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 515 172 44000 25 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 515 172 44000 t c171_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 515 172 44000 14 11 c171_out).trans
        ((congrArg (runPrimalTours 515 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 515 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 515 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 153786850 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 515 W14_D_FIN W14_EPS_172 (runCone 515 w14OuterCone c172_out) = 153786850 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 153786850 D24 (978275 * 978275) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 515 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 515 515 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 515 515 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 515, (gsSchedUQ24_180 515 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 515 w14OuterStages = (runPrimalTours 515 172 W14_EPS_172 25 (runPrimalTours 515 171 W14_EPS_172 3 (runPrimalTours 515 170 W14_EPS_172 4 (runPrimalTours 515 130 W14_EPS_PRE 80 (gsInitList180 515))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 515 w14OuterStages = (runPrimalTours 515 172 44000 25 (runPrimalTours 515 171 44000 3 (runPrimalTours 515 170 44000 4 (runPrimalTours 515 130 1024 80 (gsInitList180 515))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 515, (runPrimalTours 515 170 44000 4 (runPrimalTours 515 130 1024 80 (gsInitList180 515))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 515, (runPrimalTours 515 171 44000 3 (runPrimalTours 515 170 44000 4 (runPrimalTours 515 130 1024 80 (gsInitList180 515)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 515 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 515) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 515) (le_refl 515)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 515) (le_refl 515)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 153786850 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 515 W14_D_FIN W14_EPS_172
            (runCone 515 w14OuterCone (gsSchedUQ24_180 515 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 515 W14_D_FIN W14_EPS_172 (runCone 515 w14OuterCone c172_out) := hmono_n
      _ = 153786850 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((153786850 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((978275 * 978275 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
