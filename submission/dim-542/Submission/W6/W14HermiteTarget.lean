import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 542` Hermite Multiplier (`gamma = 1237875 / 10000 = 123.787500`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 169x2 -> 170x4 -> 171x3 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `161684164` (`gamma_exact = 123.787153 <= 123.787500`).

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
def W14_GAMMA_NUM : Nat := 1237875
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1366505408, 2727959040, 4084360896, 5435710976, 6782009280, 8123255808, 9459450560, 10790593536, 12116684736,
  13437724160, 14753711808, 16064647680, 17370531776, 18671364096, 19967144640, 21257873408, 22543550400, 23824175616, 25099749056,
  26370270720, 27635740608, 28896158720, 30151525056, 31401839616, 32647102400, 33887313408, 35122472640, 36352580096, 37577635776,
  38797639680, 40012591808, 41222492160, 42427340736, 43627137536, 44821882560, 46011575808, 47196217280, 48375806976, 49550344896,
  50719831040, 51884265408, 53043648000, 54197978816, 55347257856, 56491485120, 57630660608, 58764784320, 59893856256, 61017876416,
  62136844800, 63250761408, 64359626240, 65463439296, 66562200576, 67655910080, 68744567808, 69828173760, 70906727936, 71980230336,
  73048680960, 74112079808, 75170426880, 76223722176, 77271965696, 78315157440, 79353297408, 80386385600, 81414422016, 82437406656,
  83455339520, 84468220608, 85476049920, 86478827456, 87476553216, 88469227200, 89456849408, 90439419840, 91416938496, 92389405376,
  93356820480, 94319183808, 95276495360, 96228755136, 97175963136, 98118119360, 99055223808, 99987276480, 100914277376, 101836226496,
  102753123840, 103664969408, 104571763200, 105473505216, 106370195456, 107261833920, 108148420608, 109029955520, 109906438656, 110777870016,
  111644249600, 112505577408, 113361853440, 114213077696, 115059250176, 115900370880, 116736439808, 117567456960, 118393422336, 119214335936,
  120030197760, 120841007808, 121646766080, 122447472576, 123243127296, 124033730240, 124819281408, 125599780800, 126375228416, 127145624256,
  127910968320, 128671260608, 129426501120, 130176689856, 130921826816, 131661912000, 132396945408, 133126927040, 133851856896, 134571734976,
  135286561280, 135996335808, 136701058560, 137400729536, 138095348736, 138784916160, 139469431808, 140148895680, 140823307776, 141492668096,
  142156976640, 142816233408, 143470438400, 144119591616, 144763693056, 145402742720, 146036740608, 146665686720, 147289581056, 147908423616,
  148522214400, 149130953408, 149734640640, 150333276096, 150926859776, 151515391680, 152098871808, 152677300160, 153250676736, 153819001536,
  154382274560, 154940495808, 155493665280, 156041782976, 156584848896, 157122863040, 157655825408, 158183736000, 158706594816, 159224401856,
  159737157120, 160244860608, 160747512320, 161245112256, 161737660416, 162225156800, 162707601408, 163184994240, 163657335296, 164124624576,
  164586862080, 165044047808, 165496181760, 165943263936, 166385294336, 166822272960, 167254199808, 167681074880, 168102898176, 168519669696,
  168931389440, 169338057408, 169739673600, 170136238016, 170527750656, 170914211520, 171295620608, 171671977920, 172043283456, 172409537216,
  172770739200, 173126889408, 173477987840, 173824034496, 174165029376, 174500972480, 174831863808, 175157703360, 175478491136, 175794227136,
  176104911360, 176410543808, 176711124480, 177006653376, 177297130496, 177582555840, 177862929408, 178138251200, 178408521216, 178673739456,
  178933905920, 179189020608, 179439083520, 179684094656, 179924054016, 180158961600, 180388817408, 180613621440, 180833373696, 181048074176,
  181257722880, 181462319808, 181661864960, 181856358336, 182045799936, 182230189760, 182409527808, 182583814080, 182753048576, 182917231296,
  183076362240, 183230441408, 183379468800, 183523444416, 183662368256, 183796240320, 183925060608, 184048829120, 184167545856, 184281210816,
  184389824000, 184493385408, 184591895040, 184685352896, 184773758976, 184857113280, 184935415808, 185008666560, 185076865536, 185140012736,
  185198108160, 185251151808, 185299143680, 185342083776, 185379972096, 185412808640, 185440593408, 185463326400, 185481007616, 185493637056,
  185501214720, 185503740608, 185501214720, 185493637056, 185481007616, 185463326400, 185440593408, 185412808640, 185379972096, 185342083776,
  185299143680, 185251151808, 185198108160, 185140012736, 185076865536, 185008666560, 184935415808, 184857113280, 184773758976, 184685352896,
  184591895040, 184493385408, 184389824000, 184281210816, 184167545856, 184048829120, 183925060608, 183796240320, 183662368256, 183523444416,
  183379468800, 183230441408, 183076362240, 182917231296, 182753048576, 182583814080, 182409527808, 182230189760, 182045799936, 181856358336,
  181661864960, 181462319808, 181257722880, 181048074176, 180833373696, 180613621440, 180388817408, 180158961600, 179924054016, 179684094656,
  179439083520, 179189020608, 178933905920, 178673739456, 178408521216, 178138251200, 177862929408, 177582555840, 177297130496, 177006653376,
  176711124480, 176410543808, 176104911360, 175794227136, 175478491136, 175157703360, 174831863808, 174500972480, 174165029376, 173824034496,
  173477987840, 173126889408, 172770739200, 172409537216, 172043283456, 171671977920, 171295620608, 170914211520, 170527750656, 170136238016,
  169739673600, 169338057408, 168931389440, 168519669696, 168102898176, 167681074880, 167254199808, 166822272960, 166385294336, 165943263936,
  165496181760, 165044047808, 164586862080, 164124624576, 163657335296, 163184994240, 162707601408, 162225156800, 161737660416, 161245112256,
  160747512320, 160244860608, 159737157120, 159224401856, 158706594816, 158183736000, 157655825408, 157122863040, 156584848896, 156041782976,
  155493665280, 154940495808, 154382274560, 153819001536, 153250676736, 152677300160, 152098871808, 151515391680, 150926859776, 150333276096,
  149734640640, 149130953408, 148522214400, 147908423616, 147289581056, 146665686720, 146036740608, 145402742720, 144763693056, 144119591616,
  143470438400, 142816233408, 142156976640, 141492668096, 140823307776, 140148895680, 139469431808, 138784916160, 138095348736, 137400729536,
  136701058560, 135996335808, 135286561280, 134571734976, 133851856896, 133126927040, 132396945408, 131661912000, 130921826816, 130176689856,
  129426501120, 128671260608, 127910968320, 127145624256, 126375228416, 125599780800, 124819281408, 124033730240, 123243127296, 122447472576,
  121646766080, 120841007808, 120030197760, 119214335936, 118393422336, 117567456960, 116736439808, 115900370880, 115059250176, 114213077696,
  113361853440, 112505577408, 111644249600, 110777870016, 109906438656, 109029955520, 108148420608, 107261833920, 106370195456, 105473505216,
  104571763200, 103664969408, 102753123840, 101836226496, 100914277376, 99987276480, 99055223808, 98118119360, 97175963136, 96228755136,
  95276495360, 94319183808, 93356820480, 92389405376, 91416938496, 90439419840, 89456849408, 88469227200, 87476553216, 86478827456,
  85476049920, 84468220608, 83455339520, 82437406656, 81414422016, 80386385600, 79353297408, 78315157440, 77271965696, 76223722176,
  75170426880, 74112079808, 73048680960, 71980230336, 70906727936, 69828173760, 68744567808, 67655910080, 66562200576, 65463439296,
  64359626240, 63250761408, 62136844800, 61017876416, 59893856256, 58764784320, 57630660608, 56491485120, 55347257856, 54197978816,
  53043648000, 51884265408, 50719831040, 49550344896, 48375806976, 47196217280, 46011575808, 44821882560, 43627137536, 42427340736,
  41222492160, 40012591808, 38797639680, 37577635776, 36352580096, 35122472640, 33887313408, 32647102400, 31401839616, 30151525056,
  28896158720, 27635740608, 26370270720, 25099749056, 23824175616, 22543550400, 21257873408, 19967144640, 18671364096, 17370531776,
  16064647680, 14753711808, 13437724160, 12116684736, 10790593536, 9459450560, 8123255808, 6782009280, 5435710976, 4084360896,
  2727959040, 1366505408, 0]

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
[0, 195678216, 390637080, 584876599, 778396780, 971197630, 1163279156, 1354641363, 1545284258, 1735207846,
  1924412132, 2112897120, 2300662815, 2487709219, 2674036335, 2859644164, 3044532707, 3228701964, 3412151934, 3594882615,
  3776894004, 3958186096, 4138758886, 4318612367, 4497746529, 4676161363, 4853856857, 5030832996, 5207089766, 5382627151,
  5557445133, 5731543693, 5904922811, 6077582468, 6249522643, 6420743314, 6591244459, 6761026056, 6930088083, 7098430517,
  7266053336, 7432956517, 7599140038, 7764603878, 7929348015, 8093372427, 8256677094, 8419261996, 8581127114, 8742272429,
  8902697923, 9062403580, 9221389383, 9379655318, 9537201370, 9694027526, 9850133775, 10005520105, 10160186508, 10314132975,
  10467359499, 10619866074, 10771652696, 10922719361, 11073066068, 11222692817, 11371599609, 11519786446, 11667253333, 11814000275,
  11960027279, 12105334354, 12249921510, 12393788759, 12536936114, 12679363589, 12821071201, 12962058967, 13102326907, 13241875041,
  13380703390, 13518811978, 13656200830, 13792869971, 13928819429, 14064049232, 14198559409, 14332349991, 14465421009, 14597772496,
  14729404486, 14860317013, 14990510112, 15119983819, 15248738172, 15376773207, 15504088963, 15630685479, 15756562793, 15881720945,
  16006159974, 16129879921, 16252880825, 16375162726, 16496725664, 16617569679, 16737694809, 16857101094, 16975788573, 17093757283,
  17211007261, 17327538543, 17443351165, 17558445160, 17672820562, 17786477402, 17899415710, 18011635515, 18123136843, 18233919718,
  18343984163, 18453330198, 18561957841, 18669867107, 18777058008, 18883530553, 18989284748, 19094320596, 19198638096, 19302237243,
  19405118027, 19507280436, 19608724452, 19709450052, 19809457208, 19908745888, 20007316052, 20105167656, 20202300648, 20298714971,
  20394410560, 20489387343, 20583645240, 20677184162, 20770004013, 20862104686, 20953486066, 21044148026, 21134090428, 21223313124,
  21311815953, 21399598740, 21486661296, 21573003417, 21658624883, 21743525456, 21827704915, 21911163058, 21993899701, 22075914675,
  22157207828, 22237779023, 22317628145, 22396755088, 22475159761, 22552842088, 22629802006, 22706039468, 22781554438, 22856346893,
  22930416824, 23003764233, 23076389134, 23148291551, 23219471521, 23289929090, 23359664315, 23428677262, 23496968008, 23564536637,
  23631383243, 23697507928, 23762910802, 23827591983, 23891551595, 23954789770, 24017306646, 24079102368, 24140177086, 24200530957,
  24260164141, 24319076804, 24377269116, 24434741251, 24491493387, 24547525706, 24602838398, 24657431664, 24711305708, 24764460734,
  24816896949, 24868614557, 24919613766, 24969894781, 25019457807, 25068303054, 25116430730, 25163841041, 25210534191, 25256510380,
  25301769806, 25346312663, 25390139143, 25433249433, 25475643717, 25517322172, 25558284972, 25598532284, 25638064271, 25676881090,
  25714982890, 25752369817, 25789042010, 25824999600, 25860242710, 25894771453, 25928585934, 25961686247, 25994072478, 26025744701,
  26056702978, 26086947362, 26116477892, 26145294596, 26173397488, 26200786569, 26227461827, 26253423236, 26278670754, 26303204322,
  26327023867, 26350129297, 26372520503, 26394197358, 26415159716, 26435407411, 26454940258, 26473758049, 26491860555, 26509247524,
  26525918681, 26541873726, 26557112333, 26571634150, 26585438798, 26598525868, 26610894923, 26622545494, 26633477082, 26643689152,
  26653181135, 26661952425, 26670002377, 26677330307, 26683935487, 26689817147, 26694974469, 26699406588, 26703112588, 26706091497,
  26708342286, 26709863867, 26710655086, 26710714720, 26710041473, 26708633971, 26706490755, 26703610273, 26699990875, 26695630799,
  26690528164, 26684680952, 26678086995, 26670743948, 26662649256, 26653805042, 26644213474, 26633876601, 26622796308, 26610974528,
  26598413157, 26585114774, 26571080598, 26556312454, 26540812133, 26524581386, 26507621928, 26489935436, 26471523550, 26452387873,
  26432529925, 26411951234, 26390653290, 26368637545, 26345905414, 26322458274, 26298297416, 26273424140, 26247839709, 26221545348,
  26194542242, 26166831488, 26138414194, 26109291429, 26079464223, 26048933566, 26017700409, 25985765663, 25953130197, 25919794789,
  25885760228, 25851027262, 25815596600, 25779468906, 25742644805, 25705125554, 25666912926, 25628007285, 25588409068, 25548118550,
  25507135964, 25465461615, 25423095644, 25380038146, 25336289901, 25291850905, 25246721106, 25200900404, 25154388651, 25107185649,
  25059291151, 25010704989, 24961426813, 24911456220, 24860792753, 24809436040, 24757385515, 24704640557, 24651200630, 24597064997,
  24542233304, 24486704839, 24430478679, 24373553839, 24315929269, 24257603855, 24198576576, 24138846183, 24078411355, 24017270702,
  23955422761, 23892866166, 23829599301, 23765620470, 23700927897, 23635519988, 23569394935, 23502550443, 23434984544, 23366695084,
  23297679639, 23227936003, 23157461523, 23086253840, 23014310041, 22941627398, 22868202982, 22794033727, 22719116469, 22643447880,
  22567024463, 22489842602, 22411898527, 22333188308, 22253707863, 22173452894, 22092419103, 22010601802, 21927996092, 21844596854,
  21760398734, 21675396125, 21589583158, 21502953673, 21415501208, 21327218972, 21238099907, 21148136457, 21057320647, 20965644050,
  20873097737, 20779672227, 20685357432, 20590142584, 20494016185, 20396965817, 20298978073, 20200038404, 20100130912, 19999238111,
  19897340560, 19794416415, 19690440765, 19585383914, 19479851414, 19373851188, 19267369857, 19160388437, 19052914869, 18944946272,
  18836573342, 18727621778, 18618171867, 18508220596, 18397764913, 18286801723, 18175327887, 18063340223, 17950835506, 17837804560,
  17724249973, 17610168377, 17495556354, 17380410437, 17264727107, 17148496601, 17031721492, 16914398099, 16796522696, 16678091475,
  16559094113, 16439533171, 16319404683, 16198704595, 16077428798, 15955573117, 15833133308, 15710105056, 15586477046, 15462251751,
  15337424633, 15211991073, 15085946371, 14959285746, 14832092104, 14704433823, 14576129565, 14447188942, 14317591675, 14187332264,
  14056420495, 13924835281, 13792570829, 13659716255, 13526170367, 13391926984, 13256979830, 13121322467, 12984948340, 12847850772,
  12710040060, 12571492041, 12432199594, 12292155403, 12151370023, 12009817773, 11867490864, 11724400004, 11580518255, 11435894810,
  11290482810, 11144253999, 10997199372, 10849309651, 10700575340, 10551007549, 10400575367, 10249268512, 10097076444, 9943988282,
  9790015338, 9635123598, 9479301205, 9322535971, 9164849638, 9006213056, 8846560842, 8685933544, 8524304690, 8361637165,
  8197956828, 8033203519, 7867412662, 7700509862, 7532516320, 7363403244, 7193149811, 7021740111, 6849149871, 6675353614,
  6500332443, 6324062723, 6146519954, 5967680412, 5787511786, 5606010040, 5423119843, 5238809366, 5053045051, 4865791164,
  4677009510, 4486660309, 4294700007, 4101083177, 3905760481, 3708690473, 3509801289, 3309031131, 3106312970, 2901573285,
  2694731385, 2485698846, 2274377106, 2060660605, 1844418248, 1625509070, 1403770969, 1179014359, 951016719, 719506389,
  484151591, 244531858, 0]

private def eVec130 : List Nat :=
[0, 8375904, 16726510, 25051597, 33350947, 41624342, 49871565, 58092402, 66286640, 74454068,
  82594476, 90707655, 98793398, 106851501, 114881759, 122883971, 130857935, 138803453, 146720327, 154608361,
  162467361, 170297134, 178097489, 185868235, 193609186, 201320153, 209000952, 216651400, 224271314, 231860515,
  239418822, 246946060, 254442052, 261906625, 269339606, 276740825, 284110112, 291447300, 298752224, 306024718,
  313264622, 320471773, 327646013, 334787185, 341895132, 348969702, 356010740, 363018097, 369991624, 376931173,
  383836600, 390707759, 397544510, 404346711, 411114224, 417846912, 424544639, 431207272, 437834680, 444426732,
  450983299, 457504255, 463989475, 470438835, 476852215, 483229494, 489570554, 495875278, 502143552, 508375263,
  514570300, 520728552, 526849912, 532934273, 538981532, 544991585, 550964331, 556899670, 562797504, 568657738,
  574480277, 580265028, 586011899, 591720802, 597391648, 603024351, 608618827, 614174993, 619692766, 625172068,
  630612820, 636014946, 641378371, 646703021, 651988825, 657235714, 662443617, 667612469, 672742203, 677832757,
  682884067, 687896073, 692868716, 697801939, 702695684, 707549898, 712364527, 717139520, 721874827, 726570399,
  731226188, 735842150, 740418240, 744954416, 749450635, 753906859, 758323049, 762699168, 767035181, 771331053,
  775586751, 779802245, 783977505, 788112501, 792207207, 796261597, 800275647, 804249332, 808182633, 812075528,
  815927997, 819740025, 823511593, 827242686, 830933291, 834583396, 838192988, 841762058, 845290596, 848778596,
  852226051, 855632955, 858999305, 862325099, 865610334, 868855010, 872059128, 875222691, 878345701, 881428163,
  884470083, 887471466, 890432321, 893352657, 896232484, 899071813, 901870656, 904629031, 907346954, 910024445,
  912661527, 915258223, 917814559, 920330563, 922806265, 925241698, 927636894, 929991889, 932306722, 934581430,
  936816055, 939010641, 941165231, 943279871, 945354610, 947389496, 949384581, 951339918, 953255561, 955131565,
  956967988, 958764888, 960522325, 962240361, 963919059, 965558482, 967158698, 968719772, 970241772, 971724769,
  973168832, 974574035, 975940449, 977268150, 978557212, 979807713, 981019729, 982193340, 983328626, 984425668,
  985484547, 986505346, 987488149, 988433042, 989340109, 990209438, 991041117, 991835233, 992591876, 993311136,
  993993105, 994637875, 995245537, 995816186, 996349915, 996846820, 997306996, 997730539, 998117548, 998468118,
  998782350, 999060341, 999302192, 999508002, 999677873, 999811906, 999910203, 999972867, 1000000000, 999991707,
  999948091, 999869257, 999755311, 999606357, 999422502, 999203853, 998950516, 998662598, 998340207, 997983452,
  997592440, 997167281, 996708084, 996214958, 995688014, 995127361, 994533110, 993905371, 993244256, 992549876,
  991822343, 991061769, 990268265, 989441944, 988582918, 987691301, 986767205, 985810743, 984822029, 983801176,
  982748298, 981663508, 980546921, 979398651, 978218812, 977007518, 975764883, 974491023, 973186052, 971850084,
  970483235, 969085619, 967657351, 966198547, 964709320, 963189787, 961640062, 960060260, 958450498, 956810888,
  955141548, 953442592, 951714135, 949956292, 948169178, 946353019, 944508037, 942634456, 940732493, 938802369,
  936844299, 934858499, 932845182, 930804559, 928736840, 926642235, 924520949, 922373188, 920199156, 917999055,
  915773085, 913521445, 911244333, 908941945, 906614475, 904262116, 901885059, 899483495, 897057611, 894607596,
  892133635, 889635911, 887114608, 884569907, 882001989, 879411030, 876797210, 874160704, 871501685, 868820328,
  866116805, 863391285, 860643938, 857874932, 855084433, 852272607, 849439618, 846585629, 843710801, 840815294,
  837899268, 834962881, 832006288, 829029646, 826033108, 823016828, 819980958, 816925648, 813851048, 810757306,
  807644569, 804512984, 801362696, 798193848, 795006583, 791801043, 788577368, 785335699, 782076172, 778798927,
  775504098, 772191822, 768862232, 765515461, 762151643, 758770907, 755373385, 751959205, 748528495, 745081383,
  741617994, 738138454, 734642887, 731131417, 727604166, 724061254, 720502803, 716928933, 713339761, 709735405,
  706115983, 702481610, 698832401, 695168470, 691489930, 687796895, 684089475, 680367781, 676631923, 672882010,
  669118149, 665340449, 661549015, 657743954, 653925370, 650093367, 646248048, 642389517, 638517873, 634633219,
  630735654, 626825278, 622902189, 618966486, 615018264, 611057621, 607084651, 603099451, 599102113, 595092731,
  591071398, 587038206, 582993246, 578936608, 574868383, 570788659, 566697525, 562595069, 558481377, 554356537,
  550220634, 546073752, 541915978, 537747394, 533578810, 529410226, 525241642, 521073058, 516904474, 512735890,
  508567306, 504398722, 500230138, 496061554, 491892970, 487724386, 483555802, 479387218, 475218634, 471050050,
  466881466, 462712882, 458544298, 454375714, 450207130, 446038546, 441869962, 437701378, 433532794, 429364210,
  425195626, 421027042, 416858458, 412689874, 408521290, 404352706, 400184122, 396015538, 391846954, 387678370,
  383509786, 379341202, 375172618, 371004034, 366835450, 362666866, 358498282, 354329698, 350161114, 345992530,
  341823946, 337655362, 333486778, 329318194, 325149610, 320981026, 316812442, 312643858, 308475274, 304306690,
  300138106, 295969522, 291800938, 287632354, 283463770, 279295186, 275126602, 270958018, 266789434, 262620850,
  258452266, 254283682, 250115098, 245946514, 241777930, 237609345, 233440760, 229272175, 225103590, 220935005,
  216766420, 212597835, 208429250, 204260665, 200092080, 195923495, 191754910, 187586325, 183417740, 179249155,
  175080570, 170911985, 166743400, 162574815, 158406230, 154237645, 150069060, 145900475, 141731890, 137563305,
  133394720, 129226135, 125057550, 120888965, 116720380, 112551795, 108383210, 104214625, 100046040, 95877455,
  91708870, 87540285, 83371700, 79203115, 75034530, 70865945, 66697360, 62528775, 58360190, 54191605,
  50023020, 45854435, 41685850, 37517265, 33348680, 29180095, 25011510, 20842925, 16674340, 12505755,
  8337170, 4168585, 0]

private def u130 : List Nat :=
[0, 195678217, 390637081, 584876600, 778396781, 971197632, 1163279158, 1354641365, 1545284260, 1735207848,
  1924412135, 2112897123, 2300662818, 2487709222, 2674036338, 2859644168, 3044532711, 3228701968, 3412151938, 3594882620,
  3776894009, 3958186101, 4138758891, 4318612372, 4497746535, 4676161369, 4853856863, 5030833002, 5207089772, 5382627158,
  5557445140, 5731543700, 5904922818, 6077582475, 6249522651, 6420743322, 6591244467, 6761026064, 6930088091, 7098430525,
  7266053345, 7432956526, 7599140047, 7764603887, 7929348024, 8093372437, 8256677104, 8419262006, 8581127124, 8742272439,
  8902697933, 9062403591, 9221389394, 9379655329, 9537201381, 9694027537, 9850133787, 10005520117, 10160186520, 10314132987,
  10467359511, 10619866086, 10771652709, 10922719374, 11073066081, 11222692830, 11371599622, 11519786459, 11667253347, 11814000289,
  11960027293, 12105334368, 12249921524, 12393788773, 12536936129, 12679363604, 12821071216, 12962058982, 13102326922, 13241875056,
  13380703405, 13518811994, 13656200846, 13792869987, 13928819445, 14064049248, 14198559425, 14332350007, 14465421026, 14597772513,
  14729404503, 14860317030, 14990510129, 15119983836, 15248738189, 15376773225, 15504088981, 15630685497, 15756562811, 15881720963,
  16006159992, 16129879939, 16252880844, 16375162745, 16496725683, 16617569698, 16737694828, 16857101113, 16975788592, 17093757302,
  17211007281, 17327538563, 17443351185, 17558445180, 17672820582, 17786477422, 17899415730, 18011635535, 18123136863, 18233919739,
  18343984184, 18453330219, 18561957862, 18669867128, 18777058029, 18883530574, 18989284769, 19094320617, 19198638118, 19302237265,
  19405118049, 19507280458, 19608724474, 19709450074, 19809457230, 19908745910, 20007316074, 20105167678, 20202300670, 20298714994,
  20394410583, 20489387366, 20583645263, 20677184185, 20770004036, 20862104709, 20953486089, 21044148049, 21134090451, 21223313147,
  21311815976, 21399598764, 21486661320, 21573003441, 21658624907, 21743525480, 21827704939, 21911163082, 21993899725, 22075914699,
  22157207852, 22237779047, 22317628169, 22396755112, 22475159785, 22552842113, 22629802031, 22706039493, 22781554463, 22856346918,
  22930416849, 23003764258, 23076389159, 23148291576, 23219471546, 23289929115, 23359664340, 23428677287, 23496968033, 23564536662,
  23631383268, 23697507953, 23762910827, 23827592009, 23891551621, 23954789796, 24017306672, 24079102394, 24140177112, 24200530983,
  24260164167, 24319076830, 24377269142, 24434741277, 24491493413, 24547525732, 24602838424, 24657431690, 24711305734, 24764460760,
  24816896975, 24868614583, 24919613792, 24969894807, 25019457833, 25068303080, 25116430756, 25163841067, 25210534217, 25256510406,
  25301769832, 25346312689, 25390139169, 25433249459, 25475643743, 25517322198, 25558284998, 25598532310, 25638064297, 25676881116,
  25714982916, 25752369843, 25789042036, 25824999626, 25860242736, 25894771479, 25928585960, 25961686273, 25994072504, 26025744727,
  26056703004, 26086947388, 26116477918, 26145294622, 26173397514, 26200786595, 26227461853, 26253423262, 26278670780, 26303204348,
  26327023893, 26350129323, 26372520529, 26394197384, 26415159742, 26435407437, 26454940284, 26473758075, 26491860581, 26509247550,
  26525918707, 26541873752, 26557112359, 26571634176, 26585438824, 26598525894, 26610894949, 26622545520, 26633477108, 26643689178,
  26653181161, 26661952451, 26670002403, 26677330333, 26683935513, 26689817173, 26694974495, 26699406614, 26703112614, 26706091523,
  26708342312, 26709863893, 26710655112, 26710714746, 26710041499, 26708633997, 26706490781, 26703610298, 26699990900, 26695630824,
  26690528189, 26684680977, 26678087020, 26670743973, 26662649281, 26653805067, 26644213499, 26633876626, 26622796333, 26610974553,
  26598413182, 26585114799, 26571080623, 26556312479, 26540812158, 26524581411, 26507621953, 26489935460, 26471523574, 26452387897,
  26432529949, 26411951258, 26390653314, 26368637569, 26345905438, 26322458298, 26298297440, 26273424164, 26247839733, 26221545372,
  26194542266, 26166831512, 26138414218, 26109291452, 26079464246, 26048933589, 26017700432, 25985765686, 25953130220, 25919794812,
  25885760251, 25851027285, 25815596623, 25779468929, 25742644828, 25705125577, 25666912949, 25628007308, 25588409090, 25548118572,
  25507135986, 25465461637, 25423095666, 25380038168, 25336289923, 25291850927, 25246721128, 25200900426, 25154388673, 25107185671,
  25059291172, 25010705010, 24961426834, 24911456241, 24860792774, 24809436061, 24757385536, 24704640578, 24651200651, 24597065018,
  24542233325, 24486704860, 24430478699, 24373553859, 24315929289, 24257603875, 24198576596, 24138846203, 24078411375, 24017270722,
  23955422781, 23892866186, 23829599321, 23765620490, 23700927916, 23635520007, 23569394954, 23502550462, 23434984563, 23366695103,
  23297679658, 23227936022, 23157461542, 23086253859, 23014310059, 22941627416, 22868203000, 22794033745, 22719116487, 22643447898,
  22567024481, 22489842620, 22411898545, 22333188326, 22253707881, 22173452911, 22092419120, 22010601819, 21927996109, 21844596871,
  21760398751, 21675396142, 21589583175, 21502953690, 21415501224, 21327218988, 21238099923, 21148136473, 21057320663, 20965644066,
  20873097753, 20779672243, 20685357448, 20590142600, 20494016200, 20396965832, 20298978088, 20200038419, 20100130927, 19999238126,
  19897340575, 19794416430, 19690440780, 19585383928, 19479851428, 19373851202, 19267369871, 19160388451, 19052914883, 18944946286,
  18836573356, 18727621792, 18618171881, 18508220609, 18397764926, 18286801736, 18175327900, 18063340236, 17950835519, 17837804573,
  17724249986, 17610168390, 17495556366, 17380410449, 17264727119, 17148496613, 17031721504, 16914398111, 16796522708, 16678091487,
  16559094125, 16439533182, 16319404694, 16198704606, 16077428809, 15955573128, 15833133319, 15710105067, 15586477057, 15462251762,
  15337424643, 15211991083, 15085946381, 14959285756, 14832092114, 14704433833, 14576129575, 14447188952, 14317591685, 14187332273,
  14056420504, 13924835290, 13792570838, 13659716264, 13526170376, 13391926993, 13256979839, 13121322476, 12984948349, 12847850780,
  12710040068, 12571492049, 12432199602, 12292155411, 12151370031, 12009817781, 11867490872, 11724400012, 11580518262, 11435894817,
  11290482817, 11144254006, 10997199379, 10849309658, 10700575347, 10551007556, 10400575374, 10249268518, 10097076450, 9943988288,
  9790015344, 9635123604, 9479301211, 9322535977, 9164849644, 9006213062, 8846560847, 8685933549, 8524304695, 8361637170,
  8197956833, 8033203524, 7867412667, 7700509867, 7532516325, 7363403249, 7193149815, 7021740115, 6849149875, 6675353618,
  6500332447, 6324062727, 6146519958, 5967680416, 5787511790, 5606010043, 5423119846, 5238809369, 5053045054, 4865791167,
  4677009513, 4486660312, 4294700010, 4101083180, 3905760483, 3708690475, 3509801291, 3309031133, 3106312972, 2901573287,
  2694731387, 2485698848, 2274377108, 2060660606, 1844418249, 1625509071, 1403770970, 1179014360, 951016720, 719506390,
  484151592, 244531859, 0]

private def c169_out : List Nat :=
[0, 179158658, 357673401, 535543924, 712769924, 889351099, 1065287150, 1240577779, 1415222690, 1589221590,
  1762574186, 1935280188, 2107339307, 2278751257, 2449515752, 2619632508, 2789101244, 2957921679, 3126093534, 3293616531,
  3460490395, 3626714851, 3792289625, 3957214445, 4121489040, 4285113141, 4448086479, 4610408786, 4772079795, 4933099241,
  5093466858, 5253182383, 5412245552, 5570656102, 5728413770, 5885518295, 6041969415, 6197766869, 6352910396, 6507399735,
  6661234625, 6814414805, 6966940014, 7118809990, 7270024472, 7420583197, 7570485902, 7719732323, 7868322195, 8016255253,
  8163531230, 8310149858, 8456110867, 8601413987, 8746058944, 8890045464, 9033373270, 9176042083, 9318051621, 9459401600,
  9600091733, 9740121730, 9879491298, 10018200140, 10156247955, 10293634438, 10430359279, 10566422165, 10701822777, 10836560791,
  10970635876, 11104047696, 11236795908, 11368880161, 11500300098, 11631055351, 11761145546, 11890570296, 12019329226, 12147421973,
  12274848185, 12401607519, 12527699642, 12653124232, 12777880979, 12901969581, 13025389745, 13148141186, 13270223630, 13391636811,
  13512380472, 13632454364, 13751858247, 13870591888, 13988655063, 14106047555, 14222769154, 14338819657, 14454198870, 14568906604,
  14682942677, 14796306914, 14908999146, 15021019209, 15132366946, 15243042206, 15353044842, 15462374713, 15571031683, 15679015621,
  15786326400, 15892963898, 15998927998, 16104218585, 16208835550, 16312778786, 16416048190, 16518643662, 16620565109, 16721812445,
  16822385587, 16922284455, 17021508969, 17120059051, 17217934624, 17315135614, 17411661946, 17507513549, 17602690352, 17697192285,
  17791019278, 17884171259, 17976648157, 18068449899, 18159576412, 18250027622, 18339803453, 18428903828, 18517328667, 18605077889,
  18692151410, 18778549145, 18864271004, 18949316898, 19033686733, 19117380412, 19200397835, 19282738896, 19364403485, 19445391488,
  19525702785, 19605337252, 19684294758, 19762575165, 19840178332, 19917104109, 19993352339, 20068922859, 20143815498, 20218030079,
  20291566413, 20364424305, 20436603550, 20508103933, 20578925229, 20649067203, 20718529610, 20787312193, 20855414683, 20922836799,
  20989578247, 21055638720, 21121017898, 21185715445, 21249731010, 21313064228, 21375714716, 21437682074, 21498965885, 21559565714,
  21619481106, 21678711586, 21737256658, 21795115803, 21852288478, 21908774117, 21964572128, 22019681892, 22074102761, 22127834058,
  22180875075, 22233225070, 22284883266, 22335848849, 22386120964, 22435698715, 22484581160, 22532767308, 22580256117, 22627046488,
  22673137261, 22718527206, 22763215021, 22807199320, 22850478624, 22893051346, 22934915771, 22976073785, 23016527617, 23056279645,
  23095331672, 23133685482, 23171342811, 23208305399, 23244574965, 23280153208, 23315041804, 23349242382, 23382756576, 23415586000,
  23447732245, 23479196881, 23509981431, 23540087368, 23569516200, 23598269468, 23626348580, 23653754897, 23680489869, 23706554897,
  23731951388, 23756680870, 23780744650, 23804143985, 23826880139, 23848954412, 23870368025, 23891122178, 23911218047, 23930656789,
  23949439537, 23967567434, 23985041601, 24001863105, 24018032993, 24033552320, 24048422119, 24062643463, 24076217341, 24089144623,
  24101426221, 24113063024, 24124056453, 24134406888, 24144115184, 24153182172, 24161608659, 24169395431, 24176543248, 24183052849,
  24188924949, 24194160204, 24198759282, 24202722826, 24206051456, 24208745767, 24210806330, 24212233656, 24213028266, 24213190658,
  24212721303, 24211620649, 24209889079, 24207526988, 24204534747, 24200912700, 24196661164, 24191780430, 24186270762, 24180132397,
  24173365504, 24165970265, 24157946834, 24149295337, 24140015871, 24130108505, 24119573797, 24108412708, 24096625118, 24084210966,
  24071170071, 24057502220, 24043207261, 24028284915, 24012734873, 23996557354, 23979751977, 23962318327, 23944255954, 23925564372,
  23906243060, 23886291460, 23865709078, 23844495280, 23822649394, 23800170708, 23777058578, 23753312210, 23728930769, 23703913489,
  23678259448, 23651968022, 23625038312, 23597469258, 23569259752, 23540408638, 23510914711, 23480776838, 23449993710, 23418563965,
  23386486187, 23353758903, 23320380716, 23286350037, 23251665214, 23216324534, 23180326422, 23143669140, 23106350574, 23068368861,
  23029721994, 22990407756, 22950424098, 22909768625, 22868439167, 22826433126, 22783748046, 22740381313, 22696330206, 22651591925,
  22606163544, 22560042003, 22513224147, 22465706701, 22417486264, 22368559313, 22318922156, 22268571098, 22217502138, 22165711111,
  22113193676, 22059945306, 22005961276, 21951236652, 21895766270, 21839544729, 21782566366, 21724825307, 21666315285, 21607029704,
  21546961609, 21486103651, 21424448045, 21361986528, 21298710299, 21234609983, 21169675483, 21103895923, 21037259527, 20969753463,
  20901363647, 20832074461, 20761868393, 20690725504, 20618621764, 20546128483, 20473305500, 20400180061, 20326657745, 20252736748,
  20178410983, 20103682874, 20028550562, 19953012166, 19877065787, 19800705117, 19723932607, 19646746296, 19569144203, 19491124326,
  19412680119, 19333804953, 19254505870, 19174789997, 19094636723, 19014039189, 18933013942, 18851554091, 18769662175, 18687359883,
  18604611440, 18521409702, 18437757161, 18353661244, 18269109746, 18184100237, 18098630249, 18012697304, 17926298882, 17839437538,
  17752110722, 17664310681, 17576034759, 17487285544, 17398060347, 17308367089, 17218192387, 17127517255, 17036349631, 16944686632,
  16852618951, 16759972284, 16666826914, 16573179826, 16479027965, 16384368232, 16289197486, 16193512542, 16097310171, 16000581194,
  15903328196, 15805547805, 15707236600, 15608391110, 15509007813, 15409076942, 15308601067, 15207576502, 15105999518, 15003866302,
  14901166529, 14797902754, 14694071008, 14589667231, 14484687311, 14379127069, 14272982256, 14166248552, 14058914638, 13950982982,
  13842449041, 13733308191, 13623555727, 13513186862, 13402284497, 13290917005, 13178903042, 13066252214, 12952944236, 12838973602,
  12724350094, 12609052616, 12493075369, 12376507463, 12259247699, 12141289889, 12022627750, 11903254837, 11783164587, 11662350315,
  11540822310, 11418556402, 11295545460, 11171782160, 11047277048, 10922004435, 10795956521, 10669144005, 10541539938, 10413193504,
  10284057833, 10154104658, 10023324962, 9891709456, 9759248632, 9625953587, 9491793397, 9356757767, 9220836142, 9084017628,
  8946313520, 8807689790, 8668134565, 8527635639, 8386214737, 8243842690, 8100454097, 7956089486, 7810722364, 7664315594,
  7516895013, 7368400437, 7218867265, 7068221075, 6916483041, 6763624342, 6609624125, 6454466447, 6298127001, 6140580274,
  5981807330, 5821784494, 5660487224, 5497891748, 5333965706, 5168705009, 5002054270, 4833981598, 4664453369, 4493433777,
  4320884550, 4146765822, 3971033946, 3793643394, 3614544715, 3433696336, 3251026253, 3066472510, 2879967899, 2691438694,
  2500803969, 2307975023, 2112852969, 1915331857, 1715280114, 1512556178, 1306997179, 1098412509, 886578215, 671220487,
  452003965, 228501021, 0]

private def c170_out : List Nat :=
[0, 165502130, 330398502, 494689057, 658373734, 821452469, 983925197, 1145791851, 1307052362, 1467706659,
  1627754668, 1787196313, 1946031515, 2104260192, 2261882260, 2418897632, 2575306217, 2731107921, 2886302648, 3040890296,
  3194870760, 3348243931, 3501009696, 3653167938, 3804718534, 3955661357, 4105996275, 4255723149, 4404841836, 4553352186,
  4701254042, 4848547242, 4995231614, 5141306980, 5286773153, 5431629936, 5575877143, 5719514598, 5862542135, 6004959603,
  6146766859, 6287963768, 6428550205, 6568526054, 6707891206, 6846645562, 6984789029, 7122321525, 7259242973, 7395553305,
  7531252460, 7666340386, 7800817036, 7934682371, 8067936358, 8200578972, 8332610194, 8464030012, 8594838418, 8725035413,
  8854621002, 8983595199, 9111958021, 9239709493, 9366849643, 9493378506, 9619296121, 9744602532, 9869297789, 9993381945,
  10116855057, 10239717188, 10361968405, 10483608778, 10604638382, 10725057295, 10844865600, 10964063382, 11082650731, 11200627739,
  11317994501, 11434751116, 11550897688, 11666434320, 11781361119, 11895678195, 12009385658, 12122483622, 12234972203, 12346851519,
  12458121689, 12568782834, 12678835076, 12788278540, 12897113350, 13005339632, 13112957514, 13219967123, 13326368588, 13432162037,
  13537347600, 13641925407, 13745895587, 13849258270, 13952013585, 14054161662, 14155702629, 14256636614, 14356963744, 14456684146,
  14555797945, 14654305265, 14752206229, 14849500959, 14946189574, 15042272191, 15137748930, 15232619914, 15326885262, 15420545091,
  15513599516, 15606048647, 15697892592, 15789131454, 15879765335, 15969794334, 16059218546, 16148038063, 16236252971, 16323863352,
  16410869283, 16497270836, 16583068078, 16668261072, 16752849873, 16836834533, 16920215096, 17002991602, 17085164083, 17166732566,
  17247697071, 17328057613, 17407814200, 17486966832, 17565515503, 17643460199, 17720800896, 17797537563, 17873670161, 17949198642,
  18024122948, 18098443012, 18172158758, 18245270101, 18317776944, 18389679180, 18460976693, 18531669356, 18601757028, 18671239559,
  18740116785, 18808388530, 18876054606, 18943114811, 19009568929, 19075416731, 19140657973, 19205292396, 19269319725, 19332739670,
  19395551924, 19457756164, 19519352048, 19580339217, 19640717292, 19700485875, 19759644548, 19818192873, 19876130389, 19933456614,
  19990171041, 20046273140, 20101762354, 20156638100, 20210899768, 20264546717, 20317578278, 20369993750, 20421792397, 20472973449,
  20523536099, 20573479501, 20622802767, 20671504965, 20719585116, 20767042191, 20813875107, 20860082723, 20905663836, 20950617172,
  20994941382, 21038635034, 21081696599, 21124124441, 21165916792, 21207075109, 21247600830, 21287495736, 21326761759, 21365400264,
  21403412597, 21440800060, 21477563963, 21513705595, 21549226229, 21584127117, 21618409468, 21652074498, 21685123404, 21717557364,
  21749377538, 21780585041, 21811180942, 21841166344, 21870542387, 21899310083, 21927470397, 21955024385, 21981973058, 22008317435,
  22034058657, 22059197647, 22083735281, 22107672445, 22131010063, 22153748982, 22175890029, 22197434013, 22218381722, 22238733926,
  22258491405, 22277654919, 22296225178, 22314202873, 22331588705, 22348383356, 22364587551, 22380201930, 22395227019, 22409663388,
  22423511586, 22436772692, 22449446754, 22461534291, 22473035802, 22483951766, 22494282639, 22504028857, 22513190834, 22521768963,
  22529763582, 22537175040, 22544003665, 22550249763, 22555913618, 22560995491, 22565495585, 22569414116, 22572751277, 22575507239,
  22577682148, 22579276090, 22580289164, 22580721447, 22580572990, 22579843820, 22578533939, 22576643325, 22574171929, 22571119638,
  22567486352, 22563271946, 22558476268, 22553099140, 22547140356, 22540600200, 22533479355, 22525777434, 22517494110, 22508628936,
  22499181438, 22489151200, 22478537685, 22467340326, 22455559083, 22443193321, 22430242372, 22416705535, 22402582076, 22387871225,
  22372572179, 22356684200, 22340206411, 22323137899, 22305477713, 22287224970, 22268378641, 22248937658, 22228901020, 22208267575,
  22187036467, 22165206569, 22142776594, 22119745211, 22096111040, 22071872655, 22047028703, 22021577657, 21995517939, 21968847917,
  21941565905, 21913670294, 21885159284, 21856031015, 21826283567, 21795915159, 21764923849, 21733307321, 21701063512, 21668190214,
  21634685015, 21600545668, 21565769586, 21530354405, 21494297337, 21457595736, 21420246800, 21382247623, 21343595221, 21304286485,
  21264318174, 21223686955, 21182389375, 21140421857, 21097780706, 21054462057, 21010462044, 20965776499, 20920401090, 20874331313,
  20827562480, 20780089705, 20731907897, 20683011737, 20633395670, 20583053883, 20531980353, 20480168668, 20427612090, 20374303526,
  20320235489, 20265400061, 20209788849, 20153392928, 20096202801, 20038208254, 19979398301, 19919761061, 19859283602, 19797951751,
  19735749809, 19672660194, 19608662914, 19543733908, 19478417101, 19412710753, 19346674703, 19280336196, 19213600812, 19146466748,
  19078927915, 19010986739, 18942641360, 18873889897, 18804730450, 18735156712, 18665171134, 18594771756, 18523956595, 18452723650,
  18381066376, 18308978142, 18236465992, 18163537052, 18090170710, 18016360108, 17942121794, 17867448875, 17792343891, 17716828532,
  17640867022, 17564452217, 17487586608, 17410277624, 17332513059, 17254290483, 17175607427, 17096461414, 17016849925, 16936775513,
  16856235630, 16775222522, 16693733533, 16611771251, 16529332987, 16446426662, 16363038893, 16279150693, 16194770002, 16109893936,
  16024613187, 15938753452, 15852395014, 15765534859, 15678169930, 15590297130, 15501913317, 15413015306, 15323599867, 15233657823,
  15143191757, 15052198298, 14960674025, 14868615468, 14776019103, 14682875165, 14589186222, 14494948589, 14400158537, 14304812254,
  14208899413, 14112422570, 14015377756, 13917760912, 13819567925, 13720794615, 13621436735, 13521489964, 13420942982, 13319798258,
  13218051249, 13115697331, 13012731799, 12909149867, 12805034435, 12700453876, 12595226845, 12489362949, 12382841904, 12275658203,
  12167821627, 12059311082, 11950120768, 11840339795, 11729866964, 11618696087, 11506820881, 11394234901, 11280931583, 11166904243,
  11052163170, 10936684194, 10820460185, 10703483818, 10585765639, 10467279958, 10348018976, 10227993392, 10107176258, 9985616756,
  9863268017, 9740101774, 9616109011, 9491280438, 9365606547, 9239098435, 9111725177, 8983476479, 8854341787, 8724310205,
  8593393030, 8461556232, 8328787939, 8195075946, 8060441977, 7924856863, 7788255203, 7650677525, 7512097335, 7372477498,
  7231843849, 7090136205, 6947389965, 6803530707, 6658579605, 6512507838, 6365294553, 6216923808, 6067371295, 5916611501,
  5764625490, 5611389587, 5456879249, 5301070706, 5143931597, 4985457833, 4825594026, 4664308286, 4501566989, 4337334329,
  4171572034, 4004240239, 3835295296, 3664691677, 3492379930, 3318318483, 3142435333, 2964668522, 2784950843, 2603208570,
  2419360777, 2233318763, 2044983642, 1854249462, 1660984651, 1465047648, 1266275582, 1064477845, 859430483, 650859688,
  438430099, 221714088, 0]

private def c171_out : List Nat :=
[0, 163087854, 325579489, 487474874, 648773977, 809476763, 969583193, 1129093228, 1288006824, 1446323936,
  1604044514, 1761168506, 1917695856, 2073626505, 2228960390, 2383697445, 2537837600, 2691380779, 2844326904, 2996675891,
  3148427651, 3299582092, 3450139115, 3600098616, 3749460485, 3898224606, 4046390857, 4193959109, 4340929226, 4487301064,
  4633074472, 4778249288, 4922825343, 5066802477, 5210180537, 5352959381, 5495138877, 5636718905, 5777699354, 5918080119,
  6057861105, 6197042224, 6335623396, 6473604549, 6610985617, 6747766543, 6883947275, 7019527769, 7154507989, 7288887903,
  7422667488, 7555846726, 7688425605, 7820404119, 7951782269, 8082560061, 8212737506, 8342314621, 8471291428, 8599667956,
  8727444239, 8854620316, 8981196229, 9107172026, 9232547760, 9357323486, 9481499266, 9605075164, 9728051249, 9850427593,
  9972204272, 10093381365, 10213958956, 10333937130, 10453315977, 10572095589, 10690276063, 10807857496, 10924839989, 11041223645,
  11157008572, 11272194878, 11386782673, 11500772069, 11614163180, 11726956121, 11839151009, 11950747964, 12061747105, 12172148553,
  12281952431, 12391158862, 12499767970, 12607779880, 12715194717, 12822012607, 12928233675, 13033858048, 13138885851, 13243317211,
  13347152253, 13450391103, 13553033885, 13655080723, 13756531741, 13857387061, 13957646804, 14057311091, 14156380040, 14254853769,
  14352732392, 14450016024, 14546704777, 14642798760, 14738298084, 14833202863, 14927513207, 15021229225, 15114351021, 15206878696,
  15298812348, 15390152070, 15480897953, 15571050086, 15660608553, 15749573434, 15837944804, 15925722734, 16012907290, 16099498531,
  16185496512, 16270901284, 16355712890, 16439931368, 16523556751, 16606589065, 16689028329, 16770874557, 16852127755, 16932787925,
  17012855061, 17092329150, 17171210172, 17249498098, 17327192890, 17404294503, 17480802884, 17556717970, 17632039689, 17706767959,
  17780902689, 17854443779, 17927391118, 17999744584, 18071504045, 18142669359, 18213240371, 18283216915, 18352598812, 18421385871,
  18489577888, 18557174646, 18624175915, 18690581449, 18756390989, 18821604261, 18886220975, 18950240826, 19013663492, 19076488634,
  19138715895, 19200344900, 19261375256, 19321806551, 19381638351, 19440870203, 19499501632, 19557532141, 19614961209, 19671788291,
  19728012817, 19783634189, 19838651783, 19893064945, 19946872992, 20000075210, 20052670851, 20104659131, 20156039231, 20206810293,
  20256971417, 20306521659, 20355460030, 20403785490, 20451496946, 20498593248, 20545073182, 20590935467, 20636178747, 20680801582,
  20724802438, 20768179674, 20810931518, 20853059369, 20894564609, 20935448600, 20975713048, 21015359807, 21054390168, 21092805405,
  21130606747, 21167795432, 21204372679, 21240339689, 21275697644, 21310447683, 21344590953, 21378128583, 21411061683, 21443391345,
  21475118616, 21506244499, 21536770031, 21566696287, 21596024212, 21624754708, 21652888767, 21680427336, 21707371370, 21733721947,
  21759479927, 21784646126, 21809221368, 21833206515, 21856602355, 21879409655, 21901629164, 21923261613, 21944307712, 21964768183,
  21984643729, 22003935003, 22022642638, 22040767280, 22058309555, 22075270132, 22091649596, 22107448420, 22122667119, 22137306188,
  22151366651, 22164848505, 22177752218, 22190078236, 22201826986, 22212998874, 22223594285, 22233613583, 22243057112, 22251925159,
  22260218024, 22267935988, 22275079308, 22281648220, 22287642938, 22293063618, 22297910429, 22302183519, 22305883013, 22309009012,
  22311561556, 22313540701, 22314946479, 22315778897, 22316037939, 22315723565, 22314835709, 22313374281, 22311339125, 22308730101,
  22305547043, 22301789759, 22297458029, 22292551609, 22287070739, 22281016059, 22274387144, 22267183627, 22259405026, 22251050829,
  22242120583, 22232613717, 22222529626, 22211868233, 22200628867, 22188810826, 22176413376, 22163435748, 22149877140, 22135736716,
  22121013704, 22105707196, 22089816247, 22073339875, 22056277166, 22038627060, 22020388459, 22001560332, 21982141498, 21962131070,
  21941527893, 21920330652, 21898537987, 21876148493, 21853160717, 21829573279, 21805384626, 21780593155, 21755197210, 21729195081,
  21702585133, 21675365544, 21647534431, 21619089852, 21590030002, 21560352917, 21530056262, 21499137953, 21467595762, 21435427259,
  21402630176, 21369201910, 21335140077, 21300441874, 21265104637, 21229125550, 21192501691, 21155230061, 21117307538, 21078730868,
  21039496705, 20999601586, 20959041922, 20917814008, 20875913971, 20833337936, 20790081728, 20746141009, 20701511270, 20656187818,
  20610165766, 20563440020, 20516005262, 20467855938, 20418986238, 20369390143, 20319061247, 20267992820, 20216177778, 20163608648,
  20110277527, 20056176039, 20001295279, 19945625774, 19889157338, 19831879017, 19773778967, 19714844300, 19655060892, 19594413103,
  19532883421, 19470451937, 19407094695, 19343351384, 19279220272, 19214699619, 19149849264, 19084696453, 19019146765, 18953198396,
  18886845259, 18820089778, 18752930094, 18685364326, 18617390575, 18549002533, 18480202651, 18410988968, 18341359503, 18271312253,
  18200840674, 18129938136, 18058611681, 17986868436, 17914687790, 17842062884, 17769010265, 17695523042, 17621603754, 17547274090,
  17472498275, 17397269165, 17321589252, 17245465963, 17168887093, 17091850212, 17014352852, 16936392535, 16857966741, 16779078025,
  16699723837, 16619896424, 16539593130, 16458816543, 16377563974, 16295843344, 16213641270, 16130938766, 16047743770, 15964053399,
  15879958345, 15795284306, 15710111564, 15624437104, 15538257871, 15451570766, 15364372648, 15276660332, 15188430589, 15099674240,
  15010393870, 14920586107, 14830247530, 14739374668, 14647963999, 14556005756, 14463502509, 14370450572, 14276846215, 14182685627,
  14087958482, 13992667334, 13896808216, 13800377067, 13703369775, 13605782161, 13507609976, 13408848900, 13309487614, 13209528586,
  13108967273, 13007799051, 12906019215, 12803622978, 12700693241, 12597298377, 12493257041, 12388578841, 12283243491, 12177245485,
  12070594604, 11963269754, 11855265135, 11746669857, 11637382721, 11527397539, 11416708028, 11305307743, 11193190121, 11080348477,
  10966793100, 10852499820, 10737461506, 10621670834, 10505138350, 10387838365, 10269763079, 10150923191, 10031291752, 9910917946,
  9789754903, 9667774356, 9544967288, 9421324410, 9296836214, 9171513797, 9045326235, 8918263233, 8790314236, 8661468350,
  8531736870, 8401085768, 8269503171, 8136976873, 8003528599, 7869129180, 7733713215, 7597321232, 7459926738, 7321492596,
  7182044643, 7041522695, 6899962151, 6757288589, 6613523183, 6468637112, 6322609522, 6175424472, 6027057654, 5877483555,
  5726683239, 5574633031, 5421308389, 5266685541, 5110732127, 4953444058, 4794765946, 4634665902, 4473110300, 4310063336,
  4145486736, 3979340636, 3811581388, 3642163464, 3471037413, 3298161662, 3123464207, 2946883092, 2768351109, 2587794532,
  2405132435, 2220276117, 2033126691, 1843578206, 1651499091, 1456747783, 1259161412, 1058549370, 854687703, 647302603,
  436058709, 220528393, 0]

private def c172_m0 : List Nat :=
[0, 161685468, 322780092, 483283850, 643196717, 802518667, 961249669, 1119389689, 1276938691, 1433896634,
  1590263475, 1746039166, 1901223655, 2055816887, 2209818802, 2363229336, 2516048420, 2668275980, 2819911938, 2970956209,
  3121408704, 3271269327, 3420537977, 3569214545, 3717298917, 3864790971, 4011690577, 4157997597, 4303711885, 4448833284,
  4593361648, 4737296838, 4880638724, 5023387185, 5165542110, 5307103398, 5448070957, 5588444703, 5728224559, 5867410455,
  6006002328, 6144000123, 6281403791, 6418213290, 6554428585, 6690049647, 6825076454, 6959508989, 7093347243, 7226591210,
  7359240892, 7491296296, 7622757435, 7753624326, 7883896991, 8013575459, 8142659762, 8271149940, 8399046036, 8526348097,
  8653056175, 8779170327, 8904690614, 9029617100, 9153949852, 9277688943, 9400834448, 9523386446, 9645345019, 9766710252,
  9887482234, 10007661056, 10127246812, 10246239600, 10364639519, 10482446672, 10599661162, 10716283097, 10832312587, 10947749743,
  11062594677, 11176847504, 11290508339, 11403577300, 11516054506, 11627940076, 11739234132, 11849936795, 11960048188, 12069568434,
  12178497658, 12286835984, 12394583537, 12501740442, 12608306824, 12714282807, 12819668517, 12924464078, 13028669614, 13132285248,
  13235311103, 13337747301, 13439593962, 13540851206, 13641519152, 13741597917, 13841087616, 13939988364, 14038300272, 14136023450,
  14233158006, 14329704046, 14425661677, 14521031008, 14615812145, 14710005192, 14803610249, 14896627411, 14989056771, 15080898419,
  15172152438, 15262818913, 15352897922, 15442389540, 15531293837, 15619610877, 15707340720, 15794483420, 15881039026, 15967007582,
  16052389125, 16137183687, 16221391295, 16305011968, 16388045719, 16470492555, 16552352476, 16633625477, 16714311546, 16794410663,
  16873922801, 16952847924, 17031185987, 17108936939, 17186100720, 17262677260, 17338666479, 17414068290, 17488882594, 17563109284,
  17636748242, 17709799340, 17782262438, 17854137388, 17925424028, 17996122184, 18066231671, 18135752292, 18204683835, 18273026077,
  18340778781, 18407941695, 18474514553, 18540497074, 18605888963, 18670689907, 18734899579, 18798517633, 18861543706, 18923977418,
  18985818370, 19047066143, 19107720299, 19167780379, 19227245902, 19286116367, 19344391247, 19402069993, 19459152029, 19515636754,
  19571523539, 19626811727, 19681500631, 19735589533, 19789077681, 19841964290, 19894248538, 19945929564, 19997006466, 20047478299,
  20097344073, 20146602747, 20195253228, 20243294366, 20290724949, 20337543698, 20383749258, 20429340193, 20474314973, 20518671963,
  20562409397, 20605528642, 20648031048, 20689917947, 20731190653, 20771850819, 20811900248, 20851340184, 20890171852, 20928396436,
  20966015126, 21003029094, 21039439495, 21075247467, 21110454103, 21145060505, 21179067757, 21212476925, 21245289057, 21277505158,
  21309126187, 21340153139, 21370587045, 21400428809, 21429679292, 21458339445, 21486410172, 21513892389, 21540787132, 21567095222,
  21592817434, 21617954554, 21642507406, 21666476738, 21689863279, 21712667741, 21734890816, 21756533179, 21777595514, 21798078487,
  21817982715, 21837308796, 21856057340, 21874228937, 21891824220, 21908843741, 21925287938, 21941157292, 21956452266, 21971173846,
  21985321999, 21998897160, 22011899744, 22024330144, 22036188735, 22047475869, 22058191880, 22068337080, 22077911726, 22086916089,
  22095350418, 22103214941, 22110509864, 22117235373, 22123391594, 22128978668, 22133996715, 22138445831, 22142326090, 22145637505,
  22148380104, 22150553892, 22152158851, 22153194938, 22153662086, 22153560205, 22152889179, 22151648827, 22149838984, 22147459460,
  22144510038, 22140990476, 22136900504, 22132240338, 22127010588, 22121210807, 22114840606, 22107899482, 22100386900, 22092302388,
  22083645352, 22074415169, 22064611737, 22054234367, 22043282336, 22031754891, 22019651245, 22006970578, 21993712035, 21979874825,
  21965458024, 21950460669, 21934881761, 21918720369, 21901975417, 21884645790, 21866730442, 21848228176, 21829138089, 21809459010,
  21789189610, 21768328516, 21746874308, 21724825520, 21702180759, 21678938460, 21655097008, 21630654734, 21605609917, 21579960912,
  21553705885, 21526842943, 21499370134, 21471285644, 21442587499, 21413273357, 21383341124, 21352788565, 21321613243, 21289812884,
  21257384878, 21224326835, 21190635948, 21156309548, 21121344814, 21085738821, 21049488567, 21012590928, 20975042648, 20936840381,
  20897980663, 20858459906, 20818274406, 20777420291, 20735893690, 20693690430, 20650806179, 20607236433, 20562976507, 20518021521,
  20472366390, 20426005807, 20378934229, 20331145859, 20282634692, 20233394339, 20183418088, 20132698875, 20081229248, 20029001329,
  19976006770, 19922236696, 19867681668, 19812331536, 19756175387, 19699201424, 19641396811, 19582747484, 19523237870, 19462850535,
  19401565661, 19339359407, 19276768788, 19213792100, 19150427611, 19086673581, 19022589849, 18958203661, 18893420595, 18828238849,
  18762652335, 18696663477, 18630270416, 18563471271, 18496264143, 18428642724, 18360609465, 18292162405, 18223299562, 18154018935,
  18084313979, 18014178064, 17943618232, 17872641610, 17801227587, 17729369304, 17657083308, 17584362708, 17511210043, 17437647002,
  17363637810, 17289175323, 17214262033, 17138905367, 17063093120, 16986822862, 16910092125, 16832898431, 16755239260, 16677117167,
  16598529602, 16519468812, 16439932141, 16359922177, 16279436231, 16198482224, 16117046773, 16035110892, 15952682519, 15869758771,
  15786430340, 15702522923, 15618116804, 15533208967, 15447796357, 15361875875, 15275444380, 15188498687, 15101035567, 15013045841,
  14924532094, 14835490954, 14745919000, 14655812761, 14565168715, 14473977095, 14382240471, 14289955157, 14197117423, 14103723458,
  14009762936, 13915238411, 13820145916, 13724481390, 13628240721, 13531419730, 13434014168, 13336019715, 13237425052, 13138232647,
  13038437957, 12938036358, 12837023145, 12735393531, 12633230417, 12530602176, 12427327463, 12323415886, 12218847159, 12113615776,
  12007731518, 11901173291, 11793935295, 11686106640, 11577586127, 11468367568, 11358444680, 11247811018, 11136460019, 11024384998,
  10911596244, 10798069587, 10683797896, 10568773847, 10453007986, 10336474624, 10219165961, 10101092696, 9982227880, 9862620697,
  9742224277, 9621010353, 9498969908, 9376093653, 9252372080, 9127816286, 9002395347, 8876098968, 8748916594, 8620837331,
  8491872474, 8361987995, 8231172021, 8099412346, 7966730695, 7833097899, 7698448557, 7562823197, 7426195326, 7288527807,
  7149846477, 7010091152, 6869297231, 6727390292, 6584391509, 6440272061, 6295011094, 6148592667, 6000992472, 5852184996,
  5702151303, 5550867718, 5398309699, 5244453474, 5089266683, 4932745237, 4774833748, 4615500327, 4454711348, 4292431007,
  4128621030, 3963241553, 3796248928, 3627597627, 3457238199, 3285129071, 3111198239, 2935383747, 2757618387, 2577828433,
  2395932959, 2211843264, 2025460461, 1836678599, 1645366107, 1451381422, 1254561674, 1054716255, 851621211, 645002734,
  434525463, 219761770, 0]

private def c172_out : List Nat :=
[0, 161684175, 322777511, 483279986, 643191576, 802512253, 961241988, 1119380747, 1276928493, 1433885185,
  1590250780, 1746025231, 1901208486, 2055800489, 2209801181, 2363210497, 2516028369, 2668254723, 2819889480, 2970932556,
  3121383861, 3271243300, 3420510772, 3569186168, 3717269374, 3864760267, 4011658718, 4157964589, 4303677734, 4448797996,
  4593325229, 4737259294, 4880600061, 5023347408, 5165501225, 5307061412, 5448027876, 5588400533, 5728179306, 5867364124,
  6005954926, 6143951656, 6281354265, 6418162711, 6554376959, 6689996981, 6825022754, 6959454261, 7093291493, 7226534445,
  7359183118, 7491237519, 7622697661, 7753563561, 7883835242, 8013512731, 8142596062, 8271085274, 8398980410, 8526281518,
  8652988650, 8779101862, 8904621215, 9029546773, 9153878604, 9277616780, 9400761376, 9523312472, 9645270149, 9766634493,
  9887405592, 10007583537, 10127168423, 10246160347, 10364559409, 10482365711, 10599579357, 10716200453, 10832229111, 10947665442,
  11062509558, 11176761573, 11290421603, 11403489765, 11515966178, 11627850961, 11739144236, 11849846125, 11959956751, 12069476237,
  12178404707, 12286742285, 12394489096, 12501645266, 12608210919, 12714186180, 12819571174, 12924366026, 13028570859, 13132185797,
  13235210962, 13337646476, 13439492460, 13540749034, 13641416316, 13741494424, 13840983472, 13939883575, 14038194844, 14135917390,
  14233051321, 14329596742, 14425553760, 14520922485, 14615703023, 14709895477, 14803499947, 14896516529, 14988945315, 15080786395,
  15172039853, 15262705773, 15352784234, 15442275310, 15531179071, 15619495582, 15707224902, 15794367085, 15880922180, 15966890231,
  16052271276, 16137065347, 16221272469, 16304892663, 16387925941, 16470372311, 16552231772, 16633504319, 16714189941, 16794288617,
  16873800320, 16952725014, 17031062655, 17108813191, 17185976562, 17262552698, 17338541520, 17413942939, 17488756858, 17562983169,
  17636621754, 17709672485, 17782135223, 17854009818, 17925296109, 17995993923, 18066103074, 18135623365, 18204554585, 18272896509,
  18340648901, 18407811509, 18474384067, 18540366295, 18605757896, 18670558559, 18734767955, 18798385739, 18861411549, 18923845004,
  18985685704, 19046933231, 19107587147, 19167646993, 19227112289, 19285982532, 19344257196, 19401935732, 19459017564, 19515502091,
  19571388684, 19626676686, 19681365409, 19735454136, 19788942115, 19841828561, 19894112651, 19945793525, 19996870281, 20047341974,
  20097207613, 20146466158, 20195116516, 20243157537, 20290588009, 20337406652, 20383612112, 20429202952, 20474177643, 20518534549,
  20562271905, 20605391078, 20647893418, 20689780256, 20731052906, 20771713022, 20811762406, 20851202303, 20890033937, 20928258492,
  20965877158, 21002891108, 21039301496, 21075109460, 21110316093, 21144922498, 21178929758, 21212338939, 21245151089, 21277367212,
  21308988268, 21340015252, 21370449195, 21400291002, 21429541532, 21458201737, 21486272522, 21513754801, 21540649610, 21566957771,
  21592680059, 21617817260, 21642370197, 21666339619, 21689726255, 21712530816, 21734753995, 21756396466, 21777458913, 21797942003,
  21817846353, 21837172560, 21855921234, 21874092966, 21891688388, 21908708053, 21925152398, 21941021904, 21956317034, 21971038774,
  21985187092, 21998762422, 22011765179, 22024195756, 22036054528, 22047341848, 22058058049, 22068203443, 22077778287, 22086782851,
  22095217385, 22103082117, 22110377254, 22117102980, 22123259422, 22128846721, 22133864996, 22138314344, 22142194839, 22145506494,
  22148249337, 22150423373, 22152028583, 22153064925, 22153532332, 22153430713, 22152759952, 22151519869, 22149710299, 22147331051,
  22144381909, 22140862630, 22136772945, 22132113069, 22126883613, 22121084129, 22114714229, 22107773409, 22100261135, 22092176934,
  22083520212, 22074290347, 22064487236, 22054110189, 22043158486, 22031631372, 22019528060, 22006847730, 21993589526, 21979752660,
  21965336205, 21950339199, 21934760644, 21918599607, 21901855013, 21884525748, 21866610765, 21848108867, 21829019151, 21809340445,
  21789071421, 21768210706, 21746756880, 21724708478, 21702064105, 21678822197, 21654981138, 21630539261, 21605494844, 21579846241,
  21553591619, 21526729085, 21499256687, 21471172610, 21442474881, 21413161157, 21383229346, 21352677212, 21321502317, 21289702388,
  21257274814, 21224217206, 21190526756, 21156200796, 21121236504, 21085630956, 21049381150, 21012483961, 20974936134, 20936734322,
  20897875061, 20858354764, 20818169726, 20777316076, 20735789942, 20693587152, 20650703373, 20607134102, 20562874653, 20517920146,
  20472265497, 20425905398, 20378834307, 20331046426, 20282535750, 20233295890, 20183320134, 20132601418, 20081132291, 20028904875,
  19975910820, 19922141253, 19867586733, 19812237112, 19756081476, 19699108029, 19641303934, 19582655127, 19523146034, 19462759222,
  19401474873, 19339269147, 19276679056, 19213702896, 19150338935, 19086585433, 19022502229, 18958116569, 18893334031, 18828152813,
  18762566827, 18696578497, 18630185964, 18563387347, 18496180747, 18428559855, 18360527123, 18292080591, 18223218276, 18153938177,
  18084233749, 18014098361, 17943539057, 17872562963, 17801149467, 17729291712, 17657006244, 17584286172, 17511134034, 17437571521,
  17363562857, 17289100898, 17214188136, 17138831998, 17063020279, 16986750549, 16910020340, 16832827174, 16755168531, 16677046965,
  16598459928, 16519399666, 16439863523, 16359854087, 16279368669, 16198415190, 16116980267, 16035044914, 15952617069, 15869693849,
  15786365946, 15702459057, 15618053466, 15533146157, 15447734075, 15361814121, 15275383154, 15188437989, 15100975397, 15012986199,
  14924472980, 14835432367, 14745860941, 14655755230, 14565111711, 14473920619, 14382184522, 14289899735, 14197062529, 14103669092,
  14009709097, 13915185100, 13820093133, 13724429135, 13628188994, 13531368530, 13433963496, 13335969571, 13237375435, 13138183558,
  13038389396, 12937988325, 12836975640, 12735346554, 12633183968, 12530556255, 12427282070, 12323371021, 12218802822, 12113571967,
  12007688237, 11901130538, 11793893070, 11686064943, 11577544958, 11468326927, 11358404567, 11247771433, 11136420962, 11024346468,
  10911558242, 10798032112, 10683760949, 10568737428, 10452972095, 10336439261, 10219131126, 10101058388, 9982194100, 9862587445,
  9742191552, 9620978156, 9498938239, 9376062512, 9252341467, 9127786201, 9002365789, 8876069938, 8748888092, 8620809356,
  8491845027, 8361961075, 8231145628, 8099386481, 7966705358, 7833073090, 7698424276, 7562799444, 7426172101, 7288505110,
  7149824308, 7010069510, 6869276116, 6727369705, 6584371449, 6440252529, 6294992090, 6148574191, 6000974524, 5852167576,
  5702134411, 5550851354, 5398293862, 5244438165, 5089251902, 4932730984, 4774820023, 4615487130, 4454698679, 4292418866,
  4128609417, 3963230468, 3796238371, 3627587598, 3457228697, 3285120097, 3111189793, 2935375828, 2757610996, 2577821569,
  2395926623, 2211837456, 2025455181, 1836673847, 1645361883, 1451377726, 1254558506, 1054713615, 851619099, 645001150,
  434524407, 219761242, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 542 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 412 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 96667698 97417060 1000000 tailC_130_1024 412 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 269149735462 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    269149735462 * 749362 ^ 80 ≤ 26 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 26 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 542, (runPrimalTours 542 130 1024 80 (gsInitList180 542)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 542) (b := 130) (epsP := 1024) (s_sub_b := 412) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 96667698) (bp := 97417060) (p := 749362) (q := 1000000)
    (D := 1000000000) (A := 269149735462) (B := 26) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 542 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 373) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 542 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 372) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 542 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 371) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 542 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 370) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 542 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 370) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 542 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 542 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 542 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 542 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 542 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 542 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 542 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 542 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 161684164 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 542 W14_D_FIN W14_EPS_172 (runCone 542 w14OuterCone c172_out) = 161684164 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 161684164 D24 (1237875 * 1237875) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 542 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 542 542 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 542 542 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 542, (gsSchedUQ24_180 542 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 542 w14OuterStages = (runPrimalTours 542 172 W14_EPS_172 23 (runPrimalTours 542 171 W14_EPS_172 3 (runPrimalTours 542 170 W14_EPS_172 4 (runPrimalTours 542 169 W14_EPS_172 2 (runPrimalTours 542 130 W14_EPS_PRE 80 (gsInitList180 542)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 542 w14OuterStages = (runPrimalTours 542 172 44000 23 (runPrimalTours 542 171 44000 3 (runPrimalTours 542 170 44000 4 (runPrimalTours 542 169 44000 2 (runPrimalTours 542 130 1024 80 (gsInitList180 542)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 542, (runPrimalTours 542 169 44000 2 (runPrimalTours 542 130 1024 80 (gsInitList180 542))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 542, (runPrimalTours 542 170 44000 4 (runPrimalTours 542 169 44000 2 (runPrimalTours 542 130 1024 80 (gsInitList180 542)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 542, (runPrimalTours 542 171 44000 3 (runPrimalTours 542 170 44000 4 (runPrimalTours 542 169 44000 2 (runPrimalTours 542 130 1024 80 (gsInitList180 542))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 542 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 542) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 542) (le_refl 542)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 542) (le_refl 542)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 161684164 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 542 W14_D_FIN W14_EPS_172
            (runCone 542 w14OuterCone (gsSchedUQ24_180 542 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 542 W14_D_FIN W14_EPS_172 (runCone 542 w14OuterCone c172_out) := hmono_n
      _ = 161684164 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((161684164 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1237875 * 1237875 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
