import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 621` Hermite Multiplier (`gamma = 2466959 / 10000 = 246.695900`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x6 -> 171x2 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `184823058` (`gamma_exact = 246.695889 <= 246.695900`).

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
def W14_GAMMA_NUM : Nat := 2466959
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 6 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1566050560, 3127049344, 4682996352, 6233891584, 7779735040, 9320526720, 10856266624, 12386954752, 13912591104,
  15433175680, 16948708480, 18459189504, 19964618752, 21464996224, 22960321920, 24450595840, 25935817984, 27415988352, 28891106944,
  30361173760, 31826188800, 33286152064, 34741063552, 36190923264, 37635731200, 39075487360, 40510191744, 41939844352, 43364445184,
  44783994240, 46198491520, 47607937024, 49012330752, 50411672704, 51805962880, 53195201280, 54579387904, 55958522752, 57332605824,
  58701637120, 60065616640, 61424544384, 62778420352, 64127244544, 65471016960, 66809737600, 68143406464, 69472023552, 70795588864,
  72114102400, 73427564160, 74735974144, 76039332352, 77337638784, 78630893440, 79919096320, 81202247424, 82480346752, 83753394304,
  85021390080, 86284334080, 87542226304, 88795066752, 90042855424, 91285592320, 92523277440, 93755910784, 94983492352, 96206022144,
  97423500160, 98635926400, 99843300864, 101045623552, 102242894464, 103435113600, 104622280960, 105804396544, 106981460352, 108153472384,
  109320432640, 110482341120, 111639197824, 112791002752, 113937755904, 115079457280, 116216106880, 117347704704, 118474250752, 119595745024,
  120712187520, 121823578240, 122929917184, 124031204352, 125127439744, 126218623360, 127304755200, 128385835264, 129461863552, 130532840064,
  131598764800, 132659637760, 133715458944, 134766228352, 135811945984, 136852611840, 137888225920, 138918788224, 139944298752, 140964757504,
  141980164480, 142990519680, 143995823104, 144996074752, 145991274624, 146981422720, 147966519040, 148946563584, 149921556352, 150891497344,
  151856386560, 152816224000, 153771009664, 154720743552, 155665425664, 156605056000, 157539634560, 158469161344, 159393636352, 160313059584,
  161227431040, 162136750720, 163041018624, 163940234752, 164834399104, 165723511680, 166607572480, 167486581504, 168360538752, 169229444224,
  170093297920, 170952099840, 171805849984, 172654548352, 173498194944, 174336789760, 175170332800, 175998824064, 176822263552, 177640651264,
  178453987200, 179262271360, 180065503744, 180863684352, 181656813184, 182444890240, 183227915520, 184005889024, 184778810752, 185546680704,
  186309498880, 187067265280, 187819979904, 188567642752, 189310253824, 190047813120, 190780320640, 191507776384, 192230180352, 192947532544,
  193659832960, 194367081600, 195069278464, 195766423552, 196458516864, 197145558400, 197827548160, 198504486144, 199176372352, 199843206784,
  200504989440, 201161720320, 201813399424, 202460026752, 203101602304, 203738126080, 204369598080, 204996018304, 205617386752, 206233703424,
  206844968320, 207451181440, 208052342784, 208648452352, 209239510144, 209825516160, 210406470400, 210982372864, 211553223552, 212119022464,
  212679769600, 213235464960, 213786108544, 214331700352, 214872240384, 215407728640, 215938165120, 216463549824, 216983882752, 217499163904,
  218009393280, 218514570880, 219014696704, 219509770752, 219999793024, 220484763520, 220964682240, 221439549184, 221909364352, 222374127744,
  222833839360, 223288499200, 223738107264, 224182663552, 224622168064, 225056620800, 225486021760, 225910370944, 226329668352, 226743913984,
  227153107840, 227557249920, 227956340224, 228350378752, 228739365504, 229123300480, 229502183680, 229876015104, 230244794752, 230608522624,
  230967198720, 231320823040, 231669395584, 232012916352, 232351385344, 232684802560, 233013168000, 233336481664, 233654743552, 233967953664,
  234276112000, 234579218560, 234877273344, 235170276352, 235458227584, 235741127040, 236018974720, 236291770624, 236559514752, 236822207104,
  237079847680, 237332436480, 237579973504, 237822458752, 238059892224, 238292273920, 238519603840, 238741881984, 238959108352, 239171282944,
  239378405760, 239580476800, 239777496064, 239969463552, 240156379264, 240338243200, 240515055360, 240686815744, 240853524352, 241015181184,
  241171786240, 241323339520, 241469841024, 241611290752, 241747688704, 241879034880, 242005329280, 242126571904, 242242762752, 242353901824,
  242459989120, 242561024640, 242657008384, 242747940352, 242833820544, 242914648960, 242990425600, 243061150464, 243126823552, 243187444864,
  243243014400, 243293532160, 243338998144, 243379412352, 243414774784, 243445085440, 243470344320, 243490551424, 243505706752, 243515810304,
  243520862080, 243520862080, 243515810304, 243505706752, 243490551424, 243470344320, 243445085440, 243414774784, 243379412352, 243338998144,
  243293532160, 243243014400, 243187444864, 243126823552, 243061150464, 242990425600, 242914648960, 242833820544, 242747940352, 242657008384,
  242561024640, 242459989120, 242353901824, 242242762752, 242126571904, 242005329280, 241879034880, 241747688704, 241611290752, 241469841024,
  241323339520, 241171786240, 241015181184, 240853524352, 240686815744, 240515055360, 240338243200, 240156379264, 239969463552, 239777496064,
  239580476800, 239378405760, 239171282944, 238959108352, 238741881984, 238519603840, 238292273920, 238059892224, 237822458752, 237579973504,
  237332436480, 237079847680, 236822207104, 236559514752, 236291770624, 236018974720, 235741127040, 235458227584, 235170276352, 234877273344,
  234579218560, 234276112000, 233967953664, 233654743552, 233336481664, 233013168000, 232684802560, 232351385344, 232012916352, 231669395584,
  231320823040, 230967198720, 230608522624, 230244794752, 229876015104, 229502183680, 229123300480, 228739365504, 228350378752, 227956340224,
  227557249920, 227153107840, 226743913984, 226329668352, 225910370944, 225486021760, 225056620800, 224622168064, 224182663552, 223738107264,
  223288499200, 222833839360, 222374127744, 221909364352, 221439549184, 220964682240, 220484763520, 219999793024, 219509770752, 219014696704,
  218514570880, 218009393280, 217499163904, 216983882752, 216463549824, 215938165120, 215407728640, 214872240384, 214331700352, 213786108544,
  213235464960, 212679769600, 212119022464, 211553223552, 210982372864, 210406470400, 209825516160, 209239510144, 208648452352, 208052342784,
  207451181440, 206844968320, 206233703424, 205617386752, 204996018304, 204369598080, 203738126080, 203101602304, 202460026752, 201813399424,
  201161720320, 200504989440, 199843206784, 199176372352, 198504486144, 197827548160, 197145558400, 196458516864, 195766423552, 195069278464,
  194367081600, 193659832960, 192947532544, 192230180352, 191507776384, 190780320640, 190047813120, 189310253824, 188567642752, 187819979904,
  187067265280, 186309498880, 185546680704, 184778810752, 184005889024, 183227915520, 182444890240, 181656813184, 180863684352, 180065503744,
  179262271360, 178453987200, 177640651264, 176822263552, 175998824064, 175170332800, 174336789760, 173498194944, 172654548352, 171805849984,
  170952099840, 170093297920, 169229444224, 168360538752, 167486581504, 166607572480, 165723511680, 164834399104, 163940234752, 163041018624,
  162136750720, 161227431040, 160313059584, 159393636352, 158469161344, 157539634560, 156605056000, 155665425664, 154720743552, 153771009664,
  152816224000, 151856386560, 150891497344, 149921556352, 148946563584, 147966519040, 146981422720, 145991274624, 144996074752, 143995823104,
  142990519680, 141980164480, 140964757504, 139944298752, 138918788224, 137888225920, 136852611840, 135811945984, 134766228352, 133715458944,
  132659637760, 131598764800, 130532840064, 129461863552, 128385835264, 127304755200, 126218623360, 125127439744, 124031204352, 122929917184,
  121823578240, 120712187520, 119595745024, 118474250752, 117347704704, 116216106880, 115079457280, 113937755904, 112791002752, 111639197824,
  110482341120, 109320432640, 108153472384, 106981460352, 105804396544, 104622280960, 103435113600, 102242894464, 101045623552, 99843300864,
  98635926400, 97423500160, 96206022144, 94983492352, 93755910784, 92523277440, 91285592320, 90042855424, 88795066752, 87542226304,
  86284334080, 85021390080, 83753394304, 82480346752, 81202247424, 79919096320, 78630893440, 77337638784, 76039332352, 74735974144,
  73427564160, 72114102400, 70795588864, 69472023552, 68143406464, 66809737600, 65471016960, 64127244544, 62778420352, 61424544384,
  60065616640, 58701637120, 57332605824, 55958522752, 54579387904, 53195201280, 51805962880, 50411672704, 49012330752, 47607937024,
  46198491520, 44783994240, 43364445184, 41939844352, 40510191744, 39075487360, 37635731200, 36190923264, 34741063552, 33286152064,
  31826188800, 30361173760, 28891106944, 27415988352, 25935817984, 24450595840, 22960321920, 21464996224, 19964618752, 18459189504,
  16948708480, 15433175680, 13912591104, 12386954752, 10856266624, 9320526720, 7779735040, 6233891584, 4682996352, 3127049344,
  1566050560, 0]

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
[0, 223966175, 447212853, 669740031, 891547706, 1112635875, 1333004535, 1552653682, 1771583314, 1989793427,
  2207284018, 2424055084, 2640106621, 2855438626, 3070051096, 3283944028, 3497117418, 3709571263, 3921305560, 4132320306,
  4342615498, 4552191133, 4761047209, 4969183722, 5176600670, 5383298051, 5589275863, 5794534103, 5999072769, 6202891860,
  6405991374, 6608371309, 6810031665, 7010972440, 7211193633, 7410695244, 7609477273, 7807539719, 8004882583, 8201505865,
  8397409566, 8592593686, 8787058227, 8980803191, 9173828578, 9366134391, 9557720633, 9748587305, 9938734411, 10128161954,
  10316869937, 10504858364, 10692127238, 10878676564, 11064506347, 11249616591, 11434007301, 11617678483, 11800630142, 11982862284,
  12164374914, 12345168040, 12525241667, 12704595803, 12883230454, 13061145628, 13238341331, 13414817571, 13590574356, 13765611693,
  13939929591, 14113528057, 14286407099, 14458566725, 14630006944, 14800727763, 14970729190, 15140011234, 15308573902, 15476417203,
  15643541144, 15809945732, 15975630975, 16140596881, 16304843456, 16468370706, 16631178638, 16793267258, 16954636571, 17115286582,
  17275217295, 17434428714, 17592920842, 17750693682, 17907747236, 18064081504, 18219696486, 18374592181, 18528768587, 18682225701,
  18834963518, 18986982033, 19138281238, 19288861125, 19438721684, 19587862902, 19736284766, 19883987261, 20030970370, 20177234076,
  20322778360, 20467603203, 20611708585, 20755094484, 20897760879, 21039707749, 21180935071, 21321442822, 21461230981, 21600299524,
  21738648430, 21876277676, 22013187240, 22149377101, 22284847238, 22419597630, 22553628257, 22686939100, 22819530140, 22951401359,
  23082552741, 23212984269, 23342695928, 23471687704, 23599959585, 23727511558, 23854343613, 23980455740, 24105847931, 24230520179,
  24354472478, 24477704824, 24600217214, 24722009646, 24843082120, 24963434637, 25083067199, 25201979811, 25320172478, 25437645207,
  25554398007, 25670430888, 25785743861, 25900336940, 26014210140, 26127363476, 26239796967, 26351510631, 26462504489, 26572778563,
  26682332876, 26791167453, 26899282319, 27006677502, 27113353029, 27219308931, 27324545237, 27429061980, 27532859192, 27635936906,
  27738295157, 27839933981, 27940853413, 28041053490, 28140534250, 28239295731, 28337337971, 28434661010, 28531264887, 28627149641,
  28722315312, 28816761941, 28910489567, 29003498230, 29095787969, 29187358824, 29278210834, 29368344037, 29457758471, 29546454173,
  29634431180, 29721689526, 29808229246, 29894050373, 29979152938, 30063536971, 30147202500, 30230149552, 30312378152, 30393888322,
  30474680082, 30554753450, 30634108441, 30712745067, 30790663337, 30867863257, 30944344830, 31020108054, 31095152925, 31169479434,
  31243087568, 31315977309, 31388148634, 31459601515, 31530335919, 31600351808, 31669649136, 31738227853, 31806087901, 31873229215,
  31939651723, 32005355345, 32070339992, 32134605568, 32198151966, 32260979070, 32323086754, 32384474881, 32445143302, 32505091855,
  32564320366, 32622828647, 32680616493, 32737683684, 32794029981, 32849655165, 32904559033, 32958741401, 33012202100, 33064940978,
  33116957898, 33168252744, 33218825411, 33268675808, 33317803859, 33366209502, 33413892688, 33460853382, 33507091562, 33552607218,
  33597400352, 33641470977, 33684819119, 33727444813, 33769348107, 33810529057, 33850987729, 33890724199, 33929738553, 33968030884,
  34005601294, 34042449893, 34078576798, 34113982134, 34148666033, 34182628634, 34215870081, 34248390524, 34280190119, 34311269028,
  34341627415, 34371265451, 34400183311, 34428381172, 34455859216, 34482617632, 34508656623, 34533976392, 34558577143, 34582459082,
  34605622415, 34628067348, 34649794088, 34670802839, 34691093811, 34710667212, 34729523248, 34747662122, 34765084035, 34781789185,
  34797777767, 34813049972, 34827605987, 34841445995, 34854570174, 34866978698, 34878671735, 34889649447, 34899911990, 34909459515,
  34918292167, 34926410085, 34933813400, 34940502235, 34946476703, 34951736908, 34956282946, 34960114902, 34963232849, 34965636851,
  34967326959, 34968303214, 34968565642, 34968114259, 34966949064, 34965070046, 34962477180, 34959170422, 34955149715, 34950414985,
  34944966139, 34938803070, 34931925649, 34924333732, 34916027152, 34907005723, 34897269239, 34886817470, 34875650164, 34863767046,
  34851167816, 34837852148, 34823819690, 34809070063, 34793602858, 34777417637, 34760513933, 34742891245, 34724549040, 34705486748,
  34685703763, 34665199440, 34643973094, 34622023999, 34599351384, 34575954431, 34551832275, 34526983999, 34501408632, 34475105146,
  34448072452, 34420309396, 34391814755, 34362587233, 34332625456, 34301927965, 34270493208, 34238319534, 34205405183, 34171748272,
  34137346785, 34102198552, 34066301229, 34029652262, 33992253773, 33954107930, 33915216781, 33875582213, 33835206158, 33794090512,
  33752237854, 33709649402, 33666326983, 33622272386, 33577487364, 33531973630, 33485732863, 33438766702, 33391076750, 33342664527,
  33293531560, 33243679340, 33193109320, 33141822914, 33089821499, 33037106365, 32983678814, 32929540108, 32874691472, 32819134091,
  32762869062, 32705897493, 32648220453, 32589838972, 32530754040, 32470966608, 32410477586, 32349287845, 32287398161, 32224809325,
  32161522084, 32097537146, 32032855177, 31967476801, 31901403275, 31834636372, 31767176456, 31699023963, 31630179170, 31560642309,
  31490413685, 31419493439, 31347881666, 31275579146, 31202585875, 31128901801, 31054526824, 30979460796, 30903703519, 30827254745,
  30750114308, 30672281857, 30593756988, 30514539246, 30434628258, 30354023458, 30272724224, 30190730022, 30108040114, 30024654146,
  29940571406, 29855790971, 29770311856, 29684133011, 29597253322, 29509671768, 29421387099, 29332397996, 29242703068, 29152300852,
  29061189982, 28969368841, 28876835735, 28783588887, 28689626703, 28594947375, 28499548607, 28403428433, 28306584698, 28209014978,
  28110717066, 28011688311, 27911926353, 27811428279, 27710191360, 27608212669, 27505489139, 27402017606, 27297794742, 27192817050,
  27087080914, 26980582563, 26873318069, 26765283349, 26656474105, 26546886039, 26436514462, 26325354476, 26213400963, 26100648568,
  25987091684, 25872724442, 25757540682, 25641533942, 25524697431, 25407024091, 25288506365, 25169136280, 25048905408, 24927804820,
  24805825035, 24682955965, 24559186842, 24434506167, 24308901524, 24182359505, 24054865560, 23926403793, 23796956717, 23666504891,
  23535026470, 23402496545, 23268885418, 23134798643, 23000244142, 22865208536, 22729672840, 22593644997, 22457122125, 22320194920,
  22182689081, 22044684895, 21906179349, 21767169391, 21627651925, 21487623814, 21347081875, 21206022883, 21064437662, 20922328800,
  20779692928, 20636526630, 20492826438, 20348588832, 20203804051, 20058474667, 19912596998, 19766167320, 19619181823, 19471630186,
  19323514968, 19174832205, 19025577841, 18875747769, 18725337812, 18574343728, 18422761200, 18270578914, 18117799344, 17964417951,
  17810430116, 17655831139, 17500616239, 17344868322, 17188655766, 17031797233, 16874302335, 16716150793, 16557337106, 16397871062,
  16237731573, 16076912846, 15915503997, 15753403834, 15590606176, 15427104747, 15262893109, 15097964707, 14932312863, 14765947875,
  14598845581, 14430998859, 14262400393, 14093060738, 13922954213, 13752073029, 13580427894, 13407991870, 13234814150, 13060847874,
  12886064788, 12710455886, 12534011890, 12356723304, 12178601238, 11999614781, 11819753651, 11639007308, 11457364871, 11274837652,
  11091391636, 10907014968, 10721695459, 10535454851, 10348263994, 10160057505, 9970875932, 9780692803, 9589471003, 9397236391,
  9203928807, 9009583675, 8814126600, 8617578782, 8419911430, 8221103722, 8021139747, 7819995232, 7617644700, 7414069253,
  7209245257, 7003148213, 6795754396, 6587031495, 6376975474, 6165531002, 5952666250, 5738347659, 5522539496, 5305203567,
  5086300091, 4865785513, 4643614408, 4419737437, 4194113154, 3966669695, 3737345261, 3506072825, 3272778864, 3037382689,
  2799795874, 2559919859, 2317649082, 2072852450, 1825388997, 1575096621, 1321785736, 1065233821, 805169216, 541260142,
  273086134, 0]

private def eVec130 : List Nat :=
[0, 6991263, 13966537, 20925672, 27868517, 34794925, 41704747, 48597836, 55474046, 62333232,
  69175248, 75999950, 82807195, 89596842, 96368747, 103122771, 109858773, 116576615, 123276157, 129957262,
  136619793, 143263615, 149888591, 156494588, 163081473, 169649111, 176197372, 182726125, 189235238, 195724583,
  202194031, 208643455, 215072726, 221481720, 227870310, 234238373, 240585785, 246912422, 253218164, 259502888,
  265766475, 272008805, 278229760, 284429222, 290607074, 296763200, 302897484, 309009814, 315100074, 321168153,
  327213938, 333237319, 339238186, 345216430, 351171941, 357104613, 363014339, 368901014, 374764532, 380604789,
  386421682, 392215108, 397984968, 403731158, 409453581, 415152137, 420826727, 426477256, 432103626, 437705742,
  443283509, 448836834, 454365624, 459869787, 465349232, 470803868, 476233607, 481638358, 487018036, 492372552,
  497701821, 503005759, 508284279, 513537300, 518764738, 523966513, 529142542, 534292746, 539417047, 544515364,
  549587622, 554633744, 559653654, 564647276, 569614537, 574555364, 579469685, 584357427, 589218520, 594052895,
  598860483, 603641214, 608395022, 613121841, 617821605, 622494249, 627139709, 631757922, 636348825, 640912358,
  645448459, 649957070, 654438130, 658891583, 663317370, 667715437, 672085726, 676428185, 680742759, 685029395,
  689288042, 693518649, 697721165, 701895542, 706041730, 710159683, 714249355, 718310699, 722343670, 726348225,
  730324321, 734271916, 738190968, 742081438, 745943285, 749776472, 753580960, 757356713, 761103695, 764821872,
  768511208, 772171671, 775803229, 779405850, 782979503, 786524159, 790039789, 793526366, 796983861, 800412250,
  803811506, 807181606, 810522525, 813834241, 817116732, 820369978, 823593957, 826788652, 829954043, 833090112,
  836196844, 839274221, 842322230, 845340856, 848330085, 851289906, 854220305, 857121273, 859992800, 862834875,
  865647490, 868430639, 871184314, 873908508, 876603217, 879268437, 881904163, 884510393, 887087124, 889634356,
  892152087, 894640318, 897099050, 899528285, 901928024, 904298272, 906639032, 908950309, 911232109, 913484437,
  915707301, 917900708, 920064667, 922199186, 924304276, 926379947, 928426210, 930443077, 932430560, 934388674,
  936317431, 938216847, 940086937, 941927717, 943739203, 945521413, 947274364, 948998076, 950692568, 952357859,
  953993970, 955600922, 957178737, 958727437, 960247046, 961737586, 963199083, 964631561, 966035045, 967409561,
  968755137, 970071799, 971359575, 972618493, 973848582, 975049872, 976222393, 977366174, 978481249, 979567647,
  980625401, 981654544, 982655110, 983627131, 984570642, 985485679, 986372278, 987230477, 988060315, 988861831,
  989635067, 990380064, 991096866, 991785517, 992446061, 993078545, 993683015, 994259520, 994808109, 995328830,
  995821735, 996286875, 996724302, 997134070, 997516233, 997870845, 998197962, 998497640, 998769937, 999014910,
  999232618, 999423120, 999586476, 999722748, 999831996, 999914282, 999969669, 999998220, 1000000000, 999975072,
  999923503, 999845357, 999740701, 999609601, 999452126, 999268342, 999058319, 998822125, 998559829, 998271502,
  997957214, 997617036, 997251039, 996859294, 996441874, 995998851, 995530298, 995036289, 994516897, 993972196,
  993402261, 992807166, 992186988, 991541800, 990871679, 990176702, 989456943, 988712481, 987943392, 987149754,
  986331643, 985489138, 984622317, 983731258, 982816040, 981876741, 980913440, 979926217, 978915151, 977880321,
  976821808, 975739691, 974634050, 973504965, 972352518, 971176788, 969977857, 968755804, 967510712, 966242661,
  964951733, 963638009, 962301570, 960942497, 959560873, 958156780, 956730298, 955281510, 953810498, 952317343,
  950802129, 949264936, 947705847, 946124944, 944522310, 942898026, 941252175, 939584839, 937896100, 936186041,
  934454744, 932702291, 930928764, 929134246, 927318819, 925482565, 923625566, 921747905, 919849663, 917930923,
  915991767, 914032276, 912052532, 910052618, 908032616, 905992606, 903932670, 901852891, 899753350, 897634128,
  895495306, 893336967, 891159190, 888962057, 886745718, 884510319, 882256007, 879982928, 877691227, 875381045,
  873052527, 870705812, 868341040, 865958351, 863557883, 861139771, 858704153, 856251161, 853780931, 851293595,
  848789284, 846268129, 843730259, 841175803, 838604889, 836017644, 833414192, 830794658, 828159167, 825507840,
  822840801, 820158169, 817460065, 814746607, 812017914, 809274103, 806515290, 803741591, 800953119, 798149990,
  795332315, 792500206, 789653775, 786793131, 783918385, 781029643, 778127015, 775210607, 772280524, 769336872,
  766379756, 763409279, 760425544, 757428652, 754418706, 751395804, 748360048, 745311536, 742250366, 739176635,
  736090440, 732991877, 729881042, 726758027, 723622928, 720475837, 717316846, 714146047, 710963531, 707769388,
  704563707, 701346577, 698118086, 694878322, 691627371, 688365319, 685092252, 681808254, 678513409, 675207802,
  671891514, 668564628, 665227226, 661879388, 658521194, 655152724, 651774058, 648385274, 644986449, 641577661,
  638158986, 634730500, 631292280, 627844399, 624386933, 620919954, 617443536, 613957752, 610462674, 606958373,
  603444920, 599922385, 596390839, 592850351, 589300989, 585742821, 582175917, 578600341, 575016163, 571423447,
  567822259, 564212664, 560594728, 556968513, 553334085, 549691506, 546040838, 542382145, 538715487, 535040926,
  531358524, 527668339, 523970432, 520264863, 516551690, 512830971, 509102766, 505367131, 501624124, 497873801,
  494116219, 490351433, 486579499, 482807565, 479035631, 475263697, 471491763, 467719829, 463947895, 460175961,
  456404027, 452632093, 448860159, 445088225, 441316291, 437544357, 433772423, 430000489, 426228555, 422456621,
  418684687, 414912753, 411140819, 407368885, 403596951, 399825017, 396053083, 392281149, 388509215, 384737281,
  380965347, 377193413, 373421479, 369649545, 365877611, 362105677, 358333743, 354561809, 350789875, 347017941,
  343246007, 339474073, 335702139, 331930205, 328158271, 324386337, 320614403, 316842469, 313070535, 309298601,
  305526667, 301754733, 297982799, 294210865, 290438931, 286666997, 282895063, 279123129, 275351195, 271579261,
  267807327, 264035393, 260263459, 256491525, 252719591, 248947657, 245175723, 241403789, 237631855, 233859921,
  230087987, 226316053, 222544119, 218772185, 215000251, 211228317, 207456383, 203684449, 199912515, 196140581,
  192368647, 188596713, 184824779, 181052845, 177280911, 173508977, 169737043, 165965109, 162193175, 158421241,
  154649307, 150877373, 147105439, 143333505, 139561571, 135789637, 132017703, 128245769, 124473835, 120701901,
  116929967, 113158033, 109386099, 105614165, 101842231, 98070297, 94298363, 90526429, 86754495, 82982561,
  79210627, 75438693, 71666759, 67894825, 64122891, 60350957, 56579023, 52807089, 49035155, 45263220,
  41491285, 37719350, 33947415, 30175480, 26403545, 22631610, 18859675, 15087740, 11315805, 7543870,
  3771935, 0]

private def u130 : List Nat :=
[0, 223966176, 447212854, 669740032, 891547707, 1112635876, 1333004536, 1552653683, 1771583315, 1989793428,
  2207284019, 2424055085, 2640106622, 2855438627, 3070051097, 3283944029, 3497117419, 3709571264, 3921305561, 4132320307,
  4342615499, 4552191134, 4761047210, 4969183723, 5176600671, 5383298052, 5589275864, 5794534104, 5999072770, 6202891861,
  6405991375, 6608371310, 6810031666, 7010972441, 7211193634, 7410695245, 7609477274, 7807539720, 8004882584, 8201505866,
  8397409567, 8592593687, 8787058228, 8980803192, 9173828579, 9366134392, 9557720634, 9748587306, 9938734412, 10128161955,
  10316869938, 10504858365, 10692127239, 10878676565, 11064506348, 11249616592, 11434007302, 11617678484, 11800630143, 11982862285,
  12164374915, 12345168041, 12525241668, 12704595804, 12883230455, 13061145629, 13238341332, 13414817572, 13590574357, 13765611694,
  13939929592, 14113528058, 14286407100, 14458566726, 14630006945, 14800727764, 14970729191, 15140011235, 15308573903, 15476417204,
  15643541145, 15809945734, 15975630977, 16140596883, 16304843458, 16468370708, 16631178640, 16793267260, 16954636573, 17115286584,
  17275217297, 17434428716, 17592920844, 17750693684, 17907747238, 18064081506, 18219696488, 18374592183, 18528768589, 18682225703,
  18834963520, 18986982035, 19138281240, 19288861127, 19438721686, 19587862904, 19736284768, 19883987263, 20030970372, 20177234078,
  20322778362, 20467603205, 20611708587, 20755094486, 20897760881, 21039707751, 21180935073, 21321442824, 21461230983, 21600299526,
  21738648432, 21876277678, 22013187242, 22149377103, 22284847240, 22419597632, 22553628259, 22686939102, 22819530142, 22951401361,
  23082552743, 23212984271, 23342695930, 23471687706, 23599959587, 23727511560, 23854343615, 23980455742, 24105847933, 24230520181,
  24354472480, 24477704826, 24600217216, 24722009648, 24843082122, 24963434639, 25083067201, 25201979813, 25320172480, 25437645209,
  25554398009, 25670430890, 25785743863, 25900336942, 26014210142, 26127363478, 26239796969, 26351510633, 26462504491, 26572778565,
  26682332878, 26791167455, 26899282321, 27006677504, 27113353031, 27219308933, 27324545239, 27429061982, 27532859194, 27635936908,
  27738295159, 27839933983, 27940853415, 28041053492, 28140534252, 28239295733, 28337337973, 28434661012, 28531264889, 28627149643,
  28722315314, 28816761943, 28910489569, 29003498232, 29095787971, 29187358826, 29278210836, 29368344039, 29457758473, 29546454175,
  29634431182, 29721689528, 29808229248, 29894050375, 29979152940, 30063536973, 30147202502, 30230149554, 30312378154, 30393888324,
  30474680084, 30554753452, 30634108443, 30712745069, 30790663339, 30867863259, 30944344832, 31020108056, 31095152927, 31169479436,
  31243087570, 31315977311, 31388148636, 31459601517, 31530335921, 31600351810, 31669649138, 31738227855, 31806087903, 31873229217,
  31939651725, 32005355347, 32070339994, 32134605570, 32198151968, 32260979072, 32323086756, 32384474883, 32445143304, 32505091857,
  32564320368, 32622828649, 32680616495, 32737683686, 32794029983, 32849655167, 32904559035, 32958741403, 33012202102, 33064940980,
  33116957900, 33168252746, 33218825413, 33268675810, 33317803861, 33366209504, 33413892690, 33460853384, 33507091564, 33552607220,
  33597400354, 33641470979, 33684819121, 33727444815, 33769348109, 33810529059, 33850987731, 33890724201, 33929738555, 33968030886,
  34005601296, 34042449895, 34078576800, 34113982136, 34148666035, 34182628636, 34215870083, 34248390526, 34280190121, 34311269030,
  34341627417, 34371265453, 34400183313, 34428381174, 34455859218, 34482617634, 34508656625, 34533976394, 34558577145, 34582459084,
  34605622417, 34628067350, 34649794090, 34670802841, 34691093813, 34710667214, 34729523250, 34747662124, 34765084037, 34781789187,
  34797777769, 34813049974, 34827605989, 34841445997, 34854570176, 34866978700, 34878671737, 34889649449, 34899911992, 34909459517,
  34918292169, 34926410087, 34933813402, 34940502237, 34946476705, 34951736910, 34956282948, 34960114904, 34963232851, 34965636853,
  34967326961, 34968303216, 34968565644, 34968114261, 34966949066, 34965070048, 34962477182, 34959170424, 34955149717, 34950414987,
  34944966141, 34938803072, 34931925651, 34924333734, 34916027154, 34907005725, 34897269241, 34886817472, 34875650166, 34863767048,
  34851167818, 34837852150, 34823819692, 34809070065, 34793602860, 34777417639, 34760513935, 34742891247, 34724549042, 34705486750,
  34685703765, 34665199442, 34643973096, 34622024001, 34599351386, 34575954433, 34551832277, 34526984001, 34501408634, 34475105148,
  34448072454, 34420309398, 34391814757, 34362587235, 34332625458, 34301927967, 34270493210, 34238319536, 34205405185, 34171748274,
  34137346787, 34102198554, 34066301231, 34029652264, 33992253775, 33954107932, 33915216783, 33875582215, 33835206160, 33794090514,
  33752237856, 33709649404, 33666326985, 33622272388, 33577487366, 33531973632, 33485732865, 33438766704, 33391076752, 33342664529,
  33293531562, 33243679342, 33193109322, 33141822916, 33089821501, 33037106367, 32983678816, 32929540110, 32874691474, 32819134093,
  32762869064, 32705897495, 32648220455, 32589838974, 32530754042, 32470966610, 32410477588, 32349287847, 32287398163, 32224809327,
  32161522086, 32097537148, 32032855179, 31967476803, 31901403277, 31834636374, 31767176458, 31699023965, 31630179172, 31560642311,
  31490413687, 31419493441, 31347881668, 31275579148, 31202585877, 31128901803, 31054526826, 30979460798, 30903703521, 30827254747,
  30750114310, 30672281859, 30593756990, 30514539248, 30434628260, 30354023460, 30272724226, 30190730024, 30108040116, 30024654148,
  29940571408, 29855790973, 29770311858, 29684133013, 29597253324, 29509671770, 29421387101, 29332397998, 29242703070, 29152300854,
  29061189984, 28969368843, 28876835737, 28783588889, 28689626705, 28594947377, 28499548609, 28403428435, 28306584700, 28209014980,
  28110717068, 28011688313, 27911926355, 27811428281, 27710191362, 27608212671, 27505489141, 27402017608, 27297794744, 27192817052,
  27087080916, 26980582565, 26873318071, 26765283351, 26656474107, 26546886041, 26436514464, 26325354478, 26213400965, 26100648570,
  25987091686, 25872724444, 25757540684, 25641533944, 25524697433, 25407024093, 25288506367, 25169136282, 25048905410, 24927804822,
  24805825037, 24682955967, 24559186844, 24434506169, 24308901526, 24182359507, 24054865562, 23926403795, 23796956719, 23666504892,
  23535026471, 23402496546, 23268885419, 23134798644, 23000244143, 22865208537, 22729672841, 22593644998, 22457122126, 22320194921,
  22182689082, 22044684896, 21906179350, 21767169392, 21627651926, 21487623815, 21347081876, 21206022884, 21064437663, 20922328801,
  20779692929, 20636526631, 20492826439, 20348588833, 20203804052, 20058474668, 19912596999, 19766167321, 19619181824, 19471630187,
  19323514969, 19174832206, 19025577842, 18875747770, 18725337813, 18574343729, 18422761201, 18270578915, 18117799345, 17964417952,
  17810430117, 17655831140, 17500616240, 17344868323, 17188655767, 17031797234, 16874302336, 16716150794, 16557337107, 16397871063,
  16237731574, 16076912847, 15915503998, 15753403835, 15590606177, 15427104748, 15262893110, 15097964708, 14932312864, 14765947876,
  14598845582, 14430998860, 14262400394, 14093060739, 13922954214, 13752073030, 13580427895, 13407991871, 13234814151, 13060847875,
  12886064789, 12710455887, 12534011891, 12356723305, 12178601239, 11999614782, 11819753652, 11639007309, 11457364872, 11274837653,
  11091391637, 10907014969, 10721695460, 10535454852, 10348263995, 10160057506, 9970875933, 9780692804, 9589471004, 9397236392,
  9203928808, 9009583676, 8814126601, 8617578783, 8419911431, 8221103723, 8021139748, 7819995233, 7617644701, 7414069254,
  7209245258, 7003148214, 6795754397, 6587031496, 6376975475, 6165531003, 5952666251, 5738347660, 5522539497, 5305203568,
  5086300092, 4865785514, 4643614409, 4419737438, 4194113155, 3966669696, 3737345262, 3506072826, 3272778865, 3037382690,
  2799795875, 2559919860, 2317649083, 2072852451, 1825388998, 1575096622, 1321785737, 1065233822, 805169217, 541260143,
  273086135, 0]

private def c169_out : List Nat :=
[0, 202418712, 404201448, 605347916, 805857824, 1005730881, 1204966796, 1403565280, 1601526044, 1798848801,
  1995533264, 2191579148, 2386986167, 2581754038, 2775882478, 2969371206, 3162219942, 3354428406, 3545996320, 3736923407,
  3927209392, 4116854000, 4305856958, 4494217994, 4681936838, 4869013220, 5055446873, 5241237529, 5426384923, 5610888792,
  5794748872, 5977964903, 6160536624, 6342463777, 6523746106, 6704383354, 6884375268, 7063721595, 7242422083, 7420476482,
  7597884544, 7774646022, 7950760669, 8126228242, 8301048497, 8475221192, 8648746087, 8821622943, 8993851521, 9165431585,
  9336362900, 9506645231, 9676278346, 9845262012, 10013595999, 10181280077, 10348314018, 10514697595, 10680430580, 10845512749,
  11009943877, 11173723741, 11336852118, 11499328786, 11661153525, 11822326114, 11982846334, 12142713965, 12301928790, 12460490591,
  12618399151, 12775654254, 12932255683, 13088203223, 13243496658, 13398135772, 13552120351, 13705450179, 13858125042, 14010144724,
  14161509011, 14312217687, 14462270536, 14611667343, 14760407892, 14908491965, 15055919345, 15202689814, 15348803153, 15494259143,
  15639057562, 15783198188, 15926680799, 16069505170, 16211671074, 16353178285, 16494026572, 16634215705, 16773745451, 16912615574,
  17050825836, 17188375997, 17325265814, 17461495041, 17597063429, 17731970726, 17866216676, 17999801020, 18132723493, 18264983828,
  18396581751, 18527516985, 18657789247, 18787398248, 18916343693, 19044625280, 19172242699, 19299195634, 19425483780, 19551106849,
  19676064568, 19800356677, 19923982929, 20046943088, 20169236931, 20290864247, 20411824835, 20532118507, 20651745085, 20770704402,
  20888996304, 21006620645, 21123577290, 21239866115, 21355487006, 21470439857, 21584724574, 21698341071, 21811289272, 21923569109,
  22035180524, 22146123468, 22256397901, 22366003791, 22474941114, 22583209855, 22690810006, 22797741567, 22904004545, 23009598955,
  23114524818, 23218782163, 23322371025, 23425291445, 23527543472, 23629127160, 23730042570, 23830289769, 23929868829, 24028779829,
  24127022853, 24224597989, 24321505330, 24417744978, 24513317037, 24608221616, 24702458827, 24796028787, 24888931618, 24981167445,
  25072736397, 25163638608, 25253874214, 25343443354, 25432346172, 25520582813, 25608153427, 25695058165, 25781297181, 25866870631,
  25951778674, 26036021471, 26119599185, 26202511979, 26284760020, 26366343474, 26447262511, 26527517299, 26607108009, 26686034813,
  26764297882, 26841897389, 26918833506, 26995106405, 27070716259, 27145663240, 27219947520, 27293569273, 27366528678, 27438825912,
  27510461153, 27581434574, 27651746348, 27721396645, 27790385634, 27858713480, 27926380349, 27993386405, 28059731807, 28125416711,
  28190441271, 28254805635, 28318509948, 28381554352, 28443938983, 28505663974, 28566729453, 28627135542, 28686882360, 28745970019,
  28804398627, 28862168286, 28919279092, 28975731138, 29031524508, 29086659281, 29141135528, 29194953313, 29248112692, 29300613715,
  29352456422, 29403640845, 29454167008, 29504034926, 29553244605, 29601796042, 29649689223, 29696924125, 29743500715, 29789418949,
  29834678771, 29879280115, 29923222901, 29966507038, 30009132422, 30051098936, 30092406449, 30133054817, 30173043881, 30212373467,
  30251043385, 30289053430, 30326403380, 30363092995, 30399122019, 30434490175, 30469197169, 30503242686, 30536626391, 30569347929,
  30601406921, 30632802965, 30663535635, 30693604480, 30723009022, 30751748756, 30779823147, 30807231631, 30833973613, 30860048463,
  30885455517, 30910194074, 30934263393, 30957662693, 30980391146, 31002447880, 31023831971, 31044542442, 31064578256, 31083938315,
  31102621449, 31120626413, 31137951877, 31154596416, 31170558495, 31185836445, 31200432010, 31214347276, 31227584480, 31240145285,
  31252031334, 31263244225, 31273785561, 31283656923, 31292859873, 31301395952, 31309266654, 31316473480, 31323017910, 31328901402,
  31334125396, 31338691283, 31342600407, 31345854146, 31348453911, 31350400984, 31351696599, 31352342079, 31352338700, 31351687744,
  31350390616, 31348448498, 31345862525, 31342633839, 31338763620, 31334252968, 31329102963, 31323314663, 31316889105, 31309827306,
  31302130291, 31293799065, 31284834581, 31275237769, 31265009571, 31254150906, 31242662735, 31230545935, 31217801264, 31204429522,
  31190431490, 31175808478, 31160560759, 31144689078, 31128194159, 31111076702, 31093337386, 31074976867, 31055995778, 31036394730,
  31016174275, 30995334977, 30973877377, 30951801993, 30929109319, 30905799826, 30881873923, 30857332033, 30832174553, 30806401858,
  30780014297, 30753012155, 30725395732, 30697165302, 30668321113, 30638863388, 30608792323, 30578108089, 30546810829, 30514900619,
  30482377549, 30449241682, 30415493052, 30381131667, 30346157504, 30310571033, 30274373125, 30237563572, 30200142225, 30162108816,
  30123463045, 30084204673, 30044333337, 30003848641, 29962750720, 29921039108, 29878713306, 29835772781, 29792216964, 29748045252,
  29703257005, 29657851647, 29611828464, 29565186703, 29517925573, 29470044349, 29421542159, 29372418090, 29322671297, 29272300781,
  29221305840, 29169685499, 29117438621, 29064564023, 29011060474, 28956926693, 28902161473, 28846763432, 28790731133, 28734063087,
  28676757749, 28618813650, 28560229128, 28501002460, 28441131863, 28380615691, 28319452135, 28257639012, 28195174390, 28132056191,
  28068282132, 28003850094, 27938757615, 27873002458, 27806581959, 27739493593, 27671734682, 27603302438, 27534193997, 27464406367,
  27393936424, 27322780949, 27250936603, 27178399920, 27105167316, 27031235036, 26956599322, 26881256112, 26805201178, 26728430118,
  26650938346, 26572721075, 26493773311, 26414089831, 26333665173, 26252493616, 26170569227, 26087885681, 26004436323, 25920214142,
  25835211731, 25749421248, 25662834372, 25575442247, 25487235442, 25398203804, 25308336402, 25217621405, 25126045926, 25033595827,
  24940255435, 24846007185, 24750831085, 24654703052, 24558185478, 24461338202, 24364188469, 24266641859, 24168696569, 24070346510,
  23971594108, 23872437503, 23772874814, 23672904142, 23572519178, 23471722374, 23370511770, 23268885383, 23166841212, 23064372712,
  22961473252, 22858149876, 22754409710, 22650232142, 22545610314, 22440560774, 22335076629, 22229160419, 22122833834, 22016061098,
  21908835067, 21801158233, 21693038023, 21584462232, 21475428430, 21365934148, 21255976910, 21145554195, 21034668557, 20923317448,
  20811493114, 20699192899, 20586419391, 20473169901, 20359452350, 20245253355, 20130553930, 20015362013, 19899674721, 19783582746,
  19666911785, 19549742121, 19432070740, 19313894585, 19195210559, 19076015520, 18956306283, 18836079619, 18715326349, 18594049057,
  18472244372, 18349908874, 18227039091, 18103631500, 17979676336, 17855176167, 17730127308, 17604526030, 17478368521, 17351644454,
  17224356385, 17096500345, 16968072275, 16839068062, 16709483526, 16579314420, 16448556423, 16317198215, 16185242265, 16052684030,
  15919518887, 15785742130, 15651348972, 15516422314, 15381030529, 15244992272, 15108317150, 14970984879, 14832989952, 14694342150,
  14555020379, 14415018839, 14274426640, 14133142583, 13991160480, 13848474048, 13705076842, 13560962299, 13416123733, 13270571435,
  13124281233, 12977245998, 12829458405, 12680929000, 12531632093, 12381559886, 12230723076, 12079094716, 11926723989, 11773564024,
  11619586556, 11464782567, 11309142768, 11152657651, 10995338313, 10837153829, 10678093905, 10518147987, 10357305179, 10195576778,
  10032928754, 9869349235, 9704826016, 9539380821, 9372984481, 9205571595, 9037182691, 8867791275, 8697360212, 8525915338,
  8353396468, 8179839002, 8005168518, 7829406190, 7652523197, 7474498686, 7295316715, 7114952976, 6933381956, 6750584719,
  6566537590, 6381216026, 6194596257, 6006645922, 5817360932, 5626685899, 5434588933, 5241036410, 5045992524, 4849419003,
  4651275982, 4451519813, 4250104968, 4046981995, 3842109322, 3635414946, 3426836909, 3216308005, 3003754506, 2789095488,
  2572242248, 2353095901, 2131550495, 1907474459, 1680726230, 1451142938, 1218533975, 982675387, 743293366, 500052551,
  252525314, 0]

private def c170_out : List Nat :=
[0, 188120797, 375639136, 562554990, 748868331, 934579133, 1119687371, 1304193021, 1488096060, 1671396465,
  1854094215, 2036189289, 2217681669, 2398571335, 2578858270, 2758542457, 2937623881, 3116102527, 3293978380, 3471251428,
  3647921658, 3823989059, 3999453621, 4174315334, 4348574189, 4522230178, 4695283293, 4867733528, 5039580877, 5210825336,
  5381466900, 5551505566, 5720941330, 5889774191, 6058004148, 6225631199, 6392655344, 6559076584, 6724894919, 6890110351,
  7054722881, 7218732512, 7382139247, 7544943089, 7707144041, 7868742107, 8029737291, 8190129598, 8349919031, 8509105596,
  8667689297, 8825670139, 8983048127, 9139823266, 9295995560, 9451565015, 9606531635, 9760895424, 9914656386, 10067814526,
  10220369847, 10372322352, 10523672044, 10674418925, 10824562996, 10974104259, 11123042714, 11271378360, 11419111197, 11566241222,
  11712768433, 11858692825, 12004014393, 12148733131, 12292849032, 12436362087, 12579272286, 12721579617, 12863284067, 13004385622,
  13144884265, 13284779977, 13424072739, 13562762529, 13700849322, 13838333092, 13975213810, 14111491445, 14247165964, 14382237330,
  14516705505, 14650570446, 14783832108, 14916490444, 15048545402, 15179996927, 15310844961, 15441089441, 15570730301, 15699767471,
  15828200876, 15956030437, 16083256070, 16209877686, 16335895191, 16461308485, 16586117463, 16710322013, 16833922017, 16956917350,
  17079307880, 17201093468, 17322273965, 17442849216, 17562819053, 17682183321, 17800941872, 17919094570, 18036641291, 18153581920,
  18269916350, 18385644482, 18500766226, 18615281501, 18729190231, 18842492350, 18955187799, 19067276527, 19178758489, 19289633647,
  19399901971, 19509563438, 19618618030, 19727065737, 19834906554, 19942140483, 20048767532, 20154787715, 20260201050, 20365007563,
  20469207286, 20572800255, 20675786513, 20778166106, 20879939085, 20981105507, 21081665433, 21181618929, 21280966063, 21379706909,
  21477841545, 21575370052, 21672292515, 21768609023, 21864319669, 21959424547, 22053923757, 22147817402, 22241105586, 22333788417,
  22425866005, 22517338466, 22608205915, 22698468470, 22788126250, 22877179377, 22965627975, 23053472170, 23140712088, 23227347859,
  23313379612, 23398807478, 23483631590, 23567852081, 23651469085, 23734482736, 23816893170, 23898700522, 23979904928, 24060506525,
  24140505448, 24219901832, 24298695813, 24376887526, 24454477106, 24531464686, 24607850399, 24683634377, 24758816751, 24833397651,
  24907377204, 24980755537, 25053532775, 25125709041, 25197284456, 25268259141, 25338633222, 25408406821, 25477580057, 25546153047,
  25614125903, 25681498734, 25748271646, 25814444740, 25880018117, 25944991874, 26009366102, 26073140888, 26136316314, 26198892458,
  26260869391, 26322247181, 26383025889, 26443205571, 26502786277, 26561768051, 26620150930, 26677934947, 26735120126, 26791706486,
  26847694040, 26903082794, 26957872747, 27012063890, 27065656206, 27118649669, 27171044245, 27222839893, 27274036561, 27324634189,
  27374632706, 27424032033, 27472832081, 27521032749, 27568633927, 27615635495, 27662037321, 27707839261, 27753041160, 27797642850,
  27841644151, 27885044869, 27927844797, 27970043715, 28011641389, 28052637569, 28093031991, 28132824375, 28172014425, 28210601829,
  28248586258, 28285967364, 28322744782, 28358918127, 28394486995, 28429450962, 28463809583, 28497562391, 28530708897, 28563248589,
  28595180928, 28626505351, 28657221269, 28687328063, 28716825087, 28745711664, 28773987085, 28801650608, 28828701455, 28855138811,
  28880961822, 28906169593, 28930761184, 28954735609, 28978091830, 29000828757, 29022945241, 29044440069, 29065311960, 29085559558,
  29105181420, 29124176011, 29142541685, 29160276666, 29177382382, 29193860243, 29209712004, 29224939568, 29239544272, 29253527435,
  29266890332, 29279634245, 29291760437, 29303270154, 29314164621, 29324445021, 29334112544, 29343168360, 29351613622, 29359449464,
  29366676975, 29373297198, 29379311211, 29384720129, 29389524939, 29393726580, 29397326085, 29400324439, 29402722637, 29404521795,
  29405722813, 29406326542, 29406333844, 29405745620, 29404562693, 29402785867, 29400415926, 29397453637, 29393899745, 29389755008,
  29385020163, 29379695897, 29373782879, 29367281787, 29360193281, 29352518063, 29344256753, 29335409854, 29325977914, 29315961460,
  29305361550, 29294178210, 29282411939, 29270063215, 29257132494, 29243620212, 29229526785, 29214852606, 29199598048, 29183763427,
  29167349073, 29150355293, 29132782374, 29114630579, 29095900150, 29076591270, 29056704136, 29036238921, 29015195776, 28993574829,
  28971376146, 28948599808, 28925245872, 28901314371, 28876805312, 28851718680, 28826054434, 28799812507, 28772992767, 28745595096,
  28717619351, 28689065363, 28659932935, 28630221844, 28599932356, 28569065137, 28537619782, 28505595946, 28472993167, 28439810952,
  28406048868, 28371706363, 28336782852, 28301278278, 28265191990, 28228523303, 28191271500, 28153435830, 28115015508, 28076009714,
  28036417693, 27996238554, 27955471367, 27914115166, 27872169052, 27829631981, 27786502868, 27742780698, 27698464303, 27653552812,
  27608045083, 27561939815, 27515235660, 27467931225, 27420025068, 27371515822, 27322401945, 27272681845, 27222353875, 27171416336,
  27119867604, 27067705864, 27014929243, 26961535807, 26907523761, 26852891148, 26797635640, 26741755159, 26685247484, 26628110189,
  26570341015, 26511937360, 26452896847, 26393216676, 26332894186, 26271926564, 26210310890, 26148044167, 26085123274, 26021544956,
  25957305868, 25892402545, 25826831397, 25760588716, 25693670625, 25626073247, 25557792400, 25488823741, 25419162754, 25348804738,
  25277744795, 25205977823, 25133498491, 25060301232, 24986380222, 24911729426, 24836342421, 24760212457, 24683332428, 24605694838,
  24527291757, 24448114781, 24368154974, 24287402828, 24205848118, 24123479846, 24040286121, 23956254001, 23871369302, 23785616313,
  23698977443, 23611432688, 23522957977, 23434095465, 23344843412, 23255261657, 23165377446, 23075096358, 22984416589, 22893332052,
  22801845171, 22709954087, 22617656919, 22524951768, 22431832326, 22338301044, 22244355961, 22149995096, 22055216447, 21960013468,
  21864379530, 21768321675, 21671847030, 21574934984, 21477578678, 21379794659, 21281576036, 21182925348, 21083864284, 20984357069,
  20884396559, 20783985246, 20683130557, 20581820287, 20480052006, 20377823246, 20275131529, 20171974335, 20068354219, 19964268631,
  19859709818, 19754675124, 19649167137, 19543183168, 19436731138, 19329797664, 19222363760, 19114437364, 19006015593, 18897189140,
  18787783701, 18677879559, 18567473699, 18456563066, 18345144561, 18233215043, 18120771327, 18007810184, 17894322435, 17780310665,
  17665771502, 17550701525, 17435097263, 17318955194, 17202265551, 17085030904, 16967247567, 16848911811, 16730019823, 16610561278,
  16490538731, 16369948213, 16248785664, 16127046972, 16004727958, 15881824373, 15758331897, 15634239211, 15509548783, 15384256070,
  15258356448, 15131845212, 15004717575, 14877056438, 14748930174, 14620157438, 14490747838, 14360681088, 14229951682, 14098569402,
  13966513152, 13833777133, 13700450455, 13566431919, 13431715337, 13296294426, 13160162741, 13023313719, 12885740675, 12747453898,
  12608429218, 12468659504, 12328137432, 12186873548, 12044842163, 11902035477, 11758464189, 11614101350, 11468996144, 11323101701,
  11176389754, 11028851286, 10880477008, 10731257412, 10581203595, 10430284633, 10278490231, 10125809834, 9972232548, 9817769668,
  9662387166, 9506073169, 9348815471, 9190635797, 9031504978, 8871357613, 8710234230, 8548108336, 8384942794, 8220763441,
  8055510093, 7889218149, 7721813187, 7553316381, 7383698910, 7212939920, 7041023470, 6867925252, 6693619753, 6518088037,
  6341306429, 6163250387, 5983896139, 5803211325, 5621191856, 5437782345, 5252950901, 5066663899, 4878885535, 4689577535,
  4498700035, 4306209387, 4112060063, 3916202612, 3718595461, 3519166606, 3317854091, 3114590708, 2909302731, 2701909234,
  2492321516, 2280440690, 2066160805, 1849350290, 1629867582, 1407549811, 1182206369, 953613303, 721496803, 485521509,
  245259793, 0]

private def c171_out : List Nat :=
[0, 186816943, 373035894, 558656837, 743679758, 928104643, 1111931478, 1295160252, 1477790953, 1659823571,
  1841258095, 2022094517, 2202332829, 2381973023, 2561015093, 2739459034, 2917304840, 3094552507, 3271202031, 3447253410,
  3622706641, 3797561724, 3971818657, 4145477441, 4318538076, 4491000564, 4662864907, 4834131108, 5004799170, 5174869096,
  5344340892, 5513214562, 5681490112, 5849167548, 6016246877, 6182728106, 6348611242, 6513896293, 6678583268, 6842672175,
  7006163023, 7169055821, 7331350579, 7493047306, 7654146012, 7814646706, 7974549399, 8133854101, 8292560822, 8450669572,
  8608180361, 8765093199, 8921408095, 9077125059, 9232244100, 9386765228, 9540688451, 9694013777, 9846741214, 9998870769,
  10150402450, 10301336262, 10451672211, 10601410302, 10750550539, 10899092926, 11047037464, 11194384155, 11341133000, 11487283997,
  11632837145, 11777792441, 11922149881, 12065909458, 12209071166, 12351634995, 12493600936, 12634968976, 12775739101, 12915911296,
  13055485543, 13194461822, 13332840112, 13470620388, 13607802624, 13744386790, 13880372856, 14015760786, 14150550544, 14284742090,
  14418335380, 14551330369, 14683727006, 14815525238, 14946725009, 15077326258, 15207328920, 15336732926, 15465538203, 15593744673,
  15721352253, 15848360856, 15974770388, 16100580752, 16225791843, 16350403551, 16474415758, 16597828342, 16720641171, 16842854107,
  16964467003, 17085479704, 17205892045, 17325703871, 17444915034, 17563525400, 17681534844, 17798943250, 17915750512, 18031956530,
  18147561213, 18262564478, 18376966248, 18490766456, 18603965040, 18716561947, 18828557129, 18939950547, 19050742167, 19160931963,
  19270519914, 19379506006, 19487890231, 19595672587, 19702853078, 19809431713, 19915408506, 20020783478, 20125556656, 20229728072,
  20333297763, 20436265769, 20538632137, 20640396918, 20741560167, 20842121942, 20942082308, 21041441331, 21140199082, 21238355636,
  21335911072, 21432865471, 21529218919, 21624971504, 21720123318, 21814674456, 21908625015, 22001975095, 22094724799, 22186874234,
  22278423508, 22369372730, 22459722011, 22549471465, 22638621208, 22727171356, 22815122029, 22902473346, 22989225428, 23075378398,
  23160932378, 23245887493, 23330243868, 23414001629, 23497160901, 23579721811, 23661684485, 23743049050, 23823815632, 23903984357,
  23983555351, 24062528739, 24140904646, 24218683196, 24295864512, 24372448717, 24448435931, 24523826274, 24598619864, 24672816817,
  24746417248, 24819421271, 24891828996, 24963640534, 25034856001, 25105475509, 25175499167, 25244927081, 25313759353, 25381996082,
  25449637363, 25516683288, 25583133947, 25648989427, 25714249809, 25778915169, 25842985580, 25906461109, 25969341817, 26031627761,
  26093318993, 26154415559, 26214917498, 26274824845, 26334137627, 26392855866, 26450979577, 26508508769, 26565443445, 26621783602,
  26677529229, 26732680307, 26787236809, 26841198700, 26894565937, 26947338468, 26999516233, 27051099162, 27102087176, 27152480186,
  27202278094, 27251480791, 27300088158, 27348100065, 27395516373, 27442336928, 27488561567, 27534190114, 27579222380, 27623658164,
  27667497251, 27710739413, 27753384407, 27795431977, 27836881851, 27877733742, 27917987347, 27957642347, 27996698405, 28035155168,
  28073012263, 28110269300, 28146925869, 28182981539, 28218435860, 28253288360, 28287538544, 28321185895, 28354229870, 28386669901,
  28418505394, 28449735727, 28480360250, 28510378283, 28539789113, 28568591996, 28596786152, 28624370764, 28651344976, 28677707892,
  28703458571, 28728596026, 28753119221, 28777027066, 28800318414, 28822992054, 28845046708, 28866481023, 28887293561, 28907482792,
  28927047078, 28945984650, 28964296916, 28981985264, 28999051065, 29015496031, 29031322024, 29046530344, 29061122270, 29075099041,
  29088461901, 29101212076, 29113350774, 29124879186, 29135798457, 29146109742, 29155814176, 29164912876, 29173406942, 29181297428,
  29188585343, 29195271732, 29201357676, 29206844128, 29211731995, 29216022277, 29219715927, 29222813908, 29225317303, 29227226980,
  29228543760, 29229268475, 29229401993, 29228945108, 29227898594, 29226263207, 29224039682, 29221228737, 29217831100, 29213847480,
  29209278537, 29204124910, 29198387251, 29192066191, 29185162406, 29177676487, 29169608912, 29160960203, 29151730861, 29141921915,
  29131533369, 29120565696, 29109019348, 29096894758, 29084192337, 29070912476, 29057055545, 29042621893, 29027611812, 29012025609,
  28995863569, 28979125956, 28961813011, 28943924953, 28925461943, 28906424157, 28886811747, 28866624843, 28845863551, 28824527918,
  28802618004, 28780133845, 28757075455, 28733442823, 28709235913, 28684454665, 28659098993, 28633168747, 28606663792, 28579583966,
  28551929082, 28523698926, 28494893257, 28465512322, 28435556764, 28405026163, 28373920158, 28342238270, 28309979992, 28277144877,
  28243732357, 28209741833, 28175173232, 28140025887, 28104299101, 28067992144, 28031104252, 27993634628, 27955582439, 27916946918,
  27877727161, 27837922228, 27797531142, 27756552992, 27714986722, 27672831239, 27630085516, 27586748376, 27542818937, 27498296047,
  27453178395, 27407464626, 27361153339, 27314243084, 27266732486, 27218619996, 27169904014, 27120582889, 27070654914, 27020118459,
  26968971705, 26917212773, 26864839724, 26811850759, 26758243916, 26704016865, 26649167524, 26593693671, 26537592877, 26480862880,
  26423501079, 26365505095, 26306872128, 26247599517, 26187684450, 26127124009, 26065915198, 26004054899, 25941539861, 25878366742,
  25814532081, 25750032294, 25684863679, 25619022366, 25552504484, 25485305861, 25417422162, 25348848881, 25279581330, 25209614623,
  25138943671, 25067563158, 24995467535, 24922650994, 24849107518, 24774830706, 24699813830, 24624049810, 24547531176, 24470250027,
  24392197991, 24313366165, 24233745081, 24153324555, 24072093635, 23990040481, 23907152208, 23823414695, 23738812304, 23653327527,
  23566940457, 23479627142, 23391927758, 23303840573, 23215363847, 23126557419, 23037448535, 22947942773, 22858038331, 22767729121,
  22677017567, 22585901810, 22494379969, 22402450145, 22310106029, 22217350073, 22124180317, 22030594778, 21936591455, 21842163803,
  21747305191, 21652022663, 21556323345, 21460186625, 21363605646, 21266596954, 21169153658, 21071278296, 20972992559, 20874260671,
  20775075488, 20675439502, 20575360140, 20474825197, 20373832243, 20272378810, 20170462420, 20068080553, 19965235763, 19861925502,
  19758142016, 19653882649, 19549149989, 19443941347, 19338264644, 19232106497, 19125447920, 19018296851, 18910650407, 18802599280,
  18693969167, 18584840352, 18475209819, 18365074512, 18254431334, 18143277143, 18031608754, 17919422938, 17806710516, 17693474073,
  17579710236, 17465415586, 17350586651, 17235219908, 17119305592, 17002846271, 16885838260, 16768277830, 16650161169, 16531477950,
  16412230729, 16292415538, 16172028316, 16051064951, 15929521263, 15807393005, 15684675856, 15561358496, 15437443395, 15312926008,
  15187801713, 15062065804, 14935713494, 14808827684, 14681476747, 14553479338, 14424845065, 14295553642, 14165599563, 14034992609,
  13903711686, 13771750994, 13639199643, 13505956434, 13372015179, 13237369595, 13102013237, 12965939542, 12829141824, 12691630374,
  12553381020, 12414386633, 12274639888, 12134151331, 11992895273, 11850863914, 11708067952, 11564480440, 11420150561, 11275031444,
  11129094824, 10982331683, 10834732732, 10686288463, 10537009973, 10386866337, 10235847261, 10083942191, 9931140231, 9777452678,
  9622845502, 9467306831, 9310824460, 9153420113, 8995064621, 8835692583, 8675344527, 8513993960, 8351603745, 8188199719,
  8023721697, 7858205079, 7691575444, 7523853964, 7355011820, 7185028157, 7013887034, 6841564143, 6668033971, 6493277582,
  6317271301, 6139990585, 5961411664, 5781502177, 5600258035, 5417623850, 5233567732, 5048056057, 4861053019, 4672520346,
  4482418173, 4290702852, 4097328855, 3902246730, 3705414905, 3506761377, 3306224188, 3103736132, 2899223481, 2692605311,
  2483792920, 2272687421, 2059182863, 1843147675, 1624440294, 1402897850, 1178329735, 950511995, 719170822, 483970855,
  244484466, 0]

private def c172_m0 : List Nat :=
[0, 184832590, 369073097, 552721530, 735777899, 918242216, 1100114491, 1281394737, 1462082966, 1642179192,
  1821683429, 2000595691, 2178915994, 2356644354, 2533780787, 2710325310, 2886277940, 3061638696, 3236407596, 3410584659,
  3584169905, 3757163354, 3929565026, 4101374943, 4272593126, 4443219597, 4613254379, 4782697495, 4951548967, 5119808819,
  5287477075, 5454553759, 5621038896, 5786932510, 5952234626, 6116945269, 6281064464, 6444592237, 6607528612, 6769873615,
  6931627272, 7092789608, 7253360648, 7413340417, 7572728940, 7731526242, 7889732348, 8047347282, 8204371068, 8360803730,
  8516645292, 8671895776, 8826555204, 8980623599, 9134100981, 9286987372, 9439282791, 9590987257, 9742100789, 9892623405,
  10042555121, 10191895953, 10340645916, 10488805023, 10636373286, 10783350717, 10929737326, 11075533121, 11220738109, 11365352296,
  11509375686, 11652808281, 11795650083, 11937901089, 12079561297, 12220630702, 12361109297, 12500997072, 12640294016, 12779000114,
  12917115351, 13054639707, 13191573161, 13327915688, 13463667261, 13598827850, 13733397421, 13867375937, 14000763358, 14133559640,
  14265764735, 14397378592, 14528401155, 14658832365, 14788672157, 14917920462, 15046577206, 15174642311, 15302115693, 15428997261,
  15555286921, 15680984570, 15806090101, 15930603399, 16054524341, 16177852798, 16300588632, 16422731697, 16544281836, 16665238903,
  16785602758, 16905373272, 17024550324, 17143133802, 17261123606, 17378519644, 17495321832, 17611530092, 17727144355, 17842164557,
  17956590644, 18070422567, 18183660283, 18296303758, 18408352963, 18519807875, 18630668478, 18740934762, 18850606722, 18959684360,
  19068167683, 19176056703, 19283351437, 19390051908, 19496158144, 19601670178, 19706588050, 19810911802, 19914641482, 20017777142,
  20120318839, 20222266633, 20323620589, 20424380774, 20524547261, 20624120125, 20723099444, 20821485301, 20919277781, 21016476973,
  21113082968, 21209095860, 21304515746, 21399342727, 21493576905, 21587218383, 21680267269, 21772723673, 21864587706, 21955859481,
  22046539112, 22136626715, 22226122407, 22315026306, 22403338533, 22491059209, 22578188456, 22664726396, 22750673153, 22836028852,
  22920793616, 23004967571, 23088550842, 23171543553, 23253945830, 23335757797, 23416979579, 23497611300, 23577653083, 23657105051,
  23735967326, 23814240029, 23891923279, 23969017195, 24045521894, 24121437492, 24196764102, 24271501837, 24345650807, 24419211120,
  24492182882, 24564566199, 24636361181, 24707567934, 24778186561, 24848217163, 24917659835, 24986514671, 25054781759, 25122461184,
  25189553030, 25256057375, 25321974295, 25387303859, 25452046131, 25516201172, 25579769035, 25642749770, 25705143420, 25766950024,
  25828169613, 25888802213, 25948847844, 26008306520, 26067178247, 26125463025, 26183160849, 26240271708, 26296795581, 26352732441,
  26408082252, 26462844971, 26517020546, 26570608916, 26623610011, 26676023753, 26727850053, 26779088814, 26829739928, 26879803277,
  26929278733, 26978166157, 27026465400, 27074176300, 27121298684, 27167832367, 27213777151, 27259132825, 27303899166, 27348075936,
  27391662884, 27434659745, 27477066237, 27518882065, 27560106916, 27600740463, 27640782361, 27680232247, 27719089740, 27757354442,
  27795025934, 27832103777, 27868587513, 27904476662, 27939770721, 27974469165, 28008571443, 28042076981, 28074985177, 28107295403,
  28139007002, 28170119286, 28200631537, 28230543005, 28259852903, 28288560410, 28316664665, 28344164766, 28371059768, 28397348681,
  28423030465, 28448104026, 28472568215, 28496421819, 28519663559, 28542292082, 28564305950, 28585703634, 28606483498, 28626643778,
  28646185840, 28665111035, 28683420694, 28701116131, 28718199000, 28734671105, 28750533689, 28765787977, 28780435153, 28794476408,
  28807912914, 28820745826, 28832976282, 28844605375, 28855634208, 28866063864, 28875895410, 28885129894, 28893768320, 28901811649,
  28909260875, 28916117030, 28922381018, 28928053699, 28933136025, 28937628901, 28941533242, 28944850084, 28947580249, 28949724512,
  28951283658, 28952258512, 28952649822, 28952458318, 28951684711, 28950329694, 28948393940, 28945878135, 28942782945, 28939108987,
  28934856860, 28930027173, 28924620516, 28918637523, 28912078746, 28904944622, 28897235634, 28888952243, 28880095437, 28870665182,
  28860661914, 28850086047, 28838937975, 28827218072, 28814926692, 28802064168, 28788630812, 28774626882, 28760052648, 28744908359,
  28729194244, 28712910509, 28696057339, 28678634862, 28660643218, 28642082527, 28622952885, 28603254367, 28582986986, 28562150770,
  28540745724, 28518771829, 28496229043, 28473117300, 28449436509, 28425186554, 28400367255, 28374978447, 28349019939, 28322491515,
  28295392933, 28267723923, 28239484701, 28210675877, 28181297004, 28151347694, 28120827443, 28089735718, 28058072045, 28025835831,
  27993026453, 27959643809, 27925687210, 27891155934, 27856049227, 27820366302, 27784106339, 27747268484, 27709851946, 27671855800,
  27633279084, 27594120800, 27554380016, 27514055656, 27473146605, 27431651818, 27389570097, 27346900540, 27303641975, 27259793074,
  27215352463, 27170318724, 27124690390, 27078466068, 27031644193, 26984223150, 26936201271, 26887576834, 26838348195, 26788513519,
  26738070914, 26687018428, 26635354246, 26583076395, 26530182533, 26476670566, 26422538260, 26367783177, 26312403043, 26256395248,
  26199757403, 26142486701, 26084580472, 26026035896, 25966850048, 25907019926, 25846542406, 25785414232, 25723632058, 25661192420,
  25598091730, 25534326284, 25469892211, 25404785639, 25339002397, 25272538151, 25205388398, 25137548453, 25069013435, 24999778260,
  24929837621, 24859185975, 24787817525, 24715726266, 24642905809, 24569349443, 24495050103, 24420000338, 24344192270, 24267617550,
  24190267303, 24112132091, 24033201764, 23953465409, 23872911229, 23791526388, 23709296822, 23626206958, 23542239362, 23457374216,
  23371587680, 23285416779, 23198859809, 23111915038, 23024580726, 22936916712, 22848950241, 22760586893, 22671824865, 22582658068,
  22493088928, 22403115585, 22312736158, 22221948748, 22130747046, 22039133504, 21947106162, 21854663037, 21761802128, 21668516890,
  21574800692, 21480660578, 21386103674, 21291109368, 21195670802, 21099804524, 21003503641, 20906770693, 20809627370, 20712037896,
  20613995127, 20515501554, 20416564606, 20317172077, 20217321537, 20117010517, 20016236541, 19914997088, 19813294712, 19711126865,
  19608485793, 19505368840, 19401778594, 19297712366, 19193178077, 19088162344, 18982646181, 18876637526, 18770133496, 18663224783,
  18555737084, 18447750682, 18339262563, 18230269670, 18120768906, 18010757129, 17900231154, 17789187752, 17677617744, 17565523714,
  17452902291, 17339750055, 17226063534, 17111839205, 16997067303, 16881750396, 16765884799, 16649466783, 16532492536, 16414951731,
  16296846924, 16178174146, 16058929338, 15939108387, 15818707113, 15697721269, 15576146534, 15453971588, 15331198900, 15207823927,
  15083842046, 14959248550, 14834038654, 14708295258, 14582086735, 14455231740, 14327739880, 14199590871, 14070779206, 13941314666,
  13811176157, 13680357879, 13548948942, 13416848147, 13284049306, 13150546136, 13016332192, 12881400911, 12745745607, 12609376571,
  12472269631, 12334417658, 12195813327, 12056467184, 11916353539, 11775464594, 11633811046, 11491365948, 11348178483, 11204201780,
  11059407574, 10913786847, 10767330310, 10620028455, 10471892379, 10322891157, 10173014495, 10022251839, 9870592293, 9718047154,
  9564582392, 9410186135, 9254846178, 9098584245, 8941371167, 8783141543, 8623935901, 8463727747, 8302479946, 8140218334,
  7976882726, 7812508522, 7647021300, 7480442234, 7312742503, 7143901254, 6973902545, 6802722068, 6630334310, 6456720335,
  6281856468, 6105718166, 5928281659, 5749514586, 5569412858, 5387921087, 5205007383, 5020638122, 4834777498, 4647387239,
  4458427480, 4267854573, 4075622990, 3881683279, 3685993868, 3488482754, 3289087979, 3087742337, 2884372100, 2678896344,
  2471226366, 2261263281, 2048901137, 1834008363, 1616443396, 1396043366, 1172617665, 945942339, 715743580, 481686027,
  243342052, 0]

private def c172_out : List Nat :=
[0, 184824545, 369057031, 552697468, 735745866, 918202237, 1100066591, 1281338941, 1462019300, 1642107682,
  1821604101, 2000508571, 2178821108, 2356541728, 2533670447, 2710207282, 2886152251, 3061505373, 3236266666, 3410436149,
  3584013842, 3756999765, 3929393939, 4101196385, 4272407125, 4443026181, 4613053575, 4782489331, 4951333472, 5119586021,
  5287247002, 5454316440, 5620794359, 5786680784, 5951975739, 6116679250, 6280791342, 6444312041, 6607241372, 6769579360,
  6931326031, 7092481410, 7253045523, 7413018395, 7572400051, 7731190516, 7889389815, 8046997972, 8204015011, 8360440956,
  8516275831, 8671519659, 8826172462, 8980234262, 9133705080, 9286584937, 9438873853, 9590571848, 9741678940, 9892195147,
  10042120485, 10191454970, 10340198617, 10488351440, 10635913451, 10782884661, 10929265080, 11075054717, 11220253580, 11364861674,
  11508879002, 11652305568, 11795141372, 11937386413, 12079040688, 12220104192, 12360576918, 12500458857, 12639749997, 12778450325,
  12916559824, 13054078475, 13191006257, 13327343145, 13463089112, 13598244127, 13732808157, 13866781165, 14000163111, 14132953951,
  14265153638, 14396762120, 14527779342, 14658205243, 14788039760, 14917282823, 15045934359, 15173994290, 15301462531, 15428338992,
  15554623578, 15680316188, 15805416713, 15929925039, 16053841043, 16177164596, 16299895560, 16422033788, 16543579125, 16664531423,
  16784890544, 16904656358, 17023828744, 17142407590, 17260392797, 17377784272, 17494581930, 17610785695, 17726395497, 17841411273,
  17955832968, 18069660533, 18182893926, 18295533112, 18407578062, 18519028754, 18629885171, 18740147304, 18849815147, 18958888702,
  19067367976, 19175252982, 19282543737, 19389240263, 19495342589, 19600850748, 19705764778, 19810084723, 19913810631, 20016942553,
  20119480546, 20221424671, 20322774992, 20423531577, 20523694498, 20623263830, 20722239652, 20820622046, 20918411098, 21015606895,
  21112209530, 21208219096, 21303635691, 21398459415, 21492690370, 21586328660, 21679374391, 21771827675, 21863688622, 21954957345,
  22045633958, 22135718577, 22225211319, 22314112303, 22402421649, 22490139477, 22577265910, 22663801071, 22749745082, 22835098068,
  22919860154, 23004031464, 23087612124, 23170602258, 23253001991, 23334811448, 23416030754, 23496660032, 23576699406, 23656148999,
  23735008932, 23813279326, 23890960300, 23968051974, 24044554464, 24120467886, 24195792354, 24270527980, 24344674873, 24418233142,
  24491202893, 24563584232, 24635377269, 24706582110, 24777198858, 24847227614, 24916668473, 24985521528, 25053786868, 25121464577,
  25188554739, 25255057434, 25320972735, 25386300713, 25451041431, 25515194950, 25578761324, 25641740602, 25704132827, 25765938037,
  25827156264, 25887787535, 25947831869, 26007289279, 26066159772, 26124443348, 26182140001, 26239249720, 26295772485, 26351708268,
  26407057034, 26461818739, 26515993331, 26569580749, 26622580924, 26674993777, 26726819219, 26778057152, 26828707469, 26878770052,
  26928244772, 26977131491, 27025430060, 27073140316, 27120262087, 27166795187, 27212739419, 27258094571, 27302860420, 27347036729,
  27390623246, 27433619705, 27476025825, 27517841311, 27559065850, 27599699115, 27639740760, 27679190423, 27718047723, 27756312261,
  27793983618, 27831061356, 27867545016, 27903434118, 27938728159, 27973426614, 28007528933, 28041034540, 28073942834, 28106253187,
  28137964941, 28169077409, 28199589873, 28229501582, 28258811750, 28287519554, 28315624135, 28343124590, 28370019975, 28396309298,
  28421991520, 28447065547, 28471530230, 28495384356, 28518626646, 28541255746, 28563270219, 28584668535, 28605449059, 28625610025,
  28645152801, 28664078737, 28682389164, 28700085396, 28717169087, 28733642039, 28749505496, 28764760684, 28779408786, 28793450992,
  28806888475, 28819722390, 28831953874, 28843584020, 28854613931, 28865044690, 28874877364, 28884113000, 28892752603, 28900797133,
  28908247585, 28915104989, 28921370250, 28927044228, 28932127875, 28936622095, 28940527803, 28943846035, 28946577613, 28948723312,
  28950283918, 28951260254, 28951653069, 28951463092, 28950691034, 28949337588, 28947403428, 28944889239, 28941795686, 28938123387,
  28933872940, 28929044954, 28923640020, 28917658771, 28911101759, 28903969421, 28896262240, 28887980677, 28879125718, 28869697332,
  28859695952, 28849121994, 28837975851, 28826257897, 28813968486, 28801107951, 28787676603, 28773674700, 28759102513, 28743960290,
  28728248260, 28711966629, 28695115583, 28677695248, 28659705765, 28641147253, 28622019809, 28602323507, 28582058360, 28561224396,
  28539821620, 28517850014, 28495309535, 28472200116, 28448521666, 28424274070, 28399457148, 28374070734, 28348114637, 28321588641,
  28294492504, 28266825957, 28238589214, 28209782886, 28180406526, 28150459745, 28119942040, 28088852877, 28057191782, 28024958163,
  27992151395, 27958771377, 27924817420, 27890288802, 27855184769, 27819504534, 27783247276, 27746412141, 27708998339, 27671004944,
  27632430994, 27593275491, 27553537503, 27513215954, 27472309729, 27430817782, 27388738917, 27346072229, 27302816548, 27258970545,
  27214532847, 27169502035, 27123876642, 27077655275, 27030836369, 26983418309, 26935399427, 26886778001, 26837552386, 26787720748,
  26737281194, 26686231773, 26634570670, 26582295911, 26529405154, 26475896305, 26421767130, 26367015191, 26311638214, 26255633589,
  26198998927, 26141731419, 26083828397, 26025287041, 25966104425, 25906277548, 25845803284, 25784678379, 25722899486, 25660463141,
  25597365756, 25533603628, 25469172885, 25404069654, 25338289764, 25271828882, 25204682505, 25136845947, 25068314328, 24999082564,
  24929145346, 24858497133, 24787132127, 24715044324, 24642227334, 24568674445, 24494378593, 24419332327, 24343527769, 24266956570,
  24189609855, 24111478185, 24032551411, 23952818619, 23872268013, 23790886756, 23708660784, 23625574524, 23541610542, 23456749021,
  23370966120, 23284798854, 23198245518, 23111304382, 23023973705, 22936313325, 22848350489, 22759990776, 22671232383, 22582069221,
  22492503715, 22402534006, 22312158214, 22221374438, 22130176371, 22038566464, 21946542757, 21854103267, 21761245993, 21667964390,
  21574251827, 21480115348, 21385562079, 21290571408, 21195136477, 21099273834, 21002976586, 20906247273, 20809107585, 20711521746,
  20613482612, 20514992674, 20416059361, 20316670467, 20216823562, 20116516177, 20015745835, 19914510017, 19812811276, 19710647064,
  19608009627, 19504896309, 19401309698, 19297247105, 19192716450, 19087704352, 18982191823, 18876186803, 18769686408, 18662781330,
  18555297266, 18447314499, 18338830015, 18229840757, 18120343628, 18010335486, 17899813146, 17788773378, 17677207005, 17565116610,
  17452498822, 17339350220, 17225667334, 17111446640, 16996678373, 16881365101, 16765503139, 16649088758, 16532118146, 16414580976,
  16296479804, 16177810661, 16058569488, 15938752172, 15818354533, 15697372324, 15575801223, 15453629912, 15330860859, 15207489521,
  15083511274, 14958921413, 14833715152, 14707975391, 14581770503, 14454919143, 14327430918, 14199285544, 14070477514, 13941016609,
  13810881735, 13680067092, 13548661790, 13416564630, 13283769424, 13150269888, 13016059579, 12881131932, 12745480263, 12609114861,
  12472011556, 12334163218, 12195562522, 12056220014, 11916110004, 11775224693, 11633574780, 11491133317, 11347949486, 11203976418,
  11059185846, 10913568754, 10767115852, 10619817631, 10471685190, 10322687603, 10172814576, 10022055554, 9870399643, 9717858139,
  9564397012, 9410004390, 9254668068, 9098409770, 8941200327, 8782974338, 8623772331, 8463567812, 8302323646, 8140065668,
  7976733695, 7812363126, 7646879539, 7480304108, 7312608012, 7143770398, 6973775324, 6802598482, 6630214359, 6456604019,
  6281743787, 6105609120, 5928176247, 5749412809, 5569314716, 5387826580, 5204916511, 5020550885, 4834693896, 4647307272,
  4458351148, 4267781876, 4075553928, 3881617852, 3685932076, 3488424597, 3289033457, 3087691449, 2884324847, 2678852725,
  2471186382, 2261226932, 2048868423, 1833979283, 1616417951, 1396021556, 1172599490, 945927799, 715732675, 481678757,
  243338417, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 621 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 491 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103662207 104465790 1000000 tailC_130_1024 491 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 342785447258 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    342785447258 * 803583 ^ 120 ≤ 2 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 621, (runPrimalTours 621 130 1024 120 (gsInitList180 621)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 621) (b := 130) (epsP := 1024) (s_sub_b := 491) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103662207) (bp := 104465790) (p := 803583) (q := 1000000)
    (D := 1000000000) (A := 342785447258) (B := 2) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 621 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 452) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 621 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 451) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 621 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 450) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 621 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 449) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 621 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 449) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 621 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 621 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 621 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 621 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 621 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 621 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 621 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 621 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 184823058 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 621 W14_D_FIN W14_EPS_172 (runCone 621 w14OuterCone c172_out) = 184823058 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 184823058 D24 (2466959 * 2466959) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 621 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 621 621 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 621 621 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 621, (gsSchedUQ24_180 621 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 621 w14OuterStages = (runPrimalTours 621 172 W14_EPS_172 18 (runPrimalTours 621 171 W14_EPS_172 2 (runPrimalTours 621 170 W14_EPS_172 6 (runPrimalTours 621 169 W14_EPS_172 3 (runPrimalTours 621 130 W14_EPS_PRE 120 (gsInitList180 621)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 621 w14OuterStages = (runPrimalTours 621 172 44000 18 (runPrimalTours 621 171 44000 2 (runPrimalTours 621 170 44000 6 (runPrimalTours 621 169 44000 3 (runPrimalTours 621 130 1024 120 (gsInitList180 621)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 621, (runPrimalTours 621 169 44000 3 (runPrimalTours 621 130 1024 120 (gsInitList180 621))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 621, (runPrimalTours 621 170 44000 6 (runPrimalTours 621 169 44000 3 (runPrimalTours 621 130 1024 120 (gsInitList180 621)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 621, (runPrimalTours 621 171 44000 2 (runPrimalTours 621 170 44000 6 (runPrimalTours 621 169 44000 3 (runPrimalTours 621 130 1024 120 (gsInitList180 621))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 621 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 621) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 621) (le_refl 621)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 621) (le_refl 621)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 184823058 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 621 W14_D_FIN W14_EPS_172
            (runCone 621 w14OuterCone (gsSchedUQ24_180 621 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 621 W14_D_FIN W14_EPS_172 (runCone 621 w14OuterCone c172_out) := hmono_n
      _ = 184823058 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((184823058 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2466959 * 2466959 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
