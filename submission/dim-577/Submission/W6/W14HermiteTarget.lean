import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 577` Hermite Multiplier (`gamma = 1679028 / 10000 = 167.902800`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x3 -> 171x3 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `171912263` (`gamma_exact = 167.902707 <= 167.902800`).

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
def W14_GAMMA_NUM : Nat := 1679028
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1454911488, 2904771200, 4349579136, 5789335296, 7224039680, 8653692288, 10078293120, 11497842176, 12912339456,
  14321784960, 15726178688, 17125520640, 18519810816, 19909049216, 21293235840, 22672370688, 24046453760, 25415485056, 26779464576,
  28138392320, 29492268288, 30841092480, 32184864896, 33523585536, 34857254400, 36185871488, 37509436800, 38827950336, 40141412096,
  41449822080, 42753180288, 44051486720, 45344741376, 46632944256, 47916095360, 49194194688, 50467242240, 51735238016, 52998182016,
  54256074240, 55508914688, 56756703360, 57999440256, 59237125376, 60469758720, 61697340288, 62919870080, 64137348096, 65349774336,
  66557148800, 67759471488, 68956742400, 70148961536, 71336128896, 72518244480, 73695308288, 74867320320, 76034280576, 77196189056,
  78353045760, 79504850688, 80651603840, 81793305216, 82929954816, 84061552640, 85188098688, 86309592960, 87426035456, 88537426176,
  89643765120, 90745052288, 91841287680, 92932471296, 94018603136, 95099683200, 96175711488, 97246688000, 98312612736, 99373485696,
  100429306880, 101480076288, 102525793920, 103566459776, 104602073856, 105632636160, 106658146688, 107678605440, 108694012416, 109704367616,
  110709671040, 111709922688, 112705122560, 113695270656, 114680366976, 115660411520, 116635404288, 117605345280, 118570234496, 119530071936,
  120484857600, 121434591488, 122379273600, 123318903936, 124253482496, 125183009280, 126107484288, 127026907520, 127941278976, 128850598656,
  129754866560, 130654082688, 131548247040, 132437359616, 133321420416, 134200429440, 135074386688, 135943292160, 136807145856, 137665947776,
  138519697920, 139368396288, 140212042880, 141050637696, 141884180736, 142712672000, 143536111488, 144354499200, 145167835136, 145976119296,
  146779351680, 147577532288, 148370661120, 149158738176, 149941763456, 150719736960, 151492658688, 152260528640, 153023346816, 153781113216,
  154533827840, 155281490688, 156024101760, 156761661056, 157494168576, 158221624320, 158944028288, 159661380480, 160373680896, 161080929536,
  161783126400, 162480271488, 163172364800, 163859406336, 164541396096, 165218334080, 165890220288, 166557054720, 167218837376, 167875568256,
  168527247360, 169173874688, 169815450240, 170451974016, 171083446016, 171709866240, 172331234688, 172947551360, 173558816256, 174165029376,
  174766190720, 175362300288, 175953358080, 176539364096, 177120318336, 177696220800, 178267071488, 178832870400, 179393617536, 179949312896,
  180499956480, 181045548288, 181586088320, 182121576576, 182652013056, 183177397760, 183697730688, 184213011840, 184723241216, 185228418816,
  185728544640, 186223618688, 186713640960, 187198611456, 187678530176, 188153397120, 188623212288, 189087975680, 189547687296, 190002347136,
  190451955200, 190896511488, 191336016000, 191770468736, 192199869696, 192624218880, 193043516288, 193457761920, 193866955776, 194271097856,
  194670188160, 195064226688, 195453213440, 195837148416, 196216031616, 196589863040, 196958642688, 197322370560, 197681046656, 198034670976,
  198383243520, 198726764288, 199065233280, 199398650496, 199727015936, 200050329600, 200368591488, 200681801600, 200989959936, 201293066496,
  201591121280, 201884124288, 202172075520, 202454974976, 202732822656, 203005618560, 203273362688, 203536055040, 203793695616, 204046284416,
  204293821440, 204536306688, 204773740160, 205006121856, 205233451776, 205455729920, 205672956288, 205885130880, 206092253696, 206294324736,
  206491344000, 206683311488, 206870227200, 207052091136, 207228903296, 207400663680, 207567372288, 207729029120, 207885634176, 208037187456,
  208183688960, 208325138688, 208461536640, 208592882816, 208719177216, 208840419840, 208956610688, 209067749760, 209173837056, 209274872576,
  209370856320, 209461788288, 209547668480, 209628496896, 209704273536, 209774998400, 209840671488, 209901292800, 209956862336, 210007380096,
  210052846080, 210093260288, 210128622720, 210158933376, 210184192256, 210204399360, 210219554688, 210229658240, 210234710016, 210234710016,
  210229658240, 210219554688, 210204399360, 210184192256, 210158933376, 210128622720, 210093260288, 210052846080, 210007380096, 209956862336,
  209901292800, 209840671488, 209774998400, 209704273536, 209628496896, 209547668480, 209461788288, 209370856320, 209274872576, 209173837056,
  209067749760, 208956610688, 208840419840, 208719177216, 208592882816, 208461536640, 208325138688, 208183688960, 208037187456, 207885634176,
  207729029120, 207567372288, 207400663680, 207228903296, 207052091136, 206870227200, 206683311488, 206491344000, 206294324736, 206092253696,
  205885130880, 205672956288, 205455729920, 205233451776, 205006121856, 204773740160, 204536306688, 204293821440, 204046284416, 203793695616,
  203536055040, 203273362688, 203005618560, 202732822656, 202454974976, 202172075520, 201884124288, 201591121280, 201293066496, 200989959936,
  200681801600, 200368591488, 200050329600, 199727015936, 199398650496, 199065233280, 198726764288, 198383243520, 198034670976, 197681046656,
  197322370560, 196958642688, 196589863040, 196216031616, 195837148416, 195453213440, 195064226688, 194670188160, 194271097856, 193866955776,
  193457761920, 193043516288, 192624218880, 192199869696, 191770468736, 191336016000, 190896511488, 190451955200, 190002347136, 189547687296,
  189087975680, 188623212288, 188153397120, 187678530176, 187198611456, 186713640960, 186223618688, 185728544640, 185228418816, 184723241216,
  184213011840, 183697730688, 183177397760, 182652013056, 182121576576, 181586088320, 181045548288, 180499956480, 179949312896, 179393617536,
  178832870400, 178267071488, 177696220800, 177120318336, 176539364096, 175953358080, 175362300288, 174766190720, 174165029376, 173558816256,
  172947551360, 172331234688, 171709866240, 171083446016, 170451974016, 169815450240, 169173874688, 168527247360, 167875568256, 167218837376,
  166557054720, 165890220288, 165218334080, 164541396096, 163859406336, 163172364800, 162480271488, 161783126400, 161080929536, 160373680896,
  159661380480, 158944028288, 158221624320, 157494168576, 156761661056, 156024101760, 155281490688, 154533827840, 153781113216, 153023346816,
  152260528640, 151492658688, 150719736960, 149941763456, 149158738176, 148370661120, 147577532288, 146779351680, 145976119296, 145167835136,
  144354499200, 143536111488, 142712672000, 141884180736, 141050637696, 140212042880, 139368396288, 138519697920, 137665947776, 136807145856,
  135943292160, 135074386688, 134200429440, 133321420416, 132437359616, 131548247040, 130654082688, 129754866560, 128850598656, 127941278976,
  127026907520, 126107484288, 125183009280, 124253482496, 123318903936, 122379273600, 121434591488, 120484857600, 119530071936, 118570234496,
  117605345280, 116635404288, 115660411520, 114680366976, 113695270656, 112705122560, 111709922688, 110709671040, 109704367616, 108694012416,
  107678605440, 106658146688, 105632636160, 104602073856, 103566459776, 102525793920, 101480076288, 100429306880, 99373485696, 98312612736,
  97246688000, 96175711488, 95099683200, 94018603136, 92932471296, 91841287680, 90745052288, 89643765120, 88537426176, 87426035456,
  86309592960, 85188098688, 84061552640, 82929954816, 81793305216, 80651603840, 79504850688, 78353045760, 77196189056, 76034280576,
  74867320320, 73695308288, 72518244480, 71336128896, 70148961536, 68956742400, 67759471488, 66557148800, 65349774336, 64137348096,
  62919870080, 61697340288, 60469758720, 59237125376, 57999440256, 56756703360, 55508914688, 54256074240, 52998182016, 51735238016,
  50467242240, 49194194688, 47916095360, 46632944256, 45344741376, 44051486720, 42753180288, 41449822080, 40141412096, 38827950336,
  37509436800, 36185871488, 34857254400, 33523585536, 32184864896, 30841092480, 29492268288, 28138392320, 26779464576, 25415485056,
  24046453760, 22672370688, 21293235840, 19909049216, 18519810816, 17125520640, 15726178688, 14321784960, 12912339456, 11497842176,
  10078293120, 8653692288, 7224039680, 5789335296, 4349579136, 2904771200, 1454911488, 0]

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
[0, 208204996, 415690421, 622456276, 828502565, 1033829291, 1238436457, 1442324067, 1645492124, 1847940633,
  2049669599, 2250679026, 2450968919, 2650539284, 2849390126, 3047521451, 3244933264, 3441625573, 3637598383, 3832851702,
  4027385536, 4221199893, 4414294779, 4606670202, 4798326170, 4989262690, 5179479771, 5368977420, 5557755645, 5745814454,
  5933153856, 6119773858, 6305674468, 6490855695, 6675317546, 6859060030, 7042083154, 7224386925, 7405971351, 7586836440,
  7766982198, 7946408631, 8125115746, 8303103549, 8480372045, 8656921239, 8832751135, 9007861737, 9182253048, 9355925071,
  9528877808, 9701111259, 9872625424, 10043420302, 10213495891, 10382852188, 10551489188, 10719406886, 10886605274, 11053084344,
  11218844086, 11383884487, 11548205534, 11711807212, 11874689504, 12036852393, 12198295860, 12359019886, 12519024451, 12678309533,
  12836875111, 12994721164, 13151847669, 13308254603, 13463941945, 13618909671, 13773157760, 13926686189, 14079494936, 14231583980,
  14382953300, 14533602875, 14683532685, 14832742711, 14981232934, 15129003336, 15276053901, 15422384612, 15567995454, 15712886413,
  15857057477, 16000508633, 16143239871, 16285251181, 16426542555, 16567113986, 16706965468, 16846096997, 16984508570, 17122200185,
  17259171842, 17395423542, 17530955287, 17665767081, 17799858931, 17933230843, 18065882826, 18197814890, 18329027046, 18459519308,
  18589291691, 18718344210, 18846676884, 18974289731, 19101182772, 19227356029, 19352809525, 19477543285, 19601557334, 19724851700,
  19847426410, 19969281495, 20090416984, 20210832910, 20330529305, 20449506202, 20567763636, 20685301643, 20802120258, 20918219518,
  21033599461, 21148260125, 21262201548, 21375423770, 21487926830, 21599710767, 21710775621, 21821121433, 21930748242, 22039656088,
  22147845010, 22255315048, 22362066241, 22468098627, 22573412244, 22678007129, 22781883319, 22885040848, 22987479751, 23089200061,
  23190201809, 23290485025, 23390049737, 23488895972, 23587023755, 23684433108, 23781124051, 23877096602, 23972350776, 24066886585,
  24160704038, 24253803141, 24346183897, 24437846304, 24528790358, 24619016050, 24708523367, 24797312290, 24885382798, 24972734862,
  25059368449, 25145283521, 25230480032, 25314957932, 25398717163, 25481757660, 25564079351, 25645682156, 25726565986, 25806730745,
  25886176326, 25964902613, 26042909480, 26120196790, 26196764394, 26272612130, 26347739824, 26422147288, 26495834317, 26568800691,
  26641046171, 26712570538, 26783373589, 26853455140, 26922815022, 26991453083, 27059369186, 27126563215, 27193035065, 27258784645,
  27323811879, 27388116705, 27451699074, 27514558951, 27576696314, 27638111153, 27698803470, 27758773278, 27818020603, 27876545480,
  27934347957, 27991428090, 28047785945, 28103421598, 28158335135, 28212526649, 28265996242, 28318744024, 28370770112, 28422074631,
  28472657713, 28522519497, 28571660126, 28620079752, 28667778530, 28714756622, 28761014192, 28806551411, 28851368454, 28895465498,
  28938842725, 28981500324, 29023438498, 29064657449, 29105157383, 29144938505, 29184001021, 29222345137, 29259971060, 29296878994,
  29333069149, 29368541733, 29403296952, 29437335009, 29470656105, 29503260438, 29535148203, 29566319591, 29596774789, 29626513980,
  29655537342, 29683845049, 29711437269, 29738314164, 29764475890, 29789922598, 29814654433, 29838671534, 29861974032, 29884562050,
  29906435701, 29927595089, 29948040310, 29967771449, 29986788579, 30005091764, 30022681055, 30039556493, 30055718104, 30071165904,
  30085899892, 30099920057, 30113226374, 30125818799, 30137697275, 30148861728, 30159312065, 30169048179, 30178069941, 30186377207,
  30193969810, 30200847564, 30207010262, 30212457676, 30217189553, 30221205618, 30224505571, 30227089086, 30228955811, 30230105367,
  30230537345, 30230251307, 30229246786, 30227523281, 30225080259, 30221917150, 30218033348, 30213428208, 30208101045, 30202051133,
  30195277701, 30187779931, 30179556958, 30170607865, 30160931681, 30150527378, 30139393867, 30127529993, 30114934535, 30101606196,
  30087543602, 30072745294, 30057209720, 30040935229, 30023920061, 30006162333, 29987660029, 29968410979, 29948412839, 29927663055,
  29906163749, 29883917089, 29860925123, 29837189738, 29812712866, 29787496403, 29761542928, 29734853659, 29707430423, 29679275009,
  29650389169, 29620774618, 29590433034, 29559366056, 29527575287, 29495062247, 29461828463, 29427875426, 29393204589, 29357817366,
  29321715134, 29284899183, 29247370815, 29209131292, 29170181839, 29130523641, 29090157794, 29049085408, 29007307551, 28964825253,
  28921639504, 28877751255, 28833161416, 28787870858, 28741880357, 28695190703, 28647802645, 28599716890, 28550934104, 28501454911,
  28451280568, 28400412848, 28348852115, 28296598805, 28243653195, 28190015517, 28135686076, 28080665013, 28024952423, 27968549086,
  27911454998, 27853670107, 27795194313, 27736027468, 27676169374, 27615619783, 27554378529, 27492445261, 27429819575, 27366501016,
  27302489211, 27237783594, 27172383543, 27106288524, 27039497799, 26972011014, 26903827457, 26834946205, 26765366272, 26695086610,
  26624106103, 26552423732, 26480038246, 26406948326, 26333152581, 26258649548, 26183437861, 26107515903, 26030881980, 25953534315,
  25875471314, 25796691169, 25717191584, 25636970593, 25556026041, 25474355504, 25391956775, 25308827203, 25224964428, 25140365537,
  25055027801, 24968948293, 24882123946, 24794551596, 24706227915, 24617149406, 24527312453, 24436713285, 24345347974, 24253212437,
  24160302376, 24066613493, 23972141099, 23876880296, 23780825966, 23683972754, 23586315053, 23487846994, 23388562417, 23288454860,
  23187517532, 23085743375, 22983124832, 22879653930, 22775322241, 22670120836, 22564040234, 22457070347, 22349200407, 22240418915,
  22130713455, 22020070619, 21908475857, 21795913273, 21682365380, 21567812737, 21452233499, 21335602757, 21217890813, 21099703221,
  20981047903, 20861911480, 20742274967, 20622146307, 20501522618, 20380494596, 20258887940, 20136782937, 20014176574, 19891065799,
  19767447516, 19643318588, 19518675832, 19393516023, 19267829985, 19141620306, 19014883617, 18887616502, 18759815493, 18631477070,
  18502591472, 18373161271, 18243182785, 18112652290, 17981565976, 17849913522, 17717697487, 17584913907, 17451558726, 17317627837,
  17183117063, 17048022162, 16912338817, 16776055714, 16639175327, 16501693117, 16363604465, 16224904671, 16085588954, 15945740220,
  15805426847, 15664467497, 15522871782, 15380619423, 15237704919, 15094138058, 14949897752, 14804978208, 14659468542, 14513267562,
  14366369087, 14218766841, 14070454386, 13921425167, 13771672506, 13621206701, 13470003590, 13318056051, 13165356768, 13011916295,
  12857708953, 12702726952, 12546981000, 12390444159, 12233165621, 12075098528, 11916214625, 11756504906, 11595960093, 11434570690,
  11272347807, 11109260533, 10945298586, 10780451426, 10614708172, 10448080136, 10280533303, 10112055818, 9942635492, 9772294067,
  9601002393, 9428695087, 9255412697, 9081128751, 8905806134, 8729470705, 8552062304, 8373616355, 8194058463, 8013409828,
  7831641659, 7648733134, 7464668342, 7279423010, 7092971661, 6905295397, 6716370584, 6526172723, 6334678089, 6141854371,
  5947697533, 5752152244, 5555186675, 5356767267, 5156858287, 4955421541, 4752417248, 4547801853, 4341529931, 4133552143,
  3923827043, 3712282767, 3498857516, 3283484263, 3066089485, 2846592493, 2624904861, 2400928029, 2174556435, 1945658986,
  1714094716, 1479701523, 1242289821, 1001637089, 757471667, 509461776, 257186951, 0]

private def eVec130 : List Nat :=
[0, 7702713, 15384952, 23046532, 30687269, 38306981, 45905485, 53482600, 61038147, 68571949,
  76083827, 83573605, 91041109, 98486165, 105908600, 113308243, 120684924, 128038474, 135368724, 142675508,
  149958660, 157218016, 164453414, 171664689, 178851683, 186014235, 193152186, 200265379, 207353659, 214416870,
  221454858, 228467470, 235454556, 242415965, 249351548, 256261157, 263144645, 270001867, 276832679, 283636937,
  290414499, 297165225, 303888974, 310585610, 317254993, 323896989, 330511462, 337098279, 343657307, 350188415,
  356691473, 363166352, 369612923, 376031061, 382420640, 388781536, 395113625, 401416786, 407690898, 413935842,
  420151498, 426337751, 432494483, 438621580, 444718929, 450786416, 456823931, 462831364, 468808605, 474755547,
  480672084, 486558111, 492413523, 498238218, 504032094, 509795052, 515526992, 521227816, 526897429, 532535734,
  538142639, 543718049, 549261875, 554774025, 560254411, 565702945, 571119541, 576504114, 581856579, 587176855,
  592464860, 597720514, 602943738, 608134456, 613292589, 618418065, 623510809, 628570748, 633597811, 638591930,
  643553034, 648481057, 653375932, 658237595, 663065982, 667861031, 672622680, 677350871, 682045543, 686706640,
  691334106, 695927886, 700487926, 705014173, 709506577, 713965088, 718389656, 722780235, 727136777, 731459238,
  735747574, 740001742, 744221700, 748407408, 752558827, 756675919, 760758647, 764806975, 768820869, 772800296,
  776745223, 780655620, 784531456, 788372702, 792179332, 795951319, 799688636, 803391261, 807059169, 810692340,
  814290751, 817854383, 821383218, 824877238, 828336425, 831760766, 835150244, 838504847, 841824563, 845109380,
  848359289, 851574279, 854754342, 857899472, 861009663, 864084908, 867125205, 870130550, 873100941, 876036377,
  878936857, 881802383, 884632956, 887428579, 890189256, 892914991, 895605790, 898261659, 900882606, 903468639,
  906019768, 908536003, 911017354, 913463834, 915875456, 918252233, 920594179, 922901312, 925173646, 927411198,
  929613988, 931782034, 933915355, 936013973, 938077907, 940107182, 942101819, 944061842, 945987276, 947878147,
  949734480, 951556303, 953343645, 955096538, 956815014, 958499108, 960148854, 961764289, 963345454, 964892386,
  966405128, 967883723, 969328214, 970738648, 972115070, 973457529, 974766075, 976040758, 977281629, 978488743,
  979662152, 980801914, 981908083, 982980718, 984019877, 985025621, 985998011, 986937107, 987842974, 988715674,
  989555274, 990361839, 991135436, 991876132, 992583997, 993259100, 993901511, 994511302, 995088544, 995633312,
  996145678, 996625717, 997073504, 997489116, 997872630, 998224122, 998543672, 998831358, 999087259, 999311456,
  999504031, 999665063, 999794637, 999892833, 999959737, 999995431, 1000000000, 999973529, 999916105, 999827812,
  999708737, 999558969, 999378593, 999167698, 998926374, 998654707, 998352789, 998020709, 997658556, 997266423,
  996844399, 996392575, 995911045, 995399899, 994859231, 994289132, 993689697, 993061018, 992403189, 991716304,
  991000457, 990255743, 989482257, 988680093, 987849347, 986990115, 986102492, 985186573, 984242456, 983270236,
  982270011, 981241876, 980185929, 979102266, 977990985, 976852183, 975685958, 974492407, 973271628, 972023718,
  970748776, 969446900, 968118188, 966762737, 965380647, 963972016, 962536941, 961075522, 959587858, 958074045,
  956534185, 954968373, 953376711, 951759295, 950116226, 948447601, 946753519, 945034079, 943289380, 941519520,
  939724598, 937904713, 936059962, 934190446, 932296261, 930377507, 928434281, 926466683, 924474811, 922458762,
  920418723, 918354878, 916267410, 914156501, 912022332, 909865081, 907684926, 905482042, 903256606, 901008790,
  898738766, 896446706, 894132779, 891797152, 889439994, 887061469, 884661742, 882240976, 879799332, 877336973,
  874854056, 872350740, 869827182, 867283537, 864719961, 862136606, 859533624, 856911167, 854269385, 851608425,
  848928436, 846229564, 843511954, 840775750, 838021095, 835248132, 832457001, 829647841, 826820792, 823975992,
  821113575, 818233680, 815336438, 812421985, 809490452, 806541971, 803576672, 800594685, 797596138, 794581158,
  791549872, 788502405, 785438881, 782359425, 779264158, 776153203, 773026680, 769884709, 766727408, 763554895,
  760367289, 757164703, 753947255, 750715058, 747468225, 744206870, 740931104, 737641037, 734336780, 731018443,
  727686132, 724339956, 720980022, 717606434, 714219299, 710818721, 707404802, 703977646, 700537354, 697084028,
  693617767, 690138672, 686646840, 683142370, 679625359, 676095903, 672554099, 669000041, 665433824, 661855540,
  658265284, 654663146, 651049219, 647423592, 643786357, 640137602, 636477416, 632805887, 629123102, 625429147,
  621724110, 618008074, 614281124, 610543345, 606794820, 603035631, 599265861, 595485590, 591694900, 587893871,
  584082582, 580261112, 576429540, 572587943, 568736398, 564874982, 561003771, 557122840, 553232263, 549332116,
  545422472, 541503404, 537574983, 533637283, 529690375, 525734329, 521769215, 517795104, 513812065, 509829026,
  505845987, 501862948, 497879909, 493896870, 489913831, 485930792, 481947753, 477964714, 473981675, 469998636,
  466015597, 462032558, 458049519, 454066480, 450083441, 446100402, 442117363, 438134324, 434151285, 430168246,
  426185207, 422202168, 418219129, 414236090, 410253051, 406270012, 402286973, 398303934, 394320895, 390337856,
  386354817, 382371778, 378388739, 374405700, 370422661, 366439622, 362456583, 358473544, 354490505, 350507466,
  346524427, 342541388, 338558349, 334575310, 330592271, 326609232, 322626193, 318643154, 314660115, 310677076,
  306694037, 302710998, 298727959, 294744920, 290761881, 286778842, 282795803, 278812764, 274829725, 270846686,
  266863647, 262880608, 258897569, 254914530, 250931491, 246948452, 242965413, 238982374, 234999335, 231016296,
  227033257, 223050218, 219067179, 215084140, 211101101, 207118062, 203135023, 199151984, 195168945, 191185906,
  187202867, 183219828, 179236789, 175253750, 171270711, 167287672, 163304633, 159321594, 155338555, 151355516,
  147372477, 143389438, 139406399, 135423360, 131440320, 127457280, 123474240, 119491200, 115508160, 111525120,
  107542080, 103559040, 99576000, 95592960, 91609920, 87626880, 83643840, 79660800, 75677760, 71694720,
  67711680, 63728640, 59745600, 55762560, 51779520, 47796480, 43813440, 39830400, 35847360, 31864320,
  27881280, 23898240, 19915200, 15932160, 11949120, 7966080, 3983040, 0]

private def u130 : List Nat :=
[0, 208204997, 415690422, 622456277, 828502566, 1033829292, 1238436458, 1442324068, 1645492125, 1847940634,
  2049669600, 2250679027, 2450968920, 2650539285, 2849390127, 3047521452, 3244933265, 3441625574, 3637598384, 3832851703,
  4027385537, 4221199894, 4414294780, 4606670203, 4798326171, 4989262691, 5179479772, 5368977421, 5557755646, 5745814455,
  5933153857, 6119773859, 6305674469, 6490855696, 6675317547, 6859060031, 7042083155, 7224386926, 7405971352, 7586836441,
  7766982199, 7946408632, 8125115747, 8303103550, 8480372046, 8656921240, 8832751136, 9007861739, 9182253050, 9355925073,
  9528877810, 9701111261, 9872625426, 10043420304, 10213495893, 10382852190, 10551489190, 10719406888, 10886605276, 11053084346,
  11218844088, 11383884489, 11548205536, 11711807214, 11874689506, 12036852395, 12198295862, 12359019888, 12519024453, 12678309535,
  12836875113, 12994721166, 13151847671, 13308254605, 13463941947, 13618909673, 13773157762, 13926686191, 14079494938, 14231583982,
  14382953302, 14533602877, 14683532687, 14832742713, 14981232936, 15129003338, 15276053903, 15422384614, 15567995456, 15712886415,
  15857057479, 16000508635, 16143239873, 16285251183, 16426542557, 16567113988, 16706965470, 16846096999, 16984508572, 17122200187,
  17259171844, 17395423544, 17530955289, 17665767083, 17799858933, 17933230846, 18065882829, 18197814893, 18329027049, 18459519311,
  18589291694, 18718344213, 18846676887, 18974289734, 19101182775, 19227356032, 19352809528, 19477543288, 19601557337, 19724851703,
  19847426413, 19969281498, 20090416987, 20210832913, 20330529308, 20449506205, 20567763639, 20685301646, 20802120261, 20918219521,
  21033599464, 21148260128, 21262201551, 21375423773, 21487926833, 21599710770, 21710775624, 21821121436, 21930748245, 22039656091,
  22147845013, 22255315051, 22362066244, 22468098630, 22573412247, 22678007132, 22781883322, 22885040851, 22987479754, 23089200064,
  23190201812, 23290485028, 23390049740, 23488895975, 23587023758, 23684433111, 23781124054, 23877096605, 23972350779, 24066886588,
  24160704041, 24253803144, 24346183900, 24437846307, 24528790361, 24619016053, 24708523370, 24797312293, 24885382801, 24972734865,
  25059368452, 25145283524, 25230480035, 25314957935, 25398717166, 25481757663, 25564079354, 25645682159, 25726565989, 25806730748,
  25886176329, 25964902616, 26042909483, 26120196793, 26196764397, 26272612133, 26347739827, 26422147291, 26495834320, 26568800694,
  26641046174, 26712570541, 26783373592, 26853455143, 26922815025, 26991453086, 27059369189, 27126563218, 27193035068, 27258784648,
  27323811882, 27388116708, 27451699077, 27514558954, 27576696317, 27638111156, 27698803473, 27758773281, 27818020606, 27876545483,
  27934347960, 27991428093, 28047785948, 28103421601, 28158335138, 28212526652, 28265996245, 28318744027, 28370770115, 28422074634,
  28472657716, 28522519500, 28571660129, 28620079755, 28667778533, 28714756625, 28761014195, 28806551414, 28851368457, 28895465501,
  28938842728, 28981500327, 29023438501, 29064657452, 29105157386, 29144938508, 29184001024, 29222345140, 29259971063, 29296878997,
  29333069152, 29368541736, 29403296955, 29437335012, 29470656108, 29503260441, 29535148206, 29566319594, 29596774792, 29626513983,
  29655537345, 29683845052, 29711437272, 29738314167, 29764475893, 29789922601, 29814654436, 29838671537, 29861974035, 29884562053,
  29906435704, 29927595092, 29948040313, 29967771452, 29986788582, 30005091767, 30022681058, 30039556496, 30055718107, 30071165907,
  30085899895, 30099920060, 30113226377, 30125818802, 30137697278, 30148861731, 30159312068, 30169048182, 30178069944, 30186377210,
  30193969813, 30200847567, 30207010265, 30212457679, 30217189556, 30221205621, 30224505574, 30227089089, 30228955814, 30230105370,
  30230537348, 30230251310, 30229246789, 30227523284, 30225080262, 30221917153, 30218033351, 30213428211, 30208101048, 30202051136,
  30195277704, 30187779934, 30179556961, 30170607868, 30160931684, 30150527381, 30139393870, 30127529996, 30114934538, 30101606199,
  30087543605, 30072745297, 30057209723, 30040935232, 30023920064, 30006162336, 29987660032, 29968410982, 29948412842, 29927663058,
  29906163752, 29883917092, 29860925126, 29837189741, 29812712869, 29787496406, 29761542931, 29734853662, 29707430426, 29679275012,
  29650389172, 29620774621, 29590433037, 29559366059, 29527575290, 29495062250, 29461828466, 29427875429, 29393204592, 29357817369,
  29321715137, 29284899186, 29247370818, 29209131295, 29170181842, 29130523644, 29090157797, 29049085411, 29007307554, 28964825256,
  28921639507, 28877751258, 28833161419, 28787870861, 28741880360, 28695190706, 28647802648, 28599716893, 28550934107, 28501454914,
  28451280571, 28400412851, 28348852118, 28296598808, 28243653198, 28190015520, 28135686079, 28080665016, 28024952426, 27968549089,
  27911455001, 27853670110, 27795194316, 27736027471, 27676169377, 27615619786, 27554378532, 27492445264, 27429819578, 27366501019,
  27302489214, 27237783597, 27172383546, 27106288527, 27039497802, 26972011017, 26903827460, 26834946208, 26765366275, 26695086613,
  26624106106, 26552423735, 26480038249, 26406948329, 26333152584, 26258649551, 26183437864, 26107515906, 26030881983, 25953534318,
  25875471317, 25796691172, 25717191587, 25636970596, 25556026044, 25474355507, 25391956778, 25308827206, 25224964430, 25140365539,
  25055027803, 24968948295, 24882123948, 24794551598, 24706227917, 24617149408, 24527312455, 24436713287, 24345347976, 24253212439,
  24160302378, 24066613495, 23972141101, 23876880298, 23780825968, 23683972756, 23586315055, 23487846996, 23388562419, 23288454862,
  23187517534, 23085743377, 22983124834, 22879653932, 22775322243, 22670120838, 22564040236, 22457070349, 22349200409, 22240418917,
  22130713457, 22020070621, 21908475859, 21795913275, 21682365382, 21567812739, 21452233501, 21335602759, 21217890815, 21099703223,
  20981047905, 20861911482, 20742274969, 20622146309, 20501522620, 20380494598, 20258887942, 20136782939, 20014176576, 19891065801,
  19767447518, 19643318590, 19518675834, 19393516025, 19267829987, 19141620308, 19014883619, 18887616504, 18759815495, 18631477072,
  18502591474, 18373161273, 18243182787, 18112652292, 17981565978, 17849913524, 17717697489, 17584913909, 17451558728, 17317627839,
  17183117065, 17048022164, 16912338819, 16776055716, 16639175329, 16501693119, 16363604467, 16224904673, 16085588956, 15945740222,
  15805426849, 15664467499, 15522871784, 15380619425, 15237704920, 15094138059, 14949897753, 14804978209, 14659468543, 14513267563,
  14366369088, 14218766842, 14070454387, 13921425168, 13771672507, 13621206702, 13470003591, 13318056052, 13165356769, 13011916296,
  12857708954, 12702726953, 12546981001, 12390444160, 12233165622, 12075098529, 11916214626, 11756504907, 11595960094, 11434570691,
  11272347808, 11109260534, 10945298587, 10780451427, 10614708173, 10448080137, 10280533304, 10112055819, 9942635493, 9772294068,
  9601002394, 9428695088, 9255412698, 9081128752, 8905806135, 8729470706, 8552062305, 8373616356, 8194058464, 8013409829,
  7831641660, 7648733135, 7464668343, 7279423011, 7092971662, 6905295398, 6716370585, 6526172724, 6334678090, 6141854372,
  5947697534, 5752152245, 5555186676, 5356767268, 5156858288, 4955421542, 4752417249, 4547801854, 4341529932, 4133552144,
  3923827044, 3712282768, 3498857517, 3283484264, 3066089486, 2846592494, 2624904862, 2400928030, 2174556436, 1945658987,
  1714094717, 1479701524, 1242289822, 1001637090, 757471668, 509461777, 257186952, 0]

private def c169_out : List Nat :=
[0, 186652238, 372668437, 558048327, 742791640, 926898109, 1110367467, 1293199451, 1475393797, 1656950243,
  1837868528, 2018148392, 2197789576, 2376791823, 2555154876, 2732878479, 2909962378, 3086406319, 3262210049, 3437373317,
  3611895871, 3785777461, 3959017838, 4131616753, 4303573957, 4474889203, 4645562244, 4815592833, 4984980724, 5153725672,
  5321827431, 5489285756, 5656100402, 5822271124, 5987797678, 6152679818, 6316917300, 6480509879, 6643457310, 6805759347,
  6967415744, 7128426255, 7288790633, 7448508630, 7607579998, 7766004487, 7923781847, 8080911827, 8237394174, 8393228635,
  8548414954, 8702952875, 8856842138, 9010082484, 9162673650, 9314615372, 9465907382, 9616549412, 9766541189, 9915882438,
  10064572882, 10212612239, 10360000225, 10506736551, 10652820924, 10798253048, 10943032621, 11087159337, 11230632884, 11373452944,
  11515619194, 11657131304, 11797988935, 11938191742, 12077739392, 12216631569, 12354867971, 12492448310, 12629372310, 12765639707,
  12901250249, 13036203696, 13170499820, 13304138404, 13437119241, 13569442137, 13701106908, 13832113380, 13962461391, 14092150787,
  14221181426, 14349553175, 14477265910, 14604319518, 14730713893, 14856448940, 14981524572, 15105940712, 15229697292, 15352794251,
  15475231538, 15597009109, 15718126929, 15838584969, 15958383208, 16077521632, 16196000235, 16313819018, 16430977987, 16547477157,
  16663316547, 16778496185, 16893016103, 17006876339, 17120076939, 17232617953, 17344499437, 17455721452, 17566284064, 17676187347,
  17785431377, 17894016235, 18001942006, 18109208779, 18215816649, 18321765713, 18427056074, 18531687837, 18635661111, 18738976008,
  18841632644, 18943631138, 19044971612, 19145654190, 19245678999, 19345046168, 19443755829, 19541808116, 19639203164, 19735941111,
  19832022095, 19927446257, 20022213739, 20116324683, 20209779234, 20302577536, 20394719734, 20486205974, 20577036402, 20667211164,
  20756730405, 20845594272, 20933802910, 21021356467, 21108255096, 21194498949, 21280088176, 21365022925, 21449303342, 21532929572,
  21615901758, 21698220039, 21779884555, 21860895444, 21941252840, 22020956873, 22100007671, 22178405357, 22256150051, 22333241869,
  22409680922, 22485467317, 22560601157, 22635082539, 22708911557, 22782088298, 22854612844, 22926485272, 22997705654, 23068274057,
  23138190542, 23207455162, 23276067963, 23344028985, 23411338259, 23477995810, 23544001655, 23609355801, 23674058247, 23738108984,
  23801507994, 23864255249, 23926350712, 23987794335, 24048586062, 24108725824, 24168213542, 24227049125, 24285232470, 24342763462,
  24399641973, 24455867864, 24511440979, 24566361151, 24620628197, 24674241920, 24727202107, 24779508530, 24831160943, 24882159084,
  24932502672, 24982191409, 25031224976, 25079603037, 25127325234, 25174391188, 25220800498, 25266552740, 25311647465, 25356084199,
  25399862442, 25442981666, 25485441315, 25527240802, 25568379509, 25608856785, 25648671943, 25687824261, 25726312975, 25764137282,
  25801296334, 25837789235, 25873615041, 25908772752, 25943261311, 25977079596, 26010226417, 26042700508, 26074500518, 26105624999,
  26136072396, 26165841019, 26194932580, 26223349134, 26251092885, 26278165466, 26304568490, 26330303523, 26355372137, 26379775884,
  26403516295, 26426594881, 26449013107, 26470772443, 26491874340, 26512320227, 26532111514, 26551249564, 26569735691, 26587571245,
  26604757610, 26621296038, 26637187735, 26652433996, 26667036070, 26680995211, 26694312795, 26706989979, 26719027870, 26730427583,
  26741190271, 26751317007, 26760808844, 26769666815, 26777891930, 26785485180, 26792447565, 26798780064, 26804483603, 26809559088,
  26814007435, 26817829538, 26821026334, 26823598673, 26825547290, 26826872961, 26827576441, 26827659017, 26827120937, 26825962922,
  26824185672, 26821789864, 26818776154, 26815145174, 26810897533, 26806033819, 26800554561, 26794460301, 26787751557, 26780428824,
  26772492574, 26763943255, 26754781255, 26745006974, 26734620788, 26723623049, 26712014084, 26699794158, 26686963549, 26673522509,
  26659471266, 26644810021, 26629538950, 26613658202, 26597167900, 26580068100, 26562358871, 26544040255, 26525112267, 26505574894,
  26485428094, 26464672317, 26443308413, 26421336156, 26398755377, 26375565789, 26351767072, 26327358968, 26302341095, 26276713038,
  26250474913, 26223626236, 26196166490, 26168095122, 26139411546, 26110115140, 26080205246, 26049681271, 26018542482, 25986788108,
  25954417340, 25921429436, 25887823506, 25853598620, 25818753916, 25783288378, 25747201286, 25710491649, 25673158312, 25635200076,
  25596615693, 25557403865, 25517563370, 25477092808, 25435990727, 25394255621, 25351885929, 25308880166, 25265236654, 25220953654,
  25176029367, 25130462132, 25084250125, 25037391146, 24989883248, 24941724339, 24892912120, 24843444457, 24793318874, 24742533118,
  24691084509, 24638970509, 24586188425, 24532735454, 24478608718, 24423805211, 24368321793, 24312155232, 24255302175, 24197759143,
  24139522536, 24080588586, 24020953521, 23960613265, 23899563576, 23837800040, 23775318056, 23712112825, 23648179338, 23583512360,
  23518106416, 23451955772, 23385054481, 23317396205, 23248974278, 23179781674, 23109810974, 23039054323, 22967503389, 22895149302,
  22821982620, 22747993176, 22673170027, 22597501331, 22520974188, 22443574448, 22365286427, 22286092547, 22205972805, 22124903105,
  22043443864, 21961654921, 21879563521, 21797075244, 21714188287, 21630896561, 21547202492, 21463104220, 21378599864, 21293687525,
  21208360894, 21122622423, 21036470152, 20949902098, 20862916260, 20775506093, 20687664966, 20599399923, 20510718090, 20421598855,
  20332035360, 20242044153, 20151618341, 20060760464, 19969492212, 19877777809, 19785610111, 19692991610, 19599929733, 19506412275,
  19412436806, 19318000857, 19223101952, 19127737570, 19031910265, 18935617489, 18838851488, 18741609606, 18643894431, 18545703274,
  18447044056, 18347903394, 18248262302, 18148128718, 18047499759, 17946466117, 17844853489, 17742742158, 17640129110, 17537011288,
  17433385595, 17329248889, 17224597985, 17119429654, 17013734717, 16907515758, 16800769406, 16693492241, 16585680791, 16477331533,
  16368434702, 16258992866, 16149002340, 16038459395, 15927360219, 15815694485, 15703464749, 15590667042, 15477297305, 15363351425,
  15248825222, 15133714449, 15018014785, 14901714910, 14784817293, 14667317391, 14549210581, 14430492157, 14311157332, 14191289007,
  14070955555, 13949975631, 13828358843, 13706084905, 13583148311, 13459558842, 13335295404, 13210352197, 13084818331, 12958592607,
  12831668837, 12704040738, 12575701865, 12446645655, 12316865422, 12186371457, 12055139588, 11923162686, 11790433426, 11656962354,
  11522723781, 11387709907, 11251931430, 11115361403, 10978049009, 10839947377, 10701028242, 10561282586, 10420701120, 10279274336,
  10137013331, 9993887180, 9849885589, 9704998004, 9559213529, 9412543461, 9264953770, 9116432584, 8966967698, 8816580836,
  8665242829, 8512888276, 8359557705, 8205224622, 8049851892, 7893465351, 7736004814, 7577505681, 7417893530, 7257189535,
  7095364876, 6932398698, 6768275060, 6602969654, 6436456967, 6268718063, 6099729267, 5929466036, 5757904600, 5585012598,
  5410785941, 5235169241, 5058130608, 4879636418, 4699650865, 4518135677, 4335050989, 4150353153, 3963996641, 3775932001,
  3586117661, 3394481618, 3200961914, 3005491343, 2807996177, 2608395492, 2406600585, 2202512571, 1996025498, 1787007795,
  1575317899, 1360792940, 1143242310, 922442055, 698118367, 469935885, 237466981, 0]

private def c170_out : List Nat :=
[0, 177089505, 353569578, 529440170, 704701233, 879352718, 1053394577, 1226826763, 1399649229, 1571861929,
  1743464817, 1914457847, 2084840973, 2254614151, 2423777335, 2592330481, 2760273543, 2927606477, 3094329238, 3260441781,
  3425944061, 3590836033, 3755117650, 3918788867, 4081849638, 4244299916, 4406139653, 4567368802, 4727987314, 4887995139,
  5047392228, 5206178529, 5364353990, 5521918558, 5678872179, 5835214797, 5990946356, 6146066797, 6300576060, 6454474085,
  6607760808, 6760436164, 6912500086, 7063952506, 7214793353, 7365022554, 7514640033, 7663645712, 7812039510, 7959821344,
  8106991127, 8253548770, 8399494180, 8544827261, 8689547913, 8833656033, 8977151513, 9120034241, 9262304102, 9403960974,
  9545004733, 9685435247, 9825252380, 9964455991, 10103045931, 10241022047, 10378384177, 10515132152, 10651265796, 10786784924,
  10921689343, 11055978868, 11189653326, 11322712555, 11455156406, 11586984739, 11718197423, 11848794337, 11978775367, 12108140409,
  12236889366, 12365022152, 12492538686, 12619438897, 12745722722, 12871390104, 12996440995, 13120875353, 13244693144, 13367894341,
  13490478923, 13612446877, 13733798196, 13854532878, 13974650929, 14094152361, 14213037192, 14331305447, 14448957155, 14565992352,
  14682411078, 14798213380, 14913399308, 15027968917, 15141922268, 15255259425, 15367980458, 15480085440, 15591574450, 15702447568,
  15812704881, 15922346478, 16031372452, 16139782901, 16247577925, 16354757626, 16461322111, 16567271491, 16672605879, 16777325389,
  16881430138, 16984920246, 17087795835, 17190057030, 17291703956, 17392736741, 17493155515, 17592960408, 17692151554, 17790729086,
  17888693139, 17986043850, 18082781355, 18178905791, 18274417297, 18369316011, 18463602073, 18557275621, 18650336794, 18742785731,
  18834622571, 18925847452, 19016460511, 19106461886, 19195851713, 19284630126, 19372797260, 19460353248, 19547298220, 19633632306,
  19719355635, 19804468335, 19888970539, 19972862377, 20056143976, 20138815461, 20220876953, 20302328569, 20383170425, 20463402631,
  20543025297, 20622038529, 20700442429, 20778237093, 20855422615, 20931999082, 21007966577, 21083325178, 21158074957, 21232215982,
  21305748314, 21378672010, 21450987119, 21522693684, 21593791744, 21664281329, 21734162465, 21803435171, 21872099460, 21940155335,
  22007602793, 22074441821, 22140672401, 22206294503, 22271308091, 22335713119, 22399509531, 22462697262, 22525276237, 22587246372,
  22648607571, 22709359728, 22769502728, 22829036442, 22887960731, 22946275442, 23003980411, 23061075461, 23117560401, 23173435028,
  23228699123, 23283352454, 23337394773, 23390825817, 23443645307, 23495852949, 23547448430, 23598431420, 23648801570, 23698558514,
  23747701866, 23796231219, 23844146146, 23891446199, 23938130906, 23984199773, 24029652280, 24074487882, 24118706008, 24162306059,
  24205287407, 24247649394, 24289391329, 24330512489, 24371012116, 24410889414, 24450143548, 24488773642, 24526778776, 24564157982,
  24600910243, 24637034488, 24672529587, 24707394348, 24741627510, 24775227735, 24808193602, 24840523594, 24872216087, 24903269323,
  24933684782, 24963463924, 24992608553, 25021120622, 25049001517, 25076252606, 25102875213, 25128870668, 25154240282, 25178985348,
  25203107140, 25226606887, 25249485826, 25271745175, 25293386132, 25314409877, 25334817545, 25354610225, 25373789041, 25392355152,
  25410309589, 25427653337, 25444387473, 25460513026, 25476031034, 25490942657, 25505248838, 25518950471, 25532048461, 25544543751,
  25556437206, 25567729672, 25578421976, 25588514925, 25598009306, 25606905917, 25615205537, 25622908893, 25630016694, 25636529658,
  25642448485, 25647773917, 25652506612, 25656647113, 25660196007, 25663153859, 25665521766, 25667299792, 25668488474, 25669088327,
  25669099846, 25668523504, 25667359752, 25665609022, 25663271723, 25660348207, 25656838840, 25652743967, 25648063908, 25642798964,
  25636949411, 25630515467, 25623497364, 25615895310, 25607709491, 25598940069, 25589587144, 25579650831, 25569131220, 25558028378,
  25546342346, 25534073142, 25521220757, 25507785157, 25493766243, 25479163930, 25463978106, 25448208634, 25431855350, 25414918061,
  25397397065, 25379293060, 25360605672, 25341334586, 25321479370, 25301039563, 25280014763, 25258404446, 25236208058, 25213425572,
  25190056366, 25166099785, 25141555141, 25116421712, 25090698742, 25064385440, 25037481080, 25009984799, 24981895695, 24953212831,
  24923935335, 24894062190, 24863592340, 24832524797, 24800858421, 24768592367, 24735725520, 24702256606, 24668184304, 24633507247,
  24598224020, 24562333282, 24525833516, 24488723156, 24451000582, 24412664119, 24373712169, 24334142943, 24293954593, 24253145209,
  24211713022, 24169656099, 24126972136, 24083659080, 24039714735, 23995136698, 23949922734, 23904070265, 23857576938, 23810439976,
  23762656742, 23714224446, 23665140191, 23615401003, 23565003783, 23513945301, 23462222233, 23409831136, 23356768443, 23303030468,
  23248613356, 23193513252, 23137725996, 23081247266, 23024072568, 22966197223, 22907616354, 22848324879, 22788317489, 22727588638,
  22666132523, 22603943129, 22541014054, 22477338568, 22412909586, 22347719632, 22281760796, 22215024694, 22147502409, 22079184453,
  22010060621, 21940119935, 21869350523, 21797739461, 21725272585, 21651934203, 21577706743, 21502570221, 21426500583, 21350043144,
  21273196164, 21196019482, 21118540344, 21040664329, 20962389634, 20883710170, 20804628362, 20725142351, 20645250257, 20564950179,
  20484235810, 20403109601, 20321569591, 20239613799, 20157240223, 20074442317, 19991213452, 19907560670, 19823491098, 19738984125,
  19654032892, 19568653946, 19482840396, 19396594781, 19309938791, 19222836649, 19135281212, 19047274972, 18958825356, 18869920159,
  18780556952, 18690733265, 18600446621, 18509694500, 18418479457, 18326798943, 18234645204, 18142015584, 18048912670, 17955333775,
  17861286818, 17766758418, 17671729587, 17576208265, 17480191567, 17383770187, 17286769821, 17189270752, 17091269966, 16992764406,
  16893750974, 16794226530, 16694187888, 16593631818, 16492549143, 16390942446, 16288808356, 16186143452, 16082944264, 15979207268,
  15874922699, 15770093125, 15664714861, 15558784178, 15452297263, 15345243791, 15237626317, 15129440872, 15020683397, 14911349779,
  14801435838, 14690937326, 14579849923, 14468162310, 14355876955, 14242989315, 14129494766, 14015388603, 13900666039, 13785409976,
  13669688785, 13553321123, 13436316596, 13318654920, 13200330588, 13081353381, 12961702205, 12841371260, 12720449656, 12598836193,
  12476524685, 12353508847, 12229782235, 12105338286, 11980170315, 11854288611, 11727669004, 11600304364, 11472187366, 11343328555,
  11213702243, 11083300630, 10952134415, 10820176650, 10687476517, 10553987147, 10419680273, 10284546879, 10148577675, 10011763152,
  9874114408, 9735600519, 9596211190, 9455935866, 9314763653, 9172705847, 9029728418, 8885819494, 8740966870, 8595192270,
  8448466525, 8300724234, 8152005925, 8002285104, 7851524635, 7699750355, 7546902080, 7393015209, 7238015320, 7081923587,
  6924711189, 6766357273, 6606845897, 6446152753, 6284252327, 6121125685, 5956749151, 5791098182, 5624149007, 5455869267,
  5286254872, 5115250434, 4942824063, 4768942135, 4593568844, 4416665918, 4238193492, 4058107918, 3876363668, 3692911290,
  3507709212, 3320685430, 3131777988, 2940919678, 2748036774, 2553048350, 2355865705, 2156389953, 1954515142, 1750109700,
  1543032066, 1333119369, 1120181001, 903993008, 684281581, 460711361, 232854719, 0]

private def c171_out : List Nat :=
[0, 173853572, 347109147, 519766726, 691826309, 863287895, 1034151485, 1204417079, 1374084677, 1543154279,
  1711625884, 1879499491, 2046775099, 2213452707, 2379532312, 2545013913, 2709897506, 2874183088, 3037870654, 3200960200,
  3363451720, 3525345208, 3686640656, 3847338056, 4007437398, 4166938673, 4325841868, 4484146971, 4641853967, 4798962842,
  4955473578, 5111386156, 5266700556, 5421416757, 5575534735, 5729054464, 5881975916, 6034299062, 6186023870, 6337150306,
  6487678333, 6637607913, 6786939003, 6935671559, 7083805534, 7231340878, 7378277537, 7524615454, 7670354569, 7815494818,
  7960036134, 8103978445, 8247321676, 8390065747, 8532210573, 8673756066, 8814702131, 8955048670, 9094795577, 9233942742,
  9372490049, 9510437375, 9647784591, 9784531560, 9920678138, 10056224173, 10191169504, 10325513960, 10459257381, 10592399615,
  10724940520, 10856879963, 10988217825, 11118953994, 11249088366, 11378620847, 11507551348, 11635879790, 11763606101, 11890730217,
  12017252080, 12143171640, 12268488853, 12393203684, 12517316102, 12640826085, 12763733616, 12886038683, 13007741283, 13128841417,
  13249339092, 13369234321, 13488527122, 13607217520, 13725305544, 13842791230, 13959674617, 14075955751, 14191634680, 14306711459,
  14421186146, 14535058804, 14648329499, 14760998301, 14873065285, 14984530529, 15095394114, 15205656125, 15315316651, 15424375783,
  15532833617, 15640690250, 15747945783, 15854600319, 15960653963, 16066106826, 16170959018, 16275210652, 16378861842, 16481912705,
  16584363359, 16686213924, 16787464521, 16888115274, 16988166306, 17087617742, 17186469709, 17284722333, 17382375743, 17479430066,
  17575885432, 17671741969, 17766999806, 17861659073, 17955719899, 18049182412, 18142046741, 18234313014, 18325981359, 18417051902,
  18507524769, 18597400084, 18686677971, 18775358553, 18863441949, 18950928279, 19037817660, 19124110208, 19209806036, 19294905258,
  19379407992, 19463314352, 19546624450, 19629338393, 19711456287, 19792978233, 19873904329, 19954234668, 20033969344, 20113108444,
  20191652053, 20269600250, 20346953108, 20423710698, 20499873083, 20575440322, 20650412469, 20724789573, 20798571675, 20871758811,
  20944351012, 21016348301, 21087750696, 21158558207, 21228770840, 21298388593, 21367411458, 21435839418, 21503672448, 21570910515,
  21637553579, 21703601590, 21769054489, 21833912208, 21898174671, 21961841790, 22024913469, 22087389602, 22149270071, 22210554748,
  22271243496, 22331336164, 22390832590, 22449732600, 22508036006, 22565742610, 22622852198, 22679364545, 22735279410, 22790596538,
  22845315659, 22899436488, 22952958723, 23005882048, 23058206127, 23109930609, 23161055123, 23211579281, 23261502673, 23310824872,
  23359545429, 23407663873, 23455179712, 23502092429, 23548401483, 23594106309, 23639206314, 23683700878, 23727589352, 23770871057,
  23813545283, 23855611287, 23897068291, 23937915479, 23978151997, 24017776951, 24056789401, 24095188362, 24132972799, 24170141624,
  24206693690, 24242627789, 24277942645, 24312636905, 24346709134, 24380157803, 24412981275, 24445177783, 24476748736, 24507695524,
  24538019519, 24567722435, 24596806135, 24625271920, 24653121071, 24680354828, 24706974436, 24732981124, 24758376101, 24783160558,
  24807335643, 24830902510, 24853862297, 24876216123, 24897965088, 24919110248, 24939652613, 24959593230, 24978933180, 24997673418,
  25015814853, 25033358486, 25050305271, 25066656172, 25082412273, 25097574444, 25112143507, 25126120294, 25139505677, 25152300449,
  25164505386, 25176121244, 25187148761, 25197588656, 25207441657, 25216708475, 25225389770, 25233486184, 25240998369, 25247926958,
  25254272626, 25260035968, 25265217462, 25269817630, 25273836976, 25277276529, 25280136294, 25282416745, 25284118336, 25285241500,
  25285786650, 25285754178, 25285144454, 25283957829, 25282194596, 25279855063, 25276939516, 25273448220, 25269381417, 25264739327,
  25259522112, 25253729949, 25247362991, 25240421369, 25232905191, 25224814503, 25216149367, 25206909821, 25197095879, 25186707531,
  25175744742, 25164207452, 25152095578, 25139408970, 25126147493, 25112310987, 25097899265, 25082912114, 25067349295, 25051211055,
  25034498038, 25017209826, 24999346057, 24980906255, 24961889913, 24942296584, 24922125702, 24901376668, 24880049410, 24858143263,
  24835657530, 24812591481, 24788944354, 24764715352, 24739903644, 24714508463, 24688528906, 24661964034, 24634812870, 24607074504,
  24578747882, 24549831910, 24520325564, 24490227667, 24459537336, 24428253421, 24396374613, 24363899557, 24330826852, 24297155050,
  24262882775, 24228008480, 24192530566, 24156447382, 24119757222, 24082458457, 24044549268, 24006027778, 23966892048, 23927140279,
  23886770511, 23845780413, 23804167906, 23761930767, 23719066568, 23675573048, 23631447607, 23586687866, 23541291026, 23495254427,
  23448575257, 23401250598, 23353277457, 23304652714, 23255373120, 23205435334, 23154835896, 23103571222, 23051637610, 22999031191,
  22945748095, 22891784150, 22837135022, 22781796207, 22725763016, 22669030564, 22611593762, 22553447296, 22494585616, 22435002915,
  22374693178, 22313650003, 22251866664, 22189336080, 22126050782, 22062002870, 21997183973, 21931585189, 21865197049, 21798009370,
  21730011201, 21661190703, 21591534990, 21521029943, 21449659924, 21377407425, 21304252541, 21230171319, 21155704028, 21080848936,
  21005604303, 20930029968, 20854153177, 20777879508, 20701207159, 20624130042, 20546650581, 20468766917, 20390477169, 20311779438,
  20232667415, 20153143552, 20073205889, 19992852443, 19912081213, 19830885654, 19749259136, 19667208701, 19584741476, 19501836850,
  19418487964, 19334711365, 19250500162, 19165856893, 19080803249, 18995303454, 18909350364, 18822946471, 18736099202, 18648796352,
  18561035491, 18472814151, 18384129854, 18294980080, 18205367383, 18115289215, 18024737822, 17933710548, 17842209981, 17750233432,
  17657788822, 17564862768, 17471436284, 17377517308, 17283102957, 17188283923, 17092885903, 16996989181, 16900590741, 16803687528,
  16706276443, 16608354345, 16509918049, 16410964326, 16311483997, 16211479647, 16110947904, 16009885347, 15908288505, 15806153856,
  15703471633, 15600244405, 15496468487, 15392140150, 15287255582, 15181804456, 15075789328, 14969206230, 14862051101, 14754319829,
  14646008235, 14537112070, 14427627014, 14317541747, 14206858739, 14095573446, 13983681244, 13871177428, 13758057211, 13644403494,
  13530284650, 13415519334, 13300117154, 13184057824, 13067335838, 12949960977, 12831912147, 12713183548, 12593864290, 12473853174,
  12353144012, 12231730521, 12109606256, 11986764654, 11863199029, 11738919672, 11613902411, 11488140117, 11361625465, 11234369001,
  11106345036, 10977545770, 10847981901, 10717626482, 10586528696, 10454641672, 10321937145, 10188406097, 10054039239, 9918827063,
  9782780666, 9645869124, 9508082142, 9369409165, 9229839298, 9089383838, 8948008755, 8805702177, 8662451899, 8518279645,
  8373156246, 8227016301, 8079900338, 7931781864, 7782623742, 7632451809, 7481205880, 7328921355, 7175523813, 7021034426,
  6865424375, 6708672805, 6550763775, 6391672977, 6231374898, 6069850602, 5907076414, 5743027791, 5577680963, 5411003569,
  5242991520, 5073589428, 4902765404, 4730485822, 4556714878, 4381414298, 4204544218, 4026060990, 3845919086, 3664069054,
  3480469323, 3295047888, 3107742792, 2918486829, 2727206272, 2533820195, 2338239897, 2140366491, 1940094026, 1737290931,
  1531815643, 1323505292, 1112169270, 897583623, 679474543, 457506669, 231252373, 0]

private def c172_m0 : List Nat :=
[0, 171916277, 343241382, 513975338, 684118170, 853669902, 1022630557, 1191000158, 1358778727, 1525966286,
  1692562857, 1858568460, 2023983116, 2188806843, 2353039660, 2516681585, 2679732634, 2842192823, 3004062167, 3165340679,
  3326028372, 3486125257, 3645631344, 3804546641, 3962871156, 4120604894, 4277747860, 4434300056, 4590261482, 4745632138,
  4900412020, 5054601123, 5208199440, 5361206962, 5513623678, 5665449573, 5816684631, 5967328833, 6117382158, 6266844581,
  6415716075, 6563996609, 6711686150, 6858784661, 7005292102, 7151208428, 7296533593, 7441267544, 7585410226, 7728961580,
  7871921541, 8014290040, 8156067003, 8297252352, 8437846002, 8577847864, 8717257842, 8856075835, 8994301735, 9131935427,
  9268976788, 9405425689, 9541281992, 9676545551, 9811216209, 9945293820, 10078778245, 10211669354, 10343967025, 10475671148,
  10606781622, 10737298355, 10867221263, 10996550268, 11125285301, 11253426299, 11380973206, 11507925974, 11634284561, 11760048932,
  11885219057, 12009794915, 12133776489, 12257163769, 12379956750, 12502155434, 12623759828, 12744769944, 12865185799, 12985007416,
  13104234823, 13222868054, 13340907147, 13458352145, 13575203096, 13691460052, 13807123070, 13922192210, 14036667536, 14150549117,
  14263837024, 14376531332, 14488632121, 14600139472, 14711053471, 14821374207, 14931101770, 15040236255, 15148777759, 15256726382,
  15364082227, 15470845397, 15577015999, 15682594144, 15787579942, 15891973507, 15995774952, 16098984393, 16201601947, 16303627734,
  16405061873, 16505904485, 16606155692, 16705815617, 16804884383, 16903362114, 17001248935, 17098544971, 17195250346, 17291365186,
  17386889615, 17481823759, 17576167742, 17669921687, 17763085719, 17855659959, 17947644530, 18039039552, 18129845145, 18220061428,
  18309688518, 18398726530, 18487175578, 18575035774, 18662307228, 18748990048, 18835084341, 18920590212, 19005507771, 19089837125,
  19173578376, 19256731625, 19339296968, 19421274497, 19502664301, 19583466465, 19663681073, 19743308204, 19822347932, 19900800327,
  19978665453, 20055943370, 20132634132, 20208737789, 20284254384, 20359183954, 20433526532, 20507282144, 20580450809, 20653032541,
  20725027346, 20796435225, 20867256172, 20937490176, 21007137216, 21076197265, 21144670288, 21212556240, 21279855070, 21346566717,
  21412691111, 21478228174, 21543177817, 21607539942, 21671314442, 21734501198, 21797100082, 21859110956, 21920533670, 21981368063,
  22041613961, 22101271179, 22160339520, 22218818772, 22276708712, 22334009103, 22390719692, 22446840215, 22502370390, 22557309921,
  22611658497, 22665415790, 22718581454, 22771155127, 22823136428, 22874524958, 22925320298, 22975522010, 23025129635, 23074142693,
  23122560682, 23170383076, 23217609325, 23264238853, 23310271060, 23355705316, 23400540965, 23444777319, 23488413660, 23531449237,
  23573883265, 23615714921, 23656943344, 23697567633, 23737586843, 23776999984, 23815806015, 23854003843, 23891592317, 23928570226,
  23964936291, 24000689157, 24035827388, 24070349454, 24104253719, 24137538418, 24170204919, 24202254571, 24233688706, 24264508637,
  24294716019, 24324312655, 24353299788, 24381678643, 24409450404, 24436616262, 24463177389, 24489134940, 24514490052, 24539243819,
  24563397342, 24586951706, 24609907977, 24632267203, 24654030389, 24675198494, 24695772513, 24715753477, 24735142291, 24753939815,
  24772147000, 24789764751, 24806793983, 24823235732, 24839090820, 24854360022, 24869044123, 24883143948, 24896660244, 24909593742,
  24921945152, 24933715167, 24944904462, 24955513720, 24965543609, 24974994745, 24983867726, 24992163162, 24999881643, 25007023803,
  25013590193, 25019581251, 25024997459, 25029839279, 25034107697, 25037802681, 25040924666, 25043474065, 25045451274, 25046856666,
  25047690594, 25047953392, 25047645372, 25046766791, 25045317919, 25043299006, 25040710280, 25037551947, 25033824193, 25029527144,
  25024660942, 25019225705, 25013221530, 25006648491, 24999506602, 24991795891, 24983516362, 24974667997, 24965250754, 24955264565,
  24944709340, 24933584964, 24921891256, 24909628051, 24896795158, 24883392361, 24869419417, 24854876058, 24839762498, 24824079348,
  24807826161, 24791002548, 24773608005, 24755641999, 24737104057, 24717993585, 24698309960, 24678053080, 24657222256, 24635816766,
  24613835856, 24591278739, 24568144595, 24544432569, 24520141871, 24495271576, 24469820722, 24443788309, 24417173406, 24389974938,
  24362191790, 24333822915, 24304867117, 24275323493, 24245190871, 24214467923, 24183153275, 24151245509, 24118743158, 24085644828,
  24051948955, 24017653923, 23982758065, 23947259659, 23911157060, 23874448434, 23837131888, 23799205470, 23760667366, 23721515602,
  23681747836, 23641361974, 23600355782, 23558726822, 23516472820, 23473591166, 23430079471, 23385934927, 23341154865, 23295736465,
  23249676801, 23202972872, 23155621553, 23107619589, 23058963633, 23009650221, 22959675766, 22909036564, 22857728743, 22805748431,
  22753091456, 22699753486, 22645730017, 22591016364, 22535607646, 22479498779, 22422684455, 22365159133, 22306917015, 22247952095,
  22188257985, 22127827973, 22066654995, 22004731599, 21942049908, 21878601572, 21814377717, 21749368904, 21683564984, 21616955043,
  21549527284, 21481268871, 21412165741, 21342202319, 21271361172, 21199622482, 21126962409, 21053917972, 20980487465, 20906669157,
  20832461308, 20757923757, 20683083750, 20607846866, 20532211302, 20456170969, 20379728292, 20302881412, 20225628449, 20147967502,
  20069892264, 19991405186, 19912504307, 19833187646, 19753453201, 19673294426, 19592704692, 19511691041, 19430260600, 19348392758,
  19266080656, 19183340841, 19100166422, 19016559938, 18932543078, 18848080067, 18763163761, 18677796652, 18591986167, 18505720101,
  18418996024, 18331811468, 18244163955, 18156050965, 18067475053, 17978433669, 17888919060, 17798928570, 17708464787, 17617525023,
  17526117197, 17434227928, 17341838228, 17248956037, 17155578470, 17061796221, 16967434986, 16872575048, 16777213392, 16681346963,
  16584972662, 16488087348, 16390687836, 16292770897, 16194327353, 16095359787, 15995864828, 15895839055, 15795278998, 15694181133,
  15592535695, 15490345252, 15387606119, 15284314567, 15180466783, 15076052442, 14971074099, 14865527785, 14759409441, 14652714954,
  14545440144, 14437580763, 14329132491, 14220084009, 14110437785, 14000189276, 13889333858, 13777866826, 13665783393, 13553166460,
  13440084400, 13326355869, 13211990473, 13096967927, 12981282726, 12864944650, 12747932605, 12630240790, 12511958317, 12392983985,
  12273311607, 12152934900, 12031847419, 11910042601, 11787513761, 11664271188, 11540290712, 11415565203, 11290087336, 11163867656,
  11036880475, 10909117993, 10780590909, 10651272275, 10521211273, 10390361034, 10258693291, 10126199028, 9992868955, 9858693563,
  9723683950, 9587809192, 9451058994, 9313422801, 9174889719, 9035471044, 8895132746, 8753862953, 8611649459, 8468513989,
  8324427375, 8179324214, 8033245036, 7886163346, 7738042008, 7588906859, 7438697715, 7287449975, 7135089217, 6981636615,
  6827063348, 6671348563, 6514476318, 6356422305, 6197161010, 6036673499, 5874936096, 5711924258, 5547614214, 5381973605,
  5214998340, 5046633033, 4876845793, 4705602996, 4532868836, 4358605041, 4182771746, 4005325303, 3826220183, 3645406936,
  3462843989, 3278459338, 3092191027, 2903971848, 2713728075, 2521378782, 2326835268, 2129998647, 1930762967, 1728996656,
  1524558152, 1317284586, 1106985348, 893436486, 676364190, 455433100, 230215588, 0]

private def c172_out : List Nat :=
[0, 171912391, 343233623, 513963721, 684102709, 853650610, 1022607449, 1190973248, 1358748029, 1525931815,
  1692524627, 1858526486, 2023937412, 2188757424, 2352986540, 2516624779, 2679672157, 2842128690, 3003994393, 3165269279,
  3325953361, 3486046650, 3645549156, 3804460888, 3962781853, 4120512057, 4277651504, 4434200196, 4590158134, 4745525317,
  4900301742, 5054487404, 5208082296, 5361086409, 5513499732, 5665322250, 5816553947, 5967194804, 6117244800, 6266703910,
  6415572107, 6563849361, 6711535638, 6858630901, 7005135111, 7151048223, 7296370190, 7441100960, 7585240477, 7728788682,
  7871745511, 8014110895, 8155884760, 8297067028, 8437657614, 8577656429, 8717063377, 8855878357, 8994101261, 9131731974,
  9268770373, 9405216330, 9541069706, 9676330355, 9810998120, 9945072855, 10078554421, 10211442689, 10343737537, 10475438854,
  10606546540, 10737060502, 10866980656, 10996306925, 11125039240, 11253177537, 11380721761, 11507671864, 11634027803, 11759789544,
  11884957057, 12009530321, 12133509319, 12256894040, 12379684481, 12501880642, 12623482531, 12744490160, 12864903546, 12984722712,
  13103947686, 13222578501, 13340615196, 13458057814, 13574906404, 13691161017, 13806821709, 13921888541, 14036361577, 14150240886,
  14263526539, 14376218612, 14488317183, 14599822335, 14710734153, 14821052725, 14930778143, 15039910501, 15148449896, 15256396428,
  15363750200, 15470511315, 15576679880, 15682256006, 15787239804, 15891631386, 15995430866, 16098638360, 16201253986, 16303277862,
  16404710108, 16505550845, 16605800195, 16705458281, 16804525226, 16903001154, 17000886190, 17098180459, 17194884085, 17290997194,
  17386519910, 17481452359, 17575794665, 17669546951, 17762709341, 17855281958, 17947264923, 18038658357, 18129462380, 18219677111,
  18309302666, 18398339161, 18486786710, 18574645425, 18661915416, 18748596791, 18834689656, 18920194117, 19005110284, 19089438263,
  19173178157, 19256330067, 19338894088, 19420870313, 19502258831, 19583059726, 19663273082, 19742898978, 19821937489, 19900388684,
  19978252628, 20055529380, 20132218995, 20208321522, 20283837004, 20358765479, 20433106979, 20506861530, 20580029152, 20652609858,
  20724603654, 20796010541, 20866830514, 20937063560, 21006709660, 21075768786, 21144240902, 21212125965, 21279423922, 21346134713,
  21412258268, 21477794509, 21542743346, 21607104682, 21670878410, 21734064411, 21796662557, 21858672709, 21920094718, 21980928423,
  22041173650, 22100830213, 22159897915, 22218376545, 22276265879, 22333565680, 22390275697, 22446395663, 22501925298, 22556864306,
  22611212375, 22664969176, 22718134365, 22770707579, 22822688437, 22874076540, 22924871470, 22975072787, 23024680034, 23073692730,
  23122110372, 23169932435, 23217158369, 23263787599, 23309819523, 23355253512, 23400088909, 23444325027, 23487961148, 23530996521,
  23573430360, 23615261843, 23656490109, 23697114256, 23737133340, 23776546369, 23815352303, 23853550050, 23891138459, 23928116318,
  23964482348, 24000235194, 24035373420, 24069895496, 24103799786, 24137084526, 24169751082, 24201800804, 24233235024, 24264055055,
  24294262552, 24323859317, 24352846593, 24381225606, 24408997539, 24436163583, 24462724910, 24488682675, 24514038015, 24538792024,
  24562945804, 24586500438, 24609456993, 24631816516, 24653580012, 24674748441, 24695322797, 24715304111, 24734693289, 24753491190,
  24771698764, 24789316918, 24806346566, 24822788743, 24838644272, 24853913928, 24868598495, 24882698798, 24896215585, 24909149586,
  24921501512, 24933272055, 24944461889, 24955071699, 24965102152, 24974553864, 24983427433, 24991723468, 24999442560, 25006585343,
  25013152367, 25019144071, 25024560936, 25029403424, 25033672522, 25037368197, 25040490884, 25043040997, 25045018930, 25046425057,
  25047259732, 25047523288, 25047216036, 25046338234, 25044890152, 25042872039, 25040284124, 25037126613, 25033399690, 25029103483,
  25024238133, 25018803759, 25012800457, 25006228301, 24999087305, 24991377497, 24983098881, 24974251439, 24964835128, 24954849882,
  24944295610, 24933172196, 24921479459, 24909217235, 24896385333, 24882983536, 24869011602, 24854469261, 24839356729, 24823674616,
  24807422475, 24790599917, 24773206439, 24755241507, 24736704647, 24717595267, 24697912742, 24677656971, 24656827264, 24635422900,
  24613443125, 24590887152, 24567754160, 24544043295, 24519753766, 24494884648, 24469434979, 24443403761, 24416790061, 24389592804,
  24361810874, 24333443226, 24304488663, 24274946282, 24244814911, 24214093222, 24182779841, 24150873349, 24118372280, 24085275240,
  24051580665, 24017286939, 23982392394, 23946895309, 23910794038, 23874086747, 23836771544, 23798846477, 23760309731, 23721159332,
  23681392938, 23641008456, 23600003651, 23558376085, 23516123484, 23473243238, 23429732958, 23385589836, 23340811203, 23295394239,
  23249336018, 23202633538, 23155283675, 23107283174, 23058628688, 23009316753, 22959343781, 22908706068, 22857399743, 22805420934,
  22752765468, 22699429013, 22645407066, 22590694941, 22535287757, 22479180431, 22422367654, 22364843885, 22306603326, 22247639972,
  22187947434, 22127518999, 22066347604, 22004425798, 21941745702, 21878298968, 21814076721, 21749069521, 21683267220, 21616658904,
  21549232776, 21480976000, 21411874512, 21341912738, 21271073244, 21199336213, 21126677805, 21053635032, 20980206190, 20906389547,
  20832183363, 20757647477, 20682809134, 20607573914, 20531940014, 20455901345, 20379460333, 20302615118, 20225363819, 20147704536,
  20069630962, 19991145548, 19912246334, 19832931337, 19753198556, 19673041446, 19592453376, 19511441390, 19430012614, 19348146436,
  19265835998, 19183097848, 19099925093, 19016320273, 18932305078, 18847843732, 18762929091, 18677563646, 18591754826, 18505490425,
  18418768013, 18331585121, 18243939272, 18155827947, 18067253699, 17978213980, 17888701036, 17798712211, 17708250093, 17617311993,
  17525905832, 17434018227, 17341630191, 17248749664, 17155373762, 17061593177, 16967233606, 16872375332, 16777015341, 16681150576,
  16584777940, 16487894291, 16390496444, 16292581169, 16194139289, 16095173387, 15995680092, 15895655983, 15795097590, 15694001389,
  15592357615, 15490168836, 15387431367, 15284141479, 15180295360, 15075882683, 14970906004, 14865361354, 14759244674, 14652551851,
  14545278705, 14437420989, 14328974382, 14219927564, 14110283004, 14000036159, 13889182405, 13777717037, 13665635269, 13553020001,
  13439939606, 13326212739, 13211849007, 13096828126, 12981144589, 12864808177, 12747797796, 12630107646, 12511826837, 12392854170,
  12273183457, 12152808415, 12031722599, 11909919446, 11787392270, 11664151362, 11540172550, 11415448705, 11289972502, 11163754487,
  11036768970, 10909008152, 10780482732, 10651165762, 10521106424, 10390257849, 10258591770, 10126099171, 9992770762, 9858597035,
  9723589087, 9587715993, 9450967459, 9313332931, 9174801513, 9035384502, 8895047868, 8753779739, 8611567910, 8468434105,
  8324349155, 8179247659, 8033170145, 7886090119, 7737970446, 7588836961, 7438629481, 7287383405, 7135024311, 6981573373,
  6827001770, 6671288649, 6514418068, 6356365719, 6197106089, 6036620242, 5874884503, 5711874329, 5547565950, 5381927005,
  5214953405, 5046589762, 4876804186, 4705563053, 4532830557, 4358568426, 4182736795, 4005292016, 3826188561, 3645376978,
  3462815695, 3278432709, 3092166062, 2903948547, 2713706438, 2521358809, 2326816959, 2129982002, 1930747986, 1728983339,
  1524546500, 1317274598, 1106977025, 893429827, 676359196, 455429771, 230213924, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 577 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 447 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100068009 100843730 1000000 tailC_130_1024 447 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 300706128234 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    300706128234 * 775721 ^ 100 ≤ 3 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 577, (runPrimalTours 577 130 1024 100 (gsInitList180 577)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 577) (b := 130) (epsP := 1024) (s_sub_b := 447) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100068009) (bp := 100843730) (p := 775721) (q := 1000000)
    (D := 1000000000) (A := 300706128234) (B := 3) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 577 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 408) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 577 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 407) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 577 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 406) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 577 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 405) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 577 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 405) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 577 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 577 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 577 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 577 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 577 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 577 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 577 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 577 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 171912263 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 577 W14_D_FIN W14_EPS_172 (runCone 577 w14OuterCone c172_out) = 171912263 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 171912263 D24 (1679028 * 1679028) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 577 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 577 577 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 577 577 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 577, (gsSchedUQ24_180 577 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 577 w14OuterStages = (runPrimalTours 577 172 W14_EPS_172 21 (runPrimalTours 577 171 W14_EPS_172 3 (runPrimalTours 577 170 W14_EPS_172 3 (runPrimalTours 577 169 W14_EPS_172 3 (runPrimalTours 577 130 W14_EPS_PRE 100 (gsInitList180 577)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 577 w14OuterStages = (runPrimalTours 577 172 44000 21 (runPrimalTours 577 171 44000 3 (runPrimalTours 577 170 44000 3 (runPrimalTours 577 169 44000 3 (runPrimalTours 577 130 1024 100 (gsInitList180 577)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 577, (runPrimalTours 577 169 44000 3 (runPrimalTours 577 130 1024 100 (gsInitList180 577))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 577, (runPrimalTours 577 170 44000 3 (runPrimalTours 577 169 44000 3 (runPrimalTours 577 130 1024 100 (gsInitList180 577)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 577, (runPrimalTours 577 171 44000 3 (runPrimalTours 577 170 44000 3 (runPrimalTours 577 169 44000 3 (runPrimalTours 577 130 1024 100 (gsInitList180 577))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 577 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 577) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 577) (le_refl 577)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 577) (le_refl 577)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 171912263 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 577 W14_D_FIN W14_EPS_172
            (runCone 577 w14OuterCone (gsSchedUQ24_180 577 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 577 W14_D_FIN W14_EPS_172 (runCone 577 w14OuterCone c172_out) := hmono_n
      _ = 171912263 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((171912263 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1679028 * 1679028 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
