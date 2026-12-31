import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 585` Hermite Multiplier (`gamma = 1800453 / 10000 = 180.045300`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x4 -> 170x2 -> 171x4 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `174255149` (`gamma_exact = 180.045236 <= 180.045300`).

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
def W14_GAMMA_NUM : Nat := 1800453
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 4 W14_EPS_172
  , .primal 170 2 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 20 W14_EPS_172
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
[0, 1475118592, 2945185408, 4410200448, 5870163712, 7325075200, 8774934912, 10219742848, 11659499008, 13094203392,
  14523856000, 15948456832, 17368005888, 18782503168, 20191948672, 21596342400, 22995684352, 24389974528, 25779212928, 27163399552,
  28542534400, 29916617472, 31285648768, 32649628288, 34008556032, 35362432000, 36711256192, 38055028608, 39393749248, 40727418112,
  42056035200, 43379600512, 44698114048, 46011575808, 47319985792, 48623344000, 49921650432, 51214905088, 52503107968, 53786259072,
  55064358400, 56337405952, 57605401728, 58868345728, 60126237952, 61379078400, 62626867072, 63869603968, 65107289088, 66339922432,
  67567504000, 68790033792, 70007511808, 71219938048, 72427312512, 73629635200, 74826906112, 76019125248, 77206292608, 78388408192,
  79565472000, 80737484032, 81904444288, 83066352768, 84223209472, 85375014400, 86521767552, 87663468928, 88800118528, 89931716352,
  91058262400, 92179756672, 93296199168, 94407589888, 95513928832, 96615216000, 97711451392, 98802635008, 99888766848, 100969846912,
  102045875200, 103116851712, 104182776448, 105243649408, 106299470592, 107350240000, 108395957632, 109436623488, 110472237568, 111502799872,
  112528310400, 113548769152, 114564176128, 115574531328, 116579834752, 117580086400, 118575286272, 119565434368, 120550530688, 121530575232,
  122505568000, 123475508992, 124440398208, 125400235648, 126355021312, 127304755200, 128249437312, 129189067648, 130123646208, 131053172992,
  131977648000, 132897071232, 133811442688, 134720762368, 135625030272, 136524246400, 137418410752, 138307523328, 139191584128, 140070593152,
  140944550400, 141813455872, 142677309568, 143536111488, 144389861632, 145238560000, 146082206592, 146920801408, 147754344448, 148582835712,
  149406275200, 150224662912, 151037998848, 151846283008, 152649515392, 153447696000, 154240824832, 155028901888, 155811927168, 156589900672,
  157362822400, 158130692352, 158893510528, 159651276928, 160403991552, 161151654400, 161894265472, 162631824768, 163364332288, 164091788032,
  164814192000, 165531544192, 166243844608, 166951093248, 167653290112, 168350435200, 169042528512, 169729570048, 170411559808, 171088497792,
  171760384000, 172427218432, 173089001088, 173745731968, 174397411072, 175044038400, 175685613952, 176322137728, 176953609728, 177580029952,
  178201398400, 178817715072, 179428979968, 180035193088, 180636354432, 181232464000, 181823521792, 182409527808, 182990482048, 183566384512,
  184137235200, 184703034112, 185263781248, 185819476608, 186370120192, 186915712000, 187456252032, 187991740288, 188522176768, 189047561472,
  189567894400, 190083175552, 190593404928, 191098582528, 191598708352, 192093782400, 192583804672, 193068775168, 193548693888, 194023560832,
  194493376000, 194958139392, 195417851008, 195872510848, 196322118912, 196766675200, 197206179712, 197640632448, 198070033408, 198494382592,
  198913680000, 199327925632, 199737119488, 200141261568, 200540351872, 200934390400, 201323377152, 201707312128, 202086195328, 202460026752,
  202828806400, 203192534272, 203551210368, 203904834688, 204253407232, 204596928000, 204935396992, 205268814208, 205597179648, 205920493312,
  206238755200, 206551965312, 206860123648, 207163230208, 207461284992, 207754288000, 208042239232, 208325138688, 208602986368, 208875782272,
  209143526400, 209406218752, 209663859328, 209916448128, 210163985152, 210406470400, 210643903872, 210876285568, 211103615488, 211325893632,
  211543120000, 211755294592, 211962417408, 212164488448, 212361507712, 212553475200, 212740390912, 212922254848, 213099067008, 213270827392,
  213437536000, 213599192832, 213755797888, 213907351168, 214053852672, 214195302400, 214331700352, 214463046528, 214589340928, 214710583552,
  214826774400, 214937913472, 215044000768, 215145036288, 215241020032, 215331952000, 215417832192, 215498660608, 215574437248, 215645162112,
  215710835200, 215771456512, 215827026048, 215877543808, 215923009792, 215963424000, 215998786432, 216029097088, 216054355968, 216074563072,
  216089718400, 216099821952, 216104873728, 216104873728, 216099821952, 216089718400, 216074563072, 216054355968, 216029097088, 215998786432,
  215963424000, 215923009792, 215877543808, 215827026048, 215771456512, 215710835200, 215645162112, 215574437248, 215498660608, 215417832192,
  215331952000, 215241020032, 215145036288, 215044000768, 214937913472, 214826774400, 214710583552, 214589340928, 214463046528, 214331700352,
  214195302400, 214053852672, 213907351168, 213755797888, 213599192832, 213437536000, 213270827392, 213099067008, 212922254848, 212740390912,
  212553475200, 212361507712, 212164488448, 211962417408, 211755294592, 211543120000, 211325893632, 211103615488, 210876285568, 210643903872,
  210406470400, 210163985152, 209916448128, 209663859328, 209406218752, 209143526400, 208875782272, 208602986368, 208325138688, 208042239232,
  207754288000, 207461284992, 207163230208, 206860123648, 206551965312, 206238755200, 205920493312, 205597179648, 205268814208, 204935396992,
  204596928000, 204253407232, 203904834688, 203551210368, 203192534272, 202828806400, 202460026752, 202086195328, 201707312128, 201323377152,
  200934390400, 200540351872, 200141261568, 199737119488, 199327925632, 198913680000, 198494382592, 198070033408, 197640632448, 197206179712,
  196766675200, 196322118912, 195872510848, 195417851008, 194958139392, 194493376000, 194023560832, 193548693888, 193068775168, 192583804672,
  192093782400, 191598708352, 191098582528, 190593404928, 190083175552, 189567894400, 189047561472, 188522176768, 187991740288, 187456252032,
  186915712000, 186370120192, 185819476608, 185263781248, 184703034112, 184137235200, 183566384512, 182990482048, 182409527808, 181823521792,
  181232464000, 180636354432, 180035193088, 179428979968, 178817715072, 178201398400, 177580029952, 176953609728, 176322137728, 175685613952,
  175044038400, 174397411072, 173745731968, 173089001088, 172427218432, 171760384000, 171088497792, 170411559808, 169729570048, 169042528512,
  168350435200, 167653290112, 166951093248, 166243844608, 165531544192, 164814192000, 164091788032, 163364332288, 162631824768, 161894265472,
  161151654400, 160403991552, 159651276928, 158893510528, 158130692352, 157362822400, 156589900672, 155811927168, 155028901888, 154240824832,
  153447696000, 152649515392, 151846283008, 151037998848, 150224662912, 149406275200, 148582835712, 147754344448, 146920801408, 146082206592,
  145238560000, 144389861632, 143536111488, 142677309568, 141813455872, 140944550400, 140070593152, 139191584128, 138307523328, 137418410752,
  136524246400, 135625030272, 134720762368, 133811442688, 132897071232, 131977648000, 131053172992, 130123646208, 129189067648, 128249437312,
  127304755200, 126355021312, 125400235648, 124440398208, 123475508992, 122505568000, 121530575232, 120550530688, 119565434368, 118575286272,
  117580086400, 116579834752, 115574531328, 114564176128, 113548769152, 112528310400, 111502799872, 110472237568, 109436623488, 108395957632,
  107350240000, 106299470592, 105243649408, 104182776448, 103116851712, 102045875200, 100969846912, 99888766848, 98802635008, 97711451392,
  96615216000, 95513928832, 94407589888, 93296199168, 92179756672, 91058262400, 89931716352, 88800118528, 87663468928, 86521767552,
  85375014400, 84223209472, 83066352768, 81904444288, 80737484032, 79565472000, 78388408192, 77206292608, 76019125248, 74826906112,
  73629635200, 72427312512, 71219938048, 70007511808, 68790033792, 67567504000, 66339922432, 65107289088, 63869603968, 62626867072,
  61379078400, 60126237952, 58868345728, 57605401728, 56337405952, 55064358400, 53786259072, 52503107968, 51214905088, 49921650432,
  48623344000, 47319985792, 46011575808, 44698114048, 43379600512, 42056035200, 40727418112, 39393749248, 38055028608, 36711256192,
  35362432000, 34008556032, 32649628288, 31285648768, 29916617472, 28542534400, 27163399552, 25779212928, 24389974528, 22995684352,
  21596342400, 20191948672, 18782503168, 17368005888, 15948456832, 14523856000, 13094203392, 11659499008, 10219742848, 8774934912,
  7325075200, 5870163712, 4410200448, 2945185408, 1475118592, 0]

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
[0, 211070100, 421420618, 631051554, 839962908, 1048154682, 1255626877, 1462379494, 1668412535, 1873726002,
  2078319897, 2282194223, 2485348982, 2687784178, 2889499814, 3090495894, 3290772422, 3490329402, 3689166838, 3887284735,
  4084683099, 4281361934, 4477321246, 4672561041, 4867081325, 5060882104, 5253963385, 5446325174, 5637967479, 5828890306,
  6019093663, 6208577557, 6397341996, 6585386987, 6772712538, 6959318657, 7145205353, 7330372633, 7514820505, 7698548977,
  7881558058, 8063847755, 8245418077, 8426269031, 8606400625, 8785812867, 8964505764, 9142479323, 9319733551, 9496268455,
  9672084041, 9847180314, 10021557280, 10195214944, 10368153311, 10540372384, 10711872166, 10882652660, 11052713867, 11222055788,
  11390678423, 11558581771, 11725765830, 11892230597, 12057976068, 12223002236, 12387309095, 12550896636, 12713764848, 12875913720,
  13037343238, 13198053386, 13358044149, 13517315509, 13675867447, 13833699944, 13990812979, 14147206532, 14302880581, 14457835104,
  14612070079, 14765585484, 14918381296, 15070457493, 15221814052, 15372450952, 15522368170, 15671565685, 15820043475, 15967801520,
  16114839800, 16261158296, 16406756989, 16551635862, 16695794897, 16839234078, 16981953391, 17123952821, 17265232355, 17405791982,
  17545631690, 17684751471, 17823151316, 17960831218, 18097791171, 18234031171, 18369551214, 18504351300, 18638431427, 18771791597,
  18904431813, 19036352078, 19167552398, 19298032780, 19427793233, 19556833767, 19685154394, 19812755127, 19939635980, 20065796970,
  20191238114, 20315959432, 20439960944, 20563242671, 20685804638, 20807646868, 20928769388, 21049172224, 21168855405, 21287818960,
  21406062920, 21523587316, 21640392181, 21756477549, 21871843454, 21986489931, 22100417017, 22213624748, 22326113162, 22437882296,
  22548932190, 22659262882, 22768874412, 22877766820, 22985940145, 23093394427, 23200129706, 23306146022, 23411443415, 23516021924,
  23619881587, 23723022444, 23825444532, 23927147888, 24028132548, 24128398548, 24227945922, 24326774702, 24424884920, 24522276606,
  24618949789, 24714904495, 24810140748, 24904658571, 24998457984, 25091539005, 25183901649, 25275545928, 25366471851, 25456679424,
  25546168650, 25634939528, 25722992053, 25810326216, 25896942003, 25982839397, 26068018375, 26152478909, 26236220967, 26319244509,
  26401549491, 26483135861, 26564003562, 26644152529, 26723582690, 26802293965, 26880286266, 26957559495, 27034113546, 27109948304,
  27185063642, 27259459423, 27333135497, 27406091704, 27478327869, 27549843803, 27620639302, 27690714146, 27760068097, 27828700934,
  27896612455, 27963802476, 28030270829, 28096017360, 28161041934, 28225344434, 28288924755, 28351782806, 28413918511, 28475331807,
  28536022647, 28595990995, 28655236828, 28713760137, 28771560924, 28828639203, 28884994998, 28940628346, 28995539293, 29049727896,
  29103194222, 29155938346, 29207960353, 29259260337, 29309838400, 29359694652, 29408829211, 29457242201, 29504933754, 29551904008,
  29598153108, 29643681204, 29688488453, 29732575015, 29775941056, 29818586746, 29860512259, 29901717774, 29942203471, 29981969541,
  30021016185, 30059343607, 30096952012, 30133841605, 30170012592, 30205465179, 30240199572, 30274215977, 30307514603, 30340095657,
  30371959346, 30403105874, 30433535441, 30463248245, 30492244480, 30520524338, 30548088006, 30574935668, 30601067501, 30626483679,
  30651184370, 30675169735, 30698439932, 30720995110, 30742835415, 30763960986, 30784371954, 30804068442, 30823050563, 30841318422,
  30858872113, 30875711722, 30891837323, 30907248979, 30921946741, 30935930649, 30949200731, 30961757001, 30973599460, 30984728096,
  30995142883, 31004843779, 31013830725, 31022103648, 31029662456, 31036507040, 31042637273, 31048053009, 31052754083, 31056740308,
  31060011477, 31062567361, 31064407708, 31065532243, 31065940666, 31065632651, 31064607847, 31062865873, 31060406321, 31057228754,
  31053332703, 31048717669, 31043383117, 31037328478, 31030553146, 31023056476, 31014837784, 31005896342, 30996231380, 30985842080,
  30974727578, 30962886956, 30950319243, 30937023411, 30922998370, 30908242967, 30892755979, 30876536111, 30859581988, 30841892150,
  30823465047, 30804299027, 30784392329, 30763743072, 30742349238, 30720208659, 30697318990, 30673677676, 30649286841, 30624148652,
  30598265157, 30571638242, 30544269840, 30516161848, 30487316844, 30457736046, 30427421281, 30396374338, 30364596969, 30332090889,
  30298857775, 30264899267, 30230216968, 30194812398, 30158687085, 30121842519, 30084280152, 30046001399, 30007007637, 29967300157,
  29926880259, 29885749207, 29843908224, 29801358496, 29758101120, 29714137204, 29669467817, 29624093989, 29578016711, 29531236932,
  29483755564, 29435573477, 29386691447, 29337110264, 29286830677, 29235853393, 29184179078, 29131808355, 29078742482, 29024983232,
  28970530969, 28915386130, 28859548990, 28803019782, 28745798811, 28687886218, 28629282098, 28569987231, 28510001613, 28449325192,
  28387957869, 28325899494, 28263149870, 28199708750, 28135575967, 28070751169, 28005233954, 27939023865, 27872120530, 27804523384,
  27736231804, 27667245255, 27597563000, 27527184685, 27456109598, 27384336816, 27311865354, 27238694162, 27164822126, 27090248225,
  27014971210, 26938989761, 26862302487, 26784907924, 26706804707, 26627991220, 26548465767, 26468226573, 26387272042, 26305600367,
  26223209253, 26140096733, 26056260651, 25971698584, 25886408326, 25800387224, 25713632919, 25626142498, 25537913233, 25448942195,
  25359226319, 25268762439, 25177547229, 25085577190, 24992848707, 24899358010, 24805101169, 24710074102, 24614272511, 24517692099,
  24420328176, 24322175844, 24223229984, 24123485242, 24022936011, 23921576422, 23819400315, 23716401228, 23612572370, 23507906683,
  23402396611, 23296034180, 23188810961, 23080718026, 22971745894, 22861884478, 22751123008, 22639449987, 22526852997, 22413318632,
  22298832341, 22183378227, 22066938804, 21949494631, 21831023864, 21711501592, 21590898119, 21469818997, 21348272150, 21226244197,
  21103716155, 20980695965, 20857180746, 20733261194, 20608763009, 20483766476, 20358268584, 20232266279, 20105756467, 19978736009,
  19851201724, 19723150385, 19594572817, 19465471608, 19335843390, 19205684745, 19074992206, 18943762254, 18811985126, 18679663395,
  18546793380, 18413371355, 18279393512, 18144849529, 18009741965, 17874066856, 17737820146, 17600997727, 17463595424, 17325608993,
  17187034119, 17047859487, 16908087570, 16767713830, 16626733648, 16485142325, 16342935078, 16200194814, 16056989912, 15913139032,
  15768651787, 15623507898, 15477701865, 15331243475, 15184111640, 15036300566, 14887899370, 14738806860, 14589016855, 14438523079,
  14287319095, 14135398347, 13982754157, 13829396823, 13675302183, 13520463115, 13364872302, 13208540300, 13051441429, 12893567898,
  12734930416, 12575502045, 12415331978, 12254373356, 12092597923, 11929996674, 11766560332, 11602279400, 11437164987, 11271186183,
  11104332707, 10936594017, 10767959234, 10598439668, 10428001306, 10256632292, 10084320437, 9911087483, 9736904279, 9561705443,
  9385531524, 9208356048, 9030141901, 8850914942, 8670615011, 8489277533, 8306828111, 8123287947, 7938628249, 7752828194,
  7565871873, 7377735012, 7188392133, 6997824340, 6806007998, 6612918607, 6418532443, 6222817196, 6025768828, 5827332009,
  5627474910, 5426163973, 5223363464, 5019035188, 4813139365, 4605632441, 4396468989, 4185599672, 3972983042, 3758547237,
  3542230457, 3323965674, 3103679367, 2881290846, 2656711685, 2429843323, 2200580200, 1968791221, 1734335422, 1497050699,
  1256747467, 1013203206, 766146255, 515244835, 260078480, 0]

private def eVec130 : List Nat :=
[0, 7563212, 15106879, 22630822, 30134865, 37618832, 45082546, 52525836, 59948527, 67350448,
  74731428, 82091297, 89429887, 96747031, 104042562, 111316315, 118568125, 125797830, 133005267, 140190275,
  147352695, 154492369, 161609137, 168702844, 175773334, 182820453, 189844048, 196843967, 203820058, 210772172,
  217700159, 224603873, 231483166, 238337894, 245167911, 251973075, 258753243, 265508274, 272238029, 278942369,
  285621155, 292274252, 298901524, 305502837, 312078057, 318627052, 325149692, 331645847, 338115387, 344558185,
  350974115, 357363051, 363724868, 370059445, 376366658, 382646387, 388898512, 395122914, 401319475, 407488079,
  413628611, 419740956, 425825002, 431880635, 437907745, 443906223, 449875959, 455816846, 461728776, 467611646,
  473465350, 479289785, 485084848, 490850440, 496586460, 502292809, 507969389, 513616105, 519232861, 524819562,
  530376116, 535902431, 541398416, 546863981, 552299039, 557703502, 563077284, 568420300, 573732467, 579013702,
  584263924, 589483052, 594671009, 599827715, 604953095, 610047073, 615109575, 620140529, 625139861, 630107502,
  635043382, 639947434, 644819589, 649659782, 654467949, 659244025, 663987949, 668699660, 673379097, 678026202,
  682640917, 687223186, 691772954, 696290166, 700774769, 705226712, 709645944, 714032416, 718386080, 722706887,
  726994794, 731249753, 735471723, 739660660, 743816523, 747939271, 752028866, 756085270, 760108445, 764098356,
  768054968, 771978248, 775868163, 779724682, 783547774, 787337411, 791093564, 794816206, 798505311, 802160855,
  805782814, 809371165, 812925887, 816446958, 819934359, 823388072, 826808079, 830194364, 833546911, 836865706,
  840150735, 843401987, 846619449, 849803112, 852952966, 856069002, 859151214, 862199594, 865214138, 868194840,
  871141697, 874054708, 876933869, 879779180, 882590642, 885368255, 888112022, 890821946, 893498030, 896140280,
  898748700, 901323299, 903864082, 906371060, 908844239, 911283632, 913689248, 916061101, 918399201, 920703563,
  922974201, 925211131, 927414367, 929583928, 931719830, 933822093, 935890735, 937925776, 939927237, 941895140,
  943829507, 945730361, 947597726, 949431627, 951232088, 952999137, 954732800, 956433104, 958100078, 959733751,
  961334156, 962901324, 964435290, 965936090, 967403761, 968838342, 970239871, 971608392, 972943946, 974246576,
  975516329, 976753251, 977957389, 979128792, 980267510, 981373594, 982447097, 983488072, 984496573, 985472657,
  986416381, 987327800, 988206976, 989053967, 989868834, 990651639, 991402445, 992121315, 992808314, 993463507,
  994086961, 994678743, 995238921, 995767563, 996264740, 996730522, 997164980, 997568186, 997940213, 998281134,
  998591024, 998869958, 999118010, 999335258, 999521778, 999677648, 999802945, 999897750, 999962140, 999996197,
  1000000000, 999973631, 999917171, 999830702, 999714308, 999568071, 999392075, 999186404, 998951143, 998686377,
  998392191, 998068671, 997715904, 997333976, 996922974, 996482987, 996014102, 995516407, 994989991, 994434943,
  993851353, 993239309, 992598901, 991930221, 991233359, 990508404, 989755450, 988974585, 988165904, 987329496,
  986465455, 985573872, 984654840, 983708452, 982734801, 981733980, 980706081, 979651199, 978569427, 977460859,
  976325589, 975163711, 973975319, 972760507, 971519370, 970252002, 968958499, 967638954, 966293463, 964922120,
  963525021, 962102261, 960653934, 959180136, 957680962, 956156508, 954606868, 953032138, 951432414, 949807791,
  948158363, 946484227, 944785478, 943062212, 941314523, 939542507, 937746259, 935925876, 934081451, 932213080,
  930320859, 928404883, 926465246, 924502044, 922515371, 920505323, 918471995, 916415481, 914335959, 912233607,
  910108600, 907961112, 905791317, 903599386, 901385489, 899149795, 896892472, 894613687, 892313603, 889992386,
  887650197, 885287199, 882903551, 880499411, 878074939, 875630289, 873165617, 870681078, 868176824, 865653006,
  863109776, 860547282, 857965673, 855365096, 852745696, 850107619, 847451008, 844776006, 842082753, 839371392,
  836642060, 833894896, 831130037, 828347620, 825547779, 822730649, 819896362, 817045051, 814176846, 811291877,
  808390274, 805472163, 802537673, 799586930, 796620057, 793637180, 790638421, 787623903, 784593747, 781548072,
  778487000, 775410647, 772319132, 769212570, 766091079, 762954772, 759803764, 756638168, 753458095, 750263658,
  747054967, 743832131, 740595260, 737344460, 734079840, 730801506, 727509563, 724204116, 720885268, 717553124,
  714207784, 710849351, 707477926, 704093607, 700696495, 697286688, 693864283, 690429378, 686982069, 683522450,
  680050617, 676566664, 673070683, 669562768, 666043010, 662511500, 658968329, 655413587, 651847361, 648269742,
  644680816, 641080670, 637469391, 633847064, 630213774, 626569606, 622914644, 619248969, 615572665, 611885814,
  608188497, 604480793, 600762784, 597034548, 593296163, 589547709, 585789262, 582020900, 578242698, 574454733,
  570657079, 566849811, 563033002, 559206728, 555371059, 551526068, 547671828, 543808409, 539935881, 536054316,
  532163782, 528264348, 524356083, 520439055, 516513332, 512578979, 508636064, 504693149, 500750234, 496807319,
  492864404, 488921489, 484978574, 481035659, 477092744, 473149829, 469206914, 465263999, 461321084, 457378169,
  453435254, 449492339, 445549424, 441606509, 437663594, 433720679, 429777764, 425834849, 421891934, 417949019,
  414006104, 410063189, 406120274, 402177359, 398234444, 394291529, 390348614, 386405699, 382462784, 378519869,
  374576954, 370634039, 366691124, 362748209, 358805294, 354862379, 350919464, 346976549, 343033634, 339090719,
  335147804, 331204889, 327261974, 323319059, 319376144, 315433229, 311490314, 307547399, 303604484, 299661569,
  295718654, 291775739, 287832824, 283889909, 279946994, 276004079, 272061164, 268118249, 264175334, 260232419,
  256289504, 252346589, 248403674, 244460759, 240517844, 236574929, 232632014, 228689099, 224746184, 220803269,
  216860354, 212917439, 208974524, 205031609, 201088694, 197145779, 193202864, 189259949, 185317034, 181374119,
  177431204, 173488289, 169545374, 165602459, 161659544, 157716629, 153773714, 149830799, 145887884, 141944969,
  138002054, 134059139, 130116224, 126173309, 122230394, 118287479, 114344564, 110401648, 106458732, 102515816,
  98572900, 94629984, 90687068, 86744152, 82801236, 78858320, 74915404, 70972488, 67029572, 63086656,
  59143740, 55200824, 51257908, 47314992, 43372076, 39429160, 35486244, 31543328, 27600412, 23657496,
  19714580, 15771664, 11828748, 7885832, 3942916, 0]

private def u130 : List Nat :=
[0, 211070101, 421420619, 631051555, 839962909, 1048154683, 1255626878, 1462379495, 1668412536, 1873726003,
  2078319898, 2282194224, 2485348983, 2687784179, 2889499815, 3090495895, 3290772423, 3490329403, 3689166839, 3887284736,
  4084683100, 4281361935, 4477321247, 4672561043, 4867081327, 5060882106, 5253963387, 5446325176, 5637967481, 5828890308,
  6019093665, 6208577559, 6397341998, 6585386989, 6772712540, 6959318659, 7145205355, 7330372635, 7514820507, 7698548979,
  7881558060, 8063847757, 8245418079, 8426269033, 8606400627, 8785812869, 8964505766, 9142479325, 9319733554, 9496268458,
  9672084044, 9847180317, 10021557283, 10195214947, 10368153314, 10540372387, 10711872169, 10882652663, 11052713870, 11222055791,
  11390678426, 11558581774, 11725765833, 11892230600, 12057976071, 12223002239, 12387309098, 12550896639, 12713764851, 12875913723,
  13037343241, 13198053389, 13358044152, 13517315512, 13675867450, 13833699948, 13990812983, 14147206536, 14302880585, 14457835108,
  14612070083, 14765585488, 14918381300, 15070457497, 15221814056, 15372450956, 15522368174, 15671565689, 15820043479, 15967801524,
  16114839804, 16261158300, 16406756993, 16551635866, 16695794901, 16839234082, 16981953395, 17123952825, 17265232359, 17405791986,
  17545631694, 17684751475, 17823151320, 17960831222, 18097791175, 18234031175, 18369551218, 18504351305, 18638431432, 18771791602,
  18904431818, 19036352083, 19167552403, 19298032785, 19427793238, 19556833772, 19685154399, 19812755132, 19939635985, 20065796975,
  20191238119, 20315959437, 20439960949, 20563242676, 20685804643, 20807646873, 20928769393, 21049172229, 21168855410, 21287818965,
  21406062925, 21523587321, 21640392186, 21756477554, 21871843459, 21986489936, 22100417022, 22213624753, 22326113167, 22437882301,
  22548932195, 22659262887, 22768874417, 22877766825, 22985940150, 23093394432, 23200129711, 23306146027, 23411443421, 23516021930,
  23619881593, 23723022450, 23825444538, 23927147894, 24028132554, 24128398554, 24227945928, 24326774708, 24424884926, 24522276612,
  24618949795, 24714904501, 24810140754, 24904658577, 24998457990, 25091539011, 25183901655, 25275545934, 25366471857, 25456679430,
  25546168656, 25634939534, 25722992059, 25810326222, 25896942009, 25982839403, 26068018381, 26152478915, 26236220973, 26319244515,
  26401549497, 26483135867, 26564003568, 26644152535, 26723582696, 26802293971, 26880286272, 26957559501, 27034113552, 27109948310,
  27185063648, 27259459429, 27333135503, 27406091710, 27478327875, 27549843809, 27620639308, 27690714152, 27760068103, 27828700940,
  27896612461, 27963802482, 28030270835, 28096017366, 28161041940, 28225344440, 28288924761, 28351782812, 28413918517, 28475331813,
  28536022653, 28595991001, 28655236834, 28713760143, 28771560930, 28828639209, 28884995004, 28940628352, 28995539299, 29049727902,
  29103194228, 29155938352, 29207960359, 29259260343, 29309838406, 29359694658, 29408829217, 29457242207, 29504933760, 29551904014,
  29598153114, 29643681210, 29688488459, 29732575021, 29775941062, 29818586752, 29860512265, 29901717780, 29942203477, 29981969547,
  30021016191, 30059343613, 30096952018, 30133841611, 30170012598, 30205465185, 30240199578, 30274215983, 30307514609, 30340095663,
  30371959352, 30403105880, 30433535447, 30463248251, 30492244486, 30520524344, 30548088012, 30574935674, 30601067507, 30626483685,
  30651184376, 30675169741, 30698439938, 30720995116, 30742835421, 30763960992, 30784371960, 30804068448, 30823050569, 30841318428,
  30858872119, 30875711728, 30891837329, 30907248985, 30921946747, 30935930655, 30949200737, 30961757007, 30973599466, 30984728102,
  30995142889, 31004843785, 31013830731, 31022103654, 31029662462, 31036507046, 31042637279, 31048053015, 31052754089, 31056740314,
  31060011483, 31062567367, 31064407714, 31065532249, 31065940672, 31065632657, 31064607853, 31062865879, 31060406327, 31057228760,
  31053332709, 31048717675, 31043383123, 31037328484, 31030553152, 31023056482, 31014837790, 31005896348, 30996231386, 30985842086,
  30974727584, 30962886962, 30950319249, 30937023417, 30922998376, 30908242973, 30892755985, 30876536117, 30859581994, 30841892156,
  30823465053, 30804299033, 30784392335, 30763743078, 30742349244, 30720208665, 30697318996, 30673677682, 30649286847, 30624148658,
  30598265163, 30571638248, 30544269846, 30516161854, 30487316850, 30457736052, 30427421287, 30396374344, 30364596975, 30332090895,
  30298857781, 30264899273, 30230216974, 30194812404, 30158687091, 30121842525, 30084280158, 30046001405, 30007007643, 29967300163,
  29926880265, 29885749213, 29843908230, 29801358502, 29758101126, 29714137210, 29669467823, 29624093995, 29578016717, 29531236938,
  29483755570, 29435573483, 29386691452, 29337110269, 29286830682, 29235853398, 29184179083, 29131808360, 29078742487, 29024983237,
  28970530974, 28915386135, 28859548995, 28803019787, 28745798816, 28687886223, 28629282103, 28569987236, 28510001618, 28449325197,
  28387957874, 28325899499, 28263149875, 28199708755, 28135575972, 28070751174, 28005233959, 27939023870, 27872120535, 27804523389,
  27736231809, 27667245260, 27597563005, 27527184690, 27456109603, 27384336821, 27311865359, 27238694167, 27164822131, 27090248230,
  27014971215, 26938989766, 26862302492, 26784907929, 26706804712, 26627991225, 26548465772, 26468226578, 26387272047, 26305600372,
  26223209258, 26140096738, 26056260656, 25971698589, 25886408330, 25800387228, 25713632923, 25626142502, 25537913237, 25448942199,
  25359226323, 25268762443, 25177547233, 25085577194, 24992848711, 24899358014, 24805101173, 24710074106, 24614272515, 24517692103,
  24420328180, 24322175848, 24223229988, 24123485246, 24022936015, 23921576426, 23819400319, 23716401232, 23612572374, 23507906687,
  23402396615, 23296034184, 23188810965, 23080718030, 22971745898, 22861884482, 22751123012, 22639449991, 22526853001, 22413318636,
  22298832345, 22183378231, 22066938808, 21949494635, 21831023868, 21711501596, 21590898123, 21469819001, 21348272154, 21226244200,
  21103716158, 20980695968, 20857180749, 20733261197, 20608763012, 20483766479, 20358268587, 20232266282, 20105756470, 19978736012,
  19851201727, 19723150388, 19594572820, 19465471611, 19335843393, 19205684748, 19074992209, 18943762257, 18811985129, 18679663398,
  18546793383, 18413371358, 18279393515, 18144849532, 18009741968, 17874066859, 17737820149, 17600997730, 17463595427, 17325608996,
  17187034122, 17047859490, 16908087573, 16767713833, 16626733651, 16485142328, 16342935081, 16200194817, 16056989915, 15913139035,
  15768651790, 15623507900, 15477701867, 15331243477, 15184111642, 15036300568, 14887899372, 14738806862, 14589016857, 14438523081,
  14287319097, 14135398349, 13982754159, 13829396825, 13675302185, 13520463117, 13364872304, 13208540302, 13051441431, 12893567900,
  12734930418, 12575502047, 12415331980, 12254373358, 12092597925, 11929996676, 11766560334, 11602279402, 11437164989, 11271186185,
  11104332709, 10936594019, 10767959236, 10598439670, 10428001308, 10256632294, 10084320439, 9911087485, 9736904281, 9561705445,
  9385531526, 9208356050, 9030141903, 8850914943, 8670615012, 8489277534, 8306828112, 8123287948, 7938628250, 7752828195,
  7565871874, 7377735013, 7188392134, 6997824341, 6806007999, 6612918608, 6418532444, 6222817197, 6025768829, 5827332010,
  5627474911, 5426163974, 5223363465, 5019035189, 4813139366, 4605632442, 4396468990, 4185599673, 3972983043, 3758547238,
  3542230458, 3323965675, 3103679368, 2881290847, 2656711686, 2429843324, 2200580201, 1968791222, 1734335423, 1497050700,
  1256747468, 1013203207, 766146256, 515244836, 260078481, 0]

private def c169_out : List Nat :=
[0, 185310580, 369992950, 554046952, 737472428, 920269224, 1102437186, 1283976162, 1464886003, 1645166559,
  1824817684, 2003839233, 2182231061, 2359993026, 2537124987, 2713626805, 2889498341, 3064739458, 3239350021, 3413329894,
  3586678945, 3759397041, 3931484052, 4102939847, 4273764297, 4443957274, 4613518651, 4782448301, 4950746098, 5118411918,
  5285445636, 5451847129, 5617616273, 5782752946, 5947257026, 6111128390, 6274366917, 6436972486, 6598944975, 6760284263,
  6920990229, 7081062751, 7240501708, 7399306978, 7557478439, 7715015969, 7871919445, 8028188743, 8183823738, 8338824306,
  8493190321, 8646921655, 8800018181, 8952479769, 9104306289, 9255497608, 9406053593, 9555974109, 9705259018, 9853908182,
  10001921459, 10149298706, 10296039776, 10442144522, 10587612792, 10732444431, 10876639283, 11020197187, 11163117979, 11305401490,
  11447047549, 11588055980, 11728426602, 11868159229, 12007253671, 12145709732, 12283527210, 12420705896, 12557245575, 12693146026,
  12828407017, 12963028311, 13097009680, 13230350910, 13363051802, 13495112168, 13626531830, 13757310621, 13887448383, 14016944970,
  14145800244, 14274014079, 14401586357, 14528516970, 14654805818, 14780452812, 14905457870, 15029820921, 15153541900, 15276620751,
  15399057427, 15520851888, 15642004103, 15762514047, 15882381703, 16001607062, 16120190124, 16238130894, 16355429385, 16472085616,
  16588099612, 16703471406, 16818201036, 16932288546, 17045733986, 17158537411, 17270698882, 17382218466, 17493096234, 17603332263,
  17712926634, 17821879433, 17930190752, 18037860687, 18144889338, 18251276809, 18357023207, 18462128647, 18566593244, 18670417118,
  18773600391, 18876143189, 18978045641, 19079307879, 19179930038, 19279912256, 19379254672, 19477957429, 19576020672, 19673444547,
  19770229203, 19866374790, 19961881460, 20056749366, 20150978664, 20244569509, 20337522058, 20429836469, 20521512900, 20612551509,
  20702952457, 20792715903, 20881842006, 20970330927, 21058182825, 21145397858, 21231976186, 21317917966, 21403223355, 21487892508,
  21571925581, 21655322730, 21738084116, 21820209897, 21901700230, 21982555269, 22062775165, 22142360066, 22221310119, 22299625465,
  22377306247, 22454352603, 22530764668, 22606542572, 22681686442, 22756196400, 22830072563, 22903315044, 22975923952, 23047899389,
  23119241454, 23189950238, 23260025829, 23329468308, 23398277750, 23466454224, 23533997794, 23600908518, 23667186447, 23732831625,
  23797844087, 23862223862, 23925970970, 23989085423, 24051567225, 24113416370, 24174632844, 24235216624, 24295167677, 24354485960,
  24413171419, 24471223992, 24528643605, 24585430172, 24641583597, 24697103771, 24751990572, 24806243866, 24859863507, 24912849334,
  24965201173, 25016918835, 25068002117, 25118450800, 25168264649, 25217443414, 25265986826, 25313894600, 25361166433, 25407802002,
  25453800965, 25499162960, 25543887605, 25587974496, 25631423206, 25674233284, 25716404256, 25757935621, 25798826853, 25839077396,
  25878686666, 25917654049, 25955978899, 25993660536, 26030698244, 26067091272, 26102838827, 26137940076, 26172394141, 26206200097,
  26239356968, 26271863723, 26303719275, 26334922470, 26365472087, 26395366828, 26424605310, 26453186053, 26481107468, 26508367834,
  26534968757, 26560912188, 26586200228, 26610834406, 26634816233, 26658147173, 26680828697, 26702862256, 26724249282, 26744991186,
  26765089333, 26784545097, 26803359829, 26821534863, 26839071511, 26855971040, 26872234670, 26887863656, 26902859286, 26917222720,
  26930955070, 26944057540, 26956531285, 26968377468, 26979597375, 26990192071, 27000162574, 27009509910, 27018235142, 27026339256,
  27033823217, 27040687970, 27046934439, 27052563529, 27057576154, 27061973207, 27065755530, 27068923945, 27071479284, 27073422358,
  27074754020, 27075475040, 27075586069, 27075087803, 27073980916, 27072266615, 27069945068, 27067016917, 27063482783, 27059343264,
  27054598938, 27049250360, 27043298062, 27036742555, 27029584293, 27021823741, 27013461342, 27004497517, 26994932663, 26984767154,
  26974001305, 26962635442, 26950669870, 26938104868, 26924940692, 26911177534, 26896815602, 26881855078, 26866296120, 26850138859,
  26833383401, 26816029827, 26798078192, 26779528483, 26760380702, 26740634824, 26720290797, 26699348541, 26677807949, 26655669404,
  26632933692, 26609600522, 26585669660, 26561140755, 26536013424, 26510287345, 26483962073, 26457037131, 26429512573, 26401387853,
  26372662391, 26343335575, 26313406757, 26282875254, 26251740349, 26220001389, 26187657582, 26154708098, 26121152069, 26086988695,
  26052217029, 26016836082, 25980844935, 25944242515, 25907028046, 25869200480, 25830758607, 25791701171, 25752026870, 25711734351,
  25670822337, 25629289374, 25587133956, 25544354523, 25500949461, 25456917232, 25412256105, 25366964290, 25321039934, 25274481325,
  25227286588, 25179453472, 25130979979, 25081863966, 25032103083, 24981695147, 24930637632, 24878928236, 24826564231, 24773543029,
  24719861888, 24665517958, 24610508312, 24554829897, 24498479526, 24441453920, 24383749678, 24325363274, 24266291064, 24206529232,
  24146073962, 24084921132, 24023066455, 23960505472, 23897233537, 23833245806, 23768537227, 23703102521, 23636936170, 23570032395,
  23502385207, 23433988225, 23364834741, 23294917686, 23224229600, 23152762585, 23080508268, 23007457738, 22933601511, 22858929380,
  22783430361, 22707092572, 22629903072, 22551847673, 22472910649, 22393074384, 22312318836, 22230619869, 22148531361, 22066113151,
  21983392485, 21900274942, 21816758719, 21732837727, 21648514391, 21563786852, 21478653230, 21393111624, 21307155727, 21220787990,
  21134006452, 21046809132, 20959194028, 20871154594, 20782684201, 20693789891, 20604478791, 20514730290, 20424537529, 20333917055,
  20242861977, 20151374834, 20059477315, 19967133645, 19874336680, 19781088912, 19687397768, 19593251043, 19498646307, 19403581092,
  19308052920, 19212059271, 19115602700, 19018680657, 18921285389, 18823414240, 18725069798, 18626249375, 18526960890, 18427190962,
  18326920603, 18226157753, 18124899527, 18023236619, 17920994725, 17818254128, 17715011813, 17611264725, 17507009765, 17402243792,
  17296963621, 17191166023, 17084841820, 16977993595, 16870617977, 16762711545, 16654270829, 16545292305, 16435766208, 16325695106,
  16215075314, 16103903103, 15992174660, 15879879660, 15767020658, 15653593685, 15539594682, 15425019536, 15309864067, 15194124027,
  15077795096, 14960865955, 14843339072, 14725209904, 14606473827, 14487126136, 14367162044, 14246664452, 14125701733, 14004092543,
  13881846488, 13758943283, 13635377423, 13511158688, 13386265984, 13260693510, 13134530378, 13007675387, 12880122350, 12751864984,
  12622896844, 12493211367, 12362801868, 12231678636, 12099817501, 11967211333, 11833852807, 11699752468, 11564884628, 11429241487,
  11292833744, 11155634451, 11017692790, 10878961892, 10739413490, 10599038568, 10457827836, 10315771785, 10172881513, 10029126096,
  9884495239, 9738978387, 9592564646, 9445265312, 9297046355, 9147895903, 8997801750, 8846785621, 8694818348, 8541834528,
  8387874691, 8232912342, 8076910345, 7919894537, 7761804734, 7602676335, 7442434918, 7281101657, 7118647731, 6955052287,
  6790299383, 6624364711, 6457222757, 6288854587, 6119236525, 5948344028, 5776153325, 5602632057, 5427776133, 5251530167,
  5073862268, 4894738812, 4714123993, 4531979539, 4348265585, 4162938483, 3975952704, 3787258798, 3596815192, 3404549882,
  3210400912, 3014301074, 2816176642, 2615946690, 2413522517, 2208805237, 2001688898, 1792041928, 1579722765, 1364568540,
  1146388643, 924959122, 700006167, 471194418, 238096247, 0]

private def c170_out : List Nat :=
[0, 179875909, 359141309, 537796145, 715840361, 893273903, 1070096717, 1246308750, 1421909950, 1596900266,
  1771279648, 1945048046, 2118205411, 2290751694, 2462686848, 2634010826, 2804723581, 2974825066, 3144315236, 3313194046,
  3481461450, 3649117404, 3816161863, 3982594783, 4148416120, 4313625829, 4478223867, 4642210189, 4805584752, 4968347511,
  5130498421, 5292037438, 5452964517, 5613279612, 5772982678, 5932073668, 6090552535, 6248419232, 6405673710, 6562315919,
  6718345810, 6873763332, 7028568432, 7182761058, 7336341155, 7489308667, 7641663537, 7793405707, 7944535116, 8095051702,
  8244955401, 8394246148, 8542923876, 8690988514, 8838439990, 8985278230, 9131503157, 9277114692, 9422112752, 9566497252,
  9710268103, 9853425214, 9995968490, 10137897832, 10279213138, 10419914301, 10560001211, 10699473753, 10838331807, 10976575249,
  11114203950, 11251217774, 11387616580, 11523400221, 11658568545, 11793121390, 11927058590, 12060379969, 12193085342, 12325174517,
  12456647311, 12587503554, 12717743087, 12847365761, 12976371438, 13104759987, 13232531287, 13359685225, 13486221698, 13612140610,
  13737441874, 13862125410, 13986191148, 14109639024, 14232468983, 14354680976, 14476274962, 14597250907, 14717608785, 14837348575,
  14956470264, 15074973844, 15192859314, 15310126681, 15426775957, 15542807161, 15658220317, 15773015455, 15887192610, 16000751822,
  16113693138, 16226016608, 16337722287, 16448810235, 16559280516, 16669133200, 16778368360, 16886986073, 16994986421, 17102369489,
  17209135367, 17315284147, 17420815926, 17525730803, 17630028880, 17733710266, 17836775069, 17939223401, 18041055375, 18142271108,
  18242870719, 18342854329, 18442222061, 18540974040, 18639110393, 18736631249, 18833536738, 18929826990, 19025502139, 19120562318,
  19215007662, 19308838307, 19402054388, 19494656042, 19586643406, 19678016617, 19768775813, 19858921130, 19948452706, 20037370677,
  20125675180, 20213366350, 20300444323, 20386909232, 20472761210, 20558000388, 20642626897, 20726640865, 20810042420, 20892831689,
  20975008805, 21056573897, 21137527092, 21217868513, 21297598281, 21376716514, 21455223326, 21533118828, 21610403129, 21687076335,
  21763138548, 21838589865, 21913430378, 21987660175, 22061279339, 22134287948, 22206686075, 22278473788, 22349651148, 22420218212,
  22490175030, 22559521646, 22628258099, 22696384420, 22763900635, 22830806765, 22897102822, 22962788811, 23027864729, 23092330565,
  23156186301, 23219431909, 23282067353, 23344092588, 23405507559, 23466312203, 23526506447, 23586090206, 23645063387, 23703425885,
  23761177587, 23818318364, 23874848079, 23930766581, 23986073707, 24040769282, 24094853117, 24148325009, 24201184742, 24253432085,
  24305066793, 24356088604, 24406497241, 24456292411, 24505473804, 24554041091, 24601993927, 24649331946, 24696054764, 24742161977,
  24787653160, 24832527867, 24876785628, 24920425951, 24963448318, 25005852188, 25047636991, 25088802130, 25129346979, 25169270883,
  25208573154, 25247253071, 25285309878, 25322742781, 25359550949, 25395733508, 25431289539, 25466218079, 25500518112, 25534188570,
  25567228326, 25599636190, 25631410903, 25662551131, 25693055456, 25722922363, 25752150231, 25780737305, 25808685074, 25835995007,
  25862668916, 25888708764, 25914115945, 25938891836, 25963037770, 25986555086, 26009445103, 26031709123, 26053348428, 26074364256,
  26094757853, 26114530444, 26133683236, 26152217417, 26170134131, 26187434474, 26204119579, 26220190613, 26235648615, 26250494578,
  26264729586, 26278354677, 26291370897, 26303779413, 26315581176, 26326777088, 26337368062, 26347355048, 26356738919, 26365520528,
  26373700709, 26381280277, 26388260027, 26394640764, 26400423274, 26405608292, 26410196533, 26414188724, 26417585571, 26420387822,
  26422596144, 26424211086, 26425233242, 26425663184, 26425502016, 26424749810, 26423407108, 26421474432, 26418952284, 26415841144,
  26412141470, 26407853700, 26402978250, 26397515478, 26391465757, 26384829438, 26377606848, 26369798293, 26361404057, 26352424364,
  26342859451, 26332709534, 26321974804, 26310655430, 26298751518, 26286263188, 26273190537, 26259533638, 26245292538, 26230467260,
  26215057802, 26199064136, 26182486168, 26165323819, 26147576984, 26129245531, 26110329300, 26090828106, 26070742252, 26050072441,
  26028818305, 26006979535, 25984555704, 25961546356, 25937951095, 25913769402, 25889000729, 25863645054, 25837701760, 25811170198,
  25784049685, 25756339504, 25728038905, 25699147101, 25669663372, 25639586859, 25608916666, 25577651860, 25545791576, 25513334801,
  25480280483, 25446627640, 25412375136, 25377522132, 25342067518, 25306010023, 25269348332, 25232081083, 25194206866, 25155724343,
  25116632004, 25076928286, 25036611574, 24995680198, 24954132564, 24911966888, 24869181325, 24825773972, 24781743062, 24737086668,
  24691802490, 24645888479, 24599342444, 24552161986, 24504344874, 24455888535, 24406790620, 24357048356, 24306659110, 24255620096,
  24203928422, 24151581118, 24098575089, 24044907108, 23990573856, 23935571894, 23879897659, 23823547469, 23766517474, 23708803821,
  23650402355, 23591308758, 23531518539, 23471027023, 23409829338, 23347920405, 23285294919, 23221947338, 23157871861, 23093062478,
  23027512791, 22961216073, 22894165244, 22826352829, 22757770924, 22688411147, 22618264586, 22547321756, 22475572456, 22403005710,
  22329609650, 22255371357, 22180276669, 22104309898, 22027453475, 21949687419, 21870987680, 21791900140, 21712423059, 21632616276,
  21552507037, 21472000921, 21391096125, 21309786560, 21228074651, 21145958539, 21063436344, 20980506165, 20897161695, 20813405385,
  20729235274, 20644649381, 20559645704, 20474217697, 20388358731, 20302075848, 20215376175, 20128239101, 20040657767, 19952648720,
  19864205069, 19775329353, 19686043261, 19596311018, 19506125480, 19415489139, 19324409422, 19232874124, 19140880815, 19048427027,
  18955510282, 18862128060, 18768282916, 18673972300, 18579188459, 18483928737, 18388195722, 18291986726, 18195309668, 18098151167,
  18000492235, 17902340812, 17803694013, 17704642532, 17605012065, 17504882895, 17404252007, 17303116346, 17201472813, 17099318267,
  16996649523, 16893463352, 16789750575, 16685513777, 16580749586, 16475454581, 16369625292, 16263258195, 16156343524, 16048883849,
  15940875484, 15832314700, 15723197684, 15613514111, 15503266536, 15392450990, 15281063414, 15169099695, 15056555653, 14943427040,
  14829709536, 14715391822, 14600476366, 14484958625, 14368833975, 14252097711, 14134745046, 14016858881, 13898507589, 13779509826,
  13659875198, 13539583420, 13418628987, 13297021679, 13174740402, 13051779355, 12928227650, 12803984086, 12679042476, 12553396537,
  12427039824, 12299965774, 12172167702, 12043655897, 11914406189, 11784411448, 11653664349, 11522175437, 11389919024, 11256887310,
  11123090994, 10988503128, 10853172894, 10717053423, 10580116448, 10442352953, 10303753648, 10164309024, 10024030179, 9882886189,
  9740866759, 9597961334, 9454159020, 9309471113, 9163863583, 9017324558, 8869841832, 8721437130, 8572081284, 8421708891,
  8270360480, 8118009558, 7964618988, 7810214607, 7654736231, 7498219259, 7340589269, 7181867435, 7022024936, 6861040919,
  6698899442, 6535576197, 6371045670, 6205288926, 6038282291, 5870001221, 5700421945, 5529512104, 5357267607, 5183633068,
  5008576596, 4832064567, 4654061175, 4474528148, 4293425620, 4110709944, 3926335592, 3740253113, 3552420934, 3362767051,
  3171229508, 2977741097, 2782228092, 2584609567, 2384796821, 2182690967, 1978186055, 1771150512, 1561442776, 1348899978,
  1133331508, 914513414, 692171886, 465971564, 235484820, 0]

private def c171_out : List Nat :=
[0, 175886428, 351175779, 525868062, 699963283, 873461451, 1046362574, 1218666660, 1390373718, 1561483756,
  1731996783, 1901912807, 2071231837, 2239953882, 2408078950, 2575607049, 2742538188, 2908872374, 3074609615, 3239749919,
  3404293292, 3568239741, 3731589272, 3894341891, 4056497602, 4218056410, 4379018318, 4539383329, 4699151445, 4858322667,
  5016896995, 5174874429, 5332254966, 5489038603, 5645225337, 5800815161, 5955808069, 6110204052, 6264003100, 6417205202,
  6569810345, 6721818513, 6873229690, 7024043857, 7174260993, 7323881076, 7472904080, 7621329977, 7769158738, 7916390329,
  8063024716, 8209061861, 8354501722, 8499344256, 8643589415, 8787237149, 8930287403, 9072740120, 9214595238, 9355852692,
  9496512412, 9636574325, 9776038351, 9914904407, 10053172405, 10190842251, 10327913847, 10464387087, 10600261860, 10735538050,
  10870215532, 11004294174, 11137773838, 11270654377, 11402935635, 11534617447, 11665699657, 11796182119, 11926064694, 12055347255,
  12184029687, 12312111882, 12439593742, 12566475176, 12692756100, 12818436438, 12943516123, 13067995093, 13191873295, 13315150683,
  13437827217, 13559902864, 13681377598, 13802251399, 13922524253, 14042196153, 14161267098, 14279737092, 14397606144, 14514874271,
  14631541493, 14747607837, 14863073336, 14977938027, 15092201953, 15205865160, 15318927700, 15431389630, 15543251010, 15654511904,
  15765172381, 15875232513, 15984692375, 16093552048, 16201811615, 16309471162, 16416530779, 16522990560, 16628850600, 16734110999,
  16838771858, 16942833282, 17046295377, 17149158254, 17251422025, 17353086803, 17454152704, 17554619845, 17654488344, 17753758323,
  17852429903, 17950503208, 18047978362, 18144855490, 18241134719, 18336816176, 18431899989, 18526386287, 18620275198, 18713566852,
  18806261377, 18898358903, 18989859559, 19080763473, 19171070773, 19260781588, 19349896044, 19438414267, 19526336383, 19613662516,
  19700392789, 19786527324, 19872066241, 19957009658, 20041357691, 20125110455, 20208268063, 20290830628, 20372798267, 20454171093,
  20534949217, 20615132746, 20694721784, 20773716431, 20852116783, 20929922933, 21007134973, 21083752990, 21159777066, 21235207279,
  21310043702, 21384286403, 21457935445, 21530990885, 21603452775, 21675321162, 21746596086, 21817277582, 21887365678, 21956860396,
  22025761753, 22094069757, 22161784411, 22228905713, 22295433652, 22361368209, 22426709357, 22491457062, 22555611281, 22619171962,
  22682139045, 22744512460, 22806292127, 22867477958, 22928069854, 22988067706, 23047471395, 23106280791, 23164495754, 23222116131,
  23279141757, 23335572456, 23391408039, 23446648304, 23501293036, 23555342006, 23608794972, 23661651675, 23713911844, 23765575191,
  23816641412, 23867110187, 23916981179, 23966254033, 24014928377, 24063003819, 24110479948, 24157356332, 24203632521, 24249308041,
  24294382396, 24338855068, 24382725513, 24425993163, 24468657422, 24510717667, 24552173247, 24593023480, 24633267653, 24672905019,
  24711934798, 24750356172, 24788168283, 24825370234, 24861961083, 24897939841, 24933305471, 24968056881, 25002192922, 25035712383,
  25068613984, 25100896370, 25132558102, 25163597649, 25194013370, 25223803495, 25252969425, 25281512543, 25309434212, 25336736139,
  25363420179, 25389487624, 25414939749, 25439777786, 25464002972, 25487616528, 25510619655, 25533013538, 25554799317, 25575978139,
  25596551134, 25616519413, 25635884070, 25654646153, 25672806665, 25690366646, 25707327170, 25723689184, 25739453591, 25754621384,
  25769193511, 25783170929, 25796554715, 25809345732, 25821544795, 25833152730, 25844170401, 25854598596, 25864438083, 25873689613,
  25882353916, 25890431704, 25897923700, 25904830608, 25911153082, 25916891756, 25922047277, 25926620272, 25930611410, 25934021278,
  25936850349, 25939099140, 25940768146, 25941858392, 25942369877, 25942303069, 25941658415, 25940436343, 25938637260, 25936261551,
  25933309582, 25929781696, 25925678182, 25920999342, 25915745456, 25909916783, 25903513560, 25896536001, 25888984263, 25880858517,
  25872158911, 25862885570, 25853038596, 25842618031, 25831623931, 25820056328, 25807915231, 25795200625, 25781912470, 25768050701,
  25753615229, 25738605899, 25723022571, 25706865080, 25690133234, 25672826816, 25654945580, 25636489769, 25617460022, 25597855916,
  25577677084, 25556923045, 25535593287, 25513687360, 25491204691, 25468144678, 25444507242, 25420291715, 25395497395, 25370123548,
  25344169407, 25317634170, 25290517001, 25262817130, 25234533649, 25205665613, 25176212042, 25146172022, 25115544494, 25084328359,
  25052522589, 25020126002, 24987137713, 24953556566, 24919381248, 24884610399, 24849242615, 24813276443, 24776710504, 24739543246,
  24701773066, 24663398309, 24624417265, 24584828301, 24544629594, 24503819262, 24462395363, 24420356094, 24377699492, 24334423221,
  24290525198, 24246003196, 24200854784, 24155077697, 24108669331, 24061627303, 24013948811, 23965631191, 23916671627, 23867067198,
  23816814906, 23765911629, 23714354114, 23662139016, 23609262871, 23555722092, 23501512974, 23446631644, 23391074228, 23334836551,
  23277914276, 23220302894, 23161997714, 23102993848, 23043286203, 22982869462, 22921738071, 22859886220, 22797307891, 22733996679,
  22669945854, 22605148332, 22539596641, 22473282878, 22406198667, 22338335105, 22269682719, 22200231323, 22129969964, 22058886798,
  21986968937, 21914202259, 21840571123, 21766058018, 21690643035, 21614302220, 21537575335, 21460460649, 21382956422, 21305122493,
  21226986108, 21148452846, 21069520904, 20990184193, 20910445138, 20830301880, 20749752539, 20668795214, 20587423598, 20505640142,
  20423442885, 20340829846, 20257799023, 20174343870, 20090457758, 20006147729, 19921420910, 19836256690, 19750648210, 19664612017,
  19578141220, 19491238358, 19403925121, 19316165732, 19227953048, 19139289561, 19050182698, 18960620254, 18870599800, 18780118866,
  18689174975, 18597765607, 18505893317, 18413555555, 18320744569, 18227457702, 18133697541, 18039461399, 17944757195, 17849571548,
  17753885470, 17657706901, 17561032956, 17463954329, 17366296716, 17268140400, 17169482366, 17070319559, 16970648880, 16870467188,
  16769771299, 16668557982, 16566818060, 16464554116, 16361762779, 16258440628, 16154584193, 16050189950, 15945248134, 15839761313,
  15733725802, 15627137872, 15519993710, 15412282991, 15304008270, 15195165578, 15085750856, 14975759991, 14865188803, 14754033044,
  14642288394, 14529943534, 14417000932, 14303456045, 14189304249, 14074540839, 13959161028, 13843247718, 13726869280, 13609844371,
  13492182597, 13373863674, 13254882095, 13135247641, 13014939218, 12893951026, 12772372175, 12650101465, 12527132709, 12403459624,
  12279075765, 12153974569, 12028149351, 11901610400, 11774333546, 11646311659, 11517537414, 11388021356, 11257737797, 11126678937,
  10994855475, 10862240463, 10728883083, 10594736466, 10459772345, 10323981704, 10187355253, 10049883483, 9911577492, 9772406356,
  9632359780, 9491427209, 9349597749, 9206882696, 9063248020, 8918681849, 8773171978, 8626740130, 8479357138, 8330957599,
  8181582043, 8031203975, 7879786259, 7727354732, 7573849210, 7419305092, 7263647956, 7106898976, 6949029331, 6790018168,
  6629849545, 6468499154, 6305941481, 6142157592, 5977123811, 5810815595, 5643209173, 5474272186, 5304000544, 5132338859,
  4959255241, 4784716066, 4608685528, 4431125355, 4251995682, 4071252861, 3888851363, 3704741738, 3518882413, 3331201384,
  3141636695, 2950121138, 2756580987, 2560935316, 2363095424, 2162962425, 1960430367, 1755367678, 1547632797, 1337062853,
  1123467238, 906621998, 686253324, 462025856, 233511966, 0]

private def c172_m0 : List Nat :=
[0, 174259214, 347927053, 521003543, 693488709, 865382577, 1036685172, 1207396519, 1377516643, 1547045569,
  1715983322, 1884329926, 2052085406, 2219249785, 2385823086, 2551805333, 2717196548, 2881996752, 3046205967, 3209824214,
  3372851513, 3535287883, 3697133343, 3858387910, 4019051601, 4179124431, 4338606416, 4497497568, 4655797901, 4813507425,
  4970626151, 5127154087, 5283091240, 5438437616, 5593193219, 5747358052, 5900932115, 6053915407, 6206307925, 6358109664,
  6509320617, 6659940774, 6809970124, 6959408653, 7108256345, 7256513181, 7404179139, 7551254195, 7697738321, 7843631487,
  7988933660, 8133644802, 8277764874, 8421293831, 8564231626, 8706578207, 8848333519, 8989497502, 9130070092, 9270051220,
  9409440812, 9548238789, 9686445067, 9824059557, 9961082163, 10097512784, 10233351311, 10368597629, 10503251617, 10637313145,
  10770782074, 10903658259, 11035941543, 11167631779, 11298728829, 11429232563, 11559142859, 11688459606, 11817182704, 11945312061,
  12072847593, 12199789222, 12326136878, 12451890499, 12577050029, 12701615420, 12825586630, 12948963623, 13071746371, 13193934851,
  13315529047, 13436528949, 13556934552, 13676745857, 13795962872, 13914585609, 14032614085, 14150048323, 14266888351, 14383134202,
  14498785915, 14613843533, 14728307104, 14842176680, 14955452318, 15068134077, 15180222023, 15291716223, 15402616749, 15512923677,
  15622637085, 15731757055, 15840283673, 15948217027, 16055557209, 16162304312, 16268458435, 16374019677, 16478988140, 16583363928,
  16687147148, 16790337911, 16892936327, 16994942509, 17096356571, 17197178629, 17297408801, 17397047205, 17496093961, 17594549190,
  17692413014, 17789685556, 17886366939, 17982457287, 18077956725, 18172865377, 18267183369, 18360910825, 18454047871, 18546594631,
  18638551230, 18729917792, 18820694440, 18910881297, 19000478484, 19089486122, 19177904331, 19265733230, 19352972936, 19439623564,
  19525685228, 19611158040, 19696042110, 19780337546, 19864044454, 19947162941, 20029693116, 20111635086, 20192988953, 20273754818,
  20353932776, 20433522921, 20512525341, 20590940121, 20668767345, 20746007091, 20822659434, 20898724444, 20974202186, 21049092719,
  21123396097, 21197112369, 21270241579, 21342783765, 21414738959, 21486107186, 21556888467, 21627082814, 21696690235, 21765710730,
  21834144293, 21901990912, 21969250568, 22035923233, 22102008871, 22167507439, 22232418885, 22296743148, 22360480158, 22423629836,
  22486192094, 22548166835, 22609553950, 22670353322, 22730564822, 22790188312, 22849223642, 22907670651, 22965529165, 23022798999,
  23079479955, 23135571823, 23191074379, 23245987386, 23300310592, 23354043731, 23407186522, 23459738670, 23511699862, 23563069771,
  23613848051, 23664034340, 23713628257, 23762629403, 23811037359, 23858851687, 23906071929, 23952697604, 23998728209, 24044163219,
  24089002084, 24133244229, 24176889053, 24219935926, 24262384192, 24304233163, 24345482121, 24386130315, 24426176960, 24465621233,
  24504462274, 24542699181, 24580331009, 24617356767, 24653775415, 24689585860, 24724786952, 24759377479, 24793356161, 24826721645,
  24859472493, 24891607176, 24923124059, 24954021376, 24984300495, 25013962765, 25043009518, 25071442067, 25099262067, 25126471321,
  25153071072, 25179062546, 25204446926, 25229225402, 25253399147, 25276969316, 25299937046, 25322303431, 25344069573, 25365236556,
  25385805446, 25405777291, 25425153096, 25443933820, 25462120458, 25479714041, 25496715474, 25513125617, 25528945421, 25544175791,
  25558817643, 25572872012, 25586339719, 25599221540, 25611518261, 25623230705, 25634359621, 25644905738, 25654869768, 25664252403,
  25673054317, 25681276195, 25688918703, 25695982459, 25702468060, 25708376116, 25713707217, 25718461997, 25722641007, 25726244685,
  25729273513, 25731727953, 25733608991, 25734916596, 25735651201, 25735813221, 25735403050, 25734421062, 25732867611, 25730743030,
  25728047631, 25724781671, 25720945420, 25716539128, 25711563023, 25706017311, 25699902178, 25693217750, 25685964169, 25678141553,
  25669750000, 25660789583, 25651260315, 25641162225, 25630495318, 25619259574, 25607454952, 25595081385, 25582138782, 25568627028,
  25554545942, 25539895359, 25524675088, 25508884913, 25492524591, 25475593854, 25458092916, 25440022388, 25421381823, 25402170832,
  25382388911, 25362035527, 25341110207, 25319612357, 25297541354, 25274897096, 25251678894, 25227886026, 25203517738, 25178573244,
  25153051722, 25126952318, 25100274243, 25073016570, 25045178338, 25016758548, 24987756268, 24958170422, 24927999896, 24897243644,
  24865900469, 24833969467, 24801449468, 24768339142, 24734637117, 24700341973, 24665452244, 24629966537, 24593883287, 24557200878,
  24519917643, 24482031860, 24443541884, 24404445881, 24364741958, 24324428163, 24283502682, 24241963541, 24199808398, 24157035160,
  24113641591, 24069625254, 24024983875, 23979714844, 23933815772, 23887283851, 23840116413, 23792310636, 23743863595, 23694772289,
  23645033594, 23594644253, 23543600921, 23491900133, 23439538302, 23386511723, 23332816526, 23278448838, 23223404487, 23167679140,
  23111268295, 23054167265, 22996371171, 22937874928, 22878673228, 22818760530, 22758131035, 22696778739, 22634697253, 22571879865,
  22508319511, 22444008739, 22378939672, 22313103960, 22246492729, 22179096540, 22110905244, 22041907927, 21972092792, 21901447003,
  21829956497, 21757605699, 21684377176, 21610251111, 21535203663, 21459771850, 21383953967, 21307748284, 21231153059, 21154228132,
  21077000749, 20999376489, 20921353549, 20842925840, 20764095787, 20684861531, 20605221192, 20525172869, 20444710255, 20363835801,
  20282547547, 20200843510, 20118721689, 20036175538, 19953198428, 19869797402, 19785979585, 19701724367, 19617024889, 19531897699,
  19446335904, 19360342044, 19273937809, 19187087423, 19099783742, 19012029257, 18923831397, 18835177956, 18746066504, 18656494572,
  18566459683, 18475959318, 18384996030, 18293567271, 18201665287, 18109287422, 18016436264, 17923109124, 17829313922, 17735037277,
  17640260201, 17544990634, 17449225692, 17353056067, 17256307456, 17159060142, 17061311111, 16963057306, 16864295630, 16765022941,
  16665236054, 16564931739, 16464100819, 16362745877, 16260863542, 16158450393, 16055502960, 15952017719, 15847984905, 15743407086,
  15638280577, 15532601649, 15426366490, 15319564773, 15212199054, 15104265364, 14995759644, 14886677781, 14777015595, 14666768839,
  14555933191, 14444497333, 14332463733, 14219827848, 14106585054, 13992730646, 13878259838, 13763255530, 13647786094, 13531670187,
  13414917415, 13297507494, 13179434917, 13060709465, 12941310044, 12821230854, 12700561005, 12579199297, 12457139544, 12334375461,
  12210900605, 12086708411, 11961792195, 11836162246, 11709794394, 11582681509, 11454816266, 11326209211, 11196834654, 11066684796,
  10935770336, 10804064326, 10671615948, 10538378333, 10404323214, 10269441575, 10133724126, 9997161358, 9859764369, 9721502235,
  9582364661, 9442341092, 9301420634, 9159614583, 9016888909, 8873231740, 8728630871, 8583108026, 8436634036, 8289143500,
  8140676946, 7991207880, 7840699167, 7689176642, 7536580122, 7382945006, 7228196872, 7072356894, 6915396251, 6757294090,
  6598034469, 6437593080, 6275944410, 6113069523, 5948944744, 5783545530, 5616848110, 5448820125, 5279457485, 5108704802,
  4936530186, 4762900013, 4587778477, 4411127306, 4232906635, 4053072816, 3871580321, 3688379698, 3503429375, 3316657349,
  3128001662, 2937395107, 2744763958, 2550027289, 2353096399, 2153872402, 1952249346, 1748095659, 1541269780, 1331608838,
  1118922225, 902985987, 683526316, 460207851, 232602964, 0]

private def c172_out : List Nat :=
[0, 174255367, 347919373, 520992043, 693473403, 865363478, 1036662293, 1207369874, 1377486246, 1547011434,
  1715945463, 1884288357, 2052040140, 2219200837, 2385770470, 2551749063, 2717136638, 2881933217, 3046138822, 3209753473,
  3372777190, 3535209993, 3697051900, 3858302929, 4018963097, 4179032419, 4338510910, 4497398584, 4655695454, 4813401530,
  4970516823, 5127041341, 5282975092, 5438318081, 5593070313, 5747231789, 5900802511, 6053782478, 6206171686, 6357970131,
  6509177805, 6659794699, 6809820802, 6959256100, 7108100577, 7256354213, 7404016988, 7551088876, 7697569851, 7843459882,
  7988758936, 8133466975, 8277583960, 8421109847, 8564044588, 8706388132, 8848140423, 8989301401, 9129871002, 9269849158,
  9409235794, 9548030832, 9686234188, 9823845773, 9960865490, 10097293239, 10233128911, 10368372391, 10503023557, 10637082280,
  10770548422, 10903421836, 11035702366, 11167389865, 11298484195, 11428985226, 11558892836, 11688206915, 11816927362, 11945054085,
  12072587000, 12199526029, 12325871103, 12451622159, 12576779141, 12701342001, 12825310697, 12948685194, 13071465463, 13193651482,
  13315243234, 13436240710, 13556643904, 13676452818, 13795667459, 13914287839, 14032313976, 14149745893, 14266583617, 14382827182,
  14498476626, 14613531993, 14727993330, 14841860690, 14955134129, 15067813707, 15179899489, 15291391543, 15402289941, 15512594758,
  15622306073, 15731423968, 15839948528, 15947879842, 16055218001, 16161963099, 16268115234, 16373674506, 16478641016, 16583014869,
  16686796172, 16789985035, 16892581569, 16994585887, 17095998103, 17196818332, 17297046692, 17396683302, 17495728281, 17594181751,
  17692043833, 17789314651, 17885994327, 17982082986, 18077580752, 18172487750, 18266804105, 18360529942, 18453665386, 18546210562,
  18638165594, 18729530606, 18820305722, 18910491064, 19000086754, 19089092912, 19177509659, 19265337113, 19352575391, 19439224608,
  19525284878, 19610756314, 19695639025, 19779933119, 19863638703, 19946755883, 20029284768, 20111225464, 20192578075, 20273342701,
  20353519437, 20433108377, 20512109609, 20590523218, 20668349288, 20745587897, 20822239120, 20898303027, 20973779682, 21048669145,
  21122971470, 21196686706, 21269814897, 21342356081, 21414310289, 21485677548, 21556457877, 21626651289, 21696257791, 21765277384,
  21833710062, 21901555812, 21968814616, 22035486445, 22101571264, 22167069029, 22231979688, 22296303180, 22360039436, 22423188377,
  22485749914, 22547723950, 22609110377, 22669909077, 22730119921, 22789742771, 22848777477, 22907223878, 22965081800, 23022351059,
  23079031456, 23135122780, 23190624808, 23245537303, 23299860012, 23353592670, 23406734997, 23459286696, 23511247455, 23562616947,
  23613394826, 23663580729, 23713174276, 23762175067, 23810582684, 23858396689, 23905616622, 23952242004, 23998272332, 24043707080,
  24088545699, 24132787613, 24176432220, 24219478892, 24261926972, 24303775773, 24345024576, 24385672630, 24425719150, 24465163313,
  24504004259, 24542241085, 24579872847, 24616898555, 24653317167, 24689127591, 24724328677, 24758919213, 24792897919, 24826263441,
  24859014342, 24891149093, 24922666058, 24953563471, 24983842701, 25013505096, 25042551988, 25070984691, 25098804859, 25126014295,
  25152614242, 25178605926, 25203990529, 25228769242, 25252943238, 25276513672, 25299481680, 25321848357, 25343614804, 25364782105,
  25385351326, 25405323515, 25424699677, 25443480771, 25461667792, 25479261771, 25496263613, 25512674177, 25528494415, 25543725232,
  25558367542, 25572422382, 25585890573, 25598772890, 25611070118, 25622783082, 25633912530, 25644459191, 25654423776, 25663806978,
  25672609471, 25680831940, 25688475050, 25695539419, 25702025645, 25707934337, 25713266086, 25718021525, 25722201205, 25725805564,
  25728835084, 25731290227, 25733171980, 25734480309, 25735215650, 25735378416, 25734969002, 25733987782, 25732435109, 25730311317,
  25727616717, 25724351566, 25720516135, 25716110673, 25711135408, 25705590547, 25699476274, 25692792717, 25685540016, 25677718291,
  25669327638, 25660368131, 25650839783, 25640742622, 25630076653, 25618841858, 25607038194, 25594665594, 25581723968, 25568213200,
  25554133109, 25539483530, 25524264273, 25508475121, 25492115831, 25475186134, 25457686245, 25439616775, 25420977277, 25401767362,
  25381986526, 25361634236, 25340710018, 25319213279, 25297143396, 25274500266, 25251283201, 25227491478, 25203124344, 25178181011,
  25152660659, 25126562433, 25099885544, 25072629066, 25044792036, 25016373456, 24987372394, 24957787775, 24927618483, 24896863473,
  24865521548, 24833591804, 24801073070, 24767964017, 24734263273, 24699969417, 24665080984, 24629596580, 24593514641, 24556833550,
  24519551640, 24481667190, 24443178554, 24404083898, 24364381329, 24324068896, 24283144783, 24241607018, 24199453257, 24156681408,
  24113289236, 24069274302, 24024634333, 23979366719, 23933469071, 23886938581, 23839772580, 23791968247, 23743522657, 23694432808,
  23644695576, 23594307705, 23543265849, 23491566544, 23439206202, 23386181119, 23332487424, 23278121244, 23223078408, 23167354582,
  23110945263, 23053845766, 22996051211, 22937556513, 22878356364, 22818445223, 22757817292, 22696466565, 22634386654, 22571570846,
  22508012078, 22443702899, 22378635430, 22312801322, 22246191701, 22178797127, 22110607451, 22041611760, 21971798257, 21901154106,
  21829665243, 21757316094, 21684089225, 21609964819, 21534919035, 21459488886, 21383672668, 21307468649, 21230875089, 21153951827,
  21076726109, 20999103514, 20921082238, 20842656194, 20763827806, 20684595215, 20604956540, 20524909882, 20444448933, 20363576144,
  20282289554, 20200587182, 20118467025, 20035922539, 19952947094, 19869547732, 19785731580, 19701478027, 19616780214, 19531654688,
  19446094558, 19360102363, 19273699792, 19186851070, 19099549053, 19011796233, 18923600037, 18834948260, 18745838472, 18656268205,
  18566234981, 18475736280, 18384774657, 18293347562, 18201447242, 18109071041, 18016221547, 17922896071, 17829102534, 17734827553,
  17640052142, 17544784239, 17449020961, 17352853000, 17256106053, 17158860404, 17061113037, 16962860897, 16864100885, 16764829860,
  16665044637, 16564741987, 16463912731, 16362559454, 16260678784, 16158267300, 16055321531, 15951837955, 15847806805, 15743230651,
  15638105807, 15532428543, 15426195048, 15319394996, 15212030941, 15104098916, 14995594860, 14886514661, 14776854140, 14666609048,
  14555775065, 14444340872, 14332308937, 14219674717, 14106433588, 13992580845, 13878111701, 13763109057, 13647641286, 13531527043,
  13414775936, 13297367679, 13179296766, 13060572978, 12941175221, 12821097695, 12700429510, 12579069467, 12457011378, 12334248960,
  12210775768, 12086585239, 11961670688, 11836042404, 11709676217, 11582564996, 11454701417, 11326096026, 11196723134, 11066574941,
  10935662146, 10803957800, 10671511087, 10538275137, 10404221683, 10269341708, 10133625923, 9997064820, 9859669496, 9721409027,
  9582273118, 9442251214, 9301332421, 9159528034, 9016804025, 8873148521, 8728549316, 8583028135, 8436555809, 8289066937,
  8140602047, 7991134646, 7840627597, 7689106737, 7536511882, 7382878431, 7228131962, 7072293649, 6915334671, 6757234174,
  6597976217, 6437536492, 6275889486, 6113016263, 5948893148, 5783495599, 5616799844, 5448773523, 5279412547, 5108661528,
  4936488577, 4762860068, 4587740197, 4411090690, 4232871683, 4053039528, 3871548697, 3688349739, 3503401081, 3316630719,
  3127976697, 2937371807, 2744742323, 2550007319, 2353078094, 2153855761, 1952234369, 1748082347, 1541258132, 1331598854,
  1118913905, 902979331, 683521324, 460204523, 232601300, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 585 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 455 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100773510 101554700 1000000 tailC_130_1024 455 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 308157747211 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    308157747211 * 781190 ^ 100 ≤ 6 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 585, (runPrimalTours 585 130 1024 100 (gsInitList180 585)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 585) (b := 130) (epsP := 1024) (s_sub_b := 455) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100773510) (bp := 101554700) (p := 781190) (q := 1000000)
    (D := 1000000000) (A := 308157747211) (B := 6) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 585 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 416) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 585 170 44000 2 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 415) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 585 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 414) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 585 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 413) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 585 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 413) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 585 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 585 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 585 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 585 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 585 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 585 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 585 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 585 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 174255149 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 585 W14_D_FIN W14_EPS_172 (runCone 585 w14OuterCone c172_out) = 174255149 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 174255149 D24 (1800453 * 1800453) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 585 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 585 585 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 585 585 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 585, (gsSchedUQ24_180 585 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 585 w14OuterStages = (runPrimalTours 585 172 W14_EPS_172 20 (runPrimalTours 585 171 W14_EPS_172 4 (runPrimalTours 585 170 W14_EPS_172 2 (runPrimalTours 585 169 W14_EPS_172 4 (runPrimalTours 585 130 W14_EPS_PRE 100 (gsInitList180 585)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 585 w14OuterStages = (runPrimalTours 585 172 44000 20 (runPrimalTours 585 171 44000 4 (runPrimalTours 585 170 44000 2 (runPrimalTours 585 169 44000 4 (runPrimalTours 585 130 1024 100 (gsInitList180 585)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 585, (runPrimalTours 585 169 44000 4 (runPrimalTours 585 130 1024 100 (gsInitList180 585))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 585, (runPrimalTours 585 170 44000 2 (runPrimalTours 585 169 44000 4 (runPrimalTours 585 130 1024 100 (gsInitList180 585)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  have h3 : ∀ r ≤ 585, (runPrimalTours 585 171 44000 4 (runPrimalTours 585 170 44000 2 (runPrimalTours 585 169 44000 4 (runPrimalTours 585 130 1024 100 (gsInitList180 585))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 585 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 585) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 585) (le_refl 585)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 585) (le_refl 585)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 174255149 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 585 W14_D_FIN W14_EPS_172
            (runCone 585 w14OuterCone (gsSchedUQ24_180 585 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 585 W14_D_FIN W14_EPS_172 (runCone 585 w14OuterCone c172_out) := hmono_n
      _ = 174255149 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((174255149 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1800453 * 1800453 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
