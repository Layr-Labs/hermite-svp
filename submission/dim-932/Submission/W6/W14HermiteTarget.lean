import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 932` Hermite Multiplier (`gamma = 38831748 / 10000 = 3883.174800`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x16 -> 171x5 -> 172x2` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `277307506` (`gamma_exact = 3883.172272 <= 3883.174800`).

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
def W14_GAMMA_NUM : Nat := 38831748
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 16 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  , .primal 172 2 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2351601728, 4698151680, 7039649856, 9376096256, 11707490880, 14033833728, 16355124800, 18671364096, 20982551616,
  23288687360, 25589771328, 27885803520, 30176783936, 32462712576, 34743589440, 37019414528, 39290187840, 41555909376, 43816579136,
  46072197120, 48322763328, 50568277760, 52808740416, 55044151296, 57274510400, 59499817728, 61720073280, 63935277056, 66145429056,
  68350529280, 70550577728, 72745574400, 74935519296, 77120412416, 79300253760, 81475043328, 83644781120, 85809467136, 87969101376,
  90123683840, 92273214528, 94417693440, 96557120576, 98691495936, 100820819520, 102945091328, 105064311360, 107178479616, 109287596096,
  111391660800, 113490673728, 115584634880, 117673544256, 119757401856, 121836207680, 123909961728, 125978664000, 128042314496, 130100913216,
  132154460160, 134202955328, 136246398720, 138284790336, 140318130176, 142346418240, 144369654528, 146387839040, 148400971776, 150409052736,
  152412081920, 154410059328, 156402984960, 158390858816, 160373680896, 162351451200, 164324169728, 166291836480, 168254451456, 170212014656,
  172164526080, 174111985728, 176054393600, 177991749696, 179924054016, 181851306560, 183773507328, 185690656320, 187602753536, 189509798976,
  191411792640, 193308734528, 195200624640, 197087462976, 198969249536, 200845984320, 202717667328, 204584298560, 206445878016, 208302405696,
  210153881600, 212000305728, 213841678080, 215677998656, 217509267456, 219335484480, 221156649728, 222972763200, 224783824896, 226589834816,
  228390792960, 230186699328, 231977553920, 233763356736, 235544107776, 237319807040, 239090454528, 240856050240, 242616594176, 244372086336,
  246122526720, 247867915328, 249608252160, 251343537216, 253073770496, 254798952000, 256519081728, 258234159680, 259944185856, 261649160256,
  263349082880, 265043953728, 266733772800, 268418540096, 270098255616, 271772919360, 273442531328, 275107091520, 276766599936, 278421056576,
  280070461440, 281714814528, 283354115840, 284988365376, 286617563136, 288241709120, 289860803328, 291474845760, 293083836416, 294687775296,
  296286662400, 297880497728, 299469281280, 301053013056, 302631693056, 304205321280, 305773897728, 307337422400, 308895895296, 310449316416,
  311997685760, 313541003328, 315079269120, 316612483136, 318140645376, 319663755840, 321181814528, 322694821440, 324202776576, 325705679936,
  327203531520, 328696331328, 330184079360, 331666775616, 333144420096, 334617012800, 336084553728, 337547042880, 339004480256, 340456865856,
  341904199680, 343346481728, 344783712000, 346215890496, 347643017216, 349065092160, 350482115328, 351894086720, 353301006336, 354702874176,
  356099690240, 357491454528, 358878167040, 360259827776, 361636436736, 363007993920, 364374499328, 365735952960, 367092354816, 368443704896,
  369790003200, 371131249728, 372467444480, 373798587456, 375124678656, 376445718080, 377761705728, 379072641600, 380378525696, 381679358016,
  382975138560, 384265867328, 385551544320, 386832169536, 388107742976, 389378264640, 390643734528, 391904152640, 393159518976, 394409833536,
  395655096320, 396895307328, 398130466560, 399360574016, 400585629696, 401805633600, 403020585728, 404230486080, 405435334656, 406635131456,
  407829876480, 409019569728, 410204211200, 411383800896, 412558338816, 413727824960, 414892259328, 416051641920, 417205972736, 418355251776,
  419499479040, 420638654528, 421772778240, 422901850176, 424025870336, 425144838720, 426258755328, 427367620160, 428471433216, 429570194496,
  430663904000, 431752561728, 432836167680, 433914721856, 434988224256, 436056674880, 437120073728, 438178420800, 439231716096, 440279959616,
  441323151360, 442361291328, 443394379520, 444422415936, 445445400576, 446463333440, 447476214528, 448484043840, 449486821376, 450484547136,
  451477221120, 452464843328, 453447413760, 454424932416, 455397399296, 456364814400, 457327177728, 458284489280, 459236749056, 460183957056,
  461126113280, 462063217728, 462995270400, 463922271296, 464844220416, 465761117760, 466672963328, 467579757120, 468481499136, 469378189376,
  470269827840, 471156414528, 472037949440, 472914432576, 473785863936, 474652243520, 475513571328, 476369847360, 477221071616, 478067244096,
  478908364800, 479744433728, 480575450880, 481401416256, 482222329856, 483038191680, 483849001728, 484654760000, 485455466496, 486251121216,
  487041724160, 487827275328, 488607774720, 489383222336, 490153618176, 490918962240, 491679254528, 492434495040, 493184683776, 493929820736,
  494669905920, 495404939328, 496134920960, 496859850816, 497579728896, 498294555200, 499004329728, 499709052480, 500408723456, 501103342656,
  501792910080, 502477425728, 503156889600, 503831301696, 504500662016, 505164970560, 505824227328, 506478432320, 507127585536, 507771686976,
  508410736640, 509044734528, 509673680640, 510297574976, 510916417536, 511530208320, 512138947328, 512742634560, 513341270016, 513934853696,
  514523385600, 515106865728, 515685294080, 516258670656, 516826995456, 517390268480, 517948489728, 518501659200, 519049776896, 519592842816,
  520130856960, 520663819328, 521191729920, 521714588736, 522232395776, 522745151040, 523252854528, 523755506240, 524253106176, 524745654336,
  525233150720, 525715595328, 526192988160, 526665329216, 527132618496, 527594856000, 528052041728, 528504175680, 528951257856, 529393288256,
  529830266880, 530262193728, 530689068800, 531110892096, 531527663616, 531939383360, 532346051328, 532747667520, 533144231936, 533535744576,
  533922205440, 534303614528, 534679971840, 535051277376, 535417531136, 535778733120, 536134883328, 536485981760, 536832028416, 537173023296,
  537508966400, 537839857728, 538165697280, 538486485056, 538802221056, 539112905280, 539418537728, 539719118400, 540014647296, 540305124416,
  540590549760, 540870923328, 541146245120, 541416515136, 541681733376, 541941899840, 542197014528, 542447077440, 542692088576, 542932047936,
  543166955520, 543396811328, 543621615360, 543841367616, 544056068096, 544265716800, 544470313728, 544669858880, 544864352256, 545053793856,
  545238183680, 545417521728, 545591808000, 545761042496, 545925225216, 546084356160, 546238435328, 546387462720, 546531438336, 546670362176,
  546804234240, 546933054528, 547056823040, 547175539776, 547289204736, 547397817920, 547501379328, 547599888960, 547693346816, 547781752896,
  547865107200, 547943409728, 548016660480, 548084859456, 548148006656, 548206102080, 548259145728, 548307137600, 548350077696, 548387966016,
  548420802560, 548448587328, 548471320320, 548489001536, 548501630976, 548509208640, 548511734528, 548509208640, 548501630976, 548489001536,
  548471320320, 548448587328, 548420802560, 548387966016, 548350077696, 548307137600, 548259145728, 548206102080, 548148006656, 548084859456,
  548016660480, 547943409728, 547865107200, 547781752896, 547693346816, 547599888960, 547501379328, 547397817920, 547289204736, 547175539776,
  547056823040, 546933054528, 546804234240, 546670362176, 546531438336, 546387462720, 546238435328, 546084356160, 545925225216, 545761042496,
  545591808000, 545417521728, 545238183680, 545053793856, 544864352256, 544669858880, 544470313728, 544265716800, 544056068096, 543841367616,
  543621615360, 543396811328, 543166955520, 542932047936, 542692088576, 542447077440, 542197014528, 541941899840, 541681733376, 541416515136,
  541146245120, 540870923328, 540590549760, 540305124416, 540014647296, 539719118400, 539418537728, 539112905280, 538802221056, 538486485056,
  538165697280, 537839857728, 537508966400, 537173023296, 536832028416, 536485981760, 536134883328, 535778733120, 535417531136, 535051277376,
  534679971840, 534303614528, 533922205440, 533535744576, 533144231936, 532747667520, 532346051328, 531939383360, 531527663616, 531110892096,
  530689068800, 530262193728, 529830266880, 529393288256, 528951257856, 528504175680, 528052041728, 527594856000, 527132618496, 526665329216,
  526192988160, 525715595328, 525233150720, 524745654336, 524253106176, 523755506240, 523252854528, 522745151040, 522232395776, 521714588736,
  521191729920, 520663819328, 520130856960, 519592842816, 519049776896, 518501659200, 517948489728, 517390268480, 516826995456, 516258670656,
  515685294080, 515106865728, 514523385600, 513934853696, 513341270016, 512742634560, 512138947328, 511530208320, 510916417536, 510297574976,
  509673680640, 509044734528, 508410736640, 507771686976, 507127585536, 506478432320, 505824227328, 505164970560, 504500662016, 503831301696,
  503156889600, 502477425728, 501792910080, 501103342656, 500408723456, 499709052480, 499004329728, 498294555200, 497579728896, 496859850816,
  496134920960, 495404939328, 494669905920, 493929820736, 493184683776, 492434495040, 491679254528, 490918962240, 490153618176, 489383222336,
  488607774720, 487827275328, 487041724160, 486251121216, 485455466496, 484654760000, 483849001728, 483038191680, 482222329856, 481401416256,
  480575450880, 479744433728, 478908364800, 478067244096, 477221071616, 476369847360, 475513571328, 474652243520, 473785863936, 472914432576,
  472037949440, 471156414528, 470269827840, 469378189376, 468481499136, 467579757120, 466672963328, 465761117760, 464844220416, 463922271296,
  462995270400, 462063217728, 461126113280, 460183957056, 459236749056, 458284489280, 457327177728, 456364814400, 455397399296, 454424932416,
  453447413760, 452464843328, 451477221120, 450484547136, 449486821376, 448484043840, 447476214528, 446463333440, 445445400576, 444422415936,
  443394379520, 442361291328, 441323151360, 440279959616, 439231716096, 438178420800, 437120073728, 436056674880, 434988224256, 433914721856,
  432836167680, 431752561728, 430663904000, 429570194496, 428471433216, 427367620160, 426258755328, 425144838720, 424025870336, 422901850176,
  421772778240, 420638654528, 419499479040, 418355251776, 417205972736, 416051641920, 414892259328, 413727824960, 412558338816, 411383800896,
  410204211200, 409019569728, 407829876480, 406635131456, 405435334656, 404230486080, 403020585728, 401805633600, 400585629696, 399360574016,
  398130466560, 396895307328, 395655096320, 394409833536, 393159518976, 391904152640, 390643734528, 389378264640, 388107742976, 386832169536,
  385551544320, 384265867328, 382975138560, 381679358016, 380378525696, 379072641600, 377761705728, 376445718080, 375124678656, 373798587456,
  372467444480, 371131249728, 369790003200, 368443704896, 367092354816, 365735952960, 364374499328, 363007993920, 361636436736, 360259827776,
  358878167040, 357491454528, 356099690240, 354702874176, 353301006336, 351894086720, 350482115328, 349065092160, 347643017216, 346215890496,
  344783712000, 343346481728, 341904199680, 340456865856, 339004480256, 337547042880, 336084553728, 334617012800, 333144420096, 331666775616,
  330184079360, 328696331328, 327203531520, 325705679936, 324202776576, 322694821440, 321181814528, 319663755840, 318140645376, 316612483136,
  315079269120, 313541003328, 311997685760, 310449316416, 308895895296, 307337422400, 305773897728, 304205321280, 302631693056, 301053013056,
  299469281280, 297880497728, 296286662400, 294687775296, 293083836416, 291474845760, 289860803328, 288241709120, 286617563136, 284988365376,
  283354115840, 281714814528, 280070461440, 278421056576, 276766599936, 275107091520, 273442531328, 271772919360, 270098255616, 268418540096,
  266733772800, 265043953728, 263349082880, 261649160256, 259944185856, 258234159680, 256519081728, 254798952000, 253073770496, 251343537216,
  249608252160, 247867915328, 246122526720, 244372086336, 242616594176, 240856050240, 239090454528, 237319807040, 235544107776, 233763356736,
  231977553920, 230186699328, 228390792960, 226589834816, 224783824896, 222972763200, 221156649728, 219335484480, 217509267456, 215677998656,
  213841678080, 212000305728, 210153881600, 208302405696, 206445878016, 204584298560, 202717667328, 200845984320, 198969249536, 197087462976,
  195200624640, 193308734528, 191411792640, 189509798976, 187602753536, 185690656320, 183773507328, 181851306560, 179924054016, 177991749696,
  176054393600, 174111985728, 172164526080, 170212014656, 168254451456, 166291836480, 164324169728, 162351451200, 160373680896, 158390858816,
  156402984960, 154410059328, 152412081920, 150409052736, 148400971776, 146387839040, 144369654528, 142346418240, 140318130176, 138284790336,
  136246398720, 134202955328, 132154460160, 130100913216, 128042314496, 125978664000, 123909961728, 121836207680, 119757401856, 117673544256,
  115584634880, 113490673728, 111391660800, 109287596096, 107178479616, 105064311360, 102945091328, 100820819520, 98691495936, 96557120576,
  94417693440, 92273214528, 90123683840, 87969101376, 85809467136, 83644781120, 81475043328, 79300253760, 77120412416, 74935519296,
  72745574400, 70550577728, 68350529280, 66145429056, 63935277056, 61720073280, 59499817728, 57274510400, 55044151296, 52808740416,
  50568277760, 48322763328, 46072197120, 43816579136, 41555909376, 39290187840, 37019414528, 34743589440, 32462712576, 30176783936,
  27885803520, 25589771328, 23288687360, 20982551616, 18671364096, 16355124800, 14033833728, 11707490880, 9376096256, 7039649856,
  4698151680, 2351601728, 0]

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
[0, 335541806, 670364107, 1004466902, 1337850192, 1670513977, 2002458256, 2333683030, 2664188299, 2993974062,
  3323040320, 3651387072, 3979014319, 4305922061, 4632110297, 4957579028, 5282328253, 5606357973, 5929668187, 6252258896,
  6574130099, 6895281797, 7215713989, 7535426676, 7854419857, 8172693533, 8490247703, 8807082368, 9123197527, 9438593181,
  9753269329, 10067225972, 10380463109, 10692980741, 11004778868, 11315857489, 11626216605, 11935856216, 12244776321, 12552976921,
  12860458016, 13167219606, 13473261691, 13778584270, 14083187344, 14387070913, 14690234977, 14992679536, 15294404590, 15595410140,
  15895696185, 16195262725, 16494109760, 16792237291, 17089645317, 17386333838, 17682302855, 17977552367, 18272082375, 18565892878,
  18858983877, 19151355371, 19443007361, 19733939847, 20024152828, 20313646305, 20602420278, 20890474747, 21177809712, 21464425173,
  21750321129, 22035497581, 22319954529, 22603691973, 22886709913, 23169008349, 23450587281, 23731446709, 24011586633, 24291007053,
  24569707969, 24847689380, 25124951287, 25401493690, 25677316589, 25952419984, 26226803874, 26500468260, 26773413142, 27045638519,
  27317144392, 27587930760, 27857997624, 28127344983, 28395972837, 28663881187, 28931070032, 29197539372, 29463289207, 29728319537,
  29992630361, 30256221680, 30519093494, 30781245802, 31042678605, 31303391902, 31563385693, 31822659978, 32081214757, 32339050030,
  32596165797, 32852562058, 33108238813, 33363196061, 33617433803, 33870952038, 34123750766, 34375829987, 34627189701, 34877829909,
  35127750609, 35376951802, 35625433488, 35873195667, 36120238339, 36366561503, 36612165160, 36857049309, 37101213951, 37344659085,
  37587384712, 37829390831, 38070677443, 38311244547, 38551092144, 38790220233, 39028628815, 39266317890, 39503287457, 39739537517,
  39975068070, 40209879116, 40443970655, 40677342687, 40909995212, 41141928230, 41373141742, 41603635747, 41833410246, 42062465239,
  42290800726, 42518416708, 42745313184, 42971490155, 43196947621, 43421685582, 43645704039, 43869002992, 44091582441, 44313442386,
  44534582827, 44755003765, 44974705200, 45193687132, 45411949562, 45629492490, 45846315916, 46062419840, 46277804263, 46492469185,
  46706414606, 46919640526, 47132146946, 47343933865, 47555001284, 47765349203, 47974977623, 48183886543, 48392075963, 48599545884,
  48806296306, 49012327229, 49217638653, 49422230577, 49626103002, 49829255928, 50031689355, 50233403283, 50434397712, 50634672641,
  50834228071, 51033064001, 51231180432, 51428577363, 51625254793, 51821212723, 52016451152, 52210970080, 52404769507, 52597849432,
  52790209855, 52981850776, 53172772194, 53362974109, 53552456520, 53741219427, 53929262830, 54116586728, 54303191120, 54489076006,
  54674241385, 54858687257, 55042413622, 55225420479, 55407707827, 55589275666, 55770123995, 55950252813, 56129662120, 56308351916,
  56486322200, 56663572971, 56840104229, 57015915974, 57191008204, 57365380920, 57539034121, 57711967806, 57884181975, 58055676628,
  58226451764, 58396507383, 58565843484, 58734460068, 58902357134, 59069534681, 59235992710, 59401731220, 59566750212, 59731049685,
  59894629639, 60057490074, 60219630990, 60381052388, 60541754267, 60701736628, 60860999471, 61019542796, 61177366604, 61334470895,
  61490855670, 61646520929, 61801466672, 61955692901, 62109199616, 62261986817, 62414054506, 62565402683, 62716031350, 62865940507,
  63015130155, 63163600296, 63311350931, 63458382060, 63604693685, 63750285808, 63895158429, 64039311550, 64182745173, 64325459298,
  64467453928, 64608729063, 64749284706, 64889120857, 65028237519, 65166634693, 65304312380, 65441270582, 65577509301, 65713028538,
  65847828294, 65981908571, 66115269370, 66247910693, 66379832541, 66511034915, 66641517817, 66771281247, 66900325206, 67028649695,
  67156254715, 67283140266, 67409306349, 67534752963, 67659480109, 67783487787, 67906775996, 68029344736, 68151194007, 68272323807,
  68392734136, 68512424992, 68631396375, 68749648283, 68867180714, 68983993666, 69100087138, 69215461128, 69330115633, 69444050651,
  69557266180, 69669762217, 69781538759, 69892595804, 70002933349, 70112551391, 70221449927, 70329628954, 70437088468, 70543828467,
  70649848947, 70755149905, 70859731338, 70963593242, 71066735614, 71169158451, 71270861749, 71371845506, 71472109718, 71571654382,
  71670479495, 71768585054, 71865971056, 71962637498, 72058584378, 72153811693, 72248319441, 72342107619, 72435176226, 72527525259,
  72619154717, 72710064598, 72800254900, 72889725622, 72978476764, 73066508324, 73153820302, 73240412698, 73326285511, 73411438742,
  73495872391, 73579586459, 73662580946, 73744855854, 73826411184, 73907246938, 73987363118, 74066759727, 74145436766, 74223394239,
  74300632149, 74377150499, 74452949292, 74528028533, 74602388226, 74676028375, 74748948986, 74821150063, 74892631611, 74963393637,
  75033436145, 75102759142, 75171362635, 75239246629, 75306411132, 75372856150, 75438581690, 75503587760, 75567874367, 75631441519,
  75694289223, 75756417488, 75817826321, 75878515730, 75938485723, 75997736308, 76056267494, 76114079288, 76171171699, 76227544734,
  76283198402, 76338132710, 76392347665, 76445843275, 76498619548, 76550676490, 76602014107, 76652632406, 76702531393, 76751711073,
  76800171451, 76847912531, 76894934317, 76941236812, 76986820019, 77031683939, 77075828574, 77119253923, 77161959985, 77203946758,
  77245214239, 77285762423, 77325591305, 77364700877, 77403091131, 77440762057, 77477713642, 77513945873, 77549458735, 77584252211,
  77618326284, 77651680935, 77684316145, 77716231894, 77747428160, 77777904922, 77807662159, 77836699848, 77865017966, 77892616492,
  77919495402, 77945654675, 77971094288, 77995814219, 78019814447, 78043094951, 78065655710, 78087496704, 78108617914, 78129019321,
  78148700907, 78167662655, 78185904550, 78203426576, 78220228719, 78236310967, 78251673307, 78266315729, 78280238223, 78293440781,
  78305923396, 78317686062, 78328728775, 78339051532, 78348654331, 78357537172, 78365700056, 78373142985, 78379865963, 78385868996,
  78391152092, 78395715258, 78399558505, 78402681845, 78405085291, 78406768858, 78407732561, 78407976419, 78407500450, 78406304675,
  78404389116, 78401753796, 78398398739, 78394323972, 78389529521, 78384015415, 78377781684, 78370828357, 78363155467, 78354763046,
  78345651127, 78335819745, 78325268936, 78313998735, 78302009179, 78289300306, 78275872154, 78261724761, 78246858167, 78231272410,
  78214967531, 78197943569, 78180200564, 78161738557, 78142557587, 78122657693, 78102038915, 78080701292, 78058644862, 78035869663,
  78012375732, 77988163106, 77963231819, 77937581906, 77911213400, 77884126332, 77856320732, 77827796628, 77798554047, 77768593014,
  77737913551, 77706515678, 77674399413, 77641564770, 77608011762, 77573740399, 77538750686, 77503042626, 77466616217, 77429471455,
  77391608331, 77353026832, 77313726939, 77273708630, 77232971878, 77191516649, 77149342905, 77106450600, 77062839684, 77018510099,
  76973461780, 76927694655, 76881208643, 76834003657, 76786079599, 76737436364, 76688073835, 76637991886, 76587190380, 76535669168,
  76483428088, 76430466966, 76376785613, 76322383826, 76267261384, 76211418048, 76154853598, 76097567833, 76039560568, 75980831634,
  75921380879, 75861208166, 75800313379, 75738696413, 75676357177, 75613295595, 75549511605, 75485005158, 75419776219, 75353824766,
  75287150789, 75219754289, 75151635281, 75082793790, 75013229851, 74942943511, 74871934828, 74800203867, 74727750704, 74654575424,
  74580678121, 74506058898, 74430717864, 74354655136, 74277870839, 74200365105, 74122138072, 74043189885, 73963520695, 73883130657,
  73802019932, 73720188686, 73637637089, 73554365316, 73470373544, 73385661955, 73300230738, 73214080096, 73127210231, 73039621349,
  72951313655, 72862287355, 72772542655, 72682079761, 72590898879, 72499000218, 72406383986, 72313050389, 72218999630, 72124231910,
  72028747427, 71932546376, 71835628947, 71737995329, 71639645704, 71540580250, 71440799141, 71340302545, 71239090624, 71137163534,
  71034521425, 70931164443, 70827092728, 70722306410, 70616805612, 70510590447, 70403661019, 70296017424, 70187659746, 70078588060,
  69968802429, 69858302904, 69747089525, 69635162320, 69522521303, 69409166475, 69295097824, 69180315325, 69064818934, 68948608594,
  68831684230, 68714045751, 68595693049, 68476625995, 68356844445, 68236348232, 68115137170, 67993211052, 67870569649, 67747212710,
  67623139959, 67498351096, 67372845795, 67246623704, 67119684443, 66992027605, 66863652751, 66734559414, 66604747093, 66474215254,
  66342963328, 66210990709, 66078296753, 65944880774, 65810742046, 65675879797, 65540293211, 65403981422, 65266943513, 65129178513,
  64990685394, 64851463066, 64711510376, 64570826102, 64429408947, 64287257537, 64144370412, 64000746022, 63856382715, 63711278730,
  63565432186, 63418841066, 63271503200, 63123416244, 62974577644, 62824989522, 62674654046, 62523573264, 62371749063, 62219183375,
  62065878096, 61911835805, 61757057720, 61601545668, 61445301438, 61288326782, 61130623415, 60972193014, 60813037220, 60653157635,
  60492555779, 60331233179, 60169191326, 60006431672, 59842955632, 59678764583, 59513859816, 59348242632, 59181914293, 59014876023,
  58847129008, 58678674345, 58509513142, 58339646469, 58169075355, 57997800790, 57825823725, 57653145070, 57479765696, 57305686379,
  57130907909, 56955431035, 56779256464, 56602384862, 56424816853, 56246553694, 56067597157, 55887947608, 55707605482, 55526571056,
  55344844561, 55162426303, 54979316423, 54795515016, 54611022863, 54425839959, 54239966252, 54053401642, 53866145981, 53678199071,
  53489560664, 53300230594, 53110208510, 52919494008, 52728086632, 52535986011, 52343191578, 52149702711, 51955518876, 51760639334,
  51565063732, 51368791359, 51171821291, 50974152542, 50775784063, 50576714740, 50376943553, 50176469251, 49975290515, 49773405954,
  49570814104, 49367513601, 49163502827, 48958780088, 48753343607, 48547191789, 48340322828, 48132734427, 47924424620, 47715391252,
  47505631899, 47295144354, 47083925965, 46871974374, 46659286666, 46445860114, 46231691790, 46016778627, 45801117460, 45584704963,
  45367537638, 45149611868, 44930923884, 44711469756, 44491245403, 44270246525, 44048468826, 43825907616, 43602557997, 43378414850,
  43153472821, 42927726304, 42701169428, 42473796034, 42245599661, 42016573517, 41786710544, 41556003185, 41324443467, 41092022962,
  40858732741, 40624563323, 40389504620, 40153545863, 39916675555, 39678881278, 39440149626, 39200466048, 38959814647, 38718177938,
  38475536478, 38231868424, 37987148866, 37741348106, 37495071698, 37248327564, 37001102325, 36753376996, 36505159520, 36256447015,
  36007330177, 35757634705, 35507440885, 35256745706, 35005546114, 34753839015, 34501621270, 34248889698, 33995641072, 33741866218,
  33487567722, 33232742217, 32977386285, 32721496460, 32465069221, 32208094807, 31950575790, 31692508488, 31433889176, 31174714046,
  30914972776, 30654667925, 30393795529, 30132351532, 29870331826, 29607732236, 29344548519, 29080776358, 28816404439, 28551435235,
  28285864209, 28019686741, 27752898131, 27485493598, 27217556048, 26949153859, 26680105692, 26410421160, 26140079984, 25869076664,
  25597420987, 25325091865, 25052083504, 24778485022, 24504195225, 24229207933, 23953516870, 23677115599, 23399997564, 23122156087,
  22843601466, 22564309539, 22284273184, 22003485085, 21721955796, 21439659638, 21156588821, 20872754052, 20588128394, 20302761040,
  20016605131, 19729632412, 19441833877, 19153200248, 18863722029, 18573410330, 18282234239, 17990183476, 17697247499, 17403415429,
  17108698577, 16813062928, 16516496627, 16218987485, 15920557244, 15621176754, 15320780632, 15019409426, 14717036664, 14413625230,
  14109200985, 13803703768, 13497169003, 13189522294, 12880784843, 12570927858, 12259930516, 11947776908, 11634442760, 11319902595,
  11004137515, 10687123886, 10368837209, 10049253758, 9728341224, 9406095569, 9082461463, 8757407078, 8430898854, 8102901058,
  7773375495, 7442282386, 7109578175, 6775217437, 6439150833, 6101336917, 5761703825, 5420189758, 5076727689, 4731244095,
  4383658287, 4033881839, 3681816191, 3327355781, 2970369515, 2610716429, 2248234419, 1882733901, 1513992353, 1141738115,
  765639408, 385275767, 0]

private def eVec130 : List Nat :=
[0, 4197082, 8389954, 12578571, 16762889, 20942864, 25118452, 29289608, 33456289, 37618451,
  41776050, 45929043, 50077386, 54221035, 58359947, 62494079, 66623389, 70747831, 74867365, 78981946,
  83091533, 87196082, 91295551, 95389898, 99479080, 103563054, 107641780, 111715214, 115783315, 119846040,
  123903349, 127955200, 132001550, 136042360, 140077586, 144107188, 148131126, 152149357, 156161842, 160168539,
  164169407, 168164407, 172153497, 176136637, 180113787, 184084907, 188049957, 192008897, 195961687, 199908288,
  203848659, 207782761, 211710556, 215632003, 219547064, 223455700, 227357871, 231253540, 235142666, 239025212,
  242901139, 246770410, 250632984, 254488826, 258337895, 262180156, 266015569, 269844098, 273665704, 277480351,
  281288001, 285088616, 288882161, 292668597, 296447888, 300219998, 303984889, 307742526, 311492872, 315235890,
  318971546, 322699801, 326420622, 330133972, 333839815, 337538117, 341228841, 344911952, 348587415, 352255196,
  355915260, 359567571, 363212095, 366848797, 370477644, 374098601, 377711633, 381316707, 384913789, 388502846,
  392083842, 395656746, 399221524, 402778142, 406326567, 409866767, 413398708, 416922358, 420437684, 423944654,
  427443235, 430933395, 434415103, 437888325, 441353031, 444809188, 448256765, 451695731, 455126055, 458547704,
  461960648, 465364857, 468760299, 472146944, 475524761, 478893719, 482253790, 485604942, 488947145, 492280371,
  495604588, 498919768, 502225880, 505522896, 508810787, 512089523, 515359076, 518619416, 521870516, 525112346,
  528344878, 531568085, 534781937, 537986407, 541181468, 544367091, 547543249, 550709914, 553867060, 557014659,
  560152684, 563281108, 566399905, 569509048, 572608510, 575698266, 578778288, 581848552, 584909031, 587959699,
  591000531, 594031501, 597052584, 600063755, 603064988, 606056260, 609037544, 612008817, 614970054, 617921230,
  620862322, 623793305, 626714155, 629624849, 632525363, 635415673, 638295756, 641165589, 644025149, 646874412,
  649713357, 652541959, 655360198, 658168050, 660965493, 663752505, 666529065, 669295150, 672050738, 674795809,
  677530341, 680254312, 682967702, 685670489, 688362653, 691044173, 693715029, 696375200, 699024666, 701663407,
  704291403, 706908634, 709515080, 712110723, 714695542, 717269519, 719832634, 722384868, 724926204, 727456621,
  729976102, 732484628, 734982181, 737468743, 739944296, 742408822, 744862304, 747304724, 749736065, 752156309,
  754565441, 756963442, 759350296, 761725986, 764090496, 766443810, 768785911, 771116784, 773436412, 775744781,
  778041873, 780327674, 782602169, 784865343, 787117179, 789357665, 791586784, 793804522, 796010866, 798205800,
  800389310, 802561384, 804722006, 806871163, 809008842, 811135028, 813249710, 815352874, 817444507, 819524595,
  821593128, 823650091, 825695473, 827729261, 829751444, 831762009, 833760945, 835748240, 837723883, 839687862,
  841640166, 843580784, 845509705, 847426919, 849332414, 851226181, 853108209, 854978488, 856837008, 858683759,
  860518732, 862341916, 864153302, 865952882, 867740646, 869516584, 871280689, 873032951, 874773362, 876501914,
  878218597, 879923405, 881616329, 883297361, 884966494, 886623720, 888269032, 889902422, 891523884, 893133410,
  894730993, 896316628, 897890306, 899452023, 901001772, 902539546, 904065340, 905579148, 907080964, 908570783,
  910048599, 911514408, 912968203, 914409981, 915839736, 917257464, 918663159, 920056819, 921438438, 922808013,
  924165539, 925511012, 926844430, 928165789, 929475084, 930772314, 932057474, 933330562, 934591576, 935840512,
  937077368, 938302141, 939514830, 940715432, 941903946, 943080369, 944244700, 945396938, 946537080, 947665126,
  948781075, 949884926, 950976678, 952056330, 953123881, 954179333, 955222683, 956253932, 957273081, 958280129,
  959275076, 960257924, 961228672, 962187322, 963133875, 964068330, 964990691, 965900957, 966799131, 967685213,
  968559207, 969421113, 970270933, 971108671, 971934327, 972747905, 973549407, 974338836, 975116194, 975881485,
  976634712, 977375878, 978104986, 978822041, 979527045, 980220002, 980900917, 981569793, 982226635, 982871447,
  983504234, 984125000, 984733750, 985330489, 985915222, 986487953, 987048690, 987597436, 988134197, 988658980,
  989171789, 989672632, 990161513, 990638440, 991103418, 991556455, 991997556, 992426728, 992843979, 993249316,
  993642745, 994024273, 994393909, 994751660, 995097533, 995431536, 995753678, 996063965, 996362407, 996649011,
  996923787, 997186741, 997437884, 997677224, 997904770, 998120531, 998324516, 998516734, 998697195, 998865909,
  999022884, 999168131, 999301659, 999423479, 999533601, 999632035, 999718791, 999793879, 999857311, 999909097,
  999949248, 999977775, 999994688, 1000000000, 999993721, 999975863, 999946437, 999905456, 999852930, 999788873,
  999713295, 999626210, 999527628, 999417564, 999296029, 999163037, 999018599, 998862729, 998695441, 998516746,
  998326659, 998125193, 997912362, 997688178, 997452657, 997205812, 996947657, 996678206, 996397474, 996105475,
  995802224, 995487735, 995162023, 994825103, 994476991, 994117701, 993747249, 993365650, 992972919, 992569074,
  992154128, 991728098, 991291001, 990842852, 990383668, 989913464, 989432258, 988940067, 988436906, 987922793,
  987397745, 986861779, 986314911, 985757160, 985188543, 984609077, 984018781, 983417670, 982805765, 982183082,
  981549640, 980905457, 980250551, 979584940, 978908644, 978221680, 977524068, 976815826, 976096973, 975367528,
  974627511, 973876940, 973115835, 972344215, 971562100, 970769510, 969966463, 969152981, 968329082, 967494787,
  966650116, 965795089, 964929725, 964054047, 963168074, 962271826, 961365324, 960448589, 959521641, 958584502,
  957637192, 956679732, 955712144, 954734449, 953746667, 952748821, 951740931, 950723019, 949695106, 948657215,
  947609367, 946551584, 945483887, 944406298, 943318840, 942221534, 941114403, 939997468, 938870752, 937734278,
  936588067, 935432143, 934266526, 933091241, 931906310, 930711755, 929507599, 928293865, 927070575, 925837753,
  924595422, 923343604, 922082323, 920811601, 919531462, 918241929, 916943026, 915634775, 914317201, 912990328,
  911654179, 910308780, 908954155, 907590327, 906217324, 904835168, 903443885, 902043502, 900634042, 899215532,
  897787998, 896351465, 894905959, 893451507, 891988135, 890515869, 889034736, 887544763, 886045976, 884538402,
  883022068, 881497001, 879963229, 878420778, 876869677, 875309952, 873741631, 872164742, 870579313, 868985371,
  867382944, 865772061, 864152748, 862525035, 860888950, 859244521, 857591775, 855930742, 854261450, 852583928,
  850898203, 849204305, 847502261, 845792102, 844073855, 842347549, 840613213, 838870875, 837120566, 835362313,
  833596145, 831822091, 830040181, 828250442, 826452905, 824647599, 822834551, 821013791, 819185349, 817349253,
  815505533, 813654217, 811795335, 809928915, 808054987, 806173579, 804284722, 802388443, 800484772, 798573738,
  796655371, 794729698, 792796749, 790856554, 788909140, 786954538, 784992776, 783023882, 781047887, 779064818,
  777074704, 775077575, 773073460, 771062386, 769044383, 767019480, 764987705, 762949086, 760903653, 758851435,
  756792458, 754726753, 752654348, 750575270, 748489549, 746397213, 744298290, 742192808, 740080795, 737962281,
  735837292, 733705858, 731568005, 729423762, 727273157, 725116218, 722952972, 720783448, 718607673, 716425675,
  714237481, 712043119, 709842616, 707636000, 705423298, 703204538, 700979747, 698748952, 696512179, 694269457,
  692020812, 689766271, 687505862, 685239610, 682967543, 680689705, 678406140, 676116894, 673822009, 671521529,
  669215496, 666903955, 664586946, 662264512, 659936695, 657603537, 655265077, 652921358, 650572419, 648218301,
  645859043, 643494685, 641125266, 638750826, 636371403, 633987034, 631597759, 629203615, 626804639, 624400868,
  621992340, 619579092, 617161158, 614738576, 612311381, 609879608, 607443294, 605002472, 602557177, 600107445,
  597653308, 595194802, 592731958, 590264812, 587793396, 585317742, 582837884, 580353853, 577865682, 575373403,
  572877047, 570376646, 567872231, 565363832, 562851480, 560335206, 557815040, 555291012, 552763151, 550231487,
  547696049, 545156867, 542613969, 540067383, 537517138, 534963263, 532405785, 529844731, 527280130, 524712008,
  522140393, 519565311, 516986790, 514404855, 511819533, 509230851, 506638833, 504043505, 501444894, 498843024,
  496237920, 493629607, 491018110, 488403453, 485785661, 483164758, 480540767, 477913713, 475283618, 472650508,
  470014403, 467375329, 464733306, 462088359, 459440510, 456789781, 454136193, 451479770, 448820533, 446158503,
  443493702, 440826152, 438155873, 435482886, 432807213, 430128874, 427447890, 424764280, 422078065, 419389266,
  416697901, 414003991, 411307555, 408608613, 405907184, 403203287, 400496941, 397788166, 395076978, 392363398,
  389647444, 386929133, 384208484, 381485516, 378760245, 376032689, 373302867, 370570795, 367836491, 365099972,
  362361255, 359620357, 356877295, 354132086, 351386877, 348641668, 345896459, 343151250, 340406040, 337660830,
  334915620, 332170410, 329425200, 326679990, 323934780, 321189570, 318444360, 315699150, 312953940, 310208730,
  307463520, 304718310, 301973100, 299227890, 296482680, 293737470, 290992260, 288247050, 285501840, 282756630,
  280011420, 277266210, 274521000, 271775790, 269030580, 266285370, 263540160, 260794950, 258049740, 255304530,
  252559320, 249814110, 247068900, 244323690, 241578480, 238833270, 236088060, 233342850, 230597640, 227852430,
  225107220, 222362010, 219616800, 216871590, 214126380, 211381170, 208635960, 205890750, 203145540, 200400330,
  197655120, 194909910, 192164700, 189419490, 186674280, 183929070, 181183860, 178438650, 175693440, 172948230,
  170203020, 167457810, 164712600, 161967390, 159222180, 156476970, 153731760, 150986550, 148241340, 145496130,
  142750920, 140005710, 137260500, 134515290, 131770080, 129024870, 126279660, 123534450, 120789240, 118044030,
  115298820, 112553610, 109808400, 107063190, 104317980, 101572770, 98827560, 96082350, 93337140, 90591930,
  87846720, 85101510, 82356300, 79611090, 76865880, 74120670, 71375460, 68630250, 65885040, 63139830,
  60394620, 57649410, 54904200, 52158990, 49413780, 46668570, 43923360, 41178150, 38432940, 35687730,
  32942520, 30197310, 27452100, 24706890, 21961680, 19216470, 16471260, 13726050, 10980840, 8235630,
  5490420, 2745210, 0]

private def u130 : List Nat :=
[0, 335541807, 670364108, 1004466903, 1337850193, 1670513978, 2002458257, 2333683031, 2664188300, 2993974064,
  3323040322, 3651387074, 3979014321, 4305922063, 4632110299, 4957579030, 5282328255, 5606357975, 5929668190, 6252258899,
  6574130102, 6895281800, 7215713992, 7535426679, 7854419860, 8172693536, 8490247706, 8807082372, 9123197531, 9438593185,
  9753269333, 10067225976, 10380463113, 10692980745, 11004778872, 11315857493, 11626216609, 11935856221, 12244776326, 12552976926,
  12860458021, 13167219611, 13473261696, 13778584275, 14083187349, 14387070918, 14690234983, 14992679542, 15294404596, 15595410146,
  15895696191, 16195262731, 16494109766, 16792237297, 17089645323, 17386333845, 17682302862, 17977552374, 18272082382, 18565892885,
  18858983884, 19151355378, 19443007368, 19733939854, 20024152835, 20313646313, 20602420286, 20890474755, 21177809720, 21464425181,
  21750321137, 22035497589, 22319954537, 22603691981, 22886709922, 23169008358, 23450587290, 23731446718, 24011586642, 24291007062,
  24569707978, 24847689389, 25124951296, 25401493699, 25677316599, 25952419994, 26226803884, 26500468270, 26773413152, 27045638529,
  27317144402, 27587930770, 27857997634, 28127344993, 28395972848, 28663881198, 28931070043, 29197539383, 29463289218, 29728319548,
  29992630372, 30256221691, 30519093505, 30781245813, 31042678616, 31303391914, 31563385705, 31822659990, 32081214769, 32339050042,
  32596165809, 32852562070, 33108238825, 33363196073, 33617433815, 33870952051, 34123750779, 34375830000, 34627189714, 34877829922,
  35127750622, 35376951815, 35625433501, 35873195680, 36120238352, 36366561516, 36612165174, 36857049323, 37101213965, 37344659099,
  37587384726, 37829390845, 38070677457, 38311244561, 38551092158, 38790220247, 39028628829, 39266317905, 39503287472, 39739537532,
  39975068085, 40209879131, 40443970670, 40677342702, 40909995227, 41141928245, 41373141757, 41603635762, 41833410261, 42062465255,
  42290800742, 42518416724, 42745313200, 42971490171, 43196947637, 43421685598, 43645704055, 43869003008, 44091582457, 44313442402,
  44534582843, 44755003782, 44974705217, 45193687149, 45411949579, 45629492507, 45846315933, 46062419857, 46277804280, 46492469202,
  46706414623, 46919640543, 47132146963, 47343933882, 47555001302, 47765349221, 47974977641, 48183886561, 48392075981, 48599545902,
  48806296324, 49012327247, 49217638671, 49422230595, 49626103020, 49829255946, 50031689373, 50233403302, 50434397731, 50634672660,
  50834228090, 51033064020, 51231180451, 51428577382, 51625254812, 51821212742, 52016451171, 52210970099, 52404769526, 52597849451,
  52790209875, 52981850796, 53172772214, 53362974129, 53552456540, 53741219447, 53929262850, 54116586748, 54303191140, 54489076026,
  54674241405, 54858687277, 55042413642, 55225420499, 55407707847, 55589275687, 55770124016, 55950252834, 56129662141, 56308351937,
  56486322221, 56663572992, 56840104250, 57015915995, 57191008225, 57365380941, 57539034142, 57711967827, 57884181996, 58055676649,
  58226451786, 58396507405, 58565843506, 58734460090, 58902357156, 59069534703, 59235992732, 59401731242, 59566750234, 59731049707,
  59894629661, 60057490096, 60219631012, 60381052410, 60541754289, 60701736650, 60860999493, 61019542819, 61177366627, 61334470918,
  61490855693, 61646520952, 61801466695, 61955692924, 62109199639, 62261986840, 62414054529, 62565402706, 62716031373, 62865940530,
  63015130178, 63163600319, 63311350954, 63458382083, 63604693708, 63750285831, 63895158453, 64039311574, 64182745197, 64325459322,
  64467453952, 64608729087, 64749284730, 64889120881, 65028237543, 65166634717, 65304312404, 65441270606, 65577509325, 65713028562,
  65847828318, 65981908595, 66115269394, 66247910717, 66379832565, 66511034939, 66641517841, 66771281272, 66900325231, 67028649720,
  67156254740, 67283140291, 67409306374, 67534752988, 67659480134, 67783487812, 67906776021, 68029344761, 68151194032, 68272323832,
  68392734161, 68512425017, 68631396400, 68749648308, 68867180739, 68983993691, 69100087163, 69215461153, 69330115658, 69444050676,
  69557266205, 69669762242, 69781538785, 69892595830, 70002933375, 70112551417, 70221449953, 70329628980, 70437088494, 70543828493,
  70649848973, 70755149931, 70859731364, 70963593268, 71066735640, 71169158477, 71270861775, 71371845532, 71472109744, 71571654408,
  71670479521, 71768585080, 71865971082, 71962637524, 72058584404, 72153811719, 72248319467, 72342107645, 72435176252, 72527525285,
  72619154743, 72710064624, 72800254926, 72889725648, 72978476791, 73066508351, 73153820329, 73240412725, 73326285538, 73411438769,
  73495872418, 73579586486, 73662580973, 73744855881, 73826411211, 73907246965, 73987363145, 74066759754, 74145436793, 74223394266,
  74300632176, 74377150526, 74452949319, 74528028560, 74602388253, 74676028402, 74748949013, 74821150090, 74892631638, 74963393664,
  75033436172, 75102759169, 75171362662, 75239246656, 75306411159, 75372856177, 75438581717, 75503587787, 75567874394, 75631441546,
  75694289250, 75756417515, 75817826348, 75878515757, 75938485750, 75997736335, 76056267521, 76114079315, 76171171726, 76227544761,
  76283198429, 76338132737, 76392347692, 76445843302, 76498619575, 76550676517, 76602014134, 76652632433, 76702531420, 76751711100,
  76800171478, 76847912558, 76894934344, 76941236839, 76986820046, 77031683966, 77075828601, 77119253950, 77161960012, 77203946785,
  77245214266, 77285762450, 77325591332, 77364700904, 77403091158, 77440762084, 77477713669, 77513945900, 77549458762, 77584252238,
  77618326311, 77651680962, 77684316172, 77716231921, 77747428187, 77777904949, 77807662186, 77836699875, 77865017993, 77892616519,
  77919495429, 77945654702, 77971094315, 77995814246, 78019814474, 78043094978, 78065655737, 78087496731, 78108617941, 78129019348,
  78148700934, 78167662682, 78185904577, 78203426603, 78220228746, 78236310994, 78251673334, 78266315756, 78280238250, 78293440808,
  78305923423, 78317686089, 78328728802, 78339051559, 78348654358, 78357537199, 78365700083, 78373143012, 78379865990, 78385869023,
  78391152119, 78395715285, 78399558532, 78402681872, 78405085318, 78406768885, 78407732588, 78407976446, 78407500477, 78406304702,
  78404389143, 78401753823, 78398398766, 78394323999, 78389529548, 78384015442, 78377781711, 78370828384, 78363155494, 78354763073,
  78345651154, 78335819772, 78325268963, 78313998762, 78302009206, 78289300333, 78275872181, 78261724788, 78246858194, 78231272437,
  78214967558, 78197943596, 78180200591, 78161738584, 78142557614, 78122657720, 78102038942, 78080701319, 78058644889, 78035869690,
  78012375759, 77988163133, 77963231846, 77937581933, 77911213427, 77884126358, 77856320758, 77827796654, 77798554073, 77768593040,
  77737913577, 77706515704, 77674399439, 77641564796, 77608011788, 77573740425, 77538750712, 77503042652, 77466616243, 77429471481,
  77391608357, 77353026858, 77313726965, 77273708656, 77232971904, 77191516675, 77149342931, 77106450626, 77062839710, 77018510125,
  76973461806, 76927694681, 76881208669, 76834003683, 76786079625, 76737436390, 76688073861, 76637991912, 76587190406, 76535669193,
  76483428113, 76430466991, 76376785638, 76322383851, 76267261409, 76211418073, 76154853623, 76097567858, 76039560593, 75980831659,
  75921380904, 75861208191, 75800313404, 75738696438, 75676357202, 75613295620, 75549511630, 75485005183, 75419776244, 75353824791,
  75287150814, 75219754314, 75151635306, 75082793815, 75013229876, 74942943536, 74871934853, 74800203891, 74727750728, 74654575448,
  74580678145, 74506058922, 74430717888, 74354655160, 74277870863, 74200365129, 74122138096, 74043189909, 73963520719, 73883130681,
  73802019956, 73720188710, 73637637113, 73554365340, 73470373568, 73385661979, 73300230762, 73214080120, 73127210255, 73039621373,
  72951313678, 72862287378, 72772542678, 72682079784, 72590898902, 72499000241, 72406384009, 72313050412, 72218999653, 72124231933,
  72028747450, 71932546399, 71835628970, 71737995352, 71639645727, 71540580273, 71440799164, 71340302568, 71239090647, 71137163557,
  71034521448, 70931164465, 70827092750, 70722306432, 70616805634, 70510590469, 70403661041, 70296017446, 70187659768, 70078588082,
  69968802451, 69858302926, 69747089547, 69635162342, 69522521325, 69409166497, 69295097846, 69180315347, 69064818956, 68948608616,
  68831684251, 68714045772, 68595693070, 68476626016, 68356844466, 68236348253, 68115137191, 67993211073, 67870569670, 67747212731,
  67623139980, 67498351117, 67372845816, 67246623725, 67119684464, 66992027626, 66863652772, 66734559435, 66604747113, 66474215274,
  66342963348, 66210990729, 66078296773, 65944880794, 65810742066, 65675879817, 65540293231, 65403981442, 65266943533, 65129178533,
  64990685414, 64851463086, 64711510396, 64570826122, 64429408967, 64287257556, 64144370431, 64000746041, 63856382734, 63711278749,
  63565432205, 63418841085, 63271503219, 63123416263, 62974577663, 62824989541, 62674654065, 62523573283, 62371749082, 62219183394,
  62065878115, 61911835824, 61757057738, 61601545686, 61445301456, 61288326800, 61130623433, 60972193032, 60813037238, 60653157653,
  60492555797, 60331233197, 60169191344, 60006431690, 59842955650, 59678764601, 59513859834, 59348242649, 59181914310, 59014876040,
  58847129025, 58678674362, 58509513159, 58339646486, 58169075372, 57997800807, 57825823742, 57653145087, 57479765713, 57305686396,
  57130907926, 56955431052, 56779256481, 56602384878, 56424816869, 56246553710, 56067597173, 55887947624, 55707605498, 55526571072,
  55344844577, 55162426319, 54979316439, 54795515032, 54611022879, 54425839975, 54239966268, 54053401657, 53866145996, 53678199086,
  53489560679, 53300230609, 53110208525, 52919494023, 52728086647, 52535986026, 52343191593, 52149702726, 51955518891, 51760639349,
  51565063747, 51368791374, 51171821305, 50974152556, 50775784077, 50576714754, 50376943567, 50176469265, 49975290529, 49773405968,
  49570814118, 49367513615, 49163502841, 48958780102, 48753343621, 48547191803, 48340322841, 48132734440, 47924424633, 47715391265,
  47505631912, 47295144367, 47083925978, 46871974387, 46659286679, 46445860127, 46231691803, 46016778640, 45801117473, 45584704976,
  45367537650, 45149611880, 44930923896, 44711469768, 44491245415, 44270246537, 44048468838, 43825907628, 43602558009, 43378414862,
  43153472833, 42927726316, 42701169440, 42473796046, 42245599672, 42016573528, 41786710555, 41556003196, 41324443478, 41092022973,
  40858732752, 40624563334, 40389504631, 40153545874, 39916675566, 39678881289, 39440149637, 39200466059, 38959814657, 38718177948,
  38475536488, 38231868434, 37987148876, 37741348116, 37495071708, 37248327574, 37001102335, 36753377006, 36505159530, 36256447025,
  36007330187, 35757634714, 35507440894, 35256745715, 35005546123, 34753839024, 34501621279, 34248889707, 33995641081, 33741866227,
  33487567731, 33232742226, 32977386294, 32721496469, 32465069230, 32208094815, 31950575798, 31692508496, 31433889184, 31174714054,
  30914972784, 30654667933, 30393795537, 30132351540, 29870331834, 29607732244, 29344548527, 29080776366, 28816404446, 28551435242,
  28285864216, 28019686748, 27752898138, 27485493605, 27217556055, 26949153866, 26680105699, 26410421167, 26140079991, 25869076671,
  25597420994, 25325091872, 25052083510, 24778485028, 24504195231, 24229207939, 23953516876, 23677115605, 23399997570, 23122156093,
  22843601472, 22564309545, 22284273190, 22003485091, 21721955802, 21439659643, 21156588826, 20872754057, 20588128399, 20302761045,
  20016605136, 19729632417, 19441833882, 19153200253, 18863722034, 18573410335, 18282234244, 17990183481, 17697247504, 17403415433,
  17108698581, 16813062932, 16516496631, 16218987489, 15920557248, 15621176758, 15320780636, 15019409430, 14717036668, 14413625234,
  14109200989, 13803703772, 13497169006, 13189522297, 12880784846, 12570927861, 12259930519, 11947776911, 11634442763, 11319902598,
  11004137518, 10687123889, 10368837212, 10049253761, 9728341227, 9406095572, 9082461465, 8757407080, 8430898856, 8102901060,
  7773375497, 7442282388, 7109578177, 6775217439, 6439150835, 6101336919, 5761703827, 5420189760, 5076727691, 4731244096,
  4383658288, 4033881840, 3681816192, 3327355782, 2970369516, 2610716430, 2248234420, 1882733902, 1513992354, 1141738116,
  765639409, 385275768, 0]

private def c169_out : List Nat :=
[0, 313992584, 627349232, 940069662, 1252153592, 1563600741, 1874410830, 2184583579, 2494118710, 2803015944,
  3111275004, 3418895614, 3725877497, 4032220379, 4337923985, 4642988041, 4947412274, 5251196412, 5554340183, 5856843316,
  6158705541, 6459926588, 6760506188, 7060444073, 7359739975, 7658393628, 7956404765, 8253773121, 8550498431, 8846580431,
  9142018858, 9436813449, 9730963943, 10024470078, 10317331593, 10609548229, 10901119726, 11192045826, 11482326271, 11771960804,
  12060949168, 12349291108, 12636986369, 12924034696, 13210435836, 13496189536, 13781295543, 14065753606, 14349563474, 14632724896,
  14915237623, 15197101406, 15478315997, 15758881148, 16038796613, 16318062145, 16596677499, 16874642430, 17151956694, 17428620047,
  17704632246, 17979993049, 18254702215, 18528759503, 18802164672, 19074917483, 19347017698, 19618465078, 19889259385, 20159400383,
  20428887835, 20697721506, 20965901161, 21233426565, 21500297485, 21766513688, 22032074942, 22296981015, 22561231677, 22824826696,
  23087765843, 23350048889, 23611675606, 23872645766, 24132959142, 24392615507, 24651614635, 24909956302, 25167640282, 25424666352,
  25681034289, 25936743870, 26191794873, 26446187077, 26699920261, 26952994205, 27205408690, 27457163497, 27708258408, 27958693205,
  28208467671, 28457581591, 28706034749, 28953826930, 29200957919, 29447427503, 29693235470, 29938381606, 30182865700, 30426687542,
  30669846920, 30912343625, 31154177448, 31395348180, 31635855613, 31875699541, 32114879756, 32353396053, 32591248226, 32828436071,
  33064959384, 33300817961, 33536011600, 33770540098, 34004403254, 34237600868, 34470132739, 34701998667, 34933198454, 35163731902,
  35393598812, 35622798988, 35851332234, 36079198353, 36306397151, 36532928433, 36758792006, 36983987676, 37208515251, 37432374538,
  37655565347, 37878087487, 38099940767, 38321124999, 38541639993, 38761485561, 38980661516, 39199167671, 39417003840, 39634169836,
  39850665475, 40066490572, 40281644944, 40496128407, 40709940778, 40923081876, 41135551519, 41347349525, 41558475715, 41768929909,
  41978711928, 42187821593, 42396258726, 42604023150, 42811114688, 43017533164, 43223278401, 43428350225, 43632748461, 43836472935,
  44039523473, 44241899902, 44443602049, 44644629742, 44844982810, 45044661081, 45243664385, 45441992552, 45639645412, 45836622796,
  46032924535, 46228550461, 46423500406, 46617774203, 46811371685, 47004292686, 47196537040, 47388104582, 47578995146, 47769208568,
  47958744684, 48147603331, 48335784346, 48523287566, 48710112829, 48896259973, 49081728837, 49266519261, 49450631084, 49634064147,
  49816818290, 49998893355, 50180289184, 50361005619, 50541042502, 50720399678, 50899076989, 51077074281, 51254391398, 51431028185,
  51606984489, 51782260156, 51956855032, 52130768966, 52304001805, 52476553398, 52648423594, 52819612243, 52990119195, 53159944301,
  53329087412, 53497548380, 53665327058, 53832423298, 53998836955, 54164567882, 54329615935, 54493980969, 54657662840, 54820661404,
  54982976519, 55144608042, 55305555832, 55465819748, 55625399650, 55784295397, 55942506851, 56100033873, 56256876325, 56413034070,
  56568506970, 56723294890, 56877397694, 57030815248, 57183547417, 57335594067, 57486955066, 57637630280, 57787619578, 57936922829,
  58085539902, 58233470667, 58380714995, 58527272756, 58673143823, 58818328067, 58962825362, 59106635581, 59249758597, 59392194286,
  59533942522, 59675003182, 59815376141, 59955061276, 60094058464, 60232367583, 60369988512, 60506921129, 60643165313, 60778720944,
  60913587902, 61047766068, 61181255322, 61314055546, 61446166622, 61577588432, 61708320858, 61838363784, 61967717092, 62096380667,
  62224354392, 62351638151, 62478231828, 62604135308, 62729348475, 62853871215, 62977703412, 63100844952, 63223295720, 63345055601,
  63466124480, 63586502243, 63706188774, 63825183959, 63943487683, 64061099830, 64178020285, 64294248932, 64409785655, 64524630337,
  64638782861, 64752243110, 64865010966, 64977086312, 65088469030, 65199159002, 65309156111, 65418460238, 65527071266, 65634989078,
  65742213556, 65848744583, 65954582042, 66059725817, 66164175792, 66267931851, 66370993879, 66473361761, 66575035384, 66676014633,
  66776299396, 66875889560, 66974785014, 67072985646, 67170491347, 67267302007, 67363417517, 67458837770, 67553562658, 67647592075,
  67740925916, 67833564077, 67925506453, 68016752943, 68107303444, 68197157856, 68286316079, 68374778015, 68462543565, 68549612633,
  68635985123, 68721660941, 68806639993, 68890922186, 68974507429, 69057395632, 69139586705, 69221080560, 69301877109, 69381976267,
  69461377949, 69540082070, 69618088548, 69695397300, 69772008246, 69847921306, 69923136401, 69997653453, 70071472385, 70144593120,
  70217015584, 70288739703, 70359765403, 70430092611, 70499721256, 70568651267, 70636882573, 70704415106, 70771248796, 70837383576,
  70902819378, 70967556136, 71031593783, 71094932254, 71157571484, 71219511408, 71280751961, 71341293080, 71401134702, 71460276763,
  71518719200, 71576461950, 71633504950, 71689848138, 71745491451, 71800434826, 71854678200, 71908221510, 71961064693, 72013207686,
  72064650424, 72115392843, 72165434878, 72214776463, 72263417532, 72311358018, 72358597853, 72405136968, 72450975293, 72496112757,
  72540549287, 72584284810, 72627319251, 72669652533, 72711284577, 72752215303, 72792444629, 72831972470, 72870798740, 72908923350,
  72946346208, 72983067220, 73019086289, 73054403315, 73089018194, 73122930819, 73156141080, 73188648862, 73220454047, 73251556512,
  73281956129, 73311652765, 73340646282, 73368936536, 73396523377, 73423406648, 73449586186, 73475061819, 73499833367, 73523900664,
  73547263558, 73569921913, 73591875606, 73613124525, 73633668572, 73653507658, 73672641707, 73691070655, 73708794448, 73725813043,
  73742126409, 73757734524, 73772637377, 73786834967, 73800327303, 73813114404, 73825196297, 73836573021, 73847244623, 73857211158,
  73866472691, 73875029294, 73882881050, 73890028050, 73896470393, 73902208186, 73907241544, 73911570588, 73915195449, 73918116262,
  73920333172, 73921846328, 73922655888, 73922762015, 73922164879, 73920864655, 73918861526, 73916155679, 73912747307, 73908636610,
  73903823792, 73898309063, 73892092637, 73885174732, 73877555576, 73869235397, 73860214427, 73850492904, 73840071068, 73828949164,
  73817127441, 73804606151, 73791385550, 73777465896, 73762847451, 73747530479, 73731515248, 73714802028, 73697391091, 73679282711,
  73660477165, 73640974731, 73620775690, 73599880323, 73578288914, 73556001747, 73533019107, 73509341280, 73484968554, 73459901217,
  73434139556, 73407683861, 73380534420, 73352691521, 73324155452, 73294926501, 73265004956, 73234391102, 73203085229, 73171087630,
  73138398596, 73105018417, 73070947381, 73036185773, 73000733876, 72964591970, 72927760333, 72890239242, 72852028972, 72813129793,
  72773541973, 72733265774, 72692301456, 72650649273, 72608309476, 72565282311, 72521568018, 72477166834, 72432078990, 72386304712,
  72339844220, 72292697728, 72244865445, 72196347574, 72147144314, 72097255855, 72046682381, 71995424069, 71943481087, 71890853596,
  71837541749, 71783545691, 71728865558, 71673501476, 71617453564, 71560721931, 71503306675, 71445207884, 71386425637, 71326960003,
  71266811039, 71205978789, 71144463287, 71082264554, 71019382599, 70955817416, 70891568989, 70826637285, 70761022258, 70694723847,
  70627741977, 70560076555, 70491727473, 70422694606, 70352977811, 70282576927, 70211491775, 70139722155, 70067267848, 69994128615,
  69920304194, 69845794301, 69770598628, 69694716843, 69618148589, 69540893480, 69462951104, 69384321020, 69305002755, 69224995806,
  69144299635, 69062913670, 68980837300, 68898069875, 68814610703, 68730459049, 68645614129, 68560075108, 68473841099, 68386911154,
  68299284263, 68210959344, 68121935241, 68032210711, 67941784417, 67850654910, 67758820609, 67666283379, 67573045429, 67479109115,
  67384476221, 67289148510, 67193127699, 67096415507, 66999013634, 66900923758, 66802147537, 66702686579, 66602542500, 66501716893,
  66400211331, 66298027365, 66195166498, 66091630186, 65987419917, 65882537212, 65776983463, 65670760011, 65563868288, 65456309677,
  65348085567, 65239197468, 65129646669, 65019434409, 64908561935, 64797030529, 64684841395, 64571995715, 64458494648, 64344339334,
  64229530889, 64114070439, 63997959088, 63881197887, 63763787865, 63645730061, 63527025492, 63407675214, 63287680200, 63167041304,
  63045759422, 62923835427, 62801270724, 62678065678, 62554221127, 62429737887, 62304616750, 62178858485, 62052463839, 61925433535,
  61797768272, 61669468691, 61540535445, 61410969163, 61280770450, 61149939886, 61018478028, 60886385371, 60753662423, 60620309667,
  60486327561, 60351716537, 60216476965, 60080609226, 59944113676, 59806990646, 59669240439, 59530863333, 59391859578, 59252229397,
  59111972946, 58971090393, 58829581880, 58687447519, 58544687394, 58401301561, 58257290565, 58112655353, 57967395794, 57821511813,
  57675003217, 57527869781, 57380111338, 57231727600, 57082718243, 56933083475, 56782822903, 56631936099, 56480422600, 56328281910,
  56175513495, 56022116785, 55868091275, 55713436319, 55558151233, 55402235294, 55245687845, 55088508081, 54930695157, 54772248295,
  54613166562, 54453449322, 54293095665, 54132104520, 53970474769, 53808205244, 53645294729, 53481742081, 53317545981, 53152705055,
  52987217877, 52821082963, 52654298906, 52486864106, 52318776901, 52150035568, 51980638521, 51810584013, 51639869919, 51468494366,
  51296455337, 51123750605, 50950378111, 50776335451, 50601620445, 50426230486, 50250163106, 50073415683, 49895985486, 49717869707,
  49539065409, 49359569523, 49179378886, 48998490212, 48816900091, 48634604992, 48451601213, 48267885050, 48083452493, 47898299367,
  47712421324, 47525813828, 47338472145, 47150391331, 46961566215, 46771991387, 46581661175, 46390569696, 46198710675, 46006077508,
  45812663232, 45618460489, 45423461486, 45227657951, 45031041076, 44833601478, 44635329051, 44436212911, 44236241275, 44035401302,
  43833678901, 43631058445, 43427522415, 43223050865, 43017619756, 42811799106, 42605648754, 42399195946, 42192346261, 41985097895,
  41777444761, 41569389283, 41360929602, 41152063837, 40942790089, 40733102050, 40523002171, 40312488491, 40101559029, 39890211783,
  39678440207, 39466237672, 39253611220, 39040567978, 38827087335, 38613162432, 38398809816, 38184022596, 37968803311, 37753173650,
  37537097838, 37320568731, 37103588821, 36886165535, 36668286668, 36449949790, 36231152433, 36011892119, 35792166328, 35571977615,
  35351323430, 35130196020, 34908592729, 34686516145, 34463963579, 34240942952, 34017440881, 33793438380, 33568943387, 33343953019,
  33118557969, 32892583933, 32666111194, 32439136737, 32211657507, 31983670405, 31755172290, 31526159977, 31296630237, 31066573891,
  30835993524, 30604885764, 30373247190, 30141074331, 29908363665, 29675105425, 29441302181, 29206950247, 28972045894, 28736585309,
  28500558167, 28263967023, 28026807908, 27789076762, 27550769473, 27311881862, 27072409680, 26832348607, 26591687324, 26350428299,
  26108566989, 25866098770, 25623018937, 25379322703, 25135092969, 24890398108, 24645056776, 24399078579, 24152443232, 23905145229,
  23657194352, 23408569505, 23159264889, 22909369614, 22658782481, 22407497302, 22155507794, 21902807512, 21649389893, 21395248252,
  21140392878, 20884799601, 20628461290, 20371370621, 20113538140, 19854938158, 19595562875, 19335422990, 19074491554, 18812817751,
  18550354711, 18287074167, 18022967102, 17758024227, 17492236034, 17225613620, 16958126061, 16689763062, 16420514068, 16150368185,
  15879336708, 15607385609, 15334503015, 15060676720, 14785928449, 14510229033, 14233513071, 13955821091, 13677126600, 13397392461,
  13116644511, 12834822566, 12551962025, 12267988466, 11982923063, 11696736995, 11409409409, 11120924362, 10831257547, 10540383451,
  10248283138, 9954932933, 9660308294, 9364385449, 9067132038, 8768543972, 8468565864, 8167165823, 7864310225, 7559963264,
  7254086668, 6946640571, 6637581326, 6326863405, 6014437357, 5700261609, 5384264157, 5066383045, 4746551065, 4424694491,
  4100732397, 3774576082, 3446126659, 3115278178, 2781899066, 2445847761, 2106961393, 1765049354, 1419887691, 1071202594,
  718658703, 361828390, 0]

private def c170_m0 : List Nat :=
[0, 282578617, 564555406, 845930327, 1126703341, 1406874408, 1686443489, 1965410545, 2243775537, 2521538426,
  2798699173, 3075257739, 3351214086, 3626568175, 3901319969, 4175469429, 4449016517, 4721961195, 4994303425, 5266043170,
  5537180392, 5807715054, 6077647118, 6346976548, 6615703306, 6883827356, 7151348661, 7418267185, 7684582891, 7950295743,
  8215405705, 8479912741, 8743816815, 9007117891, 9269815934, 9531910909, 9793402780, 10054291512, 10314577071, 10574259421,
  10833338528, 11091814358, 11349686876, 11606956048, 11863621840, 12119684218, 12375143149, 12629998599, 12884250534, 13137898922,
  13390943729, 13643384922, 13895222469, 14146456337, 14397086493, 14647112905, 14896535541, 15145354369, 15393569357, 15641180473,
  15888187686, 16134590964, 16380390276, 16625585591, 16870176877, 17114164104, 17357547242, 17600326259, 17842501126, 18084071812,
  18325038286, 18565400519, 18805158481, 19044312142, 19282861473, 19520806444, 19758147026, 19994883189, 20231014904, 20466542143,
  20701464876, 20935783075, 21169496710, 21402605754, 21635110177, 21867009952, 22098305050, 22328995443, 22559081102, 22788562000,
  23017438108, 23245709399, 23473375844, 23700437416, 23926894087, 24152745830, 24377992616, 24602634418, 24826671209, 25050102961,
  25272929647, 25495151239, 25716767710, 25937779032, 26158185178, 26377986122, 26597181836, 26815772292, 27033757464, 27251137325,
  27467911848, 27684081006, 27899644773, 28114603121, 28328956024, 28542703456, 28755845389, 28968381798, 29180312656, 29391637937,
  29602357614, 29812471662, 30021980054, 30230882764, 30439179767, 30646871037, 30853956548, 31060436275, 31266310192, 31471578274,
  31676240496, 31880296833, 32083747259, 32286591750, 32488830282, 32690462829, 32891489368, 33091909874, 33291724323, 33490932691,
  33689534954, 33887531089, 34084921072, 34281704880, 34477882490, 34673453879, 34868419024, 35062777903, 35256530493, 35449676772,
  35642216719, 35834150311, 36025477527, 36216198345, 36406312745, 36595820705, 36784722205, 36973017224, 37160705742, 37347787739,
  37534263195, 37720132091, 37905394407, 38090050125, 38274099225, 38457541689, 38640377499, 38822606637, 39004229085, 39185244825,
  39365653840, 39545456113, 39724651628, 39903240368, 40081222316, 40258597457, 40435365775, 40611527255, 40787081882, 40962029641,
  41136370517, 41310104496, 41483231564, 41655751708, 41827664914, 41998971169, 42169670460, 42339762774, 42509248099, 42678126424,
  42846397736, 43014062024, 43181119277, 43347569484, 43513412634, 43678648717, 43843277723, 44007299642, 44170714464, 44333522180,
  44495722781, 44657316259, 44818302604, 44978681808, 45138453864, 45297618763, 45456176498, 45614127061, 45771470445, 45928206643,
  46084335648, 46239857454, 46394772054, 46549079442, 46702779612, 46855872558, 47008358274, 47160236755, 47311507995, 47462171989,
  47612228732, 47761678219, 47910520444, 48058755403, 48206383091, 48353403503, 48499816634, 48645622480, 48790821035, 48935412295,
  49079396256, 49222772912, 49365542259, 49507704292, 49649259006, 49790206396, 49930546456, 50070279181, 50209404566, 50347922605,
  50485833293, 50623136623, 50759832589, 50895921184, 51031402401, 51166276233, 51300542672, 51434201710, 51567253339, 51699697550,
  51831534333, 51962763679, 52093385576, 52223400014, 52352806981, 52481606464, 52609798450, 52737382925, 52864359874, 52990729282,
  53116491133, 53241645411, 53366192099, 53490131181, 53613462639, 53736186456, 53858302614, 53979811095, 54100711881, 54221004954,
  54340690297, 54459767891, 54578237718, 54696099760, 54813353999, 54930000418, 55046039000, 55161469727, 55276292583, 55390507550,
  55504114613, 55617113756, 55729504963, 55841288219, 55952463510, 56063030821, 56172990139, 56282341451, 56391084744, 56499220006,
  56606747226, 56713666393, 56819977497, 56925680529, 57030775480, 57135262341, 57239141106, 57342411767, 57445074319, 57547128756,
  57648575074, 57749413269, 57849643339, 57949265281, 58048279094, 58146684778, 58244482332, 58341671758, 58438253058, 58534226235,
  58629591292, 58724348234, 58818497066, 58912037794, 59004970426, 59097294969, 59189011432, 59280119824, 59370620156, 59460512439,
  59549796685, 59638472906, 59726541117, 59814001332, 59900853566, 59987097835, 60072734157, 60157762549, 60242183029, 60325995617,
  60409200332, 60491797196, 60573786229, 60655167454, 60735940894, 60816106572, 60895664512, 60974614739, 61052957279, 61130692158,
  61207819402, 61284339039, 61360251098, 61435555606, 61510252593, 61584342088, 61657824122, 61730698725, 61802965928, 61874625763,
  61945678261, 62016123455, 62085961377, 62155192060, 62223815537, 62291831841, 62359241006, 62426043065, 62492238052, 62557826001,
  62622806945, 62687180919, 62750947956, 62814108089, 62876661352, 62938607779, 62999947403, 63060680256, 63120806371, 63180325780,
  63239238515, 63297544607, 63355244087, 63412336986, 63468823332, 63524703155, 63579976483, 63634643343, 63688703762, 63742157765,
  63795005376, 63847246620, 63898881518, 63949910092, 64000332361, 64050148344, 64099358058, 64147961519, 64195958741, 64243349736,
  64290134515, 64336313087, 64381885458, 64426851633, 64471211616, 64514965406, 64558113002, 64600654400, 64642589593, 64683918571,
  64724641323, 64764757833, 64804268083, 64843172053, 64881469717, 64919161048, 64956246015, 64992724582, 65028596710, 65063862356,
  65098521473, 65132574008, 65166019906, 65198859104, 65231091536, 65262717131, 65293735811, 65324147492, 65353952085, 65383149493,
  65411739614, 65439722337, 65467097544, 65493865109, 65520024896, 65545576760, 65570520566, 65594856187, 65618583508, 65641702425,
  65664212844, 65686114678, 65707407849, 65728092286, 65748167927, 65767634717, 65786492609, 65804741563, 65822381547, 65839412535,
  65855834509, 65871647457, 65886851374, 65901446261, 65915432126, 65928808983, 65941576851, 65953735757, 65965285731, 65976226810,
  65986559037, 65996282461, 66005397136, 66013903121, 66021800480, 66029089281, 66035769597, 66041841506, 66047305089, 66052160432,
  66056407624, 66060046760, 66063077936, 66065501254, 66067316818, 66068524735, 66069125117, 66069118078, 66068503736, 66067282211,
  66065453625, 66063018103, 66059975776, 66056326774, 66052071228, 66047209273, 66041741045, 66035666682, 66028986323, 66021700109,
  66013808183, 66005310689, 65996207771, 65986499576, 65976186249, 65965267938, 65953744791, 65941616956, 65928884582, 65915547818,
  65901606812, 65887061712, 65871912667, 65856159825, 65839803333, 65822843338, 65805279986, 65787113422, 65768343790, 65748971233,
  65728995892, 65708417907, 65687237415, 65665454554, 65643069457, 65620082257, 65596493087, 65572302083, 65547509379, 65522115105,
  65496119388, 65469522351, 65442324115, 65414524795, 65386124504, 65357123353, 65327521448, 65297318892, 65266515782, 65235112210,
  65203108264, 65170504025, 65137299571, 65103494973, 65069090296, 65034085600, 64998480938, 64962276359, 64925471902, 64888067603,
  64850063489, 64811459583, 64772255900, 64732452447, 64692049225, 64651046225, 64609443431, 64567240818, 64524438353, 64481035993,
  64437033686, 64392431370, 64347228974, 64301426417, 64255023608, 64208020444, 64160416813, 64112212591, 64063407643, 64014001821,
  63963994965, 63913386903, 63862177449, 63810366404, 63757953555, 63704938676, 63651321524, 63597101843, 63542279360, 63486853787,
  63430824819, 63374192134, 63316955392, 63259114234, 63200668282, 63141617140, 63081960390, 63021697594, 62960828292, 62899352002,
  62837268218, 62774576409, 62711276018, 62647366461, 62582847128, 62517717378, 62451976540, 62385623912, 62318658758, 62251080306,
  62182887748, 62114080237, 62044656882, 61974616750, 61903958860, 61832682181, 61760785629, 61688268060, 61615128267, 61541364976,
  61466976834, 61391962407, 61316320163, 61240048462, 61163145534, 61085612810, 61007451704, 60928663972, 60849251522, 60769215693,
  60688557808, 60607279144, 60525380987, 60442864602, 60359731238, 60275982124, 60191618446, 60106641395, 60021052146, 59934851854,
  59848041656, 59760622643, 59672595862, 59583962394, 59494723356, 59404879738, 59314432482, 59223382624, 59131731151, 59039479061,
  58946627473, 58853177289, 58759129364, 58664484562, 58569243786, 58473407862, 58376977597, 58279953778, 58182337173, 58084128531,
  57985328612, 57885938155, 57785957851, 57685388370, 57584230394, 57482484584, 57380151645, 57277232199, 57173726752, 57069635855,
  56964960037, 56859700358, 56753856847, 56647430005, 56540420311, 56432828226, 56324654187, 56215898612, 56106561897, 55996644416,
  55886146488, 55775068446, 55663410599, 55551173235, 55438356621, 55324961000, 55210986557, 55096433491, 54981301979, 54865592173,
  54749304203, 54632438137, 54514994059, 54396972027, 54278372076, 54159194217, 54039438435, 53919104691, 53798192921, 53676702995,
  53554634797, 53431988186, 53308762995, 53184959029, 53060576067, 52935614376, 52810074625, 52683956411, 52557259391, 52429983103,
  52302127058, 52173690825, 52044673853, 51915075559, 51784895888, 51654134190, 51522789783, 51390861951, 51258349945, 51125252982,
  50991570244, 50857300978, 50722444294, 50586999265, 50450964926, 50314340379, 50177124582, 50039316452, 49900914976, 49761918988,
  49622327618, 49482139726, 49341354012, 49199969131, 49057983691, 48915396252, 48772205448, 48628409739, 48484007533, 48338997187,
  48193377002, 48047145356, 47900300436, 47752840370, 47604763226, 47456067210, 47306750368, 47156810372, 47006245146, 46855052471,
  46703229922, 46550775240, 46397685827, 46243959307, 46089592880, 45934583888, 45778929519, 45622626854, 45465672898, 45308064530,
  45149798499, 44990871460, 44831279948, 44671020376, 44510089038, 44348482057, 44186195558, 44023225361, 43859567123, 43695216329,
  43530168281, 43364418082, 43197960630, 43030790596, 42862902415, 42694290264, 42524948109, 42354869528, 42184047773, 42012475740,
  41840145932, 41667050422, 41493180807, 41318528151, 41143082949, 40966834976, 40789773236, 40611885839, 40433159844, 40253581068,
  40073133801, 39891800453, 39709561023, 39526391439, 39342834054, 39158887128, 38974610500, 38790031416, 38605055455, 38419680814,
  38233901404, 38047719650, 37861133693, 37674141653, 37486741629, 37298927314, 37110701159, 36922061204, 36733005466, 36543531944,
  36353634092, 36163305281, 35972552554, 35781383036, 35589776117, 35397724938, 35205246047, 35012332551, 34818986990, 34625231054,
  34431028967, 34236373585, 34041267399, 33845717838, 33649712696, 33453249543, 33256325910, 33058939320, 32861087253, 32662772264,
  32463991804, 32264738119, 32065008553, 31864805694, 31664126853, 31462979950, 31261351604, 31059222827, 30856601559, 30653484916,
  30449963590, 30245863278, 30041264263, 29836163531, 29630558025, 29424444648, 29217820258, 29010681670, 28803025654, 28594843033,
  28386136390, 28176902354, 27967137504, 27756838370, 27546001428, 27334616913, 27122687393, 26910209183, 26697178554, 26483591694,
  26269438276, 26054720856, 25839435465, 25623578044, 25407144480, 25190130593, 24972532136, 24754344787, 24535557228, 24316171927,
  24096184341, 23875589846, 23654383737, 23432561228, 23210205219, 22987384082, 22763916474, 22539812001, 22315050379, 22089626101,
  21863548948, 21636797826, 21409366935, 21181345385, 20952631976, 20723220522, 20493104738, 20262278181, 20030734286, 19798466369,
  19565484719, 19331765166, 19097300580, 18862083636, 18626124880, 18389398622, 18151897063, 17913630902, 17674573191, 17434773112,
  17194183796, 16952776976, 16710543636, 16467474486, 16223560017, 15978811327, 15733197492, 15486708217, 15239332947, 14991060788,
  14741903036, 14491825661, 14240816791, 13988864221, 13735989675, 13482163984, 13227321747, 12971503492, 12714682725, 12456822311,
  12197948085, 11937999864, 11677013047, 11414913212, 11151721533, 10887409189, 10621955327, 10355344005, 10087550915, 9818550544,
  9548323956, 9276847476, 9004096561, 8730047440, 8454667754, 8177953413, 7899849029, 7620322712, 7339340838, 7056867601,
  6772864729, 6487292357, 6200106837, 5911262641, 5620710317, 5328408293, 5034284566, 4738277178, 4440318922, 4140336072,
  3838247702, 3533965111, 3227389413, 2918414656, 2606909268, 2292731688, 1975719045, 1655680731, 1332392792, 1005581419,
  674911253, 339954665, 0]

private def c170_out : List Nat :=
[0, 281470354, 562340340, 842609929, 1122279093, 1401347804, 1679816033, 1957683752, 2234950933, 2511617547,
  2787683567, 3063148965, 3338013714, 3612277785, 3885941151, 4159003785, 4431465659, 4703326746, 4974587019, 5245246450,
  5515305013, 5784762681, 6053619427, 6321875225, 6589530048, 6856583869, 7123036662, 7388888401, 7654139060, 7918788613,
  8182837034, 8446284297, 8709130377, 8971375247, 9233018883, 9494061259, 9754502350, 10014342131, 10273580576, 10532217661,
  10790253361, 11047687652, 11304520509, 11560751908, 11816381824, 12071410233, 12325837111, 12579662434, 12832886178, 13085508320,
  13337528836, 13588947702, 13839764896, 14089980393, 14339594171, 14588606207, 14837016478, 15084824961, 15332031634, 15578636473,
  15824639457, 16070040563, 16314839769, 16559037053, 16802632393, 17045625767, 17288017153, 17529806530, 17770993876, 18011579169,
  18251562389, 18490943513, 18729722521, 18967899392, 19205474105, 19442446638, 19678816971, 19914585084, 20149750955, 20384314564,
  20618275891, 20851634915, 21084391616, 21316545973, 21548097967, 21779047577, 22009394783, 22239139564, 22468281901, 22696821774,
  22924759163, 23152094048, 23378826409, 23604956226, 23830483479, 24055408149, 24279730215, 24503449658, 24726566458, 24949080595,
  25170992049, 25392300801, 25613006831, 25833110119, 26052610645, 26271508390, 26489803334, 26707495458, 26924584741, 27141071164,
  27356954708, 27572235353, 27786913079, 28000987867, 28214459697, 28427328549, 28639594405, 28851257245, 29062317049, 29272773798,
  29482627473, 29691878055, 29900525524, 30108569861, 30316011048, 30522849065, 30729083893, 30934715513, 31139743907, 31344169055,
  31547990940, 31751209542, 31953824843, 32155836825, 32357245469, 32558050757, 32758252671, 32957851193, 33156846305, 33355237990,
  33553026229, 33750211005, 33946792301, 34142770100, 34338144384, 34532915137, 34727082341, 34920645980, 35113606037, 35305962496,
  35497715341, 35688864555, 35879410123, 36069352029, 36258690258, 36447424794, 36635555621, 36823082725, 37010006091, 37196325705,
  37382041552, 37567153617, 37751661887, 37935566348, 38118866986, 38301563788, 38483656741, 38665145831, 38846031046, 39026312374,
  39205989802, 39385063318, 39563532910, 39741398566, 39918660275, 40095318026, 40271371808, 40446821610, 40621667422, 40795909233,
  40969547034, 41142580814, 41315010565, 41486836276, 41658057939, 41828675546, 41998689087, 42168098554, 42336903940, 42505105236,
  42672702435, 42839695529, 43006084512, 43171869376, 43337050115, 43501626722, 43665599191, 43828967517, 43991731693, 44153891714,
  44315447574, 44476399269, 44636746793, 44796490142, 44955629312, 45114164297, 45272095094, 45429421699, 45586144108, 45742262318,
  45897776325, 46052686126, 46206991717, 46360693096, 46513790260, 46666283206, 46818171931, 46969456433, 47120136710, 47270212759,
  47419684578, 47568552165, 47716815517, 47864474633, 48011529510, 48157980146, 48303826540, 48449068689, 48593706591, 48737740244,
  48881169646, 49023994795, 49166215688, 49307832323, 49448844697, 49589252808, 49729056653, 49868256229, 50006851532, 50144842559,
  50282229307, 50419011771, 50555189948, 50690763832, 50825733419, 50960098704, 51093859680, 51227016342, 51359568683, 51491516696,
  51622860373, 51753599706, 51883734687, 52013265306, 52142191552, 52270513415, 52398230883, 52525343943, 52651852583, 52777756788,
  52903056545, 53027751838, 53151842652, 53275328972, 53398210782, 53520488065, 53642160805, 53763228986, 53883692590, 54003551601,
  54122806001, 54241455774, 54359500903, 54476941370, 54593777159, 54710008253, 54825634636, 54940656291, 55055073202, 55168885353,
  55282092729, 55394695314, 55506693093, 55618086052, 55728874177, 55839057454, 55948635870, 56057609413, 56165978070, 56273741830,
  56380900681, 56487454613, 56593403616, 56698747681, 56803486799, 56907620962, 57011150163, 57114074395, 57216393652, 57318107929,
  57419217221, 57519721525, 57619620837, 57718915155, 57817604478, 57915688805, 58013168136, 58110042471, 58206311812, 58301976162,
  58397035523, 58491489900, 58585339297, 58678583720, 58771223175, 58863257669, 58954687211, 59045511809, 59135731473, 59225346213,
  59314356040, 59402760966, 59490561004, 59577756168, 59664346472, 59750331931, 59835712560, 59920488377, 60004659398, 60088225642,
  60171187127, 60253543873, 60335295900, 60416443228, 60496985880, 60576923877, 60656257242, 60734985998, 60813110169, 60890629780,
  60967544857, 61043855425, 61119561510, 61194663139, 61269160340, 61343053141, 61416341570, 61489025655, 61561105426, 61632580913,
  61703452145, 61773719153, 61843381967, 61912440618, 61980895137, 62048745555, 62115991904, 62182634215, 62248672519, 62314106848,
  62378937234, 62443163708, 62506786301, 62569805045, 62632219971, 62694031110, 62755238492, 62815842148, 62875842108, 62935238402,
  62994031059, 63052220108, 63109805577, 63166787493, 63223165883, 63278940774, 63334112191, 63388680158, 63442644699, 63496005837,
  63548763594, 63600917990, 63652469045, 63703416776, 63753761201, 63803502336, 63852640194, 63901174788, 63949106129, 63996434227,
  64043159089, 64089280720, 64134799125, 64179714305, 64224026259, 64267734985, 64310840478, 64353342730, 64395241731, 64436537469,
  64477229928, 64517319089, 64556804932, 64595687431, 64633966559, 64671642284, 64708714572, 64745183383, 64781048675, 64816310402,
  64850968512, 64885022950, 64918473655, 64951320563, 64983563603, 65015202700, 65046237772, 65076668732, 65106495487, 65135717937,
  65164335975, 65192349487, 65219758351, 65246562436, 65272761604, 65298355705, 65323344600, 65347728158, 65371506260, 65394678798,
  65417245674, 65439206796, 65460562082, 65481311458, 65501454856, 65520992217, 65539923490, 65558248630, 65575967601, 65593080372,
  65609586920, 65625487229, 65640781289, 65655469096, 65669550653, 65683025970, 65695895061, 65708157947, 65719814654, 65730865215,
  65741309667, 65751148053, 65760380423, 65769006831, 65777027335, 65784441998, 65791250888, 65797454077, 65803051642, 65808043663,
  65812430224, 65816211413, 65819387323, 65821958049, 65823923690, 65825284348, 65826040128, 65826191140, 65825737495, 65824679308,
  65823016696, 65820749778, 65817878679, 65814403523, 65810324436, 65805641547, 65800354986, 65794464885, 65787971378, 65780874600,
  65773174688, 65764871779, 65755966013, 65746457529, 65736346468, 65725632971, 65714317180, 65702399237, 65689879285, 65676757467,
  65663033925, 65648708802, 65633782240, 65618254380, 65602125364, 65585395333, 65568064426, 65550132782, 65531600539, 65512467834,
  65492734802, 65472401576, 65451468288, 65429935068, 65407802044, 65385069343, 65361737091, 65337805418, 65313274452, 65288144316,
  65262415131, 65236087014, 65209160079, 65181634436, 65153510191, 65124787448, 65095466308, 65065546866, 65035029213, 65003913436,
  64972199615, 64939887826, 64906978139, 64873470619, 64839365326, 64804662312, 64769361625, 64733463306, 64696967389, 64659873903,
  64622182868, 64583894301, 64545008211, 64505524599, 64465443458, 64424764774, 64383488524, 64341614676, 64299143191, 64256074020,
  64212407104, 64168142375, 64123279755, 64077819157, 64031760483, 63985103625, 63937848463, 63889994868, 63841542697, 63792491796,
  63742841999, 63692593127, 63641744988, 63590297376, 63538250073, 63485602845, 63432355444, 63378507606, 63324059053, 63269009490,
  63213358605, 63157106070, 63100251538, 63042794644, 62984735005, 62926072217, 62866805856, 62806935478, 62746460617, 62685380783,
  62623695464, 62561404123, 62498506197, 62435001096, 62370888203, 62306166871, 62240836422, 62174896148, 62108345307, 62041183121,
  61973408775, 61905021415, 61836020145, 61766404026, 61696172070, 61625323240, 61553856444, 61481770533, 61409064295, 61335736448,
  61261785634, 61187210411, 61112009242, 61036180482, 60959722353, 60882636276, 60804923653, 60726586230, 60647625904, 60568044004,
  60487841841, 60407020683, 60325581804, 60243526461, 60160855891, 60077571312, 59993673900, 59909164837, 59824045287, 59738316395,
  59651979288, 59565035048, 59477484711, 59389329348, 59300570067, 59211207848, 59121243623, 59030678418, 58939513212, 58847748993,
  58755386870, 58662427736, 58568872436, 58474721826, 58379976799, 58284638171, 58188706741, 58092183286, 57995068566, 57897363321,
  57799068302, 57700184239, 57600711814, 57500651689, 57400004537, 57298771010, 57196951805, 57094547535, 56991558698, 56887985835,
  56783829468, 56679090649, 56573769398, 56467866208, 56361381550, 56254315876, 56146669616, 56038443179, 55929636953, 55820251305,
  55710286546, 55599743000, 55488620969, 55376920734, 55264642553, 55151786662, 55038353238, 54924342473, 54809754535, 54694589570,
  54578847700, 54462528986, 54345633504, 54228161305, 54110112417, 53991486843, 53872284562, 53752505528, 53632149669, 53511216847,
  53389706940, 53267619800, 53144955253, 53021713097, 52897893104, 52773495535, 52648521051, 52522969244, 52396839763, 52270132140,
  52142845878, 52014980541, 51886535570, 51757510377, 51627904900, 51497718482, 51366950435, 51235600037, 51103666533, 50971149133,
  50838047013, 50704359414, 50570085439, 50435224155, 50299774591, 50163735844, 50027106865, 49889886565, 49752073925, 49613667774,
  49474667235, 49335071163, 49194878251, 49054087149, 48912696459, 48770704735, 48628110606, 48484912526, 48341108899, 48196698074,
  48051678348, 47906048093, 47759805490, 47612948663, 47465475673, 47317384721, 47168673848, 47019340720, 46869383256, 46718799232,
  46567586218, 46415741950, 46263263824, 46110149459, 45956396051, 45802000936, 45646961296, 45491274209, 45334936674, 45177945565,
  45020297626, 44861989507, 44703017739, 44543378729, 44383068766, 44222083970, 44060420460, 43898074051, 43735040396, 43571314975,
  43406893085, 43241769825, 43075940088, 42909398541, 42742139614, 42574157480, 42405446100, 42235999047, 42065809569, 41894870558,
  41723174513, 41550713502, 41377479117, 41203462419, 41028653898, 40853043325, 40676619699, 40499371127, 40321284663, 40142346120,
  39962539784, 39781848061, 39600250945, 39417724362, 39234809978, 39051506053, 38867872426, 38683936343, 38499603382, 38314871741,
  38129735332, 37944196579, 37758253623, 37571904583, 37385147560, 37197976246, 37010393091, 36822396136, 36633983398, 36445152876,
  36255898025, 36066212215, 35876102488, 35685575971, 35494612053, 35303203875, 35111367984, 34919097489, 34726394929, 34533281993,
  34339722906, 34145710524, 33951247339, 33756340778, 33560978636, 33365158483, 33168877851, 32972134262, 32774925196, 32577253207,
  32379115747, 32180505062, 31981418496, 31781858637, 31581822796, 31381318894, 31180333548, 30978847772, 30776869504, 30574395861,
  30371517535, 30168060223, 29964104209, 29759646477, 29554683972, 29349213595, 29143232205, 28936736617, 28729723602, 28522183981,
  28314120339, 28105529304, 27896407455, 27686751321, 27476557380, 27265815865, 27054529345, 26842694136, 26630306507, 26417362647,
  26203852229, 25989777809, 25775135419, 25559920998, 25344130434, 25127759548, 24910804091, 24693259743, 24475115185, 24256372885,
  24037028300, 23817076806, 23596513698, 23375334189, 23153621180, 22931443044, 22708618436, 22485156964, 22261038342, 22036257064,
  21810822911, 21584714789, 21357926898, 21130548348, 20902477940, 20673709486, 20444236703, 20214053146, 19983152252, 19751527335,
  19519188686, 19286112134, 19052290548, 18817716604, 18582400848, 18346317591, 18109459033, 17871835873, 17633421162, 17394264084,
  17154317769, 16913553950, 16671963610, 16429537460, 16186265992, 15942160303, 15697189469, 15451343195, 15204610926, 14956981767,
  14708467015, 14459032641, 14208666772, 13957357202, 13705125656, 13451942965, 13197743728, 12942568473, 12686390707, 12429173293,
  12170942068, 11911636848, 11651293031, 11389836197, 11127287519, 10863618176, 10598807314, 10332838992, 10065688902, 9797331531,
  9527747943, 9256914463, 8984806549, 8711400429, 8436663743, 8160592402, 7883131018, 7604247702, 7323908828, 7042078592,
  6758718720, 6473789348, 6187246828, 5899045632, 5609136309, 5317477286, 5023996559, 4728632172, 4431316917, 4131977068,
  3830531699, 3526892109, 3220959411, 2912627654, 2601765267, 2288230687, 1971861044, 1652465730, 1329820791, 1003652419,
  673625253, 339311665, 0]

private def c171_out : List Nat :=
[0, 279257804, 557919215, 835984216, 1113452789, 1390324917, 1666600583, 1942279771, 2217362463, 2491848642,
  2765738292, 3039031396, 3311727937, 3583827898, 3855331263, 4126238015, 4396548138, 4666261615, 4935378430, 5203898567,
  5471822009, 5739148741, 6005878746, 6272012008, 6537548511, 6802488240, 7066831178, 7330577310, 7593726620, 7856279093,
  8118234713, 8379593464, 8640355331, 8900520299, 9160088352, 9419059475, 9677433654, 9935210873, 10192391117, 10448974371,
  10704960620, 10960349850, 11215142046, 11469337193, 11722935277, 11975936283, 12228340197, 12480147005, 12731356692, 12981969245,
  13231984649, 13481402890, 13730223954, 13978447827, 14226074496, 14473103946, 14719536164, 14965371137, 15210608851, 15455249292,
  15699292447, 15942738302, 16185586845, 16427838062, 16669491940, 16910548465, 17151007625, 17390869406, 17630133796, 17868800782,
  18106870350, 18344342488, 18581217183, 18817494423, 19053174194, 19288256484, 19522741280, 19756628570, 19989918341, 20222610580,
  20454705274, 20686202411, 20917101979, 21147403964, 21377108354, 21606215137, 21834724299, 22062635829, 22289949713, 22516665939,
  22742784493, 22968305364, 23193228538, 23417554002, 23641281744, 23864411751, 24086944010, 24308878507, 24530215230, 24750954166,
  24971095302, 25190638625, 25409584121, 25627931778, 25845681582, 26062833520, 26279387579, 26495343746, 26710702007, 26925462350,
  27139624761, 27353189226, 27566155733, 27778524268, 27990294817, 28201467368, 28412041907, 28622018421, 28831396896, 29040177320,
  29248359679, 29455943959, 29662930148, 29869318232, 30075108198, 30280300033, 30484893724, 30688889258, 30892286622, 31095085803,
  31297286788, 31498889564, 31699894118, 31900300438, 32100108511, 32299318324, 32497929865, 32695943122, 32893358082, 33090174733,
  33286393062, 33482013058, 33677034709, 33871458002, 34065282926, 34258509470, 34451137622, 34643167370, 34834598704, 35025431612,
  35215666083, 35405302106, 35594339670, 35782778765, 35970619381, 36157861507, 36344505133, 36530550249, 36715996845, 36900844911,
  37085094438, 37268745416, 37451797837, 37634251691, 37816106970, 37997363664, 38178021766, 38358081267, 38537542159, 38716404434,
  38894668084, 39072333102, 39249399480, 39425867211, 39601736288, 39777006705, 39951678455, 40125751531, 40299225927, 40472101637,
  40644378656, 40816056977, 40987136596, 41157617507, 41327499705, 41496783185, 41665467942, 41833553973, 42001041272, 42167929836,
  42334219661, 42499910743, 42665003079, 42829496665, 42993391498, 43156687576, 43319384895, 43481483453, 43642983247, 43803884275,
  43964186534, 44123890023, 44282994740, 44441500683, 44599407850, 44756716240, 44913425852, 45069536684, 45225048735, 45379962004,
  45534276490, 45687992192, 45841109110, 45993627243, 46145546589, 46296867149, 46447588922, 46597711907, 46747236103, 46896161510,
  47044488128, 47192215955, 47339344992, 47485875237, 47631806690, 47777139350, 47921873216, 48066008287, 48209544562, 48352482040,
  48494820719, 48636560597, 48777701673, 48918243945, 49058187410, 49197532066, 49336277910, 49474424940, 49611973151, 49748922540,
  49885273103, 50021024835, 50156177731, 50290731786, 50424686994, 50558043348, 50690800841, 50822959466, 50954519214, 51085480077,
  51215842044, 51345605106, 51474769251, 51603334467, 51731300741, 51858668060, 51985436409, 52111605775, 52237176142, 52362147495,
  52486519818, 52610293095, 52733467310, 52856042446, 52978018486, 53099395414, 53220173213, 53340351865, 53459931353, 53578911661,
  53697292771, 53815074667, 53932257331, 54048840747, 54164824899, 54280209770, 54394995344, 54509181606, 54622768541, 54735756133,
  54848144367, 54959933230, 55071122707, 55181712786, 55291703453, 55401094696, 55509886503, 55618078862, 55725671763, 55832665195,
  55939059149, 56044853616, 56150048587, 56254644054, 56358640010, 56462036449, 56564833365, 56667030753, 56768628608, 56869626926,
  56970025705, 57069824942, 57169024635, 57267624784, 57365625389, 57463026450, 57559827969, 57656029947, 57751632388, 57846635295,
  57941038673, 58034842527, 58128046863, 58220651688, 58312657009, 58404062835, 58494869174, 58585076036, 58674683432, 58763691373,
  58852099871, 58939908939, 59027118590, 59113728838, 59199739698, 59285151185, 59369963316, 59454176107, 59537789576, 59620803742,
  59703218623, 59785034238, 59866250607, 59946867751, 60026885691, 60106304449, 60185124047, 60263344508, 60340965856, 60417988114,
  60494411307, 60570235460, 60645460598, 60720086746, 60794113931, 60867542180, 60940371519, 61012601975, 61084233576, 61155266349,
  61225700322, 61295535524, 61364771982, 61433409725, 61501448781, 61568889178, 61635730945, 61701974111, 61767618703, 61832664750,
  61897112279, 61960961319, 62024211897, 62086864040, 62148917775, 62210373129, 62271230128, 62331488798, 62391149164, 62450211250,
  62508675080, 62566540678, 62623808066, 62680477266, 62736548298, 62792021183, 62846895939, 62901172584, 62954851135, 63007931608,
  63060414017, 63112298375, 63163584694, 63214272984, 63264363253, 63313855509, 63362749757, 63411046000, 63458744241, 63505844479,
  63552346711, 63598250933, 63643557139, 63688265319, 63732375462, 63775887554, 63818801578, 63861117515, 63902835342, 63943955034,
  63984476563, 64024399896, 64063724999, 64102451832, 64140580353, 64178110515, 64215042268, 64251375557, 64287110322, 64322246500,
  64356784022, 64390722814, 64424062797, 64456803886, 64488945991, 64520489014, 64551432853, 64581777397, 64611522529, 64640668123,
  64669214047, 64697160158, 64724506304, 64751252343, 64777398142, 64802943575, 64827888528, 64852232899, 64875976593, 64899119524,
  64921661613, 64943602789, 64964942988, 64985682154, 65005820239, 65025357201, 65044293004, 65062627621, 65080361030, 65097493216,
  65114024171, 65129953892, 65145282382, 65160009651, 65174135714, 65187660591, 65200584308, 65212906896, 65224628393, 65235748841,
  65246268288, 65256186786, 65265504392, 65274221167, 65282337177, 65289852491, 65296767184, 65303081333, 65308795019, 65313908328,
  65318421348, 65322334172, 65325646894, 65328359613, 65330472430, 65331985451, 65332898783, 65333212535, 65332926820, 65332041753,
  65330557453, 65328474039, 65325791633, 65322510357, 65318630336, 65314151697, 65309074567, 65303399076, 65297125355, 65290253535,
  65282783749, 65274716130, 65266050813, 65256787932, 65246927622, 65236470019, 65225415258, 65213763475, 65201514805, 65188669384,
  65175227347, 65161188828, 65146553961, 65131322879, 65115495715, 65099072599, 65082053662, 65064439032, 65046228836, 65027423200,
  65008022248, 64988026102, 64967434882, 64946248706, 64924467693, 64902091964, 64879121638, 64855556830, 64831397653, 64806644215,
  64781296622, 64755354975, 64728819371, 64701689906, 64673966672, 64645649756, 64616739240, 64587235202, 64557137713, 64526446841,
  64495162648, 64463285190, 64430814517, 64397750674, 64364093699, 64329843625, 64295000478, 64259564278, 64223535037, 64186912762,
  64149697454, 64111889106, 64073487703, 64034493222, 63994905631, 63954724891, 63913950954, 63872583762, 63830623249, 63788069338,
  63744921944, 63701180972, 63656846315, 63611917857, 63566395472, 63520279022, 63473568357, 63426263315, 63378363723, 63329869394,
  63280780129, 63231095716, 63180815928, 63129940525, 63078469253, 63026401841, 62973738004, 62920477441, 62866619834, 62812164848,
  62757112131, 62701461312, 62645212002, 62588363792, 62530916252, 62472868934, 62414221366, 62354973055, 62295123484, 62234672111,
  62173618369, 62111961665, 62049701378, 61986836858, 61923367425, 61859292367, 61794610941, 61729322366, 61663425826, 61596920466,
  61529805389, 61462079655, 61393742277, 61324792219, 61255228390, 61185049643, 61114254768, 61042842486, 60970811444, 60898160205,
  60824887237, 60750990902, 60676469430, 60601324220, 60525556651, 60449168085, 60372160226, 60294534926, 60216293475, 60137437145,
  60057967164, 59977884769, 59897191177, 59815887587, 59733975181, 59651455096, 59568328478, 59484596453, 59400260131, 59315320602,
  59229778913, 59143636064, 59056893092, 58969551069, 58881610941, 58793073607, 58703940058, 58614211240, 58523888107, 58432971734,
  58341462982, 58249362664, 58156671603, 58063390661, 57969520624, 57875062258, 57780016310, 57684383510, 57588164567, 57491360202,
  57393971116, 57295997962, 57197441372, 57098301990, 56998580440, 56898277390, 56797393426, 56695929017, 56593884678, 56491260904,
  56388058717, 56284278113, 56179919558, 56074983498, 55969470359, 55863380545, 55756714440, 55649472408, 55541654790, 55433261873,
  55324293957, 55214751320, 55104634219, 54993942889, 54882677543, 54770838335, 54658425435, 54545438988, 54431879118, 54317745926,
  54203039451, 54087759747, 53971906845, 53855480752, 53738481451, 53620908900, 53502763033, 53384043759, 53264750921, 53144884378,
  53024443962, 52903429481, 52781840714, 52659677416, 52536939826, 52413628583, 52289743261, 52165283493, 52040248795, 51914638654,
  51788452618, 51661690112, 51534350533, 51406433801, 51277939246, 51148866164, 51019213820, 50888981445, 50758168236, 50626773355,
  50494796030, 50362235352, 50229090375, 50095360117, 49961043662, 49826139950, 49690647882, 49554566426, 49417894401, 49280630918,
  49142774821, 49004324795, 48865279480, 48725637469, 48585397309, 48444557618, 48303116844, 48161073382, 48018425575, 47875171713,
  47731310160, 47586839093, 47441756628, 47296060823, 47149749872, 47002821811, 46855274304, 46707105265, 46558312467, 46408893477,
  46258846029, 46108167517, 45956855558, 45804907347, 45652320220, 45499091360, 45345217844, 45190696674, 45035524725, 44879698744,
  44723215384, 44566071181, 44408262546, 44249785772, 44090636986, 43930812313, 43770307577, 43609118439, 43447240389, 43284668735,
  43121398588, 42957424854, 42792742214, 42627345113, 42461227741, 42294384078, 42126807718, 41958491930, 41789429630, 41619613343,
  41449035166, 41277686723, 41105559108, 40932642848, 40758927756, 40584402876, 40409056365, 40232875334, 40055845660, 39877951700,
  39699175943, 39519498478, 39338895350, 39157906153, 38976529155, 38794762616, 38612666375, 38430267678, 38247472103, 38064277848,
  37880678825, 37696677458, 37512271888, 37327460234, 37142240597, 36956606668, 36770560899, 36584101330, 36397225978, 36209932842,
  36022215377, 35834066952, 35645494611, 35456505480, 35267078947, 35077208155, 34886909650, 34696176541, 34505011366, 34313435816,
  34121414115, 33928939119, 33736013320, 33542644145, 33348819389, 33154536622, 32959793376, 32764587173, 32568915493, 32372780890,
  32176180816, 31979107517, 31781558337, 31583535864, 31385037409, 31186070893, 30986622933, 30786674543, 30586233661, 30385297404,
  30183956464, 29982036538, 29779617910, 29576697564, 29373272444, 29169339453, 28964895449, 28759937247, 28554461618, 28348459383,
  28141933127, 27934879477, 27727295014, 27519176266, 27310519710, 27101315581, 26891566447, 26681268623, 26470418380, 26259011906,
  26047038874, 25834501840, 25621396836, 25407719801, 25193466623, 24978633122, 24763215051, 24547208089, 24330600916, 24113396002,
  23895588803, 23677174695, 23458148973, 23238506850, 23018331227, 22797690477, 22576403255, 22354479169, 22131897933, 21908654041,
  21684757274, 21460186538, 21234936033, 21009094869, 20782561847, 20555330779, 20327395382, 20098749211, 19869385703, 19639298172,
  19408496909, 19176957742, 18944673542, 18711636984, 18477858614, 18243312743, 18007991571, 17771905796, 17535028471, 17297408779,
  17058999849, 16819773416, 16579720462, 16338831698, 16097097616, 15854529313, 15611095864, 15366786975, 15121592092, 14875500319,
  14628522953, 14380625964, 14131797480, 13882025296, 13631331136, 13379685831, 13127023980, 12873386111, 12618745731, 12363065703,
  12106371864, 11848604029, 11589797598, 11329878150, 11068866857, 10806734900, 10543461424, 10279030488, 10013417784, 9746597799,
  9478551597, 9209255503, 8938684974, 8666816240, 8393616940, 8119082985, 7843158987, 7565813056, 7287011568, 7006718717,
  6724896231, 6441504245, 6156499111, 5869835301, 5581463363, 5291341726, 4999398385, 4705571383, 4409793514, 4111991050,
  3812083067, 3509980863, 3205585551, 2898791180, 2589466179, 2277468985, 1962636728, 1644778800, 1323671247, 999040261,
  670550481, 337774279, 0]

private def c172_out : List Nat :=
[0, 278429930, 556265566, 833506888, 1110153878, 1386206517, 1661664786, 1936528666, 2210798138, 2484473183,
  2757553783, 3030039920, 3301931575, 3573228729, 3843931365, 4114039464, 4383553008, 4652471978, 4920796357, 5188526127,
  5455661270, 5722201768, 5988147604, 6253498760, 6518255218, 6782416961, 7045983971, 7308956232, 7571333726, 7833116436,
  8094304344, 8354897434, 8614895689, 8874299092, 9133107627, 9391321277, 9648940025, 9905963855, 10162392750, 10418226694,
  10673465671, 10928109665, 11182158660, 11435612640, 11688471589, 11940735491, 12192404331, 12443478092, 12693956760, 12943840319,
  13193128753, 13441822047, 13689920186, 13937423155, 14184330939, 14430643523, 14676360891, 14921483029, 15166009923, 15409941557,
  15653277917, 15896018989, 16138164758, 16379715209, 16620670328, 16861030101, 17100794514, 17339963552, 17578537201, 17816515448,
  18053898278, 18290685677, 18526877631, 18762474127, 18997475150, 19231880687, 19465690724, 19698905247, 19931524242, 20163547695,
  20394975593, 20625807922, 20856044668, 21085685818, 21314731358, 21543181274, 21771035552, 21998294179, 22224957140, 22451024422,
  22676496011, 22901371894, 23125652056, 23349336483, 23572425162, 23794918079, 24016815219, 24238116569, 24458822115, 24678931842,
  24898445737, 25117363785, 25335685973, 25553412286, 25770542710, 25987077232, 26203015836, 26418358509, 26633105237, 26847256005,
  27060810800, 27273769607, 27486132412, 27697899201, 27909069959, 28119644673, 28329623328, 28539005911, 28747792407, 28955982802,
  29163577082, 29370575234, 29576977243, 29782783095, 29987992776, 30192606273, 30396623572, 30600044659, 30802869520, 31005098142,
  31206730511, 31407766614, 31608206437, 31808049967, 32007297190, 32205948094, 32404002665, 32601460891, 32798322758, 32994588254,
  33190257366, 33385330082, 33579806389, 33773686274, 33966969726, 34159656732, 34351747280, 34543241359, 34734138956, 34924440061,
  35114144661, 35303252745, 35491764303, 35679679323, 35866997794, 36053719706, 36239845048, 36425373809, 36610305980, 36794641550,
  36978380509, 37161522848, 37344068557, 37526017627, 37707370049, 37888125813, 38068284911, 38247847334, 38426813074, 38605182122,
  38782954470, 38960130110, 39136709035, 39312691237, 39488076709, 39662865443, 39837057433, 40010652672, 40183651153, 40356052871,
  40527857818, 40699065989, 40869677378, 41039691980, 41209109789, 41377930800, 41546155008, 41713782408, 41880812995, 42047246765,
  42213083714, 42378323838, 42542967132, 42707013593, 42870463217, 43033316001, 43195571942, 43357231036, 43518293280, 43678758672,
  43838627209, 43997898888, 44156573707, 44314651664, 44472132756, 44629016981, 44785304338, 44940994824, 45096088438, 45250585178,
  45404485042, 45557788029, 45710494137, 45862603365, 46014115711, 46165031174, 46315349752, 46465071444, 46614196248, 46762724163,
  46910655188, 47057989321, 47204726560, 47350866904, 47496410351, 47641356899, 47785706546, 47929459290, 48072615128, 48215174058,
  48357136078, 48498501184, 48639269373, 48779440642, 48919014987, 49057992405, 49196372890, 49334156439, 49471343046, 49607932705,
  49743925411, 49879321158, 50014119938, 50148321744, 50281926569, 50414934403, 50547345238, 50679159064, 50810375870, 50940995645,
  51071018377, 51200444052, 51329272658, 51457504179, 51585138601, 51712175909, 51838616087, 51964459119, 52089704987, 52214353675,
  52338405166, 52461859443, 52584716487, 52706976281, 52828638807, 52949704047, 53070171983, 53190042597, 53309315871, 53427991787,
  53546070328, 53663551476, 53780435213, 53896721522, 54012410387, 54127501790, 54241995715, 54355892146, 54469191068, 54581892465,
  54693996322, 54805502625, 54916411359, 55026722511, 55136436068, 55245552018, 55354070348, 55461991047, 55569314104, 55676039509,
  55782167252, 55887697324, 55992629716, 56096964421, 56200701431, 56303840740, 56406382342, 56508326232, 56609672406, 56710420860,
  56810571591, 56910124596, 57009079874, 57107437424, 57205197247, 57302359342, 57398923711, 57494890357, 57590259282, 57685030489,
  57779203983, 57872779770, 57965757854, 58058138243, 58149920944, 58241105965, 58331693314, 58421683002, 58511075038, 58599869433,
  58688066199, 58775665348, 58862666893, 58949070848, 59034877227, 59120086045, 59204697318, 59288711062, 59372127294, 59454946031,
  59537167291, 59618791093, 59699817456, 59780246400, 59860077945, 59939312112, 60017948922, 60095988397, 60173430560, 60250275433,
  60326523039, 60402173402, 60477226546, 60551682495, 60625541274, 60698802908, 60771467422, 60843534842, 60915005193, 60985878501,
  61056154792, 61125834092, 61194916427, 61263401823, 61331290306, 61398581903, 61465276639, 61531374540, 61596875632, 61661779941,
  61726087491, 61789798308, 61852912416, 61915429840, 61977350603, 62038674729, 62099402240, 62159533159, 62219067507, 62278005305,
  62336346574, 62394091332, 62451239599, 62507791391, 62563746726, 62619105619, 62673868084, 62728034135, 62781603784, 62834577041,
  62886953916, 62938734417, 62989918550, 63040506320, 63090497730, 63139892781, 63188691473, 63236893803, 63284499767, 63331509358,
  63377922568, 63423739385, 63468959795, 63513583783, 63557611329, 63601042412, 63643877008, 63686115089, 63727756624, 63768801580,
  63809249920, 63849101603, 63888356584, 63927014815, 63965076244, 64002540814, 64039408464, 64075679128, 64111352737, 64146429214,
  64180908479, 64214790446, 64248075022, 64280762110, 64312851605, 64344343395, 64375237362, 64405533379, 64435231313, 64464331020,
  64492832347, 64520735151, 64548039298, 64574744661, 64600851125, 64626358585, 64651266946, 64675576119, 64699286023, 64722396585,
  64744907740, 64766819429, 64788131601, 64808844212, 64828957224, 64848470607, 64867384336, 64885698394, 64903412768, 64920527454,
  64937042451, 64952957766, 64968273410, 64982989401, 64997105760, 65010622516, 65023539702, 65035857358, 65047575527, 65058694257,
  65069213602, 65079133618, 65088454368, 65097175917, 65105298335, 65112821695, 65119746075, 65126071555, 65131798220, 65136926157,
  65141455458, 65145386216, 65148718528, 65151452495, 65153588219, 65155125806, 65156065364, 65156407002, 65156150836, 65155296979,
  65153845548, 65151796662, 65149150440, 65145907004, 65142066477, 65137628984, 65132594651, 65126963604, 65120735971, 65113911881,
  65106491462, 65098474845, 65089862160, 65080653537, 65070849108, 65060449003, 65049453352, 65037862286, 65025675935, 65012894429,
  64999517897, 64985546466, 64970980265, 64955819419, 64940064054, 64923714294, 64906770261, 64889232076, 64871099859, 64852373726,
  64833053793, 64813140173, 64792632980, 64771532332, 64749838342, 64727551121, 64704670777, 64681197414, 64657131132, 64632472029,
  64607220197, 64581375728, 64554938710, 64527909225, 64500287352, 64472073164, 64443266728, 64413868108, 64383877362, 64353294542,
  64322119695, 64290352861, 64257994076, 64225043368, 64191500760, 64157366268, 64122639901, 64087321663, 64051411551, 64014909556,
  63977815659, 63940129834, 63901852046, 63862982254, 63823520407, 63783466444, 63742820297, 63701581887, 63659751126, 63617327916,
  63574312150, 63530703709, 63486502465, 63441708278, 63396320997, 63350340459, 63303766489, 63256598899, 63208837489, 63160482046,
  63111532343, 63061988138, 63011849177, 62961115189, 62909785889, 62857860976, 62805340132, 62752223022, 62698509295, 62644198581,
  62589290492, 62533784619, 62477680535, 62420977793, 62363675923, 62305774433, 62247272809, 62188170512, 62128466978, 62068161616,
  62007253809, 61945742910, 61883628243, 61820909102, 61757584746, 61693654401, 61629117256, 61563972462, 61498219128, 61431856320,
  61364883059, 61297298316, 61229101009, 61160290000, 61090864088, 61020822004, 60950162406, 60878883869, 60806984874, 60734463797,
  60661318884, 60587551528, 60513163103, 60438154965, 60362528452, 60286285243, 60209427165, 60131955485, 60053871452, 59975176273,
  59895871163, 59815957317, 59735435914, 59654308114, 59572575034, 59490237798, 59407297514, 59323755270, 59239612137, 59154869141,
  59069527264, 58983587524, 58897050973, 58809918538, 58722191101, 58633869634, 58544955064, 58455448328, 58365350482, 58274662369,
  58183384786, 58091518538, 57999064471, 57906023353, 57812395934, 57718182946, 57623385102, 57528003096, 57432037633, 57335489398,
  57238359029, 57140647143, 57042354370, 56943481319, 56844028643, 56743996913, 56643386586, 56542198162, 56440432123, 56338089474,
  56235170201, 56131674757, 56027603575, 55922957067, 55817735626, 55711939623, 55605569409, 55498625315, 55391107615, 55283016597,
  55174352529, 55065115656, 54955306202, 54844924369, 54733970302, 54622444159, 54510346075, 54397676164, 54284434517, 54170621164,
  54056236150, 53941279496, 53825751200, 53709651236, 53592979554, 53475736078, 53357920710, 53239533284, 53120573652, 53001041638,
  52880937042, 52760259637, 52639009169, 52517185869, 52394790362, 52271822217, 52148281061, 52024166404, 51899477728, 51774214574,
  51648376364, 51521962489, 51394972862, 51267406808, 51139263620, 51010542559, 50881242852, 50751363692, 50620904239, 50489863717,
  50358241214, 50226035782, 50093246436, 49959872259, 49825912188, 49691365122, 49556230028, 49420505723, 49284191317, 49147285652,
  49009787412, 48871695237, 48733007722, 48593723412, 48453840928, 48313358717, 48172275176, 48030588650, 47888297431, 47745399885,
  47601894191, 47457778469, 47313050778, 47167709317, 47021752124, 46875176869, 46727981470, 46580163705, 46431721147, 46282651535,
  46132952270, 45982620975, 45831654853, 45680051248, 45527807349, 45374920243, 45221386940, 45067204327, 44912369159, 44756878101,
  44600727699, 44443914378, 44286434444, 44128284036, 43969459293, 43809956054, 43649769997, 43488896629, 43327331276, 43165069067,
  43002104929, 42838433564, 42674049440, 42508946770, 42343119559, 42176561429, 42009265677, 41841225250, 41672432706, 41502880177,
  41332559324, 41161461282, 40989576621, 40816895202, 40643406121, 40469097591, 40293956785, 40117969649, 39941120619, 39763392270,
  39584764794, 39405214359, 39225279559, 39044958690, 38864250020, 38683151809, 38501723896, 38319993527, 38137866280, 37955340353,
  37772409658, 37589076619, 37405339377, 37221196051, 37036644742, 36851679142, 36666301702, 36480510461, 36294303437, 36107678629,
  35920629492, 35733149396, 35545245383, 35356924580, 35168166376, 34978963912, 34789333735, 34599268954, 34408772108, 34217864886,
  34026511513, 33834704845, 33642447374, 33449746527, 33256590099, 33062975660, 32868900742, 32674362867, 32479359515, 32283893241,
  32087961495, 31891556524, 31694675672, 31497321527, 31299491400, 31101193212, 30902413580, 30703133518, 30503360964, 30303093035,
  30102420423, 29901168825, 29699418525, 29497166507, 29294409716, 29091145053, 28887369377, 28683079503, 28478272202, 28272938295,
  28067080367, 27860695046, 27653778911, 27446328491, 27238340264, 27029804463, 26820723658, 26611094163, 26400912248, 26190174102,
  25978869399, 25767000693, 25554564017, 25341555310, 25127970460, 24913805288, 24699055545, 24483716911, 24267778067, 24051241481,
  23834102610, 23616356830, 23397999436, 23179025641, 22959518346, 22739545924, 22518927030, 22297671272, 22075758364, 21853182800,
  21629954361, 21406051953, 21181469776, 20956296940, 20730432246, 20503869506, 20276602437, 20048624594, 19819929414, 19590510212,
  19360377277, 19129506439, 18897890567, 18665522337, 18432412295, 18198534752, 17963881908, 17728464462, 17492255465, 17255304101,
  17017563500, 16779005395, 16539620769, 16299400333, 16058334579, 15816434604, 15573669484, 15330028924, 15085502369, 14840078925,
  14593769887, 14346541227, 14098381072, 13849277216, 13599251384, 13348274407, 13096280884, 12843311343, 12589339291, 12334327591,
  12078302080, 11821202574, 11563064471, 11303813351, 11043470387, 10782006758, 10519401610, 10255639002, 9990694626, 9724542969,
  9457165095, 9188537329, 8918635129, 8647434723, 8374903751, 8101038124, 7825782454, 7549104852, 7270971692, 6991347170,
  6710193012, 6427469354, 6143132548, 5857137066, 5569433457, 5279980148, 4988705135, 4695546462, 4400436921, 4103302786,
  3804063131, 3502629255, 3198902271, 2892776228, 2584119555, 2272790689, 1958626760, 1641437160, 1320997935, 997035277,
  669213825, 337105951, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 932 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 802 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117178053 118086410 1000000 tailC_130_1024 802 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 716275243425 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    716275243425 * 908357 ^ 250 ≤ 27 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 27 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 932, (runPrimalTours 932 130 1024 250 (gsInitList180 932)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 932) (b := 130) (epsP := 1024) (s_sub_b := 802) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117178053) (bp := 118086410) (p := 908357) (q := 1000000)
    (D := 1000000000) (A := 716275243425) (B := 27) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 932 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 763) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 932 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 762) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 932 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 762) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 932 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 932 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 932 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 932 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 932 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 932 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 932 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 761) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 932 172 44000 2 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 760) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 932 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 932 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 277307506 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 932 W14_D_FIN W14_EPS_172 (runCone 932 w14OuterCone c172_out) = 277307506 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 277307506 D24 (38831748 * 38831748) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 932 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 932 932 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 932 932 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 932, (gsSchedUQ24_180 932 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 932 w14OuterStages = (runPrimalTours 932 172 W14_EPS_172 2 (runPrimalTours 932 171 W14_EPS_172 5 (runPrimalTours 932 170 W14_EPS_172 16 (runPrimalTours 932 169 W14_EPS_172 3 (runPrimalTours 932 130 W14_EPS_PRE 250 (gsInitList180 932)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 932 w14OuterStages = (runPrimalTours 932 172 44000 2 (runPrimalTours 932 171 44000 5 (runPrimalTours 932 170 44000 16 (runPrimalTours 932 169 44000 3 (runPrimalTours 932 130 1024 250 (gsInitList180 932)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 932, (runPrimalTours 932 169 44000 3 (runPrimalTours 932 130 1024 250 (gsInitList180 932))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 932, (runPrimalTours 932 170 44000 16 (runPrimalTours 932 169 44000 3 (runPrimalTours 932 130 1024 250 (gsInitList180 932)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  have h3 : ∀ r ≤ 932, (runPrimalTours 932 171 44000 5 (runPrimalTours 932 170 44000 16 (runPrimalTours 932 169 44000 3 (runPrimalTours 932 130 1024 250 (gsInitList180 932))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 932 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 932) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 932) (le_refl 932)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 932) (le_refl 932)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 277307506 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 932 W14_D_FIN W14_EPS_172
            (runCone 932 w14OuterCone (gsSchedUQ24_180 932 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 932 W14_D_FIN W14_EPS_172 (runCone 932 w14OuterCone c172_out) := hmono_n
      _ = 277307506 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((277307506 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((38831748 * 38831748 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
