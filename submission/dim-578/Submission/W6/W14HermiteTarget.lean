import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 578` Hermite Multiplier (`gamma = 1693740 / 10000 = 169.374000`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x7 -> 171x2 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `172205001` (`gamma_exact = 169.373944 <= 169.374000`).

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
def W14_GAMMA_NUM : Nat := 1693740
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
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
[0, 1457437376, 2909822976, 4357156800, 5799438848, 7236669120, 8668847616, 10095974336, 11518049280, 12935072448,
  14347043840, 15753963456, 17155831296, 18552647360, 19944411648, 21331124160, 22712784896, 24089393856, 25460951040, 26827456448,
  28188910080, 29545311936, 30896662016, 32242960320, 33584206848, 34920401600, 36251544576, 37577635776, 38898675200, 40214662848,
  41525598720, 42831482816, 44132315136, 45428095680, 46718824448, 48004501440, 49285126656, 50560700096, 51831221760, 53096691648,
  54357109760, 55612476096, 56862790656, 58108053440, 59348264448, 60583423680, 61813531136, 63038586816, 64258590720, 65473542848,
  66683443200, 67888291776, 69088088576, 70282833600, 71472526848, 72657168320, 73836758016, 75011295936, 76180782080, 77345216448,
  78504599040, 79658929856, 80808208896, 81952436160, 83091611648, 84225735360, 85354807296, 86478827456, 87597795840, 88711712448,
  89820577280, 90924390336, 92023151616, 93116861120, 94205518848, 95289124800, 96367678976, 97441181376, 98509632000, 99573030848,
  100631377920, 101684673216, 102732916736, 103776108480, 104814248448, 105847336640, 106875373056, 107898357696, 108916290560, 109929171648,
  110937000960, 111939778496, 112937504256, 113930178240, 114917800448, 115900370880, 116877889536, 117850356416, 118817771520, 119780134848,
  120737446400, 121689706176, 122636914176, 123579070400, 124516174848, 125448227520, 126375228416, 127297177536, 128214074880, 129125920448,
  130032714240, 130934456256, 131831146496, 132722784960, 133609371648, 134490906560, 135367389696, 136238821056, 137105200640, 137966528448,
  138822804480, 139674028736, 140520201216, 141361321920, 142197390848, 143028408000, 143854373376, 144675286976, 145491148800, 146301958848,
  147107717120, 147908423616, 148704078336, 149494681280, 150280232448, 151060731840, 151836179456, 152606575296, 153371919360, 154132211648,
  154887452160, 155637640896, 156382777856, 157122863040, 157857896448, 158587878080, 159312807936, 160032686016, 160747512320, 161457286848,
  162162009600, 162861680576, 163556299776, 164245867200, 164930382848, 165609846720, 166284258816, 166953619136, 167617927680, 168277184448,
  168931389440, 169580542656, 170224644096, 170863693760, 171497691648, 172126637760, 172750532096, 173369374656, 173983165440, 174591904448,
  175195591680, 175794227136, 176387810816, 176976342720, 177559822848, 178138251200, 178711627776, 179279952576, 179843225600, 180401446848,
  180954616320, 181502734016, 182045799936, 182583814080, 183116776448, 183644687040, 184167545856, 184685352896, 185198108160, 185705811648,
  186208463360, 186706063296, 187198611456, 187686107840, 188168552448, 188645945280, 189118286336, 189585575616, 190047813120, 190504998848,
  190957132800, 191404214976, 191846245376, 192283224000, 192715150848, 193142025920, 193563849216, 193980620736, 194392340480, 194799008448,
  195200624640, 195597189056, 195988701696, 196375162560, 196756571648, 197132928960, 197504234496, 197870488256, 198231690240, 198587840448,
  198938938880, 199284985536, 199625980416, 199961923520, 200292814848, 200618654400, 200939442176, 201255178176, 201565862400, 201871494848,
  202172075520, 202467604416, 202758081536, 203043506880, 203323880448, 203599202240, 203869472256, 204134690496, 204394856960, 204649971648,
  204900034560, 205145045696, 205385005056, 205619912640, 205849768448, 206074572480, 206294324736, 206509025216, 206718673920, 206923270848,
  207122816000, 207317309376, 207506750976, 207691140800, 207870478848, 208044765120, 208213999616, 208378182336, 208537313280, 208691392448,
  208840419840, 208984395456, 209123319296, 209257191360, 209386011648, 209509780160, 209628496896, 209742161856, 209850775040, 209954336448,
  210052846080, 210146303936, 210234710016, 210318064320, 210396366848, 210469617600, 210537816576, 210600963776, 210659059200, 210712102848,
  210760094720, 210803034816, 210840923136, 210873759680, 210901544448, 210924277440, 210941958656, 210954588096, 210962165760, 210964691648,
  210962165760, 210954588096, 210941958656, 210924277440, 210901544448, 210873759680, 210840923136, 210803034816, 210760094720, 210712102848,
  210659059200, 210600963776, 210537816576, 210469617600, 210396366848, 210318064320, 210234710016, 210146303936, 210052846080, 209954336448,
  209850775040, 209742161856, 209628496896, 209509780160, 209386011648, 209257191360, 209123319296, 208984395456, 208840419840, 208691392448,
  208537313280, 208378182336, 208213999616, 208044765120, 207870478848, 207691140800, 207506750976, 207317309376, 207122816000, 206923270848,
  206718673920, 206509025216, 206294324736, 206074572480, 205849768448, 205619912640, 205385005056, 205145045696, 204900034560, 204649971648,
  204394856960, 204134690496, 203869472256, 203599202240, 203323880448, 203043506880, 202758081536, 202467604416, 202172075520, 201871494848,
  201565862400, 201255178176, 200939442176, 200618654400, 200292814848, 199961923520, 199625980416, 199284985536, 198938938880, 198587840448,
  198231690240, 197870488256, 197504234496, 197132928960, 196756571648, 196375162560, 195988701696, 195597189056, 195200624640, 194799008448,
  194392340480, 193980620736, 193563849216, 193142025920, 192715150848, 192283224000, 191846245376, 191404214976, 190957132800, 190504998848,
  190047813120, 189585575616, 189118286336, 188645945280, 188168552448, 187686107840, 187198611456, 186706063296, 186208463360, 185705811648,
  185198108160, 184685352896, 184167545856, 183644687040, 183116776448, 182583814080, 182045799936, 181502734016, 180954616320, 180401446848,
  179843225600, 179279952576, 178711627776, 178138251200, 177559822848, 176976342720, 176387810816, 175794227136, 175195591680, 174591904448,
  173983165440, 173369374656, 172750532096, 172126637760, 171497691648, 170863693760, 170224644096, 169580542656, 168931389440, 168277184448,
  167617927680, 166953619136, 166284258816, 165609846720, 164930382848, 164245867200, 163556299776, 162861680576, 162162009600, 161457286848,
  160747512320, 160032686016, 159312807936, 158587878080, 157857896448, 157122863040, 156382777856, 155637640896, 154887452160, 154132211648,
  153371919360, 152606575296, 151836179456, 151060731840, 150280232448, 149494681280, 148704078336, 147908423616, 147107717120, 146301958848,
  145491148800, 144675286976, 143854373376, 143028408000, 142197390848, 141361321920, 140520201216, 139674028736, 138822804480, 137966528448,
  137105200640, 136238821056, 135367389696, 134490906560, 133609371648, 132722784960, 131831146496, 130934456256, 130032714240, 129125920448,
  128214074880, 127297177536, 126375228416, 125448227520, 124516174848, 123579070400, 122636914176, 121689706176, 120737446400, 119780134848,
  118817771520, 117850356416, 116877889536, 115900370880, 114917800448, 113930178240, 112937504256, 111939778496, 110937000960, 109929171648,
  108916290560, 107898357696, 106875373056, 105847336640, 104814248448, 103776108480, 102732916736, 101684673216, 100631377920, 99573030848,
  98509632000, 97441181376, 96367678976, 95289124800, 94205518848, 93116861120, 92023151616, 90924390336, 89820577280, 88711712448,
  87597795840, 86478827456, 85354807296, 84225735360, 83091611648, 81952436160, 80808208896, 79658929856, 78504599040, 77345216448,
  76180782080, 75011295936, 73836758016, 72657168320, 71472526848, 70282833600, 69088088576, 67888291776, 66683443200, 65473542848,
  64258590720, 63038586816, 61813531136, 60583423680, 59348264448, 58108053440, 56862790656, 55612476096, 54357109760, 53096691648,
  51831221760, 50560700096, 49285126656, 48004501440, 46718824448, 45428095680, 44132315136, 42831482816, 41525598720, 40214662848,
  38898675200, 37577635776, 36251544576, 34920401600, 33584206848, 32242960320, 30896662016, 29545311936, 28188910080, 26827456448,
  25460951040, 24089393856, 22712784896, 21331124160, 19944411648, 18552647360, 17155831296, 15753963456, 14347043840, 12935072448,
  11518049280, 10095974336, 8668847616, 7236669120, 5799438848, 4357156800, 2909822976, 1457437376, 0]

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
[0, 208563109, 416406644, 623530607, 829935001, 1035619829, 1240585094, 1444830799, 1648356947, 1851163543,
  2053250591, 2254618095, 2455266061, 2655194493, 2854403396, 3052892777, 3250662640, 3447712992, 3644043840, 3839655189,
  4034547047, 4228719420, 4422172315, 4614905740, 4806919702, 4998214209, 5188789268, 5378644888, 5567781076, 5756197840,
  5943895188, 6130873128, 6317131669, 6502670818, 6687490584, 6871590974, 7054971997, 7237633660, 7419575970, 7600798935,
  7781302562, 7961086859, 8140151831, 8318497485, 8496123827, 8673030862, 8849218595, 9024687030, 9199436171, 9373466021,
  9546776583, 9719367858, 9891239848, 10062392552, 10232825969, 10402540097, 10571534933, 10739810472, 10907366709, 11074203636,
  11240321245, 11405719526, 11570398466, 11734358052, 11897598269, 12060119100, 12221920528, 12383002534, 12543365099, 12703008202,
  12861931823, 13020135940, 13177620531, 13334385575, 13490431048, 13645756929, 13800363194, 13954249822, 14107416790, 14259864076,
  14411591659, 14562599518, 14712887632, 14862455981, 15011304545, 15159433307, 15306842248, 15453531351, 15599500601, 15744749982,
  15889279480, 16033089083, 16176178778, 16318548555, 16460198404, 16601128317, 16741338287, 16880828308, 17019598376, 17157648488,
  17294978642, 17431588838, 17567479077, 17702649361, 17837099694, 17970830082, 18103840533, 18236131054, 18367701656, 18498552351,
  18628683152, 18758094074, 18886785132, 19014756345, 19142007731, 19268539311, 19394351107, 19519443142, 19643815440, 19767468028,
  19890400932, 20012614181, 20134107805, 20254881833, 20374936298, 20494271232, 20612886668, 20730782641, 20847959187, 20964416341,
  21080154140, 21195172622, 21309471825, 21423051787, 21535912548, 21648054146, 21759476622, 21870180015, 21980164365, 22089429713,
  22197976098, 22305803559, 22412912136, 22519301868, 22624972793, 22729924949, 22834158373, 22937673102, 23040469170, 23142546612,
  23243905461, 23344545748, 23444467503, 23543670754, 23642155528, 23739921850, 23836969742, 23933299224, 24028910314, 24123803026,
  24217977373, 24311433365, 24404171007, 24496190302, 24587491248, 24678073841, 24767938072, 24857083928, 24945511390, 25033220436,
  25120211039, 25206483165, 25292036776, 25376871826, 25460988265, 25544386035, 25627065071, 25709025301, 25790266644, 25870789013,
  25950592310, 26029676430, 26108041256, 26185686662, 26262612511, 26338818654, 26414304929, 26489071162, 26563117164, 26636442732,
  26709047645, 26780931664, 26852094569, 26922536159, 26992256249, 27061254670, 27129531270, 27197085912, 27263918480, 27330028869,
  27395416988, 27460082761, 27524026126, 27587247034, 27649745450, 27711521352, 27772574730, 27832905585, 27892513932, 27951399796,
  28009563212, 28067004227, 28123722898, 28179719292, 28234993484, 28289545559, 28343375611, 28396483743, 28448870064, 28500534691,
  28551477749, 28601699370, 28651199692, 28699978860, 28748037025, 28795374342, 28841990972, 28887887081, 28933062839, 28977518421,
  29021254004, 29064269770, 29106565908, 29148142621, 29189000111, 29229138584, 29268558245, 29307259300, 29345241955, 29382506416,
  29419052889, 29454881583, 29489992706, 29524386464, 29558063060, 29591022695, 29623265567, 29654791871, 29685601797, 29715695534,
  29745073264, 29773735165, 29801681411, 29828912170, 29855427604, 29881227869, 29906313115, 29930683488, 29954339128, 29977280165,
  29999506722, 30021018912, 30041816839, 30061900599, 30081270276, 30099925945, 30117867669, 30135095499, 30151609475, 30167409625,
  30182495963, 30196868490, 30210527194, 30223472050, 30235703014, 30247220029, 30258023020, 30268111896, 30277486549, 30286146850,
  30294092655, 30301323797, 30307840090, 30313641327, 30318727279, 30323097695, 30326752299, 30329690791, 30331912845, 30333418109,
  30334206203, 30334276720, 30333629221, 30332263239, 30330178273, 30327373789, 30323849218, 30319603954, 30314637353, 30308948729,
  30302537356, 30295402462, 30287543231, 30278958797, 30269648243, 30259610598, 30248844834, 30237349861, 30225124526, 30212167607,
  30198477807, 30184053752, 30168893982, 30152996947, 30136360995, 30118984365, 30100865176, 30082001411, 30062390900, 30042031299,
  30020920054, 29999059287, 29976451166, 29953097739, 29929000893, 29904162560, 29878584636, 29852269700, 29825218970, 29797434273,
  29768917398, 29739670097, 29709694085, 29678991039, 29647562600, 29615410370, 29582535869, 29548940624, 29514626126, 29479593827,
  29443845142, 29407381448, 29370204036, 29332314207, 29293713223, 29254402308, 29214382648, 29173655340, 29132221492, 29090082174,
  29047238415, 29003691205, 28959441495, 28914490195, 28868838176, 28822486214, 28775435099, 28727685580, 28679238364, 28630094117,
  28580253463, 28529717659, 28478488477, 28426566283, 28373951512, 28320644441, 28266645301, 28211954398, 28156571873, 28100497821,
  28043733023, 27986277474, 27928131122, 27869293867, 27809765561, 27749546006, 27688634954, 27627032239, 27564737510, 27501750363,
  27438070342, 27373697076, 27308629998, 27242868486, 27176412006, 27109259819, 27041411572, 26972866554, 26903623841, 26833682447,
  26763041323, 26691699355, 26619655523, 26546908576, 26473457195, 26399299989, 26324435494, 26248862346, 26172578927, 26095583543,
  26017874417, 25939449954, 25860308348, 25780447302, 25699864850, 25618558837, 25536526839, 25453766649, 25370275615, 25286051379,
  25201091026, 25115391829, 25028950860, 24941765052, 24853831240, 24765146098, 24675706128, 24585507713, 24494547084, 24402820311,
  24310323313, 24217051790, 24123001446, 24028167591, 23932545327, 23836129535, 23738914861, 23640895699, 23542066178, 23442420139,
  23341951121, 23240652332, 23138516714, 23035536710, 22931704347, 22827011197, 22721448331, 22615006268, 22507674920, 22399443518,
  22290300565, 22180233643, 22069229346, 21957273123, 21844349077, 21730439723, 21615525618, 21499584919, 21382592716, 21264519311,
  21145970258, 21026953479, 20907455595, 20787457621, 20666967500, 20545982350, 20424592867, 20302624750, 20180158285, 20057190461,
  19933718224, 19809738480, 19685248090, 19560243873, 19434722602, 19308675103, 19182103962, 19055005812, 18927377235, 18799214765,
  18670514881, 18541267822, 18411476160, 18281136213, 18150244256, 18018796481, 17886782566, 17754205070, 17621060029, 17487343387,
  17353051036, 17218178801, 17082722439, 16946677633, 16810033069, 16672791220, 16534947549, 16396497436, 16257436181, 16117759003,
  15977548808, 15836873974, 15695553162, 15553595985, 15410982164, 15267706199, 15123777877, 14979176110, 14833895104, 14688023977,
  14541461535, 14394201598, 14246237890, 14097563974, 13948173294, 13798059172, 13647231906, 13495667334, 13343358334, 13190297590,
  13036495656, 12881926853, 12726583391, 12570475977, 12413577674, 12255937675, 12097509121, 11938263757, 11778192577, 11617286303,
  11455535439, 11292951095, 11129502359, 10965178951, 10799970329, 10633865614, 10466876117, 10298967823, 10130128877, 9960347090,
  9789644204, 9617991069, 9445322302, 9271678451, 9097033044, 8921348965, 8744652075, 8566882213, 8388074803, 8208155449,
  8027145353, 7845015723, 7661745736, 7477319483, 7291712690, 7104899880, 6916862155, 6727575881, 6537016559, 6345160463,
  6151975284, 5957456984, 5761550233, 5564223203, 5365442334, 5165171893, 4963373685, 4760007931, 4555031075, 4348397692,
  4140058443, 3929971882, 3718066145, 3504279433, 3288544719, 3070788480, 2850930027, 2628880934, 2404542641, 2177809586,
  1948550675, 1716624944, 1481870289, 1244097126, 1003082933, 758556050, 510184698, 257548412, 0]

private def eVec130 : List Nat :=
[0, 7684993, 15349631, 22993731, 30617109, 38219583, 45800972, 53361096, 60899777, 68416837,
  75912099, 83385389, 90836533, 98265356, 105671689, 113055359, 120416198, 127754038, 135068710, 142360050,
  149627891, 156872071, 164092428, 171288799, 178461024, 185608945, 192732404, 199831243, 206905308, 213954445,
  220978499, 227977319, 234950754, 241898655, 248820873, 255717261, 262587672, 269431962, 276249987, 283041604,
  289806672, 296545051, 303256601, 309941185, 316598666, 323228909, 329831778, 336407141, 342954866, 349474822,
  355966880, 362430910, 368866785, 375274380, 381653569, 388004229, 394326236, 400619470, 406883809, 413119136,
  419325331, 425502278, 431649861, 437767966, 443856480, 449915289, 455944284, 461943355, 467912392, 473851289,
  479759940, 485638238, 491486082, 497303368, 503089994, 508845862, 514570871, 520264925, 525927928, 531559783,
  537160397, 542729679, 548267535, 553773876, 559248614, 564691661, 570102930, 575482336, 580829796, 586145227,
  591428548, 596679678, 601898539, 607085053, 612239144, 617360738, 622449760, 627506137, 632529799, 637520676,
  642478698, 647403799, 652295912, 657154972, 661980916, 666773680, 671533204, 676259428, 680952292, 685611740,
  690237715, 694830162, 699389026, 703914256, 708405800, 712863607, 717287629, 721677818, 726034127, 730356511,
  734644926, 738899328, 743119676, 747305929, 751458048, 755575994, 759659731, 763709222, 767724432, 771705328,
  775651877, 779564048, 783441811, 787285136, 791093997, 794868365, 798608215, 802313523, 805984264, 809620418,
  813221962, 816788876, 820321141, 823818739, 827281654, 830709868, 834103368, 837462139, 840786170, 844075447,
  847329961, 850549702, 853734662, 856884832, 860000207, 863080780, 866126548, 869137506, 872113653, 875054986,
  877961505, 880833210, 883670103, 886472187, 889239463, 891971937, 894669614, 897332499, 899960600, 902553924,
  905112481, 907636280, 910125332, 912579648, 914999240, 917384123, 919734309, 922049815, 924330656, 926576848,
  928788409, 930965358, 933107714, 935215497, 937288728, 939327428, 941331621, 943301328, 945236575, 947137386,
  949003788, 950835805, 952633467, 954396802, 956125843, 957820622, 959481174, 961107533, 962699738, 964257827,
  965781840, 967271819, 968727807, 970149848, 971537987, 972892272, 974212751, 975499473, 976752489, 977971851,
  979157612, 980309826, 981428549, 982513837, 983565749, 984584342, 985569676, 986521813, 987440815, 988326744,
  989179664, 989999641, 990786739, 991541027, 992262571, 992951440, 993607705, 994231434, 994822699, 995381573,
  995908129, 996402439, 996864578, 997294622, 997692646, 998058727, 998392943, 998695371, 998966090, 999205181,
  999412722, 999588795, 999733480, 999846861, 999929019, 999980037, 1000000000, 999988991, 999947096, 999874400,
  999770988, 999636947, 999472364, 999277325, 999051920, 998796236, 998510361, 998194386, 997848398, 997472489,
  997066749, 996631268, 996166137, 995671448, 995147293, 994593763, 994010952, 993398951, 992757854, 992087755,
  991388746, 990660922, 989904377, 989119206, 988305502, 987463362, 986592880, 985694151, 984767271, 983812336,
  982829442, 981818685, 980780162, 979713968, 978620201, 977498956, 976350333, 975174426, 973971334, 972741153,
  971483982, 970199918, 968889058, 967551501, 966187343, 964796683, 963379619, 961936248, 960466670, 958970981,
  957449281, 955901667, 954328238, 952729091, 951104325, 949454039, 947778330, 946077297, 944351039, 942599652,
  940823236, 939021889, 937195709, 935344794, 933469243, 931569152, 929644621, 927695747, 925722628, 923725362,
  921704047, 919658868, 917590007, 915497648, 913381972, 911243156, 909081381, 906896821, 904689653, 902460050,
  900208185, 897934229, 895638353, 893320724, 890981510, 888620877, 886238989, 883836012, 881412105, 878967431,
  876502150, 874016419, 871510397, 868984238, 866438099, 863872132, 861286491, 858681326, 856056789, 853413027,
  850750188, 848068421, 845367869, 842648678, 839910991, 837154950, 834380696, 831588370, 828778111, 825950056,
  823104342, 820241106, 817360482, 814462603, 811547603, 808615613, 805666764, 802701185, 799719006, 796720353,
  793705354, 790674135, 787626820, 784563533, 781484396, 778389533, 775279063, 772153107, 769011783, 765855211,
  762683508, 759496789, 756295170, 753078767, 749847692, 746602059, 743341979, 740067563, 736778923, 733476167,
  730159404, 726828742, 723484287, 720126146, 716754423, 713369225, 709970653, 706558811, 703133801, 699695725,
  696244682, 692780773, 689304097, 685814751, 682312834, 678798441, 675271670, 671732614, 668181369, 664618029,
  661042685, 657455432, 653856360, 650245560, 646623123, 642989137, 639343693, 635686877, 632018778, 628339483,
  624649076, 620947645, 617235273, 613512044, 609778044, 606033353, 602278055, 598512230, 594735961, 590949327,
  587152408, 583345284, 579528031, 575700730, 571863456, 568016287, 564159299, 560292567, 556416166, 552530171,
  548634655, 544729691, 540815353, 536891713, 532958841, 529016809, 525065688, 521105547, 517136455, 513158483,
  509180511, 505202539, 501224567, 497246595, 493268623, 489290651, 485312679, 481334707, 477356735, 473378763,
  469400791, 465422819, 461444847, 457466875, 453488903, 449510931, 445532959, 441554987, 437577015, 433599043,
  429621071, 425643099, 421665127, 417687155, 413709183, 409731211, 405753239, 401775267, 397797295, 393819323,
  389841351, 385863379, 381885407, 377907435, 373929462, 369951489, 365973516, 361995543, 358017570, 354039597,
  350061624, 346083651, 342105678, 338127705, 334149732, 330171759, 326193786, 322215813, 318237840, 314259867,
  310281894, 306303921, 302325948, 298347975, 294370002, 290392029, 286414056, 282436083, 278458110, 274480137,
  270502164, 266524191, 262546218, 258568245, 254590272, 250612299, 246634326, 242656353, 238678380, 234700407,
  230722434, 226744461, 222766488, 218788515, 214810542, 210832569, 206854596, 202876623, 198898650, 194920677,
  190942704, 186964731, 182986758, 179008785, 175030812, 171052839, 167074866, 163096893, 159118920, 155140947,
  151162974, 147185001, 143207028, 139229055, 135251082, 131273109, 127295136, 123317163, 119339190, 115361217,
  111383244, 107405271, 103427298, 99449325, 95471352, 91493379, 87515406, 83537433, 79559460, 75581487,
  71603514, 67625541, 63647568, 59669595, 55691622, 51713649, 47735676, 43757703, 39779730, 35801757,
  31823784, 27845811, 23867838, 19889865, 15911892, 11933919, 7955946, 3977973, 0]

private def u130 : List Nat :=
[0, 208563110, 416406645, 623530608, 829935002, 1035619830, 1240585095, 1444830800, 1648356948, 1851163544,
  2053250592, 2254618096, 2455266062, 2655194494, 2854403397, 3052892778, 3250662641, 3447712993, 3644043841, 3839655190,
  4034547048, 4228719421, 4422172316, 4614905741, 4806919703, 4998214210, 5188789269, 5378644889, 5567781077, 5756197841,
  5943895189, 6130873129, 6317131670, 6502670819, 6687490585, 6871590976, 7054971999, 7237633662, 7419575972, 7600798937,
  7781302564, 7961086861, 8140151833, 8318497487, 8496123829, 8673030864, 8849218597, 9024687032, 9199436173, 9373466023,
  9546776585, 9719367860, 9891239850, 10062392554, 10232825971, 10402540099, 10571534935, 10739810474, 10907366711, 11074203638,
  11240321247, 11405719528, 11570398468, 11734358054, 11897598271, 12060119102, 12221920530, 12383002536, 12543365101, 12703008204,
  12861931825, 13020135942, 13177620533, 13334385577, 13490431051, 13645756932, 13800363197, 13954249825, 14107416793, 14259864079,
  14411591662, 14562599521, 14712887635, 14862455984, 15011304548, 15159433310, 15306842251, 15453531354, 15599500604, 15744749985,
  15889279483, 16033089086, 16176178781, 16318548558, 16460198407, 16601128320, 16741338290, 16880828311, 17019598379, 17157648491,
  17294978645, 17431588841, 17567479080, 17702649364, 17837099697, 17970830085, 18103840536, 18236131057, 18367701659, 18498552354,
  18628683155, 18758094077, 18886785135, 19014756348, 19142007734, 19268539314, 19394351110, 19519443145, 19643815443, 19767468031,
  19890400935, 20012614184, 20134107808, 20254881836, 20374936302, 20494271236, 20612886672, 20730782645, 20847959191, 20964416345,
  21080154144, 21195172626, 21309471829, 21423051791, 21535912552, 21648054150, 21759476626, 21870180019, 21980164369, 22089429717,
  22197976102, 22305803563, 22412912140, 22519301872, 22624972797, 22729924953, 22834158377, 22937673106, 23040469174, 23142546616,
  23243905465, 23344545752, 23444467507, 23543670758, 23642155532, 23739921854, 23836969746, 23933299228, 24028910318, 24123803030,
  24217977377, 24311433369, 24404171011, 24496190306, 24587491252, 24678073845, 24767938076, 24857083932, 24945511394, 25033220440,
  25120211043, 25206483169, 25292036780, 25376871830, 25460988269, 25544386039, 25627065075, 25709025305, 25790266648, 25870789017,
  25950592314, 26029676434, 26108041260, 26185686666, 26262612515, 26338818658, 26414304933, 26489071166, 26563117168, 26636442736,
  26709047649, 26780931668, 26852094573, 26922536163, 26992256253, 27061254674, 27129531274, 27197085916, 27263918484, 27330028873,
  27395416992, 27460082765, 27524026130, 27587247038, 27649745454, 27711521356, 27772574734, 27832905589, 27892513936, 27951399800,
  28009563216, 28067004231, 28123722902, 28179719296, 28234993488, 28289545563, 28343375615, 28396483747, 28448870068, 28500534695,
  28551477753, 28601699374, 28651199696, 28699978864, 28748037029, 28795374346, 28841990976, 28887887085, 28933062843, 28977518425,
  29021254008, 29064269774, 29106565912, 29148142625, 29189000115, 29229138588, 29268558249, 29307259304, 29345241959, 29382506420,
  29419052893, 29454881587, 29489992710, 29524386468, 29558063064, 29591022699, 29623265571, 29654791875, 29685601801, 29715695538,
  29745073268, 29773735169, 29801681415, 29828912174, 29855427608, 29881227873, 29906313119, 29930683492, 29954339132, 29977280169,
  29999506726, 30021018916, 30041816843, 30061900603, 30081270280, 30099925949, 30117867673, 30135095503, 30151609479, 30167409629,
  30182495967, 30196868494, 30210527198, 30223472054, 30235703018, 30247220033, 30258023024, 30268111900, 30277486553, 30286146854,
  30294092659, 30301323801, 30307840094, 30313641331, 30318727283, 30323097699, 30326752303, 30329690795, 30331912849, 30333418113,
  30334206207, 30334276724, 30333629225, 30332263243, 30330178277, 30327373793, 30323849222, 30319603958, 30314637357, 30308948733,
  30302537360, 30295402466, 30287543235, 30278958801, 30269648247, 30259610602, 30248844838, 30237349865, 30225124530, 30212167611,
  30198477811, 30184053756, 30168893986, 30152996951, 30136360999, 30118984369, 30100865180, 30082001415, 30062390904, 30042031303,
  30020920058, 29999059291, 29976451170, 29953097743, 29929000897, 29904162564, 29878584640, 29852269704, 29825218974, 29797434277,
  29768917402, 29739670101, 29709694089, 29678991043, 29647562604, 29615410374, 29582535873, 29548940628, 29514626130, 29479593831,
  29443845146, 29407381452, 29370204040, 29332314211, 29293713227, 29254402312, 29214382652, 29173655344, 29132221496, 29090082178,
  29047238419, 29003691209, 28959441499, 28914490199, 28868838180, 28822486218, 28775435103, 28727685584, 28679238368, 28630094121,
  28580253467, 28529717663, 28478488481, 28426566287, 28373951516, 28320644445, 28266645305, 28211954402, 28156571877, 28100497825,
  28043733027, 27986277478, 27928131126, 27869293871, 27809765565, 27749546010, 27688634958, 27627032243, 27564737514, 27501750367,
  27438070346, 27373697080, 27308630002, 27242868490, 27176412009, 27109259822, 27041411575, 26972866557, 26903623844, 26833682450,
  26763041326, 26691699358, 26619655526, 26546908579, 26473457198, 26399299992, 26324435497, 26248862349, 26172578930, 26095583546,
  26017874420, 25939449957, 25860308351, 25780447305, 25699864853, 25618558840, 25536526842, 25453766652, 25370275618, 25286051382,
  25201091029, 25115391832, 25028950863, 24941765055, 24853831243, 24765146101, 24675706131, 24585507716, 24494547087, 24402820314,
  24310323316, 24217051793, 24123001449, 24028167594, 23932545330, 23836129538, 23738914864, 23640895702, 23542066181, 23442420142,
  23341951124, 23240652335, 23138516717, 23035536713, 22931704350, 22827011200, 22721448334, 22615006271, 22507674923, 22399443521,
  22290300568, 22180233646, 22069229349, 21957273126, 21844349080, 21730439726, 21615525621, 21499584922, 21382592719, 21264519314,
  21145970261, 21026953482, 20907455598, 20787457623, 20666967502, 20545982352, 20424592869, 20302624752, 20180158287, 20057190463,
  19933718226, 19809738482, 19685248092, 19560243875, 19434722604, 19308675105, 19182103964, 19055005814, 18927377237, 18799214767,
  18670514883, 18541267824, 18411476162, 18281136215, 18150244258, 18018796483, 17886782568, 17754205072, 17621060031, 17487343389,
  17353051038, 17218178803, 17082722441, 16946677635, 16810033071, 16672791222, 16534947551, 16396497438, 16257436183, 16117759005,
  15977548810, 15836873976, 15695553164, 15553595987, 15410982166, 15267706201, 15123777879, 14979176112, 14833895106, 14688023979,
  14541461537, 14394201600, 14246237892, 14097563976, 13948173296, 13798059174, 13647231908, 13495667336, 13343358336, 13190297592,
  13036495658, 12881926855, 12726583393, 12570475979, 12413577676, 12255937677, 12097509122, 11938263758, 11778192578, 11617286304,
  11455535440, 11292951096, 11129502360, 10965178952, 10799970330, 10633865615, 10466876118, 10298967824, 10130128878, 9960347091,
  9789644205, 9617991070, 9445322303, 9271678452, 9097033045, 8921348966, 8744652076, 8566882214, 8388074804, 8208155450,
  8027145354, 7845015724, 7661745737, 7477319484, 7291712691, 7104899881, 6916862156, 6727575882, 6537016560, 6345160464,
  6151975285, 5957456985, 5761550234, 5564223204, 5365442335, 5165171894, 4963373686, 4760007932, 4555031076, 4348397693,
  4140058444, 3929971883, 3718066146, 3504279434, 3288544720, 3070788481, 2850930028, 2628880935, 2404542642, 2177809587,
  1948550676, 1716624945, 1481870290, 1244097127, 1003082934, 758556051, 510184699, 257548413, 0]

private def c170_out : List Nat :=
[0, 175907509, 351210641, 525909377, 700003698, 873493586, 1046379022, 1218659988, 1390336467, 1561408441,
  1731875893, 1901738806, 2070997162, 2239650945, 2407700137, 2575144722, 2741984682, 2908219999, 3073850656, 3238876635,
  3403297917, 3567114484, 3730326316, 3892933394, 4054935698, 4216333206, 4377125897, 4537313749, 4696896738, 4855874841,
  5014248032, 5172016284, 5329179571, 5485737864, 5641691133, 5797039347, 5951782473, 6105920477, 6259453323, 6412380973,
  6564703388, 6716420526, 6867532344, 7018038796, 7167939835, 7317235410, 7465925469, 7614009956, 7761488813, 7908361980,
  8054629392, 8200290982, 8345346680, 8489796412, 8633640101, 8776877665, 8919509019, 9061534073, 9202952734, 9343764903,
  9483970476, 9623569346, 9762561398, 9900946513, 10038724566, 10175895424, 10312458950, 10448414998, 10583763415, 10718504041,
  10852636705, 10986161229, 11119077444, 11251385190, 11383084318, 11514174693, 11644656188, 11774528686, 11903792076, 12032446257,
  12160491136, 12287926629, 12414752658, 12540969155, 12666576057, 12791573311, 12915960870, 13039738695, 13162906753, 13285465018,
  13407413470, 13528752097, 13649480893, 13769599857, 13889108995, 14008008319, 14126297847, 14243977603, 14361047617, 14477507924,
  14593358564, 14708599583, 14823231030, 14937252960, 15050665433, 15163468512, 15275662265, 15387246764, 15498222086, 15608588310,
  15718345520, 15827493804, 15936033253, 16043963962, 16151286029, 16257999554, 16364104641, 16469601397, 16574489933, 16678770362,
  16782442797, 16885507355, 16987964155, 17089813318, 17191054966, 17291689224, 17391716219, 17491136077, 17589948928, 17688154902,
  17785754130, 17882746744, 17979132878, 18074912665, 18170086238, 18264653733, 18358615284, 18451971026, 18544721094, 18636865622,
  18728404745, 18819338597, 18909667310, 18999391018, 19088509852, 19177023943, 19264933420, 19352238411, 19438939043, 19525035441,
  19610527729, 19695416028, 19779700460, 19863381151, 19946458225, 20028931801, 20110801997, 20192068926, 20272732699, 20352793423,
  20432251200, 20511106133, 20589358320, 20667007854, 20744054824, 20820499313, 20896341401, 20971581162, 21046218665, 21120253974,
  21193687147, 21266518236, 21338747287, 21410374341, 21481399432, 21551822588, 21621643830, 21690863174, 21759480629, 21827496197,
  21894909871, 21961721638, 22027931475, 22093539352, 22158545230, 22222949061, 22286750788, 22349950344, 22412547654, 22474542631,
  22535935180, 22596725193, 22656912554, 22716497135, 22775478797, 22833857387, 22891632743, 22948804687, 23005373031, 23061337572,
  23116698094, 23171454367, 23225606145, 23279153169, 23332095164, 23384431839, 23436162885, 23487287978, 23537806775, 23587718916,
  23637024021, 23685721690, 23733811504, 23781293023, 23828165786, 23874429308, 23920083081, 23965126573, 24009559225, 24053380453,
  24096589645, 24139186159, 24181169323, 24222538433, 24263292753, 24303431511, 24342953897, 24381859063, 24420146118, 24457814129,
  24494862114, 24531289042, 24567093828, 24602275329, 24636832338, 24670763579, 24704067702, 24736743270, 24768788754, 24800202514,
  24830982779, 24861130994, 24890648586, 24919537325, 24947799131, 24975435357, 25002447338, 25028836365, 25054603736, 25079750730,
  25104278607, 25128188609, 25151481934, 25174159787, 25196223354, 25217673803, 25238512283, 25258739897, 25278357704, 25297366797,
  25315768305, 25333563230, 25350752526, 25367337240, 25383318371, 25398696929, 25413474044, 25427650630, 25441227552, 25454205687,
  25466585948, 25478369173, 25489556179, 25500147765, 25510144710, 25519547774, 25528357727, 25536575320, 25544201254, 25551236209,
  25557680878, 25563535934, 25568802091, 25573479982, 25577570123, 25581073075, 25583989377, 25586320100, 25588065283, 25589225437,
  25589801051, 25589792595, 25589200518, 25588025246, 25586267185, 25583926719, 25581004177, 25577499901, 25573414210, 25568747401,
  25563499750, 25557671511, 25551262877, 25544274057, 25536705236, 25528556576, 25519828216, 25510520233, 25500632719, 25490165743,
  25479119348, 25467493553, 25455288353, 25442503717, 25429139590, 25415195850, 25400672390, 25385569077, 25369885753, 25353622231,
  25336778299, 25319354232, 25301350707, 25282767330, 25263603765, 25243859560, 25223534232, 25202627360, 25181138399, 25159066775,
  25136412441, 25113174755, 25089353042, 25064946594, 25039954670, 25014376495, 24988211258, 24961458214, 24934116480, 24906185136,
  24877663225, 24848549857, 24818843997, 24788544569, 24757650568, 24726160834, 24694074505, 24661390448, 24628107370, 24594223933,
  24559738752, 24524650394, 24488957500, 24452658537, 24415751921, 24378236014, 24340109124, 24301369636, 24262015744, 24222045583,
  24181457226, 24140248887, 24098418618, 24055964097, 24012883256, 23969173881, 23924833554, 23879860023, 23834250695, 23788003201,
  23741114747, 23693582681, 23645404197, 23596576383, 23547096249, 23496960681, 23446166433, 23394710167, 23342588424, 23289797623,
  23236334062, 23182193872, 23127373183, 23071867820, 23015673447, 22958785555, 22901199450, 22842910242, 22783912834, 22724201903,
  22663771889, 22602616975, 22540731132, 22478107944, 22414740667, 22350622203, 22285745062, 22220101321, 22153682582, 22086479915,
  22018483819, 21949684076, 21880069694, 21809628788, 21738348422, 21666214418, 21593211072, 21519320799, 21444523602, 21368795415,
  21292679427, 21216173898, 21139338667, 21062200980, 20984666416, 20906733171, 20828395158, 20749654801, 20670510241, 20590959597,
  20511000970, 20430628052, 20349843294, 20268644735, 20187030394, 20104998269, 20022541814, 19939654400, 19856343069, 19772614948,
  19688449426, 19603839644, 19518802149, 19433330050, 19347425886, 19261111346, 19174350655, 19087136669, 18999471880, 18911363715,
  18822799969, 18733778212, 18644295976, 18554350783, 18463940113, 18373066521, 18281727457, 18189915168, 18097626998, 18004865535,
  17911628090, 17817922584, 17723735634, 17629048254, 17533868382, 17438193135, 17342113206, 17245454291, 17148296673, 17050637337,
  16952473228, 16853801247, 16754618253, 16654921061, 16554706442, 16453965217, 16352699971, 16250907332, 16148583879, 16045726142,
  15942330597, 15838387478, 15733899355, 15628862542, 15523273310, 15417127846, 15310415825, 15203139802, 15095295808, 14986879783,
  14877887615, 14768315125, 14658158064, 14547412112, 14436065950, 14324122046, 14211575857, 14098422759, 13984658047, 13870276934,
  13755362321, 13639982581, 13523956370, 13407293294, 13289973068, 13171990186, 13053354430, 12934044704, 12814055209, 12693475055,
  12572203043, 12450232985, 12327558598, 12204173437, 12080070939, 11955244419, 11829704166, 11703426010, 11576402820, 11448627272,
  11320109912, 11190825051, 11060764889, 10929940125, 10798323810, 10665965128, 10532817209, 10398851786, 10264059842, 10128432088,
  9991959016, 9854651723, 9716479285, 9577431407, 9437497534, 9296666772, 9154950416, 9012314438, 8868746965, 8724235791,
  8578802641, 8432418346, 8285017505, 8136640646, 7987261276, 7836842258, 7685409429, 7532902605, 7379357185, 7224698747,
  7068948465, 6912077518, 6754065053, 6594895127, 6434543433, 6272984458, 6110199266, 5946164182, 5780854664, 5614246940,
  5446308650, 5277035705, 5106372718, 4934287798, 4760747321, 4585715481, 4409154006, 4231023030, 4051278906, 3869876106,
  3686765179, 3501904552, 3315222221, 3126656230, 2936139371, 2743597918, 2548950945, 2352109751, 2152975449, 1951442089,
  1747378098, 1540641914, 1331070667, 1118473749, 902627207, 683257231, 460028461, 232513269, 0]

private def c171_out : List Nat :=
[0, 174205766, 347813508, 520823227, 693234925, 865048601, 1036264257, 1206881894, 1376901512, 1546323112,
  1715146695, 1883372261, 2050999811, 2218029344, 2384460860, 2550294358, 2715529836, 2880167293, 3044206727, 3207648135,
  3370491513, 3532736858, 3694384164, 3855433425, 4015884635, 4175737786, 4334992869, 4493649874, 4651708790, 4809169605,
  4966032306, 5122296878, 5277963304, 5433031566, 5587501644, 5741373517, 5894647162, 6047322554, 6199399666, 6350878468,
  6501758929, 6652041015, 6801724690, 6950809916, 7099296651, 7247184851, 7394474469, 7541165455, 7687257756, 7832751315,
  7977646073, 8121941966, 8265638926, 8408736883, 8551235761, 8693135480, 8834435956, 8975137100, 9115238818, 9254741010,
  9393643572, 9531946394, 9669649359, 9806752345, 9943255221, 10079157851, 10214460091, 10349161788, 10483262781, 10616762899,
  10749661981, 10881959875, 11013656439, 11144751544, 11275245070, 11405136904, 11534426941, 11663115086, 11791201249, 11918685350,
  12045567316, 12171847081, 12297524586, 12422599780, 12547072618, 12670943063, 12794211083, 12916876654, 13038939757, 13160400380,
  13281258517, 13401514167, 13521167336, 13640218034, 13758666278, 13876512092, 13993755503, 14110396544, 14226435253, 14341871673,
  14456705850, 14570937837, 14684567689, 14797595466, 14910021232, 15021845055, 15133067007, 15243687164, 15353705604, 15463122409,
  15571937665, 15680151461, 15787763889, 15894775044, 16001185023, 16106993926, 16212201858, 16316808924, 16420815231, 16524220888,
  16627026007, 16729230700, 16830835082, 16931839270, 17032243382, 17132047536, 17231251853, 17329856454, 17427861462, 17525266999,
  17622073190, 17718280158, 17813888028, 17908896924, 18003306972, 18097118296, 18190331021, 18282945271, 18374961170, 18466378842,
  18557198409, 18647419992, 18737043713, 18826069691, 18914498045, 19002328891, 19089562345, 19176198521, 19262237530, 19347679482,
  19432524488, 19516772663, 19600424117, 19683478958, 19765937291, 19847799218, 19929064838, 20009734244, 20089807528, 20169284779,
  20248166083, 20326451520, 20404141167, 20481235095, 20557733371, 20633636056, 20708943207, 20783654875, 20857771105, 20931291936,
  21004217402, 21076547531, 21148282344, 21219421857, 21289966077, 21359915008, 21429268646, 21498026981, 21566189993, 21633757655,
  21700729933, 21767106783, 21832888154, 21898073985, 21962664207, 22026658740, 22090057496, 22152860376, 22215067272, 22276678065,
  22337692626, 22398110815, 22457932479, 22517157456, 22575785569, 22633816630, 22691250438, 22748086778, 22804325424, 22859966132,
  22915008647, 22969452698, 23023297997, 23076544243, 23129191117, 23181238283, 23232685387, 23283532058, 23333777906, 23383422522,
  23432465476, 23480906318, 23528744577, 23575979759, 23622611347, 23668638799, 23714061548, 23758879001, 23803090536, 23846695504,
  23889693226, 23932082990, 23973864053, 24015035635, 24055596921, 24095547056, 24134885144, 24173610245, 24211721374, 24249217495,
  24286097519, 24322360300, 24358004628, 24393029226, 24427432742, 24461213740, 24494370690, 24526901956, 24558805769, 24590083541,
  24620736666, 24650766518, 24680174814, 24708963420, 24737133639, 24764686756, 24791624013, 24817946658, 24843655922, 24868753017,
  24893239137, 24917115433, 24940383062, 24963043164, 24985096860, 25006545253, 25027389401, 25047630318, 25067269052, 25086306688,
  25104744183, 25122582448, 25139822486, 25156465255, 25172511720, 25187962969, 25202819873, 25217083258, 25230753957, 25243832844,
  25256320716, 25268218351, 25279526507, 25290245924, 25300377323, 25309921436, 25318878975, 25327250603, 25335036963, 25342238710,
  25348856480, 25354890950, 25360342716, 25365212259, 25369500103, 25373206754, 25376333244, 25378879580, 25380846238, 25382233674,
  25383042323, 25383272600, 25382924899, 25381999593, 25380497033, 25378417516, 25375761352, 25372528829, 25368720213, 25364335748,
  25359375657, 25353840104, 25347729267, 25341043302, 25333782341, 25325946494, 25317535810, 25308550352, 25298990160, 25288855250,
  25278145613, 25266861217, 25255002004, 25242567893, 25229558735, 25215974397, 25201814721, 25187079522, 25171768589, 25155881684,
  25139419056, 25122381351, 25104768152, 25086579100, 25067813720, 25048471507, 25028552016, 25008054681, 24986978907, 24965324622,
  24943091163, 24920277835, 24896883911, 24872908629, 24848351194, 24823210776, 24797486610, 24771177795, 24744283393, 24716802429,
  24688733995, 24660077038, 24630830466, 24600993256, 24570564232, 24539542515, 24507926954, 24475716242, 24442909026, 24409503907,
  24375499437, 24340894243, 24305686779, 24269875447, 24233458597, 24196434526, 24158801605, 24120558017, 24081701886, 24042231276,
  24002144388, 23961439263, 23920113573, 23878165239, 23835592039, 23792391548, 23748561505, 23704099312, 23659002591, 23613268545,
  23566894515, 23519877690, 23472215154, 23423903914, 23374940853, 23325322722, 23275046181, 23224107772, 23172503912, 23120230901,
  23067284871, 23013661953, 22959357976, 22904368607, 22848689343, 22792315497, 22735242185, 22677464320, 22618976588, 22559773441,
  22499849073, 22439197469, 22377812230, 22315686630, 22252813590, 22189185641, 22124794885, 22059632951, 21993690939, 21926959381,
  21859428096, 21791086133, 21721921654, 21651921775, 21581072377, 21509357824, 21436760609, 21363260827, 21288834528, 21214022159,
  21138821989, 21063232278, 20987312865, 20911090996, 20834472250, 20757454824, 20680032629, 20602208090, 20523979348, 20445344523,
  20366301714, 20286844614, 20206975674, 20126692933, 20045994410, 19964878103, 19883337466, 19801365870, 19718970357, 19636158054,
  19552908350, 19469214386, 19385092709, 19300536428, 19215548082, 19130149360, 19044304487, 18958006319, 18871257348, 18784065001,
  18696417073, 18608311134, 18519744716, 18430715341, 18341220489, 18251262715, 18160839469, 18069942998, 17978570646, 17886725001,
  17794403375, 17701613687, 17608342556, 17514570994, 17420306941, 17325547512, 17230383401, 17134640304, 17038398504, 16941654986,
  16844406695, 16746650532, 16648383356, 16549601982, 16450303181, 16350477774, 16250128346, 16149251525, 16047843890, 15945901971,
  15843422244, 15740394943, 15636822638, 15532701643, 15428028229, 15322798583, 15217002380, 15110642175, 15003713999, 14896213793,
  14788137444, 14679480772, 14570239529, 14460409395, 14349979051, 14238950965, 14127320594, 14015083314, 13902234420, 13788769125,
  13674770330, 13560306408, 13445196015, 13329448757, 13213044349, 13095977285, 12978257347, 12859863439, 12740789762, 12621125426,
  12500769232, 12379714992, 12257956423, 12135487080, 12012300400, 11888389698, 11763765263, 11638402925, 11512295554, 11385435824,
  11257834282, 11129465239, 11000320895, 10870411949, 10739711453, 10608268589, 10476036488, 10342986883, 10209110757, 10074398822,
  9938841568, 9802450093, 9665193473, 9527061413, 9388043358, 9248128414, 9107327877, 8965607717, 8822956062, 8679360706,
  8534843374, 8389374898, 8242889875, 8095428834, 7946965282, 7797462082, 7646945071, 7495354065, 7342724463, 7188981843,
  7034147379, 6878192250, 6721095603, 6562841495, 6403405619, 6242762462, 6080893088, 5917773822, 5753380122, 5587688216,
  5420665744, 5252308617, 5082561448, 4911392346, 4738767687, 4564651665, 4389006008, 4211790850, 4032962544, 3852475562,
  3670280453, 3486335644, 3300569131, 3112918958, 2923317917, 2731692282, 2537961127, 2342035751, 2143817267, 1943199725,
  1740051552, 1534231186, 1325575758, 1113894658, 898963934, 680509776, 458196824, 231597450, 0]

private def c172_m0 : List Nat :=
[0, 172209293, 343827387, 514854307, 685290078, 855134724, 1024388269, 1193050735, 1361122146, 1528602525,
  1695491893, 1861790271, 2027497680, 2192614141, 2357139672, 2521074292, 2684418019, 2847170869, 3009332858, 3170904000,
  3331884310, 3492273799, 3652072479, 3811280360, 3969897450, 4127923757, 4285359286, 4442204042, 4598458026, 4754121240,
  4909193682, 5063675349, 5217566236, 5370866336, 5523575640, 5675694136, 5827221811, 5978158648, 6128504628, 6278259729,
  6427423927, 6575997194, 6723979501, 6871370813, 7018171094, 7164380303, 7309998397, 7455025328, 7599461045, 7743305491,
  7886558608, 8029220330, 8171290589, 8312769311, 8453656418, 8593951825, 8733655443, 8872767176, 9011286922, 9149214574,
  9286550016, 9423293127, 9559443777, 9695001827, 9829967132, 9964339535, 10098118889, 10231305056, 10363897906, 10495897317,
  10627303178, 10758115389, 10888333858, 11017958501, 11146989240, 11275426005, 11403268734, 11530517371, 11657171868, 11783232182,
  11908698279, 12033570129, 12157847710, 12281531006, 12404620007, 12527114708, 12649015110, 12770321221, 12891033053, 13011150623,
  13130673954, 13249603074, 13367938015, 13485678817, 13602825523, 13719378181, 13835336843, 13950701565, 14065472408, 14179649436,
  14293232717, 14406222323, 14518618330, 14630420816, 14741629863, 14852245557, 14962267986, 15071697241, 15180533417, 15288776611,
  15396426922, 15503484453, 15609949309, 15715821595, 15821101423, 15925788903, 16029884148, 16133387272, 16236298391, 16338617622,
  16440345084, 16541480897, 16642025182, 16741978060, 16841339655, 16940110090, 17038289489, 17135877976, 17232875677, 17329282716,
  17425099219, 17520325310, 17614961114, 17709006756, 17802462359, 17895328047, 17987603943, 18079290168, 18170386843, 18260894088,
  18350812021, 18440140760, 18528880420, 18617031115, 18704592956, 18791566054, 18877950517, 18963746451, 19048953963, 19133573162,
  19217604154, 19301047042, 19383901927, 19466168904, 19547848066, 19628939502, 19709443297, 19789359534, 19868688293, 19947429648,
  20025583668, 20103150419, 20180129959, 20256522343, 20332327621, 20407545835, 20482177024, 20556221219, 20629678447, 20702548727,
  20774832073, 20846528491, 20917637982, 20988160540, 21058096153, 21127444801, 21196206457, 21264381085, 21331968642, 21398969075,
  21465382324, 21531208319, 21596446981, 21661098222, 21725161944, 21788638040, 21851526391, 21913826869, 21975539336, 22036663642,
  22097199625, 22157147113, 22216505920, 22275275848, 22333456686, 22391048211, 22448050185, 22504462357, 22560284461, 22615516216,
  22670157327, 22724207481, 22777666350, 22830533590, 22882808837, 22934491711, 22985581813, 23036078724, 23085982006, 23135291200,
  23184005826, 23232125382, 23279649341, 23326577154, 23372908246, 23418642015, 23463777833, 23508315042, 23552252955, 23595590854,
  23638327989, 23680463573, 23721996784, 23762926761, 23803252603, 23842973365, 23882088056, 23920595636, 23958495012, 23995785034,
  24032464490, 24068532100, 24103986510, 24138826284, 24173049892, 24206655698, 24239641937, 24272009977, 24303761167, 24334896839,
  24365418306, 24395327223, 24424625393, 24453314059, 24481394447, 24508867739, 24535735127, 24561997783, 24587656862, 24612713501,
  24637168794, 24661023843, 24684279732, 24706937527, 24728998276, 24750462983, 24771332608, 24791608147, 24811290630, 24830380962,
  24848880003, 24866788704, 24884107970, 24900838717, 24916981980, 24932538581, 24947509295, 24961894907, 24975696242, 24988914048,
  25001549054, 25013601972, 25025073494, 25035964294, 25046275058, 25056006451, 25065159090, 25073733574, 25081730512, 25089150494,
  25095994154, 25102262043, 25107954600, 25113072306, 25117615623, 25121585537, 25124982017, 25127805496, 25130056389, 25131735091,
  25132841975, 25133377395, 25133341684, 25132735154, 25131558062, 25129810679, 25127493254, 25124606015, 25121149169, 25117122901,
  25112527337, 25107362619, 25101628866, 25095326174, 25088454618, 25081014211, 25073004980, 25064426931, 25055280046, 25045564281,
  25035279571, 25024425824, 25013002925, 25001010693, 24988448963, 24975317545, 24961616222, 24947344752, 24932502866, 24917090778,
  24901109099, 24884557383, 24867435241, 24849742168, 24831477631, 24812641157, 24793232153, 24773249995, 24752694582, 24731565224,
  24709861199, 24687581754, 24664726102, 24641293422, 24617282859, 24592693624, 24567524791, 24541775398, 24515444446, 24488531004,
  24461033996, 24432952307, 24404284891, 24375030551, 24345188384, 24314757219, 24283735727, 24252122535, 24219916224, 24187115327,
  24153718452, 24119724033, 24085130455, 24049936050, 24014139096, 23977737948, 23940730773, 23903115678, 23864890710, 23826054056,
  23786603741, 23746537423, 23705853010, 23664548266, 23622620753, 23580068198, 23536887990, 23493077741, 23448634642, 23403556025,
  23357839069, 23311480849, 23264478363, 23216828487, 23168527965, 23119573451, 23069961481, 23019688467, 22968750705, 22917144324,
  22864865452, 22811909917, 22758273386, 22703951355, 22648939139, 22593231858, 22536824428, 22479711541, 22421887655, 22363346972,
  22304083488, 22244090813, 22183362235, 22121890691, 22059668729, 21996688471, 21932941568, 21868419146, 21803111765, 21737009276,
  21670100766, 21602374438, 21533817456, 21464415756, 21394153764, 21323014047, 21250976786, 21178018142, 21104675133, 21030946055,
  20956829176, 20882322756, 20807486634, 20732348055, 20656812599, 20580878463, 20504539558, 20427798310, 20350652859, 20273101324,
  20195141806, 20116767996, 20037982346, 19958782896, 19879167663, 19799134646, 19718677300, 19637788994, 19556476772, 19474747760,
  19392581346, 19309970672, 19226932286, 19143459295, 19059554239, 18975238808, 18890477226, 18805262349, 18719596669, 18633487613,
  18546922976, 18459900328, 18372417200, 18284471116, 18196059555, 18107185071, 18017845116, 17928031936, 17837742875, 17746980521,
  17655742185, 17564035788, 17471847947, 17379159676, 17285978913, 17192302775, 17098221954, 17003562147, 16908403637, 16812743410,
  16716578409, 16619905537, 16522721652, 16425023569, 16326808059, 16228065943, 16128799805, 16029006274, 15928681930, 15827823301,
  15726426864, 15624482854, 15521993839, 15418956134, 15315366010, 15211219655, 15106506742, 15001229827, 14895384942, 14788968026,
  14681974967, 14574401585, 14466243633, 14357496790, 14248149736, 14138204940, 14027657859, 13916503870, 13804738267, 13692356263,
  13579440759, 13466060128, 13352033025, 13237369058, 13122047941, 13006064168, 12889427520, 12772116903, 12654126517, 12535545472,
  12416272569, 12296301620, 12175626342, 12054240290, 11932136901, 11809309489, 11685768345, 11561489297, 11436465216, 11310688777,
  11184170526, 11056884774, 10928823721, 10799998065, 10670380859, 10540021286, 10408872475, 10276906161, 10144113326, 10010484681,
  9876010718, 9740702534, 9604529204, 9467480434, 9329545670, 9190714016, 9050996769, 8910359899, 8768791534, 8626279469,
  8482845428, 8338460242, 8193058510, 8046680760, 7899300498, 7750880589, 7601446869, 7450939153, 7299392841, 7146733511,
  6992982337, 6838110499, 6682097142, 6524926325, 6366573740, 6207013874, 6046227791, 5884191816, 5720881406, 5556272791,
  5390333610, 5223059774, 5054395895, 4884310083, 4712768714, 4539735982, 4365173615, 4189041748, 4011296733, 3831893042,
  3650781223, 3467919704, 3283236482, 3096669599, 2908151849, 2717609504, 2524961640, 2330119554, 2132984361, 1933450109,
  1731385227, 1526648152, 1319076014, 1108478205, 894630771, 677259904, 456030243, 230514160, 0]

private def c172_out : List Nat :=
[0, 172205139, 343819095, 514841892, 685273554, 855114106, 1024363572, 1193021975, 1361089338, 1528565684,
  1695451034, 1861745410, 2027448833, 2192561323, 2357082899, 2521013579, 2684353382, 2847102324, 3009260421, 3170827687,
  3331804137, 3492189782, 3651984635, 3811188705, 3969802001, 4127824530, 4285256297, 4442097307, 4598347562, 4754007063,
  4909075809, 5063553797, 5217441022, 5370737477, 5523443153, 5675558038, 5827082119, 5978015379, 6128357799, 6278109358,
  6427270031, 6575839791, 6723818607, 6871206446, 7018003272, 7164209044, 7309823718, 7454847247, 7599279579, 7743120658,
  7886370425, 8029028816, 8171095762, 8312571189, 8453455018, 8593747166, 8733447542, 8872556052, 9011072593, 9148997058,
  9286329332, 9423069293, 9559216811, 9694771748, 9829733958, 9964103284, 10097879580, 10231062707, 10363652536, 10495648945,
  10627051822, 10757861068, 10888076591, 11017698306, 11146726136, 11275160011, 11402999868, 11530245653, 11656897316, 11782954816,
  11908418117, 12033287190, 12157562014, 12281242571, 12404328852, 12526820852, 12648718573, 12770022021, 12890731209, 13010846154,
  13130366879, 13249293412, 13367625786, 13485364040, 13602508218, 13719058367, 13835014539, 13950376790, 14065145181, 14179319776,
  14292900644, 14405887856, 14518281488, 14630081618, 14741288328, 14851901704, 14961921835, 15071348811, 15180182727, 15288423680,
  15396071770, 15503127100, 15609589773, 15715459896, 15820737580, 15925422935, 16029516074, 16133017112, 16235926164, 16338243347,
  16439968780, 16541102583, 16641644878, 16741595786, 16840955429, 16939723931, 17037901416, 17135488009, 17232483835, 17328889018,
  17424703684, 17519927957, 17614561963, 17708605825, 17802059668, 17894923615, 17987197788, 18078882310, 18169977301, 18260482881,
  18350399168, 18439726280, 18528464332, 18616613437, 18704173708, 18791145255, 18877528186, 18963322607, 19048528624, 19133146347,
  19217175882, 19300617332, 19383470797, 19465736373, 19547414153, 19628504226, 19709006676, 19788921587, 19868249038, 19946989104,
  20025141854, 20102707353, 20179685660, 20256076830, 20331880911, 20407097948, 20481727978, 20555771033, 20629227139, 20702096315,
  20774378575, 20846073926, 20917182367, 20987703894, 21057638494, 21126986148, 21195746828, 21263920498, 21331507115, 21398506626,
  21464918971, 21530744080, 21595981874, 21660632265, 21724695155, 21788170437, 21851057992, 21913357692, 21975069398, 22036192961,
  22096728219, 22156674999, 22216033116, 22274802371, 22332982554, 22390573441, 22447574795, 22503986365, 22559807884, 22615039072,
  22669679632, 22723729253, 22777187607, 22830054348, 22882329114, 22934011525, 22985101180, 23035597662, 23085500532, 23134809331,
  23183523579, 23231642773, 23279166388, 23326093874, 23372424655, 23418158131, 23463293672, 23507830621, 23551768291, 23595105964,
  23637842888, 23679978278, 23721511312, 23762441129, 23802766827, 23842487462, 23881602042, 23920109528, 23958008826, 23995298786,
  24031978196, 24068045777, 24103500174, 24138339951, 24172563578, 24206169419, 24239155709, 24271523816, 24303275089, 24334410859,
  24364932441, 24394841488, 24424139803, 24452828630, 24480909194, 24508382678, 24535250272, 24561513149, 24587172464, 24612229354,
  24636684913, 24660540243, 24683796427, 24706454531, 24728515604, 24749980650, 24770850628, 24791126534, 24810809398, 24829900125,
  24848399575, 24866308699, 24883628402, 24900359599, 24916503326, 24932060404, 24947031609, 24961417726, 24975219579, 24988437916,
  25001073466, 25013126941, 25024599033, 25035490416, 25045801775, 25055533776, 25064687036, 25073262153, 25081259737, 25088680378,
  25095524709, 25101793282, 25107486535, 25112604949, 25117148986, 25121119633, 25124516857, 25127341092, 25129592753, 25131272235,
  25132379911, 25132916134, 25132881238, 25132275534, 25131099280, 25129352746, 25127036181, 25124149814, 25120693851, 25116668476,
  25112073817, 25106910015, 25101177189, 25094875435, 25088004827, 25080565379, 25072557118, 25063980050, 25054834156, 25045119393,
  25034835694, 25023982969, 25012561102, 25000569913, 24988009236, 24974878881, 24961178631, 24946908244, 24932067451, 24916656466,
  24900675900, 24884125306, 24867004296, 24849312365, 24831048980, 24812213667, 24792805834, 24772824856, 24752270632, 24731142472,
  24709439655, 24687161427, 24664307001, 24640875556, 24616866238, 24592278256, 24567110685, 24541362563, 24515032891, 24488120738,
  24460625027, 24432544644, 24403878543, 24374625527, 24344784692, 24314354867, 24283334724, 24251722889, 24219517944, 24186718421,
  24153322928, 24119329899, 24084737719, 24049544720, 24013749181, 23977349456, 23940343711, 23902730054, 23864506533, 23825671333,
  23786222480, 23746157632, 23705474696, 23664171437, 23622245417, 23579694362, 23536515662, 23492706928, 23448265352, 23403188265,
  23357472846, 23311116170, 23264115236, 23216466919, 23168167964, 23119215024, 23069604634, 23019333208, 22968397041, 22916792262,
  22864514998, 22811561078, 22757926169, 22703605767, 22648595187, 22592889549, 22536483768, 22479372537, 22421550313, 22363011299,
  22303749490, 22243758497, 22183031608, 22121561759, 22059341498, 21996362947, 21932617758, 21868097056, 21802791402, 21736690646,
  21669783875, 21602059292, 21533504061, 21464104118, 21393843889, 21322705941, 21250670455, 21177713592, 21104372364, 21030645067,
  20956529969, 20882025330, 20807190989, 20732054191, 20656520516, 20580588161, 20504251037, 20427511570, 20350367900, 20272818146,
  20194860409, 20116488380, 20037704511, 19958506842, 19878893390, 19798862154, 19718406589, 19637520064, 19556209623, 19474482392,
  19392317759, 19309708866, 19226672261, 19143201051, 19059297776, 18974984126, 18890224325, 18805011229, 18719347330, 18633240055,
  18546677199, 18459656332, 18372174985, 18284230682, 18195820902, 18106948199, 18017610025, 17927798626, 17837511346, 17746750773,
  17655514218, 17563809602, 17471623542, 17378937052, 17285758070, 17192083713, 17098004673, 17003346647, 16908189918, 16812531472,
  16716368252, 16619697161, 16522515057, 16424818755, 16326605026, 16227864691, 16128600334, 16028808584, 15928486021, 15827629173,
  15726234517, 15624292288, 15521805054, 15418769130, 15315180787, 15211036213, 15106325081, 15001049947, 14895206842, 14788791707,
  14681800429, 14574228828, 14466072657, 14357327595, 14247982322, 14138039307, 14027494007, 13916341799, 13804577977, 13692197754,
  13579284031, 13465905181, 13351879859, 13237217673, 13121898337, 13005916345, 12889281478, 12771972642, 12653984037, 12535404773,
  12416133651, 12296164483, 12175490986, 12054106715, 11932005107, 11809179476, 11685640113, 11561362846, 11436340546, 11310565888,
  11184049418, 11056765447, 10928706175, 10799882300, 10670266875, 10539909083, 10408762053, 10276797520, 10144006466, 10010379602,
  9875907420, 9740601017, 9604429468, 9467382479, 9329449496, 9190619623, 9050904157, 8910269068, 8768702484, 8626192200,
  8482759940, 8338376535, 8192976584, 8046600615, 7899222134, 7750804006, 7601372067, 7450866132, 7299321601, 7146664052,
  6992914659, 6838044602, 6682033026, 6524863990, 6366513186, 6206955101, 6046170799, 5884136605, 5720827976, 5556221142,
  5390283742, 5223011687, 5054349589, 4884265558, 4712725970, 4539695019, 4365134433, 4189004347, 4011261113, 3831859203,
  3650749165, 3467889427, 3283207986, 3096642884, 2908126915, 2717586351, 2524940268, 2330099963, 2132966551, 1933434080,
  1731370979, 1526635685, 1319065328, 1108469300, 894623647, 677254561, 456026681, 230512379, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 578 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 448 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100157664 100934080 1000000 tailC_130_1024 448 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 301633259955 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    301633259955 * 776416 ^ 100 ≤ 4 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 578, (runPrimalTours 578 130 1024 100 (gsInitList180 578)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 578) (b := 130) (epsP := 1024) (s_sub_b := 448) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100157664) (bp := 100934080) (p := 776416) (q := 1000000)
    (D := 1000000000) (A := 301633259955) (B := 4) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 578 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 408) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 578 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 407) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 578 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 406) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 578 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 406) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 578 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 578 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 578 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 578 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 578 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 578 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 578 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 578 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 172205001 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 578 W14_D_FIN W14_EPS_172 (runCone 578 w14OuterCone c172_out) = 172205001 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 172205001 D24 (1693740 * 1693740) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 578 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 578 578 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 578 578 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 578, (gsSchedUQ24_180 578 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 578 w14OuterStages = (runPrimalTours 578 172 W14_EPS_172 21 (runPrimalTours 578 171 W14_EPS_172 2 (runPrimalTours 578 170 W14_EPS_172 7 (runPrimalTours 578 130 W14_EPS_PRE 100 (gsInitList180 578))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 578 w14OuterStages = (runPrimalTours 578 172 44000 21 (runPrimalTours 578 171 44000 2 (runPrimalTours 578 170 44000 7 (runPrimalTours 578 130 1024 100 (gsInitList180 578))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 578, (runPrimalTours 578 170 44000 7 (runPrimalTours 578 130 1024 100 (gsInitList180 578))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 578, (runPrimalTours 578 171 44000 2 (runPrimalTours 578 170 44000 7 (runPrimalTours 578 130 1024 100 (gsInitList180 578)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 578 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 578) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 578) (le_refl 578)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 578) (le_refl 578)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 172205001 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 578 W14_D_FIN W14_EPS_172
            (runCone 578 w14OuterCone (gsSchedUQ24_180 578 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 578 W14_D_FIN W14_EPS_172 (runCone 578 w14OuterCone c172_out) := hmono_n
      _ = 172205001 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((172205001 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1693740 * 1693740 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
