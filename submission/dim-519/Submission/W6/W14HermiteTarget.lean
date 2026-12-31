import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 519` Hermite Multiplier (`gamma = 1013090 / 10000 = 101.309000`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 169x2 -> 170x5 -> 171x2 -> 172x25` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `154960238` (`gamma_exact = 101.308971 <= 101.309000`).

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
def W14_GAMMA_NUM : Nat := 1013090
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 5 W14_EPS_172
  , .primal 171 2 W14_EPS_172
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
[0, 1308409984, 2611768192, 3910074624, 5203329280, 6491532160, 7774683264, 9052782592, 10325830144, 11593825920,
  12856769920, 14114662144, 15367502592, 16615291264, 17858028160, 19095713280, 20328346624, 21555928192, 22778457984, 23995936000,
  25208362240, 26415736704, 27618059392, 28815330304, 30007549440, 31194716800, 32376832384, 33553896192, 34725908224, 35892868480,
  37054776960, 38211633664, 39363438592, 40510191744, 41651893120, 42788542720, 43920140544, 45046686592, 46168180864, 47284623360,
  48396014080, 49502353024, 50603640192, 51699875584, 52791059200, 53877191040, 54958271104, 56034299392, 57105275904, 58171200640,
  59232073600, 60287894784, 61338664192, 62384381824, 63425047680, 64460661760, 65491224064, 66516734592, 67537193344, 68552600320,
  69562955520, 70568258944, 71568510592, 72563710464, 73553858560, 74538954880, 75518999424, 76493992192, 77463933184, 78428822400,
  79388659840, 80343445504, 81293179392, 82237861504, 83177491840, 84112070400, 85041597184, 85966072192, 86885495424, 87799866880,
  88709186560, 89613454464, 90512670592, 91406834944, 92295947520, 93180008320, 94059017344, 94932974592, 95801880064, 96665733760,
  97524535680, 98378285824, 99226984192, 100070630784, 100909225600, 101742768640, 102571259904, 103394699392, 104213087104, 105026423040,
  105834707200, 106637939584, 107436120192, 108229249024, 109017326080, 109800351360, 110578324864, 111351246592, 112119116544, 112881934720,
  113639701120, 114392415744, 115140078592, 115882689664, 116620248960, 117352756480, 118080212224, 118802616192, 119519968384, 120232268800,
  120939517440, 121641714304, 122338859392, 123030952704, 123717994240, 124399984000, 125076921984, 125748808192, 126415642624, 127077425280,
  127734156160, 128385835264, 129032462592, 129674038144, 130310561920, 130942033920, 131568454144, 132189822592, 132806139264, 133417404160,
  134023617280, 134624778624, 135220888192, 135811945984, 136397952000, 136978906240, 137554808704, 138125659392, 138691458304, 139252205440,
  139807900800, 140358544384, 140904136192, 141444676224, 141980164480, 142510600960, 143035985664, 143556318592, 144071599744, 144581829120,
  145087006720, 145587132544, 146082206592, 146572228864, 147057199360, 147537118080, 148011985024, 148481800192, 148946563584, 149406275200,
  149860935040, 150310543104, 150755099392, 151194603904, 151629056640, 152058457600, 152482806784, 152902104192, 153316349824, 153725543680,
  154129685760, 154528776064, 154922814592, 155311801344, 155695736320, 156074619520, 156448450944, 156817230592, 157180958464, 157539634560,
  157893258880, 158241831424, 158585352192, 158923821184, 159257238400, 159585603840, 159908917504, 160227179392, 160540389504, 160848547840,
  161151654400, 161449709184, 161742712192, 162030663424, 162313562880, 162591410560, 162864206464, 163131950592, 163394642944, 163652283520,
  163904872320, 164152409344, 164394894592, 164632328064, 164864709760, 165092039680, 165314317824, 165531544192, 165743718784, 165950841600,
  166152912640, 166349931904, 166541899392, 166728815104, 166910679040, 167087491200, 167259251584, 167425960192, 167587617024, 167744222080,
  167895775360, 168042276864, 168183726592, 168320124544, 168451470720, 168577765120, 168699007744, 168815198592, 168926337664, 169032424960,
  169133460480, 169229444224, 169320376192, 169406256384, 169487084800, 169562861440, 169633586304, 169699259392, 169759880704, 169815450240,
  169865968000, 169911433984, 169951848192, 169987210624, 170017521280, 170042780160, 170062987264, 170078142592, 170088246144, 170093297920,
  170093297920, 170088246144, 170078142592, 170062987264, 170042780160, 170017521280, 169987210624, 169951848192, 169911433984, 169865968000,
  169815450240, 169759880704, 169699259392, 169633586304, 169562861440, 169487084800, 169406256384, 169320376192, 169229444224, 169133460480,
  169032424960, 168926337664, 168815198592, 168699007744, 168577765120, 168451470720, 168320124544, 168183726592, 168042276864, 167895775360,
  167744222080, 167587617024, 167425960192, 167259251584, 167087491200, 166910679040, 166728815104, 166541899392, 166349931904, 166152912640,
  165950841600, 165743718784, 165531544192, 165314317824, 165092039680, 164864709760, 164632328064, 164394894592, 164152409344, 163904872320,
  163652283520, 163394642944, 163131950592, 162864206464, 162591410560, 162313562880, 162030663424, 161742712192, 161449709184, 161151654400,
  160848547840, 160540389504, 160227179392, 159908917504, 159585603840, 159257238400, 158923821184, 158585352192, 158241831424, 157893258880,
  157539634560, 157180958464, 156817230592, 156448450944, 156074619520, 155695736320, 155311801344, 154922814592, 154528776064, 154129685760,
  153725543680, 153316349824, 152902104192, 152482806784, 152058457600, 151629056640, 151194603904, 150755099392, 150310543104, 149860935040,
  149406275200, 148946563584, 148481800192, 148011985024, 147537118080, 147057199360, 146572228864, 146082206592, 145587132544, 145087006720,
  144581829120, 144071599744, 143556318592, 143035985664, 142510600960, 141980164480, 141444676224, 140904136192, 140358544384, 139807900800,
  139252205440, 138691458304, 138125659392, 137554808704, 136978906240, 136397952000, 135811945984, 135220888192, 134624778624, 134023617280,
  133417404160, 132806139264, 132189822592, 131568454144, 130942033920, 130310561920, 129674038144, 129032462592, 128385835264, 127734156160,
  127077425280, 126415642624, 125748808192, 125076921984, 124399984000, 123717994240, 123030952704, 122338859392, 121641714304, 120939517440,
  120232268800, 119519968384, 118802616192, 118080212224, 117352756480, 116620248960, 115882689664, 115140078592, 114392415744, 113639701120,
  112881934720, 112119116544, 111351246592, 110578324864, 109800351360, 109017326080, 108229249024, 107436120192, 106637939584, 105834707200,
  105026423040, 104213087104, 103394699392, 102571259904, 101742768640, 100909225600, 100070630784, 99226984192, 98378285824, 97524535680,
  96665733760, 95801880064, 94932974592, 94059017344, 93180008320, 92295947520, 91406834944, 90512670592, 89613454464, 88709186560,
  87799866880, 86885495424, 85966072192, 85041597184, 84112070400, 83177491840, 82237861504, 81293179392, 80343445504, 79388659840,
  78428822400, 77463933184, 76493992192, 75518999424, 74538954880, 73553858560, 72563710464, 71568510592, 70568258944, 69562955520,
  68552600320, 67537193344, 66516734592, 65491224064, 64460661760, 63425047680, 62384381824, 61338664192, 60287894784, 59232073600,
  58171200640, 57105275904, 56034299392, 54958271104, 53877191040, 52791059200, 51699875584, 50603640192, 49502353024, 48396014080,
  47284623360, 46168180864, 45046686592, 43920140544, 42788542720, 41651893120, 40510191744, 39363438592, 38211633664, 37054776960,
  35892868480, 34725908224, 33553896192, 32376832384, 31194716800, 30007549440, 28815330304, 27618059392, 26415736704, 25208362240,
  23995936000, 22778457984, 21555928192, 20328346624, 19095713280, 17858028160, 16615291264, 15367502592, 14114662144, 12856769920,
  11593825920, 10325830144, 9052782592, 7774683264, 6491532160, 5203329280, 3910074624, 2611768192, 1308409984, 0]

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
[0, 187455188, 374191048, 560207567, 745504732, 930082528, 1113940938, 1297079945, 1479499530, 1661199674,
  1842180357, 2022441557, 2201983253, 2380805424, 2558908047, 2736291099, 2912954559, 3088898404, 3264122611, 3438627158,
  3612412023, 3785477185, 3957822623, 4129448316, 4300354244, 4470540388, 4640006729, 4808753249, 4976779932, 5144086761,
  5310673721, 5476540799, 5641687981, 5806115255, 5969822611, 6132810039, 6295077531, 6456625080, 6617452680, 6777560327,
  6936948018, 7095615751, 7253563526, 7410791344, 7567299207, 7723087120, 7878155088, 8032503118, 8186131219, 8339039401,
  8491227675, 8642696055, 8793444556, 8943473194, 9092781986, 9241370951, 9389240110, 9536389485, 9682819099, 9828528977,
  9973519144, 10117789628, 10261340456, 10404171659, 10546283266, 10687675310, 10828347823, 10968300838, 11107534390, 11246048515,
  11383843248, 11520918626, 11657274687, 11792911469, 11927829010, 12062027350, 12195506528, 12328266583, 12460307555, 12591629485,
  12722232412, 12852116376, 12981281416, 13109727572, 13237454883, 13364463387, 13490753122, 13616324125, 13741176433, 13865310080,
  13988725101, 14111421529, 14233399395, 14354658729, 14475199559, 14595021912, 14714125813, 14832511284, 14950178345, 15067127014,
  15183357306, 15298869233, 15413662804, 15527738025, 15641094899, 15753733424, 15865653596, 15976855406, 16087338841, 16197103883,
  16306150509, 16414478691, 16522088396, 16628979586, 16735152215, 16840606233, 16945341582, 17049358197, 17152656006, 17255234929,
  17357094877, 17458235754, 17558657453, 17658359858, 17757342843, 17855606271, 17953149993, 18049973848, 18146077660, 18241461242,
  18336124389, 18430066881, 18523288479, 18615788964, 18707568133, 18798625802, 18888961802, 18978575981, 19067468202, 19155638349,
  19243086317, 19329812015, 19415815367, 19501096311, 19585654798, 19669490793, 19752604274, 19834995231, 19916663666, 19997609592,
  20077833035, 20157334030, 20236112625, 20314168876, 20391502849, 20468114620, 20544004275, 20619171907, 20693617618, 20767341518,
  20840343724, 20912624361, 20984183561, 21055021463, 21125138211, 21194533955, 21263208851, 21331163061, 21398396749, 21464910087,
  21530703248, 21595776410, 21660129755, 21723763472, 21786677764, 21848872834, 21910348886, 21971106126, 22031144760, 22090464994,
  22149067035, 22206951087, 22264117360, 22320566062, 22376297399, 22431311574, 22485608788, 22539189239, 22592053122, 22644200628,
  22695631944, 22746347253, 22796346733, 22845630558, 22894198896, 22942051909, 22989189753, 23035612579, 23081320532, 23126313751,
  23170592367, 23214156503, 23257006272, 23299141778, 23340563117, 23381270374, 23421263622, 23460542925, 23499108334, 23536959890,
  23574097619, 23610521537, 23646231643, 23681227926, 23715510361, 23749078904, 23781933498, 23814074069, 23845500524, 23876212756,
  23906210636, 23935494020, 23964062741, 23991916613, 24019055430, 24045478962, 24071186957, 24096179140, 24120455211, 24144014844,
  24166857687, 24188983361, 24210391457, 24231081537, 24251053134, 24270305747, 24288838843, 24306651852, 24323744168, 24340115146,
  24355764101, 24370690307, 24384892993, 24398371341, 24411124486, 24423151511, 24434451446, 24445023261, 24454865868, 24463978113,
  24472358773, 24480006552, 24486920076, 24493097886, 24498538430, 24503240057, 24507201007, 24510419397, 24512893211, 24514620279,
  24515598257, 24515824591, 24515301403, 24514030861, 24512015013, 24509255746, 24505754992, 24501514647, 24496537290, 24490824140,
  24484377022, 24477197726, 24469288005, 24460649572, 24451284106, 24441193246, 24430378595, 24418841673, 24406584007, 24393607088,
  24379912369, 24365501264, 24350375150, 24334535317, 24317983067, 24300719662, 24282746327, 24264064247, 24244674519, 24224578251,
  24203776512, 24182270332, 24160060701, 24137148570, 24113534849, 24089220409, 24064206027, 24038492492, 24012080552, 23984970915,
  23957164247, 23928661172, 23899462947, 23869571345, 23838986730, 23807709538, 23775740046, 23743078486, 23709725163, 23675680218,
  23640943746, 23605516527, 23569398557, 23532589784, 23495090108, 23456899381, 23418017405, 23378443932, 23338178796, 23297221646,
  23255572078, 23213229637, 23170193950, 23126464451, 23082040519, 23036921618, 22991107011, 22944596344, 22897388905, 22849483771,
  22800879957, 22751576413, 22701572025, 22650865772, 22599456404, 22547342602, 22494522975, 22440996060, 22386760491, 22331814651,
  22276156846, 22219785299, 22162698416, 22104894389, 22046370922, 21987126049, 21927157615, 21866463196, 21805040585, 21742887131,
  21680000474, 21616377701, 21552016083, 21486912693, 21421064464, 21354468232, 21287120669, 21219018278, 21150157443, 21080534393,
  21010145200, 20938985781, 20867051838, 20794339073, 20720842797, 20646558112, 20571479900, 20495602806, 20418921223, 20341429282,
  20263120823, 20183989384, 20104028174, 20023230135, 19941587711, 19859092927, 19775737356, 19691512069, 19606407585, 19520413816,
  19433519994, 19345714621, 19256985279, 19167318561, 19076699917, 18985113451, 18892541676, 18798965151, 18704362031, 18608707407,
  18511971581, 18414760107, 18317080907, 18218920602, 18120260208, 18021107666, 17921460095, 17821408191, 17720777653, 17619648768,
  17518018523, 17415883866, 17313241701, 17210088891, 17106422253, 17002238562, 16897528642, 16792295081, 16686534510, 16580243513,
  16473418622, 16366056318, 16258146838, 16149692755, 16040690387, 15931136010, 15821025814, 15710349478, 15599109561, 15487302099,
  15374923036, 15261968265, 15148433609, 15034314826, 14919607599, 14804300614, 14688396345, 14571890253, 14454777719, 14337054043,
  14218714444, 14099841828, 13980504573, 13860521341, 13739901744, 13618625503, 13496687117, 13374096374, 13250832186, 13126888760,
  13002355212, 12877130350, 12751207993, 12624581865, 12497245528, 12369192427, 12240415884, 12110926198, 11980699205, 11849727784,
  11718004619, 11585540265, 11452309041, 11318303158, 11183533324, 11047972601, 10911670182, 10774579207, 10636671422, 10497937821,
  10358369126, 10217955841, 10076709076, 9934597920, 9791612091, 9647741049, 9502973913, 9357321995, 9210751281, 9063249914,
  8914805706, 8765440399, 8615124843, 8463793655, 8311487383, 8158179555, 8003833056, 7848473745, 7692041462, 7534571631,
  7375989857, 7216317340, 7055525290, 6893592883, 6730504209, 6566234995, 6400759764, 6234059618, 6066110923, 5896889180,
  5726370664, 5554523064, 5381342344, 5206773173, 5030783722, 4853340433, 4674407571, 4493946943, 4311918768, 4128279491,
  3942983687, 3755982017, 3567233035, 3376664877, 3184215745, 2989818610, 2793399950, 2594879076, 2394167562, 2191166848,
  1985771373, 1777850042, 1567261890, 1353844815, 1137409231, 917732617, 694543313, 467509540, 236210833, 0]

private def eVec130 : List Nat :=
[0, 8882956, 17736581, 26560623, 35354835, 44118972, 52852789, 61556044, 70228496, 78869908,
  87480044, 96058668, 104605549, 113120456, 121603161, 130053437, 138471061, 146855810, 155207464, 163525805,
  171810616, 180061683, 188278795, 196461742, 204610315, 212724310, 220803521, 228847749, 236856792, 244830454,
  252768540, 260670856, 268537211, 276367417, 284161286, 291918633, 299639276, 307323035, 314969730, 322579186,
  330151228, 337685685, 345182385, 352641162, 360061850, 367444285, 374788304, 382093750, 389360464, 396588291,
  403777079, 410926675, 418036931, 425107700, 432138837, 439130199, 446081646, 452993040, 459864242, 466695120,
  473485540, 480235372, 486944488, 493612761, 500240067, 506826284, 513371292, 519874972, 526337208, 532757885,
  539136893, 545474119, 551769457, 558022799, 564234042, 570403083, 576529821, 582614158, 588655998, 594655245,
  600611808, 606525595, 612396517, 618224488, 624009422, 629751236, 635449849, 641105181, 646717154, 652285693,
  657810723, 663292173, 668729972, 674124051, 679474345, 684780786, 690043314, 695261866, 700436382, 705566805,
  710653078, 715695147, 720692959, 725646463, 730555610, 735420352, 740240644, 745016440, 749747699, 754434378,
  759076440, 763673846, 768226560, 772734548, 777197776, 781616214, 785989831, 790318600, 794602493, 798841487,
  803035556, 807184680, 811288838, 815348010, 819362179, 823331330, 827255447, 831134518, 834968531, 838757475,
  842501342, 846200125, 849853817, 853462415, 857025920, 860544333, 864017658, 867445904, 870829080, 874167199,
  877460276, 880708328, 883911375, 887069439, 890182545, 893250719, 896273991, 899252391, 902185953, 905074713,
  907918708, 910717979, 913472566, 916182513, 918847867, 921468674, 924044985, 926576851, 929064326, 931507463,
  933906321, 936260958, 938571434, 940837811, 943060153, 945238525, 947372995, 949463630, 951510501, 953513680,
  955473238, 957389252, 959261796, 961090949, 962876788, 964619394, 966318849, 967975235, 969588636, 971159137,
  972686825, 974171788, 975614115, 977013894, 978371219, 979686180, 980958872, 982189389, 983377826, 984524280,
  985628849, 986691630, 987712724, 988692231, 989630252, 990526890, 991382247, 992196428, 992969537, 993701681,
  994392965, 995043496, 995653384, 996222736, 996751663, 997240273, 997688679, 998096992, 998465324, 998793788,
  999082498, 999331567, 999541111, 999711244, 999842083, 999933744, 999986344, 1000000000, 999974831, 999910955,
  999808490, 999667557, 999488276, 999270765, 999015147, 998721542, 998390072, 998020858, 997614024, 997169691,
  996687982, 996169021, 995612932, 995019837, 994389862, 993723131, 993019769, 992279900, 991503649, 990691143,
  989842507, 988957866, 988037348, 987081078, 986089182, 985061787, 983999021, 982901010, 981767881, 980599761,
  979396777, 978159058, 976886731, 975579922, 974238761, 972863375, 971453891, 970010438, 968533143, 967022135,
  965477542, 963899491, 962288241, 960644046, 958967160, 957257834, 955516318, 953742860, 951937705, 950101097,
  948233278, 946334488, 944404965, 942444946, 940454666, 938434356, 936384249, 934304573, 932195555, 930057422,
  927890398, 925694704, 923470561, 921218189, 918937803, 916629621, 914293854, 911930717, 909540418, 907123168,
  904679173, 902208640, 899711772, 897188771, 894639840, 892065177, 889464981, 886839447, 884188771, 881513145,
  878812763, 876087815, 873338488, 870564972, 867767451, 864946111, 862101136, 859232705, 856341001, 853426202,
  850488486, 847528028, 844545005, 841539589, 838511954, 835462268, 832390704, 829297428, 826182607, 823046408,
  819888995, 816710531, 813511178, 810291096, 807050446, 803789385, 800508070, 797206657, 793885301, 790544156,
  787183372, 783803102, 780403496, 776984701, 773546866, 770090137, 766614660, 763120578, 759608035, 756077173,
  752528133, 748961054, 745376075, 741773335, 738152969, 734515113, 730859903, 727187470, 723497948, 719791468,
  716068161, 712328156, 708571581, 704798565, 701009233, 697203710, 693382123, 689544593, 685691244, 681822198,
  677937574, 674037494, 670122075, 666191437, 662245695, 658284966, 654309366, 650319008, 646314007, 642294475,
  638260523, 634212263, 630149805, 626073258, 621982730, 617878328, 613760161, 609628333, 605482949, 601324114,
  597151932, 592966504, 588767933, 584556321, 580331766, 576094369, 571844229, 567581444, 563306110, 559018325,
  554718185, 550418045, 546117905, 541817765, 537517625, 533217484, 528917343, 524617202, 520317061, 516016920,
  511716779, 507416638, 503116497, 498816356, 494516215, 490216074, 485915933, 481615792, 477315651, 473015510,
  468715369, 464415228, 460115087, 455814946, 451514805, 447214664, 442914523, 438614382, 434314241, 430014100,
  425713959, 421413818, 417113677, 412813536, 408513395, 404213254, 399913113, 395612972, 391312831, 387012690,
  382712549, 378412408, 374112267, 369812126, 365511985, 361211844, 356911703, 352611562, 348311421, 344011280,
  339711139, 335410998, 331110857, 326810716, 322510575, 318210434, 313910293, 309610152, 305310011, 301009870,
  296709729, 292409588, 288109447, 283809306, 279509165, 275209024, 270908883, 266608742, 262308601, 258008460,
  253708319, 249408178, 245108037, 240807896, 236507755, 232207614, 227907473, 223607332, 219307191, 215007050,
  210706909, 206406768, 202106627, 197806486, 193506345, 189206204, 184906063, 180605922, 176305781, 172005640,
  167705499, 163405358, 159105217, 154805076, 150504935, 146204794, 141904653, 137604512, 133304371, 129004230,
  124704089, 120403948, 116103807, 111803666, 107503525, 103203384, 98903243, 94603102, 90302961, 86002820,
  81702679, 77402538, 73102397, 68802256, 64502115, 60201974, 55901833, 51601692, 47301551, 43001410,
  38701269, 34401128, 30100987, 25800846, 21500705, 17200564, 12900423, 8600282, 4300141, 0]

private def u130 : List Nat :=
[0, 187455189, 374191049, 560207568, 745504733, 930082529, 1113940939, 1297079946, 1479499531, 1661199675,
  1842180358, 2022441558, 2201983254, 2380805425, 2558908048, 2736291100, 2912954560, 3088898405, 3264122612, 3438627159,
  3612412024, 3785477186, 3957822624, 4129448317, 4300354245, 4470540389, 4640006730, 4808753250, 4976779933, 5144086762,
  5310673722, 5476540800, 5641687982, 5806115256, 5969822612, 6132810040, 6295077532, 6456625081, 6617452681, 6777560328,
  6936948019, 7095615753, 7253563528, 7410791346, 7567299209, 7723087122, 7878155090, 8032503120, 8186131221, 8339039403,
  8491227677, 8642696057, 8793444558, 8943473196, 9092781988, 9241370953, 9389240112, 9536389487, 9682819101, 9828528979,
  9973519146, 10117789630, 10261340458, 10404171661, 10546283268, 10687675312, 10828347825, 10968300840, 11107534392, 11246048517,
  11383843250, 11520918628, 11657274689, 11792911471, 11927829012, 12062027352, 12195506530, 12328266585, 12460307557, 12591629487,
  12722232414, 12852116378, 12981281418, 13109727574, 13237454885, 13364463389, 13490753124, 13616324127, 13741176435, 13865310082,
  13988725103, 14111421531, 14233399398, 14354658732, 14475199562, 14595021915, 14714125816, 14832511287, 14950178348, 15067127017,
  15183357309, 15298869236, 15413662807, 15527738028, 15641094902, 15753733427, 15865653599, 15976855409, 16087338844, 16197103886,
  16306150512, 16414478694, 16522088399, 16628979589, 16735152218, 16840606236, 16945341585, 17049358200, 17152656009, 17255234932,
  17357094880, 17458235757, 17558657456, 17658359861, 17757342846, 17855606274, 17953149996, 18049973851, 18146077663, 18241461245,
  18336124392, 18430066884, 18523288482, 18615788967, 18707568136, 18798625805, 18888961805, 18978575984, 19067468205, 19155638352,
  19243086320, 19329812018, 19415815370, 19501096314, 19585654801, 19669490796, 19752604277, 19834995234, 19916663669, 19997609595,
  20077833038, 20157334033, 20236112628, 20314168879, 20391502852, 20468114623, 20544004278, 20619171910, 20693617621, 20767341521,
  20840343727, 20912624364, 20984183564, 21055021466, 21125138214, 21194533958, 21263208854, 21331163064, 21398396752, 21464910090,
  21530703251, 21595776413, 21660129758, 21723763475, 21786677767, 21848872837, 21910348889, 21971106129, 22031144763, 22090464997,
  22149067038, 22206951090, 22264117363, 22320566065, 22376297402, 22431311577, 22485608791, 22539189242, 22592053125, 22644200631,
  22695631947, 22746347256, 22796346736, 22845630561, 22894198899, 22942051912, 22989189756, 23035612582, 23081320535, 23126313754,
  23170592370, 23214156506, 23257006275, 23299141781, 23340563120, 23381270377, 23421263625, 23460542928, 23499108337, 23536959893,
  23574097622, 23610521540, 23646231646, 23681227929, 23715510364, 23749078907, 23781933501, 23814074072, 23845500527, 23876212759,
  23906210639, 23935494023, 23964062744, 23991916616, 24019055433, 24045478965, 24071186960, 24096179143, 24120455214, 24144014847,
  24166857690, 24188983364, 24210391460, 24231081540, 24251053137, 24270305750, 24288838846, 24306651855, 24323744171, 24340115149,
  24355764104, 24370690310, 24384892996, 24398371344, 24411124489, 24423151514, 24434451449, 24445023264, 24454865871, 24463978116,
  24472358776, 24480006555, 24486920079, 24493097889, 24498538433, 24503240060, 24507201010, 24510419400, 24512893214, 24514620282,
  24515598260, 24515824594, 24515301406, 24514030864, 24512015016, 24509255749, 24505754995, 24501514650, 24496537293, 24490824143,
  24484377025, 24477197729, 24469288008, 24460649575, 24451284109, 24441193249, 24430378598, 24418841676, 24406584010, 24393607091,
  24379912372, 24365501267, 24350375153, 24334535320, 24317983070, 24300719665, 24282746330, 24264064250, 24244674522, 24224578254,
  24203776515, 24182270335, 24160060704, 24137148573, 24113534852, 24089220412, 24064206030, 24038492495, 24012080555, 23984970918,
  23957164250, 23928661175, 23899462950, 23869571348, 23838986733, 23807709541, 23775740049, 23743078489, 23709725166, 23675680221,
  23640943749, 23605516530, 23569398560, 23532589787, 23495090111, 23456899384, 23418017408, 23378443935, 23338178799, 23297221649,
  23255572081, 23213229640, 23170193953, 23126464454, 23082040522, 23036921621, 22991107014, 22944596347, 22897388908, 22849483774,
  22800879960, 22751576416, 22701572028, 22650865775, 22599456407, 22547342605, 22494522978, 22440996063, 22386760494, 22331814654,
  22276156849, 22219785302, 22162698419, 22104894392, 22046370925, 21987126052, 21927157618, 21866463199, 21805040588, 21742887134,
  21680000477, 21616377704, 21552016086, 21486912696, 21421064467, 21354468235, 21287120672, 21219018281, 21150157446, 21080534396,
  21010145203, 20938985784, 20867051841, 20794339075, 20720842799, 20646558114, 20571479902, 20495602808, 20418921225, 20341429284,
  20263120825, 20183989386, 20104028176, 20023230137, 19941587713, 19859092929, 19775737358, 19691512071, 19606407587, 19520413818,
  19433519996, 19345714623, 19256985281, 19167318563, 19076699919, 18985113453, 18892541678, 18798965153, 18704362033, 18608707409,
  18511971583, 18414760109, 18317080909, 18218920604, 18120260210, 18021107668, 17921460097, 17821408193, 17720777655, 17619648770,
  17518018525, 17415883868, 17313241703, 17210088893, 17106422255, 17002238564, 16897528644, 16792295083, 16686534512, 16580243515,
  16473418624, 16366056320, 16258146840, 16149692757, 16040690389, 15931136012, 15821025816, 15710349480, 15599109563, 15487302101,
  15374923038, 15261968267, 15148433611, 15034314828, 14919607601, 14804300616, 14688396347, 14571890255, 14454777721, 14337054045,
  14218714446, 14099841830, 13980504575, 13860521343, 13739901746, 13618625505, 13496687119, 13374096376, 13250832188, 13126888762,
  13002355214, 12877130352, 12751207994, 12624581866, 12497245529, 12369192428, 12240415885, 12110926199, 11980699206, 11849727785,
  11718004620, 11585540266, 11452309042, 11318303159, 11183533325, 11047972602, 10911670183, 10774579208, 10636671423, 10497937822,
  10358369127, 10217955842, 10076709077, 9934597921, 9791612092, 9647741050, 9502973914, 9357321996, 9210751282, 9063249915,
  8914805707, 8765440400, 8615124844, 8463793656, 8311487384, 8158179556, 8003833057, 7848473746, 7692041463, 7534571632,
  7375989858, 7216317341, 7055525291, 6893592884, 6730504210, 6566234996, 6400759765, 6234059619, 6066110924, 5896889181,
  5726370665, 5554523065, 5381342345, 5206773174, 5030783723, 4853340434, 4674407572, 4493946944, 4311918769, 4128279492,
  3942983688, 3755982018, 3567233036, 3376664878, 3184215746, 2989818611, 2793399951, 2594879077, 2394167563, 2191166849,
  1985771374, 1777850043, 1567261891, 1353844816, 1137409232, 917732618, 694543314, 467509541, 236210834, 0]

private def c169_out : List Nat :=
[0, 170930376, 341217311, 510860511, 679859683, 848214536, 1015924778, 1182990120, 1349410273, 1515184948,
  1680313858, 1844796715, 2008633233, 2171823126, 2334366108, 2496261893, 2657510196, 2818110731, 2978063213, 3137367357,
  3296022877, 3454029486, 3611386898, 3768094826, 3924152982, 4079561078, 4234318824, 4388425929, 4541882101, 4694687047,
  4846840472, 4998342080, 5149191572, 5299388648, 5448933006, 5597824340, 5746062343, 5893646705, 6040577112, 6186853247,
  6332474791, 6477441420, 6621752805, 6765408615, 6908408513, 7050752157, 7192439200, 7333469288, 7473842063, 7613557159,
  7752614204, 7891012816, 8028752607, 8165833178, 8302254122, 8438015041, 8573115550, 8707555274, 8841333848, 8974450918,
  9106906139, 9238699181, 9369829718, 9500297436, 9630102029, 9759243200, 9887720662, 10015534137, 10142683354, 10269168051,
  10394987975, 10520142880, 10644632527, 10768456686, 10891615133, 11014107652, 11135934033, 11257094074, 11377587578, 11497414356,
  11616574224, 11735067003, 11852892521, 11970050612, 12086541113, 12202363869, 12317518727, 12432005541, 12545824169, 12658974473,
  12771456318, 12883269575, 12994414116, 13104889819, 13214696565, 13323834240, 13432302738, 13540101957, 13647231797, 13753692158,
  13859482943, 13964604057, 14069055404, 14172836891, 14275948427, 14378389923, 14480161289, 14581262436, 14681693273, 14781453709,
  14880543654, 14978963015, 15076711699, 15173789612, 15270196657, 15365932736, 15460997750, 15555391596, 15649114171, 15742165366,
  15834545074, 15926253182, 16017289576, 16107654137, 16197346741, 16286367261, 16374715564, 16462391513, 16549394965, 16635725771,
  16721383777, 16806368822, 16890680740, 16974319357, 17057284491, 17139575954, 17221193551, 17302137077, 17382406319, 17462001055,
  17540921052, 17619166069, 17696735854, 17773630145, 17849848667, 17925391135, 18000257251, 18074446704, 18147959171, 18220794314,
  18292951782, 18364431207, 18435232207, 18505354383, 18574797319, 18643560582, 18711643720, 18779046262, 18845767717, 18911807572,
  18977165292, 19041840320, 19105832073, 19169139943, 19231763294, 19293701464, 19354953760, 19415519458, 19475397801, 19534587996,
  19593089213, 19650900583, 19708021193, 19764450087, 19820186259, 19875228651, 19929576149, 19983227577, 20036181692, 20088437176,
  20139992629, 20190846556, 20240997355, 20290443297, 20339186247, 20387228415, 20434572157, 20481219257, 20527171479, 20572430539,
  20616998158, 20660876036, 20704065851, 20746569261, 20788387875, 20829523309, 20869977157, 20909750991, 20948846363, 20987264777,
  21025007688, 21062076586, 21098472992, 21134198297, 21169253844, 21203641064, 21237361341, 21270416064, 21302806744, 21334534670,
  21365601081, 21396007224, 21425754382, 21454843759, 21483276537, 21511053876, 21538176916, 21564646774, 21590464575, 21615631424,
  21640148372, 21664016449, 21687236694, 21709810123, 21731737795, 21753020681, 21773659636, 21793655556, 21813009315, 21831722318,
  21849794930, 21867227990, 21884022313, 21900178692, 21915697897, 21930580674, 21944827746, 21958439814, 21971417518, 21983761512,
  21995472425, 22006550862, 22016997404, 22026812607, 22035996968, 22044550994, 22052475168, 22059769948, 22066435768, 22072472997,
  22077882016, 22082663183, 22086816827, 22090343253, 22093242738, 22095515533, 22097161861, 22098181878, 22098575753, 22098343627,
  22097485613, 22096001795, 22093892229, 22091157461, 22087798438, 22083815029, 22079207160, 22073974637, 22068117236, 22061634791,
  22054527012, 22046793578, 22038434695, 22029449970, 22019838977, 22009601253, 21998736301, 21987243588, 21975122544, 21962372664,
  21948993302, 21934983775, 21920343360, 21905071400, 21889167091, 21872629587, 21855458110, 21837651728, 21819209806, 21800131433,
  21780415539, 21760061005, 21739066664, 21717431300, 21695153771, 21672232756, 21648666884, 21624454727, 21599594802, 21574085703,
  21547925829, 21521113519, 21493647049, 21465524835, 21436745129, 21407305806, 21377204994, 21346440675, 21315010624, 21282912780,
  21250144741, 21216704326, 21182588928, 21147796080, 21112323160, 21076167438, 21039326104, 21001796223, 20963574726, 20924658449,
  20885044107, 20844728290, 20803707467, 20761977937, 20719535996, 20676377634, 20632498676, 20587894774, 20542561392, 20496493796,
  20449687043, 20402135962, 20353835142, 20304778913, 20254961391, 20204376301, 20153017040, 20100876645, 20047947758, 19994222585,
  19939692855, 19884349761, 19828183919, 19771185223, 19713342790, 19654644837, 19595078523, 19534629757, 19473282912, 19411020469,
  19347822483, 19283664915, 19219117806, 19154240995, 19089061728, 19023485583, 18957510758, 18891131165, 18824349228, 18757163088,
  18689570864, 18621570657, 18553156158, 18484329819, 18415089680, 18345433758, 18275360052, 18204862017, 18133933022, 18062580111,
  17990810410, 17918603307, 17845951945, 17772872870, 17699359191, 17625413446, 17551057326, 17476255055, 17400999489, 17325293120,
  17249143375, 17172538049, 17095474712, 17017950896, 16939964123, 16861511873, 16782596700, 16703216056, 16623362187, 16543032437,
  16462229394, 16380950369, 16299203283, 16216974753, 16134245793, 16051024341, 15967307514, 15883186004, 15798485508, 15713286310,
  15627585394, 15541379704, 15454666143, 15367441569, 15279702797, 15191446598, 15102663793, 15013356967, 14923522747, 14833157714,
  14742258396, 14650821270, 14558836571, 14466306867, 14373228473, 14279597660, 14185410616, 14090657014, 13995339410, 13899453836,
  13802996231, 13705962483, 13608348412, 13510149771, 13411362239, 13311974496, 13211989012, 13111401243, 13010206565, 12908400273,
  12805977580, 12703021387, 12599600067, 12495532275, 12390827619, 12285465813, 12179441351, 12072764014, 11965412708, 11857381633,
  11748759899, 11639446307, 11529434669, 11418718702, 11307291961, 11195147883, 11082279782, 10968697949, 10854378212, 10739313442,
  10623496314, 10506937374, 10389610933, 10271509191, 10152642846, 10032984951, 9912584689, 9791395189, 9669388186, 9546554662,
  9422885328, 9298370676, 9173021803, 9046807784, 8919718325, 8791742872, 8662870529, 8533112593, 8402435034, 8270825980,
  8138273226, 8004798496, 7870372621, 7734930200, 7598511761, 7461090811, 7322630213, 7183155804, 7042607399, 6901020398,
  6758320380, 6614528517, 6469615990, 6323561944, 6176350438, 6027957164, 5878356609, 5727529837, 5575453173, 5422102074,
  5267452770, 5111472900, 4954158375, 4795453807, 4635327306, 4473745248, 4310671827, 4146068771, 3979896215, 3812110511,
  3642666131, 3471513623, 3298611416, 3123887505, 2947279933, 2768721494, 2588138460, 2405449907, 2220567133, 2033391251,
  1843816310, 1651710739, 1456932975, 1259320148, 1058681650, 854793527, 647381971, 436111621, 220554849, 0]

private def c170_out : List Nat :=
[0, 157295426, 313989471, 470082020, 625572952, 780462141, 934749453, 1088434747, 1241517877, 1393998688,
  1545877017, 1697152692, 1847825532, 1997895365, 2147362030, 2296225375, 2444485262, 2592141562, 2739194153, 2885642922,
  3031487765, 3176728585, 3321365293, 3465397810, 3608826061, 3751649982, 3893869514, 4035484606, 4176495214, 4316901301,
  4456702836, 4595899794, 4734492159, 4872479919, 5009863068, 5146641607, 5282815542, 5418384885, 5553349655, 5687709877,
  5821465579, 5954616795, 6087163564, 6219105931, 6350443943, 6481177654, 6611307120, 6740832403, 6869753568, 6998070685,
  7125783827, 7252893070, 7379398495, 7505300186, 7630598230, 7755292718, 7879383743, 8002871402, 8125755792, 8248037018,
  8369715184, 8490790397, 8611262765, 8731132398, 8850399409, 8969063913, 9087126026, 9204585866, 9321443552, 9437699204,
  9553352944, 9668404894, 9782855178, 9896703920, 10009951244, 10122597276, 10234642141, 10346085965, 10456928874, 10567170993,
  10676812447, 10785853362, 10894293862, 11002134070, 11109374110, 11216014104, 11322054173, 11427494437, 11532335014, 11636576021,
  11740217573, 11843259783, 11945702764, 12047546628, 12148791490, 12249437464, 12349484659, 12448933183, 12547783139, 12646034628,
  12743687745, 12840742584, 12937199236, 13033057789, 13128318326, 13222980925, 13317045659, 13410512597, 13503381803, 13595653335,
  13687327246, 13778403583, 13868882388, 13958763696, 14048047538, 14136733936, 14224822907, 14312314462, 14399208606, 14485505337,
  14571204645, 14656306514, 14740810918, 14824717824, 14908027191, 14990738968, 15072853097, 15154369510, 15235288128, 15315608865,
  15395331623, 15474456295, 15552982763, 15630910899, 15708240565, 15784971609, 15861103868, 15936637167, 16011571319, 16085906123,
  16159641365, 16232776818, 16305312239, 16377247373, 16448581949, 16519315679, 16589448262, 16658979378, 16727908690, 16796235845,
  16863960470, 16931082174, 16997600546, 17063515155, 17128825551, 17193531259, 17257631785, 17321126608, 17384015185, 17446296945,
  17507971293, 17569037605, 17629495227, 17689343476, 17748581638, 17807208963, 17865224669, 17922627934, 17979417898, 18035593659,
  18091154272, 18146098744, 18200426033, 18254135041, 18307224614, 18359693534, 18411540513, 18462764189, 18513363115, 18563335749,
  18612680440, 18661395405, 18709482068, 18756941833, 18803776448, 18849987812, 18895577256, 18940546093, 18984895593, 19028627032,
  19071741668, 19114240741, 19156125472, 19197397038, 19238056623, 19278105393, 19317544494, 19356375056, 19394598162, 19432214851,
  19469226196, 19505633306, 19541437163, 19576638701, 19611238948, 19645238885, 19678639501, 19711441907, 19743646998, 19775255621,
  19806268633, 19836686930, 19866511330, 19895742632, 19924381616, 19952429044, 19979885657, 20006752207, 20033029427, 20058718000,
  20083818590, 20108331871, 20132258498, 20155599169, 20178354498, 20200524985, 20222111173, 20243113585, 20263533275, 20283370264,
  20302625047, 20321298097, 20339389867, 20356900789, 20373831273, 20390181709, 20405952466, 20421143856, 20435756204, 20449789814,
  20463244968, 20476121926, 20488420925, 20500142144, 20511285776, 20521851991, 20531840936, 20541252735, 20550087450, 20558345158,
  20566025912, 20573129741, 20579656650, 20585606619, 20590979602, 20595775530, 20599994267, 20603635691, 20606699656, 20609185989,
  20611094489, 20612424930, 20613177574, 20613353083, 20612951050, 20611971126, 20610412845, 20608275710, 20605559287, 20602263018,
  20598386316, 20593929120, 20588890775, 20583270594, 20577067856, 20570281807, 20562911659, 20554956588, 20546415837, 20537288510,
  20527573676, 20517270364, 20506377673, 20494894554, 20482819921, 20470152755, 20456891885, 20443036437, 20428585266, 20413537067,
  20397890491, 20381644140, 20364796571, 20347346412, 20329292120, 20310632098, 20291364698, 20271488216, 20251001027, 20229901313,
  20208187197, 20185856743, 20162908153, 20139339468, 20115148356, 20090332737, 20064890387, 20038818877, 20012115945, 19984778988,
  19956805625, 19928193053, 19898938610, 19869039479, 19838492737, 19807295385, 19775444299, 19742936223, 19709767808, 19675935587,
  19641435967, 19606265238, 19570419521, 19533894935, 19496687297, 19458792260, 19420205306, 19380921733, 19340936640, 19300244921,
  19258841244, 19216720040, 19173875482, 19130301533, 19085991767, 19040939433, 18995137422, 18948578235, 18901253941, 18853156133,
  18804275872, 18754603649, 18704129237, 18652841635, 18600728950, 18547778238, 18493975312, 18439304460, 18383748088, 18327286191,
  18269894695, 18212115398, 18153946560, 18095448020, 18036647023, 17977449149, 17917852595, 17857851272, 17797447606, 17736639737,
  17675425784, 17613803848, 17551767620, 17489319552, 17426457684, 17363180033, 17299484598, 17235364834, 17170814110, 17105839470,
  17040448040, 16974619208, 16908346116, 16841645312, 16774509903, 16706942429, 16638964580, 16570540580, 16501663285, 16432335187,
  16362563713, 16292336658, 16221651592, 16150506046, 16078897544, 16006823565, 15934286663, 15861284290, 15787808692, 15713857213,
  15639432441, 15564531687, 15489162872, 15413312613, 15336961924, 15260118743, 15182780187, 15105036948, 15026714723, 14947893796,
  14868571151, 14788743732, 14708408442, 14627562139, 14546201638, 14464323710, 14381919176, 14298990620, 14215534671, 14131547909,
  14047026862, 13961968007, 13876361579, 13790210146, 13703510023, 13616257481, 13528448708, 13440073377, 13351134044, 13261626741,
  13171547407, 13080891930, 12989656130, 12897835760, 12805426499, 12712417027, 12618809813, 12524600314, 12429783907, 12334355886,
  12238311464, 12141733542, 12044690493, 11947000972, 11848674587, 11749691052, 11650044861, 11549745795, 11448772760, 11347119956,
  11244876493, 11141941172, 11038307805, 10933970109, 10828921639, 10723155832, 10616666002, 10509462440, 10401520974, 10292834475,
  10183395618, 10073214949, 9962266779, 9850543308, 9738055234, 9624775610, 9510753619, 9395942390, 9280313658, 9163858405,
  9046567342, 8928430961, 8809460359, 8689624611, 8568913423, 8447316241, 8324822169, 8201442504, 8077143216, 7951912433,
  7825737950, 7698641491, 7570593887, 7441529737, 7311489569, 7180446890, 7048364563, 6915268425, 6781098291, 6645889561,
  6509567813, 6372154221, 6233619965, 6093944190, 5953110955, 5811095952, 5667873668, 5523425167, 5377726774, 5230753946,
  5082482913, 4932881314, 4781945060, 4629618763, 4475870533, 4320666746, 4163971596, 4005746811, 3845952526, 3684545093,
  3521478984, 3356704747, 3190180810, 3021835170, 2851605869, 2679425701, 2505220938, 2328910656, 2150406152, 1969608541,
  1786411871, 1600684571, 1412285078, 1221050522, 1026790295, 829280443, 628247158, 423355079, 214176578, 0]

private def c171_out : List Nat :=
[0, 156222709, 311848609, 466877583, 621309508, 775144255, 928381687, 1081021659, 1233064019, 1384508605,
  1535355247, 1685603783, 1835254060, 1984305937, 2132759284, 2280613979, 2427869909, 2574526969, 2720585061, 2866044096,
  3010903992, 3155164675, 3298826078, 3441888140, 3584350808, 3726214037, 3867477787, 4008142025, 4148206725, 4287671866,
  4426537434, 4564803421, 4702469824, 4839536646, 4976003896, 5111871588, 5247139743, 5381808387, 5515877550, 5649347267,
  5782217578, 5914488528, 6046160165, 6177232542, 6307705716, 6437579748, 6566854703, 6695530650, 6823607661, 6951085811,
  7077965180, 7204245849, 7329927904, 7455011434, 7579496530, 7703383286, 7826671798, 7949362167, 8071454495, 8192948884,
  8313845440, 8434144270, 8553845484, 8672949192, 8791455506, 8909364540, 9026676410, 9143391231, 9259509120, 9375030195,
  9489954575, 9604282379, 9718013727, 9831148739, 9943687535, 10055630235, 10166976960, 10277727829, 10387882962, 10497442479,
  10606406497, 10714775135, 10822548510, 10929726737, 11036309932, 11142298207, 11247691675, 11352490446, 11456694628, 11560304329,
  11663319653, 11765740706, 11867567596, 11968800430, 12069439310, 12169484337, 12268935606, 12367793210, 12466057239, 12563727778,
  12660804911, 12757288718, 12853179275, 12948476653, 13043180917, 13137292128, 13230810343, 13323735612, 13416067980, 13507807487,
  13598954167, 13689508048, 13779469153, 13868837496, 13957613087, 14045795929, 14133386019, 14220383347, 14306787897, 14392599644,
  14477818555, 14562444589, 14646477698, 14729917824, 14812764900, 14895018851, 14976679592, 15057747028, 15138221055, 15218101558,
  15297388412, 15376081482, 15454180623, 15531685676, 15608596471, 15684912826, 15760634547, 15835761427, 15910293245, 15984229768,
  16057570748, 16130315922, 16202465012, 16274017726, 16344973756, 16415332776, 16485094445, 16554258402, 16622824271, 16690791654,
  16758160137, 16824929283, 16891098636, 16956667719, 17021636032, 17086003051, 17149768228, 17212930990, 17275490737, 17337446842,
  17398798649, 17459545473, 17519686596, 17579221267, 17638148701, 17696468076, 17754178531, 17811279164, 17867769030, 17923647136,
  17978912440, 18033563846, 18087600202, 18141020293, 18193822835, 18246006469, 18297569753, 18348511151, 18398829020, 18448521585,
  18497590246, 18546036383, 18593861359, 18641066878, 18687654795, 18733626400, 18778982965, 18823725720, 18867855902, 18911374730,
  18954283404, 18996583106, 19038274974, 19079360155, 19119839777, 19159714950, 19198986765, 19237656269, 19275724464, 19313192388,
  19350061113, 19386331586, 19422004707, 19457081469, 19491562817, 19525449707, 19558743215, 19591444202, 19623553482, 19655071879,
  19686000256, 19716339399, 19746090075, 19775253033, 19803829003, 19831818695, 19859222830, 19886042111, 19912277191, 19937928703,
  19962997291, 19987483582, 20011388243, 20034711860, 20057454905, 20079617892, 20101201317, 20122206203, 20142632547, 20162480816,
  20181751456, 20200444894, 20218561534, 20236101762, 20253065941, 20269454415, 20285267470, 20300505407, 20315168505, 20329257022,
  20342771193, 20355711232, 20368077294, 20379869548, 20391088142, 20401733199, 20411804821, 20421303048, 20430227935, 20438579514,
  20446357792, 20453562752, 20460194353, 20466252530, 20471737192, 20476648184, 20480985364, 20484748566, 20487937597, 20490552239,
  20492592245, 20494057857, 20494949713, 20495267388, 20495010515, 20494178612, 20492771166, 20490787724, 20488227714, 20485090532,
  20481376100, 20477083747, 20472212770, 20466762435, 20460731973, 20454120582, 20446927424, 20439151729, 20430792587, 20421849054,
  20412320147, 20402204951, 20391502407, 20380211416, 20368330947, 20355859819, 20342797145, 20329141768, 20314892374, 20300047603,
  20284606049, 20268566259, 20251926853, 20234686278, 20216842930, 20198395152, 20179341235, 20159679544, 20139408255, 20118525487,
  20097029296, 20074917878, 20052189268, 20028841131, 20004871382, 19980277794, 19955057935, 19929209539, 19902730001, 19875616938,
  19847867546, 19819479161, 19790448966, 19760774040, 19730451383, 19699477873, 19667850256, 19635565186, 19602619198, 19569008705,
  19534730001, 19499779212, 19464152464, 19427845580, 19390854223, 19353173884, 19314799870, 19275727292, 19235951058, 19195465849,
  19154266110, 19112346032, 19069699595, 19026320393, 18982201696, 18937336419, 18891717089, 18845335803, 18798184185, 18750253330,
  18701533765, 18652015303, 18601686990, 18550536982, 18498552390, 18445719092, 18392021445, 18337441939, 18281960663, 18225553663,
  18168760593, 18111579722, 18054009310, 17996109196, 17937906626, 17879307179, 17820309052, 17760906156, 17701100916, 17640891473,
  17580275947, 17519252437, 17457814636, 17395964995, 17333701553, 17271022329, 17207925321, 17144403983, 17080451686, 17016075472,
  16951282468, 16886052063, 16820377398, 16754275020, 16687738038, 16620768991, 16553389569, 16485563995, 16417285126, 16348555454,
  16279382406, 16209753777, 16139667138, 16069120019, 15998109943, 15926634390, 15854695915, 15782291969, 15709414798, 15636061746,
  15562235400, 15487933073, 15413162684, 15337910852, 15262158589, 15185913835, 15109173705, 15032028893, 14954305095, 14876082594,
  14797358376, 14718129384, 14638392520, 14558144644, 14477382570, 14396103068, 14314296961, 14231966832, 14149109310, 14065720974,
  13981798354, 13897337926, 13812329925, 13726776919, 13640675223, 13554021108, 13466810761, 13379033857, 13290692951, 13201784074,
  13112303167, 13022246117, 12931608744, 12840386800, 12748575965, 12656164920, 12563156133, 12469545061, 12375327080, 12280497485,
  12185051489, 12089071994, 11992627371, 11895536277, 11797808318, 11699423210, 11600375446, 11500674807, 11400300199, 11299245822,
  11197600786, 11095263891, 10992228951, 10888489681, 10784039637, 10678872256, 10572980853, 10466375717, 10359032678, 10250944606,
  10142104176, 10032521933, 9922172189, 9811047144, 9699157497, 9586476300, 9473052735, 9358839933, 9243809627, 9127952801,
  9011260165, 8893722210, 8775350034, 8656112713, 8535999952, 8415001196, 8293105551, 8170324313, 8046623452, 7921991096,
  7796415040, 7669917007, 7542467830, 7414002107, 7284560366, 7154116113, 7022632212, 6890134500, 6756562793, 6621952490,
  6486229169, 6349414004, 6211478174, 6072400826, 5932166018, 5790749442, 5648125584, 5504275510, 5359175544, 5212801143,
  5065128536, 4916125364, 4765787537, 4614059667, 4460909864, 4306304504, 4150207781, 3992581423, 3833385565, 3672576559,
  3510108877, 3345933067, 3180007557, 3012260343, 2842629469, 2671047727, 2497441391, 2321729535, 2143823458, 1963624274,
  1781026031, 1595897157, 1408096091, 1217459962, 1023798162, 826886737, 626451878, 422158226, 213578151, 0]

private def c172_m0 : List Nat :=
[0, 154960864, 309329413, 463105517, 616289038, 768879830, 920877737, 1072282611, 1223094315, 1373312718,
  1522937699, 1671969147, 1820406961, 1968251050, 2115501329, 2262157721, 2408220156, 2553688571, 2698562911, 2842843127,
  2986529178, 3129621028, 3272118648, 3414022016, 3555331116, 3696045937, 3836166475, 3975692731, 4114624713, 4252962432,
  4390705906, 4527855158, 4664410216, 4800371112, 4935737886, 5070510581, 5204689245, 5338273930, 5471264692, 5603661591,
  5735464692, 5866674064, 5997289777, 6127311908, 6256740535, 6385575740, 6513817608, 6641466228, 6768521692, 6894984093,
  7020853529, 7146130100, 7270813908, 7394905057, 7518403653, 7641309808, 7763623632, 7885345237, 8006474738, 8127012251,
  8246957893, 8366311783, 8485074040, 8603244786, 8720824143, 8837812233, 8954209180, 9070015107, 9185230140, 9299854403,
  9413888021, 9527331119, 9640183822, 9752446255, 9864118542, 9975200807, 10085693174, 10195595765, 10304908702, 10413632106,
  10521766096, 10629310791, 10736266308, 10842632763, 10948410269, 11053598938, 11158198881, 11262210205, 11365633016, 11468467421,
  11570713530, 11672371448, 11773441279, 11873923123, 11973817075, 12073123229, 12171841673, 12269972492, 12367515770, 12464471585,
  12560840012, 12656621121, 12751814977, 12846421638, 12940441159, 13033873590, 13126718974, 13218977348, 13310648745, 13401733190,
  13492230703, 13582141298, 13671464981, 13760201752, 13848351606, 13935914531, 14022890507, 14109279507, 14195081495, 14280296427,
  14364924251, 14448964906, 14532418323, 14615284423, 14697563117, 14779254308, 14860357888, 14940873739, 15020801732, 15100141729,
  15178893581, 15257057125, 15334632189, 15411618587, 15488016121, 15563824581, 15639043743, 15713673369, 15787713208, 15861162994,
  15934022447, 16006291270, 16077969152, 16149055764, 16219550761, 16289453781, 16358764442, 16427482346, 16495607074, 16563138187,
  16630075227, 16696417714, 16762165145, 16827316995, 16891872713, 16955831724, 17019193427, 17081957193, 17144122365, 17205688256,
  17266654147, 17327019288, 17386782892, 17445944138, 17504502164, 17562456069, 17619804908, 17676547691, 17732683377, 17788210873,
  17843129029, 17897436632, 17951132404, 18004214990, 18056682953, 18108534764, 18159768787, 18210383257, 18260379542, 18309758990,
  18358522934, 18406672687, 18454209903, 18501136385, 18547453376, 18593162102, 18638263746, 18682759499, 18726650533, 18769938002,
  18812623044, 18854706753, 18896190231, 18937074561, 18977360809, 19017050024, 19056143210, 19094641326, 19132545368, 19169856366,
  19206575225, 19242702805, 19278240057, 19313187887, 19347547209, 19381319058, 19414504257, 19447103581, 19479117815, 19510547783,
  19541394233, 19571657895, 19601339480, 19630439680, 19658959170, 19686898634, 19714258738, 19741040099, 19767243316, 19792868997,
  19817917734, 19842390159, 19866286824, 19889608167, 19912354669, 19934526793, 19956125525, 19977150833, 19997603151, 20017482893,
  20036790453, 20055526206, 20073690505, 20091283683, 20108306052, 20124757869, 20140639404, 20155950907, 20170692606, 20184864707,
  20198467395, 20211500797, 20223965055, 20235860287, 20247186590, 20257944038, 20268132644, 20277752436, 20286803419, 20295285574,
  20303198859, 20310543207, 20317318527, 20323524704, 20329161557, 20334228921, 20338726605, 20342654393, 20346012043, 20348799285,
  20351016334, 20352663801, 20353741238, 20354248257, 20354184354, 20353548996, 20352341709, 20350561900, 20348208945, 20345282743,
  20341782604, 20337707806, 20333057596, 20327831187, 20322027758, 20315646454, 20308686485, 20301146926, 20293026815, 20284325153,
  20275041008, 20265173304, 20254720927, 20243682830, 20232057817, 20219844984, 20207043160, 20193651017, 20179667181, 20165090233,
  20149918707, 20134151209, 20117786174, 20100821987, 20083256980, 20065089432, 20046317697, 20026939941, 20006954271, 19986358736,
  19965151521, 19943330652, 19920893787, 19897838833, 19874163555, 19849865514, 19824942438, 19799391716, 19773210959, 19746397358,
  19718948246, 19690860801, 19662132098, 19632759136, 19602738790, 19572067804, 19540742832, 19508760410, 19476116950, 19442808748,
  19408831933, 19374182633, 19338856676, 19302849729, 19266157288, 19228774668, 19190696989, 19151919166, 19112435892, 19072241624,
  19031330566, 18989696712, 18947333673, 18904234736, 18860392838, 18815800528, 18770449927, 18724332687, 18677439933, 18629762226,
  18581289416, 18532010590, 18481913952, 18430986665, 18379214665, 18326582378, 18273072371, 18218664826, 18163335903, 18107622615,
  18051523257, 17995036098, 17938159398, 17880952996, 17823444138, 17765538403, 17707233988, 17648524804, 17589413276, 17529897545,
  17469975731, 17409645933, 17348901844, 17287745915, 17226176185, 17164190673, 17101787377, 17038959751, 16975701166, 16912018664,
  16847919372, 16783382679, 16718401726, 16652993061, 16587149791, 16520874456, 16454188746, 16387056885, 16319471728, 16251435768,
  16182956432, 16114021516, 16044628589, 15974775182, 15904458818, 15833676977, 15762432214, 15690721980, 15618538521, 15545879181,
  15472746547, 15399137932, 15325061255, 15250503135, 15175444584, 15099893542, 15023847124, 14947396024, 14870365938, 14792837149,
  14714806643, 14636271363, 14557228212, 14477674048, 14397605686, 14317019896, 14235907501, 14154271084, 14072107274, 13989412650,
  13906183742, 13822417026, 13738102737, 13653243443, 13567835459, 13481875056, 13395358421, 13308275229, 13220628035, 13132412870,
  13043625675, 12954262337, 12864318676, 12773790444, 12682673321, 12590955988, 12498640913, 12405723553, 12312199284, 12218063401,
  12123311117, 12028025334, 11932274423, 11835877041, 11738842794, 11641151398, 11542797346, 11443790419, 11344109523, 11243748858,
  11142797534, 11041154351, 10938813123, 10835767565, 10732011233, 10627537564, 10522339873, 10416428449, 10309779122, 10202384762,
  10094238044, 9985349514, 9875693482, 9765262149, 9654066214, 9542078729, 9429348876, 9315829786, 9201493192, 9086330078,
  8970331154, 8853486911, 8735808447, 8617264838, 8497845789, 8377540745, 8256338812, 8134251286, 8011244137, 7887305493,
  7762423149, 7636618829, 7509863364, 7382091353, 7253343324, 7123592783, 6992802595, 6860998595, 6728120600, 6594204009,
  6459174400, 6323052947, 6185810829, 6047427193, 5907886097, 5767163233, 5625233087, 5482076725, 5337670471, 5191989782,
  5045010887, 4896701427, 4747057312, 4596023154, 4443567063, 4289655415, 4134252404, 3977319758, 3818817612, 3658702318,
  3496928348, 3333446250, 3168214452, 3001160950, 2832223788, 2661335758, 2488423134, 2313404990, 2136192625, 1956687153,
  1774782622, 1590347460, 1403240106, 1213297689, 1020329601, 824111888, 624370741, 420770801, 212884439, 0]

private def c172_out : List Nat :=
[0, 154960240, 309328167, 463103652, 616286557, 768876736, 920874032, 1072278299, 1223089398, 1373307199,
  1522931581, 1671962432, 1820399653, 1968243151, 2115492842, 2262148649, 2408210502, 2553678338, 2698552102, 2842831746,
  2986517227, 3129608510, 3272105567, 3414008374, 3555316916, 3696031183, 3836151170, 3975676878, 4114608314, 4252945491,
  4390688426, 4527837142, 4664391667, 4800352034, 4935718282, 5070490454, 5204668598, 5338252765, 5471243013, 5603639402,
  5735441996, 5866650863, 5997266075, 6127287708, 6256715840, 6385550553, 6513791933, 6641440068, 6768495049, 6894956971,
  7020825931, 7146102029, 7270785367, 7394876050, 7518374183, 7641279878, 7763593246, 7885314398, 8006443450, 8126980517,
  8246925716, 8366279166, 8485040987, 8603211300, 8720790227, 8837777890, 8954174413, 9069979920, 9185194536, 9299818385,
  9413851592, 9527294283, 9640146582, 9752408614, 9864080504, 9975162375, 10085654351, 10195556554, 10304869107, 10413592130,
  10521725742, 10629270062, 10736225208, 10842591295, 10948368436, 11053556744, 11158156329, 11262167298, 11365589758, 11468423815,
  11570669579, 11672327156, 11773396649, 11873878158, 11973771779, 12073077604, 12171795723, 12269926220, 12367469179, 12464424679,
  12560792794, 12656573594, 12751767144, 12846373503, 12940392725, 13033824860, 13126669951, 13218928036, 13310599147, 13401683309,
  13492180543, 13582090861, 13671414271, 13760150772, 13848300360, 13935863022, 14022838738, 14109227481, 14195029215, 14280243896,
  14364871473, 14448911884, 14532365060, 14615230922, 14697509382, 14779200342, 14860303694, 14940819320, 15020747092, 15100086871,
  15178838507, 15257001839, 15334576694, 15411562887, 15487960219, 15563768480, 15638987446, 15713616879, 15787656529, 15861106129,
  15933965398, 16006234041, 16077911745, 16148998183, 16219493009, 16289395861, 16358706358, 16427424100, 16495548669, 16563079627,
  16630016515, 16696358853, 16762106138, 16827257845, 16891813423, 16955772297, 17019133866, 17081897501, 17144062545, 17205628311,
  17266594080, 17326959102, 17386722591, 17445883724, 17504441641, 17562395440, 17619744176, 17676486858, 17732622446, 17788149847,
  17843067911, 17897375426, 17951071112, 18004153615, 18056621499, 18108473234, 18159707183, 18210321582, 18260317799, 18309697182,
  18358461063, 18406610756, 18454147915, 18501074343, 18547391283, 18593099961, 18638201560, 18682697270, 18726588264, 18769875696,
  18812560704, 18854644382, 18896127831, 18937012135, 18977298360, 19016987554, 19056080722, 19094578823, 19132482852, 19169793840,
  19206512692, 19242640267, 19278177516, 19313125345, 19347484669, 19381256523, 19414441729, 19447041062, 19479055308, 19510485290,
  19541331757, 19571595438, 19601277044, 19630377268, 19658896784, 19686836277, 19714196412, 19740977807, 19767181059, 19792806779,
  19817855556, 19842328024, 19866224734, 19889546124, 19912292676, 19934464852, 19956063638, 19977089002, 19997541378, 20017421180,
  20036728803, 20055464621, 20073628987, 20091222234, 20108244674, 20124696564, 20140578174, 20155889754, 20170631532, 20184803715,
  20198406487, 20211439975, 20223904320, 20235799642, 20247126036, 20257883577, 20268072278, 20277692167, 20286743249, 20295225505,
  20303138893, 20310483346, 20317258773, 20323465059, 20329102023, 20334169500, 20338667299, 20342595204, 20345952972, 20348740334,
  20350957505, 20352605095, 20353682658, 20354189805, 20354126031, 20353490804, 20352283650, 20350503975, 20348151156, 20345225092,
  20341725092, 20337650436, 20333000369, 20327774104, 20321970821, 20315589665, 20308629846, 20301090438, 20292970479, 20284268971,
  20274984982, 20265117436, 20254665218, 20243627282, 20232002431, 20219789762, 20206988104, 20193596128, 20179612461, 20165035683,
  20149864328, 20134097003, 20117732143, 20100768132, 20083203303, 20065035934, 20046264379, 20026886805, 20006901319, 19986305969,
  19965098940, 19943278259, 19920841583, 19897786819, 19874111733, 19849813886, 19824891005, 19799340479, 19773159919, 19746346517,
  19718897605, 19690810362, 19662081862, 19632709104, 19602688963, 19572018184, 19540693420, 19508711207, 19476067958, 19442759968,
  19408783367, 19374134282, 19338808541, 19302801811, 19266109588, 19228727188, 19190649730, 19151872130, 19112389079, 19072195036,
  19031284203, 18989650575, 18947287764, 18904189057, 18860347390, 18815755312, 18770404944, 18724287938, 18677395419, 18629717948,
  18581245376, 18531966789, 18481870390, 18430943343, 18379171585, 18326539541, 18273029778, 18218622478, 18163293801, 18107580759,
  18051481648, 17994994736, 17938118283, 17880912128, 17823403516, 17765498027, 17707193858, 17648484920, 17589373639, 17529858155,
  17469936587, 17409607035, 17348863192, 17287707509, 17226138026, 17164152760, 17101749710, 17038922331, 16975663992, 16911981737,
  16847882692, 16783346245, 16718365538, 16652957119, 16587114095, 16520839006, 16454153542, 16387021927, 16319437017, 16251401303,
  16182922214, 16113987544, 16044594863, 15974741702, 15904425584, 15833643990, 15762399473, 15690689485, 15618506272, 15545847178,
  15472714791, 15399106422, 15325029992, 15250472118, 15175413813, 15099863017, 15023816846, 14947365992, 14870336152, 14792807609,
  14714777349, 14636242315, 14557199410, 14477645492, 14397577376, 14316991832, 14235879683, 14154243512, 14072079948, 13989385570,
  13906156908, 13822390438, 13738076395, 13653217347, 13567809609, 13481849452, 13395333064, 13308250118, 13220603170, 13132388251,
  13043601302, 12954238210, 12864294795, 12773766810, 12682649934, 12590932847, 12498618018, 12405700904, 12312176881, 12218041244,
  12123289207, 12028003670, 11932253006, 11835855870, 11738821869, 11641130719, 11542776913, 11443770232, 11344089582, 11243729163,
  11142778085, 11041135149, 10938794167, 10835748856, 10731992771, 10627519349, 10522321904, 10416410727, 10309761646, 10202367532,
  10094221060, 9985332776, 9875676990, 9765245903, 9654050214, 9542062975, 9429333369, 9315814525, 9201478178, 9086315310,
  8970316632, 8853472636, 8735794419, 8617251056, 8497832253, 8377527456, 8256325769, 8134238489, 8011231586, 7887293188,
  7762411090, 7636607016, 7509851797, 7382080032, 7253332249, 7123581954, 6992792012, 6860988258, 6728110509, 6594194164,
  6459164801, 6323043594, 6185801722, 6047418332, 5907877482, 5767154864, 5625224965, 5482068849, 5337662841, 5191982398,
  5045003750, 4896694536, 4747050667, 4596016755, 4443560910, 4289649508, 4134246743, 3977314343, 3818812443, 3658697395,
  3496923671, 3333441819, 3168210267, 3001157012, 2832220096, 2661332312, 2488419934, 2313402036, 2136189917, 1956684691,
  1774780406, 1590345491, 1403238383, 1213296212, 1020328370, 824110903, 624370003, 420770309, 212884193, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 519 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 389 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 94118400 94848000 1000000 tailC_130_1024 389 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 249340463720 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    249340463720 * 729600 ^ 80 ≤ 3 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 519, (runPrimalTours 519 130 1024 80 (gsInitList180 519)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 519) (b := 130) (epsP := 1024) (s_sub_b := 389) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 94118400) (bp := 94848000) (p := 729600) (q := 1000000)
    (D := 1000000000) (A := 249340463720) (B := 3) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 519 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 350) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 519 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 349) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 519 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 348) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 519 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 347) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 519 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 347) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 519 172 44000 25 c171_out = c172_out := by
  have ha0 : runPrimalTours 519 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 519 172 44000 25 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 519 172 44000 t c171_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 519 172 44000 14 11 c171_out).trans
        ((congrArg (runPrimalTours 519 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 519 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 519 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 154960238 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 519 W14_D_FIN W14_EPS_172 (runCone 519 w14OuterCone c172_out) = 154960238 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 154960238 D24 (1013090 * 1013090) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 519 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 519 519 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 519 519 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 519, (gsSchedUQ24_180 519 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 519 w14OuterStages = (runPrimalTours 519 172 W14_EPS_172 25 (runPrimalTours 519 171 W14_EPS_172 2 (runPrimalTours 519 170 W14_EPS_172 5 (runPrimalTours 519 169 W14_EPS_172 2 (runPrimalTours 519 130 W14_EPS_PRE 80 (gsInitList180 519)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 519 w14OuterStages = (runPrimalTours 519 172 44000 25 (runPrimalTours 519 171 44000 2 (runPrimalTours 519 170 44000 5 (runPrimalTours 519 169 44000 2 (runPrimalTours 519 130 1024 80 (gsInitList180 519)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 519, (runPrimalTours 519 169 44000 2 (runPrimalTours 519 130 1024 80 (gsInitList180 519))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 519, (runPrimalTours 519 170 44000 5 (runPrimalTours 519 169 44000 2 (runPrimalTours 519 130 1024 80 (gsInitList180 519)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 519, (runPrimalTours 519 171 44000 2 (runPrimalTours 519 170 44000 5 (runPrimalTours 519 169 44000 2 (runPrimalTours 519 130 1024 80 (gsInitList180 519))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 519 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 519) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 519) (le_refl 519)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 519) (le_refl 519)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 154960238 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 519 W14_D_FIN W14_EPS_172
            (runCone 519 w14OuterCone (gsSchedUQ24_180 519 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 519 W14_D_FIN W14_EPS_172 (runCone 519 w14OuterCone c172_out) := hmono_n
      _ = 154960238 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((154960238 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1013090 * 1013090 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
