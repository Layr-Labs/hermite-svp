import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 546` Hermite Multiplier (`gamma = 1281720 / 10000 = 128.172000`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x5 -> 171x3 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `162852038` (`gamma_exact = 128.171465 <= 128.172000`).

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
def W14_GAMMA_NUM : Nat := 1281720
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 5 W14_EPS_172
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
[0, 1376608960, 2748166144, 4114671552, 5476125184, 6832527040, 8183877120, 9530175424, 10871421952, 12207616704,
  13538759680, 14864850880, 16185890304, 17501877952, 18812813824, 20118697920, 21419530240, 22715310784, 24006039552, 25291716544,
  26572341760, 27847915200, 29118436864, 30383906752, 31644324864, 32899691200, 34150005760, 35395268544, 36635479552, 37870638784,
  39100746240, 40325801920, 41545805824, 42760757952, 43970658304, 45175506880, 46375303680, 47570048704, 48759741952, 49944383424,
  51123973120, 52298511040, 53467997184, 54632431552, 55791814144, 56946144960, 58095424000, 59239651264, 60378826752, 61512950464,
  62642022400, 63766042560, 64885010944, 65998927552, 67107792384, 68211605440, 69310366720, 70404076224, 71492733952, 72576339904,
  73654894080, 74728396480, 75796847104, 76860245952, 77918593024, 78971888320, 80020131840, 81063323584, 82101463552, 83134551744,
  84162588160, 85185572800, 86203505664, 87216386752, 88224216064, 89226993600, 90224719360, 91217393344, 92205015552, 93187585984,
  94165104640, 95137571520, 96104986624, 97067349952, 98024661504, 98976921280, 99924129280, 100866285504, 101803389952, 102735442624,
  103662443520, 104584392640, 105501289984, 106413135552, 107319929344, 108221671360, 109118361600, 110010000064, 110896586752, 111778121664,
  112654604800, 113526036160, 114392415744, 115253743552, 116110019584, 116961243840, 117807416320, 118648537024, 119484605952, 120315623104,
  121141588480, 121962502080, 122778363904, 123589173952, 124394932224, 125195638720, 125991293440, 126781896384, 127567447552, 128347946944,
  129123394560, 129893790400, 130659134464, 131419426752, 132174667264, 132924856000, 133669992960, 134410078144, 135145111552, 135875093184,
  136600023040, 137319901120, 138034727424, 138744501952, 139449224704, 140148895680, 140843514880, 141533082304, 142217597952, 142897061824,
  143571473920, 144240834240, 144905142784, 145564399552, 146218604544, 146867757760, 147511859200, 148150908864, 148784906752, 149413852864,
  150037747200, 150656589760, 151270380544, 151879119552, 152482806784, 153081442240, 153675025920, 154263557824, 154847037952, 155425466304,
  155998842880, 156567167680, 157130440704, 157688661952, 158241831424, 158789949120, 159333015040, 159871029184, 160403991552, 160931902144,
  161454760960, 161972568000, 162485323264, 162993026752, 163495678464, 163993278400, 164485826560, 164973322944, 165455767552, 165933160384,
  166405501440, 166872790720, 167335028224, 167792213952, 168244347904, 168691430080, 169133460480, 169570439104, 170002365952, 170429241024,
  170851064320, 171267835840, 171679555584, 172086223552, 172487839744, 172884404160, 173275916800, 173662377664, 174043786752, 174420144064,
  174791449600, 175157703360, 175518905344, 175875055552, 176226153984, 176572200640, 176913195520, 177249138624, 177580029952, 177905869504,
  178226657280, 178542393280, 178853077504, 179158709952, 179459290624, 179754819520, 180045296640, 180330721984, 180611095552, 180886417344,
  181156687360, 181421905600, 181682072064, 181937186752, 182187249664, 182432260800, 182672220160, 182907127744, 183136983552, 183361787584,
  183581539840, 183796240320, 184005889024, 184210485952, 184410031104, 184604524480, 184793966080, 184978355904, 185157693952, 185331980224,
  185501214720, 185665397440, 185824528384, 185978607552, 186127634944, 186271610560, 186410534400, 186544406464, 186673226752, 186796995264,
  186915712000, 187029376960, 187137990144, 187241551552, 187340061184, 187433519040, 187521925120, 187605279424, 187683581952, 187756832704,
  187825031680, 187888178880, 187946274304, 187999317952, 188047309824, 188090249920, 188128138240, 188160974784, 188188759552, 188211492544,
  188229173760, 188241803200, 188249380864, 188251906752, 188249380864, 188241803200, 188229173760, 188211492544, 188188759552, 188160974784,
  188128138240, 188090249920, 188047309824, 187999317952, 187946274304, 187888178880, 187825031680, 187756832704, 187683581952, 187605279424,
  187521925120, 187433519040, 187340061184, 187241551552, 187137990144, 187029376960, 186915712000, 186796995264, 186673226752, 186544406464,
  186410534400, 186271610560, 186127634944, 185978607552, 185824528384, 185665397440, 185501214720, 185331980224, 185157693952, 184978355904,
  184793966080, 184604524480, 184410031104, 184210485952, 184005889024, 183796240320, 183581539840, 183361787584, 183136983552, 182907127744,
  182672220160, 182432260800, 182187249664, 181937186752, 181682072064, 181421905600, 181156687360, 180886417344, 180611095552, 180330721984,
  180045296640, 179754819520, 179459290624, 179158709952, 178853077504, 178542393280, 178226657280, 177905869504, 177580029952, 177249138624,
  176913195520, 176572200640, 176226153984, 175875055552, 175518905344, 175157703360, 174791449600, 174420144064, 174043786752, 173662377664,
  173275916800, 172884404160, 172487839744, 172086223552, 171679555584, 171267835840, 170851064320, 170429241024, 170002365952, 169570439104,
  169133460480, 168691430080, 168244347904, 167792213952, 167335028224, 166872790720, 166405501440, 165933160384, 165455767552, 164973322944,
  164485826560, 163993278400, 163495678464, 162993026752, 162485323264, 161972568000, 161454760960, 160931902144, 160403991552, 159871029184,
  159333015040, 158789949120, 158241831424, 157688661952, 157130440704, 156567167680, 155998842880, 155425466304, 154847037952, 154263557824,
  153675025920, 153081442240, 152482806784, 151879119552, 151270380544, 150656589760, 150037747200, 149413852864, 148784906752, 148150908864,
  147511859200, 146867757760, 146218604544, 145564399552, 144905142784, 144240834240, 143571473920, 142897061824, 142217597952, 141533082304,
  140843514880, 140148895680, 139449224704, 138744501952, 138034727424, 137319901120, 136600023040, 135875093184, 135145111552, 134410078144,
  133669992960, 132924856000, 132174667264, 131419426752, 130659134464, 129893790400, 129123394560, 128347946944, 127567447552, 126781896384,
  125991293440, 125195638720, 124394932224, 123589173952, 122778363904, 121962502080, 121141588480, 120315623104, 119484605952, 118648537024,
  117807416320, 116961243840, 116110019584, 115253743552, 114392415744, 113526036160, 112654604800, 111778121664, 110896586752, 110010000064,
  109118361600, 108221671360, 107319929344, 106413135552, 105501289984, 104584392640, 103662443520, 102735442624, 101803389952, 100866285504,
  99924129280, 98976921280, 98024661504, 97067349952, 96104986624, 95137571520, 94165104640, 93187585984, 92205015552, 91217393344,
  90224719360, 89226993600, 88224216064, 87216386752, 86203505664, 85185572800, 84162588160, 83134551744, 82101463552, 81063323584,
  80020131840, 78971888320, 77918593024, 76860245952, 75796847104, 74728396480, 73654894080, 72576339904, 71492733952, 70404076224,
  69310366720, 68211605440, 67107792384, 65998927552, 64885010944, 63766042560, 62642022400, 61512950464, 60378826752, 59239651264,
  58095424000, 56946144960, 55791814144, 54632431552, 53467997184, 52298511040, 51123973120, 49944383424, 48759741952, 47570048704,
  46375303680, 45175506880, 43970658304, 42760757952, 41545805824, 40325801920, 39100746240, 37870638784, 36635479552, 35395268544,
  34150005760, 32899691200, 31644324864, 30383906752, 29118436864, 27847915200, 26572341760, 25291716544, 24006039552, 22715310784,
  21419530240, 20118697920, 18812813824, 17501877952, 16185890304, 14864850880, 13538759680, 12207616704, 10871421952, 9530175424,
  8183877120, 6832527040, 5476125184, 4114671552, 2748166144, 1376608960, 0]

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
[0, 197108987, 393498591, 589168819, 784119680, 978351181, 1171863329, 1364656132, 1556729598, 1748083733,
  1938718543, 2128634035, 2317830215, 2506307088, 2694064659, 2881102932, 3067421911, 3253021600, 3437902000, 3622063114,
  3805504942, 3988227484, 4170230739, 4351514705, 4532079379, 4711924756, 4891050831, 5069457596, 5247145043, 5424113162,
  5600361940, 5775891364, 5950701419, 6124792088, 6298163354, 6470815198, 6642747601, 6813960543, 6984454002, 7154227957,
  7323282387, 7491617269, 7659232580, 7826128299, 7992304403, 8157760869, 8322497675, 8486514799, 8649812220, 8812389917,
  8974247869, 9135386056, 9295804459, 9455503059, 9614481838, 9772740780, 9930279868, 10087099087, 10243198423, 10398577864,
  10553237397, 10707177012, 10860396699, 11012896450, 11164676258, 11315736117, 11466076023, 11615695973, 11764595965, 11912775999,
  12060236076, 12206976198, 12352996370, 12498296597, 12642876886, 12786737246, 12929877687, 13072298220, 13213998859, 13354979619,
  13495240515, 13634781566, 13773602790, 13911704208, 14049085842, 14185747715, 14321689852, 14456912278, 14591415021, 14725198108,
  14858261570, 14990605436, 15122229739, 15253134511, 15383319785, 15512785596, 15641531980, 15769558972, 15896866609, 16023454929,
  16149323970, 16274473770, 16398904369, 16522615806, 16645608120, 16767881351, 16889435540, 17010270726, 17130386949, 17249784248,
  17368462663, 17486422233, 17603662996, 17720184990, 17835988252, 17951072819, 18065438725, 18179086005, 18292014692, 18404224817,
  18515716410, 18626489499, 18736544111, 18845880271, 18954498001, 19062397321, 19169578249, 19276040800, 19381784986, 19486810816,
  19591118296, 19694707429, 19797578213, 19899730644, 20001164713, 20101880407, 20201877708, 20301156593, 20399717034, 20497558998,
  20594682447, 20691087335, 20786773612, 20881741220, 20975990094, 21069520162, 21162331344, 21254423551, 21345796687, 21436450645,
  21526385309, 21615600553, 21704096240, 21791872221, 21878928334, 21965264405, 22050880246, 22135775652, 22219950403, 22303404260,
  22386137004, 22468148432, 22549438360, 22630006619, 22709853057, 22788977537, 22867379943, 22945060170, 23022018127, 23098253738,
  23173766941, 23248557687, 23322625941, 23395971681, 23468594897, 23540495591, 23611673776, 23682129478, 23751862732, 23820873586,
  23889162096, 23956728328, 24023572358, 24089694272, 24155094163, 24219772133, 24283728292, 24346962757, 24409475653, 24471267112,
  24532337273, 24592686280, 24652314283, 24711221438, 24769407907, 24826873854, 24883619450, 24939644870, 24994950291, 25049535895,
  25103401871, 25156548422, 25208975751, 25260684062, 25311673561, 25361944454, 25411496947, 25460331247, 25508447558, 25555846090,
  25602527051, 25648490647, 25693737081, 25738266554, 25782079264, 25825175406, 25867555171, 25909218746, 25950166314, 25990398053,
  26029914137, 26068714734, 26106800006, 26144170109, 26180825194, 26216765406, 26251990884, 26286501759, 26320298154, 26353380182,
  26385747947, 26417401545, 26448341061, 26478566568, 26508078130, 26536875798, 26564959613, 26592329601, 26618985778, 26644928143,
  26670156685, 26694671379, 26718472181, 26741559034, 26763931864, 26785590578, 26806535069, 26826765208, 26846280851, 26865081831,
  26883167962, 26900539038, 26917194829, 26933135083, 26948359525, 26962867855, 26976659747, 26989734849, 27002092782, 27013733137,
  27024655476, 27034859332, 27044344204, 27053109559, 27061154827, 27068479402, 27075082639, 27080963853, 27086122318, 27090557263,
  27094267870, 27097253274, 27099512558, 27101044751, 27101848825, 27101923691, 27101268195, 27099881114, 27097761152, 27094906935,
  27091317004, 27086989807, 27081923693, 27076116902, 27069567551, 27062273624, 27054232951, 27045443188, 27035901781, 27025610852,
  27014572569, 27002788980, 26990261972, 26976993477, 26962985391, 26948240293, 26932759401, 26916544542, 26899597505, 26881920043,
  26863513869, 26844380662, 26824522061, 26803939669, 26782635006, 26760609599, 26737864939, 26714402479, 26690223633, 26665329778,
  26639722204, 26613402213, 26586371067, 26558629991, 26530180170, 26501022701, 26471158692, 26440589212, 26409315291, 26377337919,
  26344658047, 26311276585, 26277194404, 26242412280, 26206931004, 26170751323, 26133873945, 26096299536, 26058028720, 26019062754,
  25979403411, 25939051055, 25898006122, 25856268889, 25813839588, 25770718524, 25726905838, 25682401625, 25637206665, 25591320954,
  25544744440, 25497477023, 25449518555, 25400868838, 25351527624, 25301494747, 25250769856, 25199352547, 25147242365, 25094438937,
  25040941697, 24986750023, 24931863381, 24876281033, 24820002625, 24763027445, 24705354570, 24646983015, 24587911730, 24528139601,
  24467665607, 24406488498, 24344606955, 24282019587, 24218724931, 24154721621, 24090008040, 24024582494, 23958443206, 23891588582,
  23824016814, 23755725606, 23686712992, 23616976817, 23546514657, 23475324305, 23403403110, 23330748712, 23257358198, 23183228839,
  23108357708, 23032741738, 22956377765, 22879262461, 22801392329, 22722763753, 22643372962, 22563216028, 22482288868, 22400587184,
  22318106678, 22234842661, 22150790235, 22065944282, 21980299447, 21893850123, 21806590441, 21718514241, 21629615061, 21539886110,
  21449320330, 21357910164, 21265647639, 21172524327, 21078531299, 20983659074, 20887897564, 20791236001, 20693662886, 20595165803,
  20495731344, 20395344959, 20293990752, 20191651236, 20088306970, 19983936109, 19878513744, 19772010177, 19665030962, 19557584021,
  19449655975, 19341227839, 19232307556, 19122892244, 19013072599, 18902674320, 18791777694, 18680379708, 18568477310, 18456067404,
  18343146853, 18229712474, 18115761042, 18001283381, 17886282079, 17770753767, 17654695029, 17538102397, 17420972351, 17303295130,
  17185073306, 17066303197, 16946981079, 16827103142, 16706659065, 16585651407, 16464076204, 16341929400, 16219206888, 16095904491,
  15972017967, 15847542999, 15722468273, 15596796263, 15470522430, 15343642155, 15216150738, 15088043398, 14959403041, 14830298045,
  14700547072, 14570159734, 14439115752, 14307409625, 14175051141, 14042019212, 13908308045, 13774006756, 13639014153, 13503324055,
  13366930186, 13229826108, 13092005266, 12953460982, 12814203554, 12674208820, 12533469658, 12391978752, 12249746657, 12106747692,
  11962974068, 11818436493, 11673108029, 11527037869, 11380179153, 11232503627, 11084002285, 10934665849, 10784484823, 10633470317,
  10481591420, 10328837850, 10175199067, 10020664190, 9865244531, 9708906075, 9551636967, 9393425018, 9234291970, 9074208673,
  8913109744, 8751035731, 8587960162, 8423845922, 8258718870, 8092518846, 7925281274, 7756931759, 7587491501, 7416931709,
  7245231561, 7072375146, 6898338191, 6723095219, 6546627332, 6368910896, 6189921412, 6009635155, 5828019814, 5645071353,
  5460734441, 5274977249, 5087766218, 4899065615, 4708837246, 4517041330, 4323634312, 4128570767, 3931801356, 3733284633,
  3532948734, 3330731861, 3126566985, 2920380584, 2712091969, 2501612714, 2288844259, 2073681042, 1855991970, 1635636077,
  1412451261, 1186247936, 956803581, 723846536, 487045022, 245978574, 0]

private def eVec130 : List Nat :=
[0, 8293318, 16561961, 24805714, 33024362, 41217691, 49385490, 57527548, 65643656, 73733609,
  81797198, 89834222, 97844476, 105827759, 113783872, 121712616, 129613795, 137487214, 145332678, 153149996,
  160938976, 168699430, 176431169, 184134008, 191807762, 199452247, 207067282, 214652687, 222208283, 229733893,
  237229340, 244694452, 252129054, 259532977, 266906049, 274248105, 281558976, 288838497, 296086507, 303302842,
  310487342, 317639850, 324760207, 331848259, 338903852, 345926833, 352917051, 359874359, 366798609, 373689655,
  380547352, 387371559, 394162135, 400918941, 407641838, 414330692, 420985369, 427605735, 434191659, 440743014,
  447259670, 453741502, 460188386, 466600200, 472976822, 479318132, 485624014, 491894352, 498129030, 504327937,
  510490961, 516617994, 522708926, 528763652, 534782068, 540764071, 546709559, 552618434, 558490596, 564325951,
  570124402, 575885858, 581610226, 587297417, 592947342, 598559915, 604135051, 609672667, 615172680, 620635010,
  626059579, 631446309, 636795125, 642105954, 647378721, 652613358, 657809793, 662967960, 668087793, 673169226,
  678212196, 683216642, 688182503, 693109721, 697998239, 702848000, 707658951, 712431040, 717164214, 721858424,
  726513621, 731129759, 735706793, 740244678, 744743371, 749202833, 753623021, 758003900, 762345431, 766647579,
  770910309, 775133590, 779317389, 783461677, 787566425, 791631605, 795657191, 799643160, 803589486, 807496149,
  811363127, 815190402, 818977954, 822725767, 826433825, 830102114, 833730621, 837319334, 840868243, 844377337,
  847846609, 851276051, 854665659, 858015427, 861325352, 864595432, 867825666, 871016054, 874166596, 877277297,
  880348159, 883379186, 886370386, 889321764, 892233328, 895105089, 897937056, 900729239, 903481653, 906194309,
  908867225, 911500416, 914093904, 916647709, 919161856, 921636370, 924071280, 926466615, 928822406, 931138686,
  933415492, 935652860, 937850829, 940009439, 942128733, 944208754, 946249549, 948251164, 950213648, 952137051,
  954021426, 955866825, 957673305, 959440920, 961169729, 962859791, 964511167, 966123918, 967698108, 969233802,
  970731064, 972189964, 973610568, 974992947, 976337171, 977643312, 978911444, 980141640, 981333976, 982488529,
  983605376, 984684595, 985726267, 986730471, 987697289, 988626804, 989519100, 990374260, 991192370, 991973516,
  992717785, 993425265, 994096045, 994730214, 995327863, 995889083, 996413965, 996902603, 997355089, 997771517,
  998151983, 998496582, 998805409, 999078562, 999316138, 999518235, 999684951, 999816385, 999912638, 999973809,
  1000000000, 999991311, 999947845, 999869703, 999756989, 999609806, 999428257, 999212447, 998962481, 998678463,
  998360499, 998008695, 997623156, 997203991, 996751304, 996265205, 995745799, 995193197, 994607504, 993988831,
  993337285, 992652977, 991936015, 991186509, 990404569, 989590305, 988743828, 987865247, 986954674, 986012220,
  985037995, 984032112, 982994681, 981925815, 980825624, 979694222, 978531719, 977338229, 976113863, 974858734,
  973572955, 972256637, 970909895, 969532839, 968125584, 966688243, 965220927, 963723750, 962196825, 960640266,
  959054184, 957438694, 955793908, 954119939, 952416901, 950684906, 948924067, 947134498, 945316312, 943469728,
  941594965, 939692240, 937761768, 935803762, 933818435, 931805996, 929766653, 927700615, 925608085, 923489269,
  921344367, 919173582, 916977111, 914755153, 912507903, 910235557, 907938307, 905616344, 903269859, 900899041,
  898504076, 896085151, 893642449, 891176154, 888686447, 886173508, 883637516, 881078648, 878497080, 875892987,
  873266543, 870617918, 867947283, 865254809, 862540663, 859805011, 857048019, 854269851, 851470671, 848650639,
  845809916, 842948662, 840067033, 837165188, 834243281, 831301467, 828339899, 825358729, 822358107, 819338184,
  816299107, 813241024, 810164082, 807068425, 803954197, 800821542, 797670600, 794501513, 791314420, 788109460,
  784886770, 781646486, 778388745, 775113679, 771821423, 768512108, 765185866, 761842827, 758483121, 755106875,
  751714216, 748305272, 744880166, 741439025, 737981970, 734509124, 731020609, 727516546, 723997053, 720462250,
  716912254, 713347183, 709767151, 706172275, 702562669, 698938445, 695299716, 691646595, 687979190, 684297613,
  680601973, 676892377, 673168933, 669431747, 665680925, 661916573, 658138794, 654347691, 650543367, 646725923,
  642895461, 639052081, 635195881, 631326962, 627445420, 623551352, 619644855, 615726025, 611794957, 607851743,
  603896479, 599929257, 595950168, 591959304, 587956755, 583942612, 579916964, 575879899, 571831504, 567771868,
  563701076, 559619215, 555526369, 551422623, 547308060, 543182765, 539046820, 534900306, 530753792, 526607278,
  522460764, 518314250, 514167736, 510021222, 505874708, 501728194, 497581680, 493435166, 489288652, 485142138,
  480995624, 476849110, 472702596, 468556082, 464409568, 460263054, 456116540, 451970026, 447823512, 443676998,
  439530484, 435383970, 431237456, 427090942, 422944428, 418797914, 414651400, 410504886, 406358372, 402211858,
  398065344, 393918830, 389772316, 385625802, 381479288, 377332774, 373186260, 369039746, 364893232, 360746718,
  356600204, 352453690, 348307176, 344160662, 340014148, 335867634, 331721120, 327574606, 323428092, 319281578,
  315135064, 310988550, 306842036, 302695522, 298549008, 294402494, 290255980, 286109466, 281962952, 277816438,
  273669924, 269523410, 265376896, 261230382, 257083868, 252937354, 248790840, 244644326, 240497812, 236351298,
  232204784, 228058270, 223911756, 219765242, 215618728, 211472214, 207325700, 203179186, 199032672, 194886158,
  190739644, 186593130, 182446616, 178300102, 174153588, 170007074, 165860560, 161714046, 157567532, 153421018,
  149274504, 145127990, 140981476, 136834962, 132688448, 128541934, 124395420, 120248906, 116102392, 111955878,
  107809364, 103662850, 99516336, 95369822, 91223308, 87076794, 82930280, 78783766, 74637252, 70490738,
  66344224, 62197710, 58051196, 53904682, 49758168, 45611654, 41465140, 37318626, 33172112, 29025598,
  24879084, 20732570, 16586056, 12439542, 8293028, 4146514, 0]

private def u130 : List Nat :=
[0, 197108988, 393498592, 589168820, 784119682, 978351183, 1171863331, 1364656135, 1556729601, 1748083736,
  1938718547, 2128634039, 2317830219, 2506307092, 2694064664, 2881102937, 3067421916, 3253021606, 3437902006, 3622063120,
  3805504948, 3988227491, 4170230746, 4351514712, 4532079387, 4711924764, 4891050839, 5069457604, 5247145052, 5424113171,
  5600361949, 5775891374, 5950701429, 6124792098, 6298163364, 6470815209, 6642747612, 6813960554, 6984454013, 7154227969,
  7323282399, 7491617281, 7659232593, 7826128312, 7992304416, 8157760882, 8322497689, 8486514813, 8649812234, 8812389931,
  8974247884, 9135386071, 9295804474, 9455503074, 9614481854, 9772740796, 9930279884, 10087099103, 10243198440, 10398577881,
  10553237414, 10707177029, 10860396717, 11012896468, 11164676276, 11315736135, 11466076041, 11615695992, 11764595984, 11912776018,
  12060236095, 12206976218, 12352996390, 12498296617, 12642876906, 12786737267, 12929877708, 13072298241, 13213998880, 13354979640,
  13495240537, 13634781588, 13773602812, 13911704230, 14049085864, 14185747738, 14321689875, 14456912301, 14591415044, 14725198131,
  14858261594, 14990605460, 15122229763, 15253134535, 15383319809, 15512785621, 15641532005, 15769558997, 15896866634, 16023454954,
  16149323996, 16274473796, 16398904395, 16522615832, 16645608146, 16767881378, 16889435567, 17010270753, 17130386976, 17249784275,
  17368462690, 17486422261, 17603663024, 17720185018, 17835988280, 17951072847, 18065438753, 18179086034, 18292014721, 18404224846,
  18515716439, 18626489528, 18736544140, 18845880300, 18954498031, 19062397351, 19169578279, 19276040830, 19381785016, 19486810846,
  19591118327, 19694707460, 19797578244, 19899730675, 20001164744, 20101880438, 20201877739, 20301156624, 20399717066, 20497559030,
  20594682479, 20691087367, 20786773644, 20881741252, 20975990126, 21069520194, 21162331377, 21254423584, 21345796720, 21436450678,
  21526385342, 21615600586, 21704096273, 21791872254, 21878928368, 21965264439, 22050880280, 22135775686, 22219950437, 22303404294,
  22386137038, 22468148466, 22549438394, 22630006653, 22709853092, 22788977572, 22867379978, 22945060205, 23022018162, 23098253773,
  23173766976, 23248557722, 23322625976, 23395971716, 23468594932, 23540495626, 23611673812, 23682129514, 23751862768, 23820873622,
  23889162132, 23956728364, 24023572394, 24089694308, 24155094199, 24219772169, 24283728328, 24346962793, 24409475689, 24471267148,
  24532337309, 24592686316, 24652314320, 24711221475, 24769407944, 24826873891, 24883619487, 24939644907, 24994950328, 25049535932,
  25103401908, 25156548459, 25208975788, 25260684099, 25311673598, 25361944491, 25411496984, 25460331284, 25508447595, 25555846127,
  25602527088, 25648490684, 25693737118, 25738266591, 25782079301, 25825175443, 25867555208, 25909218783, 25950166351, 25990398090,
  26029914174, 26068714771, 26106800043, 26144170146, 26180825231, 26216765443, 26251990921, 26286501796, 26320298191, 26353380219,
  26385747984, 26417401582, 26448341098, 26478566605, 26508078167, 26536875835, 26564959650, 26592329638, 26618985815, 26644928180,
  26670156722, 26694671416, 26718472218, 26741559071, 26763931901, 26785590615, 26806535106, 26826765245, 26846280888, 26865081868,
  26883167999, 26900539075, 26917194866, 26933135120, 26948359562, 26962867892, 26976659784, 26989734886, 27002092819, 27013733174,
  27024655513, 27034859369, 27044344241, 27053109596, 27061154864, 27068479439, 27075082676, 27080963890, 27086122355, 27090557300,
  27094267907, 27097253310, 27099512594, 27101044787, 27101848861, 27101923727, 27101268231, 27099881150, 27097761188, 27094906971,
  27091317040, 27086989843, 27081923729, 27076116938, 27069567587, 27062273660, 27054232987, 27045443224, 27035901816, 27025610887,
  27014572604, 27002789015, 26990262007, 26976993512, 26962985426, 26948240328, 26932759436, 26916544577, 26899597540, 26881920078,
  26863513904, 26844380697, 26824522095, 26803939703, 26782635040, 26760609633, 26737864973, 26714402513, 26690223667, 26665329812,
  26639722238, 26613402247, 26586371101, 26558630024, 26530180203, 26501022734, 26471158725, 26440589245, 26409315324, 26377337952,
  26344658080, 26311276618, 26277194437, 26242412313, 26206931036, 26170751355, 26133873977, 26096299568, 26058028752, 26019062786,
  25979403443, 25939051087, 25898006154, 25856268920, 25813839619, 25770718555, 25726905869, 25682401656, 25637206696, 25591320985,
  25544744471, 25497477054, 25449518585, 25400868868, 25351527654, 25301494777, 25250769886, 25199352577, 25147242395, 25094438967,
  25040941727, 24986750052, 24931863410, 24876281062, 24820002654, 24763027474, 24705354599, 24646983044, 24587911759, 24528139629,
  24467665635, 24406488526, 24344606983, 24282019615, 24218724959, 24154721649, 24090008068, 24024582521, 23958443233, 23891588609,
  23824016841, 23755725633, 23686713019, 23616976844, 23546514683, 23475324331, 23403403136, 23330748738, 23257358224, 23183228865,
  23108357734, 23032741764, 22956377790, 22879262486, 22801392354, 22722763778, 22643372987, 22563216053, 22482288893, 22400587208,
  22318106702, 22234842685, 22150790259, 22065944306, 21980299471, 21893850147, 21806590464, 21718514264, 21629615084, 21539886133,
  21449320353, 21357910187, 21265647662, 21172524349, 21078531321, 20983659096, 20887897586, 20791236023, 20693662908, 20595165825,
  20495731365, 20395344980, 20293990773, 20191651257, 20088306991, 19983936130, 19878513764, 19772010197, 19665030982, 19557584041,
  19449655995, 19341227859, 19232307576, 19122892263, 19013072618, 18902674339, 18791777713, 18680379727, 18568477329, 18456067422,
  18343146871, 18229712492, 18115761060, 18001283399, 17886282097, 17770753785, 17654695046, 17538102414, 17420972368, 17303295147,
  17185073323, 17066303214, 16946981095, 16827103158, 16706659081, 16585651423, 16464076220, 16341929416, 16219206904, 16095904506,
  15972017982, 15847543014, 15722468288, 15596796278, 15470522445, 15343642169, 15216150752, 15088043412, 14959403055, 14830298059,
  14700547086, 14570159748, 14439115765, 14307409638, 14175051154, 14042019225, 13908308058, 13774006769, 13639014165, 13503324067,
  13366930198, 13229826120, 13092005278, 12953460994, 12814203566, 12674208831, 12533469669, 12391978763, 12249746668, 12106747703,
  11962974079, 11818436503, 11673108039, 11527037879, 11380179163, 11232503637, 11084002295, 10934665859, 10784484832, 10633470326,
  10481591429, 10328837859, 10175199076, 10020664199, 9865244539, 9708906083, 9551636975, 9393425026, 9234291978, 9074208681,
  8913109752, 8751035738, 8587960169, 8423845929, 8258718877, 8092518853, 7925281281, 7756931765, 7587491507, 7416931715,
  7245231567, 7072375152, 6898338197, 6723095225, 6546627337, 6368910901, 6189921417, 6009635160, 5828019819, 5645071358,
  5460734445, 5274977253, 5087766222, 4899065619, 4708837250, 4517041334, 4323634316, 4128570770, 3931801359, 3733284636,
  3532948737, 3330731864, 3126566988, 2920380586, 2712091971, 2501612716, 2288844261, 2073681044, 1855991972, 1635636079,
  1412451262, 1186247937, 956803582, 723846537, 487045023, 245978575, 0]

private def c170_out : List Nat :=
[0, 168302326, 335992693, 503071014, 669537203, 835391172, 1000632833, 1165262095, 1329278867, 1492683056,
  1655474567, 1817653304, 1979219169, 2140172063, 2300511883, 2460238525, 2619351882, 2777851846, 2935738305, 3093011146,
  3249670251, 3405715500, 3561146770, 3715963934, 3870166862, 4023755421, 4176729472, 4329088874, 4480833480, 4631963138,
  4782477693, 4932376984, 5081660844, 5230329100, 5378381573, 5525818078, 5672638422, 5818842405, 5964429818, 6109400445,
  6253754078, 6397490520, 6540609588, 6683111110, 6824994924, 6966260879, 7106908831, 7246938646, 7386350200, 7525143376,
  7663318067, 7800874174, 7937811606, 8074130280, 8209830122, 8344911065, 8479373050, 8613216024, 8746439943, 8879044770,
  9011030474, 9142397031, 9273144424, 9403272642, 9532781681, 9661671545, 9789942242, 9917593788, 10044626203, 10171039514,
  10296833752, 10422008954, 10546565162, 10670502423, 10793820788, 10916520314, 11038601062, 11160063098, 11280906491, 11401131314,
  11520737646, 11639725569, 11758095168, 11875846533, 11992979756, 12109494932, 12225392163, 12340671551, 12455333200, 12569377219,
  12682803717, 12795612807, 12907804605, 13019379227, 13130336793, 13240677424, 13350401243, 13459508375, 13567998945, 13675873081,
  13783130912, 13889772567, 13995798177, 14101207873, 14206001787, 14310180051, 14413742798, 14516690161, 14619022272, 14720739265,
  14821841272, 14922328425, 15022200856, 15121458696, 15220102076, 15318131124, 15415545969, 15512346737, 15608533553, 15704106542,
  15799065828, 15893411541, 15987143806, 16080262748, 16172768487, 16264661141, 16355940825, 16446607651, 16536661727, 16626103160,
  16714932053, 16803148506, 16890752614, 16977744467, 17064124150, 17149891745, 17235047328, 17319590970, 17403522737, 17486842689,
  17569550880, 17651647360, 17733132171, 17814005350, 17894266927, 17973916927, 18052955369, 18131382264, 18209197617, 18286401423,
  18362993670, 18438974339, 18514343402, 18589100822, 18663246553, 18736780540, 18809702719, 18882013015, 18953711345, 19024797614,
  19095271717, 19165133540, 19234382955, 19303019824, 19371043996, 19438455308, 19505253585, 19571438637, 19637010263, 19701968246,
  19766312355, 19830042345, 19893157955, 19955658908, 20017544912, 20078815656, 20139470813, 20199510037, 20258932963, 20317739208,
  20375928368, 20433500020, 20490453717, 20546788991, 20602505350, 20657602278, 20712079233, 20765935647, 20819170924, 20871784440,
  20923775539, 20975143535, 21025887709, 21076007305, 21125501531, 21174369557, 21222610509, 21270223472, 21317207481, 21363561524,
  21409284533, 21454375383, 21498832886, 21542655784, 21585842745, 21628392351, 21670303090, 21711573342, 21752201354, 21792188623,
  21831536627, 21870247187, 21908322273, 21945763289, 21982571619, 22018748604, 22054295591, 22089213908, 22123504865, 22157169752,
  22190209815, 22222626307, 22254420461, 22285593493, 22316146599, 22346080929, 22375397588, 22404097716, 22432182488, 22459652951,
  22486510105, 22512755041, 22538388805, 22563412450, 22587827151, 22611633866, 22634833504, 22657426985, 22679415266, 22700799228,
  22721579731, 22741757616, 22761333705, 22780308799, 22798683711, 22816459233, 22833636107, 22850215056, 22866196812, 22881582089,
  22896371642, 22910566143, 22924166149, 22937172260, 22949585055, 22961405644, 22972634105, 22983270987, 22993316819, 23002772109,
  23011637342, 23019912984, 23027599478, 23034697246, 23041206654, 23047128080, 23052461880, 23057208389, 23061367918, 23064940757,
  23067927135, 23070327297, 23072141463, 23073369831, 23074012575, 23074069806, 23073541652, 23072428215, 23070729572, 23068445778,
  23065576860, 23062122822, 23058083641, 23053459229, 23048249513, 23042454392, 23036073740, 23029107404, 23021555203, 23013417444,
  23004694837, 22995387019, 22985493686, 22975014416, 22963948758, 22952296322, 22940056594, 22927229030, 22913813614, 22899809734,
  22885216745, 22870033970, 22854260697, 22837896179, 22820939636, 22803390352, 22785247473, 22766510108, 22747177328, 22727248273,
  22706721935, 22685597267, 22663873290, 22641548874, 22618623184, 22595095115, 22570963401, 22546226731, 22520883747, 22494933043,
  22468373287, 22441202972, 22413420540, 22385024380, 22356012827, 22326384291, 22296136992, 22265269090, 22233778684, 22201664014,
  22168923156, 22135553814, 22101553943, 22066921356, 22031653659, 21995748624, 21959203683, 21922016490, 21884184276, 21845704413,
  21806574118, 21766790503, 21726350602, 21685251324, 21643489446, 21601061653, 21557964509, 21514194455, 21469747813, 21424620736,
  21378809376, 21332309581, 21285117037, 21237227256, 21188635567, 21139337101, 21089326783, 21038599312, 20987149149, 20934970497,
  20882057349, 20828403310, 20774001658, 20718845315, 20662926811, 20606238243, 20548771235, 20490516876, 20431465686, 20371607466,
  20310931244, 20249425156, 20187076285, 20123870473, 20059792035, 19994823405, 19928944605, 19862131589, 19794930772, 19727340414,
  19659420354, 19591197837, 19522578443, 19453560369, 19384137526, 19314312340, 19244082951, 19173447478, 19102404022, 19030946274,
  18959076686, 18886793298, 18814094127, 18740977172, 18667435888, 18593463644, 18519067484, 18444254534, 18369004182, 18293309570,
  18217187246, 18140630317, 18063641323, 17986241954, 17908396434, 17830097619, 17751348000, 17672155006, 17592506431, 17512399845,
  17431832779, 17350802756, 17269307257, 17187348835, 17104924942, 17022027824, 16938654825, 16854808533, 16770486259, 16685695924,
  16600424145, 16514651936, 16428387235, 16341627159, 16254462400, 16166718655, 16078476207, 15989732042, 15900483103, 15810726293,
  15720458470, 15629676449, 15538377001, 15446550947, 15354200871, 15261323402, 15167915119, 15073972552, 14979492177, 14884464229,
  14788891276, 14692769633, 14596095571, 14498865278, 14401068427, 14302707574, 14203778750, 14104277896, 14004200899, 13903543579,
  13802301689, 13700470908, 13598039916, 13495011182, 13391380163, 13287142235, 13182292693, 13076826751, 12970827309, 12864362740,
  12757251699, 12649503793, 12541098738, 12432031027, 12322310441, 12211915886, 12100841562, 11989176579, 11876819738, 11763764851,
  11650005635, 11535535645, 11420348318, 11304436968, 11187811886, 11070448900, 10952340881, 10833480504, 10713878315, 10593508624,
  10472363632, 10350454038, 10227752894, 10104309383, 9980076634, 9855026382, 9729149609, 9602437026, 9474879125, 9346487003,
  9217229735, 9087097027, 8956078325, 8824162733, 8691361548, 8557640740, 8422988437, 8287392434, 8150874455, 8013405331,
  7874919661, 7735457973, 7594993773, 7453489926, 7310972267, 7167380613, 7022750363, 6877007095, 6730171983, 6582216206,
  6433118911, 6282864156, 6131427633, 5978783829, 5824913808, 5669793895, 5513399547, 5355706994, 5196683875, 5036326101,
  4874578284, 4711408534, 4546783227, 4380666557, 4213020252, 4043804447, 3872975494, 3700487865, 3526292108, 3350346651,
  3172579491, 2992928670, 2811326981, 2627700698, 2441968896, 2254042872, 2063823741, 1871205551, 1676056731, 1478235718,
  1277579642, 1073897895, 866966523, 656511718, 442198119, 223598098, 0]

private def c171_out : List Nat :=
[0, 164642758, 328687864, 492135289, 654985002, 817236970, 978891158, 1139947529, 1300406043, 1460266658,
  1619529330, 1778194012, 1936260654, 2093729203, 2250599604, 2406871798, 2562545724, 2717621315, 2872098503, 3025977216,
  3179257377, 3331938905, 3484021715, 3635505718, 3786390820, 3936676922, 4086363920, 4235451705, 4383940161, 4531829167,
  4679118595, 4825808311, 4971898174, 5117388035, 5262277737, 5406567115, 5550255993, 5693344206, 5835831598, 5977718022,
  6119003341, 6259687431, 6399770176, 6539251468, 6678131207, 6816409301, 6954085667, 7091160228, 7227632916, 7363503669,
  7498772433, 7633439160, 7767503810, 7900966350, 8033826752, 8166084996, 8297741066, 8428794955, 8559246661, 8689096186,
  8818343540, 8946988737, 9075031798, 9202472749, 9329311622, 9455548453, 9581183283, 9706216158, 9830647129, 9954476251,
  10077703582, 10200329186, 10322353130, 10443775485, 10564596325, 10684815729, 10804433779, 10923450560, 11041866160, 11159680671,
  11276894188, 11393506809, 11509518633, 11624929762, 11739740305, 11853950369, 11967560063, 12080569499, 12192978790, 12304788052,
  12415997402, 12526606959, 12636616843, 12746027175, 12854838077, 12963049673, 13070662087, 13177675444, 13284089870, 13389905491,
  13495122434, 13599740825, 13703760791, 13807182458, 13910005953, 14012231402, 14113858930, 14214888663, 14315320724, 14415155237,
  14514392325, 14613032108, 14711074707, 14808520239, 14905368822, 15001620571, 15097275599, 15192334017, 15286795937, 15380661474,
  15473930741, 15566603848, 15658680900, 15750162000, 15841047248, 15931336739, 16021030565, 16110128817, 16198631581, 16286538939,
  16373850969, 16460567743, 16546689328, 16632215786, 16717147175, 16801483547, 16885224947, 16968371416, 17050922989, 17132879694,
  17214241553, 17295008582, 17375180789, 17454758179, 17533740748, 17612128486, 17689921375, 17767119389, 17843722492, 17919730643,
  17995143790, 18069961874, 18144184824, 18217812562, 18290845001, 18363282042, 18435123577, 18506369486, 18577019642, 18647073905,
  18716532122, 18785394131, 18853659756, 18921328808, 18988401087, 19054876379, 19120754456, 19186035077, 19250717985, 19314802909,
  19378289562, 19441177643, 19503466832, 19565156794, 19626247176, 19686737606, 19746627693, 19805917029, 19864605183, 19922691706,
  19980176127, 20037057951, 20093336661, 20149011715, 20204082546, 20258548561, 20312409139, 20365663629, 20418311352, 20470351597,
  20521783619, 20572606639, 20622819841, 20672422370, 20721413330, 20769791781, 20817556737, 20864707162, 20911241967, 20957160004,
  21002460065, 21047140872, 21091201071, 21134639227, 21177453810, 21219643182, 21261205575, 21302142398, 21342455041, 21382144877,
  21421213619, 21459663131, 21497494713, 21534709648, 21571309174, 21607294538, 21642666967, 21677427671, 21711577841, 21745118625,
  21778051179, 21810376639, 21842096124, 21873210735, 21903721527, 21933629511, 21962935734, 21991641277, 22019747095, 22047254097,
  22074163284, 22100475610, 22126192039, 22151313656, 22175841330, 22199775883, 22223118148, 22245868996, 22268029221, 22289599599,
  22310580886, 22330973820, 22350779119, 22369997513, 22388629712, 22406676377, 22424138148, 22441015679, 22457309602, 22473020593,
  22488149246, 22502696040, 22516661497, 22530046120, 22542850939, 22555075959, 22566721654, 22577788478, 22588276864, 22598187225,
  22607519953, 22616275419, 22624453973, 22632055909, 22639081534, 22645531135, 22651404976, 22656703299, 22661426325, 22665574216,
  22669147149, 22672145277, 22674568731, 22676417618, 22677691986, 22678391896, 22678517386, 22678068470, 22677045138, 22675447355,
  22673275062, 22670528175, 22667206545, 22663310036, 22658838489, 22653791717, 22648169507, 22641971620, 22635198302, 22627850199,
  22619926891, 22611428017, 22602353101, 22592701636, 22582473176, 22571667153, 22560282970, 22548320554, 22535779240, 22522658332,
  22508957100, 22494674781, 22479810578, 22464363660, 22448333261, 22431718478, 22414518372, 22396731966, 22378358350, 22359396470,
  22339845232, 22319703611, 22298970431, 22277644810, 22255725597, 22233211483, 22210101113, 22186393086, 22162085954, 22137178342,
  22111668703, 22085555437, 22058836893, 22031511366, 22003577226, 21975032655, 21945875775, 21916104648, 21885717475, 21854712296,
  21823086780, 21790838848, 21757966276, 21724466638, 21690337672, 21655576777, 21620181576, 21584149268, 21547477195, 21510162544,
  21472202398, 21433593762, 21394333518, 21354418417, 21313845117, 21272610158, 21230709956, 21188140810, 21144898851, 21100980208,
  21056380710, 21011096023, 20965121642, 20918452879, 20871084849, 20823012463, 20774230406, 20724733129, 20674514826, 20623569480,
  20571890690, 20519471730, 20466305520, 20412384590, 20357701040, 20302246498, 20246012064, 20188988268, 20131164927, 20072531091,
  20013074920, 19952783528, 19891642797, 19829637088, 19766748894, 19702958309, 19638241381, 19573138384, 19507647586, 19441767247,
  19375557206, 19309044708, 19242135333, 19174827278, 19107114454, 19038999287, 18970479917, 18901554463, 18832221025, 18762473296,
  18692313727, 18621740358, 18550751206, 18479344270, 18407513005, 18335250780, 18262564639, 18189461708, 18115921375, 18041936782,
  17967524477, 17892677567, 17817398592, 17741709242, 17665573741, 17588984945, 17511945345, 17434462370, 17356523814, 17278127247,
  17199270200, 17119950196, 17040164716, 16959916313, 16879202439, 16798015340, 16716352360, 16634216087, 16551603832, 16468523516,
  16384961756, 16300899565, 16216344883, 16131294826, 16045840086, 15959806360, 15873273931, 15786239785, 15698700865, 15610654074,
  15522096270, 15433024268, 15343434838, 15253318803, 15162678746, 15071511296, 14979813032, 14887580484, 14794810128, 14701492199,
  14607629265, 14513217641, 14418253598, 14322733324, 14226646492, 14129995658, 14032776853, 13934986018, 13836619040, 13737671739,
  13638139868, 13538019106, 13437298133, 13335979418, 13234058418, 13131530509, 13028390986, 12924635063, 12820345640, 12715591090,
  12610190068, 12504152181, 12397457145, 12290099453, 12182088886, 12073404350, 11964040045, 11854085081, 11743438259, 11632093391,
  11520044194, 11407284223, 11293806915, 11179605584, 11064690521, 10949037554, 10832639554, 10715489196, 10597597026, 10478937354,
  10359502381, 10239302806, 10118311681, 9996578188, 9874055458, 9750715224, 9626548470, 9501545906, 9375698024, 9249015921,
  9121468672, 8993045983, 8863737300, 8733531727, 8602440561, 8470429772, 8337487488, 8203601504, 8068793544, 7933034439,
  7796258788, 7658507119, 7519752938, 7379959110, 7239151470, 7097269835, 6954349604, 6810316355, 6665191262, 6518945504,
  6371558228, 6223013492, 6073286988, 5922353203, 5770193201, 5616783307, 5462098978, 5306116444, 5148803344, 4990155589,
  4830117791, 4668658060, 4505742772, 4341336121, 4175399835, 4007894049, 3838775115, 3667997505, 3495511767, 3321276329,
  3145219188, 2967278386, 2787386716, 2605470452, 2421448668, 2235232663, 2046723551, 1855815380, 1662376579, 1466265585,
  1267319528, 1065347800, 860126447, 651381661, 438778081, 221888079, 0]

private def c172_m0 : List Nat :=
[0, 162853816, 325116846, 486789079, 647870501, 808361095, 968260843, 1127569723, 1286287711, 1444414779,
  1601950897, 1758896032, 1915250146, 2071013200, 2226185149, 2380765946, 2534755539, 2688153873, 2840960888, 2993176520,
  3144800700, 3295833354, 3446274403, 3596123764, 3745381347, 3894047056, 4042120789, 4189602439, 4336491891, 4482789022,
  4628493703, 4773605796, 4918125154, 5062051622, 5205385052, 5348125306, 5490272254, 5631825775, 5772785757, 5913152101,
  6052924714, 6192103511, 6330688416, 6468679359, 6606076277, 6742879114, 6879087822, 7014702359, 7149722690, 7284148786,
  7417980624, 7551218189, 7683861470, 7815910462, 7947365167, 8078225592, 8208491749, 8338163655, 8467241334, 8595724813,
  8723614125, 8850909309, 8977610409, 9103717472, 9229230550, 9354149700, 9478474982, 9602206460, 9725344203, 9847888282,
  9969838773, 10091195755, 10211959309, 10332129521, 10451706480, 10570690276, 10689081004, 10806878762, 10924083649, 11040695767,
  11156715221, 11272142116, 11386976565, 11501218677, 11614868565, 11727926344, 11840392129, 11952266037, 12063548187, 12174238700,
  12284337696, 12393845297, 12502761625, 12611086805, 12718820960, 12825964215, 12932516694, 13038478523, 13143849826, 13248630729,
  13352821356, 13456421832, 13559432281, 13661852826, 13763683589, 13864924693, 13965576258, 14065638404, 14165111249, 14263994911,
  14362289505, 14459995145, 14557111942, 14653640007, 14749579448, 14844930371, 14939692883, 15033867093, 15127453107, 15220451028,
  15312860956, 15404682987, 15495917215, 15586563727, 15676622609, 15766093944, 15854977811, 15943274285, 16030983435, 16118105326,
  16204640018, 16290587565, 16375948015, 16460721413, 16544907796, 16628507196, 16711519639, 16793945145, 16875783727, 16957035392,
  17037700140, 17117777966, 17197268858, 17276172796, 17354489752, 17432219691, 17509362568, 17585918332, 17661886922, 17737268269,
  17812062293, 17886268906, 17959888011, 18032919500, 18105363255, 18177219147, 18248487037, 18319166777, 18389258204, 18458761146,
  18527675417, 18596000819, 18663737142, 18730884161, 18797441640, 18863409327, 18928786956, 18993574246, 19057770901, 19121376609,
  19184391043, 19246813857, 19308644688, 19369883156, 19430528862, 19490581387, 19550040292, 19608905119, 19667175388, 19724850596,
  19781930218, 19838413703, 19894300476, 19949589936, 20004281455, 20058374375, 20111868008, 20164761637, 20217054510, 20268745842,
  20319834811, 20370320556, 20420202175, 20469478723, 20518149210, 20566212595, 20613667785, 20660513630, 20706748918, 20752372370,
  20797382631, 20841778265, 20885557742, 20928719427, 20971261554, 21013185491, 21054492587, 21095184174, 21135261565, 21174726415,
  21213580526, 21251825142, 21289461488, 21326490748, 21362914112, 21398732753, 21433947825, 21468560466, 21502571769, 21535982836,
  21568794751, 21601008581, 21632625373, 21663646132, 21694071817, 21723903423, 21753141982, 21781788398, 21809843530, 21837308330,
  21864183704, 21890470566, 21916169952, 21941282683, 21965809535, 21989751293, 22013108781, 22035882747, 22058073921, 22079683015,
  22100710720, 22121157711, 22141024672, 22160312270, 22179021121, 22197151824, 22214704988, 22231681204, 22248081105, 22263905242,
  22279154053, 22293828020, 22307927605, 22321453795, 22334406557, 22346786325, 22358593514, 22369828518, 22380491711, 22390583447,
  22400104058, 22409053857, 22417433101, 22425242060, 22432480983, 22439150099, 22445249614, 22450779713, 22455740523, 22460132185,
  22463954818, 22467208519, 22469893361, 22472009358, 22473556538, 22474534906, 22474944443, 22474785107, 22474056831, 22472759524,
  22470893071, 22468457291, 22465452019, 22461877065, 22457732212, 22453017217, 22447731811, 22441876209, 22435451022, 22428455803,
  22420890164, 22412753600, 22404045577, 22394765623, 22384913144, 22374487517, 22363488639, 22351915822, 22339768343, 22327045449,
  22313746353, 22299870234, 22285416238, 22270383575, 22254771319, 22238578508, 22221804143, 22204447293, 22186506882, 22167981795,
  22148870986, 22129173258, 22108887708, 22088013165, 22066548300, 22044491739, 22021842064, 21998597808, 21974757578, 21950319809,
  21925282885, 21899645139, 21873404849, 21846560370, 21819109868, 21791051450, 21762383164, 21733103196, 21703209572, 21672699950,
  21641572236, 21609824196, 21577453391, 21544457548, 21510834057, 21476580529, 21441694155, 21406172267, 21370012045, 21333210563,
  21295764819, 21257671689, 21218927917, 21179530157, 21139474945, 21098758693, 21057377697, 21015328086, 20972605988, 20929207231,
  20885127481, 20840362236, 20794906810, 20748756323, 20701905690, 20654349604, 20606082523, 20557098649, 20507391977, 20456956118,
  20405784360, 20353869639, 20301204504, 20247781076, 20193591007, 20138625422, 20082874882, 20026329238, 19968977576, 19910808100,
  19851807973, 19791963131, 19731258001, 19669675149, 19607194757, 19543792985, 19480006848, 19415834642, 19351274635, 19286325087,
  19221045837, 19155464131, 19089485547, 19023108283, 18956326251, 18889141875, 18821553296, 18753558633, 18685155987, 18616339050,
  18547110273, 18477467695, 18407409334, 18336933189, 18266032715, 18194701282, 18122945932, 18050773792, 17978164251, 17905110450,
  17831628936, 17757712818, 17683364635, 17608606076, 17533401366, 17457743361, 17381634553, 17305082369, 17228074604, 17150608828,
  17072682573, 16994293361, 16915438672, 16836121061, 16756337978, 16676081670, 16595349481, 16514143999, 16432462535, 16350313010,
  16267682041, 16184550642, 16100926751, 16016807485, 15932283536, 15847180601, 15761578964, 15675475609, 15588867481, 15501751481,
  15414124468, 15325983257, 15237324619, 15148139375, 15058430110, 14968193452, 14877425980, 14786124223, 14694284659, 14601897521,
  14508965379, 14415484547, 14321451295, 14226861812, 14131705772, 14035985729, 13939697716, 13842837672, 13745401485, 13647384976,
  13548783896, 13449593925, 13349803744, 13249415821, 13148425613, 13046828496, 12944619765, 12841794633, 12738436001, 12634612242,
  12530142011, 12425034916, 12319270671, 12212843770, 12105763994, 11998010249, 11889576735, 11780552562, 11670836531, 11560422454,
  11449304048, 11337474868, 11224928351, 11111657812, 10997673540, 10882951365, 10767484156, 10651264589, 10534303210, 10416574330,
  10298070149, 10178801366, 10058741032, 9937938331, 9816346393, 9693936951, 9570700988, 9446629215, 9321712124, 9195960812,
  9069344355, 8941852458, 8813474566, 8684199785, 8554039410, 8422959413, 8290947921, 8157992728, 8024115559, 7889287245,
  7753442385, 7616621507, 7478798118, 7339935081, 7200058233, 7059107390, 6917117951, 6774015494, 6629821193, 6484506227,
  6338049742, 6190435797, 6041640084, 5891637090, 5740407879, 5587928776, 5434175239, 5279123496, 5122741187, 4965024223,
  4805917216, 4645388277, 4483403780, 4319927921, 4154922426, 3988347431, 3820159288, 3650312469, 3478757523, 3305452877,
  3130326527, 2953316517, 2774355639, 2593370167, 2410279175, 2224993962, 2037415641, 1847438261, 1654930251, 1459750048,
  1261734782, 1060693845, 856403283, 648589288, 436916499, 220957288, 0]

private def c172_out : List Nat :=
[0, 162852053, 325113327, 486783811, 647863492, 808352352, 968250373, 1127557533, 1286273808, 1444399171,
  1601933591, 1758877035, 1915229466, 2070990844, 2226161125, 2380740261, 2534728201, 2688124889, 2840930266, 2993144267,
  3144766824, 3295797863, 3446237305, 3596085066, 3745341057, 3894005182, 4042077339, 4189557420, 4336445311, 4482740889,
  4628444025, 4773554581, 4918072411, 5061997358, 5205329275, 5348068024, 5490213476, 5631765508, 5772724010, 5913088881,
  6052860030, 6192037372, 6330620829, 6468610332, 6606005818, 6742807232, 6879014525, 7014627656, 7149646589, 7284071295,
  7417901752, 7551137944, 7683779860, 7815827496, 7947280853, 8078139939, 8208404765, 8338075349, 8467151714, 8595633888,
  8723521904, 8850815800, 8977515620, 9103621412, 9229133228, 9354051124, 9478375161, 9602105403, 9725241918, 9847784778,
  9969734058, 10091089838, 10211852199, 10332021227, 10451597010, 10570579639, 10688969208, 10806765815, 10923969560, 11040580545,
  11156598875, 11272024655, 11386857997, 11501099011, 11614747810, 11727804508, 11840269221, 11952142066, 12063423162, 12174112629,
  12284210588, 12393717161, 12502632470, 12610956639, 12718689792, 12825832053, 12932383548, 13038344401, 13143714737, 13248494682,
  13352684360, 13456283895, 13559293411, 13661713032, 13763542880, 13864783077, 13965433744, 14065495001, 14164966966, 14263849756,
  14362143487, 14459848273, 14556964225, 14653491454, 14749430067, 14844780171, 14939541872, 15033715280, 15127300500, 15220297636,
  15312706788, 15404528052, 15495761521, 15586407283, 15676465423, 15765936025, 15854819168, 15943114926, 16030823369, 16117944562,
  16204478564, 16290425429, 16375785206, 16460557940, 16544743667, 16628342420, 16711354225, 16793779101, 16875617061, 16956868113,
  17037532256, 17117609485, 17197099789, 17276003147, 17354319532, 17432048908, 17509191231, 17585746449, 17661714502, 17737095319,
  17811888822, 17886094923, 17959713524, 18032744517, 18105187784, 18177043196, 18248310615, 18318989892, 18389080865, 18458583360,
  18527497193, 18595822165, 18663558066, 18730704672, 18797261745, 18863229034, 18928606273, 18993393182, 19057589464, 19121194808,
  19184208885, 19246631350, 19308461841, 19369699977, 19430345358, 19490397566, 19549856163, 19608720690, 19666990667, 19724665591,
  19781744936, 19838228153, 19894114666, 19949403874, 20004095148, 20058187830, 20111681234, 20164574641, 20216867301, 20268558427,
  20319647198, 20370132752, 20420014188, 20469290561, 20517960881, 20566024107, 20613479146, 20660324847, 20706559999, 20752183322,
  20797193462, 20841588983, 20885368355, 20928529941, 20971071977, 21012995830, 21054302850, 21094994368, 21135071698, 21174536494,
  21213390559, 21251635136, 21289271450, 21326300685, 21362724031, 21398542661, 21433757729, 21468370373, 21502381686, 21535792770,
  21568604709, 21600818569, 21632435399, 21663456202, 21693881938, 21723713602, 21752952225, 21781598712, 21809653922, 21837118807,
  21863994271, 21890281230, 21915980719, 21941093560, 21965620528, 21989562409, 22012920026, 22035694127, 22057885443, 22079494684,
  22100522543, 22120969693, 22140836820, 22160124589, 22178833618, 22196964504, 22214517858, 22231494269, 22247894371, 22263718715,
  22278967739, 22293641925, 22307741734, 22321268154, 22334221151, 22346601160, 22358408596, 22369643853, 22380307304, 22390399303,
  22399920183, 22408870256, 22417249779, 22425059022, 22432298235, 22438967646, 22445067462, 22450597867, 22455558988, 22459950966,
  22463773920, 22467027947, 22469713121, 22471829455, 22473376977, 22474355692, 22474765581, 22474606601, 22473878686, 22472581746,
  22470715664, 22468280260, 22465275369, 22461700800, 22457556337, 22452841737, 22447556731, 22441701534, 22435276756, 22428281951,
  22420716729, 22412580587, 22403872991, 22394593468, 22384741425, 22374316238, 22363317805, 22351745437, 22339598412, 22326875976,
  22313577342, 22299701690, 22285248165, 22270215977, 22254604200, 22238411872, 22221637995, 22204281637, 22186341722, 22167817135,
  22148706830, 22129009610, 22108724572, 22087850545, 22066386200, 22044330163, 22021681016, 21998437292, 21974597598, 21950160368,
  21925123988, 21899486789, 21873247050, 21846403126, 21818953182, 21790895326, 21762227606, 21732948208, 21703055157, 21672546112,
  21641418979, 21609671523, 21577301306, 21544306055, 21510683159, 21476430229, 21441544457, 21406023175, 21369863561, 21333062691,
  21295617563, 21257525052, 21218781903, 21179384769, 21139330186, 21098614567, 21057234207, 21015185235, 20972463779, 20929065667,
  20884986566, 20840221973, 20794767202, 20748617373, 20701767402, 20654211981, 20605945567, 20556962364, 20507256366, 20456821184,
  20405650106, 20353736068, 20301071619, 20247648880, 20193459503, 20138494613, 20082744771, 20026199828, 19968848870, 19910680100,
  19851680682, 19791836552, 19731132137, 19669550003, 19607070332, 19543669284, 19479883871, 19415712388, 19351153104, 19286204279,
  19220925752, 19155344769, 19089366909, 19022990369, 18956209060, 18889025407, 18821437551, 18753443612, 18685041689, 18616225475,
  18546997421, 18477355566, 18407297929, 18336822508, 18265922757, 18194592047, 18122837420, 18050666003, 17978057185, 17905004107,
  17831523316, 17757607921, 17683260461, 17608502626, 17533298639, 17457641357, 17381533272, 17304981811, 17227974769, 17150509717,
  17072584185, 16994195696, 16915341730, 16836024842, 16756242483, 16675986899, 16595255434, 16514050675, 16432369935, 16350221133,
  16267590888, 16184460212, 16100837045, 16016718502, 15932195277, 15847093066, 15761492152, 15675389521, 15588782116, 15501666839,
  15414040550, 15325900063, 15237242148, 15148057628, 15058349086, 14968113151, 14877346402, 14786045369, 14694206528, 14601820114,
  14508888695, 14415408586, 14321376058, 14226787298, 14131631981, 14035912662, 13939625372, 13842766052, 13745330589, 13647314803,
  13548714446, 13449525198, 13349735740, 13249348540, 13148359055, 13046762661, 12944554653, 12841730244, 12738372336, 12634549300,
  12530079793, 12424973421, 12319209900, 12212783723, 12105704671, 11997951650, 11889518860, 11780495411, 11670780103, 11560366750,
  11449249067, 11337420610, 11224874816, 11111605000, 10997621451, 10882899999, 10767433514, 10651214671, 10534254015, 10416525858,
  10298022400, 10178754340, 10058694730, 9937892752, 9816301537, 9693892818, 9570657579, 9446586530, 9321670162, 9195919573,
  9069303839, 8941812665, 8813435496, 8684161438, 8554001787, 8422922513, 8290911744, 8157957275, 8024080830, 7889253240,
  7753409104, 7616588950, 7478766284, 7339903970, 7200027845, 7059077725, 6917089009, 6773987275, 6629793697, 6484479454,
  6338023693, 6190410472, 6041615483, 5891613212, 5740384725, 5587906346, 5434153532, 5279102512, 5122720927, 4965004687,
  4805898404, 4645370188, 4483386415, 4319911279, 4154906508, 3988332237, 3820144818, 3650298723, 3478744500, 3305440577,
  3130314950, 2953305663, 2774345508, 2593360759, 2410270490, 2224986000, 2037408403, 1847431747, 1654924460, 1459744981,
  1261730439, 1060690226, 856400388, 648587116, 436915051, 220956564, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 546 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 416 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 97084110 97836700 1000000 tailC_130_1024 416 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 272670099752 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    272670099752 * 752590 ^ 80 ≤ 37 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 37 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 546, (runPrimalTours 546 130 1024 80 (gsInitList180 546)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 546) (b := 130) (epsP := 1024) (s_sub_b := 416) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 97084110) (bp := 97836700) (p := 752590) (q := 1000000)
    (D := 1000000000) (A := 272670099752) (B := 37) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 546 170 44000 5 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 376) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 546 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 375) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 546 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 374) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 546 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 374) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 546 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 546 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 546 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 546 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 546 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 546 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 546 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 546 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 162852038 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 546 W14_D_FIN W14_EPS_172 (runCone 546 w14OuterCone c172_out) = 162852038 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 162852038 D24 (1281720 * 1281720) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 546 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 546 546 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 546 546 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 546, (gsSchedUQ24_180 546 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 546 w14OuterStages = (runPrimalTours 546 172 W14_EPS_172 23 (runPrimalTours 546 171 W14_EPS_172 3 (runPrimalTours 546 170 W14_EPS_172 5 (runPrimalTours 546 130 W14_EPS_PRE 80 (gsInitList180 546))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 546 w14OuterStages = (runPrimalTours 546 172 44000 23 (runPrimalTours 546 171 44000 3 (runPrimalTours 546 170 44000 5 (runPrimalTours 546 130 1024 80 (gsInitList180 546))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 546, (runPrimalTours 546 170 44000 5 (runPrimalTours 546 130 1024 80 (gsInitList180 546))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 546, (runPrimalTours 546 171 44000 3 (runPrimalTours 546 170 44000 5 (runPrimalTours 546 130 1024 80 (gsInitList180 546)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 546 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 546) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 546) (le_refl 546)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 546) (le_refl 546)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 162852038 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 546 W14_D_FIN W14_EPS_172
            (runCone 546 w14OuterCone (gsSchedUQ24_180 546 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 546 W14_D_FIN W14_EPS_172 (runCone 546 w14OuterCone c172_out) := hmono_n
      _ = 162852038 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((162852038 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1281720 * 1281720 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
