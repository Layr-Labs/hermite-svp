import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 639` Hermite Multiplier (`gamma = 2888569 / 10000 = 288.856900`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x5 -> 171x3 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `190117105` (`gamma_exact = 288.856855 <= 288.856900`).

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
def W14_GAMMA_NUM : Nat := 2888569
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 5 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 17 W14_EPS_172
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
[0, 1611516544, 3217981312, 4819394304, 6415755520, 8007064960, 9593322624, 11174528512, 12750682624, 14321784960,
  15887835520, 17448834304, 19004781312, 20555676544, 22101520000, 23642311680, 25178051584, 26708739712, 28234376064, 29754960640,
  31270493440, 32780974464, 34286403712, 35786781184, 37282106880, 38772380800, 40257602944, 41737773312, 43212891904, 44682958720,
  46147973760, 47607937024, 49062848512, 50512708224, 51957516160, 53397272320, 54831976704, 56261629312, 57686230144, 59105779200,
  60520276480, 61929721984, 63334115712, 64733457664, 66127747840, 67516986240, 68901172864, 70280307712, 71654390784, 73023422080,
  74387401600, 75746329344, 77100205312, 78449029504, 79792801920, 81131522560, 82465191424, 83793808512, 85117373824, 86435887360,
  87749349120, 89057759104, 90361117312, 91659423744, 92952678400, 94240881280, 95524032384, 96802131712, 98075179264, 99343175040,
  100606119040, 101864011264, 103116851712, 104364640384, 105607377280, 106845062400, 108077695744, 109305277312, 110527807104, 111745285120,
  112957711360, 114165085824, 115367408512, 116564679424, 117756898560, 118944065920, 120126181504, 121303245312, 122475257344, 123642217600,
  124804126080, 125960982784, 127112787712, 128259540864, 129401242240, 130537891840, 131669489664, 132796035712, 133917529984, 135033972480,
  136145363200, 137251702144, 138352989312, 139449224704, 140540408320, 141626540160, 142707620224, 143783648512, 144854625024, 145920549760,
  146981422720, 148037243904, 149088013312, 150133730944, 151174396800, 152210010880, 153240573184, 154266083712, 155286542464, 156301949440,
  157312304640, 158317608064, 159317859712, 160313059584, 161303207680, 162288304000, 163268348544, 164243341312, 165213282304, 166178171520,
  167138008960, 168092794624, 169042528512, 169987210624, 170926840960, 171861419520, 172790946304, 173715421312, 174634844544, 175549216000,
  176458535680, 177362803584, 178262019712, 179156184064, 180045296640, 180929357440, 181808366464, 182682323712, 183551229184, 184415082880,
  185273884800, 186127634944, 186976333312, 187819979904, 188658574720, 189492117760, 190320609024, 191144048512, 191962436224, 192775772160,
  193584056320, 194387288704, 195185469312, 195978598144, 196766675200, 197549700480, 198327673984, 199100595712, 199868465664, 200631283840,
  201389050240, 202141764864, 202889427712, 203632038784, 204369598080, 205102105600, 205829561344, 206551965312, 207269317504, 207981617920,
  208688866560, 209391063424, 210088208512, 210780301824, 211467343360, 212149333120, 212826271104, 213498157312, 214164991744, 214826774400,
  215483505280, 216135184384, 216781811712, 217423387264, 218059911040, 218691383040, 219317803264, 219939171712, 220555488384, 221166753280,
  221772966400, 222374127744, 222970237312, 223561295104, 224147301120, 224728255360, 225304157824, 225875008512, 226440807424, 227001554560,
  227557249920, 228107893504, 228653485312, 229194025344, 229729513600, 230259950080, 230785334784, 231305667712, 231820948864, 232331178240,
  232836355840, 233336481664, 233831555712, 234321577984, 234806548480, 235286467200, 235761334144, 236231149312, 236695912704, 237155624320,
  237610284160, 238059892224, 238504448512, 238943953024, 239378405760, 239807806720, 240232155904, 240651453312, 241065698944, 241474892800,
  241879034880, 242278125184, 242672163712, 243061150464, 243445085440, 243823968640, 244197800064, 244566579712, 244930307584, 245288983680,
  245642608000, 245991180544, 246334701312, 246673170304, 247006587520, 247334952960, 247658266624, 247976528512, 248289738624, 248597896960,
  248901003520, 249199058304, 249492061312, 249780012544, 250062912000, 250340759680, 250613555584, 250881299712, 251143992064, 251401632640,
  251654221440, 251901758464, 252144243712, 252381677184, 252614058880, 252841388800, 253063666944, 253280893312, 253493067904, 253700190720,
  253902261760, 254099281024, 254291248512, 254478164224, 254660028160, 254836840320, 255008600704, 255175309312, 255336966144, 255493571200,
  255645124480, 255791625984, 255933075712, 256069473664, 256200819840, 256327114240, 256448356864, 256564547712, 256675686784, 256781774080,
  256882809600, 256978793344, 257069725312, 257155605504, 257236433920, 257312210560, 257382935424, 257448608512, 257509229824, 257564799360,
  257615317120, 257660783104, 257701197312, 257736559744, 257766870400, 257792129280, 257812336384, 257827491712, 257837595264, 257842647040,
  257842647040, 257837595264, 257827491712, 257812336384, 257792129280, 257766870400, 257736559744, 257701197312, 257660783104, 257615317120,
  257564799360, 257509229824, 257448608512, 257382935424, 257312210560, 257236433920, 257155605504, 257069725312, 256978793344, 256882809600,
  256781774080, 256675686784, 256564547712, 256448356864, 256327114240, 256200819840, 256069473664, 255933075712, 255791625984, 255645124480,
  255493571200, 255336966144, 255175309312, 255008600704, 254836840320, 254660028160, 254478164224, 254291248512, 254099281024, 253902261760,
  253700190720, 253493067904, 253280893312, 253063666944, 252841388800, 252614058880, 252381677184, 252144243712, 251901758464, 251654221440,
  251401632640, 251143992064, 250881299712, 250613555584, 250340759680, 250062912000, 249780012544, 249492061312, 249199058304, 248901003520,
  248597896960, 248289738624, 247976528512, 247658266624, 247334952960, 247006587520, 246673170304, 246334701312, 245991180544, 245642608000,
  245288983680, 244930307584, 244566579712, 244197800064, 243823968640, 243445085440, 243061150464, 242672163712, 242278125184, 241879034880,
  241474892800, 241065698944, 240651453312, 240232155904, 239807806720, 239378405760, 238943953024, 238504448512, 238059892224, 237610284160,
  237155624320, 236695912704, 236231149312, 235761334144, 235286467200, 234806548480, 234321577984, 233831555712, 233336481664, 232836355840,
  232331178240, 231820948864, 231305667712, 230785334784, 230259950080, 229729513600, 229194025344, 228653485312, 228107893504, 227557249920,
  227001554560, 226440807424, 225875008512, 225304157824, 224728255360, 224147301120, 223561295104, 222970237312, 222374127744, 221772966400,
  221166753280, 220555488384, 219939171712, 219317803264, 218691383040, 218059911040, 217423387264, 216781811712, 216135184384, 215483505280,
  214826774400, 214164991744, 213498157312, 212826271104, 212149333120, 211467343360, 210780301824, 210088208512, 209391063424, 208688866560,
  207981617920, 207269317504, 206551965312, 205829561344, 205102105600, 204369598080, 203632038784, 202889427712, 202141764864, 201389050240,
  200631283840, 199868465664, 199100595712, 198327673984, 197549700480, 196766675200, 195978598144, 195185469312, 194387288704, 193584056320,
  192775772160, 191962436224, 191144048512, 190320609024, 189492117760, 188658574720, 187819979904, 186976333312, 186127634944, 185273884800,
  184415082880, 183551229184, 182682323712, 181808366464, 180929357440, 180045296640, 179156184064, 178262019712, 177362803584, 176458535680,
  175549216000, 174634844544, 173715421312, 172790946304, 171861419520, 170926840960, 169987210624, 169042528512, 168092794624, 167138008960,
  166178171520, 165213282304, 164243341312, 163268348544, 162288304000, 161303207680, 160313059584, 159317859712, 158317608064, 157312304640,
  156301949440, 155286542464, 154266083712, 153240573184, 152210010880, 151174396800, 150133730944, 149088013312, 148037243904, 146981422720,
  145920549760, 144854625024, 143783648512, 142707620224, 141626540160, 140540408320, 139449224704, 138352989312, 137251702144, 136145363200,
  135033972480, 133917529984, 132796035712, 131669489664, 130537891840, 129401242240, 128259540864, 127112787712, 125960982784, 124804126080,
  123642217600, 122475257344, 121303245312, 120126181504, 118944065920, 117756898560, 116564679424, 115367408512, 114165085824, 112957711360,
  111745285120, 110527807104, 109305277312, 108077695744, 106845062400, 105607377280, 104364640384, 103116851712, 101864011264, 100606119040,
  99343175040, 98075179264, 96802131712, 95524032384, 94240881280, 92952678400, 91659423744, 90361117312, 89057759104, 87749349120,
  86435887360, 85117373824, 83793808512, 82465191424, 81131522560, 79792801920, 78449029504, 77100205312, 75746329344, 74387401600,
  73023422080, 71654390784, 70280307712, 68901172864, 67516986240, 66127747840, 64733457664, 63334115712, 61929721984, 60520276480,
  59105779200, 57686230144, 56261629312, 54831976704, 53397272320, 51957516160, 50512708224, 49062848512, 47607937024, 46147973760,
  44682958720, 43212891904, 41737773312, 40257602944, 38772380800, 37282106880, 35786781184, 34286403712, 32780974464, 31270493440,
  29754960640, 28234376064, 26708739712, 25178051584, 23642311680, 22101520000, 20555676544, 19004781312, 17448834304, 15887835520,
  14321784960, 12750682624, 11174528512, 9593322624, 8007064960, 6415755520, 4819394304, 3217981312, 1611516544, 0]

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
[0, 230415335, 460111202, 689087601, 917344531, 1144881991, 1371699980, 1597798498, 1823177544, 2047837116,
  2271777213, 2494997833, 2717498975, 2939280636, 3160342815, 3380685509, 3600308716, 3819212434, 4037396660, 4254861392,
  4471606626, 4687632360, 4902938591, 5117525316, 5331392532, 5544540235, 5756968423, 5968677092, 6179666239, 6389935861,
  6599485954, 6808316515, 7016427541, 7223819029, 7430490975, 7636443376, 7841676229, 8046189531, 8249983279, 8453057470,
  8655412102, 8857047171, 9057962676, 9258158613, 9457634981, 9656391777, 9854428999, 10051746646, 10248344716, 10444223207,
  10639382119, 10833821450, 11027541199, 11220541366, 11412821951, 11604382954, 11795224374, 11985346212, 12174748469, 12363431146,
  12551394243, 12738637763, 12925161707, 13110966077, 13296050875, 13480416104, 13664061766, 13846987865, 14029194404, 14210681387,
  14391448817, 14571496699, 14750825038, 14929433838, 15107323104, 15284492842, 15460943057, 15636673755, 15811684942, 15985976624,
  16159548808, 16332401500, 16504534707, 16675948437, 16846642696, 17016617492, 17185872833, 17354408727, 17522225181, 17689322203,
  17855699801, 18021357983, 18186296758, 18350516133, 18514016117, 18676796717, 18838857942, 19000199799, 19160822296, 19320725441,
  19479909241, 19638373703, 19796118834, 19953144640, 20109451128, 20265038304, 20419906173, 20574054740, 20727484009, 20880193984,
  21032184669, 21183456065, 21334008175, 21483840999, 21632954537, 21781348788, 21929023750, 22075979420, 22222215793, 22367732864,
  22512530625, 22656609068, 22799968183, 22942607957, 23084528377, 23225729428, 23366211093, 23505973355, 23645016196, 23783339595,
  23920943533, 24057827988, 24193992939, 24329438365, 24464164243, 24598170551, 24731457266, 24864024366, 24995871828, 25126999630,
  25257407751, 25387096168, 25516064861, 25644313809, 25771842992, 25898652391, 26024741987, 26150111762, 26274761700, 26398691784,
  26521901999, 26644392332, 26766162769, 26887213298, 27007543909, 27127154592, 27246045339, 27364216143, 27481666998, 27598397900,
  27714408846, 27829699834, 27944270864, 28058121937, 28171253055, 28283664223, 28395355446, 28506326731, 28616578087, 28726109524,
  28834921053, 28943012688, 29050384444, 29157036337, 29262968384, 29368180604, 29472673018, 29576445648, 29679498517, 29781831650,
  29883445072, 29984338811, 30084512895, 30183967353, 30282702216, 30380717515, 30478013283, 30574589553, 30670446361, 30765583741,
  30860001729, 30953700362, 31046679678, 31138939715, 31230480511, 31321302106, 31411404539, 31500787849, 31589452077, 31677397262,
  31764623444, 31851130663, 31936918958, 32021988369, 32106338935, 32189970694, 32272883684, 32355077943, 32436553506, 32517310408,
  32597348684, 32676668367, 32755269488, 32833152077, 32910316163, 32986761771, 33062488927, 33137497653, 33211787969, 33285359893,
  33358213440, 33430348622, 33501765448, 33572463924, 33642444053, 33711705834, 33780249261, 33848074326, 33915181016, 33981569313,
  34047239194, 34112190631, 34176423591, 34239938036, 34302733921, 34364811194, 34426169798, 34486809668, 34546730732, 34605932910,
  34664416113, 34722180245, 34779225199, 34835550859, 34891157099, 34946043782, 35000210759, 35053657869, 35106384937, 35158391774,
  35209678176, 35260243923, 35310088776, 35359212516, 35407614940, 35455295864, 35502255119, 35548492553, 35594008029, 35638801431,
  35682872654, 35726221607, 35768848214, 35810752413, 35851934155, 35892393405, 35932130141, 35971144353, 36009436043, 36047005224,
  36083851922, 36119976172, 36155378022, 36190057528, 36224014756, 36257249783, 36289762693, 36321553580, 36352622546, 36382969701,
  36412595162, 36441499054, 36469681509, 36497142666, 36523882669, 36549901668, 36575199819, 36599777284, 36623634228, 36646770821,
  36669187237, 36690883654, 36711860254, 36732117226, 36751654773, 36770473098, 36788572405, 36805952900, 36822614789, 36838558278,
  36853783574, 36868290881, 36882080409, 36895152366, 36907506958, 36919144388, 36930064858, 36940268564, 36949755702, 36958526463,
  36966581034, 36973919598, 36980542333, 36986449413, 36991641006, 36996117274, 36999878374, 37002924455, 37005255663, 37006872137,
  37007774008, 37007961399, 37007434423, 37006193184, 37004237778, 37001568290, 36998184794, 36994087352, 36989276016, 36983750827,
  36977511812, 36970558985, 36962892346, 36954511884, 36945417574, 36935609372, 36925087221, 36913851047, 36901900757, 36889236244,
  36875857379, 36861764018, 36846955994, 36831433121, 36815195193, 36798241980, 36780573230, 36762188668, 36743087994, 36723270882,
  36702736980, 36681485909, 36659517260, 36636830595, 36613425447, 36589301315, 36564457666, 36538893930, 36512609501, 36485603734,
  36457875944, 36429425405, 36400251346, 36370352949, 36339729349, 36308379629, 36276302819, 36243497889, 36209963751, 36175699251,
  36140703166, 36104974200, 36068510979, 36031312044, 35993375843, 35954700725, 35915284930, 35875126575, 35834223644, 35792573967,
  35750175201, 35707024790, 35663124857, 35618477570, 35573084977, 35526948965, 35480071466, 35432454376, 35384100274, 35335010379,
  35285186516, 35234630475, 35183344009, 35131328831, 35078586620, 35025119015, 34970927619, 34916013952, 34860379541, 34804025877,
  34746954413, 34689166563, 34630663704, 34571447126, 34511518131, 34450877981, 34389527901, 34327469076, 34264702603, 34201229590,
  34137051106, 34072168181, 34006581805, 33940292929, 33873302463, 33805611278, 33737220151, 33668129871, 33598341186, 33527854804,
  33456671391, 33384791571, 33312216601, 33238948254, 33164986894, 33090332957, 33014986720, 32938948415, 32862218347, 32784796657,
  32706683440, 32627879476, 32548384761, 32468199243, 32387322822, 32305755350, 32223496629, 32140546411, 32056904530, 31972570635,
  31887544322, 31801825136, 31715412704, 31628306460, 31540505783, 31452010137, 31362818785, 31272931373, 31182347189, 31091065310,
  30999084751, 30906404462, 30813023329, 30718940331, 30624154219, 30528663672, 30432467300, 30335563640, 30237951326, 30139628742,
  30040594192, 29940845900, 29840382272, 29739201500, 29637301288, 29534679670, 29431334491, 29327263327, 29222463971, 29116933772,
  29010670370, 28903670852, 28795932489, 28687452354, 28578227380, 28468254403, 28357530095, 28246050959, 28133813379, 28020813584,
  27907047646, 27792511482, 27677200794, 27561111284, 27444238263, 27326576833, 27208121876, 27088868037, 26968809709, 26847941023,
  26726255819, 26603747635, 26480409680, 26356234896, 26231215727, 26105344198, 25978611882, 25851009850, 25722528621, 25593158107,
  25462887540, 25331705422, 25199599335, 25066555872, 24932560483, 24797597272, 24661648752, 24524695482, 24386715618, 24247684249,
  24107571678, 23966983459, 23825927514, 23684390464, 23542353325, 23399824038, 23256799722, 23113371073, 22969363790, 22824858160,
  22679851170, 22534339768, 22388320858, 22241791303, 22094747920, 21947187484, 21799100819, 21650490513, 21501353197, 21351685455,
  21201483819, 21050744770, 20899458545, 20747627717, 20595248605, 20442317483, 20288830542, 20134777461, 19980160799, 19824976592,
  19669220785, 19512889269, 19355977868, 19198482340, 19040398368, 18881714639, 18722433625, 18562550788, 18402061509, 18240961088,
  18079244744, 17916995383, 17754281383, 17590921406, 17426925064, 17262272078, 17096956947, 16930989459, 16764348526, 16597028355,
  16429118062, 16260516455, 16091217353, 15921214480, 15750501398, 15579071552, 15406918265, 15234051834, 15060448096, 14886099930,
  14711000020, 14535158921, 14358550952, 14181168324, 14003021745, 13824084277, 13644405113, 13463937394, 13282652864, 13100542518,
  12917597078, 12733807048, 12549183538, 12363695637, 12177333063, 11990085276, 11801941395, 11612912732, 11422965273, 11232087161,
  11040266208, 10847524156, 10653831855, 10459123922, 10263440905, 10066756332, 9869033088, 9670297032, 9470488004, 9269641428,
  9067682909, 8864633647, 8660464852, 8455155700, 8248690281, 8041044322, 7832192346, 7622115455, 7410790015, 7198191527,
  6984296266, 6769071921, 6552514456, 6334568540, 6115202344, 5894382310, 5672072704, 5448235331, 5222830411, 4995814389,
  4767141840, 4536763425, 4304637698, 4070692795, 3834866918, 3597093038, 3357297633, 3115400014, 2871311756, 2624934297,
  2376162077, 2124864001, 1870899104, 1614105284, 1354292955, 1091239596, 824673547, 554263030, 279587578, 0]

private def eVec130 : List Nat :=
[0, 6735498, 13456465, 20162763, 26854255, 33530803, 40192272, 46838526, 53469430, 60084850,
  66684652, 73268704, 79836873, 86389029, 92925039, 99444774, 105948105, 112434902, 118905038, 125358386,
  131794818, 138214208, 144616432, 151001365, 157368883, 163718862, 170051181, 176365717, 182662349, 188940957,
  195201422, 201443624, 207667445, 213872768, 220059476, 226227453, 232376583, 238506752, 244617846, 250709752,
  256782357, 262835550, 268869220, 274883256, 280877549, 286851991, 292806472, 298740887, 304655128, 310549089,
  316422666, 322275755, 328108250, 333920051, 339711054, 345481159, 351230264, 356958270, 362665078, 368350589,
  374014707, 379657333, 385278373, 390877730, 396455310, 402011019, 407544765, 413056454, 418545996, 424013300,
  429458275, 434880833, 440280884, 445658341, 451013118, 456345127, 461654284, 466940503, 472203701, 477443795,
  482660701, 487854340, 493024628, 498171488, 503294838, 508394601, 513470698, 518523053, 523551588, 528556230,
  533536902, 538493531, 543426043, 548334366, 553218428, 558078158, 562913486, 567724342, 572510658, 577272365,
  582009396, 586721685, 591409165, 596071773, 600709444, 605322113, 609909720, 614472200, 619009494, 623521541,
  628008280, 632469654, 636905603, 641316070, 645700999, 650060333, 654394017, 658701997, 662984218, 667240627,
  671471173, 675675803, 679854467, 684007114, 688133695, 692234161, 696308464, 700356558, 704378395, 708373929,
  712343117, 716285913, 720202274, 724092158, 727955522, 731792326, 735602528, 739386090, 743142972, 746873136,
  750576546, 754253163, 757902953, 761525881, 765121912, 768691013, 772233152, 775748295, 779236413, 782697474,
  786131450, 789538312, 792918030, 796270579, 799595932, 802894063, 806164946, 809408559, 812624878, 815813879,
  818975542, 822109844, 825216767, 828296289, 831348393, 834373061, 837370275, 840340018, 843282276, 846197032,
  849084274, 851943986, 854776158, 857580775, 860357828, 863107306, 865829199, 868523498, 871190195, 873829282,
  876440752, 879024600, 881580819, 884109406, 886610356, 889083665, 891529332, 893947355, 896337732, 898700463,
  901035549, 903342989, 905622787, 907874943, 910099462, 912296347, 914465602, 916607233, 918721244, 920807643,
  922866436, 924897632, 926901237, 928877263, 930825717, 932746610, 934639954, 936505760, 938344039, 940154806,
  941938072, 943693853, 945422162, 947123016, 948796429, 950442419, 952061003, 953652197, 955216021, 956752493,
  958261632, 959743459, 961197994, 962625259, 964025274, 965398062, 966743646, 968062049, 969353295, 970617409,
  971854415, 973064339, 974247207, 975403046, 976531882, 977633743, 978708657, 979756653, 980777760, 981772007,
  982739425, 983680043, 984593894, 985481008, 986341419, 987175157, 987982256, 988762749, 989516671, 990244056,
  990944938, 991619352, 992267335, 992888922, 993484152, 994053064, 994595696, 995112089, 995602285, 996066327,
  996504257, 996916120, 997301960, 997661824, 997995759, 998303811, 998586030, 998842464, 999073164, 999278179,
  999457563, 999611365, 999739640, 999842441, 999919822, 999971839, 999998546, 1000000000, 999976258, 999927377,
  999853415, 999754432, 999630486, 999481637, 999307945, 999109472, 998886278, 998638427, 998365980, 998069000,
  997747551, 997401696, 997031501, 996637030, 996218348, 995775521, 995308616, 994817698, 994302835, 993764094,
  993201543, 992615250, 992005283, 991371712, 990714605, 990034032, 989330063, 988602768, 987852217, 987078482,
  986281632, 985461740, 984618877, 983753114, 982864525, 981953181, 981019154, 980062519, 979083347, 978081712,
  977057688, 976011347, 974942764, 973852014, 972739169, 971604305, 970447496, 969268816, 968068341, 966846146,
  965602305, 964336895, 963049989, 961741664, 960411996, 959061060, 957688931, 956295687, 954881402, 953446153,
  951990016, 950513067, 949015382, 947497038, 945958112, 944398679, 942818816, 941218599, 939598106, 937957412,
  936296594, 934615730, 932914894, 931194165, 929453619, 927693332, 925913380, 924113842, 922294792, 920456308,
  918598467, 916721344, 914825017, 912909561, 910975054, 909021571, 907049189, 905057984, 903048032, 901019410,
  898972193, 896906458, 894822281, 892719737, 890598903, 888459853, 886302664, 884127411, 881934170, 879723017,
  877494025, 875247271, 872982891, 870701021, 868401796, 866085348, 863751810, 861401315, 859033991, 856649969,
  854249377, 851832343, 849398993, 846949452, 844483846, 842002297, 839504928, 836991862, 834463218, 831919117,
  829359677, 826785017, 824195253, 821590502, 818970879, 816336498, 813687474, 811023918, 808345942, 805653658,
  802947174, 800226602, 797492048, 794743621, 791981428, 789205573, 786416163, 783613301, 780797090, 777967635,
  775125036, 772269395, 769400811, 766519386, 763625216, 760718401, 757799037, 754867222, 751923050, 748966617,
  745998018, 743017345, 740024692, 737020151, 734003814, 730975770, 727936111, 724884925, 721822301, 718748327,
  715663091, 712566678, 709459176, 706340669, 703211242, 700070979, 696919964, 693758278, 690586005, 687403225,
  684210019, 681006469, 677792652, 674568648, 671334536, 668090394, 664836297, 661572324, 658298549, 655015049,
  651721898, 648419171, 645106940, 641785280, 638454263, 635113960, 631764443, 628405783, 625038051, 621661315,
  618275646, 614881112, 611477782, 608065722, 604645000, 601215684, 597777837, 594331528, 590876820, 587413778,
  583942466, 580462948, 576975287, 573479546, 569975787, 566464071, 562944460, 559417014, 555881794, 552338859,
  548788269, 545230083, 541664359, 538091155, 534510529, 530922537, 527327237, 523724684, 520114935, 516498045,
  512874068, 509243060, 505605074, 501960164, 498308383, 494649784, 490984420, 487312342, 483633603, 479948253,
  476256344, 472564435, 468872526, 465180617, 461488708, 457796799, 454104890, 450412981, 446721072, 443029163,
  439337254, 435645345, 431953436, 428261527, 424569618, 420877709, 417185800, 413493891, 409801982, 406110073,
  402418164, 398726255, 395034346, 391342437, 387650528, 383958619, 380266710, 376574801, 372882892, 369190983,
  365499074, 361807165, 358115256, 354423347, 350731438, 347039529, 343347620, 339655711, 335963802, 332271893,
  328579984, 324888075, 321196166, 317504257, 313812348, 310120439, 306428530, 302736620, 299044710, 295352800,
  291660890, 287968980, 284277070, 280585160, 276893250, 273201340, 269509430, 265817520, 262125610, 258433700,
  254741790, 251049880, 247357970, 243666060, 239974150, 236282240, 232590330, 228898420, 225206510, 221514600,
  217822690, 214130780, 210438870, 206746960, 203055050, 199363140, 195671230, 191979320, 188287410, 184595500,
  180903590, 177211680, 173519770, 169827860, 166135950, 162444040, 158752130, 155060220, 151368310, 147676400,
  143984490, 140292580, 136600670, 132908760, 129216850, 125524940, 121833030, 118141120, 114449210, 110757300,
  107065390, 103373480, 99681570, 95989660, 92297750, 88605840, 84913930, 81222020, 77530110, 73838200,
  70146290, 66454380, 62762470, 59070560, 55378650, 51686740, 47994830, 44302920, 40611010, 36919100,
  33227190, 29535280, 25843370, 22151460, 18459550, 14767640, 11075730, 7383820, 3691910, 0]

private def u130 : List Nat :=
[0, 230415336, 460111203, 689087602, 917344532, 1144881992, 1371699981, 1597798499, 1823177545, 2047837117,
  2271777214, 2494997834, 2717498976, 2939280637, 3160342816, 3380685510, 3600308717, 3819212435, 4037396661, 4254861393,
  4471606627, 4687632361, 4902938593, 5117525318, 5331392534, 5544540237, 5756968425, 5968677094, 6179666241, 6389935863,
  6599485956, 6808316517, 7016427543, 7223819031, 7430490977, 7636443378, 7841676231, 8046189533, 8249983281, 8453057472,
  8655412104, 8857047173, 9057962678, 9258158615, 9457634983, 9656391780, 9854429002, 10051746649, 10248344719, 10444223210,
  10639382122, 10833821453, 11027541202, 11220541369, 11412821954, 11604382957, 11795224377, 11985346215, 12174748472, 12363431149,
  12551394246, 12738637766, 12925161710, 13110966080, 13296050878, 13480416107, 13664061769, 13846987868, 14029194407, 14210681390,
  14391448821, 14571496703, 14750825042, 14929433842, 15107323108, 15284492846, 15460943061, 15636673759, 15811684946, 15985976628,
  16159548812, 16332401504, 16504534711, 16675948441, 16846642700, 17016617496, 17185872837, 17354408731, 17522225185, 17689322207,
  17855699805, 18021357987, 18186296762, 18350516137, 18514016121, 18676796721, 18838857946, 19000199803, 19160822301, 19320725446,
  19479909246, 19638373708, 19796118839, 19953144645, 20109451133, 20265038309, 20419906178, 20574054745, 20727484014, 20880193989,
  21032184674, 21183456070, 21334008180, 21483841004, 21632954542, 21781348793, 21929023755, 22075979425, 22222215798, 22367732869,
  22512530630, 22656609073, 22799968188, 22942607962, 23084528382, 23225729433, 23366211098, 23505973360, 23645016201, 23783339600,
  23920943538, 24057827994, 24193992945, 24329438371, 24464164249, 24598170557, 24731457272, 24864024372, 24995871834, 25126999636,
  25257407757, 25387096174, 25516064867, 25644313815, 25771842998, 25898652397, 26024741993, 26150111768, 26274761706, 26398691790,
  26521902005, 26644392338, 26766162775, 26887213304, 27007543915, 27127154598, 27246045345, 27364216149, 27481667004, 27598397906,
  27714408852, 27829699840, 27944270870, 28058121943, 28171253061, 28283664229, 28395355452, 28506326737, 28616578093, 28726109530,
  28834921059, 28943012694, 29050384450, 29157036344, 29262968391, 29368180611, 29472673025, 29576445655, 29679498524, 29781831657,
  29883445079, 29984338818, 30084512902, 30183967360, 30282702223, 30380717522, 30478013290, 30574589560, 30670446368, 30765583748,
  30860001736, 30953700369, 31046679685, 31138939722, 31230480518, 31321302113, 31411404546, 31500787856, 31589452084, 31677397269,
  31764623451, 31851130670, 31936918965, 32021988376, 32106338942, 32189970701, 32272883691, 32355077950, 32436553513, 32517310415,
  32597348691, 32676668374, 32755269495, 32833152084, 32910316170, 32986761778, 33062488934, 33137497660, 33211787976, 33285359900,
  33358213447, 33430348629, 33501765455, 33572463931, 33642444060, 33711705841, 33780249268, 33848074333, 33915181023, 33981569320,
  34047239201, 34112190638, 34176423598, 34239938043, 34302733928, 34364811201, 34426169805, 34486809675, 34546730739, 34605932917,
  34664416120, 34722180252, 34779225206, 34835550866, 34891157106, 34946043789, 35000210766, 35053657876, 35106384944, 35158391781,
  35209678183, 35260243930, 35310088783, 35359212523, 35407614947, 35455295871, 35502255126, 35548492560, 35594008036, 35638801438,
  35682872661, 35726221614, 35768848221, 35810752420, 35851934162, 35892393412, 35932130148, 35971144360, 36009436050, 36047005231,
  36083851929, 36119976179, 36155378029, 36190057535, 36224014763, 36257249790, 36289762700, 36321553587, 36352622553, 36382969708,
  36412595169, 36441499061, 36469681516, 36497142673, 36523882676, 36549901675, 36575199826, 36599777291, 36623634235, 36646770828,
  36669187244, 36690883661, 36711860261, 36732117233, 36751654780, 36770473105, 36788572412, 36805952907, 36822614796, 36838558285,
  36853783581, 36868290888, 36882080416, 36895152373, 36907506965, 36919144395, 36930064865, 36940268571, 36949755709, 36958526470,
  36966581041, 36973919605, 36980542340, 36986449420, 36991641013, 36996117281, 36999878381, 37002924462, 37005255670, 37006872144,
  37007774015, 37007961406, 37007434430, 37006193191, 37004237785, 37001568297, 36998184801, 36994087359, 36989276023, 36983750834,
  36977511819, 36970558992, 36962892353, 36954511891, 36945417581, 36935609379, 36925087228, 36913851054, 36901900764, 36889236251,
  36875857386, 36861764025, 36846956001, 36831433128, 36815195200, 36798241987, 36780573237, 36762188675, 36743088001, 36723270889,
  36702736987, 36681485916, 36659517267, 36636830602, 36613425454, 36589301322, 36564457673, 36538893937, 36512609508, 36485603741,
  36457875951, 36429425412, 36400251353, 36370352956, 36339729356, 36308379636, 36276302826, 36243497896, 36209963758, 36175699258,
  36140703173, 36104974207, 36068510986, 36031312051, 35993375850, 35954700732, 35915284937, 35875126582, 35834223651, 35792573974,
  35750175208, 35707024797, 35663124864, 35618477577, 35573084984, 35526948972, 35480071473, 35432454383, 35384100281, 35335010385,
  35285186522, 35234630481, 35183344015, 35131328837, 35078586626, 35025119021, 34970927625, 34916013958, 34860379547, 34804025883,
  34746954419, 34689166569, 34630663710, 34571447132, 34511518137, 34450877987, 34389527907, 34327469082, 34264702609, 34201229596,
  34137051112, 34072168187, 34006581811, 33940292935, 33873302469, 33805611284, 33737220157, 33668129877, 33598341192, 33527854810,
  33456671397, 33384791577, 33312216607, 33238948260, 33164986900, 33090332963, 33014986726, 32938948421, 32862218353, 32784796663,
  32706683446, 32627879482, 32548384767, 32468199249, 32387322828, 32305755356, 32223496635, 32140546417, 32056904536, 31972570641,
  31887544328, 31801825141, 31715412709, 31628306465, 31540505788, 31452010142, 31362818790, 31272931378, 31182347194, 31091065315,
  30999084756, 30906404467, 30813023334, 30718940336, 30624154224, 30528663677, 30432467305, 30335563645, 30237951331, 30139628747,
  30040594197, 29940845905, 29840382277, 29739201505, 29637301293, 29534679675, 29431334496, 29327263332, 29222463976, 29116933777,
  29010670375, 28903670857, 28795932494, 28687452359, 28578227385, 28468254408, 28357530100, 28246050964, 28133813384, 28020813589,
  27907047651, 27792511487, 27677200799, 27561111289, 27444238267, 27326576837, 27208121880, 27088868041, 26968809713, 26847941027,
  26726255823, 26603747639, 26480409684, 26356234900, 26231215731, 26105344202, 25978611886, 25851009854, 25722528625, 25593158111,
  25462887544, 25331705426, 25199599339, 25066555876, 24932560487, 24797597276, 24661648756, 24524695486, 24386715622, 24247684253,
  24107571682, 23966983463, 23825927518, 23684390468, 23542353329, 23399824042, 23256799726, 23113371077, 22969363794, 22824858164,
  22679851174, 22534339772, 22388320862, 22241791306, 22094747923, 21947187487, 21799100822, 21650490516, 21501353200, 21351685458,
  21201483822, 21050744773, 20899458548, 20747627720, 20595248608, 20442317486, 20288830545, 20134777464, 19980160802, 19824976595,
  19669220788, 19512889272, 19355977871, 19198482343, 19040398371, 18881714642, 18722433628, 18562550791, 18402061512, 18240961091,
  18079244747, 17916995386, 17754281386, 17590921409, 17426925067, 17262272081, 17096956950, 16930989462, 16764348529, 16597028358,
  16429118065, 16260516458, 16091217355, 15921214482, 15750501400, 15579071554, 15406918267, 15234051836, 15060448098, 14886099932,
  14711000022, 14535158923, 14358550954, 14181168326, 14003021747, 13824084279, 13644405115, 13463937396, 13282652866, 13100542520,
  12917597080, 12733807050, 12549183540, 12363695639, 12177333065, 11990085278, 11801941397, 11612912734, 11422965275, 11232087163,
  11040266210, 10847524158, 10653831857, 10459123924, 10263440907, 10066756334, 9869033090, 9670297034, 9470488006, 9269641430,
  9067682911, 8864633648, 8660464853, 8455155701, 8248690282, 8041044323, 7832192347, 7622115456, 7410790016, 7198191528,
  6984296267, 6769071922, 6552514457, 6334568541, 6115202345, 5894382311, 5672072705, 5448235332, 5222830412, 4995814390,
  4767141841, 4536763426, 4304637699, 4070692796, 3834866919, 3597093039, 3357297634, 3115400015, 2871311757, 2624934298,
  2376162078, 2124864002, 1870899105, 1614105285, 1354292956, 1091239597, 824673548, 554263031, 279587579, 0]

private def c169_out : List Nat :=
[0, 208867272, 417098710, 624694029, 831652944, 1037975170, 1243660422, 1448708415, 1653118863, 1856891481,
  2060025985, 2262522089, 2464379509, 2665597961, 2866177161, 3066116825, 3265416670, 3464076413, 3662095773, 3859474467,
  4056212216, 4252308739, 4447763756, 4642576989, 4836748160, 5030276992, 5223163209, 5415406536, 5607006698, 5797963423,
  5988276437, 6177945470, 6366970252, 6555350513, 6743085986, 6930176404, 7116621501, 7302421012, 7487574675, 7672082227,
  7855943408, 8039157958, 8221725619, 8403646134, 8584919247, 8765544704, 8945522252, 9124851640, 9303532617, 9481564934,
  9658948344, 9835682601, 10011767460, 10187202677, 10361988011, 10536123222, 10709608070, 10882442317, 11054625728, 11226158067,
  11397039101, 11567268597, 11736846324, 11905772053, 12074045556, 12241666605, 12408634975, 12574950441, 12740612780, 12905621770,
  13069977190, 13233678820, 13396726442, 13559119838, 13720858792, 13881943088, 14042372512, 14202146851, 14361265892, 14519729424,
  14677537236, 14834689118, 14991184862, 15147024259, 15302207102, 15456733183, 15610602297, 15763814238, 15916368800, 16068265779,
  16219504971, 16370086171, 16520009176, 16669273783, 16817879788, 16965826987, 17113115178, 17259744157, 17405713721, 17551023667,
  17695673790, 17839663887, 17982993752, 18125663181, 18267671968, 18409019906, 18549706788, 18689732405, 18829096549, 18967799009,
  19105839573, 19243218029, 19379934161, 19515987754, 19651378590, 19786106449, 19920171110, 20053572348, 20186309937, 20318383648,
  20449793250, 20580538508, 20710619184, 20840035037, 20968785823, 21096871293, 21224291195, 21351045272, 21477133262, 21602554899,
  21727309911, 21851398020, 21974818942, 22097572387, 22219658056, 22341075643, 22461824855, 22581905414, 22701317059, 22820059541,
  22938132624, 23055536083, 23172269706, 23288333293, 23403726654, 23518449612, 23632502000, 23745883663, 23858594456, 23970634245,
  24082002907, 24192700328, 24302726404, 24412081042, 24520764157, 24628775676, 24736115532, 24842783669, 24948780039, 25054104604,
  25158757335, 25262738211, 25366047220, 25468684356, 25570649623, 25671943031, 25772564599, 25872514351, 25971792320, 26070398545,
  26168333073, 26265595955, 26362187251, 26458107025, 26553355349, 26647932301, 26741837963, 26835072425, 26927635781, 27019528131,
  27110749578, 27201300235, 27291180216, 27380389639, 27468928628, 27556797311, 27643995820, 27730524291, 27816382863, 27901571680,
  27986090888, 28069940638, 28153121083, 28235632380, 28317474687, 28398648167, 28479152984, 28558989305, 28638157298, 28716657135,
  28794488989, 28871653033, 28948149444, 29023978400, 29099140078, 29173634659, 29247462323, 29320623252, 29393117628, 29464945632,
  29536107448, 29606603257, 29676433242, 29745597585, 29814096468, 29881930076, 29949098597, 30015602218, 30081441126, 30146615505,
  30211125538, 30274971405, 30338153283, 30400671348, 30462525776, 30523716740, 30584244409, 30644108949, 30703310523, 30761849289,
  30819725402, 30876939013, 30933490268, 30989379309, 31044606274, 31099171295, 31153074499, 31206316009, 31258895941, 31310814407,
  31362071513, 31412667360, 31462602043, 31511875649, 31560488259, 31608439946, 31655730775, 31702360805, 31748330086, 31793638659,
  31838286557, 31882273805, 31925600417, 31968266399, 32010271746, 32051616445, 32092300472, 32132323791, 32171686355, 32210388107,
  32248428976, 32285808881, 32322527726, 32358585403, 32393981790, 32428716751, 32462790136, 32496201780, 32528951502, 32561039106,
  32592464378, 32623227087, 32653326984, 32682763803, 32711537257, 32739647040, 32767092827, 32793874269, 32819990997, 32845442617,
  32870228712, 32894348839, 32917802528, 32940589282, 32962708576, 32984159853, 33004942527, 33025055976, 33044499544, 33063272538,
  33081374226, 33098803834, 33115560544, 33131643491, 33147051759, 33161784379, 33175840323, 33189218499, 33201917746, 33213936828,
  33225274422, 33235929111, 33245899368, 33255183532, 33263783358, 33271700945, 33278938540, 33285497818, 33291380434, 33296587996,
  33301122119, 33304984395, 33308176397, 33310699677, 33312555740, 33313746098, 33314272241, 33314135639, 33313337742, 33311879952,
  33309763623, 33306990144, 33303560937, 33299477294, 33294740458, 33289351764, 33283312497, 33276623950, 33269287537, 33261304452,
  33252675838, 33243402848, 33233486671, 33222928418, 33211729177, 33199890016, 33187411983, 33174296104, 33160543414, 33146154926,
  33131131603, 33115474385, 33099184222, 33082262043, 33064708819, 33046525434, 33027712656, 33008271295, 32988202140, 32967506511,
  32946184688, 32924237426, 32901665457, 32878469491, 32854650215, 32830208293, 32805144367, 32779459056, 32753152921, 32726226534,
  32698680445, 32670515180, 32641731241, 32612329107, 32582309196, 32551671938, 32520417740, 32488546983, 32456060024, 32422957157,
  32389238689, 32354904902, 32319956052, 32284392369, 32248214058, 32211421297, 32174014236, 32135992959, 32097357564, 32058108120,
  32018244670, 31977767228, 31936675780, 31894970802, 31852653172, 31809722690, 31766179214, 31722022483, 31677252204, 31631868145,
  31585869949, 31539257229, 31492030125, 31444188179, 31395730899, 31346657758, 31296968194, 31246661610, 31195737374, 31144194916,
  31092033529, 31039252466, 30985850942, 30931828239, 30877183492, 30821915793, 30766024304, 30709508033, 30652366284, 30594598088,
  30536202314, 30477177785, 30417523276, 30357237513, 30296319295, 30234767245, 30172579933, 30109755876, 30046293534, 29982191444,
  29917447950, 29852061336, 29786029823, 29719351771, 29652025378, 29584048465, 29515419106, 29446135230, 29376194558, 29305594977,
  29234334032, 29162409490, 29089818692, 29016559119, 28942628098, 28868022847, 28792740507, 28716778092, 28640132482, 28562800463,
  28484778702, 28406063739, 28326651994, 28246539717, 28165723155, 28084198251, 28001960783, 27919006354, 27835330382, 27750928085,
  27665794474, 27579924331, 27493312199, 27405952362, 27317838891, 27228965466, 27139325437, 27048911797, 26957717144, 26865733641,
  26772952972, 26679366285, 26584964154, 26489736429, 26393672185, 26296759595, 26198985776, 26100336595, 26000796384, 25900347581,
  25798970200, 25696640160, 25593920579, 25490871296, 25387519557, 25283770941, 25179623644, 25075071579, 24970117170, 24864758558,
  24758993863, 24652821184, 24546234214, 24439235404, 24331822793, 24223994400, 24115748223, 24007077716, 23897976250, 23788450867,
  23678508694, 23568129120, 23457305286, 23346053739, 23234367588, 23122249372, 23009720780, 22896746037, 22783317999, 22669439158,
  22555116941, 22440339143, 22325103334, 22209407046, 22093247801, 21976623079, 21859535435, 21741982319, 21623955978, 21505453756,
  21386478241, 21267026744, 21147107186, 21026706184, 20905804752, 20784410828, 20662521529, 20540227548, 20417354581, 20293982911,
  20170109523, 20045731362, 19920845329, 19795448283, 19669537039, 19543108368, 19416153091, 19288673793, 19160667102, 19032129597,
  18903057808, 18773448211, 18643291040, 18512588865, 18381338000, 18249534716, 18117175200, 17984249127, 17850759052, 17716701006,
  17582070929, 17446864709, 17311078167, 17174707054, 17037747050, 16900186836, 16762028880, 16623268639, 16483901489, 16343922725,
  16203327560, 16062198895, 15920605103, 15778364840, 15635487712, 15491953434, 15347756500, 15202906692, 15057382914, 14911179367,
  14764385161, 14616899097, 14468714987, 14319826548, 14170227335, 14019910785, 13868870213, 13717115908, 13564623700, 13411386458,
  13257396858, 13102665446, 12947166533, 12790892319, 12633853503, 12476023137, 12317450403, 12158088432, 11997908957, 11836902961,
  11675061155, 11512374031, 11348852686, 11184466196, 11019204266, 10853056341, 10686011527, 10518081119, 10349231089, 10179449564,
  10008724338, 9837077136, 9664478789, 9490863896, 9316272985, 9140679563, 8964046493, 8786399612, 8607678736, 8427919264,
  8247046774, 8065082440, 7881997441, 7697770924, 7512386946, 7325821200, 7138048173, 6949048929, 6758799793, 6567276223,
  6374454447, 6180302105, 5984815108, 5787938069, 5589639097, 5389884568, 5188638676, 4985863149, 4781518121, 4575559945,
  4367943093, 4158618114, 3947543435, 3734647052, 3519867009, 3303136098, 3084380593, 2863519568, 2640464322, 2415115968,
  2187368556, 1957090513, 1724140277, 1488354979, 1249544009, 1007483415, 761899387, 512456565, 258727321, 0]

private def c170_out : List Nat :=
[0, 194807215, 389008477, 582603723, 775592890, 967975917, 1159752744, 1350923312, 1541487564, 1731445442,
  1920796890, 2109541853, 2297680277, 2485212110, 2672137300, 2858455797, 3044167551, 3229272514, 3413770639, 3597661880,
  3780946191, 3963623529, 4145693852, 4327157117, 4508013285, 4688262316, 4867904172, 5046938815, 5225366210, 5403186321,
  5580399115, 5757004560, 5933002623, 6108393274, 6283176483, 6457352222, 6630920464, 6803881182, 6976234350, 7147979945,
  7319117942, 7489648320, 7659571057, 7828886132, 7997593526, 8165693220, 8333185196, 8500069438, 8666345929, 8832014655,
  8997075601, 9161528754, 9325374101, 9488611631, 9651241332, 9813263194, 9974677207, 10135483362, 10295681651, 10455272066,
  10614254600, 10772629245, 10930395996, 11087554847, 11244105792, 11400048827, 11555383946, 11710111145, 11864230420, 12017741767,
  12170645183, 12322940663, 12474628204, 12625707803, 12776179456, 12926043160, 13075298911, 13223946705, 13371986538, 13519418406,
  13666242304, 13812458227, 13958066170, 14103066127, 14247458092, 14391242057, 14534418015, 14676985957, 14818945874, 14960297756,
  15101041592, 15241177370, 15380705076, 15519624696, 15657936215, 15795639615, 15932734878, 16069221985, 16205100914, 16340371641,
  16475034142, 16609088390, 16742534356, 16875372010, 17007601318, 17139222245, 17270234754, 17400638804, 17530434353, 17659621354,
  17788199760, 17916169518, 18043530574, 18170282870, 18296426344, 18421960931, 18546886562, 18671203163, 18794910658, 18918008964,
  19040497995, 19162377659, 19283647860, 19404308496, 19524359460, 19643800638, 19762631910, 19880853150, 19998464224, 20115464990,
  20231855300, 20347634995, 20462803909, 20577361883, 20691308770, 20804644432, 20917368746, 21029481596, 21140982875, 21251872485,
  21362150335, 21471816344, 21580870439, 21689312553, 21797142629, 21904360616, 22010966471, 22116960158, 22222341649, 22327110922,
  22431267961, 22534812758, 22637745312, 22740065626, 22841773711, 22942869583, 23043353265, 23143224785, 23242484178, 23341131484,
  23439166749, 23536590022, 23633401360, 23729600823, 23825188476, 23920164388, 24014528633, 24108281290, 24201422440, 24293952170,
  24385870570, 24477177733, 24567873757, 24657958743, 24747432795, 24836296022, 24924548534, 25012190444, 25099221868, 25185642928,
  25271453746, 25356654445, 25441245151, 25525225992, 25608597099, 25691358604, 25773510641, 25855053345, 25935986853, 26016311303,
  26096026835, 26175133589, 26253631707, 26331521330, 26408802601, 26485475664, 26561540661, 26636997737, 26711847035, 26786088699,
  26859722873, 26932749699, 27005169320, 27076981878, 27148187514, 27218786369, 27288778582, 27358164291, 27426943633, 27495116743,
  27562683755, 27629644800, 27696000008, 27761749510, 27826893441, 27891431931, 27955365110, 28018693102, 28081416029, 28143534011,
  28205047162, 28265955593, 28326259414, 28385958731, 28445053646, 28503544256, 28561430652, 28618712921, 28675391146, 28731465403,
  28786935764, 28841802294, 28896065054, 28949724097, 29002779472, 29055231221, 29107079379, 29158323975, 29208965032, 29259002567,
  29308436589, 29357267099, 29405494091, 29453117550, 29500137452, 29546553767, 29592366453, 29637575461, 29682180732, 29726182196,
  29769579775, 29812373381, 29854562913, 29896148261, 29937129306, 29977505914, 30017277941, 30056445230, 30095007611, 30132964902,
  30170316908, 30207063420, 30243204214, 30278739051, 30313667679, 30347989829, 30381705217, 30414813542, 30447314485, 30479207711,
  30510492865, 30541169574, 30571237445, 30600696065, 30629545002, 30657783799, 30685411979, 30712429041, 30738834458, 30764627678,
  30789808123, 30814375187, 30838328235, 30861666601, 30884389587, 30906496463, 30927986463, 30948858784, 30969112583, 30988746977,
  31007761037, 31026153788, 31043924205, 31061071208, 31077593661, 31093490362, 31108760042, 31123401356, 31137412874, 31150793071,
  31163540314, 31175652837, 31187132093, 31197979516, 31208196883, 31217786121, 31226748590, 31235085632, 31242798545, 31249888634,
  31256357185, 31262205465, 31267434722, 31272046161, 31276040994, 31279420414, 31282185595, 31284337692, 31285877816, 31286807032,
  31287126439, 31286837173, 31285940242, 31284436607, 31282327320, 31279613388, 31276295826, 31272375771, 31267854142, 31262731812,
  31257009662, 31250688613, 31243769508, 31236253170, 31228140404, 31219431995, 31210128709, 31200231322, 31189740590, 31178657220,
  31166981899, 31154715325, 31141858176, 31128411173, 31114374953, 31099750039, 31084536997, 31068736372, 31052349240, 31035375645,
  31017816104, 30999671112, 30980941143, 30961626651, 30941728069, 30921245808, 30900180257, 30878531750, 30856300633, 30833487232,
  30810091849, 30786114764, 30761556236, 30736416464, 30710695661, 30684394018, 30657511702, 30630048856, 30602005563, 30573381919,
  30544177997, 30514393846, 30484029490, 30453084928, 30421560134, 30389455058, 30356769582, 30323503604, 30289656996, 30255229604,
  30220221246, 30184631714, 30148461288, 30111710649, 30074379407, 30036467232, 29997973675, 29958898258, 29919240563, 29879000051,
  29838176151, 29796768821, 29754777423, 29712201287, 29669039709, 29625291952, 29580957244, 29536034779, 29490523816, 29444423476,
  29397732844, 29350450966, 29302576956, 29254109783, 29205048376, 29155391732, 29105138696, 29054288410, 29002839745, 28950791411,
  28898142075, 28844890355, 28791034821, 28736574119, 28681506719, 28625831041, 28569545451, 28512648260, 28455137857, 28397012440,
  28338270147, 28278909055, 28218927381, 28158323181, 28097094137, 28035238183, 27972753109, 27909636501, 27845886110, 27781499347,
  27716473845, 27650806815, 27584495608, 27517537421, 27449929344, 27381668393, 27312751456, 27243175290, 27172936560, 27102031811,
  27030457464, 26958209821, 26885285016, 26811679182, 26737388147, 26662407579, 26586732971, 26510359633, 26433282677, 26355497010,
  26276997311, 26197778024, 26117833334, 26037157216, 25955743256, 25873584714, 25790674495, 25707005110, 25622568640, 25537356690,
  25451360333, 25364570071, 25276975688, 25188566195, 25099329710, 25009253300, 24918322790, 24826522478, 24733834781, 24640239706,
  24545713189, 24450798871, 24355495012, 24259861451, 24163925434, 24067592540, 23970860965, 23873724622, 23776185935, 23678243045,
  23579894071, 23481137114, 23381965866, 23282382778, 23182385889, 23081973218, 22981142763, 22879887978, 22778202234, 22676092573,
  22573566122, 22470602270, 22367194158, 22263358333, 22159087904, 22054385410, 21949272540, 21843713519, 21737701203, 21631238084,
  21524331589, 21416969513, 21309149426, 21200868860, 21092125337, 20982916337, 20873244415, 20763107021, 20652496402, 20541409902,
  20429850109, 20317814334, 20205310498, 20092325218, 19978839508, 19864861306, 19750387729, 19635509470, 19520052225, 19404096277,
  19287638611, 19170676172, 19053205861, 18935224537, 18816729015, 18697716066, 18578176511, 18458112935, 18337521966, 18216400183,
  18094744115, 17972550240, 17849808791, 17726522338, 17602687195, 17478299633, 17353355839, 17227845488, 17101771135, 16975128811,
  16847914456, 16720123958, 16591753138, 16462797747, 16333253465, 16203108973, 16072366739, 15941022220, 15809070792, 15676507750,
  15543328307, 15409615364, 15275437294, 15140612752, 15005151346, 14869032790, 14732251578, 14594817492, 14456709436, 14317921611,
  14178543127, 14038472785, 13897704397, 13756231680, 13614048189, 13471147361, 13327522511, 13183183928, 13038107442, 12892285922,
  12745712044, 12598396354, 12450313163, 12301454671, 12151831577, 12001416932, 11850259920, 11698313671, 11545549918, 11391959644,
  11237533560, 11082262158, 10926156535, 10769185767, 10611339559, 10452607356, 10292978264, 10132463578, 9971029270, 9808663467,
  9645353963, 9481122483, 9315939858, 9149740687, 8982565498, 8814387798, 8645170450, 8474939291, 8303634137, 8131290387,
  7957833619, 7783285007, 7607615730, 7430804935, 7252836679, 7073686655, 6893329350, 6711745828, 6528912414, 6344804566,
  6159398512, 5972661892, 5784590617, 5595129300, 5404246050, 5211907242, 5018077072, 4822717266, 4625787960, 4427245506,
  4227044376, 4025135119, 3821476162, 3615995501, 3408631180, 3199315991, 2987976208, 2774530905, 2558891381, 2340958749,
  2120627059, 1897764738, 1672230224, 1443860647, 1212465399, 977820527, 739652221, 497625121, 251311599, 0]

private def c171_out : List Nat :=
[0, 192279777, 383961210, 575044269, 765528925, 955415150, 1144702916, 1333392196, 1521482965, 1708975197,
  1895868867, 2082163953, 2267860431, 2452958280, 2637457478, 2821358006, 3004659844, 3187362974, 3369467378, 3550973039,
  3731879941, 3912188070, 4091897411, 4271007951, 4449519677, 4627432577, 4804746641, 4981461859, 5157578221, 5333095719,
  5508014345, 5682334093, 5856054956, 6029176930, 6201700010, 6373624192, 6544949473, 6715675851, 6885803324, 7055331892,
  7224261554, 7392592311, 7560324164, 7727457114, 7893991165, 8059926320, 8225262582, 8389999956, 8554138446, 8717678058,
  8880618799, 9042960674, 9204703691, 9365847857, 9526393180, 9686339668, 9845687329, 10004436172, 10162586207, 10320137443,
  10477089889, 10633443555, 10789198451, 10944354587, 11098911973, 11252870619, 11406230535, 11558991732, 11711154219, 11862718006,
  12013683102, 12164049517, 12313817260, 12462986340, 12611556765, 12759528543, 12906901682, 13053676188, 13199852069, 13345429329,
  13490407974, 13634788009, 13778569436, 13921752259, 14064336479, 14206322096, 14347709110, 14488497520, 14628687323, 14768278515,
  14907271091, 15045665043, 15183460364, 15320657043, 15457255069, 15593254428, 15728655106, 15863457085, 15997660345, 16131264866,
  16264270624, 16396677592, 16528485743, 16659695045, 16790305465, 16920316967, 17049729511, 17178543055, 17306757553, 17434372956,
  17561389212, 17687806265, 17813624054, 17938842517, 18063461585, 18187481185, 18310901241, 18433721672, 18555942391, 18677563305,
  18798584318, 18919005327, 19038826222, 19158046888, 19276667202, 19394687035, 19512106250, 19628924702, 19745142236, 19860758690,
  19975773909, 20090187748, 20204000072, 20317210755, 20429819684, 20541826753, 20653231866, 20764034934, 20874235875, 20983834616,
  21092831091, 21201225242, 21309017017, 21416206371, 21522793268, 21628777677, 21734159574, 21838938942, 21943115769, 22046690050,
  22149661787, 22252030986, 22353797659, 22454961825, 22555523507, 22655482735, 22754839543, 22853593972, 22951746067, 23049295878,
  23146243459, 23242588869, 23338332171, 23433473432, 23528012723, 23621950120, 23715285701, 23808019549, 23900151750, 23991682393,
  24082611571, 24172939379, 24262665918, 24351791289, 24440315597, 24528238949, 24615561454, 24702283228, 24788404384, 24873925039,
  24958845311, 25043165321, 25126885190, 25210005043, 25292525004, 25374445200, 25455765758, 25536486808, 25616608478, 25696130900,
  25775054204, 25853378522, 25931103986, 26008230728, 26084758881, 26160688577, 26236019949, 26310753128, 26384888246, 26458425434,
  26531364822, 26603706540, 26675450717, 26746597480, 26817146955, 26887099268, 26956454542, 27025212898, 27093374457, 27160939336,
  27227907652, 27294279522, 27360055065, 27425234398, 27489817636, 27553804889, 27617196264, 27679991865, 27742191793, 27803796143,
  27864805010, 27925218485, 27985036654, 28044259598, 28102887394, 28160920113, 28218357821, 28275200579, 28331448443, 28387101463,
  28442159683, 28496623142, 28550491871, 28603765896, 28656445236, 28708529904, 28760019906, 28810915244, 28861215910, 28910921889,
  28960033158, 29008549686, 29056471434, 29103798354, 29150530388, 29196667471, 29242209526, 29287156469, 29331508204, 29375264626,
  29418425619, 29460991058, 29502960805, 29544334711, 29585112616, 29625294347, 29664879718, 29703868531, 29742260574, 29780055622,
  29817253436, 29853853762, 29889856332, 29925260861, 29960067050, 29994274581, 30027883122, 30060892321, 30093301809, 30125111198,
  30156320081, 30186928030, 30216934597, 30246339313, 30275141686, 30303341200, 30330937316, 30357929468, 30384317065, 30410099487,
  30435276087, 30459846186, 30483809075, 30507164011, 30529910217, 30552046878, 30573573141, 30594488111, 30614790851, 30634480375,
  30653555649, 30672015585, 30689859038, 30707084800, 30723691595, 30739678071, 30755042794, 30769784234, 30783900755, 30797390591,
  30810255149, 30822495817, 30834113966, 30845111309, 30855489707, 30865250458, 30874394843, 30882924100, 30890839473, 30898142188,
  30904833453, 30910914458, 30916386349, 30921250280, 30925507386, 30929158785, 30932205575, 30934648810, 30936489500, 30937728690,
  30938367460, 30938406763, 30937847506, 30936690689, 30934937265, 30932588196, 30929644565, 30926107240, 30921977043, 30917254804,
  30911941392, 30906037601, 30899544204, 30892461957, 30884791596, 30876533838, 30867689411, 30858259024, 30848243336, 30837642987,
  30826458628, 30814690891, 30802340450, 30789407898, 30775893712, 30761798414, 30747122504, 30731867012, 30716031941, 30699617764,
  30682624934, 30665053883, 30646905022, 30628178741, 30608875411, 30588995380, 30568538941, 30547506401, 30525898044, 30503714133,
  30480954910, 30457620594, 30433711346, 30409227341, 30384168732, 30358535648, 30332328196, 30305546421, 30278190384, 30250260122,
  30221755648, 30192676950, 30163023993, 30132796716, 30101995034, 30070618796, 30038667867, 30006142085, 29973041263, 29939365187,
  29905113616, 29870286796, 29834885371, 29798908920, 29762357082, 29725229379, 29687525303, 29649244407, 29610386123, 29570949852,
  29530935520, 29490342461, 29449169978, 29407417340, 29365083784, 29322168511, 29278670690, 29234589553, 29189924196, 29144673679,
  29098837024, 29052413321, 29005401514, 28957800509, 28909609280, 28860826649, 28811451734, 28761483383, 28710920285, 28659761086,
  28608004383, 28555648727, 28502692742, 28449134880, 28394973541, 28340207073, 28284833770, 28228852001, 28172259947, 28115055729,
  28057237409, 27998803186, 27939751099, 27880078818, 27819784261, 27758865205, 27697319222, 27635144049, 27572337085, 27508895952,
  27444817849, 27380100116, 27314739939, 27248734401, 27182080506, 27114775136, 27046815039, 26978196874, 26908917180, 26838972373,
  26768358750, 26697072442, 26625109577, 26552465983, 26479137325, 26405119098, 26330406612, 26254994983, 26178879120, 26102053709,
  26024513199, 25946251782, 25867263443, 25787541779, 25707080063, 25625871214, 25543907762, 25461181806, 25377684974, 25293408364,
  25208342507, 25122477219, 25035801548, 24948303654, 24859970651, 24770788420, 24680741321, 24589811847, 24497980090, 24405222099,
  24312078039, 24218546178, 24124624776, 24030373672, 23935820111, 23840869673, 23745520555, 23649766668, 23553610437, 23457050003,
  23360083486, 23262708985, 23164920193, 23066719561, 22968105129, 22869074914, 22769626915, 22669754587, 22569451299, 22468724095,
  22367580101, 22265998705, 22163973049, 22061519681, 21958631708, 21855311670, 21751581257, 21647404693, 21542774834, 21437694171,
  21332170133, 21226190514, 21119752884, 21012854774, 20905493707, 20797667164, 20689377698, 20580622761, 20471394599, 20361690556,
  20251513220, 20140859902, 20029738523, 19918135700, 19806032446, 19693436701, 19580345581, 19466849778, 19352774989, 19238201497,
  19123126288, 19007546305, 18891458451, 18774859584, 18657746519, 18540116026, 18421958928, 18303277808, 18184069295, 18064329968,
  17944056357, 17823244938, 17701885946, 17579981949, 17457529262, 17334524156, 17210962819, 17086834924, 16962143027, 16836883159,
  16711051261, 16584643220, 16457654856, 16330081922, 16201920096, 16073158060, 15943798282, 15813836219, 15683267247, 15552086661,
  15420289675, 15287959189, 15155163576, 15021721491, 14887642541, 14752906442, 14617507687, 14481456057, 14344730458, 14207325090,
  14069329063, 13930641178, 13791255247, 13651164986, 13510363952, 13368845580, 13226603186, 13083647059, 12939953029, 12795513966,
  12650322545, 12504389312, 12357688577, 12210212541, 12061971903, 11912939715, 11763165159, 11612601366, 11461220069, 11309012252,
  11155968625, 11002079680, 10847356514, 10691768202, 10535304450, 10377954703, 10219708067, 10060575838, 9900523986, 9739540639,
  9577613592, 9414764569, 9250964401, 9086147687, 8920354955, 8753559711, 8585724820, 8416876117, 8246953419, 8075992125,
  7903917813, 7730751657, 7556464836, 7381036497, 7204450698, 7026683131, 6847708283, 6667507218, 6486056261, 6303330869,
  6119307272, 5933953109, 5747264291, 5559185430, 5369684636, 5178728285, 4986280571, 4792303222, 4596756373, 4399596376,
  4200777703, 4000250902, 3797974401, 3593876197, 3387894332, 3179961599, 2970004272, 2757941425, 2543684357, 2327134182,
  2108184948, 1886705083, 1662553026, 1435565906, 1205553115, 972290699, 735504850, 494860207, 249929142, 0]

private def c172_m0 : List Nat :=
[0, 190130090, 379668029, 568613814, 756967442, 944728913, 1131898225, 1318475378, 1504460373, 1689853211,
  1874653894, 2058862424, 2242478805, 2425503040, 2607935134, 2789775093, 2971022922, 3151678628, 3331742219, 3511213703,
  3690093088, 3868380384, 4046075601, 4223178750, 4399689842, 4575608889, 4750935904, 4925670900, 5099813891, 5273364892,
  5446323918, 5618690985, 5790466110, 5961649309, 6132240599, 6302239999, 6471647527, 6640463203, 6808687046, 6976319076,
  7143359313, 7309807779, 7475664495, 7640929483, 7805602766, 7969684366, 8133174307, 8296072612, 8458379305, 8620094410,
  8781217951, 8941749953, 9101690441, 9261039439, 9419796973, 9577963068, 9735537750, 9892521043, 10048912973, 10204713566,
  10359922846, 10514540839, 10668567570, 10822003063, 10974847344, 11127100436, 11278762364, 11429833151, 11580312821, 11730201396,
  11879498899, 12028205352, 12176320776, 12323845191, 12470778618, 12617121076, 12762872583, 12908033157, 13052602814, 13196581570,
  13339969440, 13482766437, 13624972574, 13766587862, 13907612311, 14048045929, 14187888724, 14327140701, 14465801864, 14603872215,
  14741351755, 14878240483, 15014538396, 15150245489, 15285361755, 15419887184, 15553821765, 15687165483, 15819918323, 15952080265,
  16083651288, 16214631367, 16345020475, 16474818582, 16604025654, 16732641654, 16860666542, 16988100274, 17114942802, 17241194075,
  17366854037, 17491922628, 17616399784, 17740285436, 17863579511, 17986281929, 18108392607, 18229911454, 18350838376, 18471173270,
  18590916029, 18710066538, 18828624674, 18946590308, 19063963302, 19180743509, 19296930773, 19412524948, 19527525894, 19641933482,
  19755747591, 19868968109, 19981594936, 20093627980, 20205067157, 20315912389, 20426163606, 20535820746, 20644883753, 20753352579,
  20861227182, 20968507526, 21075193583, 21181285330, 21286782752, 21391685838, 21495994583, 21599708988, 21702829061, 21805354814,
  21907286265, 22008623436, 22109366355, 22209515056, 22309069577, 22408029962, 22506396258, 22604168517, 22701346796, 22797931155,
  22893921659, 22989318376, 23084121378, 23178330740, 23271946541, 23364968863, 23457397792, 23549233415, 23640475825, 23731125115,
  23821181383, 23910644729, 23999515256, 24087793067, 24175478269, 24262570973, 24349071289, 24434979331, 24520295212, 24605019048,
  24689150957, 24772691058, 24855639470, 24937996315, 25019761714, 25100935791, 25181518668, 25261510470, 25340911322, 25419721348,
  25497940674, 25575569424, 25652607724, 25729055698, 25804913471, 25880181167, 25954858910, 26028946822, 26102445025, 26175353639,
  26247672785, 26319402581, 26390543145, 26461094591, 26531057034, 26600430586, 26669215357, 26737411456, 26805018988, 26872038060,
  26938468781, 27004311258, 27069565594, 27134231889, 27198310239, 27261800737, 27324703472, 27387018528, 27448745990, 27509885936,
  27570438441, 27630403575, 27689781403, 27748571984, 27806775372, 27864391617, 27921420762, 27977862846, 28033717900, 28088985950,
  28143667016, 28197761112, 28251268244, 28304188413, 28356521613, 28408267833, 28459427052, 28509999244, 28559984372, 28609382393,
  28658193256, 28706416899, 28754053253, 28801102239, 28847563769, 28893437745, 28938724060, 28983422596, 29027533224, 29071055806,
  29113990193, 29156336223, 29198093723, 29239262508, 29279842379, 29319833127, 29359234527, 29398046343, 29436268323, 29473900201,
  29510941697, 29547392515, 29583252343, 29618520853, 29653197700, 29687282521, 29720774936, 29753674546, 29785980932, 29817693656,
  29848812259, 29879336262, 29909265162, 29938598433, 29967335525, 29995475863, 30023018847, 30049963847, 30076310206, 30102057237,
  30127204223, 30151750412, 30175695018, 30199037220, 30221776157, 30243910927, 30265440586, 30286364142, 30306680556, 30326388735,
  30345487529, 30363975726, 30381852046, 30399115136, 30415763558, 30431795784, 30447210178, 30462004974, 30476181541, 30489741228,
  30502685367, 30515015271, 30526732596, 30537839144, 30548336159, 30558224866, 30567506450, 30576182100, 30584252990, 30591720274,
  30598585090, 30604848532, 30610511702, 30615575684, 30620041545, 30623910333, 30627183052, 30629860662, 30631944158, 30633434572,
  30634332808, 30634639727, 30634356279, 30633483371, 30632021917, 30629972953, 30627337301, 30624115737, 30620309046, 30615918052,
  30610943504, 30605386132, 30599246647, 30592525741, 30585224089, 30577342376, 30568881268, 30559841382, 30550223316, 30540027681,
  30529255067, 30517906107, 30505981353, 30493481243, 30480406259, 30466756863, 30452534041, 30437737762, 30422368460, 30406426550,
  30389912426, 30372826462, 30355169012, 30336940409, 30318140965, 30298770937, 30278830597, 30258320193, 30237239954, 30215590087,
  30193370776, 30170582149, 30147224347, 30123297489, 30098801672, 30073736970, 30048103396, 30021900979, 29995129724, 29967789612,
  29939880601, 29911402625, 29882355592, 29852739388, 29822553832, 29791798759, 29760473978, 29728579273, 29696114402, 29663079096,
  29629473569, 29595298433, 29560553241, 29525237604, 29489351018, 29452892951, 29415862928, 29378260357, 29340084615, 29301335599,
  29262012621, 29222114958, 29181641857, 29140592532, 29098966162, 29056761892, 29013978933, 28970616358, 28926673207, 28882148480,
  28837041246, 28791350429, 28745074915, 28698213658, 28650765461, 28602729420, 28554104365, 28504888967, 28455081853, 28404681604,
  28353686754, 28302095910, 28249907506, 28197119928, 28143731507, 28089740523, 28035145330, 27979944094, 27924134923, 27867715864,
  27810685104, 27753040669, 27694780216, 27635901653, 27576402744, 27516281052, 27455534304, 27394159889, 27332155418, 27269518083,
  27206245216, 27142333997, 27077781499, 27012584722, 26946740541, 26880245701, 26813096855, 26745290539, 26676823166, 26607691032,
  26537890266, 26467416995, 26396267048, 26324436092, 26251919624, 26178712958, 26104811214, 26030209309, 25954901934, 25878883547,
  25802148351, 25724690341, 25646503128, 25567580000, 25487913893, 25407497357, 25326322512, 25244381011, 25161663978, 25078161975,
  24993864852, 24908761696, 24822840711, 24736089060, 24648492679, 24560035995, 24470701574, 24380469599, 24289316229, 24197778495,
  24105854691, 24013543086, 23920841940, 23827811092, 23734477788, 23640747607, 23546618745, 23452085115, 23357149141, 23261808964,
  23166062703, 23069908459, 22973339924, 22876359549, 22778965373, 22681155415, 22582927673, 22484275601, 22385192570, 22285685622,
  22185761884, 22085400745, 21984595346, 21883362234, 21781694518, 21679594737, 21577084580, 21474128272, 21370718669, 21266858263,
  21162554481, 21057795118, 20952577744, 20846899891, 20740759081, 20634152794, 20527083585, 20419548904, 20311540998, 20203057211,
  20094100131, 19984667069, 19874765946, 19764383379, 19653500382, 19542124893, 19430254029, 19317978483, 19205123951, 19091770716,
  18977915763, 18863556037, 18748688439, 18633309828, 18517417019, 18401006783, 18284069941, 18166609078, 18048620822, 17930101752,
  17811048397, 17691457235, 17571318499, 17450634759, 17329402329, 17207617480, 17085276399, 16962368761, 16838897121, 16714857510,
  16590245868, 16465058083, 16339289976, 16212937298, 16085995729, 15958453950, 15830314429, 15701572623, 15572223908, 15442263579,
  15311686849, 15180576619, 15049001262, 14916779433, 14783920740, 14650404897, 14516226398, 14381395025, 14245889682, 14109704570,
  13972928799, 13835461170, 13697295495, 13558425491, 13418844713, 13278546598, 13137524461, 12995788591, 12853314818, 12710096011,
  12566124846, 12421411869, 12275931391, 12129675612, 11982655231, 11834843299, 11686289000, 11536945464, 11386784424, 11235796863,
  11083973492, 10931304803, 10777801893, 10623433838, 10468190343, 10312060853, 10155034474, 9997122501, 9838290906, 9678527816,
  9517821025, 9356192258, 9193612346, 9030015888, 8865443412, 8699868425, 8533253790, 8365625344, 8196922903, 8027181866,
  7856327811, 7684381912, 7511315348, 7337107266, 7161741723, 6985194412, 6807439820, 6628459011, 6448228310, 6266723175,
  6083919834, 5899785927, 5714317365, 5527458761, 5339178224, 5149442130, 4958214673, 4765457580, 4571130987, 4375191246,
  4177592829, 3978286285, 3777230041, 3574352093, 3369590485, 3162878009, 2954140939, 2743298349, 2530261538, 2314931619,
  2097202642, 1876943034, 1654011233, 1428244369, 1199451834, 967409675, 731844082, 492419695, 248708886, 0]

private def c172_out : List Nat :=
[0, 190120353, 379648582, 568584686, 756928662, 944680509, 1131840226, 1318407813, 1504383271, 1689766601,
  1874557806, 2058756888, 2242363850, 2425378697, 2607801433, 2789632064, 2970870596, 3151517035, 3331571390, 3511033668,
  3689903879, 3868182032, 4045868137, 4222962205, 4399464248, 4575374278, 4750692308, 4925418351, 5099552422, 5273094535,
  5446044706, 5618402950, 5790169284, 5961343725, 6131926291, 6301917000, 6471315870, 6640122921, 6808338172, 6975961644,
  7142993357, 7309433333, 7475281593, 7640538160, 7805203056, 7969276303, 8132757925, 8295647946, 8457946389, 8619653279,
  8780768640, 8941292497, 9101224875, 9260565799, 9419315294, 9577473386, 9735040100, 9892015461, 10048399495, 10204192227,
  10359393683, 10514003888, 10668022867, 10821450645, 10974287246, 11126532695, 11278187016, 11429250233, 11579722370, 11729603449,
  11878893493, 12027592524, 12175700563, 12323217631, 12470143747, 12616478932, 12762223203, 12907376578, 13051939074, 13195910707,
  13339291492, 13482081442, 13624280569, 13765888885, 13906906400, 14047333123, 14187169060, 14326414217, 14465068599, 14603132208,
  14740605044, 14877487107, 15013778393, 15149478898, 15284588614, 15419107532, 15553035641, 15686372926, 15819119372, 15951274959,
  16082839666, 16213813468, 16344196338, 16473988246, 16603189158, 16731799038, 16859817845, 16987245535, 17114082061, 17240327371,
  17365981410, 17491044118, 17615515430, 17739395278, 17862683588, 17985380282, 18107485275, 18228998477, 18349919794, 18470249123,
  18589986357, 18709131380, 18827684071, 18945644300, 19063011929, 19179786811, 19295968791, 19411557721, 19526553463, 19640955887,
  19754764872, 19867980306, 19980602090, 20092630131, 20204064345, 20314904654, 20425150989, 20534803287, 20643861493, 20752325558,
  20860195440, 20967471104, 21074152521, 21180239669, 21285732532, 21390631099, 21494935366, 21598645334, 21701761010, 21804282406,
  21906209540, 22007542435, 22108281119, 22208425624, 22307975990, 22406932260, 22505294482, 22603062707, 22700236992, 22796817398,
  22892803989, 22988196833, 23082996002, 23177201572, 23270813621, 23363832231, 23456257488, 23548089480, 23639328298, 23729974037,
  23820026794, 23909486669, 23998353764, 24086628183, 24174310033, 24261399425, 24347896469, 24433801278, 24519113966, 24603834650,
  24687963446, 24771500473, 24854445851, 24936799701, 25018562145, 25099733306, 25180313307, 25260302273, 25339700328, 25418507596,
  25496724203, 25574350274, 25651385934, 25727831307, 25803686518, 25878951691, 25953626950, 26027712416, 26101208212, 26174114459,
  26246431276, 26318158782, 26389297094, 26459846327, 26529806596, 26599178012, 26667960686, 26736154725, 26803760236, 26870777325,
  26937206101, 27003046671, 27068299138, 27132963602, 27197040159, 27260528902, 27323429920, 27385743297, 27447469117, 27508607459,
  27569158398, 27629122003, 27688498339, 27747287465, 27805489436, 27863104301, 27920132104, 27976572882, 28032426667, 28087693485,
  28142373356, 28196466294, 28249972305, 28302891389, 28355223541, 28406968749, 28458126993, 28508698246, 28558682472, 28608079627,
  28656889659, 28705112508, 28752748104, 28799796368, 28846257211, 28892130536, 28937416236, 28982114192, 29026224276, 29069746349,
  29112680262, 29155025853, 29196782950, 29237951366, 29278530904, 29318521354, 29357922491, 29396734079, 29434955865, 29472587584,
  29509628955, 29546079683, 29581939455, 29617207943, 29651884802, 29685969670, 29719462166, 29752361891, 29784668426, 29816381332,
  29847500152, 29878024405, 29907953588, 29937287176, 29966024619, 29994165341, 30021708741, 30048654191, 30075001033, 30100748581,
  30125896116, 30150442887, 30174388108, 30197730957, 30220470573, 30242606055, 30264136458, 30285060791, 30305378014, 30325087034,
  30344186701, 30362675803, 30380553060, 30397817118, 30414466541, 30430499799, 30445915256, 30460711147, 30474888840, 30488449684,
  30501395011, 30513726135, 30525444709, 30536552537, 30547050862, 30556940910, 30566223863, 30574900913, 30582973232, 30590441975,
  30597308279, 30603573238, 30609237954, 30614303510, 30618770973, 30622641391, 30625915769, 30628595066, 30630680277, 30632172433,
  30633072439, 30633381155, 30633099532, 30632228475, 30630768899, 30628721840, 30626088120, 30622868514, 30619063807, 30614674824,
  30609702312, 30604147002, 30598009604, 30591290811, 30583991297, 30576111747, 30567652827, 30558615154, 30548999327, 30538805955,
  30528035628, 30516688979, 30504766560, 30492268810, 30479196209, 30465549220, 30451328830, 30436535006, 30421168182, 30405228773,
  30388717173, 30371633756, 30353978876, 30335752866, 30316956037, 30297588647, 30277650967, 30257143245, 30236065710, 30214418569,
  30192202006, 30169416149, 30146061138, 30122137093, 30097644110, 30072582263, 30046951565, 30020752045, 29993983708, 29966646534,
  29938740482, 29910265485, 29881221452, 29851608267, 29821425750, 29790673736, 29759352034, 29727460428, 29694998676, 29661966508,
  29628364139, 29594192180, 29559450184, 29524137762, 29488254411, 29451799596, 29414772845, 29377173564, 29339001130, 29300255441,
  29260935808, 29221041509, 29180571790, 29139525864, 29097902911, 29055702076, 29012922569, 28969563465, 28925623802, 28881102580,
  28835998868, 28790311591, 28744039634, 28697181950, 28649737343, 28601704910, 28553083479, 28503871722, 28454068265, 28403671690,
  28352680530, 28301093391, 28248908709, 28196124868, 28142740201, 28088752986, 28034161578, 27978964142, 27923158787, 27866743560,
  27809716647, 27752076074, 27693819499, 27634944828, 27575449827, 27515332058, 27454589247, 27393218784, 27331218280, 27268584927,
  27205316056, 27141408847, 27076860374, 27011667636, 26945827508, 26879336735, 26812191970, 26744389749, 26675926485, 26606798473,
  26537001843, 26466532722, 26395386938, 26323560158, 26251047879, 26177845416, 26103947889, 26029350213, 25954047080, 25878032948,
  25801302020, 25723848291, 25645665372, 25566746550, 25487084762, 25406672557, 25325502056, 25243564911, 25160852247, 25077354625,
  24993061895, 24907963144, 24822046576, 24735299354, 24647707414, 24559255182, 24469925226, 24379697727, 24288548845, 24197015598,
  24105096282, 24012789165, 23920092507, 23827066147, 23733737330, 23640011636, 23545887262, 23451358119, 23356426633, 23261090944,
  23165349171, 23069199415, 22972635367, 22875659479, 22778269791, 22680464320, 22582241065, 22483593481, 22384514937, 22285012477,
  22185093227, 22084736575, 21983935663, 21882707039, 21781043810, 21678948516, 21576442847, 21473491027, 21370085912, 21266229994,
  21161930700, 21057175825, 20951962939, 20846289573, 20740153251, 20633551452, 20526486730, 20418956537, 20310953119, 20202473820,
  20093521228, 19984092654, 19874196019, 19763817940, 19652939431, 19541568430, 19429702054, 19317430995, 19204580950, 19091232202,
  18977381737, 18863026498, 18748163388, 18632789265, 18516900944, 18400495196, 18283562842, 18166106466, 18048122697, 17929608115,
  17810559248, 17690972573, 17570838325, 17450159072, 17328931129, 17207150767, 17084814174, 16961911023, 16838443870, 16714408746,
  16589801592, 16464618295, 16338854675, 16212506485, 16085569404, 15958032112, 15829897078, 15701159759, 15571815532, 15441859690,
  15311287448, 15180181706, 15048610837, 14916393496, 14783539290, 14650027935, 14515853924, 14381027038, 14245526183, 14109345559,
  13972574276, 13835111135, 13696949948, 13558084432, 13418508142, 13278214515, 13137196865, 12995465483, 12852996197, 12709781878,
  12565815201, 12421106712, 12275630721, 12129379430, 11982363536, 11834556092, 11686006281, 11536667232, 11386510680, 11235527607,
  11083708724, 10931044523, 10777546101, 10623182533, 10467943525, 10311818523, 10154796631, 9996889146, 9838062038, 9678303435,
  9517601132, 9355976853, 9193401429, 9029809459, 8865241471, 8699670971, 8533060824, 8365436866, 8196738912, 8027002362,
  7856152794, 7684211382, 7511149305, 7336945710, 7161584655, 6985041832, 6807291728, 6628315407, 6448089194, 6266588546,
  6083789693, 5899660274, 5714196200, 5527342083, 5339066033, 5149334426, 4958111456, 4765358851, 4571036746, 4375101493,
  4177507564, 3978205507, 3777153750, 3574280290, 3369523169, 3162815181, 2954082598, 2743244496, 2530212172, 2314886741,
  2097162251, 1876907131, 1653979818, 1428217442, 1199429395, 967391723, 731830618, 492410719, 248704398, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 639 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 509 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104949240 105762800 1000000 tailC_130_1024 509 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 360769619520 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    360769619520 * 813560 ^ 120 ≤ 7 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 639, (runPrimalTours 639 130 1024 120 (gsInitList180 639)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 639) (b := 130) (epsP := 1024) (s_sub_b := 509) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104949240) (bp := 105762800) (p := 813560) (q := 1000000)
    (D := 1000000000) (A := 360769619520) (B := 7) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 639 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 470) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 639 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 469) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 639 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 468) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 639 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 467) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 639 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 467) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 639 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 639 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 639 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 639 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 639 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 639 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 639 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 639 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 190117105 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 639 W14_D_FIN W14_EPS_172 (runCone 639 w14OuterCone c172_out) = 190117105 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 190117105 D24 (2888569 * 2888569) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 639 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 639 639 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 639 639 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 639, (gsSchedUQ24_180 639 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 639 w14OuterStages = (runPrimalTours 639 172 W14_EPS_172 17 (runPrimalTours 639 171 W14_EPS_172 3 (runPrimalTours 639 170 W14_EPS_172 5 (runPrimalTours 639 169 W14_EPS_172 3 (runPrimalTours 639 130 W14_EPS_PRE 120 (gsInitList180 639)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 639 w14OuterStages = (runPrimalTours 639 172 44000 17 (runPrimalTours 639 171 44000 3 (runPrimalTours 639 170 44000 5 (runPrimalTours 639 169 44000 3 (runPrimalTours 639 130 1024 120 (gsInitList180 639)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 639, (runPrimalTours 639 169 44000 3 (runPrimalTours 639 130 1024 120 (gsInitList180 639))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 639, (runPrimalTours 639 170 44000 5 (runPrimalTours 639 169 44000 3 (runPrimalTours 639 130 1024 120 (gsInitList180 639)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 639, (runPrimalTours 639 171 44000 3 (runPrimalTours 639 170 44000 5 (runPrimalTours 639 169 44000 3 (runPrimalTours 639 130 1024 120 (gsInitList180 639))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 639 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 639) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 639) (le_refl 639)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 639) (le_refl 639)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 190117105 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 639 W14_D_FIN W14_EPS_172
            (runCone 639 w14OuterCone (gsSchedUQ24_180 639 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 639 W14_D_FIN W14_EPS_172 (runCone 639 w14OuterCone c172_out) := hmono_n
      _ = 190117105 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((190117105 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2888569 * 2888569 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
