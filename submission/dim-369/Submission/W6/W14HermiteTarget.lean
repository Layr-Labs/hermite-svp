import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 369` Hermite Multiplier (`gamma = 27668175 / 1000000 = 27.668175`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `111410133` (`gamma_exact = 27.668116 <= 27.668175`).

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
def W14_GAMMA_NUM : Nat := 27668175
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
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
[0, 929526784, 1854001792, 2773425024, 3687796480, 4597116160, 5501384064, 6400600192, 7294764544, 8183877120,
  9067937920, 9946946944, 10820904192, 11689809664, 12553663360, 13412465280, 14266215424, 15114913792, 15958560384, 16797155200,
  17630698240, 18459189504, 19282628992, 20101016704, 20914352640, 21722636800, 22525869184, 23324049792, 24117178624, 24905255680,
  25688280960, 26466254464, 27239176192, 28007046144, 28769864320, 29527630720, 30280345344, 31028008192, 31770619264, 32508178560,
  33240686080, 33968141824, 34690545792, 35407897984, 36120198400, 36827447040, 37529643904, 38226788992, 38918882304, 39605923840,
  40287913600, 40964851584, 41636737792, 42303572224, 42965354880, 43622085760, 44273764864, 44920392192, 45561967744, 46198491520,
  46829963520, 47456383744, 48077752192, 48694068864, 49305333760, 49911546880, 50512708224, 51108817792, 51699875584, 52285881600,
  52866835840, 53442738304, 54013588992, 54579387904, 55140135040, 55695830400, 56246473984, 56792065792, 57332605824, 57868094080,
  58398530560, 58923915264, 59444248192, 59959529344, 60469758720, 60974936320, 61475062144, 61970136192, 62460158464, 62945128960,
  63425047680, 63899914624, 64369729792, 64834493184, 65294204800, 65748864640, 66198472704, 66643028992, 67082533504, 67516986240,
  67946387200, 68370736384, 68790033792, 69204279424, 69613473280, 70017615360, 70416705664, 70810744192, 71199730944, 71583665920,
  71962549120, 72336380544, 72705160192, 73068888064, 73427564160, 73781188480, 74129761024, 74473281792, 74811750784, 75145168000,
  75473533440, 75796847104, 76115108992, 76428319104, 76736477440, 77039584000, 77337638784, 77630641792, 77918593024, 78201492480,
  78479340160, 78752136064, 79019880192, 79282572544, 79540213120, 79792801920, 80040338944, 80282824192, 80520257664, 80752639360,
  80979969280, 81202247424, 81419473792, 81631648384, 81838771200, 82040842240, 82237861504, 82429828992, 82616744704, 82798608640,
  82975420800, 83147181184, 83313889792, 83475546624, 83632151680, 83783704960, 83930206464, 84071656192, 84208054144, 84339400320,
  84465694720, 84586937344, 84703128192, 84814267264, 84920354560, 85021390080, 85117373824, 85208305792, 85294185984, 85375014400,
  85450791040, 85521515904, 85587188992, 85647810304, 85703379840, 85753897600, 85799363584, 85839777792, 85875140224, 85905450880,
  85930709760, 85950916864, 85966072192, 85976175744, 85981227520, 85981227520, 85976175744, 85966072192, 85950916864, 85930709760,
  85905450880, 85875140224, 85839777792, 85799363584, 85753897600, 85703379840, 85647810304, 85587188992, 85521515904, 85450791040,
  85375014400, 85294185984, 85208305792, 85117373824, 85021390080, 84920354560, 84814267264, 84703128192, 84586937344, 84465694720,
  84339400320, 84208054144, 84071656192, 83930206464, 83783704960, 83632151680, 83475546624, 83313889792, 83147181184, 82975420800,
  82798608640, 82616744704, 82429828992, 82237861504, 82040842240, 81838771200, 81631648384, 81419473792, 81202247424, 80979969280,
  80752639360, 80520257664, 80282824192, 80040338944, 79792801920, 79540213120, 79282572544, 79019880192, 78752136064, 78479340160,
  78201492480, 77918593024, 77630641792, 77337638784, 77039584000, 76736477440, 76428319104, 76115108992, 75796847104, 75473533440,
  75145168000, 74811750784, 74473281792, 74129761024, 73781188480, 73427564160, 73068888064, 72705160192, 72336380544, 71962549120,
  71583665920, 71199730944, 70810744192, 70416705664, 70017615360, 69613473280, 69204279424, 68790033792, 68370736384, 67946387200,
  67516986240, 67082533504, 66643028992, 66198472704, 65748864640, 65294204800, 64834493184, 64369729792, 63899914624, 63425047680,
  62945128960, 62460158464, 61970136192, 61475062144, 60974936320, 60469758720, 59959529344, 59444248192, 58923915264, 58398530560,
  57868094080, 57332605824, 56792065792, 56246473984, 55695830400, 55140135040, 54579387904, 54013588992, 53442738304, 52866835840,
  52285881600, 51699875584, 51108817792, 50512708224, 49911546880, 49305333760, 48694068864, 48077752192, 47456383744, 46829963520,
  46198491520, 45561967744, 44920392192, 44273764864, 43622085760, 42965354880, 42303572224, 41636737792, 40964851584, 40287913600,
  39605923840, 38918882304, 38226788992, 37529643904, 36827447040, 36120198400, 35407897984, 34690545792, 33968141824, 33240686080,
  32508178560, 31770619264, 31028008192, 30280345344, 29527630720, 28769864320, 28007046144, 27239176192, 26466254464, 25688280960,
  24905255680, 24117178624, 23324049792, 22525869184, 21722636800, 20914352640, 20101016704, 19282628992, 18459189504, 17630698240,
  16797155200, 15958560384, 15114913792, 14266215424, 13412465280, 12553663360, 11689809664, 10820904192, 9946946944, 9067937920,
  8183877120, 7294764544, 6400600192, 5501384064, 4597116160, 3687796480, 2773425024, 1854001792, 929526784, 0]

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
[0, 133912467, 267102533, 399570255, 531315700, 662338943, 792640069, 922219172, 1051076355, 1179211726,
  1306625404, 1433317513, 1559288185, 1684537558, 1809065777, 1932872993, 2055959361, 2178325042, 2299970202, 2420895011,
  2541099643, 2660584277, 2779349094, 2897394283, 3014720047, 3131326588, 3247214112, 3362382824, 3476832930, 3590564636,
  3703578148, 3815873672, 3927451417, 4038311591, 4148454400, 4257880047, 4366588733, 4474580656, 4581856010, 4688414987,
  4794257775, 4899384556, 5003795508, 5107490805, 5210470615, 5312735100, 5414284416, 5515118713, 5615238137, 5714642827,
  5813332915, 5911308523, 6008569764, 6105116742, 6200949553, 6296068281, 6390473001, 6484163776, 6577140657, 6669403684,
  6760952885, 6851788274, 6941909852, 7031317607, 7120011514, 7207991529, 7295257595, 7381809637, 7467647564, 7552771267,
  7637180619, 7720875475, 7803855668, 7886121012, 7967671300, 8048506303, 8128625770, 8208029425, 8286716967, 8364688072,
  8441942387, 8518479532, 8594299100, 8669400652, 8743783721, 8817447806, 8890392373, 8962616853, 9034120640, 9104903090,
  9174963517, 9244301195, 9312915352, 9380805172, 9447969789, 9514408286, 9580119692, 9645102979, 9709357057, 9772880773,
  9835672904, 9897732155, 9959057151, 10019646432, 10079498448, 10138611547, 10196983968, 10254613830, 10311499116, 10367637656,
  10423027106, 10477664911, 10531553195, 10584694125, 10637089749, 10688741953, 10739652671, 10789823798, 10839257913, 10887956234,
  10935920588, 10983152764, 11029654514, 11075427553, 11120473558, 11164794170, 11208390991, 11251265540, 11293419346, 11334853899,
  11375570651, 11415571017, 11454856374, 11493428013, 11531287235, 11568435302, 11604873438, 11640602829, 11675624572, 11709939775,
  11743549508, 11776454800, 11808656641, 11840155982, 11870953733, 11901050765, 11930447854, 11959145790, 11987145322, 12014447157,
  12041051961, 12066960358, 12092173604, 12116693473, 12140520330, 12163654610, 12186096590, 12207846501, 12228904649, 12249271175,
  12268946174, 12287930427, 12306223929, 12323826628, 12340738424, 12356959169, 12372488665, 12387326664, 12401473000, 12414927321,
  12427689225, 12439758255, 12451134040, 12461816013, 12471803552, 12481096123, 12489692987, 12497593791, 12504797824, 12511304162,
  12517111819, 12522219746, 12526626829, 12530332048, 12533334152, 12535631822, 12537223667, 12538108223, 12538284125, 12537749757,
  12536503424, 12534543349, 12531867937, 12528475382, 12524363387, 12519529986, 12513973024, 12507690076, 12500678937, 12492936954,
  12484461768, 12475250466, 12465300320, 12454608401, 12443171644, 12430986883, 12418050792, 12404359873, 12389910509, 12374698931,
  12358721209, 12341973262, 12324450790, 12306149497, 12287064693, 12267191480, 12246524739, 12225059116, 12202789005, 12179708535,
  12155811547, 12131091580, 12105541842, 12079155275, 12051924322, 12023841010, 11994896911, 11965083095, 11934390083, 11902807786,
  11870325435, 11836931533, 11802613662, 11767358416, 11731151244, 11693976249, 11655815946, 11616650892, 11576459244, 11535216092,
  11492891738, 11450091735, 11406824007, 11363075174, 11318826251, 11274085180, 11228849081, 11183208649, 11136989583, 11090272169,
  11043053396, 10995330210, 10947099517, 10898358178, 10849103012, 10799330792, 10749032344, 10698210254, 10646861155, 10594981629,
  10542568210, 10489617377, 10436119369, 10382076758, 10327485862, 10272342956, 10216644232, 10160379368, 10103550923, 10046154933,
  9988187342, 9929644042, 9870520858, 9810813546, 9750517791, 9689622278, 9628129480, 9566034860, 9503333798, 9440021594,
  9376093467, 9311632323, 9246706540, 9181134779, 9114926653, 9048061883, 8980534969, 8912355698, 8843502982, 8773971027,
  8703848951, 8633035560, 8561524674, 8489310017, 8416385152, 8342743523, 8268378452, 8193300237, 8117484716, 8040924767,
  7963613074, 7885560191, 7806740439, 7727146027, 7646787664, 7565638412, 7483747464, 7401067961, 7317571648, 7233249519,
  7148092296, 7062090483, 6975255190, 6887555505, 6798981148, 6709521577, 6619165913, 6527925467, 6435766224, 6342676329,
  6248643593, 6153689758, 6057785674, 5960865958, 5862971158, 5764074802, 5664139774, 5563191935, 5461171124, 5358112765,
  5253942462, 5148681417, 5042300838, 4934779902, 4826102700, 4716244958, 4605181198, 4492892524, 4379355301, 4264545030,
  4148437985, 4031001857, 3912232608, 3792074908, 3670496929, 3547465111, 3422943721, 3296894564, 3169277861, 3040050056,
  2909165724, 2776575526, 2642238016, 2506081330, 2368043669, 2228058005, 2086050817, 1941941415, 1795641373, 1647052131,
  1496068127, 1342558267, 1186381587, 1027375983, 865351871, 700086729, 531308897, 358686596, 181799361, 0]

private def eVec130 : List Nat :=
[0, 14444751, 28792044, 43041380, 57192271, 71244246, 85196842, 99049614, 112802127, 126453958,
  140004699, 153453951, 166801331, 180046464, 193188990, 206228558, 219164829, 231997478, 244726188, 257350654,
  269870582, 282285688, 294595701, 306800356, 318899403, 330892598, 342779710, 354560517, 366234806, 377802374,
  389263027, 400616581, 411862861, 423001701, 434032944, 444956440, 455772051, 466479645, 477079100, 487570300,
  497953139, 508227519, 518393350, 528450548, 538399040, 548238757, 557969639, 567591635, 577104698, 586508792,
  595803883, 604989949, 614066973, 623034942, 631893854, 640643711, 649284522, 657816301, 666239071, 674552859,
  682757698, 690853629, 698840695, 706718950, 714488448, 722149254, 729701433, 737145060, 744480213, 751706976,
  758825438, 765835692, 772737837, 779531978, 786218222, 792796683, 799267478, 805630731, 811886568, 818035120,
  824076524, 830010919, 835838449, 841559262, 847173511, 852681352, 858082946, 863378456, 868568049, 873651899,
  878630178, 883503067, 888270748, 892933405, 897491228, 901944409, 906293144, 910537631, 914678072, 918714673,
  922647640, 926477185, 930203522, 933826866, 937347438, 940765459, 944081154, 947294751, 950406479, 953416571,
  956325261, 959132787, 961839926, 964447452, 966956131, 969366722, 971679980, 973896654, 976017488, 978043217,
  979974574, 981812285, 983557070, 985209644, 986770716, 988240990, 989621164, 990911932, 992113981, 993227995,
  994254648, 995194615, 996048562, 996817150, 997501036, 998100872, 998617304, 999050974, 999402518, 999672568,
  999861751, 999970690, 1000000000, 999950295, 999822183, 999616267, 999333145, 998973411, 998537654, 998026460,
  997440408, 996780075, 996046031, 995238845, 994359077, 993407287, 992384030, 991289853, 990125304, 988890923,
  987587247, 986214810, 984774141, 983265763, 981690199, 980047965, 978339574, 976565535, 974726352, 972822527,
  970854558, 968822936, 966728153, 964570694, 962351041, 960069673, 957727064, 955323685, 952860004, 950336485,
  947753587, 945111769, 942411482, 939653177, 936837300, 933964294, 931034598, 928048649, 925006878, 921909717,
  918757589, 915550920, 912290127, 908975627, 905607834, 902187158, 898714004, 895188778, 891611878, 887983704,
  884304649, 880575105, 876795460, 872966099, 869087405, 865159757, 861183533, 857159105, 853086844, 848967119,
  844800295, 840586733, 836326793, 832020833, 827669205, 823272262, 818830352, 814343820, 809813011, 805238264,
  800619918, 795958308, 791253767, 786506625, 781717209, 776885846, 772012857, 767098563, 762143281, 757147328,
  752111015, 747034653, 741918550, 736763012, 731568343, 726334843, 721062811, 715752543, 710404333, 705018474,
  699595255, 694172036, 688748817, 683325598, 677902379, 672479160, 667055941, 661632722, 656209503, 650786284,
  645363065, 639939846, 634516627, 629093408, 623670189, 618246970, 612823751, 607400532, 601977313, 596554094,
  591130875, 585707656, 580284437, 574861218, 569437999, 564014780, 558591561, 553168342, 547745123, 542321904,
  536898685, 531475466, 526052247, 520629028, 515205809, 509782590, 504359371, 498936152, 493512933, 488089714,
  482666495, 477243276, 471820057, 466396838, 460973619, 455550400, 450127181, 444703962, 439280743, 433857524,
  428434305, 423011086, 417587867, 412164648, 406741429, 401318210, 395894991, 390471772, 385048553, 379625334,
  374202115, 368778896, 363355677, 357932458, 352509239, 347086020, 341662801, 336239582, 330816363, 325393144,
  319969925, 314546706, 309123487, 303700268, 298277049, 292853830, 287430611, 282007392, 276584173, 271160954,
  265737735, 260314516, 254891297, 249468078, 244044859, 238621640, 233198421, 227775202, 222351983, 216928764,
  211505545, 206082326, 200659107, 195235888, 189812669, 184389450, 178966231, 173543012, 168119793, 162696574,
  157273355, 151850136, 146426917, 141003698, 135580479, 130157260, 124734041, 119310822, 113887603, 108464384,
  103041165, 97617946, 92194727, 86771508, 81348289, 75925070, 70501851, 65078632, 59655413, 54232194,
  48808975, 43385756, 37962537, 32539318, 27116099, 21692880, 16269660, 10846440, 5423220, 0]

private def u130 : List Nat :=
[0, 133912468, 267102534, 399570256, 531315701, 662338944, 792640070, 922219173, 1051076356, 1179211727,
  1306625405, 1433317514, 1559288186, 1684537559, 1809065778, 1932872994, 2055959362, 2178325043, 2299970203, 2420895012,
  2541099644, 2660584278, 2779349095, 2897394284, 3014720048, 3131326589, 3247214113, 3362382825, 3476832931, 3590564637,
  3703578149, 3815873673, 3927451418, 4038311592, 4148454401, 4257880048, 4366588734, 4474580657, 4581856011, 4688414988,
  4794257776, 4899384558, 5003795510, 5107490807, 5210470617, 5312735102, 5414284418, 5515118715, 5615238139, 5714642829,
  5813332917, 5911308525, 6008569766, 6105116744, 6200949555, 6296068283, 6390473003, 6484163778, 6577140659, 6669403686,
  6760952887, 6851788276, 6941909854, 7031317609, 7120011516, 7207991531, 7295257597, 7381809639, 7467647566, 7552771269,
  7637180621, 7720875477, 7803855670, 7886121014, 7967671302, 8048506305, 8128625772, 8208029427, 8286716969, 8364688074,
  8441942389, 8518479534, 8594299102, 8669400654, 8743783723, 8817447808, 8890392375, 8962616855, 9034120642, 9104903092,
  9174963519, 9244301197, 9312915354, 9380805174, 9447969791, 9514408288, 9580119694, 9645102981, 9709357059, 9772880775,
  9835672906, 9897732157, 9959057153, 10019646434, 10079498450, 10138611549, 10196983970, 10254613832, 10311499118, 10367637658,
  10423027108, 10477664913, 10531553197, 10584694127, 10637089751, 10688741955, 10739652673, 10789823800, 10839257915, 10887956236,
  10935920590, 10983152766, 11029654516, 11075427555, 11120473560, 11164794172, 11208390993, 11251265542, 11293419348, 11334853901,
  11375570653, 11415571019, 11454856376, 11493428015, 11531287237, 11568435304, 11604873440, 11640602831, 11675624574, 11709939777,
  11743549510, 11776454802, 11808656643, 11840155984, 11870953735, 11901050767, 11930447856, 11959145792, 11987145324, 12014447159,
  12041051963, 12066960360, 12092173606, 12116693475, 12140520332, 12163654612, 12186096592, 12207846503, 12228904651, 12249271177,
  12268946176, 12287930429, 12306223931, 12323826630, 12340738426, 12356959171, 12372488667, 12387326666, 12401473002, 12414927323,
  12427689227, 12439758257, 12451134042, 12461816015, 12471803554, 12481096125, 12489692989, 12497593793, 12504797826, 12511304164,
  12517111821, 12522219748, 12526626831, 12530332050, 12533334154, 12535631824, 12537223669, 12538108225, 12538284127, 12537749759,
  12536503426, 12534543351, 12531867939, 12528475384, 12524363389, 12519529988, 12513973026, 12507690078, 12500678939, 12492936956,
  12484461770, 12475250468, 12465300322, 12454608403, 12443171646, 12430986885, 12418050794, 12404359875, 12389910511, 12374698933,
  12358721211, 12341973264, 12324450792, 12306149499, 12287064695, 12267191482, 12246524741, 12225059118, 12202789007, 12179708537,
  12155811549, 12131091582, 12105541844, 12079155277, 12051924324, 12023841012, 11994896913, 11965083097, 11934390085, 11902807788,
  11870325437, 11836931535, 11802613664, 11767358418, 11731151246, 11693976251, 11655815948, 11616650894, 11576459246, 11535216094,
  11492891740, 11450091737, 11406824009, 11363075176, 11318826253, 11274085182, 11228849083, 11183208651, 11136989585, 11090272171,
  11043053398, 10995330212, 10947099519, 10898358180, 10849103014, 10799330794, 10749032346, 10698210256, 10646861157, 10594981631,
  10542568212, 10489617379, 10436119371, 10382076760, 10327485864, 10272342958, 10216644234, 10160379370, 10103550925, 10046154935,
  9988187344, 9929644044, 9870520860, 9810813548, 9750517793, 9689622280, 9628129482, 9566034861, 9503333799, 9440021595,
  9376093468, 9311632324, 9246706541, 9181134780, 9114926654, 9048061884, 8980534970, 8912355699, 8843502983, 8773971028,
  8703848952, 8633035561, 8561524675, 8489310018, 8416385153, 8342743524, 8268378453, 8193300238, 8117484717, 8040924768,
  7963613075, 7885560192, 7806740440, 7727146028, 7646787665, 7565638413, 7483747465, 7401067962, 7317571649, 7233249520,
  7148092297, 7062090484, 6975255191, 6887555506, 6798981149, 6709521578, 6619165914, 6527925468, 6435766225, 6342676330,
  6248643594, 6153689759, 6057785675, 5960865959, 5862971159, 5764074803, 5664139775, 5563191936, 5461171125, 5358112766,
  5253942463, 5148681418, 5042300839, 4934779903, 4826102701, 4716244959, 4605181199, 4492892525, 4379355302, 4264545031,
  4148437986, 4031001858, 3912232609, 3792074909, 3670496930, 3547465112, 3422943722, 3296894565, 3169277862, 3040050057,
  2909165725, 2776575527, 2642238017, 2506081331, 2368043670, 2228058006, 2086050818, 1941941416, 1795641374, 1647052132,
  1496068128, 1342558268, 1186381588, 1027375984, 865351872, 700086730, 531308898, 358686597, 181799362, 0]

private def c172_out : List Nat :=
[0, 111410138, 222225223, 332444730, 442068108, 551094782, 659524151, 767355586, 874588430, 981221996,
  1087255565, 1192688387, 1297519675, 1401748608, 1505374324, 1608395922, 1710812457, 1812622939, 1913826327, 2014421528,
  2114407391, 2213782705, 2312546190, 2410696492, 2508232175, 2605151709, 2701453458, 2797135656, 2892199671, 2986646853,
  3080478533, 3173696025, 3266300983, 3358295210, 3449679949, 3540456426, 3630625824, 3720189333, 3809148125, 3897503356,
  3985256163, 4072407639, 4158958886, 4244910988, 4330265011, 4415022003, 4499182969, 4582748868, 4665720695, 4748099481,
  4829886131, 4911081504, 4991686551, 5071702178, 5151129300, 5229968952, 5308221956, 5385889087, 5462971131, 5539468911,
  5615383176, 5690714655, 5765464059, 5839632081, 5913219395, 5986226685, 6058654618, 6130503810, 6201774860, 6272468377,
  6342584952, 6412125217, 6481089724, 6549478911, 6617293260, 6684533233, 6751199816, 6817292977, 6882813150, 6947760749,
  7012136169, 7075939784, 7139171947, 7201832990, 7263923227, 7325442914, 7386392321, 7446771698, 7506581273, 7565821252,
  7624491820, 7682593105, 7740125247, 7797088365, 7853482556, 7909307894, 7964564391, 8019252076, 8073370954, 8126921007,
  8179902191, 8232314440, 8284157664, 8335431746, 8386136506, 8436271779, 8485837374, 8534833075, 8583258639, 8631113797,
  8678398764, 8725114150, 8771259509, 8816834452, 8861838474, 8906271043, 8950131685, 8993419806, 9036134783, 9078276515,
  9119844311, 9160837450, 9201255178, 9241096709, 9280361221, 9319047860, 9357155836, 9394684224, 9431632061, 9467998348,
  9503782154, 9538982403, 9573597980, 9607627839, 9641070784, 9673925911, 9706192048, 9737867867, 9768951995, 9799443012,
  9829339452, 9858639922, 9887342857, 9915446641, 9942949607, 9969850033, 9996146273, 10021836494, 10046918803, 10071391248,
  10095252014, 10118499128, 10141130247, 10163143278, 10184535987, 10205305935, 10225450848, 10244968117, 10263855352, 10282109745,
  10299728628, 10316709179, 10333048474, 10348743511, 10363791165, 10378188181, 10391931212, 10405016794, 10417441340, 10429201145,
  10440292338, 10450711047, 10460453100, 10469514164, 10477889736, 10485575130, 10492565466, 10498855660, 10504440404, 10509314155,
  10513471117, 10516905284, 10519610267, 10521579354, 10522805481, 10523281197, 10522998623, 10521949411, 10520124686, 10517515009,
  10514110231, 10509899438, 10504870834, 10499011582, 10492307618, 10484743368, 10476301399, 10466961893, 10456701010, 10446055762,
  10435024445, 10423605327, 10411796668, 10399658307, 10387217489, 10374379794, 10361143419, 10347502275, 10333458788, 10319011098,
  10304157324, 10288895567, 10273219518, 10257131629, 10240629940, 10223712468, 10206377212, 10188617627, 10170427082, 10151812621,
  10132781370, 10113312717, 10093399804, 10073059179, 10052283949, 10031076654, 10009458984, 9987395163, 9964878047, 9941910128,
  9918498833, 9894631957, 9870307070, 9845521703, 9820273380, 9794559580, 9768382857, 9741740663, 9714625244, 9687033944,
  9658969351, 9630428776, 9601420140, 9571930060, 9541939550, 9511456548, 9480478171, 9449095111, 9417133065, 9384672317,
  9351709851, 9318242611, 9284267500, 9249781376, 9214781054, 9179263305, 9143218950, 9106650573, 9069554803, 9031928220,
  8993767352, 8955068676, 8915822427, 8876031173, 8835691229, 8794798866, 8753350272, 8711335120, 8668755966, 8625608842,
  8581889687, 8537594389, 8492718768, 8447258577, 8401209495, 8354560202, 8307313167, 8259463847, 8211007619, 8161939777,
  8112255534, 8062037791, 8011354921, 7960025579, 7908059373, 7855436017, 7802150005, 7748211118, 7693598262, 7638305637,
  7582422353, 7525847211, 7468574023, 7410596506, 7351908215, 7292502587, 7232372936, 7171529553, 7109948266, 7047621946,
  6984543268, 6920722778, 6856134787, 6790771495, 6724643600, 6657724155, 6590062343, 6521611293, 6452342740, 6382247666,
  6311316782, 6239540580, 6166930157, 6093454588, 6019103579, 5943866576, 5867732683, 5790713197, 5712774088, 5633903484,
  5554089180, 5473352900, 5391665475, 5308961504, 5225281515, 5140599014, 5054876866, 4968140907, 4880330952, 4791482401,
  4701520832, 4610467419, 4518293342, 4424977746, 4330504690, 4234849866, 4137987761, 4039899439, 3940561225, 3839948576,
  3738037722, 3634796302, 3530220227, 3424254109, 3316866058, 3208022450, 3097687479, 2985822873, 2872388767, 2757341513,
  2640635583, 2522221525, 2402057767, 2280072306, 2156203184, 2030383195, 1902538611, 1772588508, 1640444183, 1506006751,
  1369170260, 1229803139, 1087763825, 942889448, 794989400, 643839727, 489166621, 330634721, 167816399, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 369 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 239 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 68305371 68834870 1000000 tailC_130_1024 239 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 137875178031 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    137875178031 * 529499 ^ 40 ≤ 2 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 369, (runPrimalTours 369 130 1024 40 (gsInitList180 369)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 369) (b := 130) (epsP := 1024) (s_sub_b := 239) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 68305371) (bp := 68834870) (p := 529499) (q := 1000000)
    (D := 1000000000) (A := 137875178031) (B := 2) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 369 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 197) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 369 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 369 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 111410133 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 369 W14_D_FIN W14_EPS_172 (runCone 369 w14OuterCone c172_out) = 111410133 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 111410133 D24 (27668175 * 27668175) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 369 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 369 369 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 369 369 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 369, (gsSchedUQ24_180 369 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 369 w14OuterStages = (runPrimalTours 369 172 W14_EPS_172 14 (runPrimalTours 369 130 W14_EPS_PRE 40 (gsInitList180 369))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 369 w14OuterStages = (runPrimalTours 369 172 44000 14 (runPrimalTours 369 130 1024 40 (gsInitList180 369))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 369 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 369) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 369) (le_refl 369)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 369) (le_refl 369)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 111410133 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 369 W14_D_FIN W14_EPS_172
            (runCone 369 w14OuterCone (gsSchedUQ24_180 369 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 369 W14_D_FIN W14_EPS_172 (runCone 369 w14OuterCone c172_out) := hmono_n
      _ = 111410133 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((111410133 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((27668175 * 27668175 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
