import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 410` Hermite Multiplier (`gamma = 392982 / 10000 = 39.298200`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `123184265` (`gamma_exact = 39.298140 <= 39.298200`).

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
def W14_GAMMA_NUM : Nat := 392982
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 20 W14_EPS_172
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
[0, 1033088192, 2061124608, 3084109248, 4102042112, 5114923200, 6122752512, 7125530048, 8123255808, 9115929792,
  10103552000, 11086122432, 12063641088, 13036107968, 14003523072, 14965886400, 15923197952, 16875457728, 17822665728, 18764821952,
  19701926400, 20633979072, 21560979968, 22482929088, 23399826432, 24311672000, 25218465792, 26120207808, 27016898048, 27908536512,
  28795123200, 29676658112, 30553141248, 31424572608, 32290952192, 33152280000, 34008556032, 34859780288, 35705952768, 36547073472,
  37383142400, 38214159552, 39040124928, 39861038528, 40676900352, 41487710400, 42293468672, 43094175168, 43889829888, 44680432832,
  45465984000, 46246483392, 47021931008, 47792326848, 48557670912, 49317963200, 50073203712, 50823392448, 51568529408, 52308614592,
  53043648000, 53773629632, 54498559488, 55218437568, 55933263872, 56643038400, 57347761152, 58047432128, 58742051328, 59431618752,
  60116134400, 60795598272, 61470010368, 62139370688, 62803679232, 63462936000, 64117140992, 64766294208, 65410395648, 66049445312,
  66683443200, 67312389312, 67936283648, 68555126208, 69168916992, 69777656000, 70381343232, 70979978688, 71573562368, 72162094272,
  72745574400, 73324002752, 73897379328, 74465704128, 75028977152, 75587198400, 76140367872, 76688485568, 77231551488, 77769565632,
  78302528000, 78830438592, 79353297408, 79871104448, 80383859712, 80891563200, 81394214912, 81891814848, 82384363008, 82871859392,
  83354304000, 83831696832, 84304037888, 84771327168, 85233564672, 85690750400, 86142884352, 86589966528, 87031996928, 87468975552,
  87900902400, 88327777472, 88749600768, 89166372288, 89578092032, 89984760000, 90386376192, 90782940608, 91174453248, 91560914112,
  91942323200, 92318680512, 92689986048, 93056239808, 93417441792, 93773592000, 94124690432, 94470737088, 94811731968, 95147675072,
  95478566400, 95804405952, 96125193728, 96440929728, 96751613952, 97057246400, 97357827072, 97653355968, 97943833088, 98229258432,
  98509632000, 98784953792, 99055223808, 99320442048, 99580608512, 99835723200, 100085786112, 100330797248, 100570756608, 100805664192,
  101035520000, 101260324032, 101480076288, 101694776768, 101904425472, 102109022400, 102308567552, 102503060928, 102692502528, 102876892352,
  103056230400, 103230516672, 103399751168, 103563933888, 103723064832, 103877144000, 104026171392, 104170147008, 104309070848, 104442942912,
  104571763200, 104695531712, 104814248448, 104927913408, 105036526592, 105140088000, 105238597632, 105332055488, 105420461568, 105503815872,
  105582118400, 105655369152, 105723568128, 105786715328, 105844810752, 105897854400, 105945846272, 105988786368, 106026674688, 106059511232,
  106087296000, 106110028992, 106127710208, 106140339648, 106147917312, 106150443200, 106147917312, 106140339648, 106127710208, 106110028992,
  106087296000, 106059511232, 106026674688, 105988786368, 105945846272, 105897854400, 105844810752, 105786715328, 105723568128, 105655369152,
  105582118400, 105503815872, 105420461568, 105332055488, 105238597632, 105140088000, 105036526592, 104927913408, 104814248448, 104695531712,
  104571763200, 104442942912, 104309070848, 104170147008, 104026171392, 103877144000, 103723064832, 103563933888, 103399751168, 103230516672,
  103056230400, 102876892352, 102692502528, 102503060928, 102308567552, 102109022400, 101904425472, 101694776768, 101480076288, 101260324032,
  101035520000, 100805664192, 100570756608, 100330797248, 100085786112, 99835723200, 99580608512, 99320442048, 99055223808, 98784953792,
  98509632000, 98229258432, 97943833088, 97653355968, 97357827072, 97057246400, 96751613952, 96440929728, 96125193728, 95804405952,
  95478566400, 95147675072, 94811731968, 94470737088, 94124690432, 93773592000, 93417441792, 93056239808, 92689986048, 92318680512,
  91942323200, 91560914112, 91174453248, 90782940608, 90386376192, 89984760000, 89578092032, 89166372288, 88749600768, 88327777472,
  87900902400, 87468975552, 87031996928, 86589966528, 86142884352, 85690750400, 85233564672, 84771327168, 84304037888, 83831696832,
  83354304000, 82871859392, 82384363008, 81891814848, 81394214912, 80891563200, 80383859712, 79871104448, 79353297408, 78830438592,
  78302528000, 77769565632, 77231551488, 76688485568, 76140367872, 75587198400, 75028977152, 74465704128, 73897379328, 73324002752,
  72745574400, 72162094272, 71573562368, 70979978688, 70381343232, 69777656000, 69168916992, 68555126208, 67936283648, 67312389312,
  66683443200, 66049445312, 65410395648, 64766294208, 64117140992, 63462936000, 62803679232, 62139370688, 61470010368, 60795598272,
  60116134400, 59431618752, 58742051328, 58047432128, 57347761152, 56643038400, 55933263872, 55218437568, 54498559488, 53773629632,
  53043648000, 52308614592, 51568529408, 50823392448, 50073203712, 49317963200, 48557670912, 47792326848, 47021931008, 46246483392,
  45465984000, 44680432832, 43889829888, 43094175168, 42293468672, 41487710400, 40676900352, 39861038528, 39040124928, 38214159552,
  37383142400, 36547073472, 35705952768, 34859780288, 34008556032, 33152280000, 32290952192, 31424572608, 30553141248, 29676658112,
  28795123200, 27908536512, 27016898048, 26120207808, 25218465792, 24311672000, 23399826432, 22482929088, 21560979968, 20633979072,
  19701926400, 18764821952, 17822665728, 16875457728, 15923197952, 14965886400, 14003523072, 13036107968, 12063641088, 11086122432,
  10103552000, 9115929792, 8123255808, 7125530048, 6122752512, 5114923200, 4102042112, 3084109248, 2061124608, 1033088192,
  0]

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
[0, 148551757, 296385071, 443499908, 589896229, 735573990, 880533140, 1024773620, 1168295366, 1311098306,
  1453182360, 1594547440, 1735193448, 1875120278, 2014327815, 2152815932, 2290584492, 2427633345, 2563962331, 2699571275,
  2834459988, 2968628266, 3102075889, 3234802619, 3366808235, 3498092536, 3628655336, 3758496468, 3887615778, 4016013131,
  4143688410, 4270641510, 4396872340, 4522380824, 4647166899, 4771230518, 4894571645, 5017190257, 5139086345, 5260259911,
  5380710969, 5500439543, 5619445670, 5737729396, 5855290778, 5972129883, 6088246786, 6203641572, 6318314335, 6432265177,
  6545494208, 6658001546, 6769787315, 6880851647, 6991194680, 7100816559, 7209717434, 7317897462, 7425356803, 7532095623,
  7638114092, 7743412384, 7847990678, 7951849154, 8054988003, 8157407426, 8259107627, 8360088811, 8460351183, 8559894949,
  8658720315, 8756827487, 8854216671, 8950888076, 9046841910, 9142078378, 9236597685, 9330400031, 9423485614, 9515854628,
  9607507265, 9698443713, 9788664154, 9878168766, 9966957723, 10055031193, 10142389337, 10229032313, 10314960270, 10400173354,
  10484671704, 10568455451, 10651524718, 10733879618, 10815520256, 10896446726, 10976659114, 11056157494, 11134941929, 11213012470,
  11290369157, 11367012018, 11442941067, 11518156305, 11592657720, 11666445286, 11739518961, 11811878686, 11883524388, 11954455975,
  12024673338, 12094176350, 12162964865, 12231038718, 12298397722, 12365041670, 12430970333, 12496183459, 12560680773, 12624461975,
  12687526740, 12749874715, 12811505520, 12872418747, 12932613959, 12992090687, 13050848432, 13108886659, 13166204799, 13222802246,
  13278678355, 13333832442, 13388263779, 13441971596, 13494955075, 13547213352, 13598745509, 13649550575, 13699627522, 13748975260,
  13797592636, 13845478427, 13892631338, 13939049994, 13984732935, 14029678611, 14073885370, 14117351451, 14160074973, 14202053918,
  14243286118, 14283769228, 14323500693, 14362482637, 14400717227, 14438206511, 14474952375, 14510956752, 14546221539, 14580749314,
  14614541295, 14647599309, 14679925145, 14711520555, 14742387254, 14772526919, 14801941190, 14830631670, 14858599879, 14885847345,
  14912375558, 14938185970, 14963279996, 14987659013, 15011324312, 15034277193, 15056518920, 15078050716, 15098873767, 15118989170,
  15138398033, 15157101425, 15175100376, 15192395877, 15208988877, 15224880288, 15240070980, 15254561729, 15268353325, 15281446517,
  15293842012, 15305540476, 15316542532, 15326849438, 15336462967, 15345383483, 15353611423, 15361147062, 15367990633, 15374142441,
  15379602627, 15384371286, 15388449198, 15391836359, 15394532717, 15396538173, 15397852577, 15398475732, 15398407391, 15397647387,
  15396195368, 15394050932, 15391213622, 15387683066, 15383458699, 15378539898, 15372926128, 15366616652, 15359611116, 15351908808,
  15343508805, 15334410122, 15324611709, 15314112452, 15302911330, 15291007094, 15278398424, 15265083929, 15251062145, 15236331707,
  15220890999, 15204738325, 15187871910, 15170290158, 15151991262, 15132972927, 15113233186, 15092769883, 15071580595, 15049663116,
  15027014793, 15003633267, 14979515625, 14954659139, 14929060880, 14902717783, 14875626682, 14847784251, 14819186991, 14789831287,
  14759713369, 14728829307, 14697175019, 14664746207, 14631538574, 14597547430, 14562767877, 14527194796, 14490822833, 14453646381,
  14415659571, 14376856243, 14337229935, 14296773856, 14255480948, 14213343655, 14170354003, 14126503563, 14081783407, 14036184054,
  13989695417, 13942306726, 13894006484, 13844782273, 13794620687, 13743507175, 13691425840, 13638359196, 13584287802, 13529189814,
  13473040321, 13415809627, 13358103284, 13299929216, 13241274042, 13182118779, 13122471368, 13062328928, 13001782155, 12940656749,
  12879032995, 12816907882, 12754278356, 12691141323, 12627493644, 12563332138, 12498653578, 12433448789, 12367720359, 12301464920,
  12234679054, 12167359294, 12099502121, 12031097772, 11962148820, 11892651584, 11822602338, 11751997274, 11680826070, 11609091285,
  11536788955, 11463915024, 11390465384, 11316435860, 11241822208, 11166620113, 11090818260, 11014419122, 10937418161, 10859810758,
  10781592214, 10702757746, 10623390261, 10543558138, 10463080037, 10381965571, 10300194461, 10217761207, 10134675596, 10050916540,
  9966478245, 9881449828, 9795730097, 9709312871, 9622191874, 9534360669, 9445812700, 9356541289, 9266556734, 9175834873,
  9084368584, 8992150550, 8899191327, 8805465235, 8710964483, 8615699780, 8519644188, 8422846900, 8325261057, 8226858403,
  8127629933, 8027566370, 7926658217, 7824916583, 7722310558, 7618829861, 7514463950, 7409201946, 7303055159, 7195989576,
  7087993341, 6979054265, 6869194090, 6758383665, 6646557608, 6533756468, 6419953771, 6305112403, 6189258223, 6072331071,
  5954366372, 5835289729, 5715122344, 5593835425, 5471408149, 5347824607, 5223060525, 5097090425, 4969895411, 4841451848,
  4711735236, 4580721851, 4448379383, 4314703794, 4179639754, 4043155434, 3905217276, 3765789546, 3624834049, 3482311005,
  3338176860, 3192386187, 3044889649, 2895645798, 2744582772, 2591638771, 2436746767, 2279833239, 2120817497, 1959611115,
  1796115532, 1630225188, 1461808988, 1290725968, 1116814024, 939883572, 759712090, 576027918, 388499277, 196705701,
  0]

private def eVec130 : List Nat :=
[0, 12371744, 24677089, 36915586, 49086790, 61190262, 73225570, 85192287, 97089991, 108918267,
  120676705, 132364902, 143982458, 155528982, 167004085, 178407386, 189738509, 200997084, 212182746, 223295135,
  234333896, 245298682, 256189148, 267004957, 277745780, 288411299, 299001203, 309515193, 319952977, 330314273,
  340598807, 350806314, 360936539, 370989234, 380964159, 390861085, 400679787, 410420051, 420081670, 429664446,
  439168186, 448592708, 457937835, 467203398, 476389236, 485495195, 494521127, 503466892, 512332356, 521117394,
  529821886, 538445717, 546988782, 555450980, 563832217, 572132406, 580351464, 588489317, 596545895, 604521133,
  612414974, 620227366, 627958262, 635607621, 643175408, 650661592, 658066148, 665389057, 672630304, 679789879,
  686867778, 693864000, 700778553, 707611444, 714362689, 721032308, 727620323, 734126762, 740551660, 746895052,
  753156979, 759337488, 765436627, 771454450, 777391014, 783246382, 789020618, 794713791, 800325975, 805857246,
  811307684, 816677372, 821966399, 827174854, 832302831, 837350429, 842317747, 847204889, 852011963, 856739078,
  861386348, 865953888, 870441818, 874850260, 879179338, 883429179, 887599915, 891691678, 895704604, 899638830,
  903494499, 907271751, 910970735, 914591597, 918134488, 921599560, 924986970, 928296873, 931529429, 934684800,
  937763150, 940764643, 943689448, 946537735, 949309674, 952005440, 954625207, 957169154, 959637457, 962030299,
  964347862, 966590329, 968757886, 970850721, 972869022, 974812979, 976682784, 978478630, 980200712, 981849226,
  983424369, 984926340, 986355339, 987711567, 988995226, 990206520, 991345654, 992412834, 993408266, 994332159,
  995184722, 995966165, 996676699, 997316870, 997887218, 998388282, 998820593, 999184681, 999481071, 999710283,
  999872834, 999969236, 1000000000, 999965629, 999866625, 999703484, 999476701, 999186764, 998834160, 998419371,
  997942874, 997405145, 996806655, 996147870, 995429256, 994651271, 993814373, 992919015, 991965647, 990954715,
  989886661, 988761925, 987580943, 986344148, 985051969, 983704832, 982303160, 980847372, 979337885, 977775111,
  976159461, 974491342, 972771156, 970999304, 969176185, 967302192, 965377716, 963403146, 961378868, 959305263,
  957182711, 955011588, 952792269, 950525124, 948210520, 945848824, 943440396, 940985597, 938484784, 935938310,
  933346526, 930709781, 928028421, 925302789, 922533226, 919720069, 916863655, 913964314, 911022379, 908038176,
  905012031, 901944266, 898835202, 895685156, 892494443, 889263376, 885992266, 882681420, 879331145, 875941743,
  872513516, 869046762, 865541778, 861998857, 858418292, 854800371, 851145384, 847453613, 843725343, 839960855,
  836160426, 832324333, 828452852, 824546253, 820604807, 816628782, 812618444, 808574057, 804495883, 800384181,
  796239211, 792061227, 787850484, 783607233, 779331725, 775024207, 770684927, 766314128, 761912052, 757478941,
  753015033, 748520565, 743995773, 739440888, 734856143, 730241768, 725597990, 720925036, 716223130, 711492494,
  706733351, 701945918, 697130414, 692287054, 687416054, 682517624, 677591978, 672639323, 667659868, 662653818,
  657621379, 652562754, 647504128, 642445502, 637386876, 632328250, 627269624, 622210998, 617152372, 612093746,
  607035120, 601976494, 596917868, 591859242, 586800616, 581741990, 576683364, 571624738, 566566112, 561507486,
  556448860, 551390234, 546331608, 541272982, 536214356, 531155730, 526097104, 521038478, 515979852, 510921226,
  505862600, 500803974, 495745348, 490686722, 485628096, 480569470, 475510844, 470452218, 465393592, 460334966,
  455276340, 450217714, 445159088, 440100462, 435041836, 429983210, 424924584, 419865958, 414807332, 409748706,
  404690080, 399631454, 394572828, 389514202, 384455576, 379396950, 374338324, 369279698, 364221072, 359162446,
  354103820, 349045194, 343986568, 338927942, 333869316, 328810690, 323752064, 318693438, 313634812, 308576186,
  303517560, 298458934, 293400308, 288341682, 283283056, 278224430, 273165804, 268107178, 263048552, 257989926,
  252931300, 247872674, 242814048, 237755422, 232696796, 227638170, 222579544, 217520918, 212462292, 207403666,
  202345040, 197286414, 192227788, 187169162, 182110536, 177051910, 171993284, 166934658, 161876032, 156817406,
  151758780, 146700154, 141641528, 136582902, 131524276, 126465650, 121407024, 116348398, 111289772, 106231146,
  101172520, 96113894, 91055268, 85996642, 80938016, 75879390, 70820764, 65762138, 60703512, 55644886,
  50586260, 45527634, 40469008, 35410382, 30351756, 25293130, 20234504, 15175878, 10117252, 5058626,
  0]

private def u130 : List Nat :=
[0, 148551758, 296385072, 443499909, 589896230, 735573991, 880533141, 1024773621, 1168295367, 1311098307,
  1453182361, 1594547441, 1735193449, 1875120279, 2014327816, 2152815933, 2290584493, 2427633346, 2563962332, 2699571276,
  2834459989, 2968628267, 3102075890, 3234802620, 3366808236, 3498092537, 3628655337, 3758496469, 3887615779, 4016013132,
  4143688411, 4270641511, 4396872341, 4522380825, 4647166900, 4771230519, 4894571646, 5017190258, 5139086346, 5260259912,
  5380710970, 5500439544, 5619445671, 5737729397, 5855290779, 5972129884, 6088246787, 6203641573, 6318314336, 6432265178,
  6545494209, 6658001547, 6769787316, 6880851648, 6991194681, 7100816560, 7209717435, 7317897463, 7425356804, 7532095624,
  7638114093, 7743412385, 7847990679, 7951849155, 8054988004, 8157407427, 8259107628, 8360088812, 8460351184, 8559894950,
  8658720316, 8756827488, 8854216672, 8950888077, 9046841911, 9142078379, 9236597686, 9330400032, 9423485615, 9515854629,
  9607507266, 9698443714, 9788664155, 9878168767, 9966957724, 10055031194, 10142389338, 10229032314, 10314960271, 10400173355,
  10484671705, 10568455452, 10651524719, 10733879619, 10815520257, 10896446727, 10976659115, 11056157495, 11134941930, 11213012471,
  11290369158, 11367012019, 11442941068, 11518156306, 11592657721, 11666445287, 11739518962, 11811878687, 11883524389, 11954455976,
  12024673339, 12094176351, 12162964866, 12231038719, 12298397723, 12365041671, 12430970334, 12496183460, 12560680774, 12624461976,
  12687526741, 12749874716, 12811505521, 12872418748, 12932613960, 12992090688, 13050848433, 13108886660, 13166204800, 13222802247,
  13278678356, 13333832443, 13388263780, 13441971597, 13494955076, 13547213353, 13598745510, 13649550576, 13699627523, 13748975261,
  13797592637, 13845478428, 13892631339, 13939049995, 13984732936, 14029678612, 14073885371, 14117351452, 14160074974, 14202053919,
  14243286119, 14283769229, 14323500694, 14362482638, 14400717228, 14438206512, 14474952376, 14510956753, 14546221540, 14580749315,
  14614541296, 14647599310, 14679925146, 14711520556, 14742387255, 14772526920, 14801941191, 14830631671, 14858599880, 14885847346,
  14912375559, 14938185971, 14963279997, 14987659014, 15011324313, 15034277194, 15056518921, 15078050717, 15098873768, 15118989171,
  15138398034, 15157101426, 15175100377, 15192395878, 15208988878, 15224880289, 15240070981, 15254561730, 15268353326, 15281446518,
  15293842013, 15305540477, 15316542533, 15326849439, 15336462968, 15345383484, 15353611424, 15361147063, 15367990634, 15374142442,
  15379602628, 15384371287, 15388449199, 15391836360, 15394532718, 15396538174, 15397852578, 15398475733, 15398407392, 15397647388,
  15396195369, 15394050933, 15391213623, 15387683067, 15383458700, 15378539899, 15372926129, 15366616653, 15359611117, 15351908809,
  15343508806, 15334410123, 15324611710, 15314112453, 15302911331, 15291007095, 15278398425, 15265083930, 15251062146, 15236331708,
  15220891000, 15204738326, 15187871911, 15170290159, 15151991263, 15132972928, 15113233187, 15092769884, 15071580596, 15049663117,
  15027014794, 15003633268, 14979515626, 14954659140, 14929060881, 14902717784, 14875626683, 14847784252, 14819186992, 14789831288,
  14759713370, 14728829308, 14697175020, 14664746208, 14631538575, 14597547431, 14562767878, 14527194797, 14490822834, 14453646382,
  14415659572, 14376856244, 14337229936, 14296773857, 14255480949, 14213343656, 14170354004, 14126503564, 14081783408, 14036184055,
  13989695418, 13942306727, 13894006485, 13844782274, 13794620688, 13743507176, 13691425841, 13638359197, 13584287803, 13529189815,
  13473040322, 13415809628, 13358103285, 13299929217, 13241274043, 13182118780, 13122471369, 13062328929, 13001782156, 12940656750,
  12879032996, 12816907883, 12754278357, 12691141324, 12627493645, 12563332139, 12498653579, 12433448790, 12367720360, 12301464921,
  12234679055, 12167359295, 12099502122, 12031097773, 11962148821, 11892651585, 11822602339, 11751997275, 11680826071, 11609091286,
  11536788956, 11463915025, 11390465385, 11316435861, 11241822209, 11166620114, 11090818261, 11014419123, 10937418162, 10859810759,
  10781592215, 10702757747, 10623390262, 10543558139, 10463080038, 10381965572, 10300194462, 10217761208, 10134675597, 10050916541,
  9966478246, 9881449829, 9795730098, 9709312872, 9622191875, 9534360670, 9445812701, 9356541290, 9266556735, 9175834874,
  9084368585, 8992150551, 8899191328, 8805465236, 8710964484, 8615699781, 8519644189, 8422846901, 8325261058, 8226858404,
  8127629934, 8027566371, 7926658218, 7824916584, 7722310559, 7618829862, 7514463951, 7409201947, 7303055160, 7195989577,
  7087993342, 6979054266, 6869194091, 6758383666, 6646557609, 6533756469, 6419953772, 6305112404, 6189258224, 6072331072,
  5954366373, 5835289730, 5715122345, 5593835426, 5471408150, 5347824608, 5223060526, 5097090426, 4969895412, 4841451849,
  4711735237, 4580721852, 4448379384, 4314703795, 4179639755, 4043155435, 3905217277, 3765789547, 3624834050, 3482311006,
  3338176861, 3192386188, 3044889650, 2895645799, 2744582773, 2591638772, 2436746768, 2279833240, 2120817498, 1959611116,
  1796115533, 1630225189, 1461808989, 1290725969, 1116814025, 939883573, 759712091, 576027919, 388499278, 196705702,
  0]

private def c172_m0 : List Nat :=
[0, 123184395, 245781873, 367792442, 489216101, 610052846, 730302664, 849965535, 969041432, 1087530320,
  1205432154, 1322746882, 1439474444, 1555614770, 1671167781, 1786133389, 1900511496, 2014301994, 2127504765, 2240119681,
  2352146603, 2463585381, 2574435854, 2684697849, 2794371181, 2903455651, 3011951049, 3119857151, 3227173720, 3333900504,
  3440037237, 3545583639, 3650539413, 3754904248, 3858677815, 3961859770, 4064449749, 4166447372, 4267852240, 4368663934,
  4468882016, 4568506027, 4667535486, 4765969892, 4863808718, 4961051415, 5057697407, 5153746093, 5249196844, 5344049003,
  5438301883, 5531954765, 5625006899, 5717457498, 5809305741, 5900550767, 5991191674, 6081227517, 6170657305, 6259479998,
  6347694503, 6435299670, 6522294287, 6608677074, 6694446677, 6779601660, 6864140493, 6948061540, 7031363036, 7114046348,
  7196112826, 7277563801, 7358400587, 7438624838, 7518238357, 7597242387, 7675638154, 7753426841, 7830609638, 7907187718,
  7983162236, 8058534328, 8133305089, 8207475620, 8281047005, 8354020311, 8426396585, 8498176832, 8569362011, 8639953117,
  8709951181, 8779357108, 8848171758, 8916396081, 8984030983, 9051077379, 9117536305, 9183408582, 9248694985, 9313396300,
  9377513350, 9441046884, 9503997632, 9566366304, 9628153593, 9689360173, 9749986729, 9810033927, 9869502384, 9928392697,
  9986705477, 10044441314, 10101600841, 10158184609, 10214193056, 10269626664, 10324485895, 10378771736, 10432484154, 10485623583,
  10538190438, 10590185113, 10641607982, 10692459399, 10742739696, 10792449185, 10841588123, 10890156781, 10938155409, 10985584234,
  11032443463, 11078733280, 11124453813, 11169605202, 11214187567, 11258201004, 11301645587, 11344521329, 11386828259, 11428566381,
  11469735677, 11510336104, 11550367595, 11589830060, 11628723383, 11667047383, 11704801896, 11741986730, 11778601669, 11814646471,
  11850120866, 11885025069, 11919359691, 11953124285, 11986318463, 12018941720, 12050993522, 12082473397, 12113380751, 12143714960,
  12173475923, 12202662950, 12231275320, 12259312279, 12286773039, 12313656780, 12339962648, 12365689852, 12390837467, 12415404531,
  12439390045, 12462793077, 12485612551, 12507847353, 12529496437, 12550558606, 12571032956, 12590918316, 12610213357, 12628916707,
  12647026946, 12664542607, 12681462298, 12697784453, 12713507457, 12728629642, 12743149286, 12757064744, 12770374182, 12783075708,
  12795167370, 12806647353, 12817513683, 12827764018, 12837396264, 12846408187, 12854797349, 12862561476, 12869697958, 12876204406,
  12882078011, 12887316105, 12891915868, 12895874374, 12899188621, 12901855485, 12903871711, 12905233952, 12905938743, 12905982497,
  12905361510, 12904071911, 12902109828, 12899471088, 12896151359, 12892146137, 12887450737, 12882060279, 12875969678, 12869173626,
  12861666582, 12853442748, 12844496118, 12834820304, 12824408594, 12813253924, 12801348842, 12788685470, 12775255460, 12761049936,
  12746059460, 12730273882, 12713682289, 12696272884, 12678032831, 12658948066, 12639003015, 12618180244, 12596459936, 12573818250,
  12550792200, 12527380080, 12503580159, 12479390697, 12454871533, 12430049913, 12404831416, 12379214239, 12353192293, 12326768003,
  12299939510, 12272704934, 12245062374, 12217005523, 12188536832, 12159654340, 12130356066, 12100640008, 12070499620, 12039928273,
  12008933009, 11977520955, 11945671500, 11913377785, 11880656357, 11847500325, 11813912228, 11779913755, 11745469131, 11710571212,
  11675222490, 11639430392, 11603182713, 11566477023, 11529310854, 11491681728, 11453587125, 11415029600, 11376006603, 11336510381,
  11296538278, 11256092882, 11215171505, 11173782066, 11131911184, 11089539871, 11046676067, 11003316887, 10959553025, 10915210177,
  10870368626, 10825025357, 10779177315, 10732821401, 10685954474, 10638573349, 10590674797, 10542249639, 10493300460, 10443823888,
  10393816502, 10343274832, 10292195354, 10240568302, 10188396246, 10135675500, 10082402335, 10028572938, 9974176984, 9919217028,
  9863689101, 9807589143, 9750913042, 9693656619, 9635815625, 9577385740, 9518355645, 9458727808, 9398497686, 9337660655,
  9276212010, 9214146964, 9151548418, 9088484745, 9024774601, 8960427592, 8895423433, 8829756618, 8763436929, 8696443270,
  8628769842, 8560505755, 8491549810, 8421895819, 8351537499, 8280468405, 8208681974, 8136171521, 8062947335, 7988985246,
  7914278124, 7838818643, 7762617350, 7685648556, 7607904461, 7529395764, 7450095517, 7370052902, 7289221050, 7207571694,
  7125095817, 7041784131, 6957627126, 6872635900, 6786779529, 6700047718, 6612429912, 6523915217, 6434514929, 6344195018,
  6252943612, 6160748505, 6067631422, 5973563195, 5878478421, 5782417629, 5685354326, 5587251375, 5488134613, 5387943856,
  5286714503, 5184372132, 5080937917, 4976383037, 4870686639, 4763832780, 4655797153, 4546554245, 4436085120, 4324366103,
  4211372652, 4097080995, 3981458772, 3864501894, 3746154974, 3626386121, 3505161711, 3382445938, 3258200530, 3132385621,
  3004957564, 2875870831, 2745075971, 2612531411, 2478165147, 2341915223, 2203714431, 2063489045, 1921158139, 1776633012,
  1629814777, 1480597484, 1328849560, 1174429443, 1017174264, 856893413, 693362938, 526309029, 355396326, 180197201,
  0]

private def c172_out : List Nat :=
[0, 123184266, 245781617, 367792059, 489215593, 610052213, 730301907, 849964655, 969040430, 1087529196,
  1205430910, 1322745519, 1439472963, 1555613171, 1671166066, 1786131558, 1900509550, 2014299934, 2127502592, 2240117396,
  2352144207, 2463582876, 2574433240, 2684695127, 2794368352, 2903452716, 3011948009, 3119854007, 3227170473, 3333897155,
  3440033787, 3545580088, 3650535763, 3754900500, 3858673970, 3961855828, 4064445712, 4166443241, 4267848016, 4368659618,
  4468877608, 4568501528, 4667530898, 4765965215, 4863803954, 4961046564, 5057692471, 5153741072, 5249191740, 5344043816,
  5438296614, 5531949416, 5625001470, 5717451991, 5809300156, 5900545105, 5991185936, 6081221704, 6170651418, 6259474038,
  6347688471, 6435293567, 6522288114, 6608670832, 6694440367, 6779595283, 6864134050, 6948055032, 7031356464, 7114039713,
  7196106129, 7277557043, 7358393769, 7438617961, 7518231422, 7597235395, 7675631105, 7753419736, 7830602478, 7907180504,
  7983154969, 8058527009, 8133297719, 8207468200, 8281039536, 8354012793, 8426389020, 8498169220, 8569354353, 8639945414,
  8709943434, 8779349318, 8848163925, 8916388207, 8984023069, 9051069425, 9117528312, 9183400550, 9248686916, 9313388194,
  9377505209, 9441038708, 9503989422, 9566358061, 9628145318, 9689351866, 9749978391, 9810025559, 9869493986, 9928384271,
  9986697023, 10044432833, 10101592333, 10158176075, 10214184498, 10269618082, 10324477290, 10378763108, 10432475504, 10485614912,
  10538181747, 10590176403, 10641599253, 10692450651, 10742730930, 10792440402, 10841579324, 10890147967, 10938146580, 10985575391,
  11032434606, 11078724410, 11124444930, 11169596308, 11214178662, 11258192089, 11301636663, 11344512396, 11386819318, 11428557433,
  11469726722, 11510327142, 11550358628, 11589821088, 11628714406, 11667038403, 11704792912, 11741977743, 11778592680, 11814637480,
  11850111874, 11885016077, 11919350700, 11953115295, 11986309474, 12018932733, 12050984538, 12082464416, 12113371774, 12143705988,
  12173466956, 12202653989, 12231266365, 12259303330, 12286764098, 12313647847, 12339953723, 12365680936, 12390828560, 12415395634,
  12439381158, 12462784201, 12485603687, 12507838501, 12529487598, 12550549780, 12571024144, 12590909518, 12610204574, 12628907939,
  12647018194, 12664533872, 12681453580, 12697775752, 12713498774, 12728620977, 12743140640, 12757056118, 12770365576, 12783067122,
  12795158804, 12806638808, 12817505160, 12827755517, 12837387786, 12846399732, 12854788917, 12862553068, 12869689574, 12876196047,
  12882069678, 12887307798, 12891907587, 12895866119, 12899180394, 12901847286, 12903863540, 12905225809, 12905930629, 12905974413,
  12905353456, 12904063887, 12902101834, 12899463125, 12896143427, 12892138237, 12887442869, 12882052443, 12875961875, 12869165857,
  12861658847, 12853435047, 12844488452, 12834812673, 12824400998, 12813246363, 12801341317, 12788677982, 12775248009, 12761042523,
  12746052085, 12730266545, 12713674990, 12696265624, 12678025610, 12658940884, 12638995872, 12618173142, 12596452875, 12573811230,
  12550785221, 12527373142, 12503573262, 12479383841, 12454864718, 12430043139, 12404824683, 12379207547, 12353185642, 12326761393,
  12299932941, 12272698406, 12245055887, 12216999077, 12188530427, 12159647976, 12130349743, 12100633726, 12070493379, 12039922073,
  12008926850, 11977514837, 11945665423, 11913371749, 11880650362, 11847494371, 11813906315, 11779907883, 11745463300, 11710565422,
  11675216741, 11639424684, 11603177046, 11566471397, 11529305269, 11491676184, 11453581622, 11415024138, 11376001182, 11336505001,
  11296532939, 11256087584, 11215166248, 11173776850, 11131906009, 11089534737, 11046670974, 11003311835, 10959548014, 10915205207,
  10870363697, 10825020469, 10779172468, 10732816595, 10685949709, 10638568625, 10590670114, 10542244997, 10493295859, 10443819328,
  10393811983, 10343270354, 10292190917, 10240563906, 10188391891, 10135671186, 10082398062, 10028568706, 9974172793, 9919212878,
  9863684992, 9807585076, 9750909017, 9693652635, 9635811682, 9577381838, 9518351784, 9458723988, 9398493907, 9337656917,
  9276208313, 9214143308, 9151544803, 9088481171, 9024771068, 8960424100, 8895419982, 8829753209, 8763433561, 8696439944,
  8628766557, 8560502512, 8491546608, 8421892658, 8351534379, 8280465326, 8208678936, 8136168524, 8062944379, 7988982331,
  7914275250, 7838815810, 7762614558, 7685645805, 7607901751, 7529393095, 7450092889, 7370050315, 7289218504, 7207569189,
  7125093354, 7041781709, 6957624745, 6872633560, 6786777230, 6700045460, 6612427695, 6523913041, 6434512794, 6344192924,
  6252941559, 6160746493, 6067629451, 5973561265, 5878476532, 5782415781, 5685352519, 5587249609, 5488132888, 5387942172,
  5286712860, 5184370530, 5080936356, 4976381517, 4870685160, 4763831342, 4655795757, 4546552890, 4436083806, 4324364831,
  4211371421, 4097079805, 3981457624, 3864500787, 3746153908, 3626385096, 3505160727, 3382444995, 3258199628, 3132384760,
  3004956744, 2875870052, 2745075233, 2612530714, 2478164491, 2341914608, 2203713857, 2063488512, 1921157647, 1776632561,
  1629814367, 1480597115, 1328849232, 1174429156, 1017174018, 856893208, 693362774, 526308906, 355396244, 180197160,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 410 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 280 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 77351238 77950860 1000000 tailC_130_1024 280 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 165337878507 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    165337878507 * 599622 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 410, (runPrimalTours 410 130 1024 60 (gsInitList180 410)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 410) (b := 130) (epsP := 1024) (s_sub_b := 280) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 77351238) (bp := 77950860) (p := 599622) (q := 1000000)
    (D := 1000000000) (A := 165337878507) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 410 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 238) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 410 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 238) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 410 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 410 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 410 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 410 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 410 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 410 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 410 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 410 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 123184265 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 410 W14_D_FIN W14_EPS_172 (runCone 410 w14OuterCone c172_out) = 123184265 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 123184265 D24 (392982 * 392982) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 410 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 410 410 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 410 410 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 410, (gsSchedUQ24_180 410 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 410 w14OuterStages = (runPrimalTours 410 172 W14_EPS_172 20 (runPrimalTours 410 130 W14_EPS_PRE 60 (gsInitList180 410))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 410 w14OuterStages = (runPrimalTours 410 172 44000 20 (runPrimalTours 410 130 1024 60 (gsInitList180 410))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 410 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 410) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 410) (le_refl 410)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 410) (le_refl 410)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 123184265 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 410 W14_D_FIN W14_EPS_172
            (runCone 410 w14OuterCone (gsSchedUQ24_180 410 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 410 W14_D_FIN W14_EPS_172 (runCone 410 w14OuterCone c172_out) := hmono_n
      _ = 123184265 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((123184265 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((392982 * 392982 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
