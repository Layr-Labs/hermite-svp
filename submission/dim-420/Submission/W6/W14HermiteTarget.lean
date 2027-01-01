import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 420` Hermite Multiplier (`gamma = 427960 / 10000 = 42.796000`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `126045316` (`gamma_exact = 42.795936 <= 42.796000`).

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
def W14_GAMMA_NUM : Nat := 427960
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
[0, 1058347072, 2111642368, 3159885888, 4203077632, 5241217600, 6274305792, 7302342208, 8325326848, 9343259712,
  10356140800, 11363970112, 12366747648, 13364473408, 14357147392, 15344769600, 16327340032, 17304858688, 18277325568, 19244740672,
  20207104000, 21164415552, 22116675328, 23063883328, 24006039552, 24943144000, 25875196672, 26802197568, 27724146688, 28641044032,
  29552889600, 30459683392, 31361425408, 32258115648, 33149754112, 34036340800, 34917875712, 35794358848, 36665790208, 37532169792,
  38393497600, 39249773632, 40100997888, 40947170368, 41788291072, 42624360000, 43455377152, 44281342528, 45102256128, 45918117952,
  46728928000, 47534686272, 48335392768, 49131047488, 49921650432, 50707201600, 51487700992, 52263148608, 53033544448, 53798888512,
  54559180800, 55314421312, 56064610048, 56809747008, 57549832192, 58284865600, 59014847232, 59739777088, 60459655168, 61174481472,
  61884256000, 62588978752, 63288649728, 63983268928, 64672836352, 65357352000, 66036815872, 66711227968, 67380588288, 68044896832,
  68704153600, 69358358592, 70007511808, 70651613248, 71290662912, 71924660800, 72553606912, 73177501248, 73796343808, 74410134592,
  75018873600, 75622560832, 76221196288, 76814779968, 77403311872, 77986792000, 78565220352, 79138596928, 79706921728, 80270194752,
  80828416000, 81381585472, 81929703168, 82472769088, 83010783232, 83543745600, 84071656192, 84594515008, 85112322048, 85625077312,
  86132780800, 86635432512, 87133032448, 87625580608, 88113076992, 88595521600, 89072914432, 89545255488, 90012544768, 90474782272,
  90931968000, 91384101952, 91831184128, 92273214528, 92710193152, 93142120000, 93568995072, 93990818368, 94407589888, 94819309632,
  95225977600, 95627593792, 96024158208, 96415670848, 96802131712, 97183540800, 97559898112, 97931203648, 98297457408, 98658659392,
  99014809600, 99365908032, 99711954688, 100052949568, 100388892672, 100719784000, 101045623552, 101366411328, 101682147328, 101992831552,
  102298464000, 102599044672, 102894573568, 103185050688, 103470476032, 103750849600, 104026171392, 104296441408, 104561659648, 104821826112,
  105076940800, 105327003712, 105572014848, 105811974208, 106046881792, 106276737600, 106501541632, 106721293888, 106935994368, 107145643072,
  107350240000, 107549785152, 107744278528, 107933720128, 108118109952, 108297448000, 108471734272, 108640968768, 108805151488, 108964282432,
  109118361600, 109267388992, 109411364608, 109550288448, 109684160512, 109812980800, 109936749312, 110055466048, 110169131008, 110277744192,
  110381305600, 110479815232, 110573273088, 110661679168, 110745033472, 110823336000, 110896586752, 110964785728, 111027932928, 111086028352,
  111139072000, 111187063872, 111230003968, 111267892288, 111300728832, 111328513600, 111351246592, 111368927808, 111381557248, 111389134912,
  111391660800, 111389134912, 111381557248, 111368927808, 111351246592, 111328513600, 111300728832, 111267892288, 111230003968, 111187063872,
  111139072000, 111086028352, 111027932928, 110964785728, 110896586752, 110823336000, 110745033472, 110661679168, 110573273088, 110479815232,
  110381305600, 110277744192, 110169131008, 110055466048, 109936749312, 109812980800, 109684160512, 109550288448, 109411364608, 109267388992,
  109118361600, 108964282432, 108805151488, 108640968768, 108471734272, 108297448000, 108118109952, 107933720128, 107744278528, 107549785152,
  107350240000, 107145643072, 106935994368, 106721293888, 106501541632, 106276737600, 106046881792, 105811974208, 105572014848, 105327003712,
  105076940800, 104821826112, 104561659648, 104296441408, 104026171392, 103750849600, 103470476032, 103185050688, 102894573568, 102599044672,
  102298464000, 101992831552, 101682147328, 101366411328, 101045623552, 100719784000, 100388892672, 100052949568, 99711954688, 99365908032,
  99014809600, 98658659392, 98297457408, 97931203648, 97559898112, 97183540800, 96802131712, 96415670848, 96024158208, 95627593792,
  95225977600, 94819309632, 94407589888, 93990818368, 93568995072, 93142120000, 92710193152, 92273214528, 91831184128, 91384101952,
  90931968000, 90474782272, 90012544768, 89545255488, 89072914432, 88595521600, 88113076992, 87625580608, 87133032448, 86635432512,
  86132780800, 85625077312, 85112322048, 84594515008, 84071656192, 83543745600, 83010783232, 82472769088, 81929703168, 81381585472,
  80828416000, 80270194752, 79706921728, 79138596928, 78565220352, 77986792000, 77403311872, 76814779968, 76221196288, 75622560832,
  75018873600, 74410134592, 73796343808, 73177501248, 72553606912, 71924660800, 71290662912, 70651613248, 70007511808, 69358358592,
  68704153600, 68044896832, 67380588288, 66711227968, 66036815872, 65357352000, 64672836352, 63983268928, 63288649728, 62588978752,
  61884256000, 61174481472, 60459655168, 59739777088, 59014847232, 58284865600, 57549832192, 56809747008, 56064610048, 55314421312,
  54559180800, 53798888512, 53033544448, 52263148608, 51487700992, 50707201600, 49921650432, 49131047488, 48335392768, 47534686272,
  46728928000, 45918117952, 45102256128, 44281342528, 43455377152, 42624360000, 41788291072, 40947170368, 40100997888, 39249773632,
  38393497600, 37532169792, 36665790208, 35794358848, 34917875712, 34036340800, 33149754112, 32258115648, 31361425408, 30459683392,
  29552889600, 28641044032, 27724146688, 26802197568, 25875196672, 24943144000, 24006039552, 23063883328, 22116675328, 21164415552,
  20207104000, 19244740672, 18277325568, 17304858688, 16327340032, 15344769600, 14357147392, 13364473408, 12366747648, 11363970112,
  10356140800, 9343259712, 8325326848, 7302342208, 6274305792, 5241217600, 4203077632, 3159885888, 2111642368, 1058347072,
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
[0, 152104404, 303490443, 454158126, 604107459, 753338445, 901851082, 1049645366, 1196721288, 1343078835,
  1488717988, 1633638726, 1777841020, 1921324837, 2064090139, 2206136880, 2347465010, 2488074471, 2627965198, 2767137119,
  2905590154, 3043324214, 3180339203, 3316635014, 3452211531, 3587068628, 3721206168, 3854624002, 3987321968, 4119299892,
  4250557586, 4381094845, 4510911449, 4640007159, 4768381756, 4896035037, 5022966818, 5149176930, 5274665221, 5399431554,
  5523475813, 5646797893, 5769397703, 5891275167, 6012430223, 6132862822, 6252572929, 6371560522, 6489825591, 6607368138,
  6724188176, 6840285731, 6955660838, 7070313545, 7184243908, 7297451993, 7409937876, 7521701643, 7632743387, 7743063210,
  7852661222, 7961537540, 8069692289, 8177125601, 8283837615, 8389828474, 8495098330, 8599647338, 8703475660, 8806583460,
  8908970909, 9010638182, 9111585456, 9211812913, 9311320742, 9410109146, 9508178327, 9605528491, 9702159843, 9798072589,
  9893266935, 9987743088, 10081501252, 10174541637, 10266864451, 10358469900, 10449358187, 10539529513, 10628984076, 10717722071,
  10805743689, 10893049117, 10979638538, 11065512130, 11150670067, 11235112517, 11318839642, 11401851598, 11484148536, 11565730601,
  11646597932, 11726750660, 11806188908, 11884912789, 11962922407, 12040217858, 12116799227, 12192666587, 12267820002, 12342259523,
  12415985191, 12488997032, 12561295062, 12632879280, 12703749675, 12773906222, 12843348877, 12912077583, 12980092266, 13047392833,
  13113979177, 13179851169, 13245008665, 13309451498, 13373179482, 13436192410, 13498490054, 13560072161, 13620938456, 13681088639,
  13740522384, 13799239339, 13857239125, 13914521333, 13971085525, 14026931234, 14082057959, 14136465167, 14190152288, 14243118716,
  14295363806, 14346886873, 14397687191, 14447763989, 14497116449, 14545743706, 14593644843, 14640818889, 14687264816, 14732981535,
  14777967891, 14822222663, 14865744554, 14908532190, 14950584112, 14991898768, 15032474507, 15072309569, 15111402071, 15149749997,
  15187351177, 15224203267, 15260303713, 15295654637, 15330258207, 15364116471, 15397231316, 15429604674, 15461238441, 15492135196,
  15522296157, 15551723151, 15580417967, 15608382358, 15635618037, 15662126683, 15687909935, 15712969396, 15737306586, 15760923032,
  15783820225, 15805999618, 15827462625, 15848210623, 15868244902, 15887566764, 15906177471, 15924078248, 15941270280, 15957754664,
  15973532508, 15988604881, 16002972813, 16016637294, 16029599275, 16041859666, 16053419338, 16064279067, 16074439643, 16083901815,
  16092666290, 16100733734, 16108104771, 16114780658, 16120763168, 16126052665, 16130649585, 16134554205, 16137766757, 16140287546,
  16142116713, 16143254353, 16143701246, 16143457388, 16142522727, 16140897163, 16138580548, 16135572684, 16131873323, 16127482299,
  16122399261, 16116623805, 16110155476, 16102993901, 16095138514, 16086588693, 16077343904, 16067403409, 16056766854, 16045433527,
  16033402505, 16020672802, 16007243370, 15993113093, 15978280952, 15962745696, 15946506006, 15929560491, 15911907688, 15893546231,
  15874474503, 15854690810, 15834193375, 15812980604, 15791050689, 15768401334, 15745030573, 15720936251, 15696115944, 15670567445,
  15644288103, 15617275558, 15589526897, 15561039391, 15531810113, 15501835996, 15471113876, 15439640425, 15407412146, 15374425423,
  15340676485, 15306161404, 15270876097, 15234816266, 15197977613, 15160355449, 15121944876, 15082740776, 15042737794, 15001930323,
  14960312494, 14917878147, 14874620820, 14830533722, 14785609795, 14739841482, 14693220810, 14645739351, 14597388176, 14548157804,
  14498038147, 14447018437, 14395087175, 14342231945, 14288439339, 14233694807, 14177982453, 14121284790, 14063582377, 14004853369,
  13945072857, 13884211143, 13822873781, 13761068693, 13698782500, 13635996217, 13572717787, 13508944328, 13444766536, 13380010110,
  13314755337, 13248999204, 13182738659, 13115970606, 13048691908, 12980899382, 12912589803, 12843753995, 12774394546, 12704508087,
  12634091202, 12563140423, 12491652230, 12419616862, 12347036891, 12273908635, 12200228370, 12125992286, 12051190062, 11975824257,
  11899890907, 11823385956, 11746305297, 11668644753, 11590400082, 11511566967, 11432134094, 11352103937, 11271471957, 11190233535,
  11108383971, 11025918484, 10942919980, 10859456837, 10775347717, 10690602232, 10605200103, 10519135829, 10432419198, 10345029122,
  10256959808, 10168300372, 10078949622, 9988901377, 9898149361, 9806687136, 9714508147, 9621605716, 9527990141, 9433637260,
  9338539951, 9242690898, 9146100655, 9048743543, 8950611772, 8851716050, 8752029439, 8651601131, 8550384268, 8448350595,
  8345491106, 8241796523, 8137257350, 8031884697, 7925647653, 7818535936, 7710539006, 7601645982, 7491868176, 7381171573,
  7269544318, 7156974222, 7043483027, 6929041583, 6813584507, 6697152347, 6579718631, 6461246244, 6341761045, 6221202874,
  6099607155, 5976899493, 5853101088, 5728183149, 5602124854, 5474910292, 5346515190, 5216914071, 5086088037, 4954013454,
  4820665823, 4686021419, 4550047931, 4412741323, 4274046264, 4133930925, 3992361747, 3849302997, 3704716481, 3558562418,
  3410797253, 3261375561, 3110248003, 2957373133, 2802679087, 2646104066, 2487581043, 2327036495, 2164389733, 1999552331,
  1832425729, 1662904365, 1490857146, 1316143106, 1138600143, 958038671, 774236169, 586920977, 395761316, 200336721,
  0]

private def eVec130 : List Nat :=
[0, 11945381, 23829819, 35652894, 47414189, 59113294, 70749803, 82323316, 93833437, 105279778,
  116661955, 127979586, 139232300, 150419726, 161541502, 172597268, 183586670, 194509361, 205364996, 216153238,
  226873753, 237526212, 248110291, 258625673, 269072043, 279449092, 289756516, 299994016, 310161297, 320258070,
  330284050, 340238956, 350122513, 359934449, 369674503, 379342420, 388937953, 398460865, 407910926, 417287913,
  426591612, 435821815, 444978324, 454060947, 463069498, 472003801, 480863684, 489648986, 498359548, 506995222,
  515555864, 524041339, 532451517, 540786274, 549045494, 557229066, 565336885, 573368853, 581324878, 589204873,
  597008758, 604736456, 612387901, 619963026, 627461775, 634884095, 642229938, 649499261, 656692029, 663808208,
  670847772, 677810700, 684696973, 691506580, 698239513, 704895769, 711475349, 717978261, 724404514, 730754124,
  737027109, 743223494, 749343306, 755386577, 761353342, 767243642, 773057521, 778795025, 784456206, 790041120,
  795549825, 800982383, 806338861, 811619327, 816823856, 821952522, 827005406, 831982590, 836884161, 841710207,
  846460821, 851136099, 855736137, 860261039, 864710908, 869085851, 873385977, 877611400, 881762235, 885838599,
  889840613, 893768401, 897622087, 901401799, 905107669, 908739829, 912298414, 915783561, 919195410, 922534103,
  925799785, 928992600, 932112697, 935160227, 938135342, 941038196, 943868944, 946627746, 949314760, 951930149,
  954474075, 956946703, 959348202, 961678738, 963938482, 966127605, 968246282, 970294685, 972272993, 974181381,
  976020030, 977789119, 979488830, 981119347, 982680854, 984173536, 985597581, 986953176, 988240510, 989459774,
  990611160, 991694860, 992711067, 993659976, 994541783, 995356685, 996104879, 996786563, 997401936, 997951200,
  998434555, 998852203, 999204346, 999491489, 999714132, 999872770, 999967897, 1000000000, 999969564, 999877071,
  999722998, 999507819, 999232002, 998896016, 998500323, 998045382, 997531649, 996959576, 996329612, 995642202,
  994897788, 994096809, 993239700, 992326892, 991358814, 990335891, 989258545, 988127195, 986942256, 985704140,
  984413257, 983070011, 981674807, 980228044, 978730117, 977181422, 975582348, 973933283, 972234611, 970486715,
  968689972, 966844758, 964951447, 963010408, 961022009, 958986613, 956904583, 954776277, 952602050, 950382257,
  948117247, 945807369, 943452968, 941054385, 938611962, 936126035, 933596939, 931025005, 928410565, 925753943,
  923055466, 920315454, 917534228, 914712104, 911849397, 908946420, 906003481, 903020888, 899998948, 896937961,
  893838228, 890700048, 887523716, 884309526, 881057769, 877768733, 874442707, 871079973, 867680815, 864245513,
  860774344, 857267585, 853725510, 850148389, 846536493, 842890090, 839209444, 835494819, 831746476, 827964676,
  824149674, 820301727, 816421088, 812508008, 808562737, 804585523, 800576611, 796536245, 792464668, 788362118,
  784228835, 780065055, 775871012, 771646940, 767393068, 763109627, 758796844, 754454945, 750084153, 745684691,
  741256780, 736800637, 732316481, 727804527, 723264989, 718698078, 714104006, 709482982, 704835212, 700160902,
  695460257, 690733479, 685980769, 681202327, 676398351, 671569037, 666714579, 661835172, 656931007, 652002275,
  647049165, 642071864, 637094563, 632117262, 627139961, 622162660, 617185359, 612208058, 607230757, 602253456,
  597276155, 592298854, 587321553, 582344252, 577366951, 572389650, 567412349, 562435048, 557457747, 552480446,
  547503145, 542525844, 537548543, 532571242, 527593941, 522616640, 517639339, 512662038, 507684737, 502707436,
  497730135, 492752834, 487775533, 482798232, 477820931, 472843630, 467866329, 462889028, 457911727, 452934426,
  447957125, 442979824, 438002523, 433025222, 428047921, 423070620, 418093319, 413116018, 408138717, 403161416,
  398184115, 393206814, 388229513, 383252212, 378274911, 373297610, 368320309, 363343008, 358365707, 353388406,
  348411105, 343433804, 338456503, 333479202, 328501901, 323524600, 318547299, 313569998, 308592697, 303615396,
  298638095, 293660794, 288683493, 283706192, 278728891, 273751590, 268774289, 263796988, 258819687, 253842386,
  248865085, 243887784, 238910483, 233933182, 228955881, 223978580, 219001279, 214023978, 209046677, 204069376,
  199092075, 194114774, 189137473, 184160172, 179182871, 174205570, 169228268, 164250966, 159273664, 154296362,
  149319060, 144341758, 139364456, 134387154, 129409852, 124432550, 119455248, 114477946, 109500644, 104523342,
  99546040, 94568738, 89591436, 84614134, 79636832, 74659530, 69682228, 64704926, 59727624, 54750322,
  49773020, 44795718, 39818416, 34841114, 29863812, 24886510, 19909208, 14931906, 9954604, 4977302,
  0]

private def u130 : List Nat :=
[0, 152104405, 303490444, 454158127, 604107460, 753338446, 901851083, 1049645367, 1196721289, 1343078836,
  1488717989, 1633638727, 1777841021, 1921324838, 2064090140, 2206136881, 2347465011, 2488074472, 2627965199, 2767137120,
  2905590155, 3043324215, 3180339204, 3316635015, 3452211532, 3587068629, 3721206169, 3854624003, 3987321969, 4119299893,
  4250557587, 4381094846, 4510911450, 4640007160, 4768381757, 4896035038, 5022966819, 5149176931, 5274665222, 5399431555,
  5523475814, 5646797894, 5769397704, 5891275168, 6012430224, 6132862823, 6252572930, 6371560523, 6489825592, 6607368139,
  6724188177, 6840285732, 6955660839, 7070313546, 7184243909, 7297451994, 7409937877, 7521701644, 7632743388, 7743063211,
  7852661223, 7961537541, 8069692290, 8177125602, 8283837616, 8389828475, 8495098331, 8599647339, 8703475661, 8806583461,
  8908970910, 9010638183, 9111585457, 9211812914, 9311320743, 9410109147, 9508178328, 9605528492, 9702159844, 9798072590,
  9893266936, 9987743089, 10081501253, 10174541638, 10266864452, 10358469901, 10449358188, 10539529514, 10628984077, 10717722072,
  10805743690, 10893049118, 10979638539, 11065512131, 11150670068, 11235112518, 11318839643, 11401851599, 11484148537, 11565730602,
  11646597933, 11726750661, 11806188909, 11884912790, 11962922408, 12040217859, 12116799228, 12192666588, 12267820003, 12342259524,
  12415985192, 12488997033, 12561295063, 12632879281, 12703749676, 12773906223, 12843348878, 12912077584, 12980092267, 13047392834,
  13113979178, 13179851170, 13245008666, 13309451499, 13373179483, 13436192411, 13498490055, 13560072162, 13620938457, 13681088640,
  13740522385, 13799239340, 13857239126, 13914521334, 13971085526, 14026931235, 14082057960, 14136465168, 14190152289, 14243118717,
  14295363807, 14346886874, 14397687192, 14447763990, 14497116450, 14545743707, 14593644844, 14640818890, 14687264817, 14732981536,
  14777967892, 14822222664, 14865744555, 14908532191, 14950584113, 14991898769, 15032474508, 15072309570, 15111402072, 15149749998,
  15187351178, 15224203268, 15260303714, 15295654638, 15330258208, 15364116472, 15397231317, 15429604675, 15461238442, 15492135197,
  15522296158, 15551723152, 15580417968, 15608382359, 15635618038, 15662126684, 15687909936, 15712969397, 15737306587, 15760923033,
  15783820226, 15805999619, 15827462626, 15848210624, 15868244903, 15887566765, 15906177472, 15924078249, 15941270281, 15957754665,
  15973532509, 15988604882, 16002972814, 16016637295, 16029599276, 16041859667, 16053419339, 16064279068, 16074439644, 16083901816,
  16092666291, 16100733735, 16108104772, 16114780659, 16120763169, 16126052666, 16130649586, 16134554206, 16137766758, 16140287547,
  16142116714, 16143254354, 16143701247, 16143457389, 16142522728, 16140897164, 16138580549, 16135572685, 16131873324, 16127482300,
  16122399262, 16116623806, 16110155477, 16102993902, 16095138515, 16086588694, 16077343905, 16067403410, 16056766855, 16045433528,
  16033402506, 16020672803, 16007243371, 15993113094, 15978280953, 15962745697, 15946506007, 15929560492, 15911907689, 15893546232,
  15874474504, 15854690811, 15834193376, 15812980605, 15791050690, 15768401335, 15745030574, 15720936252, 15696115945, 15670567446,
  15644288104, 15617275559, 15589526898, 15561039392, 15531810114, 15501835997, 15471113877, 15439640426, 15407412147, 15374425424,
  15340676486, 15306161405, 15270876098, 15234816267, 15197977614, 15160355450, 15121944877, 15082740777, 15042737795, 15001930324,
  14960312495, 14917878148, 14874620821, 14830533723, 14785609796, 14739841483, 14693220811, 14645739352, 14597388177, 14548157805,
  14498038148, 14447018438, 14395087176, 14342231946, 14288439340, 14233694808, 14177982454, 14121284791, 14063582378, 14004853370,
  13945072858, 13884211144, 13822873782, 13761068694, 13698782501, 13635996218, 13572717788, 13508944329, 13444766537, 13380010111,
  13314755338, 13248999205, 13182738660, 13115970607, 13048691909, 12980899383, 12912589804, 12843753996, 12774394547, 12704508088,
  12634091203, 12563140424, 12491652231, 12419616863, 12347036892, 12273908636, 12200228371, 12125992287, 12051190063, 11975824258,
  11899890908, 11823385957, 11746305298, 11668644754, 11590400083, 11511566968, 11432134095, 11352103938, 11271471958, 11190233536,
  11108383972, 11025918485, 10942919981, 10859456838, 10775347718, 10690602233, 10605200104, 10519135830, 10432419199, 10345029123,
  10256959809, 10168300373, 10078949623, 9988901378, 9898149362, 9806687137, 9714508148, 9621605717, 9527990142, 9433637261,
  9338539952, 9242690899, 9146100656, 9048743544, 8950611773, 8851716051, 8752029440, 8651601132, 8550384269, 8448350596,
  8345491107, 8241796524, 8137257351, 8031884698, 7925647654, 7818535937, 7710539007, 7601645983, 7491868177, 7381171574,
  7269544319, 7156974223, 7043483028, 6929041584, 6813584508, 6697152348, 6579718632, 6461246245, 6341761046, 6221202875,
  6099607156, 5976899494, 5853101089, 5728183150, 5602124855, 5474910293, 5346515191, 5216914072, 5086088038, 4954013455,
  4820665824, 4686021420, 4550047932, 4412741324, 4274046265, 4133930926, 3992361748, 3849302998, 3704716482, 3558562419,
  3410797254, 3261375562, 3110248004, 2957373134, 2802679088, 2646104067, 2487581044, 2327036496, 2164389734, 1999552332,
  1832425730, 1662904366, 1490857147, 1316143107, 1138600144, 958038672, 774236170, 586920978, 395761317, 200336722,
  0]

private def c172_m0 : List Nat :=
[0, 126045559, 251503801, 376374791, 500658589, 624355248, 747464818, 869987343, 991922860, 1113271401,
  1234032992, 1354207653, 1473795397, 1592796230, 1711210153, 1829037161, 1946277241, 2062930374, 2178996532, 2294475679,
  2409367772, 2523672758, 2637390577, 2750521160, 2863064427, 2975020290, 3086388651, 3197169402, 3307362426, 3416967594,
  3525984767, 3634413796, 3742254519, 3849506763, 3956170343, 4062245060, 4167730705, 4272627053, 4376933867, 4480650895,
  4583777872, 4686314516, 4788260532, 4889615608, 4990379416, 5090551610, 5190131828, 5289119689, 5387514794, 5485316724,
  5582525041, 5679139286, 5775158980, 5870583619, 5965412678, 6059645607, 6153281830, 6246320746, 6338761727, 6430604115,
  6521847223, 6612490332, 6702532692, 6791973517, 6880811985, 6969047235, 7056678365, 7143704430, 7230124440, 7315937354,
  7401142079, 7485737465, 7569722301, 7653095306, 7735855126, 7818000325, 7899529373, 7980440634, 8060732344, 8140405869,
  8219462559, 8297903746, 8375730743, 8452945204, 8529548932, 8605543171, 8680929146, 8755708040, 8829881044, 8903449330,
  8976414053, 9048776350, 9120537315, 9191698049, 9262259637, 9332223144, 9401589619, 9470360066, 9538535444, 9606116749,
  9673105011, 9739501135, 9805305981, 9870520500, 9935145598, 9999182189, 10062631309, 10125493779, 10187770375, 10249461882,
  10310569124, 10371092849, 10431033787, 10490392649, 10549170127, 10607366896, 10664983640, 10722021025, 10778479668, 10834360167,
  10889663132, 10944389154, 10998538865, 11052112817, 11105111448, 11157535239, 11209384652, 11260660674, 11311363273, 11361492883,
  11411049918, 11460034772, 11508447820, 11556289414, 11603559888, 11650259554, 11696388669, 11741947503, 11786936306, 11831355305,
  11875204708, 11918484699, 11961195405, 12003336967, 12044909504, 12085913112, 12126347866, 12166213779, 12205510879, 12244239170,
  12282398635, 12319989230, 12357010889, 12393463521, 12429347011, 12464661178, 12499405856, 12533580855, 12567185959, 12600220925,
  12632685484, 12664579851, 12695904636, 12726659393, 12756843733, 12786457151, 12815499115, 12843969150, 12871866664, 12899191033,
  12925942156, 12952119342, 12977721870, 13002748987, 13027199905, 13051073803, 13074369827, 13097087188, 13119224959, 13140782178,
  13161757847, 13182151034, 13201960663, 13221185619, 13239824856, 13257877178, 13275341680, 13292217192, 13308502385, 13324195886,
  13339296276, 13353802088, 13367711929, 13381024234, 13393737387, 13405849721, 13417359514, 13428265121, 13438564707, 13448256381,
  13457338190, 13465808319, 13473664795, 13480905276, 13487527668, 13493529736, 13498909043, 13503663314, 13507789940, 13511286531,
  13514150280, 13516378517, 13517968423, 13518917071, 13519221460, 13518878466, 13517884833, 13516237215, 13513932147, 13510966042,
  13507335195, 13503035736, 13498063792, 13492415191, 13486085600, 13479070516, 13471365254, 13462964933, 13453864469, 13444058554,
  13433541646, 13422307948, 13410351454, 13397665776, 13384244201, 13370079666, 13355164719, 13339491482, 13323051606, 13305836216,
  13287835873, 13269040428, 13249438968, 13229019696, 13207769775, 13185675142, 13162720222, 13138887583, 13114157406, 13088505851,
  13062469932, 13036047943, 13009238153, 12982038822, 12954509789, 12926678300, 12898449934, 12869822888, 12840791073, 12811356914,
  12781518552, 12751274107, 12720621678, 12689554958, 12658076398, 12626184037, 12593875894, 12561149967, 12527999710, 12494418494,
  12460413361, 12425991438, 12391132114, 12355828530, 12320097233, 12283931332, 12247333366, 12210325024, 12172870531, 12134962743,
  12096604152, 12057802185, 12018544637, 11978829078, 11938653040, 11898014045, 11856909573, 11815342179, 11773309313, 11730803222,
  11687821250, 11644365985, 11600434739, 11556035431, 11511154680, 11465773498, 11419899825, 11373530776, 11326757045, 11279404328,
  11231552908, 11183199770, 11134341859, 11084976076, 11035099280, 10984708286, 10933799865, 10882364838, 10830405790, 10777919349,
  10724902094, 10671350555, 10617261208, 10562624287, 10507442362, 10451711747, 10395428713, 10338589447, 10281183624, 10223213799,
  10164676003, 10105566176, 10045880206, 9985613914, 9924763051, 9863323297, 9801283333, 9738645627, 9675405636, 9611558736,
  9547100222, 9482025307, 9416416892, 9350343350, 9283623337, 9216266459, 9148252431, 9079575747, 9010246189, 8940242661,
  8869559364, 8798285408, 8726319594, 8653655734, 8580287545, 8506208582, 8431412282, 8355891960, 8279657905, 8202685947,
  8124968956, 8046499606, 7967288444, 7887309781, 7806555817, 7725037251, 7642727135, 7559674651, 7475832930, 7391173705,
  7305687959, 7219366404, 7132199530, 7044198435, 6955332195, 6865590515, 6774962840, 6683438276, 6591028119, 6497698339,
  6403437064, 6308232088, 6212105136, 6115027039, 6016932396, 5917861735, 5817788563, 5716675743, 5614549112, 5511348486,
  5407109264, 5301757024, 5195312940, 5087748191, 4979041924, 4869178196, 4758132700, 4645879923, 4532400929, 4417672043,
  4301668723, 4184367197, 4065735105, 3945768358, 3824411569, 3701632847, 3577398568, 3451672926, 3324417649, 3195592871,
  3065154945, 2933058343, 2799253614, 2663699185, 2526323052, 2387063259, 2245852598, 2102617343, 1957276568, 1809741572,
  1659913468, 1507686306, 1352928513, 1195498527, 1035233479, 871942759, 705402415, 535338637, 361416065, 183207071,
  0]

private def c172_out : List Nat :=
[0, 126045317, 251503319, 376374071, 500657632, 624354056, 747463393, 869985686, 991920973, 1113269286,
  1234030650, 1354205086, 1473792606, 1592793218, 1711206921, 1829033711, 1946273575, 2062926493, 2178992438, 2294471374,
  2409363257, 2523668036, 2637385649, 2750516027, 2863059091, 2975014753, 3086382915, 3197163469, 3307356297, 3416961271,
  3525978252, 3634407090, 3742247624, 3849499681, 3956163076, 4062237610, 4167723073, 4272619241, 4376925876, 4480642727,
  4583769529, 4686306000, 4788251845, 4889606751, 4990370391, 5090542419, 5190122473, 5289110172, 5387505116, 5485306887,
  5582515047, 5679129137, 5775148677, 5870573164, 5965402072, 6059634852, 6153270928, 6246309699, 6338750536, 6430592782,
  6521835750, 6612478721, 6702520945, 6791961635, 6880799970, 6969035088, 7056666089, 7143692027, 7230111911, 7315924701,
  7401129304, 7485724570, 7569709287, 7653082175, 7735841880, 7817986966, 7899515902, 7980427053, 8060718654, 8140392072,
  8219448657, 8297889740, 8375716635, 8452930996, 8529534626, 8605528768, 8680914648, 8755693449, 8829866361, 8903434557,
  8976399191, 9048761401, 9120522280, 9191682931, 9262244437, 9332207864, 9401574260, 9470344629, 9538519931, 9606101162,
  9673089351, 9739485404, 9805290181, 9870504632, 9935129663, 9999166189, 10062615245, 10125477653, 10187754188, 10249445636,
  10310552820, 10371076489, 10431017372, 10490376180, 10549153606, 10607350324, 10664967018, 10722004355, 10778462952, 10834343406,
  10889646327, 10944372306, 10998521976, 11052095888, 11105094480, 11157518234, 11209367611, 11260643599, 11311346164, 11361475742,
  11411032746, 11460017571, 11508430590, 11556272157, 11603542605, 11650242246, 11696371337, 11741930149, 11786918931, 11831337911,
  11875187295, 11918467269, 11961177959, 12003319506, 12044892029, 12085895625, 12126330368, 12166196271, 12205493362, 12244221646,
  12282381104, 12319971694, 12356993349, 12393445978, 12429329466, 12464643632, 12499388311, 12533563312, 12567168418, 12600203387,
  12632667951, 12664562323, 12695887115, 12726641879, 12756826227, 12786439655, 12815481629, 12843951676, 12871849203, 12899173586,
  12925924723, 12952101925, 12977704470, 13002731604, 13027182541, 13051056459, 13074352504, 13097069886, 13119207680, 13140764923,
  13161740616, 13182133828, 13201943483, 13221168466, 13239807732, 13257860083, 13275324616, 13292200159, 13308485384, 13324178918,
  13339279342, 13353785189, 13367695066, 13381007407, 13393720598, 13405832970, 13417342802, 13428248449, 13438548076, 13448239791,
  13457321642, 13465791815, 13473648336, 13480888862, 13487511300, 13493513415, 13498892769, 13503647089, 13507773764, 13511270406,
  13514134206, 13516362495, 13517952453, 13518901154, 13519205598, 13518862659, 13517869082, 13516221520, 13513916509, 13510950462,
  13507319674, 13503020274, 13498048390, 13492399850, 13486070321, 13479055300, 13471350101, 13462949844, 13453849445, 13444043596,
  13433526754, 13422293123, 13410336697, 13397651087, 13384229581, 13370065115, 13355150238, 13339477072, 13323037268, 13305821951,
  13287821681, 13269026310, 13249424924, 13229005727, 13207755882, 13185661325, 13162706482, 13138873921, 13114143823, 13088492347,
  13062456507, 13036034597, 13009224886, 12982025634, 12954496680, 12926665270, 12898436983, 12869810016, 12840778280, 12811344200,
  12781505917, 12751261551, 12720609201, 12689542560, 12658064079, 12626171797, 12593863733, 12561137885, 12527987707, 12494406570,
  12460401516, 12425979672, 12391120427, 12355816922, 12320085704, 12283919882, 12247321995, 12210313732, 12172859318, 12134951609,
  12096593097, 12057791209, 12018533740, 11978818260, 11938642301, 11898003385, 11856898992, 11815331677, 11773298890, 11730792878,
  11687810985, 11644355799, 11600424631, 11556025402, 11511144729, 11465763626, 11419890031, 11373521061, 11326747409, 11279394771,
  11231543430, 11183190371, 11134332539, 11084966835, 11035090118, 10984699203, 10933790861, 10882355913, 10830396944, 10777910582,
  10724893406, 10671341946, 10617252678, 10562615836, 10507433990, 10451703454, 10395420499, 10338581312, 10281175568, 10223205822,
  10164668105, 10105558357, 10045872466, 9985606253, 9924755469, 9863315794, 9801275909, 9738638282, 9675398370, 9611551549,
  9547093114, 9482018278, 9416409942, 9350336479, 9283616545, 9216259746, 9148245797, 9079569192, 9010239713, 8940236264,
  8869553046, 8798279169, 8726313434, 8653649653, 8580281543, 8506202659, 8431406438, 8355886195, 8279652219, 8202680340,
  8124963427, 8046494156, 7967283073, 7887304489, 7806550604, 7725032117, 7642722080, 7559669675, 7475828033, 7391168887,
  7305683220, 7219361743, 7132194948, 7044193932, 6955327771, 6865586170, 6774958574, 6683434089, 6591024011, 6497694310,
  6403433114, 6308228217, 6212101344, 6115023326, 6016928762, 5917858180, 5817785087, 5716672346, 5614545794, 5511345247,
  5407106104, 5301753943, 5195309938, 5087745268, 4979039080, 4869175431, 4758130014, 4645877316, 4532398401, 4417669594,
  4301666353, 4184364906, 4065732893, 3945766225, 3824409515, 3701630872, 3577396672, 3451671109, 3324415911, 3195591212,
  3065153365, 2933056842, 2799252192, 2663697842, 2526321788, 2387062074, 2245851492, 2102616316, 1957275620, 1809740703,
  1659912678, 1507685595, 1352927881, 1195497974, 1035233005, 871942364, 705402099, 535338400, 361415907, 183206992,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 420 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 290 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 79291785 79906450 1000000 tailC_130_1024 290 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 172384627455 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    172384627455 * 614665 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 420, (runPrimalTours 420 130 1024 60 (gsInitList180 420)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 420) (b := 130) (epsP := 1024) (s_sub_b := 290) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 79291785) (bp := 79906450) (p := 614665) (q := 1000000)
    (D := 1000000000) (A := 172384627455) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 420 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 248) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 420 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 248) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 420 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 420 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 420 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 420 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 420 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 420 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 420 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 420 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 126045316 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 420 W14_D_FIN W14_EPS_172 (runCone 420 w14OuterCone c172_out) = 126045316 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 126045316 D24 (427960 * 427960) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 420 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 420 420 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 420 420 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 420, (gsSchedUQ24_180 420 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 420 w14OuterStages = (runPrimalTours 420 172 W14_EPS_172 20 (runPrimalTours 420 130 W14_EPS_PRE 60 (gsInitList180 420))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 420 w14OuterStages = (runPrimalTours 420 172 44000 20 (runPrimalTours 420 130 1024 60 (gsInitList180 420))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 420 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 420) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 420) (le_refl 420)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 420) (le_refl 420)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 126045316 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 420 W14_D_FIN W14_EPS_172
            (runCone 420 w14OuterCone (gsSchedUQ24_180 420 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 420 W14_D_FIN W14_EPS_172 (runCone 420 w14OuterCone c172_out) := hmono_n
      _ = 126045316 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((126045316 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((427960 * 427960 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
