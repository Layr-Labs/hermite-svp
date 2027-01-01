import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 365` Hermite Multiplier (`gamma = 26718172 / 1000000 = 26.718172`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `110237815` (`gamma_exact = 26.718144 <= 26.718172`).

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
def W14_GAMMA_NUM : Nat := 26718172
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
[0, 919423232, 1833794688, 2743114368, 3647382272, 4546598400, 5440762752, 6329875328, 7213936128, 8092945152,
  8966902400, 9835807872, 10699661568, 11558463488, 12412213632, 13260912000, 14104558592, 14943153408, 15776696448, 16605187712,
  17428627200, 18247014912, 19060350848, 19868635008, 20671867392, 21470048000, 22263176832, 23051253888, 23834279168, 24612252672,
  25385174400, 26153044352, 26915862528, 27673628928, 28426343552, 29174006400, 29916617472, 30654176768, 31386684288, 32114140032,
  32836544000, 33553896192, 34266196608, 34973445248, 35675642112, 36372787200, 37064880512, 37751922048, 38433911808, 39110849792,
  39782736000, 40449570432, 41111353088, 41768083968, 42419763072, 43066390400, 43707965952, 44344489728, 44975961728, 45602381952,
  46223750400, 46840067072, 47451331968, 48057545088, 48658706432, 49254816000, 49845873792, 50431879808, 51012834048, 51588736512,
  52159587200, 52725386112, 53286133248, 53841828608, 54392472192, 54938064000, 55478604032, 56014092288, 56544528768, 57069913472,
  57590246400, 58105527552, 58615756928, 59120934528, 59621060352, 60116134400, 60606156672, 61091127168, 61571045888, 62045912832,
  62515728000, 62980491392, 63440203008, 63894862848, 64344470912, 64789027200, 65228531712, 65662984448, 66092385408, 66516734592,
  66936032000, 67350277632, 67759471488, 68163613568, 68562703872, 68956742400, 69345729152, 69729664128, 70108547328, 70482378752,
  70851158400, 71214886272, 71573562368, 71927186688, 72275759232, 72619280000, 72957748992, 73291166208, 73619531648, 73942845312,
  74261107200, 74574317312, 74882475648, 75185582208, 75483636992, 75776640000, 76064591232, 76347490688, 76625338368, 76898134272,
  77165878400, 77428570752, 77686211328, 77938800128, 78186337152, 78428822400, 78666255872, 78898637568, 79125967488, 79348245632,
  79565472000, 79777646592, 79984769408, 80186840448, 80383859712, 80575827200, 80762742912, 80944606848, 81121419008, 81293179392,
  81459888000, 81621544832, 81778149888, 81929703168, 82076204672, 82217654400, 82354052352, 82485398528, 82611692928, 82732935552,
  82849126400, 82960265472, 83066352768, 83167388288, 83263372032, 83354304000, 83440184192, 83521012608, 83596789248, 83667514112,
  83733187200, 83793808512, 83849378048, 83899895808, 83945361792, 83985776000, 84021138432, 84051449088, 84076707968, 84096915072,
  84112070400, 84122173952, 84127225728, 84127225728, 84122173952, 84112070400, 84096915072, 84076707968, 84051449088, 84021138432,
  83985776000, 83945361792, 83899895808, 83849378048, 83793808512, 83733187200, 83667514112, 83596789248, 83521012608, 83440184192,
  83354304000, 83263372032, 83167388288, 83066352768, 82960265472, 82849126400, 82732935552, 82611692928, 82485398528, 82354052352,
  82217654400, 82076204672, 81929703168, 81778149888, 81621544832, 81459888000, 81293179392, 81121419008, 80944606848, 80762742912,
  80575827200, 80383859712, 80186840448, 79984769408, 79777646592, 79565472000, 79348245632, 79125967488, 78898637568, 78666255872,
  78428822400, 78186337152, 77938800128, 77686211328, 77428570752, 77165878400, 76898134272, 76625338368, 76347490688, 76064591232,
  75776640000, 75483636992, 75185582208, 74882475648, 74574317312, 74261107200, 73942845312, 73619531648, 73291166208, 72957748992,
  72619280000, 72275759232, 71927186688, 71573562368, 71214886272, 70851158400, 70482378752, 70108547328, 69729664128, 69345729152,
  68956742400, 68562703872, 68163613568, 67759471488, 67350277632, 66936032000, 66516734592, 66092385408, 65662984448, 65228531712,
  64789027200, 64344470912, 63894862848, 63440203008, 62980491392, 62515728000, 62045912832, 61571045888, 61091127168, 60606156672,
  60116134400, 59621060352, 59120934528, 58615756928, 58105527552, 57590246400, 57069913472, 56544528768, 56014092288, 55478604032,
  54938064000, 54392472192, 53841828608, 53286133248, 52725386112, 52159587200, 51588736512, 51012834048, 50431879808, 49845873792,
  49254816000, 48658706432, 48057545088, 47451331968, 46840067072, 46223750400, 45602381952, 44975961728, 44344489728, 43707965952,
  43066390400, 42419763072, 41768083968, 41111353088, 40449570432, 39782736000, 39110849792, 38433911808, 37751922048, 37064880512,
  36372787200, 35675642112, 34973445248, 34266196608, 33553896192, 32836544000, 32114140032, 31386684288, 30654176768, 29916617472,
  29174006400, 28426343552, 27673628928, 26915862528, 26153044352, 25385174400, 24612252672, 23834279168, 23051253888, 22263176832,
  21470048000, 20671867392, 19868635008, 19060350848, 18247014912, 17428627200, 16605187712, 15776696448, 14943153408, 14104558592,
  13260912000, 12412213632, 11558463488, 10699661568, 9835807872, 8966902400, 8092945152, 7213936128, 6329875328, 5440762752,
  4546598400, 3647382272, 2743114368, 1833794688, 919423232, 0]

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
[0, 132478903, 264235689, 395270452, 525583294, 655174325, 784043662, 912191430, 1039617761, 1166322794,
  1292306673, 1417569548, 1542111575, 1665932916, 1789033736, 1911414205, 2033074497, 2154014790, 2274235266, 2393736115,
  2512517538, 2630579739, 2747922922, 2864547293, 2980453058, 3095640424, 3210109596, 3323860779, 3436894183, 3549210016,
  3660808484, 3771689790, 3881854136, 3991301719, 4100032733, 4208047370, 4315345817, 4421928257, 4527794869, 4632945825,
  4737381294, 4841101438, 4944106414, 5046396371, 5147971455, 5248831805, 5348977552, 5448408819, 5547125719, 5645128356,
  5742416826, 5838991214, 5934851594, 6029998028, 6124430568, 6218149255, 6311154116, 6403445165, 6495022402, 6585885816,
  6676035382, 6765471056, 6854192781, 6942200483, 7029494069, 7116073432, 7201938443, 7287088958, 7371524810, 7455245813,
  7538251761, 7620542424, 7702117550, 7782976864, 7863120066, 7942546830, 8021256804, 8099249609, 8176524836, 8253082047,
  8328920775, 8404040519, 8478440746, 8552120886, 8625080333, 8697318442, 8768834529, 8839627866, 8909697683, 8979043162,
  9047663438, 9115557594, 9182724660, 9249163606, 9314873344, 9379852720, 9444100511, 9507615421, 9570396076, 9632441017,
  9693748692, 9754317450, 9814145531, 9873231052, 9931571997, 9989166196, 10046011306, 10102104771, 10157448714, 10212045303,
  10265896586, 10319004450, 10371370827, 10422997613, 10473887387, 10524041368, 10573461381, 10622149216, 10670106626, 10717335325,
  10763836990, 10809613261, 10854665741, 10898995950, 10942605416, 10985495628, 11027668040, 11069124066, 11109865083, 11149892381,
  11189207262, 11227810988, 11265704784, 11302889835, 11339367238, 11375138101, 11410203493, 11444564444, 11478221944, 11511176944,
  11543430355, 11574983046, 11605835795, 11635989391, 11665444582, 11694202076, 11722262539, 11749626595, 11776295501, 11802271030,
  11827553546, 11852143485, 11876041124, 11899246695, 11921760503, 11943582689, 11964713348, 11985153260, 12004902421, 12023960779,
  12042328234, 12060004638, 12076989793, 12093283451, 12108885446, 12123795427, 12138012990, 12151537680, 12164369124, 12176506756,
  12187949955, 12198698185, 12208750709, 12218107173, 12226766865, 12234728862, 12241992179, 12248555766, 12254418509, 12259579387,
  12264037151, 12267790480, 12270837984, 12273178200, 12274809762, 12275731054, 12275940380, 12275435964, 12274216212, 12272279316,
  12269622980, 12266245238, 12262143935, 12257316647, 12251761167, 12245474844, 12238455318, 12230699676, 12222205189, 12212968930,
  12202987832, 12192258731, 12180778299, 12168543039, 12155549335, 12141793417, 12127271355, 12111979067, 12095912255, 12079066621,
  12061437477, 12043019923, 12023808842, 12003798879, 11982984427, 11961359617, 11938918289, 11915653981, 11891559902, 11866628994,
  11840853701, 11814226048, 11786737608, 11758379452, 11729142099, 11699015461, 11667988770, 11636050528, 11603188317, 11569388730,
  11534637217, 11498917882, 11462213238, 11424503844, 11385767856, 11345980363, 11305111668, 11263767325, 11221955256, 11179662082,
  11136868819, 11093583408, 11049802968, 11005618195, 10960854788, 10915593034, 10869829920, 10823562394, 10776787360, 10729501681,
  10681702174, 10633385614, 10584542825, 10535176395, 10485282956, 10434859090, 10383901330, 10332406157, 10280363808, 10227776856,
  10174641620, 10120954374, 10066711310, 10011902105, 9956529319, 9900588988, 9844077057, 9786989417, 9729321893, 9671070241,
  9612230145, 9552790292, 9492753154, 9432114193, 9370868790, 9309012245, 9246539777, 9183534292, 9120064168, 9055948067,
  8991195601, 8925786491, 8859715236, 8792991624, 8725594567, 8657518272, 8588851855, 8519494124, 8449438898, 8378679901,
  8307210695, 8235024725, 8162115314, 8088492759, 8014132897, 7939028607, 7863172573, 7786575350, 7709211257, 7631072505,
  7552169802, 7472476210, 7392040922, 7310817079, 7228776425, 7145909955, 7062208391, 6977662237, 6892282603, 6806038578,
  6718919880, 6630915969, 6542015964, 6452231177, 6361527594, 6269893358, 6177316281, 6083818105, 5989369680, 5893905623,
  5797466482, 5700025785, 5601546417, 5502054237, 5401489085, 5299886385, 5197171742, 5093366357, 4988441438, 4882376162,
  4775154619, 4666752536, 4557144436, 4446311422, 4334229859, 4220875247, 4106223862, 3990243393, 3872929804, 3754227764,
  3634105444, 3512529286, 3389463556, 3264870059, 3138709015, 3010936869, 2881508196, 2750373657, 2617491806, 2482790779,
  2346208778, 2207678774, 2067127245, 1924473502, 1779629120, 1632495537, 1482967193, 1330912993, 1176191972, 1018642028,
  858073575, 694264092, 526941919, 355775278, 180343702, 0]

private def eVec130 : List Nat :=
[0, 14679920, 29258597, 43735534, 58110247, 72382264, 86551130, 100616399, 114577641, 128434436,
  142186379, 155833076, 169374146, 182809220, 196137941, 209359963, 222474952, 235482586, 248382554, 261174556,
  273858303, 286433516, 298899929, 311257284, 323505335, 335643845, 347672588, 359591349, 371399920, 383098105,
  394685717, 406162578, 417528520, 428783383, 439927016, 450959279, 461880039, 472689171, 483386561, 493972100,
  504445691, 514807241, 525056670, 535193901, 545218868, 555131511, 564931778, 574619626, 584195016, 593657920,
  603008314, 612246183, 621371518, 630384317, 639284585, 648072332, 656747577, 665310344, 673760663, 682098570,
  690324110, 698437329, 706438283, 714327032, 722103642, 729768186, 737320739, 744761386, 752090214, 759307316,
  766412790, 773406741, 780289278, 787060512, 793720564, 800269556, 806707616, 813034876, 819251474, 825357551,
  831353252, 837238728, 843014132, 848679624, 854235367, 859681525, 865018271, 870245778, 875364224, 880373792,
  885274666, 890067037, 894751095, 899327039, 903795066, 908155380, 912408187, 916553696, 920592119, 924523673,
  928348575, 932067047, 935679313, 939185601, 942586140, 945881164, 949070907, 952155608, 955136075, 958013109,
  960787507, 963460057, 966031544, 968502743, 970874428, 973147364, 975322309, 977400018, 979381240, 981266715,
  983057181, 984753368, 986356002, 987865802, 989283482, 990609751, 991845313, 992990864, 994047098, 995014701,
  995894355, 996686737, 997392518, 998012364, 998546936, 998996890, 999362877, 999645543, 999845529, 999963471,
  1000000000, 999955742, 999831319, 999627347, 999344438, 998983200, 998544234, 998028140, 997435510, 996766932,
  996022992, 995204268, 994311337, 993344769, 992305130, 991192982, 990008883, 988753388, 987427044, 986030397,
  984563987, 983028352, 981424024, 979751531, 978011397, 976204143, 974330286, 972390337, 970384805, 968314194,
  966179005, 963979735, 961716877, 959390919, 957002348, 954551644, 952039286, 949465749, 946831502, 944137012,
  941382744, 938569156, 935696706, 932765846, 929777025, 926730689, 923627281, 920467239, 917251000, 913978995,
  910651653, 907269401, 903832660, 900341850, 896797387, 893199682, 889549147, 885846187, 882091205, 878284603,
  874426775, 870518118, 866559022, 862549874, 858491060, 854382962, 850225959, 846020427, 841766740, 837465267,
  833116377, 828720434, 824277801, 819788835, 815253895, 810673332, 806047499, 801376744, 796661412, 791901845,
  787098385, 782251369, 777361132, 772428006, 767452322, 762434406, 757374584, 752273178, 747130507, 741946890,
  736722641, 731458072, 726153495, 720809216, 715425542, 710002774, 704541215, 699079656, 693618097, 688156538,
  682694979, 677233420, 671771861, 666310302, 660848743, 655387184, 649925625, 644464066, 639002507, 633540948,
  628079389, 622617830, 617156271, 611694712, 606233153, 600771594, 595310035, 589848476, 584386917, 578925358,
  573463799, 568002240, 562540680, 557079120, 551617560, 546156000, 540694440, 535232880, 529771320, 524309760,
  518848200, 513386640, 507925080, 502463520, 497001960, 491540400, 486078840, 480617280, 475155720, 469694160,
  464232600, 458771040, 453309480, 447847920, 442386360, 436924800, 431463240, 426001680, 420540120, 415078560,
  409617000, 404155440, 398693880, 393232320, 387770760, 382309200, 376847640, 371386080, 365924520, 360462960,
  355001400, 349539840, 344078280, 338616720, 333155160, 327693600, 322232040, 316770480, 311308920, 305847360,
  300385800, 294924240, 289462680, 284001120, 278539560, 273078000, 267616440, 262154880, 256693320, 251231760,
  245770200, 240308640, 234847080, 229385520, 223923960, 218462400, 213000840, 207539280, 202077720, 196616160,
  191154600, 185693040, 180231480, 174769920, 169308360, 163846800, 158385240, 152923680, 147462120, 142000560,
  136539000, 131077440, 125615880, 120154320, 114692760, 109231200, 103769640, 98308080, 92846520, 87384960,
  81923400, 76461840, 71000280, 65538720, 60077160, 54615600, 49154040, 43692480, 38230920, 32769360,
  27307800, 21846240, 16384680, 10923120, 5461560, 0]

private def u130 : List Nat :=
[0, 132478904, 264235690, 395270453, 525583295, 655174326, 784043663, 912191431, 1039617762, 1166322795,
  1292306674, 1417569549, 1542111576, 1665932917, 1789033737, 1911414206, 2033074498, 2154014791, 2274235267, 2393736116,
  2512517539, 2630579740, 2747922923, 2864547294, 2980453059, 3095640425, 3210109597, 3323860780, 3436894184, 3549210017,
  3660808485, 3771689791, 3881854137, 3991301720, 4100032734, 4208047371, 4315345818, 4421928258, 4527794870, 4632945826,
  4737381295, 4841101439, 4944106415, 5046396372, 5147971456, 5248831806, 5348977553, 5448408820, 5547125720, 5645128357,
  5742416827, 5838991215, 5934851595, 6029998029, 6124430569, 6218149256, 6311154117, 6403445166, 6495022403, 6585885817,
  6676035383, 6765471057, 6854192782, 6942200484, 7029494070, 7116073433, 7201938444, 7287088959, 7371524811, 7455245814,
  7538251762, 7620542425, 7702117551, 7782976865, 7863120067, 7942546831, 8021256805, 8099249610, 8176524837, 8253082048,
  8328920776, 8404040520, 8478440747, 8552120887, 8625080334, 8697318443, 8768834530, 8839627867, 8909697684, 8979043163,
  9047663439, 9115557595, 9182724661, 9249163607, 9314873345, 9379852721, 9444100512, 9507615422, 9570396077, 9632441018,
  9693748693, 9754317451, 9814145532, 9873231053, 9931571998, 9989166197, 10046011307, 10102104772, 10157448715, 10212045304,
  10265896587, 10319004451, 10371370828, 10422997614, 10473887388, 10524041369, 10573461382, 10622149217, 10670106627, 10717335326,
  10763836991, 10809613262, 10854665742, 10898995951, 10942605417, 10985495629, 11027668041, 11069124067, 11109865084, 11149892382,
  11189207263, 11227810989, 11265704785, 11302889836, 11339367239, 11375138102, 11410203494, 11444564445, 11478221945, 11511176945,
  11543430356, 11574983047, 11605835796, 11635989392, 11665444583, 11694202077, 11722262540, 11749626596, 11776295502, 11802271031,
  11827553547, 11852143486, 11876041125, 11899246696, 11921760504, 11943582690, 11964713349, 11985153261, 12004902422, 12023960780,
  12042328235, 12060004639, 12076989794, 12093283452, 12108885447, 12123795428, 12138012991, 12151537681, 12164369125, 12176506757,
  12187949956, 12198698186, 12208750710, 12218107174, 12226766866, 12234728863, 12241992180, 12248555767, 12254418510, 12259579388,
  12264037152, 12267790481, 12270837985, 12273178201, 12274809763, 12275731055, 12275940381, 12275435965, 12274216213, 12272279317,
  12269622981, 12266245239, 12262143936, 12257316648, 12251761168, 12245474845, 12238455319, 12230699677, 12222205190, 12212968931,
  12202987833, 12192258732, 12180778300, 12168543040, 12155549336, 12141793418, 12127271356, 12111979068, 12095912256, 12079066622,
  12061437478, 12043019924, 12023808843, 12003798880, 11982984428, 11961359618, 11938918290, 11915653982, 11891559903, 11866628995,
  11840853702, 11814226049, 11786737609, 11758379453, 11729142100, 11699015462, 11667988771, 11636050529, 11603188318, 11569388731,
  11534637218, 11498917883, 11462213239, 11424503845, 11385767857, 11345980364, 11305111669, 11263767326, 11221955257, 11179662083,
  11136868820, 11093583409, 11049802969, 11005618196, 10960854789, 10915593035, 10869829921, 10823562395, 10776787361, 10729501682,
  10681702175, 10633385615, 10584542826, 10535176396, 10485282957, 10434859091, 10383901331, 10332406158, 10280363809, 10227776857,
  10174641621, 10120954375, 10066711311, 10011902106, 9956529320, 9900588989, 9844077058, 9786989418, 9729321894, 9671070242,
  9612230146, 9552790293, 9492753155, 9432114194, 9370868791, 9309012246, 9246539778, 9183534293, 9120064169, 9055948068,
  8991195602, 8925786492, 8859715237, 8792991625, 8725594568, 8657518273, 8588851856, 8519494125, 8449438899, 8378679902,
  8307210696, 8235024726, 8162115315, 8088492760, 8014132898, 7939028608, 7863172574, 7786575351, 7709211258, 7631072506,
  7552169803, 7472476211, 7392040923, 7310817080, 7228776426, 7145909956, 7062208392, 6977662238, 6892282604, 6806038579,
  6718919881, 6630915970, 6542015965, 6452231178, 6361527595, 6269893359, 6177316282, 6083818106, 5989369681, 5893905624,
  5797466483, 5700025786, 5601546418, 5502054238, 5401489086, 5299886386, 5197171743, 5093366358, 4988441439, 4882376163,
  4775154620, 4666752537, 4557144437, 4446311423, 4334229860, 4220875248, 4106223863, 3990243394, 3872929805, 3754227765,
  3634105445, 3512529287, 3389463557, 3264870060, 3138709016, 3010936870, 2881508197, 2750373658, 2617491807, 2482790780,
  2346208779, 2207678775, 2067127246, 1924473503, 1779629121, 1632495538, 1482967194, 1330912994, 1176191973, 1018642029,
  858073576, 694264093, 526941920, 355775279, 180343703, 0]

private def c172_out : List Nat :=
[0, 110237818, 219878331, 328920910, 437364898, 545209608, 652454321, 759098287, 865140719, 970580796,
  1075417656, 1179650398, 1283278077, 1386299703, 1488714235, 1590520580, 1691717588, 1792304046, 1892278675, 1991640122,
  2090386949, 2188517627, 2286030520, 2382923863, 2479199023, 2574857349, 2669900174, 2764328811, 2858144914, 2951350285,
  3043946168, 3135933789, 3227314331, 3318088984, 3408258921, 3497825296, 3586789247, 3675151867, 3762914259, 3850077506,
  3936642674, 4022610811, 4107982921, 4192759964, 4276942936, 4360532866, 4443530660, 4525937178, 4607753370, 4688980142,
  4769618408, 4849669205, 4929133354, 5008011630, 5086304818, 5164013743, 5241139152, 5317681775, 5393642324, 5469021491,
  5543819949, 5618038384, 5691677461, 5764737798, 5837219993, 5909124655, 5980452374, 6051203784, 6121379436, 6190979768,
  6260005262, 6328456380, 6396334108, 6463638414, 6530369732, 6596528476, 6662115041, 6727129801, 6791573109, 6855445297,
  6918746679, 6981477511, 7043638063, 7105228585, 7166249305, 7226700429, 7286582143, 7345894573, 7404637860, 7462812123,
  7520417459, 7577453942, 7633921585, 7689820416, 7745150440, 7799911638, 7854103967, 7907727362, 7960781731, 8013266958,
  8065182863, 8116529281, 8167306021, 8217512867, 8267149576, 8316215879, 8364711991, 8412638523, 8459995027, 8506781115,
  8552996283, 8598639997, 8643711784, 8688211051, 8732137174, 8775490051, 8818268993, 8860473278, 8902102152, 8943154828,
  8983630486, 9023528271, 9062847393, 9101586926, 9139745908, 9177323341, 9214318293, 9250729688, 9286556411, 9321797416,
  9356451506, 9390517778, 9423995061, 9456882026, 9489177299, 9520879462, 9551987048, 9582498664, 9612412745, 9641727675,
  9670441786, 9698553357, 9726060743, 9752962109, 9779255564, 9804939155, 9830011067, 9854469327, 9878311592, 9901535769,
  9924139623, 9946120716, 9967476775, 9988205189, 10008303570, 10027769109, 10046599137, 10064790834, 10082341274, 10099247456,
  10115506256, 10131114417, 10146068594, 10160365322, 10174001014, 10186971965, 10199274304, 10210904159, 10221857358, 10232129568,
  10241716286, 10250612826, 10258814308, 10266315648, 10273111537, 10279196434, 10284564542, 10289209855, 10293125984, 10296306217,
  10298743490, 10300430352, 10301358924, 10301520858, 10300907279, 10299508748, 10297315116, 10294315469, 10290498010, 10285849903,
  10280357085, 10274003981, 10266773158, 10258644798, 10249595061, 10240160959, 10230340788, 10220132816, 10209535303, 10198608088,
  10187378416, 10175751867, 10163726638, 10151296640, 10138464299, 10125227755, 10111585127, 10097534515, 10083069612, 10068192869,
  10052902326, 10037196000, 10021071890, 10004523451, 9987544052, 9970140737, 9952320632, 9934063125, 9915361358, 9896231879,
  9876667795, 9856671646, 9836265122, 9815412447, 9794106477, 9772349703, 9750149554, 9727493824, 9704380083, 9680805862,
  9656768684, 9632266030, 9607300453, 9581869405, 9555965132, 9529584978, 9502731531, 9475402102, 9447604612, 9419325678,
  9390546313, 9361274457, 9331507226, 9301335312, 9270584412, 9239334809, 9207583489, 9175327395, 9142563430, 9109288452,
  9075499276, 9041192672, 9006359463, 8971002232, 8935117608, 8898702170, 8861752448, 8824264918, 8786229815, 8747649707,
  8708520909, 8668839692, 8628602244, 8587798238, 8546430230, 8504494251, 8461986242, 8418902090, 8375237615, 8330988570,
  8286150634, 8240712487, 8194676598, 8148038424, 8100793341, 8052936644, 8004463547, 7955456950, 7905985226, 7855867030,
  7805111969, 7753699759, 7701624893, 7648897152, 7595495442, 7541413963, 7486741825, 7431377829, 7375315787, 7318549416,
  7261072271, 7202877789, 7143959284, 7084327047, 7023956906, 6962841732, 6900974200, 6838364856, 6774988010, 6710835863,
  6645919114, 6580210815, 6513760149, 6446520245, 6378462838, 6309578910, 6239859172, 6169294116, 6097894839, 6025630416,
  5952490553, 5878464696, 5803541949, 5727733609, 5651005646, 5573346188, 5494743030, 5415217896, 5334741617, 5253248792,
  5170779949, 5087308594, 5002797592, 4917272778, 4830673969, 4743036564, 4654286141, 4564443874, 4473480942, 4381376492,
  4288114582, 4193670904, 4098019945, 4001142769, 3903015701, 3803614198, 3702914490, 3600884216, 3497519287, 3392764315,
  3286587410, 3178954948, 3069831123, 2959177663, 2846954703, 2733118595, 2617623811, 2500420899, 2381468287, 2260693972,
  2138035996, 2013427152, 1886793714, 1758054756, 1627121577, 1493895291, 1358269946, 1220113971, 1079285803, 935622572,
  788933670, 638995143, 485533183, 328212429, 166605253, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 365 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 235 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 67322004 67843880 1000000 tailC_130_1024 235 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 135323887315 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    135323887315 * 521876 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 365, (runPrimalTours 365 130 1024 40 (gsInitList180 365)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 365) (b := 130) (epsP := 1024) (s_sub_b := 235) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 67322004) (bp := 67843880) (p := 521876) (q := 1000000)
    (D := 1000000000) (A := 135323887315) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 365 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 193) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 365 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 365 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 110237815 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 365 W14_D_FIN W14_EPS_172 (runCone 365 w14OuterCone c172_out) = 110237815 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 110237815 D24 (26718172 * 26718172) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 365 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 365 365 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 365 365 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 365, (gsSchedUQ24_180 365 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 365 w14OuterStages = (runPrimalTours 365 172 W14_EPS_172 14 (runPrimalTours 365 130 W14_EPS_PRE 40 (gsInitList180 365))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 365 w14OuterStages = (runPrimalTours 365 172 44000 14 (runPrimalTours 365 130 1024 40 (gsInitList180 365))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 365 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 365) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 365) (le_refl 365)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 365) (le_refl 365)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 110237815 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 365 W14_D_FIN W14_EPS_172
            (runCone 365 w14OuterCone (gsSchedUQ24_180 365 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 365 W14_D_FIN W14_EPS_172 (runCone 365 w14OuterCone c172_out) := hmono_n
      _ = 110237815 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((110237815 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((26718172 * 26718172 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
