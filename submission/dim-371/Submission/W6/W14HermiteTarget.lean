import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 371` Hermite Multiplier (`gamma = 28153311 / 1000000 = 28.153311`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `111993353` (`gamma_exact = 28.153228 <= 28.153311`).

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
def W14_GAMMA_NUM : Nat := 28153311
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
[0, 934578560, 1864105344, 2788580352, 3708003584, 4622375040, 5531694720, 6435962624, 7335178752, 8229343104,
  9118455680, 10002516480, 10881525504, 11755482752, 12624388224, 13488241920, 14347043840, 15200793984, 16049492352, 16893138944,
  17731733760, 18565276800, 19393768064, 20217207552, 21035595264, 21848931200, 22657215360, 23460447744, 24258628352, 25051757184,
  25839834240, 26622859520, 27400833024, 28173754752, 28941624704, 29704442880, 30462209280, 31214923904, 31962586752, 32705197824,
  33442757120, 34175264640, 34902720384, 35625124352, 36342476544, 37054776960, 37762025600, 38464222464, 39161367552, 39853460864,
  40540502400, 41222492160, 41899430144, 42571316352, 43238150784, 43899933440, 44556664320, 45208343424, 45854970752, 46496546304,
  47133070080, 47764542080, 48390962304, 49012330752, 49628647424, 50239912320, 50846125440, 51447286784, 52043396352, 52634454144,
  53220460160, 53801414400, 54377316864, 54948167552, 55513966464, 56074713600, 56630408960, 57181052544, 57726644352, 58267184384,
  58802672640, 59333109120, 59858493824, 60378826752, 60894107904, 61404337280, 61909514880, 62409640704, 62904714752, 63394737024,
  63879707520, 64359626240, 64834493184, 65304308352, 65769071744, 66228783360, 66683443200, 67133051264, 67577607552, 68017112064,
  68451564800, 68880965760, 69305314944, 69724612352, 70138857984, 70548051840, 70952193920, 71351284224, 71745322752, 72134309504,
  72518244480, 72897127680, 73270959104, 73639738752, 74003466624, 74362142720, 74715767040, 75064339584, 75407860352, 75746329344,
  76079746560, 76408112000, 76731425664, 77049687552, 77362897664, 77671056000, 77974162560, 78272217344, 78565220352, 78853171584,
  79136071040, 79413918720, 79686714624, 79954458752, 80217151104, 80474791680, 80727380480, 80974917504, 81217402752, 81454836224,
  81687217920, 81914547840, 82136825984, 82354052352, 82566226944, 82773349760, 82975420800, 83172440064, 83364407552, 83551323264,
  83733187200, 83909999360, 84081759744, 84248468352, 84410125184, 84566730240, 84718283520, 84864785024, 85006234752, 85142632704,
  85273978880, 85400273280, 85521515904, 85637706752, 85748845824, 85854933120, 85955968640, 86051952384, 86142884352, 86228764544,
  86309592960, 86385369600, 86456094464, 86521767552, 86582388864, 86637958400, 86688476160, 86733942144, 86774356352, 86809718784,
  86840029440, 86865288320, 86885495424, 86900650752, 86910754304, 86915806080, 86915806080, 86910754304, 86900650752, 86885495424,
  86865288320, 86840029440, 86809718784, 86774356352, 86733942144, 86688476160, 86637958400, 86582388864, 86521767552, 86456094464,
  86385369600, 86309592960, 86228764544, 86142884352, 86051952384, 85955968640, 85854933120, 85748845824, 85637706752, 85521515904,
  85400273280, 85273978880, 85142632704, 85006234752, 84864785024, 84718283520, 84566730240, 84410125184, 84248468352, 84081759744,
  83909999360, 83733187200, 83551323264, 83364407552, 83172440064, 82975420800, 82773349760, 82566226944, 82354052352, 82136825984,
  81914547840, 81687217920, 81454836224, 81217402752, 80974917504, 80727380480, 80474791680, 80217151104, 79954458752, 79686714624,
  79413918720, 79136071040, 78853171584, 78565220352, 78272217344, 77974162560, 77671056000, 77362897664, 77049687552, 76731425664,
  76408112000, 76079746560, 75746329344, 75407860352, 75064339584, 74715767040, 74362142720, 74003466624, 73639738752, 73270959104,
  72897127680, 72518244480, 72134309504, 71745322752, 71351284224, 70952193920, 70548051840, 70138857984, 69724612352, 69305314944,
  68880965760, 68451564800, 68017112064, 67577607552, 67133051264, 66683443200, 66228783360, 65769071744, 65304308352, 64834493184,
  64359626240, 63879707520, 63394737024, 62904714752, 62409640704, 61909514880, 61404337280, 60894107904, 60378826752, 59858493824,
  59333109120, 58802672640, 58267184384, 57726644352, 57181052544, 56630408960, 56074713600, 55513966464, 54948167552, 54377316864,
  53801414400, 53220460160, 52634454144, 52043396352, 51447286784, 50846125440, 50239912320, 49628647424, 49012330752, 48390962304,
  47764542080, 47133070080, 46496546304, 45854970752, 45208343424, 44556664320, 43899933440, 43238150784, 42571316352, 41899430144,
  41222492160, 40540502400, 39853460864, 39161367552, 38464222464, 37762025600, 37054776960, 36342476544, 35625124352, 34902720384,
  34175264640, 33442757120, 32705197824, 31962586752, 31214923904, 30462209280, 29704442880, 28941624704, 28173754752, 27400833024,
  26622859520, 25839834240, 25051757184, 24258628352, 23460447744, 22657215360, 21848931200, 21035595264, 20217207552, 19393768064,
  18565276800, 17731733760, 16893138944, 16049492352, 15200793984, 14347043840, 13488241920, 12624388224, 11755482752, 10881525504,
  10002516480, 9118455680, 8229343104, 7335178752, 6435962624, 5531694720, 4622375040, 3708003584, 2788580352, 1864105344,
  934578560, 0]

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
[0, 134629656, 268536828, 401721553, 534183877, 665923857, 796941560, 927237061, 1056810445, 1185661806,
  1313791247, 1441198876, 1567884812, 1693849179, 1819092109, 1943613740, 2067414217, 2190493691, 2312852317, 2434490256,
  2555407674, 2675604741, 2795081631, 2913838523, 3031875598, 3149193045, 3265791067, 3381669866, 3496829648, 3611270618,
  3724992982, 3837996946, 3950282716, 4061850498, 4172700501, 4282832933, 4392247999, 4500945904, 4608926848, 4716191029,
  4822738641, 4928569876, 5033684922, 5138083961, 5241767171, 5344734726, 5446986794, 5548523537, 5649345111, 5749451666,
  5848843348, 5947520296, 6045482642, 6142730507, 6239264006, 6335083242, 6430188311, 6524579297, 6618256275, 6711219308,
  6803468447, 6895003732, 6985825191, 7075932838, 7165326674, 7254006687, 7341972851, 7429225124, 7515763448, 7601587748,
  7686697933, 7771093894, 7854775504, 7937742618, 8019995069, 8101532671, 8182355217, 8262462478, 8341854203, 8420530116,
  8498489916, 8575733279, 8652259852, 8728069255, 8803161081, 8877534891, 8951190218, 9024126561, 9096343386, 9167840124,
  9238616169, 9308670876, 9378003561, 9446613497, 9514499912, 9581661990, 9648098865, 9713809620, 9778793284, 9843048829,
  9906575165, 9969371139, 10031435528, 10092767037, 10153364291, 10213225830, 10272350104, 10330735461, 10388380140, 10445282260,
  10501439804, 10556850602, 10611512310, 10665422373, 10718582915, 10770996103, 10822663985, 10873588447, 10923771423, 10973214808,
  11021921181, 11069891760, 11117128372, 11163632806, 11209406814, 11254452111, 11298770374, 11342363244, 11385232323, 11427379130,
  11468805194, 11509512005, 11549501015, 11588773639, 11627331254, 11665175151, 11702306631, 11738726956, 11774437350, 11809438999,
  11843733000, 11877320461, 11910202451, 11942380001, 11973854100, 12004625699, 12034695708, 12064064998, 12092734345, 12120704539,
  12147976329, 12174550422, 12200427484, 12225608139, 12250093643, 12273885770, 12296984885, 12319391423, 12341105660, 12362127829,
  12382458235, 12402097019, 12421044276, 12439300787, 12456866546, 12473741503, 12489925557, 12505418560, 12520220314, 12534330571,
  12547749165, 12560475744, 12572509906, 12583851194, 12594499237, 12604453468, 12613713265, 12622278094, 12630147216, 12637320278,
  12643796569, 12649575165, 12654655080, 12659035265, 12662714606, 12665692083, 12667966445, 12669536373, 12670400476, 12670557290,
  12670005450, 12668743340, 12666769264, 12664081447, 12660678293, 12656557996, 12651718259, 12646157116, 12639872411, 12632861721,
  12625122840, 12616653115, 12607450187, 12597511143, 12586833255, 12575413594, 12563249095, 12550336592, 12536672759, 12522254097,
  12507076991, 12491137671, 12474432207, 12456956518, 12438706304, 12419677269, 12399864723, 12379263768, 12357869285, 12335675920,
  12312678066, 12288869854, 12264245124, 12238797415, 12212519935, 12185405626, 12157446931, 12128635877, 12098964035, 12068422477,
  12037001723, 12004691684, 11971481591, 11937359947, 11902314334, 11866331346, 11829396432, 11791493695, 11752605649, 11712712853,
  11671793463, 11629822568, 11586770472, 11543242727, 11499247257, 11454770681, 11409794016, 11364325203, 11318361362, 11271993187,
  11225046379, 11177601223, 11129654708, 11081203780, 11032245345, 10982776264, 10932793356, 10882293394, 10831267204, 10779717372,
  10727640531, 10675033263, 10621892102, 10568213527, 10513987777, 10459217423, 10403898785, 10348028137, 10291601671, 10234609065,
  10177052878, 10118929146, 10060233813, 10000962771, 9941111845, 9880676791, 9819653294, 9758030039, 9695809499, 9632987136,
  9569558332, 9505518386, 9440862517, 9375673631, 9310020106, 9243720603, 9176784735, 9109192223, 9040937567, 8972030554,
  8902450096, 8832190399, 8761340580, 8689799447, 8617560819, 8544618420, 8470965813, 8396596442, 8321503629, 8245697672,
  8169154409, 8091866718, 8013827283, 7935046658, 7855499164, 7775177010, 7694090905, 7612213911, 7529595221, 7446187976,
  7361963920, 7276914048, 7191029083, 7104299528, 7016736493, 6928309066, 6839006967, 6748819654, 6657736248, 6565768059,
  6472881074, 6379063437, 6284302959, 6188621382, 6091989555, 5994342096, 5895719554, 5796095455, 5695432685, 5593757104,
  5491008551, 5387222450, 5282324405, 5176335618, 5069227297, 4960978619, 4851573675, 4740988191, 4629196689, 4516180273,
  4401915308, 4286377294, 4169542507, 4051378637, 3931881646, 3810996204, 3688690482, 3564930922, 3439681790, 3312904891,
  3184560445, 3054604898, 2922992824, 2789674884, 2654609631, 2517725203, 2378959800, 2238246394, 2095511464, 1950674320,
  1803646536, 1654329551, 1502617805, 1348380203, 1191475781, 1031742435, 868990581, 702997697, 533492123, 360142080,
  182527103, 0]

private def eVec130 : List Nat :=
[0, 14329784, 28563947, 42701986, 56743414, 70687755, 84534548, 98283344, 111933706, 125485211,
  138937447, 152290015, 165542527, 178694608, 191745895, 204696035, 217544687, 230291522, 242936221, 255478477,
  267917992, 280254482, 292487669, 304617289, 316643087, 328564816, 340382243, 352095142, 363703297, 375206501,
  386604558, 397897280, 409084489, 420166015, 431141697, 442011383, 452774930, 463432203, 473983076, 484427429,
  494765154, 504996147, 515120314, 525137569, 535047833, 544851034, 554547109, 564136001, 573617660, 582992045,
  592259119, 601418855, 610471230, 619416230, 628253847, 636984079, 645606929, 654122410, 662530537, 670831334,
  679024830, 687111060, 695090065, 702961890, 710726590, 718384220, 725934844, 733378531, 740715354, 747945392,
  755068730, 762085456, 768995665, 775799455, 782496930, 789088198, 795573373, 801952571, 808225916, 814393533,
  820455553, 826412111, 832263346, 838009401, 843650425, 849186567, 854617983, 859944832, 865167277, 870285484,
  875299622, 880209867, 885016394, 889719384, 894319021, 898815491, 903208986, 907499699, 911687827, 915773568,
  919757127, 923638708, 927418520, 931096774, 934673685, 938149469, 941524346, 944798538, 947972270, 951045768,
  954019263, 956892986, 959667171, 962342056, 964918404, 967396974, 969778516, 972063778, 974253501, 976348419,
  978349261, 980256751, 982071608, 983794543, 985426264, 986967473, 988418866, 989781133, 991054960, 992241028,
  993340012, 994352581, 995279401, 996121130, 996878423, 997551931, 998142297, 998650160, 999076157, 999420916,
  999685062, 999869215, 999973991, 1000000000, 999947848, 999818137, 999611463, 999328418, 998969589, 998535560,
  998026908, 997444209, 996788031, 996058940, 995257496, 994384257, 993439774, 992424595, 991339265, 990184323,
  988960304, 987667740, 986307158, 984879081, 983384029, 981822516, 980195054, 978502150, 976744308, 974922027,
  973035803, 971086127, 969073488, 966998370, 964861254, 962662616, 960402930, 958082666, 955702289, 953262262,
  950763043, 948205089, 945588850, 942914775, 940183310, 937394895, 934549968, 931648965, 928692317, 925680451,
  922613792, 919492763, 916317780, 913089260, 909807613, 906473250, 903086574, 899647990, 896157895, 892616686,
  889024756, 885382496, 881690292, 877948530, 874157589, 870317848, 866429684, 862493467, 858509568, 854478354,
  850400189, 846275433, 842104445, 837887581, 833625194, 829317633, 824965247, 820568380, 816127374, 811642569,
  807114302, 802542906, 797928715, 793272056, 788573258, 783832643, 779050533, 774227249, 769363105, 764458418,
  759513497, 754528655, 749504196, 744440426, 739337647, 734196160, 729016262, 723798248, 718542413, 713249046,
  707918436, 702550870, 697146633, 691742396, 686338159, 680933922, 675529685, 670125448, 664721211, 659316974,
  653912737, 648508500, 643104263, 637700026, 632295789, 626891552, 621487315, 616083078, 610678841, 605274604,
  599870367, 594466130, 589061893, 583657656, 578253419, 572849182, 567444945, 562040708, 556636471, 551232234,
  545827997, 540423760, 535019523, 529615286, 524211049, 518806812, 513402575, 507998338, 502594101, 497189864,
  491785627, 486381390, 480977153, 475572916, 470168679, 464764442, 459360205, 453955968, 448551731, 443147494,
  437743257, 432339020, 426934783, 421530546, 416126309, 410722072, 405317835, 399913598, 394509361, 389105124,
  383700887, 378296650, 372892413, 367488176, 362083939, 356679702, 351275465, 345871228, 340466991, 335062754,
  329658517, 324254280, 318850042, 313445804, 308041566, 302637328, 297233090, 291828852, 286424614, 281020376,
  275616138, 270211900, 264807662, 259403424, 253999186, 248594948, 243190710, 237786472, 232382234, 226977996,
  221573758, 216169520, 210765282, 205361044, 199956806, 194552568, 189148330, 183744092, 178339854, 172935616,
  167531378, 162127140, 156722902, 151318664, 145914426, 140510188, 135105950, 129701712, 124297474, 118893236,
  113488998, 108084760, 102680522, 97276284, 91872046, 86467808, 81063570, 75659332, 70255094, 64850856,
  59446618, 54042380, 48638142, 43233904, 37829666, 32425428, 27021190, 21616952, 16212714, 10808476,
  5404238, 0]

private def u130 : List Nat :=
[0, 134629657, 268536829, 401721554, 534183878, 665923858, 796941561, 927237062, 1056810446, 1185661807,
  1313791248, 1441198877, 1567884813, 1693849180, 1819092110, 1943613741, 2067414218, 2190493692, 2312852318, 2434490257,
  2555407675, 2675604742, 2795081632, 2913838524, 3031875599, 3149193046, 3265791068, 3381669867, 3496829649, 3611270619,
  3724992983, 3837996947, 3950282717, 4061850499, 4172700502, 4282832934, 4392248000, 4500945905, 4608926849, 4716191030,
  4822738642, 4928569878, 5033684924, 5138083963, 5241767173, 5344734728, 5446986796, 5548523539, 5649345113, 5749451668,
  5848843350, 5947520298, 6045482644, 6142730509, 6239264008, 6335083244, 6430188313, 6524579299, 6618256277, 6711219310,
  6803468449, 6895003734, 6985825193, 7075932840, 7165326676, 7254006689, 7341972853, 7429225126, 7515763450, 7601587750,
  7686697935, 7771093896, 7854775506, 7937742620, 8019995071, 8101532673, 8182355219, 8262462480, 8341854205, 8420530118,
  8498489918, 8575733281, 8652259854, 8728069257, 8803161083, 8877534893, 8951190220, 9024126563, 9096343388, 9167840126,
  9238616171, 9308670878, 9378003563, 9446613499, 9514499914, 9581661992, 9648098867, 9713809622, 9778793286, 9843048831,
  9906575167, 9969371141, 10031435530, 10092767039, 10153364293, 10213225832, 10272350106, 10330735463, 10388380142, 10445282262,
  10501439806, 10556850604, 10611512312, 10665422375, 10718582917, 10770996105, 10822663987, 10873588449, 10923771425, 10973214810,
  11021921183, 11069891762, 11117128374, 11163632808, 11209406816, 11254452113, 11298770376, 11342363246, 11385232325, 11427379132,
  11468805196, 11509512007, 11549501017, 11588773641, 11627331256, 11665175153, 11702306633, 11738726958, 11774437352, 11809439001,
  11843733002, 11877320463, 11910202453, 11942380003, 11973854102, 12004625701, 12034695710, 12064065000, 12092734347, 12120704541,
  12147976331, 12174550424, 12200427486, 12225608141, 12250093645, 12273885772, 12296984887, 12319391425, 12341105662, 12362127831,
  12382458237, 12402097021, 12421044278, 12439300789, 12456866548, 12473741505, 12489925559, 12505418562, 12520220316, 12534330573,
  12547749167, 12560475746, 12572509908, 12583851196, 12594499239, 12604453470, 12613713267, 12622278096, 12630147218, 12637320280,
  12643796571, 12649575167, 12654655082, 12659035267, 12662714608, 12665692085, 12667966447, 12669536375, 12670400478, 12670557292,
  12670005452, 12668743342, 12666769266, 12664081449, 12660678295, 12656557998, 12651718261, 12646157118, 12639872413, 12632861723,
  12625122842, 12616653117, 12607450189, 12597511145, 12586833257, 12575413596, 12563249097, 12550336594, 12536672761, 12522254099,
  12507076993, 12491137673, 12474432209, 12456956520, 12438706306, 12419677271, 12399864725, 12379263770, 12357869287, 12335675922,
  12312678068, 12288869856, 12264245126, 12238797417, 12212519937, 12185405628, 12157446933, 12128635879, 12098964037, 12068422479,
  12037001725, 12004691686, 11971481593, 11937359949, 11902314336, 11866331348, 11829396434, 11791493697, 11752605651, 11712712855,
  11671793465, 11629822570, 11586770474, 11543242729, 11499247259, 11454770683, 11409794018, 11364325205, 11318361364, 11271993189,
  11225046381, 11177601225, 11129654710, 11081203782, 11032245347, 10982776266, 10932793358, 10882293396, 10831267206, 10779717374,
  10727640533, 10675033265, 10621892104, 10568213529, 10513987779, 10459217425, 10403898787, 10348028139, 10291601673, 10234609067,
  10177052880, 10118929148, 10060233815, 10000962773, 9941111847, 9880676793, 9819653296, 9758030041, 9695809501, 9632987137,
  9569558333, 9505518387, 9440862518, 9375673632, 9310020107, 9243720604, 9176784736, 9109192224, 9040937568, 8972030555,
  8902450097, 8832190400, 8761340581, 8689799448, 8617560820, 8544618421, 8470965814, 8396596443, 8321503630, 8245697673,
  8169154410, 8091866719, 8013827284, 7935046659, 7855499165, 7775177011, 7694090906, 7612213912, 7529595222, 7446187977,
  7361963921, 7276914049, 7191029084, 7104299529, 7016736494, 6928309067, 6839006968, 6748819655, 6657736249, 6565768060,
  6472881075, 6379063438, 6284302960, 6188621383, 6091989556, 5994342097, 5895719555, 5796095456, 5695432686, 5593757105,
  5491008552, 5387222451, 5282324406, 5176335619, 5069227298, 4960978620, 4851573676, 4740988192, 4629196690, 4516180274,
  4401915309, 4286377295, 4169542508, 4051378638, 3931881647, 3810996205, 3688690483, 3564930923, 3439681791, 3312904892,
  3184560446, 3054604899, 2922992825, 2789674885, 2654609632, 2517725204, 2378959801, 2238246395, 2095511465, 1950674321,
  1803646537, 1654329552, 1502617806, 1348380204, 1191475782, 1031742436, 868990582, 702997698, 533492124, 360142081,
  182527104, 0]

private def c172_out : List Nat :=
[0, 111993359, 223392648, 334197387, 444407073, 554021180, 663039159, 771460434, 879284404, 986510440,
  1093137885, 1199166051, 1304594221, 1409421643, 1513647532, 1617271065, 1720291382, 1822707581, 1924518717, 2025723799,
  2126321787, 2226311588, 2325692052, 2424461967, 2522620053, 2620164956, 2717095239, 2813409373, 2909105722, 3004182521,
  3098641137, 3192482920, 3285709201, 3378321294, 3470320853, 3561709681, 3652489021, 3742660098, 3832224096, 3921182205,
  4009535598, 4097285429, 4184432836, 4270978912, 4356924760, 4442271463, 4527020087, 4611171680, 4694727246, 4777687745,
  4860054172, 4941827558, 5023008808, 5103598781, 5183598429, 5263008657, 5341830379, 5420064631, 5497712235, 5574773966,
  5651250610, 5727142990, 5802451855, 5877177934, 5951321938, 6024884560, 6097866474, 6170268364, 6242090897, 6313334689,
  6384000339, 6454088456, 6523599631, 6592534496, 6660893604, 6728677392, 6795886341, 6862520914, 6928582097, 6994069858,
  7058984631, 7123326831, 7187096851, 7250295066, 7312921829, 7374977473, 7436462310, 7497376597, 7557720604, 7617494581,
  7676698756, 7735333335, 7793398504, 7850894389, 7907821131, 7964178849, 8019967640, 8075187578, 8129838676, 8183920962,
  8237434441, 8290379094, 8342754878, 8394561727, 8445799551, 8496468233, 8546567593, 8596097466, 8645057661, 8693447962,
  8741268126, 8788517884, 8835197451, 8881307437, 8926847396, 8971816939, 9016215561, 9060042730, 9103297971, 9145980692,
  9188090269, 9229626601, 9270588997, 9310976736, 9350789064, 9390025195, 9428684307, 9466765546, 9504268122, 9541191109,
  9577533546, 9613294433, 9648472839, 9683067688, 9717077865, 9750502324, 9783339869, 9815589595, 9847250332, 9878320751,
  9908799479, 9938685096, 9967976136, 9996671206, 10024768741, 10052267125, 10079164691, 10105459717, 10131150557, 10156235378,
  10180712287, 10204579332, 10227834698, 10250476412, 10272502131, 10293909762, 10314697070, 10334861618, 10354401131, 10373313000,
  10391594835, 10409243828, 10426257310, 10442632461, 10458366355, 10473455992, 10487898246, 10501689861, 10514827492, 10527307674,
  10539126819, 10550281224, 10560767017, 10570580326, 10579716979, 10588172643, 10595942815, 10603022809, 10609407745, 10615092539,
  10620071882, 10624340233, 10627891794, 10630720561, 10632820144, 10634183831, 10634804558, 10634674874, 10633786900, 10632132288,
  10629702163, 10626487086, 10622476907, 10617660714, 10612026709, 10605562056, 10598252691, 10590083041, 10581035672, 10571090766,
  10560224482, 10548973834, 10537337116, 10525312597, 10512898537, 10500154775, 10487108557, 10473665462, 10459823687, 10445577143,
  10430928255, 10415875164, 10400415990, 10384548832, 10368267383, 10351574094, 10334467004, 10316944132, 10299003476, 10280638490,
  10261842545, 10242622683, 10222986031, 10202911978, 10182393665, 10161447639, 10140067009, 10118254314, 10096031244, 10073362022,
  10050239505, 10026666185, 10002649489, 9978177212, 9953246925, 9927856158, 9902002434, 9875683233, 9848901110, 9821653515,
  9793932695, 9765735994, 9737066000, 9707920025, 9678305988, 9648210508, 9617614597, 9586526195, 9554942417, 9522953957,
  9490386511, 9457320362, 9423752495, 9389679855, 9355099343, 9320007818, 9284402096, 9248278946, 9211629191, 9174455414,
  9136754244, 9098522260, 9059755992, 9020451916, 8980600267, 8940203613, 8899258269, 8857760506, 8815706511, 8773085959,
  8729901405, 8686148880, 8641824325, 8596923627, 8551442606, 8505377014, 8458722531, 8411467838, 8363615403, 8315160683,
  8266099054, 8216425811, 8166136167, 8115313024, 8064024753, 8012090011, 7959518404, 7906289648, 7852398236, 7797853949,
  7742635693, 7686737668, 7630248984, 7573068441, 7515189852, 7456606934, 7397313242, 7337302213, 7276567162, 7215118378,
  7152931691, 7089999971, 7026315893, 6961890002, 6896696610, 6830727917, 6763994622, 6696469777, 6628202564, 6559146114,
  6489272160, 6418571686, 6347035402, 6274653799, 6201437975, 6127357006, 6052400597, 5976558193, 5899818900, 5822194014,
  5743649505, 5664173501, 5583753796, 5502412115, 5420119290, 5336809918, 5252524529, 5167236628, 5080909079, 4993567719,
  4905152364, 4815698413, 4725131444, 4633472631, 4540693153, 4446772157, 4351693701, 4255433477, 4157965971, 4059272249,
  3959328635, 3858110586, 3755594331, 3651747511, 3546566036, 3439994518, 3332001067, 3222552059, 3111611688, 2999141682,
  2885102176, 2769449522, 2652138191, 2533118733, 2412349575, 2289758713, 2165284191, 2038858801, 1910408817, 1779853313,
  1647103588, 1512060756, 1374618865, 1234646343, 1092001629, 946521852, 798016403, 646261330, 490982823, 331845522,
  168421799, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 371 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 241 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 68790024 69323280 1000000 tailC_130_1024 241 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 139159573839 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    139159573839 * 533256 ^ 40 ≤ 2 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 371, (runPrimalTours 371 130 1024 40 (gsInitList180 371)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 371) (b := 130) (epsP := 1024) (s_sub_b := 241) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 68790024) (bp := 69323280) (p := 533256) (q := 1000000)
    (D := 1000000000) (A := 139159573839) (B := 2) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 371 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 199) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 371 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 371 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 111993353 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 371 W14_D_FIN W14_EPS_172 (runCone 371 w14OuterCone c172_out) = 111993353 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 111993353 D24 (28153311 * 28153311) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 371 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 371 371 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 371 371 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 371, (gsSchedUQ24_180 371 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 371 w14OuterStages = (runPrimalTours 371 172 W14_EPS_172 14 (runPrimalTours 371 130 W14_EPS_PRE 40 (gsInitList180 371))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 371 w14OuterStages = (runPrimalTours 371 172 44000 14 (runPrimalTours 371 130 1024 40 (gsInitList180 371))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 371 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 371) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 371) (le_refl 371)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 371) (le_refl 371)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 111993353 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 371 W14_D_FIN W14_EPS_172
            (runCone 371 w14OuterCone (gsSchedUQ24_180 371 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 371 W14_D_FIN W14_EPS_172 (runCone 371 w14OuterCone c172_out) := hmono_n
      _ = 111993353 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((111993353 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((28153311 * 28153311 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
