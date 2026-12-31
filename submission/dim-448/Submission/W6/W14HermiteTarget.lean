import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 448` Hermite Multiplier (`gamma = 544388 / 10000 = 54.438800`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `134118580` (`gamma_exact = 54.437059 <= 54.438800`).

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
def W14_GAMMA_NUM : Nat := 544388
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 23 W14_EPS_172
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
[0, 1129071936, 2253092096, 3372060480, 4485977088, 5594841920, 6698654976, 7797416256, 8891125760, 9979783488,
  11063389440, 12141943616, 13215446016, 14283896640, 15347295488, 16405642560, 17458937856, 18507181376, 19550373120, 20588513088,
  21621601280, 22649637696, 23672622336, 24690555200, 25703436288, 26711265600, 27714043136, 28711768896, 29704442880, 30692065088,
  31674635520, 32652154176, 33624621056, 34592036160, 35554399488, 36511711040, 37463970816, 38411178816, 39353335040, 40290439488,
  41222492160, 42149493056, 43071442176, 43988339520, 44900185088, 45806978880, 46708720896, 47605411136, 48497049600, 49383636288,
  50265171200, 51141654336, 52013085696, 52879465280, 53740793088, 54597069120, 55448293376, 56294465856, 57135586560, 57971655488,
  58802672640, 59628638016, 60449551616, 61265413440, 62076223488, 62881981760, 63682688256, 64478342976, 65268945920, 66054497088,
  66834996480, 67610444096, 68380839936, 69146184000, 69906476288, 70661716800, 71411905536, 72157042496, 72897127680, 73632161088,
  74362142720, 75087072576, 75806950656, 76521776960, 77231551488, 77936274240, 78635945216, 79330564416, 80020131840, 80704647488,
  81384111360, 82058523456, 82727883776, 83392192320, 84051449088, 84705654080, 85354807296, 85998908736, 86637958400, 87271956288,
  87900902400, 88524796736, 89143639296, 89757430080, 90366169088, 90969856320, 91568491776, 92162075456, 92750607360, 93334087488,
  93912515840, 94485892416, 95054217216, 95617490240, 96175711488, 96728880960, 97276998656, 97820064576, 98358078720, 98891041088,
  99418951680, 99941810496, 100459617536, 100972372800, 101480076288, 101982728000, 102480327936, 102972876096, 103460372480, 103942817088,
  104420209920, 104892550976, 105359840256, 105822077760, 106279263488, 106731397440, 107178479616, 107620510016, 108057488640, 108489415488,
  108916290560, 109338113856, 109754885376, 110166605120, 110573273088, 110974889280, 111371453696, 111762966336, 112149427200, 112530836288,
  112907193600, 113278499136, 113644752896, 114005954880, 114362105088, 114713203520, 115059250176, 115400245056, 115736188160, 116067079488,
  116392919040, 116713706816, 117029442816, 117340127040, 117645759488, 117946340160, 118241869056, 118532346176, 118817771520, 119098145088,
  119373466880, 119643736896, 119908955136, 120169121600, 120424236288, 120674299200, 120919310336, 121159269696, 121394177280, 121624033088,
  121848837120, 122068589376, 122283289856, 122492938560, 122697535488, 122897080640, 123091574016, 123281015616, 123465405440, 123644743488,
  123819029760, 123988264256, 124152446976, 124311577920, 124465657088, 124614684480, 124758660096, 124897583936, 125031456000, 125160276288,
  125284044800, 125402761536, 125516426496, 125625039680, 125728601088, 125827110720, 125920568576, 126008974656, 126092328960, 126170631488,
  126243882240, 126312081216, 126375228416, 126433323840, 126486367488, 126534359360, 126577299456, 126615187776, 126648024320, 126675809088,
  126698542080, 126716223296, 126728852736, 126736430400, 126738956288, 126736430400, 126728852736, 126716223296, 126698542080, 126675809088,
  126648024320, 126615187776, 126577299456, 126534359360, 126486367488, 126433323840, 126375228416, 126312081216, 126243882240, 126170631488,
  126092328960, 126008974656, 125920568576, 125827110720, 125728601088, 125625039680, 125516426496, 125402761536, 125284044800, 125160276288,
  125031456000, 124897583936, 124758660096, 124614684480, 124465657088, 124311577920, 124152446976, 123988264256, 123819029760, 123644743488,
  123465405440, 123281015616, 123091574016, 122897080640, 122697535488, 122492938560, 122283289856, 122068589376, 121848837120, 121624033088,
  121394177280, 121159269696, 120919310336, 120674299200, 120424236288, 120169121600, 119908955136, 119643736896, 119373466880, 119098145088,
  118817771520, 118532346176, 118241869056, 117946340160, 117645759488, 117340127040, 117029442816, 116713706816, 116392919040, 116067079488,
  115736188160, 115400245056, 115059250176, 114713203520, 114362105088, 114005954880, 113644752896, 113278499136, 112907193600, 112530836288,
  112149427200, 111762966336, 111371453696, 110974889280, 110573273088, 110166605120, 109754885376, 109338113856, 108916290560, 108489415488,
  108057488640, 107620510016, 107178479616, 106731397440, 106279263488, 105822077760, 105359840256, 104892550976, 104420209920, 103942817088,
  103460372480, 102972876096, 102480327936, 101982728000, 101480076288, 100972372800, 100459617536, 99941810496, 99418951680, 98891041088,
  98358078720, 97820064576, 97276998656, 96728880960, 96175711488, 95617490240, 95054217216, 94485892416, 93912515840, 93334087488,
  92750607360, 92162075456, 91568491776, 90969856320, 90366169088, 89757430080, 89143639296, 88524796736, 87900902400, 87271956288,
  86637958400, 85998908736, 85354807296, 84705654080, 84051449088, 83392192320, 82727883776, 82058523456, 81384111360, 80704647488,
  80020131840, 79330564416, 78635945216, 77936274240, 77231551488, 76521776960, 75806950656, 75087072576, 74362142720, 73632161088,
  72897127680, 72157042496, 71411905536, 70661716800, 69906476288, 69146184000, 68380839936, 67610444096, 66834996480, 66054497088,
  65268945920, 64478342976, 63682688256, 62881981760, 62076223488, 61265413440, 60449551616, 59628638016, 58802672640, 57971655488,
  57135586560, 56294465856, 55448293376, 54597069120, 53740793088, 52879465280, 52013085696, 51141654336, 50265171200, 49383636288,
  48497049600, 47605411136, 46708720896, 45806978880, 44900185088, 43988339520, 43071442176, 42149493056, 41222492160, 40290439488,
  39353335040, 38411178816, 37463970816, 36511711040, 35554399488, 34592036160, 33624621056, 32652154176, 31674635520, 30692065088,
  29704442880, 28711768896, 27714043136, 26711265600, 25703436288, 24690555200, 23672622336, 22649637696, 21621601280, 20588513088,
  19550373120, 18507181376, 17458937856, 16405642560, 15347295488, 14283896640, 13215446016, 12141943616, 11063389440, 9979783488,
  8891125760, 7797416256, 6698654976, 5594841920, 4485977088, 3372060480, 2253092096, 1129071936, 0]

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
[0, 162072397, 323425515, 484059393, 643974069, 803169583, 961645974, 1119403283, 1276441549, 1432760812,
  1588361112, 1743242489, 1897404981, 2050848628, 2203573469, 2355579541, 2506866881, 2657435525, 2807285509, 2956416866,
  3104829630, 3252523832, 3399499502, 3545756669, 3691295359, 3836115596, 3980217403, 4123600800, 4266265805, 4408212433,
  4549440696, 4689950603, 4829742160, 4968815370, 5107170232, 5244806741, 5381724887, 5517924658, 5653406036, 5788168998,
  5922213516, 6055539558, 6188147084, 6320036050, 6451206404, 6581658089, 6711391040, 6840405185, 6968700444, 7096276728,
  7223133941, 7349271976, 7474690718, 7599390040, 7723369804, 7846629862, 7969170053, 8090990202, 8212090120, 8332469603,
  8452128431, 8571066366, 8689283187, 8806778692, 8923552697, 9039605033, 9154935548, 9269544105, 9383430589, 9496594893,
  9609036928, 9720756616, 9831753896, 9942028719, 10051581051, 10160410868, 10268518161, 10375902932, 10482565195, 10588504974,
  10693722306, 10798217237, 10901989824, 11005040133, 11107368241, 11208974232, 11309858200, 11410020247, 11509460483, 11608179025,
  11706175999, 11803451536, 11900005774, 11995838858, 12090950938, 12185342171, 12279012717, 12371962742, 12464192416, 12555701913,
  12646491411, 12736561092, 12825911146, 12914541774, 13002453180, 13089645568, 13176119145, 13261874115, 13346910686, 13431229063,
  13514829451, 13597712060, 13679877098, 13761324771, 13842055283, 13922068834, 14001365622, 14079945841, 14157809683, 14234957335,
  14311388981, 14387104798, 14462104960, 14536389634, 14609958983, 14682813164, 14754952326, 14826376615, 14897086170, 14967081122,
  15036361594, 15104927699, 15172779542, 15239917217, 15306340810, 15372050395, 15437046034, 15501327780, 15564895672, 15627749738,
  15689889992, 15751316435, 15812029055, 15872027826, 15931312706, 15989883636, 16047740543, 16104883335, 16161311903, 16217026120,
  16272025840, 16326310897, 16379881106, 16432736259, 16484876127, 16536300458, 16587008977, 16637001384, 16686277353, 16734836532,
  16782678542, 16829802974, 16876209391, 16921897324, 16966866274, 17011115706, 17054645051, 17097453703, 17139541017, 17180906309,
  17221548851, 17261467873, 17300662557, 17339132038, 17376875400, 17413891671, 17450179822, 17485738765, 17520567346, 17554664342,
  17588028457, 17620658317, 17652552463, 17683709343, 17714127307, 17743804593, 17772739320, 17800929470, 17828372875, 17855067190,
  17881009860, 17906203008, 17930648802, 17954349291, 17977306360, 17999521942, 18020997933, 18041736912, 18061740098, 18081009316,
  18099546357, 18117352972, 18134430876, 18150781746, 18166407222, 18181308907, 18195488321, 18208946992, 18221686410, 18233708027,
  18245013258, 18255603480, 18265479984, 18274644070, 18283097001, 18290840002, 18297874258, 18304200866, 18309820934, 18314735531,
  18318945687, 18322452392, 18325256597, 18327359213, 18328761109, 18329463063, 18329465864, 18328770260, 18327376960, 18325286628,
  18322499889, 18319018000, 18314842734, 18309974455, 18304413600, 18298160444, 18291215220, 18283578233, 18275249624, 18266229488,
  18256518605, 18246116971, 18235024534, 18223241194, 18210766803, 18197601163, 18183744027, 18169195227, 18153954413, 18138021182,
  18121395077, 18104075726, 18086062563, 18067354967, 18047952402, 18027854131, 18007059800, 17985568697, 17963379899, 17940492421,
  17916905213, 17892617161, 17867627244, 17841934213, 17815536747, 17788433456, 17760622877, 17732103644, 17702874141, 17672932672,
  17642277461, 17610906914, 17578819223, 17546012093, 17512483556, 17478231458, 17443253375, 17407547101, 17371109983, 17333939662,
  17296033225, 17257387944, 17218000890, 17177868997, 17136989101, 17095357874, 17052971819, 17009827320, 16965920607, 16921247750,
  16875804667, 16829587060, 16782590631, 16734810692, 16686242344, 16636880468, 16586719710, 16535754463, 16483978858, 16431386735,
  16377971632, 16323726758, 16268645055, 16212718967, 16155940519, 16098301284, 16039792333, 15980404185, 15920126752, 15858949266,
  15796860229, 15733847223, 15669896841, 15604994534, 15539124404, 15472268965, 15404408776, 15335521993, 15265583705, 15194564216,
  15123069078, 15051106214, 14978662245, 14905718187, 14832281981, 14758350746, 14684015178, 14609100976, 14533688427, 14457774518,
  14381356197, 14304430369, 14226993895, 14149043593, 14070576238, 13991582654, 13912065429, 13832021195, 13751446534, 13670337979,
  13588692011, 13506498867, 13423761120, 13340475089, 13256637048, 13172243189, 13087283189, 13001759609, 12915668483, 12829005757,
  12741767322, 12653949003, 12565546556, 12476555666, 12386965018, 12296777085, 12205987329, 12114591131, 12022583791, 11929960528,
  11836804248, 11743183329, 11648916433, 11554013172, 11458453267, 11362231218, 11265356811, 11167808959, 11069581869, 10970764657,
  10871256131, 10771050110, 10670140318, 10568520317, 10466183552, 10363123346, 10259349996, 10154839339, 10049584254, 9943577425,
  9836829407, 9729314519, 9621024972, 9511971474, 9402127087, 9291541004, 9180166366, 9067974917, 8954957652, 8841105293,
  8726408344, 8610877915, 8494483095, 8377213602, 8259058896, 8140008096, 8020072514, 7899218136, 7777433105, 7654705233,
  7531056262, 7406457042, 7280842190, 7154252254, 7026660762, 6898030599, 6768387624, 6637671677, 6505918182, 6373052744,
  6239096564, 6104020850, 5967804779, 5830432441, 5691879563, 5552120668, 5411136859, 5268904501, 5125399094, 4980596914,
  4834465650, 4687001266, 4538148431, 4387875316, 4236148363, 4082931838, 3928187546, 3771875707, 3613952767, 3454373299,
  3293087965, 3130055319, 2965203497, 2798470701, 2629789902, 2459087579, 2286283041, 2111287864, 1934003486, 1754324347,
  1572119352, 1387247536, 1199546797, 1008827549, 814867271, 617394303, 416076867, 210494496, 0]

private def eVec130 : List Nat :=
[0, 10890853, 21733024, 32526154, 43269891, 53963884, 64607787, 75201259, 85743963, 96235565,
  106675735, 117064150, 127400487, 137684430, 147915666, 158093886, 168218785, 178290061, 188307419, 198270565,
  208179210, 218033069, 227831861, 237575308, 247263138, 256895081, 266470872, 275990248, 285452952, 294858729,
  304207330, 313498508, 322732021, 331907629, 341025096, 350084193, 359084690, 368026364, 376908995, 385732364,
  394496260, 403200472, 411844795, 420429027, 428952967, 437416422, 445819198, 454161109, 462441968, 470661595,
  478819812, 486916443, 494951319, 502924270, 510835133, 518683747, 526469954, 534193600, 541854532, 549452605,
  556987671, 564459592, 571868230, 579213456, 586495146, 593713182, 600867451, 607957846, 614984265, 621946611,
  628844794, 635678727, 642448330, 649153527, 655794246, 662370422, 668881994, 675328905, 681711103, 688028543,
  694281180, 700468978, 706591902, 712649923, 718643017, 724571162, 730434342, 736232544, 741965761, 747633987,
  753237223, 758775470, 764248737, 769657035, 775000377, 780278782, 785492272, 790640871, 795724609, 800743518,
  805697633, 810586992, 815411638, 820171616, 824866973, 829497762, 834064037, 838565855, 843003276, 847376363,
  851685183, 855929805, 860110299, 864226741, 868279206, 872267775, 876192530, 880053555, 883850937, 887584767,
  891255134, 894862135, 898405865, 901886424, 905303911, 908658432, 911950090, 915178993, 918345251, 921448976,
  924490280, 927469280, 930386093, 933240838, 936033636, 938764611, 941433886, 944041589, 946587847, 949072791,
  951496552, 953859263, 956161058, 958402074, 960582449, 962702321, 964761832, 966761123, 968700338, 970579622,
  972399120, 974158980, 975859352, 977500384, 979082228, 980605036, 982068962, 983474160, 984820786, 986108997,
  987338951, 988510806, 989624723, 990680862, 991679385, 992620456, 993504236, 994330892, 995100588, 995813491,
  996469768, 997069586, 997613115, 998100523, 998531980, 998907658, 999227728, 999492361, 999701732, 999856012,
  999955377, 1000000000, 999990057, 999925724, 999807176, 999634590, 999408144, 999128016, 998794383, 998407424,
  997967318, 997474473, 996929296, 996332189, 995683552, 994983780, 994233268, 993432405, 992581579, 991681174,
  990731572, 989733151, 988686286, 987591350, 986448713, 985258742, 984021802, 982738252, 981408452, 980032758,
  978611522, 977145096, 975633826, 974078057, 972478132, 970834391, 969147170, 967416804, 965643625, 963827962,
  961970142, 960070490, 958129326, 956146971, 954123741, 952059951, 949955912, 947811935, 945628326, 943405391,
  941143431, 938842747, 936503638, 934126398, 931711320, 929258697, 926768816, 924241964, 921678426, 919078484,
  916442418, 913770506, 911063023, 908320244, 905542439, 902729878, 899882828, 897001555, 894086323, 891137391,
  888155020, 885139467, 882090986, 879009832, 875896255, 872750505, 869572830, 866363474, 863122682, 859850696,
  856547755, 853214098, 849849961, 846455578, 843031182, 839577004, 836093273, 832580216, 829038059, 825467026,
  821867338, 818239217, 814582881, 810898546, 807186430, 803446744, 799679701, 795885512, 792064386, 788216529,
  784342147, 780441445, 776514624, 772561886, 768583430, 764579454, 760550154, 756495725, 752416360, 748312252,
  744183589, 740030562, 735853358, 731652163, 727427160, 723178534, 718906467, 714611137, 710292725, 705951408,
  701587362, 697200762, 692791781, 688360592, 683907365, 679432270, 674935476, 670417148, 665877453, 661316556,
  656734618, 652131802, 647508269, 642864179, 638199688, 633514954, 628810133, 624085379, 619340846, 614576686,
  609812526, 605048366, 600284206, 595520046, 590755886, 585991726, 581227566, 576463406, 571699246, 566935086,
  562170926, 557406766, 552642606, 547878446, 543114286, 538350126, 533585966, 528821806, 524057646, 519293486,
  514529326, 509765166, 505001006, 500236846, 495472686, 490708526, 485944366, 481180206, 476416046, 471651886,
  466887726, 462123566, 457359406, 452595246, 447831086, 443066926, 438302766, 433538606, 428774446, 424010286,
  419246126, 414481966, 409717806, 404953646, 400189486, 395425326, 390661166, 385897006, 381132846, 376368686,
  371604526, 366840366, 362076206, 357312046, 352547886, 347783726, 343019566, 338255406, 333491246, 328727086,
  323962926, 319198766, 314434606, 309670446, 304906286, 300142126, 295377966, 290613806, 285849646, 281085486,
  276321326, 271557166, 266793006, 262028846, 257264686, 252500526, 247736366, 242972206, 238208046, 233443886,
  228679726, 223915566, 219151406, 214387245, 209623084, 204858923, 200094762, 195330601, 190566440, 185802279,
  181038118, 176273957, 171509796, 166745635, 161981474, 157217313, 152453152, 147688991, 142924830, 138160669,
  133396508, 128632347, 123868186, 119104025, 114339864, 109575703, 104811542, 100047381, 95283220, 90519059,
  85754898, 80990737, 76226576, 71462415, 66698254, 61934093, 57169932, 52405771, 47641610, 42877449,
  38113288, 33349127, 28584966, 23820805, 19056644, 14292483, 9528322, 4764161, 0]

private def u130 : List Nat :=
[0, 162072398, 323425516, 484059394, 643974070, 803169584, 961645975, 1119403284, 1276441550, 1432760813,
  1588361113, 1743242490, 1897404982, 2050848629, 2203573470, 2355579542, 2506866882, 2657435526, 2807285510, 2956416867,
  3104829631, 3252523833, 3399499503, 3545756670, 3691295360, 3836115597, 3980217404, 4123600801, 4266265806, 4408212434,
  4549440697, 4689950604, 4829742161, 4968815371, 5107170233, 5244806742, 5381724888, 5517924659, 5653406037, 5788168999,
  5922213517, 6055539559, 6188147085, 6320036051, 6451206405, 6581658090, 6711391041, 6840405186, 6968700445, 7096276729,
  7223133942, 7349271977, 7474690719, 7599390042, 7723369806, 7846629864, 7969170055, 8090990204, 8212090122, 8332469605,
  8452128433, 8571066368, 8689283189, 8806778694, 8923552699, 9039605035, 9154935550, 9269544107, 9383430591, 9496594895,
  9609036930, 9720756618, 9831753898, 9942028721, 10051581053, 10160410870, 10268518163, 10375902934, 10482565197, 10588504976,
  10693722308, 10798217239, 10901989826, 11005040135, 11107368243, 11208974234, 11309858202, 11410020249, 11509460485, 11608179027,
  11706176001, 11803451538, 11900005776, 11995838860, 12090950940, 12185342173, 12279012719, 12371962744, 12464192418, 12555701915,
  12646491413, 12736561094, 12825911148, 12914541776, 13002453182, 13089645570, 13176119147, 13261874117, 13346910688, 13431229065,
  13514829453, 13597712062, 13679877100, 13761324773, 13842055285, 13922068836, 14001365624, 14079945843, 14157809685, 14234957337,
  14311388983, 14387104800, 14462104962, 14536389636, 14609958985, 14682813166, 14754952328, 14826376617, 14897086172, 14967081124,
  15036361596, 15104927701, 15172779544, 15239917219, 15306340812, 15372050397, 15437046036, 15501327782, 15564895674, 15627749740,
  15689889994, 15751316437, 15812029057, 15872027828, 15931312708, 15989883638, 16047740545, 16104883337, 16161311905, 16217026122,
  16272025842, 16326310899, 16379881108, 16432736261, 16484876129, 16536300460, 16587008979, 16637001386, 16686277355, 16734836534,
  16782678544, 16829802976, 16876209393, 16921897326, 16966866276, 17011115708, 17054645053, 17097453705, 17139541019, 17180906311,
  17221548853, 17261467875, 17300662559, 17339132040, 17376875402, 17413891673, 17450179824, 17485738767, 17520567348, 17554664344,
  17588028459, 17620658319, 17652552465, 17683709345, 17714127309, 17743804595, 17772739322, 17800929472, 17828372877, 17855067192,
  17881009862, 17906203010, 17930648804, 17954349293, 17977306362, 17999521944, 18020997935, 18041736914, 18061740100, 18081009318,
  18099546359, 18117352974, 18134430878, 18150781748, 18166407224, 18181308909, 18195488323, 18208946994, 18221686412, 18233708029,
  18245013260, 18255603482, 18265479986, 18274644072, 18283097003, 18290840004, 18297874260, 18304200868, 18309820936, 18314735533,
  18318945689, 18322452394, 18325256599, 18327359215, 18328761111, 18329463065, 18329465866, 18328770262, 18327376962, 18325286630,
  18322499891, 18319018002, 18314842736, 18309974457, 18304413602, 18298160446, 18291215222, 18283578235, 18275249626, 18266229490,
  18256518607, 18246116973, 18235024536, 18223241196, 18210766805, 18197601165, 18183744029, 18169195229, 18153954415, 18138021184,
  18121395079, 18104075728, 18086062565, 18067354969, 18047952404, 18027854133, 18007059802, 17985568699, 17963379901, 17940492423,
  17916905215, 17892617163, 17867627246, 17841934215, 17815536749, 17788433458, 17760622879, 17732103646, 17702874143, 17672932674,
  17642277463, 17610906916, 17578819225, 17546012095, 17512483558, 17478231460, 17443253377, 17407547103, 17371109985, 17333939664,
  17296033227, 17257387946, 17218000892, 17177868999, 17136989103, 17095357876, 17052971821, 17009827322, 16965920609, 16921247752,
  16875804669, 16829587062, 16782590633, 16734810694, 16686242346, 16636880470, 16586719712, 16535754465, 16483978860, 16431386737,
  16377971634, 16323726760, 16268645057, 16212718969, 16155940521, 16098301286, 16039792335, 15980404187, 15920126754, 15858949268,
  15796860231, 15733847225, 15669896843, 15604994536, 15539124406, 15472268967, 15404408778, 15335521995, 15265583707, 15194564218,
  15123069080, 15051106216, 14978662247, 14905718189, 14832281983, 14758350748, 14684015180, 14609100978, 14533688429, 14457774520,
  14381356199, 14304430371, 14226993897, 14149043595, 14070576240, 13991582656, 13912065431, 13832021197, 13751446536, 13670337981,
  13588692013, 13506498869, 13423761122, 13340475091, 13256637049, 13172243190, 13087283190, 13001759610, 12915668484, 12829005758,
  12741767323, 12653949004, 12565546557, 12476555667, 12386965019, 12296777086, 12205987330, 12114591132, 12022583792, 11929960529,
  11836804249, 11743183330, 11648916434, 11554013173, 11458453268, 11362231219, 11265356812, 11167808960, 11069581870, 10970764658,
  10871256132, 10771050111, 10670140319, 10568520318, 10466183553, 10363123347, 10259349997, 10154839340, 10049584255, 9943577426,
  9836829408, 9729314520, 9621024973, 9511971475, 9402127088, 9291541005, 9180166367, 9067974918, 8954957653, 8841105294,
  8726408345, 8610877916, 8494483096, 8377213603, 8259058897, 8140008097, 8020072515, 7899218137, 7777433106, 7654705234,
  7531056263, 7406457043, 7280842191, 7154252255, 7026660763, 6898030600, 6768387625, 6637671678, 6505918183, 6373052745,
  6239096565, 6104020851, 5967804780, 5830432442, 5691879564, 5552120669, 5411136860, 5268904502, 5125399095, 4980596915,
  4834465651, 4687001267, 4538148432, 4387875317, 4236148364, 4082931839, 3928187547, 3771875708, 3613952768, 3454373300,
  3293087966, 3130055320, 2965203498, 2798470702, 2629789903, 2459087580, 2286283042, 2111287865, 1934003487, 1754324348,
  1572119353, 1387247537, 1199546798, 1008827550, 814867272, 617394304, 416076868, 210494497, 0]

private def c172_m0 : List Nat :=
[0, 134119716, 267649158, 400588451, 532937719, 664697084, 795866670, 926446598, 1056436989, 1185837963,
  1314649638, 1442872131, 1570505558, 1697550033, 1824005667, 1949872571, 2075150853, 2199840618, 2323941973, 2447455028,
  2570379889, 2692716658, 2814465436, 2935626319, 3056199400, 3176184767, 3295582505, 3414392698, 3532615425, 3650250760,
  3767298772, 3883759527, 3999633084, 4114919497, 4229618815, 4343731082, 4457256335, 4570194607, 4682545923, 4794310303,
  4905487761, 5016078303, 5126081929, 5235498634, 5344328406, 5452571225, 5560227063, 5667295885, 5773777647, 5879672297,
  5984979774, 6089700009, 6193832923, 6297378427, 6400336423, 6502706804, 6604489452, 6705684238, 6806291024, 6906309660,
  7005739985, 7104581825, 7202834995, 7300499297, 7397574521, 7494060442, 7589956824, 7685263414, 7779979947, 7874106142,
  7967641703, 8060586319, 8152939661, 8244701384, 8335871125, 8426448504, 8516433121, 8605824558, 8694622376, 8782826117,
  8870435300, 8957449423, 9043867960, 9129690362, 9214916053, 9299544431, 9383574868, 9467006707, 9549839260, 9632071809,
  9713703603, 9794733857, 9875161748, 9954986415, 10034206957, 10112822429, 10190831840, 10268234150, 10345028266, 10421213038,
  10496787253, 10571749632, 10646098821, 10719833383, 10792951789, 10865452403, 10937333460, 11008596327, 11079242353, 11149272871,
  11218689194, 11287492976, 11355686020, 11423269569, 11490244849, 11556613043, 11622375341, 11687532916, 11752086923, 11816038499,
  11879388738, 11942138742, 12004289594, 12065842361, 12126798091, 12187157788, 12246922412, 12306092958, 12364670456, 12422655812,
  12480049885, 12536853626, 12593067941, 12648693745, 12703732073, 12758183747, 12812049542, 12865330243, 12918026675, 12970139586,
  13021669705, 13072617744, 13122984395, 13172770332, 13221976239, 13270602783, 13318650581, 13366120231, 13413012343, 13459327507,
  13505066356, 13550229442, 13594817202, 13638830119, 13682268654, 13725133794, 13767425506, 13809144225, 13850290366, 13890864322,
  13930866467, 13970297155, 14009156719, 14047445471, 14085163668, 14122311581, 14158889458, 14194897528, 14230335998, 14265205052,
  14299504817, 14333235435, 14366397024, 14398989681, 14431013480, 14462468434, 14493354571, 14523671897, 14553420392, 14582600014,
  14611210697, 14639252349, 14666724855, 14693628035, 14719961723, 14745725729, 14770919836, 14795543802, 14819597358, 14843080718,
  14865994493, 14888338236, 14910111559, 14931313957, 14951944897, 14972003906, 14991490390, 15010403726, 15028743812, 15046509959,
  15063701445, 15080317516, 15096357385, 15111820232, 15126705202, 15141011505, 15154738215, 15167884371, 15180448973, 15192431090,
  15203829646, 15214643526, 15224871685, 15234512925, 15243566343, 15252030768, 15259904871, 15267187279, 15273876573, 15279971287,
  15285470027, 15290371228, 15294673275, 15298374499, 15301473180, 15303967672, 15305856141, 15307136695, 15307807381, 15307866385,
  15307311733, 15306141083, 15304352342, 15301943275, 15298911443, 15295254574, 15290970057, 15286055503, 15280508103, 15274325190,
  15267503942, 15260041434, 15251934665, 15243180510, 15233775714, 15223716930, 15213000694, 15201623418, 15189581399, 15176870765,
  15163487644, 15149427864, 15134687092, 15119260824, 15103144376, 15086332866, 15068821211, 15050604103, 15031676000, 15012031104,
  14991663411, 14970566531, 14948733752, 14926158010, 14902831854, 14878747406, 14853896317, 14828269712, 14801858152, 14774651488,
  14746638807, 14717808312, 14688147166, 14657641305, 14626275156, 14594031286, 14560889876, 14526827086, 14492379931, 14457546707,
  14422325682, 14386715116, 14350774848, 14314532124, 14277892522, 14240854240, 14203411190, 14165565796, 14127316199, 14088660518,
  14049596854, 14010118898, 13970229102, 13929925506, 13889206127, 13848068964, 13806507472, 13764515020, 13722098652, 13679265494,
  13635994935, 13592280116, 13548137584, 13503560448, 13458551246, 13413131669, 13367265941, 13320946918, 13274177092, 13226963890,
  13179295107, 13131168313, 13082581040, 13033530810, 12984015103, 12934036473, 12883592372, 12832675046, 12781281839, 12729415339,
  12677072857, 12624262314, 12570970327, 12517177910, 12462893001, 12408112717, 12352927750, 12297163797, 12240901142, 12184136769,
  12126867623, 12069090605, 12010802574, 11952000345, 11892680689, 11832834427, 11772464144, 11711566467, 11650137977, 11588175202,
  11525674620, 11462626464, 11399033303, 11334891452, 11270197182, 11204946681, 11139129622, 11072748561, 11005799530, 10938278468,
  10870181263, 10801503736, 10732241638, 10662390649, 10591939449, 10520890508, 10449239282, 10376981147, 10304111398, 10230625248,
  10156605598, 10082120821, 10006989572, 9931221459, 9854796196, 9777708277, 9699967483, 9621552720, 9542458188, 9462772997,
  9382395948, 9301320853, 9219541429, 9137051231, 9053843696, 8969912138, 8885266848, 8799883654, 8713755427, 8626874842,
  8539252445, 8450862547, 8361697348, 8271767546, 8181046194, 8089582475, 7997329518, 7904259058, 7810362077, 7715629286,
  7620051177, 7523638847, 7426361372, 7328208457, 7229169547, 7129233747, 7028412354, 6926671338, 6823998827, 6720382616,
  6615844429, 6510355097, 6403849219, 6296367323, 6187882916, 6078358861, 5967820995, 5856209133, 5743558675, 5629795200,
  5514939880, 5398963896, 5281846393, 5163571430, 5044114699, 4923450687, 4801560458, 4678420337, 4554005781, 4428293020,
  4301249693, 4172871711, 4043103686, 3911913729, 3779268214, 3645131337, 3509464824, 3372228811, 3233379650, 3092871813,
  2950655848, 2806690184, 2660902816, 2513231787, 2363609891, 2211963401, 2058211391, 1902265160, 1744025821, 1583387423,
  1420218395, 1254377174, 1085700890, 913998935, 739047355, 560572342, 378238535, 191618306, 0]

private def c172_out : List Nat :=
[0, 134118581, 267646895, 400585067, 532933220, 664691478, 795859964, 926438799, 1056428104, 1185827998,
  1314638601, 1442860029, 1570492398, 1697535821, 1823990411, 1949856278, 2075133529, 2199822271, 2323922610, 2447434656,
  2570358515, 2692694290, 2814442081, 2935601984, 3056174091, 3176158492, 3295555271, 3414364512, 3532586294, 3650220691,
  3767267773, 3883727605, 3999600246, 4114885750, 4229584167, 4343695540, 4457219907, 4570157300, 4682507744, 4794271260,
  4905447860, 5016037552, 5126040335, 5235456205, 5344285149, 5452527147, 5560182172, 5667250188, 5773731151, 5879625010,
  5984931703, 6089651161, 6193783305, 6297328047, 6400285289, 6502654923, 6604436831, 6705630885, 6806236946, 6906254864,
  7005684478, 7104525615, 7202778090, 7300441704, 7397516247, 7494001495, 7589897210, 7685203142, 7779919024, 7874044575,
  7967579500, 8060523486, 8152876206, 8244637314, 8335806448, 8426383227, 8516367251, 8605758102, 8694555342, 8782758512,
  8870367132, 8957380699, 9043798688, 9129620548, 9214845704, 9299473555, 9383503472, 9466934798, 9549766846, 9631998897,
  9713630201, 9794659972, 9875087387, 9954911586, 10034131667, 10112746685, 10190755649, 10268157519, 10344951202, 10421135548,
  10496709345, 10571671313, 10646020098, 10719754264, 10792872281, 10865372512, 10937253193, 11008515691, 11079161356, 11149191519,
  11218607494, 11287410935, 11355603645, 11423186867, 11490161827, 11556529708, 11622291700, 11687448976, 11752002690, 11815953980,
  11879303940, 11942053671, 12004204257, 12065756764, 12126712240, 12187071690, 12246836073, 12306006384, 12364583654, 12422568787,
  12479962644, 12536766175, 12592980286, 12648605892, 12703644028, 12758095516, 12811961131, 12865241659, 12917937923, 12970050672,
  13021580635, 13072528523, 13122895029, 13172680827, 13221886602, 13270513019, 13318560696, 13366030230, 13412922232, 13459237291,
  13504976041, 13550139033, 13594726705, 13638739539, 13682177997, 13725043065, 13767334711, 13809053369, 13850199453, 13890773358,
  13930775458, 13970206106, 14009065635, 14047354357, 14085072529, 14122220421, 14158798283, 14194806343, 14230244808, 14265113862,
  14299413632, 14333144259, 14366305863, 14398898539, 14430922362, 14462377345, 14493263516, 14523580880, 14553329418, 14582509088,
  14611119823, 14639161532, 14666634100, 14693537346, 14719871105, 14745635186, 14770829373, 14795453423, 14819507067, 14842990520,
  14865904392, 14888248237, 14910021666, 14931224174, 14951855229, 14971914357, 14991400964, 15010314427, 15028654645, 15046420927,
  15063612552, 15080228767, 15096268784, 15111731783, 15126616908, 15140923371, 15154650245, 15167796568, 15180361342, 15192343634,
  15203742369, 15214556433, 15224784779, 15234426210, 15243479823, 15251944447, 15259818753, 15267101367, 15273790871, 15279885798,
  15285384755, 15290286177, 15294588448, 15298289900, 15301388813, 15303883540, 15305772248, 15307053044, 15307723976, 15307783229,
  15307228830, 15306058436, 15304269954, 15301861149, 15298829584, 15295172984, 15290888740, 15285974462, 15280427342, 15274244712,
  15267423750, 15259961532, 15251855056, 15243101197, 15233696700, 15223638218, 15212922287, 15201545320, 15189503612, 15176793292,
  15163410488, 15149351028, 15134610579, 15119184638, 15103068520, 15086257343, 15068746024, 15050529255, 15031601494, 15011956943,
  14991589597, 14970493067, 14948660641, 14926085256, 14902759460, 14878675374, 14853824650, 14828198413, 14801787224, 14774580933,
  14746568628, 14717738511, 14688077746, 14657572269, 14626206507, 14593963026, 14560822008, 14526759613, 14492312853, 14457480023,
  14422259392, 14386649220, 14350709346, 14314467016, 14277827809, 14240789922, 14203347266, 14165502266, 14127253063, 14088597777,
  14049534507, 14010056946, 13970167545, 13929864343, 13889145359, 13848008591, 13806447493, 13764455436, 13722039462, 13679206698,
  13635936533, 13592222108, 13548079971, 13503503229, 13458494422, 13413075240, 13367209907, 13320891278, 13274121846, 13226909038,
  13179240650, 13131114251, 13082527372, 13033477536, 12983962223, 12933983988, 12883540282, 12832623351, 12781230539, 12729364434,
  12677022347, 12624212198, 12570920606, 12517128583, 12462844069, 12408064179, 12352879607, 12297116049, 12240853788, 12184089810,
  12126821058, 12069044435, 12010756799, 11951954965, 11892635703, 11832789836, 11772419947, 11711522665, 11650094569, 11588132189,
  11525632001, 11462584240, 11398991474, 11334850018, 11270156143, 11204906037, 11139089373, 11072708707, 11005760070, 10938239403,
  10870142593, 10801465460, 10732203756, 10662353161, 10591902356, 10520853809, 10449202977, 10376945236, 10304075881, 10230590125,
  10156570870, 10082086487, 10006955633, 9931187914, 9854763046, 9777675522, 9699935123, 9621520755, 9542426618, 9462741822,
  9382365167, 9301290467, 9219511437, 9137021633, 9053814492, 8969883329, 8885238433, 8799855634, 8713727802, 8626847612,
  8539225610, 8450836106, 8361671301, 8271741894, 8181020937, 8089557612, 7997305050, 7904234984, 7810338398, 7715606002,
  7620028287, 7523616351, 7426339270, 7328186749, 7229148233, 7129212828, 7028391830, 6926651209, 6823979093, 6720363277,
  6615825485, 6510336548, 6403831065, 6296349564, 6187865551, 6078341891, 5967804419, 5856192952, 5743542889, 5629779808,
  5514924883, 5398949293, 5281832185, 5163557617, 5044101281, 4923437663, 4801547829, 4678408103, 4553993942, 4428281575,
  4301238643, 4172861056, 4043093426, 3911903863, 3779258743, 3645122260, 3509456142, 3372220524, 3233371758, 3092864316,
  2950648746, 2806683476, 2660896502, 2513225868, 2363604366, 2211958270, 2058206654, 1902260817, 1744021873, 1583383870,
  1420215236, 1254374410, 1085698521, 913996961, 739045776, 560571157, 378237745, 191617911, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 448 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 318 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 84237129 84890130 1000000 tailC_130_1024 318 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 192809907138 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    192809907138 * 653001 ^ 60 ≤ 2 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 448, (runPrimalTours 448 130 1024 60 (gsInitList180 448)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 448) (b := 130) (epsP := 1024) (s_sub_b := 318) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 84237129) (bp := 84890130) (p := 653001) (q := 1000000)
    (D := 1000000000) (A := 192809907138) (B := 2) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 448 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 276) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 448 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 276) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 448 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 448 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 448 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 448 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 448 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 448 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 448 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 448 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 134118580 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 448 W14_D_FIN W14_EPS_172 (runCone 448 w14OuterCone c172_out) = 134118580 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 134118580 D24 (544388 * 544388) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 448 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 448 448 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 448 448 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 448, (gsSchedUQ24_180 448 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 448 w14OuterStages = (runPrimalTours 448 172 W14_EPS_172 23 (runPrimalTours 448 130 W14_EPS_PRE 60 (gsInitList180 448))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 448 w14OuterStages = (runPrimalTours 448 172 44000 23 (runPrimalTours 448 130 1024 60 (gsInitList180 448))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 448 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 448) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 448) (le_refl 448)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 448) (le_refl 448)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 134118580 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 448 W14_D_FIN W14_EPS_172
            (runCone 448 w14OuterCone (gsSchedUQ24_180 448 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 448 W14_D_FIN W14_EPS_172 (runCone 448 w14OuterCone c172_out) := hmono_n
      _ = 134118580 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((134118580 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((544388 * 544388 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
