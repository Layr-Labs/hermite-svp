import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 356` Hermite Multiplier (`gamma = 24671125 / 1000000 = 24.671125`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `107563207` (`gamma_exact = 24.671121 <= 24.671125`).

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
def W14_GAMMA_NUM : Nat := 24671125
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
[0, 896690240, 1788328704, 2674915392, 3556450304, 4432933440, 5304364800, 6170744384, 7032072192, 7888348224,
  8739572480, 9585744960, 10426865664, 11262934592, 12093951744, 12919917120, 13740830720, 14556692544, 15367502592, 16173260864,
  16973967360, 17769622080, 18560225024, 19345776192, 20126275584, 20901723200, 21672119040, 22437463104, 23197755392, 23952995904,
  24703184640, 25448321600, 26188406784, 26923440192, 27653421824, 28378351680, 29098229760, 29813056064, 30522830592, 31227553344,
  31927224320, 32621843520, 33311410944, 33995926592, 34675390464, 35349802560, 36019162880, 36683471424, 37342728192, 37996933184,
  38646086400, 39290187840, 39929237504, 40563235392, 41192181504, 41816075840, 42434918400, 43048709184, 43657448192, 44261135424,
  44859770880, 45453354560, 46041886464, 46625366592, 47203794944, 47777171520, 48345496320, 48908769344, 49466990592, 50020160064,
  50568277760, 51111343680, 51649357824, 52182320192, 52710230784, 53233089600, 53750896640, 54263651904, 54771355392, 55274007104,
  55771607040, 56264155200, 56751651584, 57234096192, 57711489024, 58183830080, 58651119360, 59113356864, 59570542592, 60022676544,
  60469758720, 60911789120, 61348767744, 61780694592, 62207569664, 62629392960, 63046164480, 63457884224, 63864552192, 64266168384,
  64662732800, 65054245440, 65440706304, 65822115392, 66198472704, 66569778240, 66936032000, 67297233984, 67653384192, 68004482624,
  68350529280, 68691524160, 69027467264, 69358358592, 69684198144, 70004985920, 70320721920, 70631406144, 70937038592, 71237619264,
  71533148160, 71823625280, 72109050624, 72389424192, 72664745984, 72935016000, 73200234240, 73460400704, 73715515392, 73965578304,
  74210589440, 74450548800, 74685456384, 74915312192, 75140116224, 75359868480, 75574568960, 75784217664, 75988814592, 76188359744,
  76382853120, 76572294720, 76756684544, 76936022592, 77110308864, 77279543360, 77443726080, 77602857024, 77756936192, 77905963584,
  78049939200, 78188863040, 78322735104, 78451555392, 78575323904, 78694040640, 78807705600, 78916318784, 79019880192, 79118389824,
  79211847680, 79300253760, 79383608064, 79461910592, 79535161344, 79603360320, 79666507520, 79724602944, 79777646592, 79825638464,
  79868578560, 79906466880, 79939303424, 79967088192, 79989821184, 80007502400, 80020131840, 80027709504, 80030235392, 80027709504,
  80020131840, 80007502400, 79989821184, 79967088192, 79939303424, 79906466880, 79868578560, 79825638464, 79777646592, 79724602944,
  79666507520, 79603360320, 79535161344, 79461910592, 79383608064, 79300253760, 79211847680, 79118389824, 79019880192, 78916318784,
  78807705600, 78694040640, 78575323904, 78451555392, 78322735104, 78188863040, 78049939200, 77905963584, 77756936192, 77602857024,
  77443726080, 77279543360, 77110308864, 76936022592, 76756684544, 76572294720, 76382853120, 76188359744, 75988814592, 75784217664,
  75574568960, 75359868480, 75140116224, 74915312192, 74685456384, 74450548800, 74210589440, 73965578304, 73715515392, 73460400704,
  73200234240, 72935016000, 72664745984, 72389424192, 72109050624, 71823625280, 71533148160, 71237619264, 70937038592, 70631406144,
  70320721920, 70004985920, 69684198144, 69358358592, 69027467264, 68691524160, 68350529280, 68004482624, 67653384192, 67297233984,
  66936032000, 66569778240, 66198472704, 65822115392, 65440706304, 65054245440, 64662732800, 64266168384, 63864552192, 63457884224,
  63046164480, 62629392960, 62207569664, 61780694592, 61348767744, 60911789120, 60469758720, 60022676544, 59570542592, 59113356864,
  58651119360, 58183830080, 57711489024, 57234096192, 56751651584, 56264155200, 55771607040, 55274007104, 54771355392, 54263651904,
  53750896640, 53233089600, 52710230784, 52182320192, 51649357824, 51111343680, 50568277760, 50020160064, 49466990592, 48908769344,
  48345496320, 47777171520, 47203794944, 46625366592, 46041886464, 45453354560, 44859770880, 44261135424, 43657448192, 43048709184,
  42434918400, 41816075840, 41192181504, 40563235392, 39929237504, 39290187840, 38646086400, 37996933184, 37342728192, 36683471424,
  36019162880, 35349802560, 34675390464, 33995926592, 33311410944, 32621843520, 31927224320, 31227553344, 30522830592, 29813056064,
  29098229760, 28378351680, 27653421824, 26923440192, 26188406784, 25448321600, 24703184640, 23952995904, 23197755392, 22437463104,
  21672119040, 20901723200, 20126275584, 19345776192, 18560225024, 17769622080, 16973967360, 16173260864, 15367502592, 14556692544,
  13740830720, 12919917120, 12093951744, 11262934592, 10426865664, 9585744960, 8739572480, 7888348224, 7032072192, 6170744384,
  5304364800, 4432933440, 3556450304, 2674915392, 1788328704, 896690240, 0]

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
[0, 129260066, 257799129, 385617344, 512714872, 639091879, 764748535, 889685015, 1013901496, 1137398160,
  1260175196, 1382232807, 1503571195, 1624190566, 1744091125, 1863273078, 1981736631, 2099481990, 2216509361, 2332818953,
  2448410974, 2563285630, 2677443124, 2790883657, 2903607427, 3015614629, 3126905453, 3237480088, 3347338716, 3456481515,
  3564908659, 3672620316, 3779616648, 3885897811, 3991463955, 4096315226, 4200451764, 4303873699, 4406581154, 4508574242,
  4609853067, 4710417725, 4810268300, 4909404867, 5007827489, 5105536217, 5202531091, 5298812139, 5394379375, 5489232800,
  5583372402, 5676798156, 5769510018, 5861507931, 5952791820, 6043361594, 6133217145, 6222358344, 6310785047, 6398497087,
  6485494278, 6571776413, 6657343263, 6742194577, 6826330079, 6909749469, 6992452421, 7074438583, 7155707575, 7236258990,
  7316092389, 7395207305, 7473603237, 7551279651, 7628235978, 7704471612, 7779985909, 7854778183, 7928847708, 8002193712,
  8074815379, 8146711843, 8217882187, 8288325440, 8358040574, 8427026499, 8495282062, 8562806041, 8629597139, 8695653982,
  8760975111, 8825558974, 8889403920, 8952508188, 9014869897, 9076487030, 9137357417, 9197478714, 9256848367, 9315468498,
  9373341275, 9430468746, 9486852798, 9542495363, 9597398337, 9651564299, 9704994467, 9757690668, 9809654691, 9860888288,
  9911393174, 9961171026, 10010223485, 10058552153, 10106158550, 10153044203, 10199210603, 10244659202, 10289391415, 10333408619,
  10376712105, 10419303174, 10461183088, 10502353071, 10542814309, 10582567899, 10621614949, 10659956529, 10697593668, 10734527356,
  10770758544, 10806288142, 10841117021, 10875245957, 10908675740, 10941407119, 10973440801, 11004777452, 11035417696, 11065362790,
  11094614506, 11123173210, 11151039337, 11178213164, 11204694922, 11230484917, 11255583290, 11279990137, 11303706237, 11326731586,
  11349066132, 11370709775, 11391662367, 11411923710, 11431493556, 11450371739, 11468557908, 11486051659, 11502852536, 11518960168,
  11534373988, 11549093374, 11563117792, 11576446503, 11589079154, 11601015034, 11612253219, 11622792723, 11632632497, 11641771427,
  11650208493, 11657942444, 11664971961, 11671295653, 11676912056, 11681819806, 11686017285, 11689502799, 11692274571, 11694331006,
  11695670298, 11696290150, 11696188596, 11695363481, 11693812381, 11691533089, 11688522953, 11684779615, 11680300160, 11675081861,
  11669121790, 11662416880, 11654963967, 11646759723, 11637800651, 11628083134, 11617603403, 11606357528, 11594341428, 11581550803,
  11567981357, 11553628400, 11538487034, 11522552140, 11505818364, 11488280100, 11469931477, 11450766336, 11430778216, 11409960325,
  11388305605, 11365806499, 11342455034, 11318242782, 11293160814, 11267199649, 11240349199, 11212598695, 11183936640, 11154350616,
  11123827217, 11092351892, 11059908744, 11026480288, 10992047081, 10956587280, 10920075975, 10882483468, 10844415313, 10805879432,
  10766862446, 10727345370, 10687336147, 10646831895, 10605923310, 10564436091, 10522450524, 10479963598, 10436972259, 10393473413,
  10349463921, 10304940602, 10259900229, 10214333628, 10168243385, 10121626133, 10074478454, 10026796882, 9978577896, 9929811735,
  9880500971, 9830641922, 9780230863, 9729263986, 9677730969, 9625634371, 9572970228, 9519734484, 9465923031, 9411531694,
  9356556230, 9300992322, 9244828656, 9188067705, 9130704932, 9072735717, 9014155360, 8954959080, 8895229783, 8835035847,
  8774195933, 8712719654, 8650586731, 8587791664, 8524344240, 8460223371, 8395423263, 8330033034, 8263951490, 8197172451,
  8129689641, 8061496623, 7992586841, 7922953617, 7852607249, 7781523575, 7709695473, 7637115627, 7563794591, 7489706686,
  7414844122, 7339217606, 7262800201, 7185641100, 7107693444, 7028928978, 6949338696, 6868913320, 6787643354, 6705539908,
  6622572070, 6538729560, 6454001836, 6368378019, 6281869420, 6194442024, 6106083976, 6016783087, 5926561099, 5835388862,
  5743200993, 5650038040, 5555873531, 5460670350, 5364454358, 5267165394, 5168838882, 5069400426, 4968871228, 4867222496,
  4764433408, 4660488053, 4555362158, 4449030246, 4341473419, 4232668043, 4122589619, 4011214421, 3898510140, 3784472738,
  3669046885, 3552200753, 3433900782, 3314111239, 3192793929, 3069909073, 2945413115, 2819260630, 2691402279, 2561796616,
  2430371777, 2297065963, 2161812147, 2024536806, 1885159251, 1743591056, 1599733661, 1453481504, 1304703491, 1153258658,
  998984901, 841692636, 681159341, 517113356, 349222902, 177067514, 0]

private def eVec130 : List Nat :=
[0, 15236721, 30363060, 45378519, 60282618, 75074891, 89754882, 104322154, 118776278, 133116843,
  147343447, 161455704, 175453239, 189335690, 203102707, 216753953, 230289102, 243707840, 257009867, 270194890,
  283262632, 296212825, 309045211, 321759545, 334355593, 346833128, 359191938, 371431818, 383552576, 395554027,
  407435998, 419198324, 430840853, 442363438, 453765943, 465048244, 476210222, 487251769, 498172785, 508973179,
  519652870, 530211782, 540649850, 550967016, 561163231, 571238454, 581192649, 591025792, 600737864, 610328852,
  619798755, 629147574, 638375321, 647482013, 656467674, 665332336, 674076036, 682698819, 691200736, 699581844,
  707842207, 715981895, 724000982, 731899552, 739677692, 747335494, 754873059, 762290491, 769587900, 776765403,
  783823119, 790761175, 797579702, 804278838, 810858723, 817319503, 823661330, 829884359, 835988751, 841974671,
  847842288, 853591777, 859223315, 864737084, 870133273, 875412070, 880573672, 885618276, 890546086, 895357307,
  900052150, 904630829, 909093561, 913440566, 917672070, 921788300, 925789488, 929675866, 933447674, 937105792,
  940651096, 944084452, 947406722, 950618760, 953721415, 956715527, 959601932, 962381459, 965054928, 967623157,
  970086955, 972447125, 974704463, 976859762, 978913807, 980867375, 982721240, 984476169, 986132923, 987692256,
  989154920, 990521656, 991793203, 992970294, 994053654, 995044006, 995942063, 996748537, 997464131, 998089545,
  998625473, 999072602, 999431616, 999703193, 999888005, 999986720, 1000000000, 999928502, 999772878, 999533776,
  999211838, 998807700, 998321995, 997755351, 997108390, 996381730, 995575984, 994691760, 993729663, 992690290,
  991574237, 990382093, 989114444, 987771871, 986354949, 984864251, 983300345, 981663792, 979955153, 978174982,
  976323828, 974402239, 972410755, 970349915, 968220252, 966022295, 963756569, 961423597, 959023895, 956557977,
  954026351, 951429524, 948767997, 946042268, 943252830, 940400173, 937484785, 934507146, 931467738, 928367033,
  925205504, 921983619, 918701843, 915360635, 911960452, 908501750, 904984977, 901410581, 897779004, 894090687,
  890346066, 886545574, 882689641, 878778693, 874813154, 870793443, 866719978, 862593171, 858413433, 854181171,
  849896790, 845560690, 841173268, 836734921, 832246038, 827707010, 823118222, 818480057, 813792894, 809057111,
  804273081, 799441175, 794561763, 789635209, 784661875, 779642123, 774576308, 769464785, 764307906, 759106020,
  753859473, 748568608, 743233766, 737855286, 732433503, 726968750, 721461359, 715911657, 710361955, 704812253,
  699262551, 693712849, 688163147, 682613445, 677063743, 671514041, 665964339, 660414637, 654864935, 649315233,
  643765531, 638215829, 632666127, 627116425, 621566723, 616017021, 610467319, 604917617, 599367915, 593818213,
  588268511, 582718809, 577169107, 571619405, 566069703, 560520001, 554970299, 549420597, 543870894, 538321191,
  532771488, 527221785, 521672082, 516122379, 510572676, 505022973, 499473270, 493923567, 488373864, 482824161,
  477274458, 471724755, 466175052, 460625349, 455075646, 449525943, 443976240, 438426537, 432876834, 427327131,
  421777428, 416227725, 410678022, 405128319, 399578616, 394028913, 388479210, 382929507, 377379804, 371830101,
  366280398, 360730695, 355180992, 349631289, 344081586, 338531883, 332982180, 327432477, 321882774, 316333071,
  310783368, 305233665, 299683962, 294134259, 288584556, 283034853, 277485150, 271935447, 266385744, 260836041,
  255286338, 249736635, 244186932, 238637229, 233087526, 227537823, 221988120, 216438417, 210888714, 205339011,
  199789308, 194239605, 188689902, 183140199, 177590496, 172040793, 166491090, 160941387, 155391684, 149841981,
  144292278, 138742575, 133192872, 127643169, 122093466, 116543763, 110994060, 105444357, 99894654, 94344951,
  88795248, 83245545, 77695842, 72146139, 66596436, 61046733, 55497030, 49947327, 44397624, 38847921,
  33298218, 27748515, 22198812, 16649109, 11099406, 5549703, 0]

private def u130 : List Nat :=
[0, 129260067, 257799130, 385617345, 512714873, 639091880, 764748536, 889685016, 1013901497, 1137398161,
  1260175197, 1382232808, 1503571196, 1624190567, 1744091126, 1863273079, 1981736632, 2099481991, 2216509362, 2332818954,
  2448410975, 2563285631, 2677443125, 2790883658, 2903607428, 3015614630, 3126905454, 3237480089, 3347338717, 3456481516,
  3564908660, 3672620317, 3779616649, 3885897812, 3991463956, 4096315227, 4200451765, 4303873700, 4406581155, 4508574243,
  4609853068, 4710417726, 4810268301, 4909404868, 5007827490, 5105536218, 5202531092, 5298812140, 5394379376, 5489232801,
  5583372403, 5676798157, 5769510019, 5861507932, 5952791821, 6043361595, 6133217146, 6222358345, 6310785048, 6398497088,
  6485494279, 6571776414, 6657343264, 6742194578, 6826330080, 6909749470, 6992452422, 7074438584, 7155707576, 7236258991,
  7316092390, 7395207306, 7473603238, 7551279652, 7628235979, 7704471613, 7779985910, 7854778184, 7928847709, 8002193713,
  8074815380, 8146711844, 8217882188, 8288325441, 8358040575, 8427026500, 8495282063, 8562806042, 8629597140, 8695653983,
  8760975112, 8825558975, 8889403921, 8952508189, 9014869898, 9076487031, 9137357418, 9197478715, 9256848368, 9315468499,
  9373341276, 9430468747, 9486852799, 9542495364, 9597398338, 9651564300, 9704994468, 9757690669, 9809654692, 9860888289,
  9911393175, 9961171027, 10010223486, 10058552154, 10106158551, 10153044204, 10199210604, 10244659203, 10289391416, 10333408620,
  10376712106, 10419303175, 10461183089, 10502353072, 10542814310, 10582567900, 10621614950, 10659956530, 10697593669, 10734527357,
  10770758545, 10806288143, 10841117022, 10875245958, 10908675741, 10941407120, 10973440802, 11004777453, 11035417697, 11065362791,
  11094614507, 11123173211, 11151039338, 11178213165, 11204694923, 11230484918, 11255583291, 11279990138, 11303706238, 11326731587,
  11349066133, 11370709776, 11391662368, 11411923711, 11431493557, 11450371740, 11468557909, 11486051660, 11502852537, 11518960169,
  11534373989, 11549093375, 11563117793, 11576446504, 11589079155, 11601015035, 11612253220, 11622792724, 11632632498, 11641771428,
  11650208494, 11657942445, 11664971962, 11671295654, 11676912057, 11681819807, 11686017286, 11689502800, 11692274572, 11694331007,
  11695670299, 11696290151, 11696188597, 11695363482, 11693812382, 11691533090, 11688522954, 11684779616, 11680300161, 11675081862,
  11669121791, 11662416881, 11654963968, 11646759724, 11637800652, 11628083135, 11617603404, 11606357529, 11594341429, 11581550804,
  11567981358, 11553628401, 11538487035, 11522552141, 11505818365, 11488280101, 11469931478, 11450766337, 11430778217, 11409960326,
  11388305606, 11365806500, 11342455035, 11318242783, 11293160815, 11267199650, 11240349200, 11212598696, 11183936641, 11154350617,
  11123827218, 11092351893, 11059908745, 11026480289, 10992047082, 10956587281, 10920075976, 10882483469, 10844415314, 10805879433,
  10766862447, 10727345371, 10687336148, 10646831896, 10605923311, 10564436092, 10522450525, 10479963599, 10436972260, 10393473414,
  10349463922, 10304940603, 10259900230, 10214333629, 10168243386, 10121626134, 10074478455, 10026796883, 9978577897, 9929811736,
  9880500972, 9830641923, 9780230864, 9729263987, 9677730970, 9625634372, 9572970229, 9519734485, 9465923032, 9411531695,
  9356556231, 9300992323, 9244828657, 9188067706, 9130704933, 9072735718, 9014155361, 8954959081, 8895229784, 8835035848,
  8774195934, 8712719655, 8650586732, 8587791665, 8524344241, 8460223372, 8395423264, 8330033035, 8263951491, 8197172452,
  8129689642, 8061496624, 7992586842, 7922953618, 7852607250, 7781523576, 7709695474, 7637115628, 7563794592, 7489706687,
  7414844123, 7339217607, 7262800202, 7185641101, 7107693445, 7028928979, 6949338697, 6868913321, 6787643355, 6705539909,
  6622572071, 6538729561, 6454001837, 6368378020, 6281869421, 6194442025, 6106083977, 6016783088, 5926561100, 5835388863,
  5743200994, 5650038041, 5555873532, 5460670351, 5364454359, 5267165395, 5168838883, 5069400427, 4968871229, 4867222497,
  4764433409, 4660488054, 4555362159, 4449030247, 4341473420, 4232668044, 4122589620, 4011214422, 3898510141, 3784472739,
  3669046886, 3552200754, 3433900783, 3314111240, 3192793930, 3069909074, 2945413116, 2819260631, 2691402280, 2561796617,
  2430371778, 2297065964, 2161812148, 2024536807, 1885159252, 1743591057, 1599733662, 1453481505, 1304703492, 1153258659,
  998984902, 841692637, 681159342, 517113357, 349222903, 177067515, 0]

private def c172_out : List Nat :=
[0, 107563209, 214522300, 320876328, 426624302, 531765182, 636297875, 740221231, 843534038, 946235016,
  1048322811, 1149795987, 1250653014, 1350892256, 1450511947, 1549513456, 1647898131, 1745667305, 1842822291, 1939364743,
  2035296463, 2130618695, 2225332665, 2319439556, 2412940558, 2505836844, 2598129568, 2689819868, 2780908838, 2871397579,
  2961287175, 3050578692, 3139273178, 3227371638, 3314875031, 3401784352, 3488100632, 3573824775, 3658957642, 3743500183,
  3827453304, 3910817920, 3993595066, 4075785564, 4157390189, 4238409727, 4318845001, 4398696760, 4477965733, 4556652631,
  4634758147, 4712282955, 4789227739, 4865593166, 4941379853, 5016588397, 5091219408, 5165273477, 5238751237, 5311653239,
  5383979921, 5455731765, 5526909232, 5597513310, 5667543965, 5737001633, 5805886727, 5874199642, 5941940751, 6009110408,
  6075708946, 6141736677, 6207193859, 6272080761, 6336397633, 6400144703, 6463322177, 6525930241, 6587969021, 6649438658,
  6710339271, 6770670957, 6830433790, 6889627783, 6948252964, 7006309338, 7063796886, 7120715566, 7177065311, 7232846030,
  7288057608, 7342699864, 7396772632, 7450275723, 7503208919, 7555571978, 7607364632, 7658587094, 7709239976, 7759322830,
  7808835268, 7857776786, 7906146850, 7953944987, 8001170604, 8047823077, 8093902304, 8139407596, 8184338231, 8228693455,
  8272472481, 8315674489, 8358298624, 8400344096, 8441809979, 8482695312, 8522999095, 8562720397, 8601858142, 8640411215,
  8678378570, 8715759011, 8752551634, 8788755267, 8824368582, 8859390206, 8893818719, 8927652656, 8960890622, 8993531053,
  9025572333, 9057012795, 9087850717, 9118084454, 9147712171, 9176731976, 9205141917, 9232940180, 9260124790, 9286693406,
  9312643934, 9337974139, 9362681583, 9386763993, 9410218758, 9433043489, 9455235379, 9476791758, 9497709806, 9517986597,
  9537619130, 9556604280, 9574938792, 9592619320, 9609642399, 9626004441, 9641701743, 9656730433, 9671086639, 9684766189,
  9697764750, 9710077819, 9721700710, 9732628543, 9742856234, 9752378474, 9761189722, 9769284181, 9776655845, 9783298325,
  9789204909, 9794368533, 9798781746, 9802436669, 9805324954, 9807437726, 9808765546, 9809298265, 9809024969, 9807933861,
  9806012106, 9803245639, 9799618886, 9795114414, 9789712405, 9783389019, 9776681268, 9769587448, 9762105827, 9754234665,
  9746033801, 9737530481, 9728630283, 9719331405, 9709627758, 9699521768, 9689011575, 9678095298, 9666771038, 9655032486,
  9642882094, 9630317902, 9617337927, 9603940168, 9590118080, 9575865032, 9561188068, 9546094314, 9530563158, 9514587742,
  9498184614, 9481346881, 9464077083, 9446396910, 9428270586, 9409690967, 9390660545, 9371186747, 9351257368, 9330869978,
  9310022109, 9288711283, 9266934980, 9244695754, 9221991057, 9198813135, 9175159332, 9151032236, 9126429158, 9101358019,
  9075805436, 9049752423, 9023206918, 8996166038, 8968720475, 8940695926, 8912172675, 8883147706, 8853617963, 8823580349,
  8793031722, 8761968897, 8730388645, 8698281787, 8665650907, 8632492634, 8598803548, 8564580177, 8529818998, 8494510246,
  8458656489, 8422254042, 8385299176, 8347788079, 8309710424, 8271068767, 8231859140, 8192077482, 8151719681, 8110781557,
  8069258863, 8027147278, 7984435482, 7941125944, 7897214121, 7852695390, 7807565045, 7761818299, 7715538053, 7668792680,
  7621400835, 7573372126, 7524686267, 7475337752, 7425336362, 7374661003, 7323305875, 7271360088, 7218722443, 7165386752,
  7111346732, 7056595938, 7001127807, 6944935653, 6888029767, 6830385977, 6771997154, 6712855973, 6652972980, 6592322486,
  6530896691, 6468706293, 6405724345, 6342000030, 6277486477, 6212155421, 6145997844, 6079004457, 6011165752, 5942492826,
  5872954754, 5802541242, 5731241736, 5659045340, 5585963351, 5511961739, 5437028632, 5361151825, 5284353042, 5206603114,
  5127836640, 5048094148, 4967349145, 4885564494, 4802766032, 4718893574, 4633982520, 4547958448, 4460842532, 4372605952,
  4283227853, 4192692294, 4100974967, 4008050359, 3913899534, 3818498817, 3721823665, 3623850308, 3524546385, 3423907807,
  3321879186, 3218428632, 3113522521, 3007125047, 2899197938, 2789701329, 2678591572, 2565823139, 2451346578, 2335120317,
  2217072353, 2097140728, 1975258236, 1851351149, 1725338543, 1597131716, 1466631781, 1333732787, 1198303163, 1060201346,
  919264466, 775301915, 628089739, 477354130, 322759727, 163878902, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 356 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 226 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 65039865 65544050 1000000 tailC_130_1024 226 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 129668691460 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    129668691460 * 504185 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 356, (runPrimalTours 356 130 1024 40 (gsInitList180 356)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 356) (b := 130) (epsP := 1024) (s_sub_b := 226) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 65039865) (bp := 65544050) (p := 504185) (q := 1000000)
    (D := 1000000000) (A := 129668691460) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 356 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 184) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 356 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 356 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 107563207 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 356 W14_D_FIN W14_EPS_172 (runCone 356 w14OuterCone c172_out) = 107563207 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 107563207 D24 (24671125 * 24671125) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 356 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 356 356 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 356 356 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 356, (gsSchedUQ24_180 356 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 356 w14OuterStages = (runPrimalTours 356 172 W14_EPS_172 14 (runPrimalTours 356 130 W14_EPS_PRE 40 (gsInitList180 356))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 356 w14OuterStages = (runPrimalTours 356 172 44000 14 (runPrimalTours 356 130 1024 40 (gsInitList180 356))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 356 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 356) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 356) (le_refl 356)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 356) (le_refl 356)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 107563207 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 356 W14_D_FIN W14_EPS_172
            (runCone 356 w14OuterCone (gsSchedUQ24_180 356 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 356 W14_D_FIN W14_EPS_172 (runCone 356 w14OuterCone c172_out) := hmono_n
      _ = 107563207 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((107563207 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((24671125 * 24671125 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
