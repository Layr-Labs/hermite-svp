import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 464` Hermite Multiplier (`gamma = 625531 / 10000 = 62.553100`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `138781642` (`gamma_exact = 62.553065 <= 62.553100`).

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
def W14_GAMMA_NUM : Nat := 625531
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 25 W14_EPS_172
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
[0, 1169486144, 2333920512, 3493303104, 4647633920, 5796912960, 6941140224, 8080315712, 9214439424, 10343511360,
  11467531520, 12586499904, 13700416512, 14809281344, 15913094400, 17011855680, 18105565184, 19194222912, 20277828864, 21356383040,
  22429885440, 23498336064, 24561734912, 25620081984, 26673377280, 27721620800, 28764812544, 29802952512, 30836040704, 31864077120,
  32887061760, 33904994624, 34917875712, 35925705024, 36928482560, 37926208320, 38918882304, 39906504512, 40889074944, 41866593600,
  42839060480, 43806475584, 44768838912, 45726150464, 46678410240, 47625618240, 48567774464, 49504878912, 50436931584, 51363932480,
  52285881600, 53202778944, 54114624512, 55021418304, 55923160320, 56819850560, 57711489024, 58598075712, 59479610624, 60356093760,
  61227525120, 62093904704, 62955232512, 63811508544, 64662732800, 65508905280, 66350025984, 67186094912, 68017112064, 68843077440,
  69663991040, 70479852864, 71290662912, 72096421184, 72897127680, 73692782400, 74483385344, 75268936512, 76049435904, 76824883520,
  77595279360, 78360623424, 79120915712, 79876156224, 80626344960, 81371481920, 82111567104, 82846600512, 83576582144, 84301512000,
  85021390080, 85736216384, 86445990912, 87150713664, 87850384640, 88545003840, 89234571264, 89919086912, 90598550784, 91272962880,
  91942323200, 92606631744, 93265888512, 93920093504, 94569246720, 95213348160, 95852397824, 96486395712, 97115341824, 97739236160,
  98358078720, 98971869504, 99580608512, 100184295744, 100782931200, 101376514880, 101965046784, 102548526912, 103126955264, 103700331840,
  104268656640, 104831929664, 105390150912, 105943320384, 106491438080, 107034504000, 107572518144, 108105480512, 108633391104, 109156249920,
  109674056960, 110186812224, 110694515712, 111197167424, 111694767360, 112187315520, 112674811904, 113157256512, 113634649344, 114106990400,
  114574279680, 115036517184, 115493702912, 115945836864, 116392919040, 116834949440, 117271928064, 117703854912, 118130729984, 118552553280,
  118969324800, 119381044544, 119787712512, 120189328704, 120585893120, 120977405760, 121363866624, 121745275712, 122121633024, 122492938560,
  122859192320, 123220394304, 123576544512, 123927642944, 124273689600, 124614684480, 124950627584, 125281518912, 125607358464, 125928146240,
  126243882240, 126554566464, 126860198912, 127160779584, 127456308480, 127746785600, 128032210944, 128312584512, 128587906304, 128858176320,
  129123394560, 129383561024, 129638675712, 129888738624, 130133749760, 130373709120, 130608616704, 130838472512, 131063276544, 131283028800,
  131497729280, 131707377984, 131911974912, 132111520064, 132306013440, 132495455040, 132679844864, 132859182912, 133033469184, 133202703680,
  133366886400, 133526017344, 133680096512, 133829123904, 133973099520, 134112023360, 134245895424, 134374715712, 134498484224, 134617200960,
  134730865920, 134839479104, 134943040512, 135041550144, 135135008000, 135223414080, 135306768384, 135385070912, 135458321664, 135526520640,
  135589667840, 135647763264, 135700806912, 135748798784, 135791738880, 135829627200, 135862463744, 135890248512, 135912981504, 135930662720,
  135943292160, 135950869824, 135953395712, 135950869824, 135943292160, 135930662720, 135912981504, 135890248512, 135862463744, 135829627200,
  135791738880, 135748798784, 135700806912, 135647763264, 135589667840, 135526520640, 135458321664, 135385070912, 135306768384, 135223414080,
  135135008000, 135041550144, 134943040512, 134839479104, 134730865920, 134617200960, 134498484224, 134374715712, 134245895424, 134112023360,
  133973099520, 133829123904, 133680096512, 133526017344, 133366886400, 133202703680, 133033469184, 132859182912, 132679844864, 132495455040,
  132306013440, 132111520064, 131911974912, 131707377984, 131497729280, 131283028800, 131063276544, 130838472512, 130608616704, 130373709120,
  130133749760, 129888738624, 129638675712, 129383561024, 129123394560, 128858176320, 128587906304, 128312584512, 128032210944, 127746785600,
  127456308480, 127160779584, 126860198912, 126554566464, 126243882240, 125928146240, 125607358464, 125281518912, 124950627584, 124614684480,
  124273689600, 123927642944, 123576544512, 123220394304, 122859192320, 122492938560, 122121633024, 121745275712, 121363866624, 120977405760,
  120585893120, 120189328704, 119787712512, 119381044544, 118969324800, 118552553280, 118130729984, 117703854912, 117271928064, 116834949440,
  116392919040, 115945836864, 115493702912, 115036517184, 114574279680, 114106990400, 113634649344, 113157256512, 112674811904, 112187315520,
  111694767360, 111197167424, 110694515712, 110186812224, 109674056960, 109156249920, 108633391104, 108105480512, 107572518144, 107034504000,
  106491438080, 105943320384, 105390150912, 104831929664, 104268656640, 103700331840, 103126955264, 102548526912, 101965046784, 101376514880,
  100782931200, 100184295744, 99580608512, 98971869504, 98358078720, 97739236160, 97115341824, 96486395712, 95852397824, 95213348160,
  94569246720, 93920093504, 93265888512, 92606631744, 91942323200, 91272962880, 90598550784, 89919086912, 89234571264, 88545003840,
  87850384640, 87150713664, 86445990912, 85736216384, 85021390080, 84301512000, 83576582144, 82846600512, 82111567104, 81371481920,
  80626344960, 79876156224, 79120915712, 78360623424, 77595279360, 76824883520, 76049435904, 75268936512, 74483385344, 73692782400,
  72897127680, 72096421184, 71290662912, 70479852864, 69663991040, 68843077440, 68017112064, 67186094912, 66350025984, 65508905280,
  64662732800, 63811508544, 62955232512, 62093904704, 61227525120, 60356093760, 59479610624, 58598075712, 57711489024, 56819850560,
  55923160320, 55021418304, 54114624512, 53202778944, 52285881600, 51363932480, 50436931584, 49504878912, 48567774464, 47625618240,
  46678410240, 45726150464, 44768838912, 43806475584, 42839060480, 41866593600, 40889074944, 39906504512, 38918882304, 37926208320,
  36928482560, 35925705024, 34917875712, 33904994624, 32887061760, 31864077120, 30836040704, 29802952512, 28764812544, 27721620800,
  26673377280, 25620081984, 24561734912, 23498336064, 22429885440, 21356383040, 20277828864, 19194222912, 18105565184, 17011855680,
  15913094400, 14809281344, 13700416512, 12586499904, 11467531520, 10343511360, 9214439424, 8080315712, 6941140224, 5796912960,
  4647633920, 3493303104, 2333920512, 1169486144, 0]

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
[0, 167785907, 334852030, 501198392, 666825017, 831731932, 995919163, 1159386739, 1322134690, 1484163045,
  1645471837, 1806061098, 1965930861, 2125081161, 2283512034, 2441223515, 2598215641, 2754488450, 2910041980, 3064876269,
  3218991357, 3372387282, 3525064085, 3677021805, 3828260482, 3978780157, 4128580869, 4277662657, 4426025561, 4573669620,
  4720594872, 4866801355, 5012289106, 5157058162, 5301108557, 5444440326, 5587053502, 5728948116, 5870124198, 6010581776,
  6150320877, 6289341526, 6427643745, 6565227554, 6702092971, 6838240010, 6973668684, 7108379003, 7242370972, 7375644594,
  7508199867, 7640036787, 7771155345, 7901555528, 8031237317, 8160200690, 8288445620, 8415972073, 8542780011, 8668869388,
  8794240154, 8918892251, 9042825614, 9166040171, 9288535841, 9410312537, 9531370161, 9651708608, 9771327761, 9890227494,
  10008407670, 10125868140, 10242608742, 10358629302, 10473929631, 10588509526, 10702368766, 10815507112, 10927924344, 11039620261,
  11150594678, 11260847426, 11370378353, 11479187322, 11587274217, 11694638933, 11801281379, 11907201479, 12012399171, 12116874406,
  12220627149, 12323657378, 12425965083, 12527550265, 12628412939, 12728553130, 12827970873, 12926666215, 13024639214, 13121889935,
  13218418454, 13314224856, 13409309235, 13503671694, 13597312342, 13690231296, 13782428681, 13873904629, 13964659278, 14054692773,
  14144005265, 14232596909, 14320467866, 14407618302, 14494048387, 14579758296, 14664748206, 14749018299, 14832568764, 14915399804,
  14997511621, 15078904421, 15159578409, 15239533791, 15318770773, 15397289561, 15475090361, 15552173382, 15628538832, 15704186917,
  15779117840, 15853331802, 15926829001, 15999609632, 16071673885, 16143021949, 16213654006, 16283570234, 16352770807, 16421255893,
  16489025654, 16556080246, 16622419819, 16688044519, 16752954486, 16817149850, 16880630734, 16943397251, 17005449505, 17066787592,
  17127411596, 17187321592, 17246517643, 17304999800, 17362768103, 17419822580, 17476163245, 17531790099, 17586703130, 17640902313,
  17694387604, 17747158946, 17799216264, 17850559467, 17901188447, 17951103075, 18000303207, 18048788676, 18096559296, 18143614860,
  18189955139, 18235579882, 18280488813, 18324681632, 18368158013, 18410917604, 18452960025, 18494284869, 18534891697, 18574780042,
  18613949403, 18652399246, 18690129002, 18727138065, 18763425791, 18798991494, 18833834448, 18867953881, 18901348977, 18934018870,
  18965962643, 18997179325, 19027667888, 19057427242, 19086456234, 19114753642, 19142318169, 19169148441, 19195242999, 19220600291,
  19245218666, 19269096363, 19292231501, 19314622063, 19336265879, 19357160605, 19377303687, 19396697247, 19415343453, 19433244353,
  19450401834, 19466817828, 19482494231, 19497433622, 19511637219, 19525106849, 19537844301, 19549851327, 19561129642, 19571680923,
  19581506811, 19590608908, 19598988734, 19606647816, 19613587645, 19619809673, 19625315315, 19630105948, 19634182863, 19637547361,
  19640200704, 19642144116, 19643378783, 19643905802, 19643726281, 19642841290, 19641251858, 19638958975, 19635963592, 19632266619,
  19627868927, 19622771292, 19616974504, 19610479312, 19603286423, 19595396503, 19586810176, 19577528699, 19567553844, 19556885977,
  19545525533, 19533472789, 19520727976, 19507291400, 19493163202, 19478343478, 19462833007, 19446631785, 19429739760, 19412156832,
  19393882853, 19374917625, 19355260900, 19334912512, 19313872110, 19292139290, 19269713596, 19246594657, 19222781906, 19198274721,
  19173072568, 19147174708, 19120580788, 19093290097, 19065301711, 19036614644, 19007227847, 18977140206, 18946350701, 18914858081,
  18882661027, 18849758148, 18816147980, 18781829159, 18746800067, 18711059010, 18674604211, 18637434075, 18599546796, 18560940077,
  18521611952, 18481560266, 18440782595, 18399276732, 18357040025, 18314070116, 18270364090, 18225919220, 18180732578, 18134801097,
  18088121612, 18040690797, 17992505154, 17943561066, 17893854764, 17843382318, 17792139647, 17740122451, 17687326434, 17633746906,
  17579378969, 17524217504, 17468257157, 17411492322, 17353917128, 17295525416, 17236310725, 17176266263, 17115384972, 17053659295,
  16991081259, 16927642436, 16863333897, 16798146161, 16732069140, 16665092065, 16597203439, 16528390844, 16458640874, 16387938978,
  16316269259, 16243614232, 16169954454, 16095268082, 16019530206, 15942711128, 15865416402, 15787653950, 15709410393, 15630666746,
  15551430952, 15471700129, 15391564973, 15310851183, 15229639045, 15147925548, 15065707638, 14982982221, 14899746158, 14815996268,
  14731729324, 14646936152, 14561619338, 14475775515, 14389401265, 14302493122, 14215047565, 14127054833, 14038517498, 13949431878,
  13859794248, 13769600800, 13678841212, 13587518043, 13495627329, 13403165014, 13310126990, 13216509082, 13122307047, 13027516568,
  12932126331, 12836138809, 12739549465, 12642353679, 12544546751, 12446123900, 12347168032, 12247747525, 12147681040, 12046978190,
  11945618696, 11843597058, 11740923063, 11637575623, 11533548944, 11428932144, 11323624029, 11217618419, 11110909038, 11003489449,
  10895353096, 10786493301, 10676920362, 10566610117, 10455555444, 10343749027, 10231201420, 10117886944, 10003797809, 9888944722,
  9773300746, 9656915074, 9539740847, 9421749810, 9302932957, 9183281010, 9062784473, 8941454456, 8819260047, 8696190966,
  8572236671, 8447386283, 8321651113, 8194997146, 8067412527, 7938885067, 7809436508, 7679037700, 7547623260, 7415233736,
  7281842656, 7147412904, 7011970341, 6875454806, 6737901723, 6599236696, 6459480927, 6318605624, 6176589964, 6033418038,
  5889065572, 5743507089, 5596723691, 5448691744, 5299386749, 5148784980, 4996854128, 4843590155, 4688937731, 4532865028,
  4375338486, 4216322372, 4055778491, 3893667064, 3729944535, 3564565479, 3397480557, 3228648323, 3057996913, 2885464528,
  2710984141, 2534482229, 2355878103, 2175083337, 1991999371, 1806520643, 1618516059, 1427844655, 1234344327, 1037825491,
  838065625, 634793069, 427676044, 216294085, 0]

private def eVec130 : List Nat :=
[0, 10366502, 20689857, 30969735, 41205811, 51397760, 61545265, 71648011, 81705685, 91717979,
  101684589, 111605213, 121479555, 131307319, 141088216, 150821958, 160508262, 170146848, 179737440, 189279764,
  198773551, 208218536, 217614455, 226961049, 236258063, 245505244, 254702344, 263849117, 272945320, 281990716,
  290985069, 299928147, 308819721, 317659565, 326447459, 335183183, 343866522, 352497263, 361075199, 369600122,
  378071831, 386490127, 394854813, 403165698, 411422590, 419625304, 427773657, 435867468, 443906561, 451890761,
  459819897, 467693802, 475512311, 483275262, 490982497, 498633860, 506229198, 513768362, 521251204, 528677582,
  536047354, 543360382, 550616531, 557815670, 564957668, 572042400, 579069741, 586039571, 592951771, 599806227,
  606602826, 613341459, 620022017, 626644398, 633208499, 639714221, 646161468, 652550146, 658880167, 665151447,
  671363906, 677517471, 683612070, 689647640, 695624118, 701541450, 707399582, 713198467, 718938062, 724618328,
  730239228, 735800733, 741302814, 746745449, 752128619, 757452308, 762716503, 767921198, 773066387, 778152071,
  783178251, 788144933, 793052129, 797899849, 802688111, 807416935, 812086342, 816696360, 821247016, 825738344,
  830170379, 834543158, 838856722, 843111117, 847306387, 851442583, 855519758, 859537965, 863497264, 867397713,
  871239376, 875022317, 878746606, 882412312, 886019507, 889568267, 893058668, 896490791, 899864716, 903180529,
  906438315, 909638161, 912780160, 915864402, 918890983, 921859998, 924771545, 927625726, 930422641, 933162394,
  935845092, 938470842, 941039752, 943551933, 946007498, 948406561, 950749238, 953035645, 955265902, 957440128,
  959558446, 961620978, 963627850, 965579186, 967475116, 969315766, 971101267, 972831750, 974507349, 976128195,
  977694425, 979206174, 980663579, 982066780, 983415914, 984711123, 985952548, 987140332, 988274617, 989355549,
  990383273, 991357935, 992279682, 993148663, 993965026, 994728922, 995440500, 996099912, 996707310, 997262848,
  997766678, 998218955, 998619834, 998969471, 999268022, 999515644, 999712494, 999858731, 999954513, 1000000000,
  999995351, 999940727, 999836288, 999682196, 999478612, 999225699, 998923620, 998572537, 998172614, 997724014,
  997226903, 996681444, 996087803, 995446144, 994756633, 994019437, 993234720, 992402849, 991524187, 990599093,
  989627925, 988611036, 987548779, 986441503, 985289553, 984093275, 982853007, 981569090, 980241858, 978871645,
  977458782, 976003596, 974506414, 972967557, 971387348, 969766103, 968104139, 966401768, 964659302, 962877049,
  961055315, 959194404, 957294617, 955356253, 953379609, 951364979, 949312656, 947222930, 945096087, 942932415,
  940732195, 938495710, 936223237, 933915055, 931571437, 929192657, 926778984, 924330687, 921848033, 919331286,
  916780707, 914196558, 911579096, 908928578, 906245258, 903529389, 900781220, 898001000, 895188976, 892345392,
  889470491, 886564515, 883627701, 880660288, 877662511, 874634602, 871576795, 868489319, 865372401, 862226270,
  859051149, 855847261, 852614828, 849354070, 846065203, 842748445, 839404010, 836032111, 832632959, 829206763,
  825753732, 822274073, 818767989, 815235685, 811677361, 808093219, 804483457, 800848271, 797187858, 793502411,
  789792123, 786057185, 782297787, 778514117, 774706361, 770874705, 767019333, 763140427, 759238168, 755312736,
  751364309, 747393064, 743399176, 739382820, 735344168, 731283393, 727200663, 723096149, 718970017, 714822433,
  710653564, 706463573, 702252621, 698020871, 693768482, 689495614, 685202423, 680889065, 676555697, 672202472,
  667829543, 663437061, 659025177, 654594039, 650143797, 645674597, 641186585, 636679905, 632154701, 627611117,
  623049292, 618469367, 613871482, 609255775, 604622383, 599971442, 595320501, 590669560, 586018619, 581367678,
  576716737, 572065796, 567414855, 562763914, 558112973, 553462032, 548811091, 544160150, 539509209, 534858268,
  530207327, 525556386, 520905445, 516254504, 511603563, 506952622, 502301681, 497650740, 492999799, 488348858,
  483697917, 479046976, 474396035, 469745094, 465094153, 460443212, 455792271, 451141330, 446490389, 441839448,
  437188507, 432537566, 427886625, 423235684, 418584743, 413933802, 409282861, 404631920, 399980979, 395330038,
  390679097, 386028156, 381377215, 376726274, 372075333, 367424392, 362773451, 358122510, 353471569, 348820628,
  344169687, 339518746, 334867805, 330216864, 325565923, 320914982, 316264041, 311613100, 306962159, 302311218,
  297660277, 293009336, 288358395, 283707454, 279056513, 274405572, 269754631, 265103690, 260452749, 255801808,
  251150867, 246499926, 241848984, 237198042, 232547100, 227896158, 223245216, 218594274, 213943332, 209292390,
  204641448, 199990506, 195339564, 190688622, 186037680, 181386738, 176735796, 172084854, 167433912, 162782970,
  158132028, 153481086, 148830144, 144179202, 139528260, 134877318, 130226376, 125575434, 120924492, 116273550,
  111622608, 106971666, 102320724, 97669782, 93018840, 88367898, 83716956, 79066014, 74415072, 69764130,
  65113188, 60462246, 55811304, 51160362, 46509420, 41858478, 37207536, 32556594, 27905652, 23254710,
  18603768, 13952826, 9301884, 4650942, 0]

private def u130 : List Nat :=
[0, 167785908, 334852031, 501198393, 666825018, 831731933, 995919164, 1159386740, 1322134691, 1484163046,
  1645471839, 1806061100, 1965930863, 2125081163, 2283512036, 2441223517, 2598215643, 2754488452, 2910041982, 3064876271,
  3218991359, 3372387285, 3525064088, 3677021808, 3828260485, 3978780160, 4128580872, 4277662660, 4426025564, 4573669623,
  4720594875, 4866801358, 5012289110, 5157058166, 5301108561, 5444440330, 5587053506, 5728948120, 5870124202, 6010581780,
  6150320881, 6289341530, 6427643749, 6565227559, 6702092976, 6838240015, 6973668689, 7108379008, 7242370977, 7375644599,
  7508199872, 7640036792, 7771155350, 7901555533, 8031237322, 8160200695, 8288445626, 8415972079, 8542780017, 8668869394,
  8794240160, 8918892257, 9042825620, 9166040177, 9288535847, 9410312543, 9531370167, 9651708614, 9771327767, 9890227500,
  10008407677, 10125868147, 10242608749, 10358629309, 10473929638, 10588509533, 10702368773, 10815507119, 10927924351, 11039620268,
  11150594685, 11260847433, 11370378360, 11479187329, 11587274224, 11694638941, 11801281387, 11907201487, 12012399179, 12116874414,
  12220627157, 12323657386, 12425965091, 12527550273, 12628412947, 12728553138, 12827970881, 12926666223, 13024639222, 13121889943,
  13218418462, 13314224864, 13409309243, 13503671702, 13597312351, 13690231305, 13782428690, 13873904638, 13964659287, 14054692782,
  14144005274, 14232596918, 14320467875, 14407618311, 14494048396, 14579758305, 14664748215, 14749018308, 14832568773, 14915399813,
  14997511630, 15078904430, 15159578418, 15239533800, 15318770782, 15397289570, 15475090370, 15552173391, 15628538841, 15704186927,
  15779117850, 15853331812, 15926829011, 15999609642, 16071673895, 16143021959, 16213654016, 16283570244, 16352770817, 16421255903,
  16489025664, 16556080256, 16622419829, 16688044529, 16752954496, 16817149860, 16880630744, 16943397261, 17005449515, 17066787602,
  17127411606, 17187321602, 17246517653, 17304999810, 17362768113, 17419822590, 17476163255, 17531790109, 17586703140, 17640902323,
  17694387614, 17747158956, 17799216274, 17850559477, 17901188457, 17951103085, 18000303217, 18048788686, 18096559306, 18143614870,
  18189955149, 18235579892, 18280488823, 18324681642, 18368158023, 18410917614, 18452960035, 18494284879, 18534891707, 18574780052,
  18613949413, 18652399256, 18690129012, 18727138075, 18763425801, 18798991504, 18833834458, 18867953891, 18901348987, 18934018880,
  18965962653, 18997179335, 19027667898, 19057427252, 19086456244, 19114753652, 19142318179, 19169148451, 19195243009, 19220600301,
  19245218676, 19269096373, 19292231511, 19314622073, 19336265889, 19357160615, 19377303697, 19396697257, 19415343463, 19433244363,
  19450401844, 19466817838, 19482494241, 19497433632, 19511637229, 19525106859, 19537844311, 19549851337, 19561129652, 19571680933,
  19581506821, 19590608918, 19598988744, 19606647826, 19613587655, 19619809683, 19625315325, 19630105958, 19634182873, 19637547371,
  19640200714, 19642144126, 19643378793, 19643905812, 19643726291, 19642841300, 19641251868, 19638958985, 19635963602, 19632266629,
  19627868937, 19622771302, 19616974514, 19610479322, 19603286433, 19595396513, 19586810186, 19577528709, 19567553854, 19556885987,
  19545525543, 19533472799, 19520727986, 19507291410, 19493163212, 19478343488, 19462833017, 19446631794, 19429739769, 19412156841,
  19393882862, 19374917634, 19355260909, 19334912521, 19313872119, 19292139299, 19269713605, 19246594666, 19222781915, 19198274730,
  19173072577, 19147174717, 19120580797, 19093290106, 19065301720, 19036614653, 19007227856, 18977140215, 18946350710, 18914858090,
  18882661036, 18849758157, 18816147989, 18781829168, 18746800076, 18711059019, 18674604220, 18637434084, 18599546804, 18560940085,
  18521611960, 18481560274, 18440782603, 18399276740, 18357040033, 18314070124, 18270364098, 18225919228, 18180732586, 18134801105,
  18088121620, 18040690805, 17992505162, 17943561074, 17893854772, 17843382326, 17792139655, 17740122459, 17687326442, 17633746914,
  17579378977, 17524217512, 17468257165, 17411492329, 17353917135, 17295525423, 17236310732, 17176266270, 17115384979, 17053659302,
  16991081266, 16927642443, 16863333904, 16798146168, 16732069147, 16665092072, 16597203446, 16528390851, 16458640881, 16387938985,
  16316269266, 16243614239, 16169954461, 16095268089, 16019530213, 15942711134, 15865416408, 15787653956, 15709410399, 15630666752,
  15551430958, 15471700135, 15391564979, 15310851189, 15229639051, 15147925554, 15065707644, 14982982227, 14899746164, 14815996274,
  14731729330, 14646936158, 14561619344, 14475775521, 14389401271, 14302493128, 14215047571, 14127054838, 14038517503, 13949431883,
  13859794253, 13769600805, 13678841217, 13587518048, 13495627334, 13403165019, 13310126995, 13216509087, 13122307052, 13027516573,
  12932126336, 12836138814, 12739549470, 12642353684, 12544546756, 12446123905, 12347168037, 12247747530, 12147681044, 12046978194,
  11945618700, 11843597062, 11740923067, 11637575627, 11533548948, 11428932148, 11323624033, 11217618423, 11110909042, 11003489453,
  10895353100, 10786493305, 10676920366, 10566610121, 10455555448, 10343749031, 10231201424, 10117886948, 10003797813, 9888944726,
  9773300749, 9656915077, 9539740850, 9421749813, 9302932960, 9183281013, 9062784476, 8941454459, 8819260050, 8696190969,
  8572236674, 8447386286, 8321651116, 8194997149, 8067412530, 7938885070, 7809436511, 7679037703, 7547623263, 7415233739,
  7281842659, 7147412906, 7011970343, 6875454808, 6737901725, 6599236698, 6459480929, 6318605626, 6176589966, 6033418040,
  5889065574, 5743507091, 5596723693, 5448691746, 5299386751, 5148784982, 4996854130, 4843590157, 4688937733, 4532865030,
  4375338488, 4216322374, 4055778493, 3893667065, 3729944536, 3564565480, 3397480558, 3228648324, 3057996914, 2885464529,
  2710984142, 2534482230, 2355878104, 2175083338, 1991999372, 1806520644, 1618516060, 1427844656, 1234344328, 1037825492,
  838065626, 634793070, 427676045, 216294086, 0]

private def c172_m0 : List Nat :=
[0, 138784064, 276975899, 414575620, 551583342, 687999183, 823823261, 959055696, 1093696609, 1227746122,
  1361204357, 1494071438, 1626347489, 1758032635, 1889127000, 2019630709, 2149543888, 2278866661, 2407599153, 2535741488,
  2663293790, 2790256183, 2916628789, 3042411729, 3167605125, 3292209096, 3416223761, 3539649237, 3662485639, 3784733081,
  3906391675, 4027461532, 4147942759, 4267835462, 4387139747, 4505855724, 4623983499, 4741523176, 4858474854, 4974838629,
  5090614595, 5205802839, 5320403447, 5434416502, 5547842083, 5660680265, 5772931117, 5884594704, 5995671085, 6106160315,
  6216062442, 6325377511, 6434105559, 6542246618, 6649800713, 6756767865, 6863148087, 6968941386, 7074147761, 7178767208,
  7282799714, 7386245259, 7489103816, 7591375350, 7693059816, 7794157162, 7894667328, 7994590244, 8093925831, 8192674001,
  8290834656, 8388407689, 8485392981, 8581790404, 8677599819, 8772821077, 8867454016, 8961498463, 9054954232, 9147821126,
  9240098934, 9331787432, 9422886383, 9513395535, 9603314623, 9692643365, 9781381466, 9869528614, 9957084481, 10044048721,
  10130420972, 10216200854, 10301387967, 10385981892, 10469982191, 10553388405, 10636200054, 10718416636, 10800037625, 10881062471,
  10961490598, 11041321406, 11120554265, 11199188519, 11277223480, 11354658430, 11431492618, 11507725258, 11583355528, 11658382567,
  11732805474, 11806623304, 11879835066, 11952439719, 12024436171, 12095823272, 12166599809, 12236764503, 12306316000, 12375252863,
  12443573563, 12511276463, 12578359799, 12644824938, 12710673230, 12775906006, 12840524580, 12904530607, 12967925889, 13030711669,
  13092889173, 13154459585, 13215424095, 13275783875, 13335540080, 13394693848, 13453246272, 13511198455, 13568551480, 13625306413,
  13681464302, 13737026152, 13791992923, 13846365609, 13900145242, 13953332726, 14005928921, 14057934778, 14109351203, 14160179111,
  14210419537, 14260073303, 14309141184, 14357623966, 14405522472, 14452837451, 14499569633, 14545719729, 14591288431, 14636276413,
  14680684361, 14724512940, 14767762767, 14810434441, 14852528571, 14894045747, 14934986603, 14975351690, 15015141447, 15054356355,
  15092996876, 15131063996, 15168557683, 15205478372, 15241826477, 15277602392, 15312806492, 15347439129, 15381500637, 15414991328,
  15447911459, 15480261300, 15512041101, 15543251090, 15573891474, 15603962437, 15633464107, 15662396624, 15690760108, 15718554655,
  15745780339, 15772437174, 15798525187, 15824044384, 15848994746, 15873376230, 15897188770, 15920432275, 15943106630, 15965211654,
  15986747182, 16007713023, 16028108961, 16047934753, 16067190130, 16085875307, 16103990895, 16121536447, 16138511574, 16154915773,
  16170748509, 16186009310, 16200697582, 16214812702, 16228354568, 16241322490, 16253715747, 16265533585, 16276775218, 16287439824,
  16297526549, 16307034603, 16315963061, 16324310960, 16332077302, 16339261155, 16345861443, 16351877052, 16357306935, 16362149896,
  16366405031, 16370071169, 16373146982, 16375631096, 16377522092, 16378818504, 16379518939, 16379621831, 16379125565, 16378028473,
  16376328834, 16374025003, 16371115145, 16367597369, 16363469722, 16358730389, 16353377397, 16347408403, 16340821315, 16333613897,
  16325783712, 16317328486, 16308245608, 16298532690, 16288186923, 16277205639, 16265586018, 16253325134, 16240419985, 16226867447,
  16212664265, 16197807092, 16182292463, 16166116792, 16149276374, 16131767338, 16113585812, 16094727624, 16075188441, 16054963759,
  16034048894, 16012438965, 15990128888, 15967113355, 15943386824, 15918943497, 15893777369, 15867882052, 15841250833, 15813876649,
  15785752048, 15756869152, 15727219612, 15696794554, 15665584538, 15633579415, 15600768272, 15567139312, 15532679699, 15497375369,
  15461210747, 15424168401, 15386228513, 15347367243, 15308121608, 15268489903, 15228470397, 15188061350, 15147322601, 15106281396,
  15064843314, 15023006552, 14980765021, 14938121146, 14895073068, 14851618907, 14807756762, 14763480326, 14718792050, 14673689973,
  14628172114, 14582236471, 14535876498, 14489085566, 14441870717, 14394239078, 14346170038, 14297656738, 14248715725, 14199340108,
  14149532426, 14099314369, 14048650161, 13997532657, 13945964350, 13893952667, 13841485403, 13788560129, 13735174375, 13681325664,
  13627011476, 13572234366, 13516991785, 13461275979, 13405084292, 13348419311, 13291278349, 13233669325, 13175578858, 13116987960,
  13057904571, 12998325806, 12938342359, 12877779926, 12816718790, 12755155937, 12693088310, 12630512811, 12567426300, 12503825591,
  12439707454, 12375062712, 12309893948, 12244197791, 12177970820, 12111209565, 12043910502, 11976063866, 11907672225, 11838731894,
  11769239144, 11699190162, 11628574623, 11557395082, 11485647570, 11413328028, 11340432343, 11266956335, 11192895756, 11118246286,
  11042996606, 10967149184, 10890699477, 10813642861, 10735974631, 10657690000, 10578871870, 10499588612, 10419658883, 10339092289,
  10257868546, 10175982147, 10093442873, 10010229630, 9926336618, 9841852947, 9756677417, 9670803842, 9584225937, 9496937258,
  9408931242, 9320201204, 9230757433, 9140575759, 9049649052, 8957969987, 8865549110, 8772360731, 8678397051, 8583668769,
  8488148937, 8391886737, 8294835300, 8196966359, 8098270898, 7998739627, 7898363037, 7797152226, 7695076270, 7592124874,
  7488287483, 7383553203, 7277933330, 7171393834, 7063922843, 6955508152, 6846171485, 6735883673, 6624579315, 6512298939,
  6399016051, 6284693516, 6169357169, 6052946827, 5935497889, 5816935933, 5697282133, 5576507668, 5454591685, 5331518242,
  5207263031, 5081800538, 4955111829, 4827173228, 4697960192, 4567448950, 4435607143, 4302430681, 4167864176, 4031875738,
  3894431743, 3755496385, 3615031392, 3472996899, 3329349258, 3184042941, 3037028496, 2888264351, 2737678502, 2585208993,
  2430788616, 2274343645, 2115793154, 1955048442, 1792010623, 1626573745, 1458606236, 1287966535, 1114491771, 937991336,
  758241276, 574967782, 387835495, 196416786, 0]

private def c172_out : List Nat :=
[0, 138781643, 276971071, 414568398, 551573740, 687987214, 823808939, 959039035, 1093677623, 1227724825,
  1361180764, 1494045563, 1626319346, 1758002237, 1889094362, 2019595845, 2149506811, 2278827386, 2407557694, 2535697859,
  2663248006, 2790208258, 2916578737, 3042359565, 3167550863, 3292152751, 3416165347, 3539588768, 3662423130, 3784668547,
  3906325130, 4027392990, 4147872235, 4267762971, 4387065304, 4505779343, 4623905195, 4741442963, 4858392747, 4974754643,
  5090528744, 5205715139, 5320313912, 5434325147, 5547748923, 5660585314, 5772834390, 5884496216, 5995570851, 6106058349,
  6215958759, 6325272126, 6433998487, 6542137873, 6649690311, 6756655820, 6863034414, 6968826099, 7074030876, 7178648739,
  7282679676, 7386123668, 7488980687, 7591250697, 7692933654, 7794029506, 7894538193, 7994459645, 8093793783, 8192540518,
  8290699753, 8388271381, 8485255283, 8581651330, 8677459384, 8772679296, 8867310904, 8961354035, 9054808503, 9147674110,
  9239950646, 9331637887, 9422735596, 9513243521, 9603161396, 9692488941, 9781225859, 9869371839, 9956926552, 10043889654,
  10130260781, 10216039553, 10301225571, 10385818416, 10469817650, 10553222814, 10636033427, 10718248988, 10799868970, 10880892824,
  10961319974, 11041149819, 11120381730, 11199015050, 11277049091, 11354483136, 11431316433, 11507548197, 11583177606, 11658203798,
  11732625872, 11806442883, 11879653841, 11952257705, 12024253382, 12095639722, 12166415512, 12236579474, 12306130253, 12375066412,
  12443386422, 12511088647, 12578171322, 12644635814, 12710483473, 12775715630, 12840333599, 12904339034, 12967733738, 13030518954,
  13092695908, 13154265783, 13215229769, 13275589038, 13335344746, 13394498030, 13453049983, 13511001707, 13568354286, 13625108786,
  13681266256, 13736827699, 13791794075, 13846166379, 13899945642, 13953132769, 14005728620, 14057734145, 14109150250, 14159977850,
  14210217980, 14259871462, 14308939071, 14357421592, 14405319850, 14452634592, 14499366549, 14545516431, 14591084931, 14636072723,
  14680480491, 14724308902, 14767558572, 14810230100, 14852324095, 14893841148, 14934781891, 14975146877, 15014936543, 15054151371,
  15092791822, 15130858884, 15168352523, 15205273174, 15241621252, 15277397151, 15312601244, 15347233885, 15381295407, 15414786122,
  15447706287, 15480056173, 15511836029, 15543046083, 15573686541, 15603757588, 15633259352, 15662191973, 15690555570, 15718350240,
  15745576057, 15772233034, 15798321199, 15823840557, 15848791089, 15873172753, 15896985482, 15920229185, 15942903747, 15965008987,
  15986544740, 16007510815, 16027906995, 16047733038, 16066988676, 16085674122, 16103789988, 16121335826, 16138311248, 16154715750,
  16170548798, 16185809919, 16200498520, 16214613977, 16228156188, 16241124464, 16253518083, 16265336291, 16276578302, 16287243294,
  16297330413, 16306838869, 16315767737, 16324116054, 16331882822, 16339067108, 16345667837, 16351683895, 16357114235, 16361957660,
  16366213267, 16369879884, 16372956183, 16375440791, 16377332289, 16378629210, 16379330161, 16379433577, 16378937842, 16377841288,
  16376142194, 16373838915, 16370929616, 16367412406, 16363285332, 16358546579, 16353194174, 16347225774, 16340639286, 16333432475,
  16325602903, 16317148297, 16308066047, 16298353763, 16288008637, 16277028000, 16265409032, 16253148808, 16240244326, 16226692461,
  16212489958, 16197633470, 16182119533, 16165944560, 16149104846, 16131596520, 16113415710, 16094558244, 16075019789, 16054795842,
  16033881717, 16012272534, 15989963209, 15966948434, 15943222667, 15918780110, 15893614758, 15867720222, 15841089790, 15813716399,
  15785592596, 15756710504, 15727061774, 15696637531, 15665428336, 15633424039, 15600613727, 15566985604, 15532526833, 15497223350,
  15461059582, 15424018095, 15386079071, 15347218669, 15307973903, 15268343067, 15228324430, 15187916252, 15147178372, 15106138036,
  15064700823, 15022864930, 14980624268, 14937981262, 14894934053, 14851480761, 14807619485, 14763343918, 14718656511, 14673555303,
  14628038313, 14582103539, 14535744435, 14488954372, 14441740392, 14394109622, 14346041451, 14297529020, 14248588876, 14199214128,
  14149407315, 14099190126, 14048526786, 13997410151, 13945842713, 13893831899, 13841365504, 13788441098, 13735056213, 13681208371,
  13626895052, 13572118811, 13516877098, 13461162160, 13404971341, 13348307229, 13291167136, 13233558981, 13175469383, 13116879354,
  13057796834, 12998218938, 12938236360, 12877674796, 12816614529, 12755052544, 12692985786, 12630411156, 12567325513, 12503725672,
  12439608404, 12374964531, 12309796636, 12244101348, 12177875246, 12111114860, 12043816666, 11975970899, 11907580127, 11838640665,
  11769148784, 11699100671, 11628486001, 11557307329, 11485560686, 11413242013, 11340347197, 11266872058, 11192812348, 11118163747,
  11042914936, 10967068383, 10890619545, 10813563798, 10735896437, 10657612675, 10578795413, 10499513024, 10419584164, 10339018439,
  10257795564, 10175910034, 10093371629, 10010159255, 9926267111, 9841784309, 9756609648, 9670736941, 9584159905, 9496872095,
  9408866948, 9320137779, 9230694877, 9140514072, 9049588234, 8957910038, 8865490029, 8772302519, 8678339708, 8583612295,
  8488093332, 8391832001, 8294781433, 8196913361, 8098218769, 7998688367, 7898312646, 7797102704, 7695027617, 7592077090,
  7488240568, 7383507157, 7277888153, 7171349526, 7063879404, 6955465581, 6846129782, 6735842839, 6624539349, 6512259842,
  6398977823, 6284656156, 6169320678, 6052911205, 5935463136, 5816902049, 5697249118, 5576475522, 5454560408, 5331487834,
  5207233492, 5081771868, 4955084028, 4827146296, 4697934129, 4567423756, 4435582818, 4302407224, 4167841588, 4031854019,
  3894410893, 3755476404, 3615012280, 3472978655, 3329331883, 3184026434, 3037012858, 2888249582, 2737664602, 2585195962,
  2430776454, 2274332352, 2115782730, 1955038887, 1792001937, 1626565928, 1458599288, 1287960455, 1114486560, 937986993,
  758237802, 574965177, 387833758, 196415917, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 464 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 334 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 86769786 87442420 1000000 tailC_130_1024 334 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 204946021473 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    204946021473 * 672634 ^ 60 ≤ 10 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 10 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 464, (runPrimalTours 464 130 1024 60 (gsInitList180 464)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 464) (b := 130) (epsP := 1024) (s_sub_b := 334) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 86769786) (bp := 87442420) (p := 672634) (q := 1000000)
    (D := 1000000000) (A := 204946021473) (B := 10) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 464 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 292) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 464 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 292) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 464 172 44000 25 u130 = c172_out := by
  have ha0 : runPrimalTours 464 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 464 172 44000 25 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 464 172 44000 t u130) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 464 172 44000 14 11 u130).trans
        ((congrArg (runPrimalTours 464 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 464 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 464 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 138781642 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 464 W14_D_FIN W14_EPS_172 (runCone 464 w14OuterCone c172_out) = 138781642 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 138781642 D24 (625531 * 625531) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 464 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 464 464 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 464 464 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 464, (gsSchedUQ24_180 464 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 464 w14OuterStages = (runPrimalTours 464 172 W14_EPS_172 25 (runPrimalTours 464 130 W14_EPS_PRE 60 (gsInitList180 464))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 464 w14OuterStages = (runPrimalTours 464 172 44000 25 (runPrimalTours 464 130 1024 60 (gsInitList180 464))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 464 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 464) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 464) (le_refl 464)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 464) (le_refl 464)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 138781642 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 464 W14_D_FIN W14_EPS_172
            (runCone 464 w14OuterCone (gsSchedUQ24_180 464 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 464 W14_D_FIN W14_EPS_172 (runCone 464 w14OuterCone c172_out) := hmono_n
      _ = 138781642 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((138781642 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((625531 * 625531 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
