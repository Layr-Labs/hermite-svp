import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 388` Hermite Multiplier (`gamma = 32584239 / 1000000 = 32.584239`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `116897024` (`gamma_exact = 32.583395 <= 32.584239`).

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
def W14_GAMMA_NUM : Nat := 32584239
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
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
[0, 977518656, 1949985536, 2917400640, 3879763968, 4837075520, 5789335296, 6736543296, 7678699520, 8615803968,
  9547856640, 10474857536, 11396806656, 12313704000, 13225549568, 14132343360, 15034085376, 15930775616, 16822414080, 17709000768,
  18590535680, 19467018816, 20338450176, 21204829760, 22066157568, 22922433600, 23773657856, 24619830336, 25460951040, 26297019968,
  27128037120, 27954002496, 28774916096, 29590777920, 30401587968, 31207346240, 32008052736, 32803707456, 33594310400, 34379861568,
  35160360960, 35935808576, 36706204416, 37471548480, 38231840768, 38987081280, 39737270016, 40482406976, 41222492160, 41957525568,
  42687507200, 43412437056, 44132315136, 44847141440, 45556915968, 46261638720, 46961309696, 47655928896, 48345496320, 49030011968,
  49709475840, 50383887936, 51053248256, 51717556800, 52376813568, 53031018560, 53680171776, 54324273216, 54963322880, 55597320768,
  56226266880, 56850161216, 57469003776, 58082794560, 58691533568, 59295220800, 59893856256, 60487439936, 61075971840, 61659451968,
  62237880320, 62811256896, 63379581696, 63942854720, 64501075968, 65054245440, 65602363136, 66145429056, 66683443200, 67216405568,
  67744316160, 68267174976, 68784982016, 69297737280, 69805440768, 70308092480, 70805692416, 71298240576, 71785736960, 72268181568,
  72745574400, 73217915456, 73685204736, 74147442240, 74604627968, 75056761920, 75503844096, 75945874496, 76382853120, 76814779968,
  77241655040, 77663478336, 78080249856, 78491969600, 78898637568, 79300253760, 79696818176, 80088330816, 80474791680, 80856200768,
  81232558080, 81603863616, 81970117376, 82331319360, 82687469568, 83038568000, 83384614656, 83725609536, 84061552640, 84392443968,
  84718283520, 85039071296, 85354807296, 85665491520, 85971123968, 86271704640, 86567233536, 86857710656, 87143136000, 87423509568,
  87698831360, 87969101376, 88234319616, 88494486080, 88749600768, 88999663680, 89244674816, 89484634176, 89719541760, 89949397568,
  90174201600, 90393953856, 90608654336, 90818303040, 91022899968, 91222445120, 91416938496, 91606380096, 91790769920, 91970107968,
  92144394240, 92313628736, 92477811456, 92636942400, 92791021568, 92940048960, 93084024576, 93222948416, 93356820480, 93485640768,
  93609409280, 93728126016, 93841790976, 93950404160, 94053965568, 94152475200, 94245933056, 94334339136, 94417693440, 94495995968,
  94569246720, 94637445696, 94700592896, 94758688320, 94811731968, 94859723840, 94902663936, 94940552256, 94973388800, 95001173568,
  95023906560, 95041587776, 95054217216, 95061794880, 95064320768, 95061794880, 95054217216, 95041587776, 95023906560, 95001173568,
  94973388800, 94940552256, 94902663936, 94859723840, 94811731968, 94758688320, 94700592896, 94637445696, 94569246720, 94495995968,
  94417693440, 94334339136, 94245933056, 94152475200, 94053965568, 93950404160, 93841790976, 93728126016, 93609409280, 93485640768,
  93356820480, 93222948416, 93084024576, 92940048960, 92791021568, 92636942400, 92477811456, 92313628736, 92144394240, 91970107968,
  91790769920, 91606380096, 91416938496, 91222445120, 91022899968, 90818303040, 90608654336, 90393953856, 90174201600, 89949397568,
  89719541760, 89484634176, 89244674816, 88999663680, 88749600768, 88494486080, 88234319616, 87969101376, 87698831360, 87423509568,
  87143136000, 86857710656, 86567233536, 86271704640, 85971123968, 85665491520, 85354807296, 85039071296, 84718283520, 84392443968,
  84061552640, 83725609536, 83384614656, 83038568000, 82687469568, 82331319360, 81970117376, 81603863616, 81232558080, 80856200768,
  80474791680, 80088330816, 79696818176, 79300253760, 78898637568, 78491969600, 78080249856, 77663478336, 77241655040, 76814779968,
  76382853120, 75945874496, 75503844096, 75056761920, 74604627968, 74147442240, 73685204736, 73217915456, 72745574400, 72268181568,
  71785736960, 71298240576, 70805692416, 70308092480, 69805440768, 69297737280, 68784982016, 68267174976, 67744316160, 67216405568,
  66683443200, 66145429056, 65602363136, 65054245440, 64501075968, 63942854720, 63379581696, 62811256896, 62237880320, 61659451968,
  61075971840, 60487439936, 59893856256, 59295220800, 58691533568, 58082794560, 57469003776, 56850161216, 56226266880, 55597320768,
  54963322880, 54324273216, 53680171776, 53031018560, 52376813568, 51717556800, 51053248256, 50383887936, 49709475840, 49030011968,
  48345496320, 47655928896, 46961309696, 46261638720, 45556915968, 44847141440, 44132315136, 43412437056, 42687507200, 41957525568,
  41222492160, 40482406976, 39737270016, 38987081280, 38231840768, 37471548480, 36706204416, 35935808576, 35160360960, 34379861568,
  33594310400, 32803707456, 32008052736, 31207346240, 30401587968, 29590777920, 28774916096, 27954002496, 27128037120, 26297019968,
  25460951040, 24619830336, 23773657856, 22922433600, 22066157568, 21204829760, 20338450176, 19467018816, 18590535680, 17709000768,
  16822414080, 15930775616, 15034085376, 14132343360, 13225549568, 12313704000, 11396806656, 10474857536, 9547856640, 8615803968,
  7678699520, 6736543296, 5789335296, 4837075520, 3879763968, 2917400640, 1949985536, 977518656, 0]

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
[0, 140721771, 280722428, 420001769, 558559610, 696395783, 833510134, 969902528, 1105572848, 1240520989,
  1374746860, 1508250385, 1641031501, 1773090161, 1904426329, 2035039982, 2164931111, 2294099718, 2422545817, 2550269432,
  2677270600, 2803549367, 2929105790, 3053939936, 3178051880, 3301441707, 3424109511, 3546055394, 3667279466, 3787781845,
  3907562655, 4026622028, 4144960102, 4262577022, 4379472938, 4495648007, 4611102389, 4725836250, 4839849760, 4953143093,
  5065716428, 5177569945, 5288703835, 5399118299, 5508813541, 5617789766, 5726047179, 5833585986, 5940406393, 6046508606,
  6151892831, 6256559277, 6360508151, 6463739660, 6566254008, 6668051395, 6769132019, 6869496074, 6969143752, 7068075240,
  7166290722, 7263790375, 7360574373, 7456642884, 7551996069, 7646634086, 7740557084, 7833765209, 7926258600, 8018037388,
  8109101696, 8199451637, 8289087316, 8378008827, 8466216256, 8553709677, 8640489153, 8726554735, 8811906463, 8896544365,
  8980468455, 9063678734, 9146175190, 9227957797, 9309026513, 9389381279, 9469022022, 9547948650, 9626161054, 9703659107,
  9780442663, 9856511557, 9931865602, 10006504591, 10080428295, 10153636462, 10226128817, 10297905060, 10368964865, 10439307881,
  10508933727, 10577841995, 10646032248, 10713504017, 10780256803, 10846290071, 10911603252, 10976195740, 11040066890, 11103216018,
  11165642396, 11227345254, 11288323774, 11348577091, 11408104289, 11466904396, 11524976384, 11582319163, 11638931580, 11694812412,
  11749960364, 11804374061, 11858052043, 11910992760, 11963194560, 12014655682, 12065374245, 12115348231, 12164575472, 12213053623,
  12260780129, 12307757114, 12353986745, 12399471070, 12444211975, 12488211393, 12531471221, 12573994037, 12615781059, 12656834114,
  12697154991, 12736745442, 12775607182, 12813741888, 12851151200, 12887836721, 12923799971, 12959042478, 12993565732, 13027371185,
  13060460252, 13092834310, 13124494650, 13155442572, 13185679340, 13215206177, 13244024269, 13272134713, 13299538617, 13326237050,
  13352231042, 13377521584, 13402109625, 13425996077, 13449181809, 13471667599, 13493454236, 13514542469, 13534933005, 13554626510,
  13573623607, 13591925554, 13609534124, 13626449681, 13642672662, 13658203342, 13673041954, 13687188803, 13700644030, 13713407730,
  13725480683, 13736862885, 13747554284, 13757554781, 13766864226, 13775482422, 13783409122, 13790644158, 13797187180, 13803037785,
  13808195516, 13812660001, 13816430675, 13819506915, 13821888186, 13823573751, 13824563256, 13824855989, 13824451027, 13823347385,
  13821544013, 13819039797, 13815833716, 13811924521, 13807310891, 13801991437, 13795964694, 13789229297, 13781783630, 13773625997,
  13764754623, 13755167912, 13744864057, 13733840763, 13722096063, 13709627801, 13696433554, 13682511116, 13667857834, 13652471349,
  13636348748, 13619487303, 13601884085, 13583536029, 13564439969, 13544592579, 13523990360, 13502629697, 13480506820, 13457617799,
  13433958552, 13409524781, 13384312189, 13358316086, 13331531574, 13303953534, 13275576612, 13246395201, 13216403432, 13185595145,
  13153963878, 13121502840, 13088204973, 13054062721, 13019068110, 12983212711, 12946487596, 12908883284, 12870389688, 12830996038,
  12790690837, 12749461667, 12707295122, 12664176651, 12620090357, 12575018754, 12528942401, 12481839454, 12433685002, 12384449349,
  12334738047, 12284559019, 12233898886, 12182738664, 12131086294, 12078938895, 12026387163, 11973256798, 11919628085, 11865498012,
  11810863527, 11755721535, 11700068897, 11643902432, 11587218913, 11530009165, 11472275776, 11414015378, 11355224553, 11295899834,
  11236037702, 11175628394, 11114674483, 11053172288, 10991118083, 10928508060, 10865331896, 10801592152, 10737284863, 10672405973,
  10606951374, 10540916891, 10474298280, 10407091226, 10339284414, 10270880317, 10201874397, 10132262035, 10062038532, 9991199105,
  9919826661, 9847989579, 9775506519, 9702387094, 9628611025, 9554172812, 9479082242, 9403318227, 9326874973, 9249841597,
  9172116907, 9093694722, 9014568766, 8934732602, 8854179673, 8772903303, 8690913789, 8608186969, 8524715720, 8440492727,
  8355528545, 8269797494, 8183291783, 8096022121, 8007961570, 7919159323, 7829568521, 7739160908, 7647927479, 7555858956,
  7462945843, 7369199250, 7274588266, 7179102610, 7082731740, 6985464777, 6887313031, 6788242489, 6688241295, 6587297260,
  6485432126, 6382616742, 6278785726, 6173979627, 6068171971, 5961325644, 5853466505, 5744534394, 5634564735, 5523483133,
  5411310789, 5298018911, 5183586676, 5067998175, 4951229134, 4833254075, 4714054102, 4593605580, 4471884009, 4348865665,
  4224518237, 4098837689, 3971768690, 3843279411, 3713336294, 3581903605, 3448943149, 3314415146, 3178276042, 3040480410,
  2900978913, 2759730103, 2616662118, 2471713158, 2324816195, 2175897708, 2024877007, 1871665666, 1716165124, 1558269821,
  1397848662, 1234760683, 1068843780, 899908368, 727731927, 552042795, 372509195, 188710660, 0]

private def eVec130 : List Nat :=
[0, 13415015, 26748717, 40000586, 53170114, 66256807, 79260183, 92179772, 105015117, 117765773,
  130431305, 143011291, 155505322, 167912997, 180233930, 192467743, 204614071, 216672558, 228642859, 240524642,
  252317582, 264021366, 275635691, 287160264, 298594800, 309939026, 321192677, 332355500, 343427247, 354407683,
  365296580, 376093720, 386798892, 397411896, 407932539, 418360637, 428696013, 438938502, 449087941, 459144181,
  469107077, 478976493, 488752301, 498434379, 508022614, 517516900, 526917138, 536223235, 545435107, 554552676,
  563575869, 572504623, 581338879, 590078585, 598723697, 607274176, 615729988, 624091107, 632357512, 640529189,
  648606128, 656588327, 664475789, 672268520, 679966535, 687569852, 695078497, 702492497, 709811889, 717036712,
  724167010, 731202832, 738144235, 744991275, 751744019, 758402533, 764966891, 771437171, 777813453, 784095825,
  790284377, 796379203, 802380401, 808288076, 814102332, 819823281, 825451036, 830985717, 836427445, 841776345,
  847032546, 852196181, 857267386, 862246300, 867133066, 871927829, 876630739, 881241949, 885761613, 890189890,
  894526941, 898772931, 902928026, 906992398, 910966218, 914849662, 918642909, 922346139, 925959534, 929483282,
  932917571, 936262590, 939518534, 942685597, 945763977, 948753874, 951655490, 954469029, 957194697, 959832703,
  962383256, 964846569, 967222857, 969512334, 971715220, 973831733, 975862094, 977806528, 979665258, 981438511,
  983126515, 984729925, 986249393, 987685564, 989039078, 990310572, 991500677, 992610018, 993639217, 994588890,
  995459650, 996252102, 996966850, 997604491, 998165618, 998650821, 999060682, 999395781, 999656695, 999843992,
  999958240, 1000000000, 999969830, 999868284, 999695910, 999453253, 999140854, 998759249, 998308971, 997790548,
  997204504, 996551359, 995831630, 995045828, 994194462, 993278036, 992297051, 991252003, 990143386, 988971687,
  987737393, 986440984, 985082939, 983663732, 982183833, 980643709, 979043823, 977384636, 975666603, 973890176,
  972055806, 970163937, 968215013, 966209471, 964147748, 962030275, 959857482, 957629795, 955347634, 953011420,
  950621567, 948178490, 945682596, 943134293, 940533984, 937882068, 935178943, 932425002, 929620637, 926766235,
  923862181, 920908857, 917906643, 914855913, 911757042, 908610400, 905416354, 902175268, 898887506, 895553425,
  892173382, 888747730, 885276821, 881761003, 878200620, 874596017, 870947532, 867255504, 863520267, 859742154,
  855921495, 852058616, 848153844, 844207499, 840219902, 836191370, 832122218, 828012758, 823863301, 819674154,
  815445622, 811178009, 806871615, 802526738, 798143675, 793722719, 789264161, 784768291, 780235396, 775665760,
  771059667, 766417397, 761739227, 757025435, 752276294, 747492076, 742673051, 737819486, 732931648, 728009800,
  723054204, 718065119, 713042802, 707987510, 702899496, 697779012, 692626307, 687441630, 682225226, 676977340,
  671729454, 666481568, 661233682, 655985796, 650737910, 645490024, 640242138, 634994252, 629746366, 624498480,
  619250594, 614002708, 608754822, 603506936, 598259050, 593011164, 587763278, 582515392, 577267506, 572019620,
  566771734, 561523848, 556275962, 551028076, 545780190, 540532304, 535284418, 530036532, 524788646, 519540760,
  514292874, 509044988, 503797102, 498549216, 493301330, 488053444, 482805558, 477557672, 472309786, 467061900,
  461814014, 456566128, 451318242, 446070356, 440822470, 435574584, 430326698, 425078812, 419830926, 414583040,
  409335154, 404087268, 398839382, 393591496, 388343610, 383095724, 377847838, 372599952, 367352066, 362104180,
  356856294, 351608408, 346360522, 341112636, 335864750, 330616864, 325368978, 320121092, 314873206, 309625320,
  304377434, 299129548, 293881662, 288633776, 283385890, 278138004, 272890118, 267642232, 262394346, 257146460,
  251898574, 246650688, 241402802, 236154915, 230907028, 225659141, 220411254, 215163367, 209915480, 204667593,
  199419706, 194171819, 188923932, 183676045, 178428158, 173180271, 167932384, 162684497, 157436610, 152188723,
  146940836, 141692949, 136445062, 131197175, 125949288, 120701401, 115453514, 110205627, 104957740, 99709853,
  94461966, 89214079, 83966192, 78718305, 73470418, 68222531, 62974644, 57726757, 52478870, 47230983,
  41983096, 36735209, 31487322, 26239435, 20991548, 15743661, 10495774, 5247887, 0]

private def u130 : List Nat :=
[0, 140721772, 280722429, 420001770, 558559611, 696395785, 833510136, 969902530, 1105572850, 1240520992,
  1374746863, 1508250388, 1641031504, 1773090164, 1904426333, 2035039986, 2164931115, 2294099722, 2422545821, 2550269437,
  2677270605, 2803549372, 2929105795, 3053939941, 3178051886, 3301441713, 3424109517, 3546055400, 3667279472, 3787781852,
  3907562662, 4026622035, 4144960109, 4262577029, 4379472945, 4495648015, 4611102397, 4725836258, 4839849768, 4953143101,
  5065716436, 5177569954, 5288703844, 5399118308, 5508813550, 5617789775, 5726047188, 5833585996, 5940406403, 6046508616,
  6151892841, 6256559287, 6360508161, 6463739671, 6566254019, 6668051406, 6769132030, 6869496085, 6969143763, 7068075251,
  7166290734, 7263790387, 7360574385, 7456642896, 7551996081, 7646634098, 7740557096, 7833765221, 7926258613, 8018037401,
  8109101709, 8199451650, 8289087329, 8378008840, 8466216269, 8553709690, 8640489167, 8726554749, 8811906477, 8896544379,
  8980468469, 9063678748, 9146175204, 9227957811, 9309026527, 9389381293, 9469022037, 9547948665, 9626161069, 9703659122,
  9780442678, 9856511572, 9931865617, 10006504606, 10080428310, 10153636477, 10226128832, 10297905075, 10368964881, 10439307897,
  10508933743, 10577842011, 10646032264, 10713504033, 10780256819, 10846290087, 10911603268, 10976195756, 11040066906, 11103216034,
  11165642412, 11227345270, 11288323790, 11348577108, 11408104306, 11466904413, 11524976401, 11582319180, 11638931597, 11694812429,
  11749960381, 11804374078, 11858052060, 11910992777, 11963194577, 12014655699, 12065374262, 12115348248, 12164575489, 12213053640,
  12260780146, 12307757131, 12353986762, 12399471087, 12444211992, 12488211410, 12531471238, 12573994054, 12615781076, 12656834131,
  12697155008, 12736745459, 12775607199, 12813741905, 12851151217, 12887836738, 12923799988, 12959042495, 12993565749, 13027371202,
  13060460269, 13092834327, 13124494667, 13155442589, 13185679357, 13215206194, 13244024286, 13272134730, 13299538634, 13326237067,
  13352231059, 13377521601, 13402109642, 13425996094, 13449181826, 13471667616, 13493454253, 13514542486, 13534933022, 13554626527,
  13573623624, 13591925571, 13609534141, 13626449698, 13642672679, 13658203359, 13673041971, 13687188820, 13700644047, 13713407747,
  13725480700, 13736862902, 13747554301, 13757554798, 13766864243, 13775482439, 13783409139, 13790644175, 13797187197, 13803037802,
  13808195533, 13812660018, 13816430692, 13819506932, 13821888202, 13823573767, 13824563272, 13824856005, 13824451043, 13823347401,
  13821544029, 13819039813, 13815833732, 13811924537, 13807310907, 13801991453, 13795964710, 13789229313, 13781783646, 13773626013,
  13764754639, 13755167928, 13744864073, 13733840778, 13722096078, 13709627816, 13696433569, 13682511131, 13667857849, 13652471364,
  13636348763, 13619487318, 13601884100, 13583536044, 13564439984, 13544592594, 13523990375, 13502629712, 13480506835, 13457617813,
  13433958566, 13409524795, 13384312203, 13358316100, 13331531588, 13303953548, 13275576626, 13246395215, 13216403446, 13185595159,
  13153963892, 13121502854, 13088204986, 13054062734, 13019068123, 12983212724, 12946487609, 12908883297, 12870389701, 12830996051,
  12790690850, 12749461680, 12707295135, 12664176664, 12620090369, 12575018766, 12528942413, 12481839466, 12433685014, 12384449361,
  12334738059, 12284559031, 12233898898, 12182738676, 12131086306, 12078938906, 12026387174, 11973256809, 11919628096, 11865498023,
  11810863538, 11755721546, 11700068908, 11643902443, 11587218924, 11530009176, 11472275786, 11414015388, 11355224563, 11295899844,
  11236037712, 11175628404, 11114674493, 11053172298, 10991118093, 10928508070, 10865331906, 10801592162, 10737284872, 10672405982,
  10606951383, 10540916900, 10474298289, 10407091235, 10339284423, 10270880326, 10201874406, 10132262044, 10062038541, 9991199113,
  9919826669, 9847989587, 9775506527, 9702387102, 9628611033, 9554172820, 9479082250, 9403318235, 9326874981, 9249841605,
  9172116914, 9093694729, 9014568773, 8934732609, 8854179680, 8772903310, 8690913796, 8608186976, 8524715727, 8440492734,
  8355528552, 8269797500, 8183291789, 8096022127, 8007961576, 7919159329, 7829568527, 7739160914, 7647927485, 7555858962,
  7462945849, 7369199256, 7274588271, 7179102615, 7082731745, 6985464782, 6887313036, 6788242494, 6688241300, 6587297265,
  6485432131, 6382616747, 6278785731, 6173979632, 6068171975, 5961325648, 5853466509, 5744534398, 5634564739, 5523483137,
  5411310793, 5298018915, 5183586680, 5067998179, 4951229138, 4833254078, 4714054105, 4593605583, 4471884012, 4348865668,
  4224518240, 4098837692, 3971768693, 3843279414, 3713336297, 3581903608, 3448943151, 3314415148, 3178276044, 3040480412,
  2900978915, 2759730105, 2616662120, 2471713160, 2324816197, 2175897710, 2024877009, 1871665667, 1716165125, 1558269822,
  1397848663, 1234760684, 1068843781, 899908369, 727731928, 552042796, 372509196, 188710661, 0]

private def c172_m0 : List Nat :=
[0, 116897051, 233205439, 348924966, 464055422, 578596583, 692548211, 805910055, 918681849, 1030863312,
  1142454149, 1253454047, 1363862678, 1473679697, 1582904742, 1691537431, 1799577366, 1907024128, 2013877278, 2120136358,
  2225800888, 2330870365, 2435344263, 2539222032, 2642503097, 2745186857, 2847272683, 2948759917, 3049647873, 3149935832,
  3249623043, 3348708721, 3447192043, 3545072148, 3642348135, 3739019059, 3835083929, 3930541705, 4025391294, 4119631546,
  4213261248, 4306279121, 4398683811, 4490473881, 4581647802, 4672203938, 4762140523, 4851458925, 4940160494, 5028246561,
  5115718440, 5202577784, 5288826397, 5374465522, 5459496384, 5543920167, 5627738061, 5710951238, 5793560854, 5875568045,
  5956973906, 6037779538, 6117986024, 6197594431, 6276605807, 6355021157, 6432841439, 6510067649, 6586700818, 6662741851,
  6738191607, 6813051037, 6887321047, 6961002551, 7034096585, 7106603971, 7178525484, 7249861910, 7320614072, 7390782718,
  7460368578, 7529372363, 7597794766, 7665636461, 7732898132, 7799580445, 7865684018, 7931209448, 7996157345, 8060528300,
  8124322945, 8187541832, 8250185399, 8312254128, 8373748480, 8434669442, 8495016982, 8554791534, 8613993512, 8672623311,
  8730681304, 8788167845, 8845083267, 8901427882, 8957201947, 9012405732, 9067039487, 9121103440, 9174597797, 9227522743,
  9279878405, 9331664924, 9382882419, 9433530987, 9483610702, 9533121576, 9582063638, 9630436893, 9678241322, 9725476883,
  9772143509, 9818241109, 9863769567, 9908728703, 9953118352, 9996938323, 10040188399, 10082868338, 10124977871, 10166517213,
  10207486974, 10247886708, 10287716026, 10326974423, 10365661366, 10403776382, 10441318878, 10478288230, 10514684336, 10550506506,
  10585754019, 10620426122, 10654522027, 10688040913, 10720981926, 10753344276, 10785127037, 10816329247, 10846949908, 10876988087,
  10906442709, 10935312659, 10963596891, 10991294209, 11018403708, 11044924218, 11070854410, 11096192910, 11120938300, 11145089113,
  11168643955, 11191601262, 11213959418, 11235716756, 11256871554, 11277422166, 11297366758, 11316703439, 11335430255, 11353545393,
  11371046878, 11387932369, 11404199772, 11419846852, 11434871171, 11449270455, 11463042095, 11476183701, 11488692465, 11500565718,
  11511800640, 11522394305, 11532343712, 11541645736, 11550297122, 11558294523, 11565634475, 11572313391, 11578327566, 11583673129,
  11588346208, 11592342631, 11595658065, 11598288006, 11600227770, 11601472475, 11602017038, 11601856151, 11600984271, 11599395602,
  11597084138, 11594043490, 11590266946, 11585747442, 11580477527, 11574449322, 11567654479, 11560084123, 11551728815, 11542578405,
  11532621980, 11521847744, 11510242860, 11497793264, 11484483382, 11470295781, 11455210643, 11439204128, 11422813248, 11406036298,
  11388871547, 11371317255, 11353433261, 11335246811, 11316663484, 11297681477, 11278294701, 11258505581, 11238312258, 11217712852,
  11196705462, 11175283781, 11153450260, 11131202938, 11108539834, 11085458946, 11061953728, 11038017551, 11013657458, 10988880574,
  10963666289, 10938007744, 10911921487, 10885400625, 10858447698, 10831084396, 10803274943, 10775012194, 10746298642, 10717141714,
  10687529206, 10657458687, 10626927688, 10595933732, 10564474299, 10532551944, 10500164118, 10467303067, 10433966135, 10400155910,
  10365869703, 10331115434, 10295879722, 10260143579, 10223914945, 10187190936, 10150062244, 10112354566, 10074148185, 10035440087,
  9996227215, 9956506472, 9916274716, 9875528762, 9834265380, 9792475393, 9750161384, 9707319982, 9663947766, 9620041266,
  9575596958, 9530605077, 9485068191, 9438982615, 9392344620, 9345150394, 9297389610, 9249064824, 9200172067, 9150707280,
  9100666350, 9050045097, 8998839274, 8947044559, 8894649634, 8841656967, 8788062015, 8733860154, 8679046679, 8623616804,
  8567653429, 8511224926, 8454149952, 8396438113, 8338069125, 8279037481, 8219352962, 8158994474, 8097956217, 8036327301,
  7974006526, 7910987706, 7847264556, 7782830632, 7717679371, 7651804088, 7585215072, 7517888153, 7449816201, 7380991891,
  7311425769, 7241092145, 7169983220, 7098109693, 7025444616, 6952037171, 6877840489, 6802826303, 6726985597, 6650309081,
  6572787246, 6494431190, 6415209989, 6335113348, 6254130712, 6172251187, 6089486069, 6005801328, 5921185092, 5835625156,
  5749143244, 5661710187, 5573260584, 5483834963, 5393406830, 5301939050, 5209457458, 5115901871, 5021307688, 4925600487,
  4828801442, 4730881732, 4631820504, 4531601816, 4430201360, 4327593622, 4223759668, 4118675822, 4012317541, 3904661054,
  3795674002, 3685352295, 3573640545, 3460506862, 3345917622, 3229837019, 3112226781, 2993047043, 2872254157, 2749802595,
  2625642905, 2499733515, 2372002422, 2242387668, 2110822046, 1977231830, 1841536094, 1703646137, 1563463073, 1420880950,
  1275768196, 1127983250, 977363241, 823717561, 666822256, 506403517, 342125985, 173562031, 0]

private def c172_out : List Nat :=
[0, 116897027, 233205392, 348924896, 464055329, 578596467, 692548073, 805909895, 918681667, 1030863108,
  1142453923, 1253453799, 1363862409, 1473679407, 1582904431, 1691537100, 1799577014, 1907023755, 2013876885, 2120135945,
  2225800455, 2330869912, 2435343790, 2539221540, 2642502586, 2745186327, 2847272134, 2948759350, 3049647288, 3149935229,
  3249622423, 3348708083, 3447191388, 3545071476, 3642347446, 3739018353, 3835083207, 3930540967, 4025390540, 4119630776,
  4213260462, 4306278319, 4398682994, 4490473049, 4581646955, 4672203076, 4762139647, 4851458035, 4940159590, 5028245643,
  5115717508, 5202576839, 5288825438, 5374464550, 5459495399, 5543919169, 5627737050, 5710950215, 5793559819, 5875566998,
  5956972847, 6037778467, 6117984942, 6197593338, 6276604703, 6355020042, 6432840314, 6510066514, 6586699673, 6662740695,
  6738190441, 6813049861, 6887319861, 6961001356, 7034095381, 7106602758, 7178524262, 7249860679, 7320612832, 7390781470,
  7460367322, 7529371099, 7597793494, 7665635181, 7732896844, 7799579150, 7865682715, 7931208138, 7996156028, 8060526976,
  8124321614, 8187540495, 8250184056, 8312252778, 8373747124, 8434668080, 8495015614, 8554790160, 8613992133, 8672621926,
  8730679914, 8788166450, 8845081867, 8901426477, 8957200537, 9012404318, 9067038068, 9121102016, 9174596369, 9227521311,
  9279876969, 9331663485, 9382880977, 9433529542, 9483609253, 9533120124, 9582062183, 9630435435, 9678239861, 9725475419,
  9772142042, 9818239639, 9863768095, 9908727229, 9953116876, 9996936845, 10040186920, 10082866858, 10124976390, 10166515731,
  10207485491, 10247885224, 10287714541, 10326972937, 10365659879, 10403774894, 10441317389, 10478286740, 10514682845, 10550505015,
  10585752528, 10620424630, 10654520535, 10688039421, 10720980434, 10753342784, 10785125546, 10816327757, 10846948418, 10876986598,
  10906441221, 10935311172, 10963595406, 10991292725, 11018402226, 11044922737, 11070852930, 11096191432, 11120936824, 11145087639,
  11168642484, 11191599793, 11213957952, 11235715292, 11256870092, 11277420707, 11297365302, 11316701985, 11335428804, 11353543945,
  11371045433, 11387930927, 11404198333, 11419845416, 11434869738, 11449269026, 11463040669, 11476182278, 11488691045, 11500564302,
  11511799228, 11522392897, 11532342308, 11541644336, 11550295726, 11558293132, 11565633089, 11572312009, 11578326189, 11583671757,
  11588344841, 11592341269, 11595656708, 11598286654, 11600226423, 11601471134, 11602015703, 11601854821, 11600982947, 11599394283,
  11597082825, 11594042183, 11590265645, 11585746147, 11580476238, 11574448039, 11567653202, 11560082852, 11551727550, 11542577147,
  11532620729, 11521846499, 11510241621, 11497792032, 11484482157, 11470294563, 11455209432, 11439202924, 11422812051, 11406035108,
  11388870364, 11371316079, 11353432092, 11335245649, 11316662329, 11297680329, 11278293560, 11258504447, 11238311131, 11217711732,
  11196704349, 11175282675, 11153449161, 11131201847, 11108538750, 11085457869, 11061952658, 11038016488, 11013656402, 10988879525,
  10963665247, 10938006709, 10911920459, 10885399604, 10858446684, 10831083389, 10803273943, 10775011202, 10746297657, 10717140737,
  10687528236, 10657457724, 10626926732, 10595932783, 10564473358, 10532551010, 10500163191, 10467302147, 10433965222, 10400155004,
  10365868804, 10331114542, 10295878837, 10260142701, 10223914074, 10187190072, 10150061387, 10112353716, 10074147342, 10035439251,
  9996226386, 9956505650, 9916273901, 9875527954, 9834264579, 9792474599, 9750160597, 9707319202, 9663946993, 9620040500,
  9575596199, 9530604325, 9485067446, 9438981877, 9392343889, 9345149670, 9297388893, 9249064114, 9200171364, 9150706584,
  9100665661, 9050044415, 8998838599, 8947043891, 8894648973, 8841656313, 8788061368, 8733859514, 8679046046, 8623616178,
  8567652810, 8511224314, 8454149347, 8396437515, 8338068534, 8279036897, 8219352385, 8158993904, 8097955654, 8036326745,
  7974005977, 7910987164, 7847264021, 7782830105, 7717678851, 7651803575, 7585214566, 7517887654, 7449815709, 7380991406,
  7311425291, 7241091674, 7169982756, 7098109236, 7025444166, 6952036728, 6877840053, 6802825874, 6726985175, 6650308666,
  6572786838, 6494430789, 6415209595, 6335112961, 6254130332, 6172250814, 6089485703, 6005800969, 5921184740, 5835624811,
  5749142906, 5661709856, 5573260260, 5483834646, 5393406520, 5301938747, 5209457162, 5115901582, 5021307406, 4925600212,
  4828801174, 4730881471, 4631820250, 4531601569, 4430201120, 4327593390, 4223759443, 4118675604, 4012317330, 3904660850,
  3795673805, 3685352105, 3573640362, 3460506686, 3345917453, 3229836857, 3112226626, 2993046895, 2872254016, 2749802461,
  2625642778, 2499733395, 2372002309, 2242387562, 2110821947, 1977231738, 1841536009, 1703646059, 1563463002, 1420880886,
  1275768139, 1127983200, 977363198, 823717525, 666822227, 506403496, 342125971, 173562024, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 388 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 258 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 72725040 73288800 1000000 tailC_130_1024 258 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 150309638146 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    150309638146 * 563760 ^ 40 ≤ 17 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 17 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 388, (runPrimalTours 388 130 1024 40 (gsInitList180 388)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 388) (b := 130) (epsP := 1024) (s_sub_b := 258) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 72725040) (bp := 73288800) (p := 563760) (q := 1000000)
    (D := 1000000000) (A := 150309638146) (B := 17) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 388 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 216) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 388 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 216) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 388 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 388 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 388 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 388 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 388 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 388 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 388 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 388 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 116897024 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 388 W14_D_FIN W14_EPS_172 (runCone 388 w14OuterCone c172_out) = 116897024 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 116897024 D24 (32584239 * 32584239) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 388 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 388 388 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 388 388 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 388, (gsSchedUQ24_180 388 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 388 w14OuterStages = (runPrimalTours 388 172 W14_EPS_172 16 (runPrimalTours 388 130 W14_EPS_PRE 40 (gsInitList180 388))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 388 w14OuterStages = (runPrimalTours 388 172 44000 16 (runPrimalTours 388 130 1024 40 (gsInitList180 388))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 388 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 388) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 388) (le_refl 388)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 388) (le_refl 388)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 116897024 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 388 W14_D_FIN W14_EPS_172
            (runCone 388 w14OuterCone (gsSchedUQ24_180 388 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 388 W14_D_FIN W14_EPS_172 (runCone 388 w14OuterCone c172_out) := hmono_n
      _ = 116897024 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((116897024 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((32584239 * 32584239 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
