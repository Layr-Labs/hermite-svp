import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 360` Hermite Multiplier (`gamma = 25566337 / 1000000 = 25.566337`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `108759181` (`gamma_exact = 25.566328 <= 25.566337`).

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
def W14_GAMMA_NUM : Nat := 25566337
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 906793792, 1808535808, 2705226048, 3596864512, 4483451200, 5364986112, 6241469248, 7112900608, 7979280192,
  8840608000, 9696884032, 10548108288, 11394280768, 12235401472, 13071470400, 13902487552, 14728452928, 15549366528, 16365228352,
  17176038400, 17981796672, 18782503168, 19578157888, 20368760832, 21154312000, 21934811392, 22710259008, 23480654848, 24245998912,
  25006291200, 25761531712, 26511720448, 27256857408, 27996942592, 28731976000, 29461957632, 30186887488, 30906765568, 31621591872,
  32331366400, 33036089152, 33735760128, 34430379328, 35119946752, 35804462400, 36483926272, 37158338368, 37827698688, 38492007232,
  39151264000, 39805468992, 40454622208, 41098723648, 41737773312, 42371771200, 43000717312, 43624611648, 44243454208, 44857244992,
  45465984000, 46069671232, 46668306688, 47261890368, 47850422272, 48433902400, 49012330752, 49585707328, 50154032128, 50717305152,
  51275526400, 51828695872, 52376813568, 52919879488, 53457893632, 53990856000, 54518766592, 55041625408, 55559432448, 56072187712,
  56579891200, 57082542912, 57580142848, 58072691008, 58560187392, 59042632000, 59520024832, 59992365888, 60459655168, 60921892672,
  61379078400, 61831212352, 62278294528, 62720324928, 63157303552, 63589230400, 64016105472, 64437928768, 64854700288, 65266420032,
  65673088000, 66074704192, 66471268608, 66862781248, 67249242112, 67630651200, 68007008512, 68378314048, 68744567808, 69105769792,
  69461920000, 69813018432, 70159065088, 70500059968, 70836003072, 71166894400, 71492733952, 71813521728, 72129257728, 72439941952,
  72745574400, 73046155072, 73341683968, 73632161088, 73917586432, 74197960000, 74473281792, 74743551808, 75008770048, 75268936512,
  75524051200, 75774114112, 76019125248, 76259084608, 76493992192, 76723848000, 76948652032, 77168404288, 77383104768, 77592753472,
  77797350400, 77996895552, 78191388928, 78380830528, 78565220352, 78744558400, 78918844672, 79088079168, 79252261888, 79411392832,
  79565472000, 79714499392, 79858475008, 79997398848, 80131270912, 80260091200, 80383859712, 80502576448, 80616241408, 80724854592,
  80828416000, 80926925632, 81020383488, 81108789568, 81192143872, 81270446400, 81343697152, 81411896128, 81475043328, 81533138752,
  81586182400, 81634174272, 81677114368, 81715002688, 81747839232, 81775624000, 81798356992, 81816038208, 81828667648, 81836245312,
  81838771200, 81836245312, 81828667648, 81816038208, 81798356992, 81775624000, 81747839232, 81715002688, 81677114368, 81634174272,
  81586182400, 81533138752, 81475043328, 81411896128, 81343697152, 81270446400, 81192143872, 81108789568, 81020383488, 80926925632,
  80828416000, 80724854592, 80616241408, 80502576448, 80383859712, 80260091200, 80131270912, 79997398848, 79858475008, 79714499392,
  79565472000, 79411392832, 79252261888, 79088079168, 78918844672, 78744558400, 78565220352, 78380830528, 78191388928, 77996895552,
  77797350400, 77592753472, 77383104768, 77168404288, 76948652032, 76723848000, 76493992192, 76259084608, 76019125248, 75774114112,
  75524051200, 75268936512, 75008770048, 74743551808, 74473281792, 74197960000, 73917586432, 73632161088, 73341683968, 73046155072,
  72745574400, 72439941952, 72129257728, 71813521728, 71492733952, 71166894400, 70836003072, 70500059968, 70159065088, 69813018432,
  69461920000, 69105769792, 68744567808, 68378314048, 68007008512, 67630651200, 67249242112, 66862781248, 66471268608, 66074704192,
  65673088000, 65266420032, 64854700288, 64437928768, 64016105472, 63589230400, 63157303552, 62720324928, 62278294528, 61831212352,
  61379078400, 60921892672, 60459655168, 59992365888, 59520024832, 59042632000, 58560187392, 58072691008, 57580142848, 57082542912,
  56579891200, 56072187712, 55559432448, 55041625408, 54518766592, 53990856000, 53457893632, 52919879488, 52376813568, 51828695872,
  51275526400, 50717305152, 50154032128, 49585707328, 49012330752, 48433902400, 47850422272, 47261890368, 46668306688, 46069671232,
  45465984000, 44857244992, 44243454208, 43624611648, 43000717312, 42371771200, 41737773312, 41098723648, 40454622208, 39805468992,
  39151264000, 38492007232, 37827698688, 37158338368, 36483926272, 35804462400, 35119946752, 34430379328, 33735760128, 33036089152,
  32331366400, 31621591872, 30906765568, 30186887488, 29461957632, 28731976000, 27996942592, 27256857408, 26511720448, 25761531712,
  25006291200, 24245998912, 23480654848, 22710259008, 21934811392, 21154312000, 20368760832, 19578157888, 18782503168, 17981796672,
  17176038400, 16365228352, 15549366528, 14728452928, 13902487552, 13071470400, 12235401472, 11394280768, 10548108288, 9696884032,
  8840608000, 7979280192, 7112900608, 6241469248, 5364986112, 4483451200, 3596864512, 2705226048, 1808535808, 906793792,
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
[0, 130689266, 260656963, 389903223, 518428184, 646231991, 773314795, 899676751, 1025318020, 1150238768,
  1274439165, 1397919386, 1520679608, 1642720013, 1764040790, 1884642142, 2004524271, 2123687383, 2242131683, 2359857377,
  2476864671, 2593153772, 2708724884, 2823578217, 2937713979, 3051132376, 3163833611, 3275817885, 3387085396, 3497636339,
  3607470905, 3716589281, 3824991650, 3932678190, 4039649075, 4145904473, 4251444546, 4356269450, 4460379335, 4563774347,
  4666454626, 4768420302, 4869671498, 4970208327, 5070030893, 5169139292, 5267533608, 5365213916, 5462180279, 5558432748,
  5653971363, 5748796152, 5842907129, 5936304295, 6028987638, 6120957133, 6212212736, 6302754390, 6392582020, 6481695535,
  6570094827, 6657779767, 6744750211, 6831005992, 6916546924, 7001372800, 7085483391, 7168878446, 7251557689, 7333520820,
  7414767513, 7495297416, 7575110149, 7654205305, 7732582445, 7810241102, 7887180775, 7963400930, 8038900998, 8113680373,
  8187738411, 8261074426, 8333687692, 8405577438, 8476742846, 8547183051, 8616897136, 8685884130, 8754143005, 8821672672,
  8888471976, 8954539696, 9019874535, 9084475119, 9148339989, 9211467593, 9273856280, 9335504289, 9396409739, 9456570613,
  9515984741, 9574649779, 9632563173, 9689727045, 9746143563, 9801814775, 9856742568, 9910928874, 9964375589, 10017085292,
  10069059201, 10120299143, 10170806907, 10220584245, 10269632872, 10317954466, 10365550666, 10412423075, 10458573213, 10504002607,
  10548712748, 10592705088, 10635981043, 10678541988, 10720389215, 10761524025, 10801947680, 10841661405, 10880666384, 10918963715,
  10956554506, 10993439827, 11029620707, 11065098136, 11099873065, 11133946404, 11167319024, 11199991701, 11231965225, 11263240345,
  11293817768, 11323698160, 11352882145, 11381370980, 11409166437, 11436268882, 11462678750, 11488396318, 11513421817, 11537755553,
  11561397667, 11584348255, 11606608096, 11628177186, 11649055473, 11669242857, 11688739190, 11707544274, 11725657861, 11743079785,
  11759809695, 11775847187, 11791191805, 11805843178, 11819800739, 11833063866, 11845632025, 11857504477, 11868680869, 11879160490,
  11888942416, 11898025661, 11906409176, 11914091847, 11921072654, 11927350346, 11932923604, 11937791037, 11941951181, 11945402672,
  11948143892, 11950173147, 11951488660, 11952088836, 11951971869, 11951135462, 11949577649, 11947296275, 11944288916, 11940553365,
  11936086971, 11930887374, 11924951660, 11918277102, 11910860772, 11902699603, 11893790431, 11884129928, 11873714597, 11862540821,
  11850604831, 11837902697, 11824430338, 11810183454, 11795157749, 11779348533, 11762750908, 11745359755, 11727169720, 11708175197,
  11688370315, 11667748915, 11646304536, 11624030386, 11600919407, 11576964042, 11552156318, 11526487807, 11499949580, 11472532156,
  11444225447, 11415018685, 11384900371, 11353858088, 11321878430, 11288946846, 11255047440, 11220162725, 11184273259, 11147357199,
  11109389635, 11070340869, 11030816455, 10990824315, 10950351070, 10909377735, 10867912253, 10825951742, 10783586898, 10740643420,
  10697201594, 10653258409, 10608810812, 10563855707, 10518389956, 10472410378, 10425913746, 10378890886, 10331344385, 10283270874,
  10234666937, 10185529106, 10135853861, 10085631441, 10034864418, 9983549110, 9931681792, 9879258656, 9826269380, 9772716523,
  9718596121, 9663904118, 9608636406, 9552788810, 9496357087, 9439336920, 9381716995, 9323499786, 9264680754, 9205255280,
  9145218664, 9084566125, 9023380569, 8961730374, 8899434201, 8836501663, 8772912481, 8708661155, 8643757472, 8578180344,
  8511923977, 8445077489, 8377539686, 8309304389, 8240365320, 8170716043, 8100350002, 8029260519, 7957457892, 7884917959,
  7811633598, 7737597493, 7662820198, 7587276034, 7510957211, 7433874436, 7356000772, 7277385412, 7197981497, 7117760772,
  7036714231, 6954832596, 6872106371, 6788546666, 6704122570, 6618823801, 6532639819, 6445559743, 6357594885, 6268711230,
  6178896923, 6088139775, 5996461528, 5903833032, 5810188904, 5715569692, 5619948924, 5523289485, 5425617234, 5326872011,
  5227089240, 5126194525, 5024209068, 4921104077, 4816858730, 4711457116, 4604874962, 4497086791, 4388073705, 4277812070,
  4166277387, 4053445931, 3939285391, 3823791730, 3706909619, 3588607228, 3468850998, 3347605196, 3224831627, 3100490512,
  2974538295, 2846929551, 2717614941, 2586553019, 2453671921, 2318909848, 2182199773, 2043468173, 1902634359, 1759609905,
  1614296251, 1466587835, 1316353563, 1163452471, 1007722455, 848973931, 686984377, 521482133, 352135420, 178523773,
  0]

private def eVec130 : List Nat :=
[0, 14984397, 29862586, 44634072, 59298374, 73855022, 88303562, 102643553, 116874566, 130996187,
  145008013, 158909654, 172700733, 186380885, 199949758, 213407011, 226752315, 239985352, 253105818, 266113417,
  279007867, 291788896, 304456241, 317009653, 329448892, 341773728, 353983942, 366079325, 378059677, 389924810,
  401674544, 413308709, 424827145, 436229700, 447516232, 458686609, 469740706, 480678409, 491499610, 502204211,
  512792123, 523263264, 533617562, 543854950, 553975372, 563978778, 573865126, 583634382, 593286519, 602821518,
  612239366, 621540059, 630723598, 639789992, 648739257, 657571415, 666286495, 674884532, 683365567, 691729651,
  699976835, 708107181, 716120754, 724017628, 731797880, 739461593, 747008858, 754439768, 761754424, 768952933,
  776035403, 783001953, 789852702, 796587776, 803207308, 809711432, 816100290, 822374026, 828532790, 834576737,
  840506026, 846320819, 852021284, 857607592, 863079920, 868438447, 873683357, 878814837, 883833080, 888738279,
  893530635, 898210350, 902777630, 907232684, 911575726, 915806972, 919926642, 923934958, 927832148, 931618440,
  935294066, 938859262, 942314266, 945659926, 948897082, 952026570, 955049217, 957965846, 960777272, 963484304,
  966087745, 968588393, 970987037, 973284462, 975481448, 977578766, 979577184, 981477462, 983280355, 984986612,
  986596976, 988112186, 989532973, 990860063, 992094178, 993236031, 994286334, 995245791, 996115099, 996894953,
  997586041, 998189045, 998704643, 999133508, 999476306, 999733700, 999906346, 999994898, 1000000000, 999922296,
  999762422, 999521010, 999198688, 998796078, 998313798, 997752460, 997112673, 996395039, 995600159, 994728625,
  993781028, 992757953, 991659980, 990487686, 989241642, 987922416, 986530570, 985066663, 983531249, 981924879,
  980248098, 978501448, 976685467, 974800687, 972847638, 970826845, 968738829, 966584107, 964363193, 962076595,
  959724819, 957308366, 954827734, 952283416, 949675903, 947005680, 944273229, 941479030, 938623557, 935707283,
  932730673, 929694193, 926598303, 923443461, 920230119, 916958727, 913629733, 910243579, 906800705, 903301547,
  899746538, 896136108, 892470683, 888750686, 884976537, 881148653, 877267446, 873333328, 869346704, 865307980,
  861217555, 857075827, 852883192, 848640040, 844346760, 840003738, 835611357, 831169995, 826680031, 822141837,
  817555785, 812922243, 808241576, 803514147, 798740315, 793920438, 789054869, 784143960, 779188060, 774187515,
  769142668, 764053860, 758921430, 753745712, 748527040, 743265744, 737962153, 732616591, 727229381, 721800843,
  716331297, 710821057, 705310817, 699800577, 694290337, 688780097, 683269857, 677759617, 672249377, 666739137,
  661228897, 655718657, 650208417, 644698177, 639187937, 633677697, 628167457, 622657217, 617146977, 611636737,
  606126497, 600616257, 595106017, 589595777, 584085537, 578575297, 573065057, 567554817, 562044577, 556534337,
  551024097, 545513857, 540003617, 534493377, 528983136, 523472895, 517962654, 512452413, 506942172, 501431931,
  495921690, 490411449, 484901208, 479390967, 473880726, 468370485, 462860244, 457350003, 451839762, 446329521,
  440819280, 435309039, 429798798, 424288557, 418778316, 413268075, 407757834, 402247593, 396737352, 391227111,
  385716870, 380206629, 374696388, 369186147, 363675906, 358165665, 352655424, 347145183, 341634942, 336124701,
  330614460, 325104219, 319593978, 314083737, 308573496, 303063255, 297553014, 292042773, 286532532, 281022291,
  275512050, 270001809, 264491568, 258981327, 253471086, 247960845, 242450604, 236940363, 231430122, 225919881,
  220409640, 214899399, 209389158, 203878917, 198368676, 192858435, 187348194, 181837953, 176327712, 170817471,
  165307230, 159796989, 154286748, 148776507, 143266266, 137756025, 132245784, 126735543, 121225302, 115715061,
  110204820, 104694579, 99184338, 93674097, 88163856, 82653615, 77143374, 71633133, 66122892, 60612651,
  55102410, 49592169, 44081928, 38571687, 33061446, 27551205, 22040964, 16530723, 11020482, 5510241,
  0]

private def u130 : List Nat :=
[0, 130689267, 260656964, 389903224, 518428185, 646231992, 773314796, 899676752, 1025318021, 1150238769,
  1274439166, 1397919387, 1520679609, 1642720014, 1764040791, 1884642143, 2004524272, 2123687384, 2242131684, 2359857378,
  2476864672, 2593153773, 2708724885, 2823578218, 2937713980, 3051132377, 3163833612, 3275817886, 3387085397, 3497636340,
  3607470906, 3716589282, 3824991651, 3932678191, 4039649076, 4145904474, 4251444547, 4356269451, 4460379336, 4563774348,
  4666454627, 4768420303, 4869671499, 4970208328, 5070030894, 5169139293, 5267533609, 5365213917, 5462180280, 5558432749,
  5653971364, 5748796153, 5842907130, 5936304296, 6028987639, 6120957134, 6212212737, 6302754391, 6392582021, 6481695536,
  6570094828, 6657779768, 6744750212, 6831005993, 6916546925, 7001372801, 7085483392, 7168878447, 7251557690, 7333520821,
  7414767514, 7495297417, 7575110150, 7654205306, 7732582446, 7810241103, 7887180776, 7963400931, 8038900999, 8113680374,
  8187738412, 8261074427, 8333687693, 8405577439, 8476742847, 8547183052, 8616897137, 8685884131, 8754143006, 8821672673,
  8888471977, 8954539697, 9019874536, 9084475120, 9148339990, 9211467594, 9273856281, 9335504290, 9396409740, 9456570614,
  9515984742, 9574649780, 9632563174, 9689727046, 9746143564, 9801814776, 9856742569, 9910928875, 9964375590, 10017085293,
  10069059202, 10120299144, 10170806908, 10220584246, 10269632873, 10317954467, 10365550667, 10412423076, 10458573214, 10504002608,
  10548712749, 10592705089, 10635981044, 10678541989, 10720389216, 10761524026, 10801947681, 10841661406, 10880666385, 10918963716,
  10956554507, 10993439828, 11029620708, 11065098137, 11099873066, 11133946405, 11167319025, 11199991702, 11231965226, 11263240346,
  11293817769, 11323698161, 11352882146, 11381370981, 11409166438, 11436268883, 11462678751, 11488396319, 11513421818, 11537755554,
  11561397668, 11584348256, 11606608097, 11628177187, 11649055474, 11669242858, 11688739191, 11707544275, 11725657862, 11743079786,
  11759809696, 11775847188, 11791191806, 11805843179, 11819800740, 11833063867, 11845632026, 11857504478, 11868680870, 11879160491,
  11888942417, 11898025662, 11906409177, 11914091848, 11921072655, 11927350347, 11932923605, 11937791038, 11941951182, 11945402673,
  11948143893, 11950173148, 11951488661, 11952088837, 11951971870, 11951135463, 11949577650, 11947296276, 11944288917, 11940553366,
  11936086972, 11930887375, 11924951661, 11918277103, 11910860773, 11902699604, 11893790432, 11884129929, 11873714598, 11862540822,
  11850604832, 11837902698, 11824430339, 11810183455, 11795157750, 11779348534, 11762750909, 11745359756, 11727169721, 11708175198,
  11688370316, 11667748916, 11646304537, 11624030387, 11600919408, 11576964043, 11552156319, 11526487808, 11499949581, 11472532157,
  11444225448, 11415018686, 11384900372, 11353858089, 11321878431, 11288946847, 11255047441, 11220162726, 11184273260, 11147357200,
  11109389636, 11070340870, 11030816456, 10990824316, 10950351071, 10909377736, 10867912254, 10825951743, 10783586899, 10740643421,
  10697201595, 10653258410, 10608810813, 10563855708, 10518389957, 10472410379, 10425913747, 10378890887, 10331344386, 10283270875,
  10234666938, 10185529107, 10135853862, 10085631442, 10034864419, 9983549111, 9931681793, 9879258657, 9826269381, 9772716524,
  9718596122, 9663904119, 9608636407, 9552788811, 9496357088, 9439336921, 9381716996, 9323499787, 9264680755, 9205255281,
  9145218665, 9084566126, 9023380570, 8961730375, 8899434202, 8836501664, 8772912482, 8708661156, 8643757473, 8578180345,
  8511923978, 8445077490, 8377539687, 8309304390, 8240365321, 8170716044, 8100350003, 8029260520, 7957457893, 7884917960,
  7811633599, 7737597494, 7662820199, 7587276035, 7510957212, 7433874437, 7356000773, 7277385413, 7197981498, 7117760773,
  7036714232, 6954832597, 6872106372, 6788546667, 6704122571, 6618823802, 6532639820, 6445559744, 6357594886, 6268711231,
  6178896924, 6088139776, 5996461529, 5903833033, 5810188905, 5715569693, 5619948925, 5523289486, 5425617235, 5326872012,
  5227089241, 5126194526, 5024209069, 4921104078, 4816858731, 4711457117, 4604874963, 4497086792, 4388073706, 4277812071,
  4166277388, 4053445932, 3939285392, 3823791731, 3706909620, 3588607229, 3468850999, 3347605197, 3224831628, 3100490513,
  2974538296, 2846929552, 2717614942, 2586553020, 2453671922, 2318909849, 2182199774, 2043468174, 1902634360, 1759609906,
  1614296252, 1466587836, 1316353564, 1163452472, 1007722456, 848973932, 686984378, 521482134, 352135421, 178523774,
  0]

private def c172_out : List Nat :=
[0, 108759188, 216917629, 324474536, 431429088, 537780423, 643527640, 748669794, 853205895, 957134902,
  1060455722, 1163167204, 1265268137, 1366757241, 1467633162, 1567894464, 1667539616, 1766566983, 1864974800, 1962764434,
  2059937235, 2156494534, 2252437645, 2347768222, 2442488068, 2536598426, 2630100521, 2722995537, 2815284664, 2906969075,
  2998049924, 3088528349, 3178405443, 3267682309, 3356360029, 3444439671, 3531922282, 3618808866, 3705100383, 3790797828,
  3875902232, 3960414500, 4044335491, 4127666157, 4210407402, 4292560142, 4374125412, 4455104034, 4535496783, 4615304445,
  4694527843, 4773167726, 4851224823, 4928699845, 5005593485, 5081906416, 5157639324, 5232792874, 5307367684, 5381364352,
  5454783487, 5527625679, 5599891562, 5671581687, 5742696492, 5813236459, 5883202049, 5952594250, 6021413028, 6089658818,
  6157332035, 6224433073, 6290962305, 6356920085, 6422306746, 6487122600, 6551367904, 6615042929, 6678147923, 6740683115,
  6802648712, 6864044898, 6924871800, 6985129559, 7044818295, 7103938103, 7162489058, 7220471173, 7277884476, 7334728972,
  7391004642, 7446711444, 7501849311, 7556418152, 7610417851, 7663848228, 7716709118, 7769000330, 7820721648, 7871872829,
  7922453604, 7972464188, 8021905191, 8070776167, 8119076727, 8166806366, 8213964552, 8260550810, 8306564548, 8352005142,
  8396872490, 8441165903, 8484884659, 8528028004, 8570595152, 8612585281, 8653997537, 8694831130, 8735085134, 8774758588,
  8813850492, 8852359915, 8890285781, 8927626975, 8964382451, 9000551013, 9036131756, 9071123510, 9105524946, 9139334691,
  9172551325, 9205173382, 9237199469, 9268628021, 9299457422, 9329686004, 9359312046, 9388333903, 9416749740, 9444557666,
  9471755727, 9498342110, 9524314840, 9549671576, 9574410224, 9598528549, 9622024113, 9644894643, 9667137528, 9688750379,
  9709730388, 9730074887, 9749781055, 9768845966, 9787266619, 9805039889, 9822162521, 9838631168, 9854442366, 9869592528,
  9884077949, 9897894759, 9911039084, 9923506753, 9935293433, 9946394621, 9956805631, 9966521583, 9975537393, 9983847753,
  9991447121, 9998329699, 10004489482, 10009920081, 10014614784, 10018566527, 10021767859, 10024210902, 10025887306, 10026788197,
  10026904136, 10026224974, 10024739797, 10022436809, 10019303173, 10015324825, 10010486191, 10004769838, 9998155948, 9990620681,
  9982701049, 9974395348, 9965701846, 9956618803, 9947206058, 9937490856, 9927378777, 9916868018, 9905952490, 9894634619,
  9882912545, 9870784387, 9858248246, 9845297813, 9831935540, 9818159467, 9803967611, 9789357971, 9774324002, 9758859073,
  9742970228, 9726664593, 9709921556, 9692734259, 9675119250, 9657069636, 9638587957, 9619695903, 9600357698, 9580566198,
  9560323894, 9539638215, 9518496955, 9496897684, 9474837933, 9452315226, 9429327042, 9405875935, 9381959357, 9357569554,
  9332703870, 9307364893, 9281549934, 9255266914, 9228502450, 9201237556, 9173480170, 9145227409, 9116569965, 9087333535,
  9057598402, 9027361552, 8996619928, 8965370433, 8933609925, 8901335219, 8868543086, 8835224347, 8801381586, 8767011432,
  8732110465, 8696675213, 8660702153, 8624181520, 8587115882, 8549501554, 8511334807, 8472611829, 8433322293, 8393468755,
  8353047246, 8312053707, 8270484025, 8228334020, 8185599445, 8142275979, 8098352302, 8053830883, 8008707179, 7962976567,
  7916634340, 7869675713, 7822183586, 7774226332, 7725622606, 7676382015, 7626484275, 7575923879, 7524710608, 7472823368,
  7420256359, 7367098691, 7313249165, 7258701593, 7203449692, 7147487017, 7090807005, 7033402970, 6975285203, 6916429532,
  6856828828, 6796475766, 6735380892, 6673518516, 6610880840, 6547478561, 6483284732, 6418348536, 6352623102, 6286080165,
  6218710707, 6150505439, 6081454853, 6011570046, 5940820093, 5869194700, 5796683313, 5723275036, 5648981166, 5573767673,
  5497622685, 5420533997, 5342523333, 5263561524, 5183583169, 5102628796, 5020671911, 4937675379, 4853665036, 4768580697,
  4682457762, 4595221809, 4506894012, 4417445550, 4326855570, 4235108130, 4142178922, 4048042433, 3952679727, 3856067129,
  3758180096, 3658994858, 3558479054, 3456628595, 3353388093, 3248725658, 3142607666, 3034998311, 2925859321, 2815150831,
  2702829193, 2588848879, 2473160437, 2355722295, 2236462450, 2115318944, 1992224571, 1867105603, 1739881116, 1610462407,
  1478750591, 1344639716, 1207998211, 1068684513, 926535752, 781361320, 632937263, 480989773, 325183489, 165090783,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 360 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 230 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 66066189 66578330 1000000 tailC_130_1024 230 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 132166636451 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    132166636451 * 512141 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 360, (runPrimalTours 360 130 1024 40 (gsInitList180 360)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 360) (b := 130) (epsP := 1024) (s_sub_b := 230) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 66066189) (bp := 66578330) (p := 512141) (q := 1000000)
    (D := 1000000000) (A := 132166636451) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 360 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 188) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 360 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 360 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 108759181 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 360 W14_D_FIN W14_EPS_172 (runCone 360 w14OuterCone c172_out) = 108759181 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 108759181 D24 (25566337 * 25566337) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 360 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 360 360 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 360 360 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 360, (gsSchedUQ24_180 360 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 360 w14OuterStages = (runPrimalTours 360 172 W14_EPS_172 13 (runPrimalTours 360 130 W14_EPS_PRE 40 (gsInitList180 360))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 360 w14OuterStages = (runPrimalTours 360 172 44000 13 (runPrimalTours 360 130 1024 40 (gsInitList180 360))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 360 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 360) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 360) (le_refl 360)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 360) (le_refl 360)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 108759181 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 360 W14_D_FIN W14_EPS_172
            (runCone 360 w14OuterCone (gsSchedUQ24_180 360 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 360 W14_D_FIN W14_EPS_172 (runCone 360 w14OuterCone c172_out) := hmono_n
      _ = 108759181 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((108759181 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((25566337 * 25566337 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
