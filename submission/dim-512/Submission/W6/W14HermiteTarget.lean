import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 512` Hermite Multiplier (`gamma = 952911 / 10000 = 95.291100`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x7 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `152905391` (`gamma_exact = 95.291037 <= 95.291100`).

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
def W14_GAMMA_NUM : Nat := 952911
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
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
[0, 1290728768, 2576405760, 3857030976, 5132604416, 6403126080, 7668595968, 8929014080, 10184380416, 11434694976,
  12679957760, 13920168768, 15155328000, 16385435456, 17610491136, 18830495040, 20045447168, 21255347520, 22460196096, 23659992896,
  24854737920, 26044431168, 27229072640, 28408662336, 29583200256, 30752686400, 31917120768, 33076503360, 34230834176, 35380113216,
  36524340480, 37663515968, 38797639680, 39926711616, 41050731776, 42169700160, 43283616768, 44392481600, 45496294656, 46595055936,
  47688765440, 48777423168, 49861029120, 50939583296, 52013085696, 53081536320, 54144935168, 55203282240, 56256577536, 57304821056,
  58348012800, 59386152768, 60419240960, 61447277376, 62470262016, 63488194880, 64501075968, 65508905280, 66511682816, 67509408576,
  68502082560, 69489704768, 70472275200, 71449793856, 72422260736, 73389675840, 74352039168, 75309350720, 76261610496, 77208818496,
  78150974720, 79088079168, 80020131840, 80947132736, 81869081856, 82785979200, 83697824768, 84604618560, 85506360576, 86403050816,
  87294689280, 88181275968, 89062810880, 89939294016, 90810725376, 91677104960, 92538432768, 93394708800, 94245933056, 95092105536,
  95933226240, 96769295168, 97600312320, 98426277696, 99247191296, 100063053120, 100873863168, 101679621440, 102480327936, 103275982656,
  104066585600, 104852136768, 105632636160, 106408083776, 107178479616, 107943823680, 108704115968, 109459356480, 110209545216, 110954682176,
  111694767360, 112429800768, 113159782400, 113884712256, 114604590336, 115319416640, 116029191168, 116733913920, 117433584896, 118128204096,
  118817771520, 119502287168, 120181751040, 120856163136, 121525523456, 122189832000, 122849088768, 123503293760, 124152446976, 124796548416,
  125435598080, 126069595968, 126698542080, 127322436416, 127941278976, 128555069760, 129163808768, 129767496000, 130366131456, 130959715136,
  131548247040, 132131727168, 132710155520, 133283532096, 133851856896, 134415129920, 134973351168, 135526520640, 136074638336, 136617704256,
  137155718400, 137688680768, 138216591360, 138739450176, 139257257216, 139770012480, 140277715968, 140780367680, 141277967616, 141770515776,
  142258012160, 142740456768, 143217849600, 143690190656, 144157479936, 144619717440, 145076903168, 145529037120, 145976119296, 146418149696,
  146855128320, 147287055168, 147713930240, 148135753536, 148552525056, 148964244800, 149370912768, 149772528960, 150169093376, 150560606016,
  150947066880, 151328475968, 151704833280, 152076138816, 152442392576, 152803594560, 153159744768, 153510843200, 153856889856, 154197884736,
  154533827840, 154864719168, 155190558720, 155511346496, 155827082496, 156137766720, 156443399168, 156743979840, 157039508736, 157329985856,
  157615411200, 157895784768, 158171106560, 158441376576, 158706594816, 158966761280, 159221875968, 159471938880, 159716950016, 159956909376,
  160191816960, 160421672768, 160646476800, 160866229056, 161080929536, 161290578240, 161495175168, 161694720320, 161889213696, 162078655296,
  162263045120, 162442383168, 162616669440, 162785903936, 162950086656, 163109217600, 163263296768, 163412324160, 163556299776, 163695223616,
  163829095680, 163957915968, 164081684480, 164200401216, 164314066176, 164422679360, 164526240768, 164624750400, 164718208256, 164806614336,
  164889968640, 164968271168, 165041521920, 165109720896, 165172868096, 165230963520, 165284007168, 165331999040, 165374939136, 165412827456,
  165445664000, 165473448768, 165496181760, 165513862976, 165526492416, 165534070080, 165536595968, 165534070080, 165526492416, 165513862976,
  165496181760, 165473448768, 165445664000, 165412827456, 165374939136, 165331999040, 165284007168, 165230963520, 165172868096, 165109720896,
  165041521920, 164968271168, 164889968640, 164806614336, 164718208256, 164624750400, 164526240768, 164422679360, 164314066176, 164200401216,
  164081684480, 163957915968, 163829095680, 163695223616, 163556299776, 163412324160, 163263296768, 163109217600, 162950086656, 162785903936,
  162616669440, 162442383168, 162263045120, 162078655296, 161889213696, 161694720320, 161495175168, 161290578240, 161080929536, 160866229056,
  160646476800, 160421672768, 160191816960, 159956909376, 159716950016, 159471938880, 159221875968, 158966761280, 158706594816, 158441376576,
  158171106560, 157895784768, 157615411200, 157329985856, 157039508736, 156743979840, 156443399168, 156137766720, 155827082496, 155511346496,
  155190558720, 154864719168, 154533827840, 154197884736, 153856889856, 153510843200, 153159744768, 152803594560, 152442392576, 152076138816,
  151704833280, 151328475968, 150947066880, 150560606016, 150169093376, 149772528960, 149370912768, 148964244800, 148552525056, 148135753536,
  147713930240, 147287055168, 146855128320, 146418149696, 145976119296, 145529037120, 145076903168, 144619717440, 144157479936, 143690190656,
  143217849600, 142740456768, 142258012160, 141770515776, 141277967616, 140780367680, 140277715968, 139770012480, 139257257216, 138739450176,
  138216591360, 137688680768, 137155718400, 136617704256, 136074638336, 135526520640, 134973351168, 134415129920, 133851856896, 133283532096,
  132710155520, 132131727168, 131548247040, 130959715136, 130366131456, 129767496000, 129163808768, 128555069760, 127941278976, 127322436416,
  126698542080, 126069595968, 125435598080, 124796548416, 124152446976, 123503293760, 122849088768, 122189832000, 121525523456, 120856163136,
  120181751040, 119502287168, 118817771520, 118128204096, 117433584896, 116733913920, 116029191168, 115319416640, 114604590336, 113884712256,
  113159782400, 112429800768, 111694767360, 110954682176, 110209545216, 109459356480, 108704115968, 107943823680, 107178479616, 106408083776,
  105632636160, 104852136768, 104066585600, 103275982656, 102480327936, 101679621440, 100873863168, 100063053120, 99247191296, 98426277696,
  97600312320, 96769295168, 95933226240, 95092105536, 94245933056, 93394708800, 92538432768, 91677104960, 90810725376, 89939294016,
  89062810880, 88181275968, 87294689280, 86403050816, 85506360576, 84604618560, 83697824768, 82785979200, 81869081856, 80947132736,
  80020131840, 79088079168, 78150974720, 77208818496, 76261610496, 75309350720, 74352039168, 73389675840, 72422260736, 71449793856,
  70472275200, 69489704768, 68502082560, 67509408576, 66511682816, 65508905280, 64501075968, 63488194880, 62470262016, 61447277376,
  60419240960, 59386152768, 58348012800, 57304821056, 56256577536, 55203282240, 54144935168, 53081536320, 52013085696, 50939583296,
  49861029120, 48777423168, 47688765440, 46595055936, 45496294656, 44392481600, 43283616768, 42169700160, 41050731776, 39926711616,
  38797639680, 37663515968, 36524340480, 35380113216, 34230834176, 33076503360, 31917120768, 30752686400, 29583200256, 28408662336,
  27229072640, 26044431168, 24854737920, 23659992896, 22460196096, 21255347520, 20045447168, 18830495040, 17610491136, 16385435456,
  15155328000, 13920168768, 12679957760, 11434694976, 10184380416, 8929014080, 7668595968, 6403126080, 5132604416, 3857030976,
  2576405760, 1290728768, 0]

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

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 184952945, 369186448, 552700490, 735495050, 917570106, 1098925636, 1279561618, 1459478030, 1638674849,
  1817152053, 1994909619, 2171947525, 2348265750, 2523864272, 2698743069, 2872902121, 3046341408, 3219060911, 3391060611,
  3562340490, 3732900532, 3902740720, 4071861040, 4240261477, 4407942018, 4574902652, 4741143367, 4906664155, 5071465007,
  5235545916, 5398906876, 5561547883, 5723468933, 5884670025, 6045151159, 6204912336, 6363953558, 6522274830, 6679876157,
  6836757546, 6992919006, 7148360547, 7303082181, 7457083921, 7610365781, 7762927778, 7914769929, 8065892254, 8216294773,
  8365977507, 8514940480, 8663183717, 8810707243, 8957511086, 9103595274, 9248959836, 9393604803, 9537530206, 9680736078,
  9823222453, 9964989365, 10106036849, 10246364941, 10385973679, 10524863099, 10663033240, 10800484141, 10937215840, 11073228377,
  11208521791, 11343096123, 11476951412, 11610087698, 11742505021, 11874203421, 12005182937, 12135443607, 12264985471, 12393808566,
  12521912929, 12649298596, 12775965603, 12901913983, 13027143770, 13151654995, 13275447688, 13398521878, 13520877591, 13642514851,
  13763433681, 13883634101, 14003116129, 14121879780, 14239925066, 14357251996, 14473860576, 14589750809, 14704922694, 14819376226,
  14933111395, 15046128189, 15158426590, 15270006575, 15380868116, 15491011181, 15600435730, 15709141719, 15817129096, 15924397804,
  16030947778, 16136778946, 16241891228, 16346284535, 16449958771, 16552913829, 16655149594, 16756665939, 16857462726, 16957539807,
  17056897021, 17155534193, 17253451134, 17350647640, 17447123491, 17542878449, 17637912293, 17732224821, 17825815849, 17918685208,
  18010832746, 18102258326, 18192961833, 18282943161, 18372202219, 18460738931, 18548553234, 18635645081, 18722014436, 18807661276,
  18892585592, 18976787386, 19060266672, 19143023474, 19225057829, 19306369783, 19386959393, 19466826726, 19545971857, 19624394871,
  19702095862, 19779074932, 19855332191, 19930867757, 20005681754, 20079774314, 20153145575, 20225795682, 20297724785, 20368933041,
  20439420610, 20509187658, 20578234355, 20646560875, 20714167396, 20781054100, 20847221177, 20912668828, 20977397257, 21041406668,
  21104697268, 21167269261, 21229122855, 21290258255, 21350675666, 21410375298, 21469357359, 21527622055, 21585169590, 21642000164,
  21698113975, 21753511217, 21808192082, 21862156757, 21915405426, 21967938266, 22019755451, 22070857148, 22121243520, 22170914724,
  22219870909, 22268112221, 22315638799, 22362450774, 22408548269, 22453931397, 22498600263, 22542554961, 22585795577, 22628322185,
  22670134848, 22711233617, 22751618532, 22791289621, 22830246898, 22868490364, 22906020007, 22942835801, 22978937704, 23014325657,
  23048999587, 23082959402, 23116204993, 23148736233, 23180552976, 23211655056, 23242042288, 23271714464, 23300671355, 23328912709,
  23356438251, 23383247681, 23409340673, 23434716875, 23459375908, 23483317363, 23506540803, 23529045759, 23550831732, 23571898187,
  23592244555, 23611870230, 23630774567, 23648956882, 23666416447, 23683152492, 23699164199, 23714450703, 23729011088, 23742844382,
  23755949556, 23768325522, 23779971126, 23790885145, 23801066283, 23810513166, 23819224335, 23827198238, 23834433225, 23840927534,
  23846679284, 23851686457, 23855946885, 23859458223, 23862217916, 23864228087, 23865490904, 23866008416, 23865782508, 23864815113,
  23863108127, 23860664129, 23857484338, 23853570579, 23848924643, 23843548281, 23837443208, 23830611101, 23823053600, 23814772308,
  23805768745, 23796044439, 23785600880, 23774439520, 23762561774, 23749969019, 23736662546, 23722643655, 23707913609, 23692473633,
  23676324912, 23659468543, 23641905634, 23623637254, 23604664433, 23584988161, 23564609389, 23543529028, 23521747947, 23499266924,
  23476086748, 23452208167, 23427631890, 23402358582, 23376388866, 23349724000, 23322365757, 23294314501, 23265570669, 23236134536,
  23206006335, 23175186371, 23143674785, 23111471672, 23078577812, 23044993201, 23010717787, 22975751470, 22940094102, 22903745485,
  22866705372, 22828973595, 22790549804, 22751433596, 22711624514, 22671122186, 22629926046, 22588035473, 22545449931, 22502168683,
  22458191375, 22413517295, 22368145520, 22322075065, 22275304880, 22227833851, 22179660957, 22130784949, 22081204506, 22030918238,
  21979924682, 21928222472, 21875809992, 21822685546, 21768847359, 21714293835, 21659023167, 21603033060, 21546321546, 21488886471,
  21430725411, 21371836160, 21312216065, 21251862767, 21190773353, 21128945095, 21066375064, 21003060194, 20938997321, 20874183117,
  20808614085, 20742286609, 20675196919, 20607341085, 20538715025, 20469314441, 20399135035, 20328172119, 20256420794, 20183875941,
  20110532206, 20036383982, 19961425400, 19885650300, 19809052220, 19731624369, 19653359689, 19574250624, 19494289199, 19413466987,
  19331775059, 19249203934, 19165743524, 19081383061, 18996111047, 18909915064, 18822781705, 18734696421, 18645643314, 18555604898,
  18464561732, 18372491972, 18279370707, 18185168241, 18090490126, 17995344285, 17899717339, 17803590304, 17706971121, 17609856909,
  17512338364, 17414241185, 17315645659, 17216548773, 17116947475, 17016838670, 16916219219, 16815085940, 16713435608, 16611259047,
  16508558845, 16405331634, 16301573996, 16197282464, 16092453519, 15987077398, 15881156674, 15774687666, 15667666648, 15560089812,
  15451946835, 15343240278, 15233966175, 15124120472, 15013699060, 14902697764, 14791112340, 14678938473, 14566164848, 14452793938,
  14338821205, 14224242030, 14109051714, 13993245474, 13876906217, 13760102321, 13642652448, 13524566210, 13405823328, 13286418302,
  13166360919, 13045630090, 12924220023, 12802219834, 12679528331, 12556139333, 12432046564, 12307243586, 12181723844, 12055480661,
  11928524334, 11800830700, 11672392638, 11543202832, 11413271837, 11282573973, 11151101449, 11018864974, 10885837610, 10752068550,
  10617510935, 10482136509, 10345936267, 10208900931, 10071021005, 9932307599, 9792729802, 9652277332, 9510939649, 9368705872,
  9225587313, 9081549958, 8936581950, 8790671101, 8643839153, 8496056956, 8347259127, 8197486215, 8046711746, 7894898606,
  7742072654, 7588173730, 7433237258, 7277188843, 7120049686, 6961790995, 6802391947, 6641836633, 6480100779, 6317158907,
  6152992121, 5987576786, 5820888402, 5652903245, 5483589004, 5312941643, 5140905831, 4967449739, 4792539809, 4616140307,
  4438213038, 4258718222, 4077612305, 3894849860, 3710381550, 3524165927, 3336131128, 3146215355, 2954351579, 2760466279,
  2564478764, 2366300610, 2165833255, 1962971139, 1757583167, 1549528374, 1338644658, 1124742433, 907599179, 686943234,
  462442821, 233677473, 0]

private def eVec130 : List Nat :=
[0, 9049037, 18067339, 27054645, 36010700, 44935247, 53828033, 62688808, 71517322, 80313330,
  89076585, 97806847, 106503875, 115167430, 123797277, 132393183, 140954916, 149482247, 157974948, 166432796,
  174855567, 183243041, 191595001, 199911230, 208191515, 216435644, 224643408, 232814601, 240949018, 249046456,
  257106716, 265129600, 273114911, 281062457, 288972047, 296843491, 304676604, 312471200, 320227099, 327944119,
  335622084, 343260817, 350860147, 358419901, 365939912, 373420013, 380860040, 388259831, 395619226, 402938068,
  410216201, 417453472, 424649730, 431804828, 438918617, 445990954, 453021697, 460010706, 466957843, 473862972,
  480725960, 487546675, 494324989, 501060774, 507753905, 514404260, 521011718, 527576160, 534097470, 540575533,
  547010237, 553401472, 559749130, 566053104, 572313291, 578529588, 584701895, 590830115, 596914152, 602953911,
  608949301, 614900231, 620806614, 626668363, 632485395, 638257628, 643984980, 649667375, 655304735, 660896987,
  666444057, 671945875, 677402373, 682813483, 688179140, 693499281, 698773846, 704002773, 709186006, 714323489,
  719415168, 724460990, 729460904, 734414863, 739322818, 744184725, 749000540, 753770221, 758493729, 763171024,
  767802070, 772386832, 776925276, 781417371, 785863087, 790262394, 794615267, 798921680, 803181609, 807395032,
  811561929, 815682281, 819756070, 823783281, 827763899, 831697911, 835585308, 839426083, 843220231, 846967751,
  850668646, 854322919, 857930576, 861491629, 865006088, 868473969, 871895289, 875270068, 878598328, 881880094,
  885115393, 888304253, 891446708, 894542791, 897592537, 900595986, 903553178, 906464155, 909328962, 912147647,
  914920257, 917646843, 920327458, 922962157, 925550997, 928094034, 930591331, 933042947, 935448948, 937809399,
  940124367, 942393919, 944618128, 946797065, 948930803, 951019418, 953062985, 955061585, 957015295, 958924197,
  960788373, 962607908, 964382886, 966113394, 967799519, 969441352, 971038981, 972592499, 974101999, 975567575,
  976989321, 978367333, 979701710, 980992550, 982239952, 983444017, 984604847, 985722543, 986797210, 987828953,
  988817876, 989764086, 990667690, 991528797, 992347515, 993123955, 993858227, 994550443, 995200714, 995809154,
  996375877, 996900997, 997384629, 997826890, 998227895, 998587762, 998906609, 999184555, 999421717, 999618217,
  999774174, 999889710, 999964944, 1000000000, 999995000, 999950066, 999865321, 999740891, 999576898, 999373469,
  999130726, 998848798, 998527808, 998167884, 997769152, 997331739, 996855773, 996341381, 995788691, 995197832,
  994568932, 993902121, 993197526, 992455279, 991675507, 990858342, 990003913, 989112351, 988183787, 987218350,
  986216172, 985177384, 984102117, 982990502, 981842671, 980658757, 979438889, 978183201, 976891824, 975564890,
  974202531, 972804880, 971372069, 969904230, 968401496, 966864134, 965292412, 963686593, 962046940, 960373714,
  958667171, 956927570, 955155163, 953350204, 951512943, 949643627, 947742505, 945809820, 943845815, 941850731,
  939824808, 937768282, 935681389, 933564362, 931417434, 929240834, 927034790, 924799529, 922535276, 920242254,
  917920684, 915570786, 913192777, 910786874, 908353291, 905892242, 903403937, 900888587, 898346399, 895777579,
  893182333, 890560864, 887913374, 885240062, 882541127, 879816768, 877067178, 874292552, 871493083, 868668962,
  865820378, 862947520, 860050574, 857129726, 854185159, 851217056, 848225599, 845210965, 842173335, 839112885,
  836029790, 832924224, 829796361, 826646372, 823474427, 820280695, 817065344, 813828539, 810570446, 807291229,
  803991051, 800670071, 797328452, 793966350, 790583924, 787181330, 783758723, 780316258, 776854086, 773372360,
  769871230, 766350846, 762811354, 759252903, 755675638, 752079703, 748465244, 744832401, 741181316, 737512131,
  733824983, 730120011, 726397353, 722657143, 718899519, 715124612, 711332556, 707523484, 703697525, 699854811,
  695995469, 692119628, 688227414, 684318954, 680394373, 676453794, 672497341, 668525135, 664537298, 660533950,
  656515211, 652481198, 648432030, 644367823, 640288692, 636194753, 632086119, 627962903, 623825217, 619673174,
  615506883, 611326453, 607131994, 602923614, 598701419, 594465516, 590216010, 585953006, 581676608, 577386919,
  573084041, 568768075, 564439123, 560097284, 555755445, 551413606, 547071767, 542729928, 538388089, 534046250,
  529704411, 525362572, 521020733, 516678894, 512337055, 507995216, 503653377, 499311538, 494969699, 490627860,
  486286021, 481944182, 477602343, 473260504, 468918665, 464576826, 460234987, 455893148, 451551309, 447209470,
  442867631, 438525792, 434183953, 429842114, 425500275, 421158436, 416816597, 412474758, 408132919, 403791080,
  399449241, 395107402, 390765563, 386423724, 382081885, 377740046, 373398207, 369056368, 364714529, 360372690,
  356030851, 351689012, 347347173, 343005334, 338663495, 334321656, 329979817, 325637978, 321296139, 316954300,
  312612461, 308270622, 303928783, 299586944, 295245105, 290903266, 286561427, 282219588, 277877749, 273535910,
  269194071, 264852232, 260510393, 256168554, 251826715, 247484876, 243143037, 238801198, 234459359, 230117520,
  225775680, 221433840, 217092000, 212750160, 208408320, 204066480, 199724640, 195382800, 191040960, 186699120,
  182357280, 178015440, 173673600, 169331760, 164989920, 160648080, 156306240, 151964400, 147622560, 143280720,
  138938880, 134597040, 130255200, 125913360, 121571520, 117229680, 112887840, 108546000, 104204160, 99862320,
  95520480, 91178640, 86836800, 82494960, 78153120, 73811280, 69469440, 65127600, 60785760, 56443920,
  52102080, 47760240, 43418400, 39076560, 34734720, 30392880, 26051040, 21709200, 17367360, 13025520,
  8683680, 4341840, 0]

private def u130 : List Nat :=
[0, 184952946, 369186449, 552700491, 735495051, 917570107, 1098925637, 1279561619, 1459478031, 1638674850,
  1817152054, 1994909620, 2171947526, 2348265751, 2523864273, 2698743070, 2872902122, 3046341409, 3219060912, 3391060612,
  3562340491, 3732900533, 3902740721, 4071861041, 4240261478, 4407942019, 4574902653, 4741143368, 4906664156, 5071465008,
  5235545917, 5398906877, 5561547884, 5723468934, 5884670026, 6045151160, 6204912337, 6363953559, 6522274831, 6679876158,
  6836757547, 6992919007, 7148360548, 7303082182, 7457083922, 7610365782, 7762927779, 7914769930, 8065892255, 8216294774,
  8365977508, 8514940481, 8663183718, 8810707244, 8957511087, 9103595275, 9248959837, 9393604804, 9537530207, 9680736079,
  9823222454, 9964989366, 10106036850, 10246364943, 10385973681, 10524863101, 10663033242, 10800484143, 10937215842, 11073228379,
  11208521793, 11343096125, 11476951414, 11610087700, 11742505023, 11874203423, 12005182939, 12135443609, 12264985473, 12393808568,
  12521912931, 12649298598, 12775965605, 12901913985, 13027143772, 13151654997, 13275447690, 13398521880, 13520877593, 13642514853,
  13763433683, 13883634103, 14003116131, 14121879782, 14239925068, 14357251998, 14473860578, 14589750811, 14704922696, 14819376228,
  14933111397, 15046128191, 15158426592, 15270006577, 15380868118, 15491011183, 15600435732, 15709141721, 15817129098, 15924397806,
  16030947780, 16136778948, 16241891230, 16346284537, 16449958773, 16552913831, 16655149596, 16756665941, 16857462728, 16957539809,
  17056897023, 17155534195, 17253451136, 17350647642, 17447123493, 17542878451, 17637912295, 17732224823, 17825815851, 17918685210,
  18010832748, 18102258328, 18192961835, 18282943163, 18372202221, 18460738933, 18548553236, 18635645083, 18722014438, 18807661278,
  18892585594, 18976787388, 19060266674, 19143023476, 19225057831, 19306369785, 19386959395, 19466826728, 19545971859, 19624394873,
  19702095864, 19779074934, 19855332193, 19930867759, 20005681756, 20079774316, 20153145577, 20225795684, 20297724787, 20368933043,
  20439420612, 20509187660, 20578234357, 20646560877, 20714167398, 20781054102, 20847221179, 20912668830, 20977397259, 21041406670,
  21104697270, 21167269263, 21229122857, 21290258257, 21350675668, 21410375300, 21469357361, 21527622057, 21585169592, 21642000166,
  21698113977, 21753511219, 21808192084, 21862156759, 21915405428, 21967938268, 22019755453, 22070857150, 22121243522, 22170914726,
  22219870911, 22268112223, 22315638801, 22362450776, 22408548271, 22453931399, 22498600265, 22542554963, 22585795579, 22628322187,
  22670134850, 22711233619, 22751618534, 22791289623, 22830246900, 22868490366, 22906020009, 22942835803, 22978937706, 23014325659,
  23048999589, 23082959404, 23116204995, 23148736235, 23180552978, 23211655058, 23242042290, 23271714466, 23300671357, 23328912711,
  23356438253, 23383247683, 23409340675, 23434716877, 23459375910, 23483317365, 23506540805, 23529045761, 23550831734, 23571898189,
  23592244557, 23611870232, 23630774569, 23648956884, 23666416449, 23683152494, 23699164201, 23714450705, 23729011090, 23742844384,
  23755949558, 23768325524, 23779971128, 23790885147, 23801066285, 23810513168, 23819224337, 23827198240, 23834433227, 23840927536,
  23846679286, 23851686459, 23855946887, 23859458225, 23862217918, 23864228089, 23865490906, 23866008418, 23865782510, 23864815115,
  23863108129, 23860664131, 23857484340, 23853570581, 23848924645, 23843548283, 23837443210, 23830611103, 23823053602, 23814772310,
  23805768747, 23796044441, 23785600882, 23774439522, 23762561776, 23749969021, 23736662548, 23722643657, 23707913611, 23692473635,
  23676324914, 23659468545, 23641905636, 23623637256, 23604664435, 23584988163, 23564609391, 23543529030, 23521747949, 23499266926,
  23476086750, 23452208169, 23427631892, 23402358584, 23376388868, 23349724002, 23322365759, 23294314503, 23265570671, 23236134538,
  23206006337, 23175186373, 23143674787, 23111471674, 23078577814, 23044993203, 23010717789, 22975751472, 22940094104, 22903745487,
  22866705374, 22828973597, 22790549806, 22751433598, 22711624516, 22671122188, 22629926048, 22588035475, 22545449933, 22502168685,
  22458191377, 22413517297, 22368145522, 22322075067, 22275304882, 22227833853, 22179660959, 22130784951, 22081204508, 22030918240,
  21979924684, 21928222474, 21875809994, 21822685548, 21768847361, 21714293837, 21659023169, 21603033062, 21546321548, 21488886473,
  21430725413, 21371836162, 21312216067, 21251862769, 21190773355, 21128945097, 21066375066, 21003060196, 20938997323, 20874183119,
  20808614087, 20742286611, 20675196921, 20607341087, 20538715027, 20469314443, 20399135037, 20328172121, 20256420796, 20183875943,
  20110532208, 20036383984, 19961425402, 19885650302, 19809052222, 19731624371, 19653359691, 19574250626, 19494289201, 19413466989,
  19331775061, 19249203936, 19165743526, 19081383063, 18996111049, 18909915066, 18822781707, 18734696423, 18645643316, 18555604900,
  18464561734, 18372491974, 18279370709, 18185168243, 18090490128, 17995344287, 17899717341, 17803590306, 17706971123, 17609856911,
  17512338366, 17414241187, 17315645661, 17216548775, 17116947477, 17016838672, 16916219221, 16815085941, 16713435609, 16611259048,
  16508558846, 16405331635, 16301573997, 16197282465, 16092453520, 15987077399, 15881156675, 15774687667, 15667666649, 15560089813,
  15451946836, 15343240279, 15233966176, 15124120473, 15013699061, 14902697765, 14791112341, 14678938474, 14566164849, 14452793939,
  14338821206, 14224242031, 14109051715, 13993245475, 13876906218, 13760102322, 13642652449, 13524566211, 13405823329, 13286418303,
  13166360920, 13045630091, 12924220024, 12802219835, 12679528332, 12556139334, 12432046565, 12307243587, 12181723845, 12055480662,
  11928524335, 11800830701, 11672392639, 11543202833, 11413271838, 11282573974, 11151101450, 11018864975, 10885837611, 10752068551,
  10617510936, 10482136510, 10345936268, 10208900932, 10071021006, 9932307600, 9792729803, 9652277333, 9510939650, 9368705873,
  9225587314, 9081549959, 8936581951, 8790671102, 8643839154, 8496056957, 8347259128, 8197486216, 8046711747, 7894898607,
  7742072655, 7588173731, 7433237259, 7277188844, 7120049687, 6961790996, 6802391948, 6641836634, 6480100780, 6317158908,
  6152992122, 5987576787, 5820888403, 5652903246, 5483589005, 5312941644, 5140905832, 4967449740, 4792539810, 4616140308,
  4438213039, 4258718223, 4077612306, 3894849861, 3710381551, 3524165928, 3336131129, 3146215356, 2954351580, 2760466280,
  2564478765, 2366300611, 2165833256, 1962971140, 1757583168, 1549528375, 1338644659, 1124742434, 907599180, 686943235,
  462442822, 233677474, 0]

private def c170_out : List Nat :=
[0, 155063018, 309524484, 463384236, 616642104, 769297909, 921351480, 1072802657, 1223651290, 1373897242,
  1523540384, 1672580597, 1821017768, 1968851794, 2116082580, 2262710039, 2408734090, 2554154662, 2698971690, 2843185116,
  2986794891, 3129800971, 3272203320, 3414001907, 3555196710, 3695787711, 3835774900, 3975158271, 4113937826, 4252113571,
  4389685520, 4526653691, 4663018109, 4798778804, 4933935809, 5068489165, 5202438915, 5335785108, 5468527797, 5600667040,
  5732202898, 5863135436, 5993464724, 6123190836, 6252313848, 6380833840, 6508750897, 6636065105, 6762776556, 6888885343,
  7014391561, 7139295309, 7263596691, 7387295811, 7510392775, 7632887691, 7754780670, 7876071824, 7996761268, 8116849117,
  8236335489, 8355220502, 8473504277, 8591186934, 8708268596, 8824749385, 8940629425, 9055908841, 9170587757, 9284666298,
  9398144589, 9511022755, 9623300921, 9734979212, 9846057752, 9956536665, 10066416074, 10175696101, 10284376868, 10392458495,
  10499941101, 10606824804, 10713109720, 10818795963, 10923883646, 11028372879, 11132263774, 11235556446, 11338251008, 11440347568,
  11541846232, 11642747103, 11743050280, 11842755859, 11941863931, 12040374587, 12138287914, 12235603993, 12332322902, 12428444713,
  12523969494, 12618897307, 12713228209, 12806962252, 12900099482, 12992639940, 13084583660, 13175930671, 13266680995, 13356834647,
  13446391637, 13535351968, 13623715637, 13711482634, 13798652941, 13885226531, 13971203369, 14056583413, 14141366611, 14225552903,
  14309142220, 14392134482, 14474529601, 14556327479, 14637528007, 14718131065, 14798136524, 14877544244, 14956354072, 15034565844,
  15112179384, 15189194502, 15265610997, 15341428653, 15416647241, 15491266518, 15565286226, 15638706093, 15711525831, 15783745135,
  15855363685, 15926381142, 15996797151, 16066611339, 16135823312, 16204432659, 16272438947, 16339841723, 16406640512, 16472834817,
  16538424117, 16603407866, 16667785493, 16731556401, 16794719963, 16857275525, 16919222402, 16980559878, 17041287202, 17101403589,
  17160908217, 17219800224, 17278078706, 17335742717, 17392791262, 17449223296, 17505037722, 17560233382, 17614809057, 17668763459,
  17722095223, 17774802900, 17826884946, 17878339709, 17929165405, 17979363453, 18028935254, 18077882552, 18126207241, 18173910650,
  18220994087, 18267458819, 18313306118, 18358537239, 18403153417, 18447155870, 18490545771, 18533324301, 18575492622, 18617051877,
  18658003192, 18698347647, 18738086276, 18777220150, 18815750374, 18853677926, 18891003738, 18927728834, 18963854191, 18999380795,
  19034309754, 19068641959, 19102378255, 19135519494, 19168066570, 19200020297, 19231381471, 19262150869, 19292329249, 19321917350,
  19350915921, 19379325691, 19407147340, 19434381529, 19461028929, 19487090192, 19512566012, 19537457001, 19561763656, 19585486517,
  19608626104, 19631183468, 19653158627, 19674552073, 19695364276, 19715595686, 19735246733, 19754317824, 19772809346, 19790721664,
  19808055088, 19824809940, 19840986522, 19856585113, 19871605970, 19886049328, 19899915362, 19913204263, 19925916199, 19938051313,
  19949609727, 19960591500, 19970996707, 19980825398, 19990077600, 19998753315, 20006852520, 20014375168, 20021321186, 20027690435,
  20033482793, 20038698109, 20043336208, 20047396888, 20050879920, 20053785563, 20056114477, 20057866252, 20059040537, 20059636864,
  20059654734, 20059093709, 20057953230, 20056232707, 20053932078, 20051050685, 20047587838, 20043542815, 20038914859, 20033703179,
  20027906950, 20021525412, 20014557668, 20007002783, 19998859786, 19990127772, 19980805692, 19970892455, 19960387042, 19949288280,
  19937595292, 19925306931, 19912421890, 19898938818, 19884856316, 19870172937, 19854887309, 19838997885, 19822503067, 19805401205,
  19787690594, 19769369605, 19750436419, 19730889158, 19710725883, 19689944794, 19668543931, 19646520959, 19623873797, 19600600219,
  19576697795, 19552164260, 19526997009, 19501193660, 19474751408, 19447667588, 19419939382, 19391563866, 19362538039, 19332858775,
  19302522815, 19271526810, 19239867290, 19207540662, 19174543213, 19140871062, 19106520327, 19071486823, 19035766202, 18999353944,
  18962245344, 18924435501, 18885919308, 18846691430, 18806746297, 18766078080, 18724680740, 18682547850, 18639672657, 18596048051,
  18551666532, 18506520166, 18460600546, 18413898731, 18366405210, 18318109754, 18269001361, 18219068137, 18168297136, 18116674170,
  18064183525, 18010807605, 17956526405, 17901315849, 17845717492, 17789729594, 17733411994, 17676791937, 17619775003, 17562359389,
  17504539006, 17446316280, 17387689351, 17328656338, 17269215342, 17209360054, 17149092926, 17088411998, 17027315287, 16965800792,
  16903861968, 16841492184, 16778698484, 16715487994, 16651840102, 16587747950, 16523228086, 16458273617, 16392887083, 16327090174,
  16260847114, 16194150759, 16127003600, 16059413066, 15991366951, 15922862825, 15853898219, 15784470656, 15714577617, 15644221655,
  15573400222, 15502105564, 15430335025, 15358091193, 15285371379, 15212183504, 15138514185, 15064344436, 14989682195, 14914524579,
  14838962280, 14762820995, 14686181007, 14609039302, 14531392823, 14453238473, 14374573110, 14295393549, 14215696561, 14135472967,
  14054725351, 13973450342, 13891644519, 13809304412, 13726426497, 13643001009, 13559030516, 13474511333, 13389439731, 13303811898,
  13217617507, 13130859114, 13043532750, 12955634356, 12867159819, 12778104959, 12688465529, 12598237208, 12507408676, 12415982402,
  12323953843, 12231318375, 12138071293, 12044207811, 11949810829, 11854948720, 11759440139, 11663294693, 11566492098, 11469026847,
  11370908721, 11272116626, 11172644762, 11072582239, 10971827858, 10870375431, 10768218675, 10665351145, 10561766278, 10457457388,
  10352434766, 10246674240, 10140168681, 10032910764, 9924911035, 9816143804, 9706601272, 9596294138, 9485195454, 9373354403,
  9260724114, 9147276322, 9033002009, 8917891886, 8801936445, 8685146783, 8567491975, 8448961727, 8329545485, 8209232353,
  8088033628, 7965915280, 7842865437, 7718871894, 7593956375, 7468089711, 7341206501, 7213347273, 7084485533, 6954584146,
  6823668947, 6691679753, 6558651963, 6424511155, 6289278503, 6152925186, 6015430351, 5876778056, 5736943993, 5595902649,
  5453635088, 5310117635, 5165325747, 5019235654, 4871814995, 4723059681, 4572914324, 4421347034, 4268324187, 4113809977,
  3957766132, 3800152787, 3640926294, 3480041125, 3317447828, 3153104831, 2986940131, 2818891770, 2648892541, 2476868718,
  2302739376, 2126415812, 1947799141, 1766783411, 1583237051, 1397018498, 1207964882, 1015885595, 820556683, 621704338,
  418993199, 211995638, 0]

private def c172_m0 : List Nat :=
[0, 152906262, 305219222, 456938759, 608064762, 758597130, 908535772, 1057880603, 1206631545, 1354788529,
  1502351492, 1649320379, 1795695141, 1941475736, 2086662129, 2231254291, 2375252200, 2518655840, 2661465200, 2803680276,
  2945301069, 3086327586, 3226759839, 3366597846, 3505841629, 3644491217, 3782546642, 3920007944, 4056875165, 4193148354,
  4328827562, 4463912846, 4598404267, 4732301888, 4865605778, 4998316009, 5130432656, 5261955797, 5392885515, 5523221896,
  5652965027, 5782115000, 5910671909, 6038635852, 6166006928, 6292785240, 6418970891, 6544563988, 6669564643, 6793972966,
  6917789069, 7041013067, 7163645075, 7285685211, 7407133593, 7527990341, 7648255577, 7767929422, 7887011999, 8005503431,
  8123403843, 8240713359, 8357432103, 8473560201, 8589097778, 8704044959, 8818401868, 8932168630, 9045345369, 9157932208,
  9269929270, 9381336676, 9492154547, 9602383003, 9712022163, 9821072144, 9929533061, 10037405028, 10144688157, 10251382558,
  10357488339, 10463005606, 10567934466, 10672275027, 10776027397, 10879191678, 10981767970, 11083756370, 11185156970, 11285969859,
  11386195121, 11485832841, 11584883097, 11683345964, 11781221511, 11878509803, 11975210899, 12071324854, 12166851717, 12261791531,
  12356144335, 12449910160, 12543089032, 12635680971, 12727685990, 12819104096, 12909935288, 13000179562, 13089836906, 13178907299,
  13267390715, 13355287117, 13442596462, 13529318698, 13615453764, 13701001590, 13785962097, 13870335197, 13954120793, 14037318776,
  14119929029, 14201951423, 14283385819, 14364232069, 14444490010, 14524159469, 14603240261, 14681732188, 14759635040, 14836948592,
  14913672607, 14989806834, 15065351006, 15140304844, 15214668050, 15288440314, 15361621307, 15434210683, 15506208081, 15577613119,
  15648425398, 15718644500, 15788269986, 15857301398, 15925738255, 15993580055, 16060826272, 16127476356, 16193529732, 16258985799,
  16323843928, 16388103461, 16451763711, 16514823961, 16577283459, 16639141419, 16700397019, 16761049399, 16821097656, 16880540846,
  16939377978, 16997608012, 17055229855, 17112242356, 17168644304, 17224434419, 17279611347, 17334173651, 17388119802, 17441448163,
  17494156970, 17546247590, 17597721373, 17648579650, 17698823735, 17748455282, 17797476093, 17845887412, 17893690465, 17940886435,
  17987476512, 18033461869, 18078843661, 18123623024, 18167801053, 18211378849, 18254357496, 18296738061, 18338521591, 18379709091,
  18420301520, 18460299874, 18499705183, 18538518352, 18576740241, 18614371801, 18651413937, 18687867564, 18723733718, 18759013220,
  18793706846, 18827815381, 18861339649, 18894280398, 18926638358, 18958414240, 18989608736, 19020222520, 19050256278, 19079710675,
  19108586328, 19136883835, 19164603806, 19191746832, 19218313545, 19244304497, 19269720126, 19294560913, 19318827321, 19342520336,
  19365639926, 19388186525, 19410160547, 19431562387, 19452392418, 19472650994, 19492338448, 19511455092, 19530001183, 19547976992,
  19565382768, 19582218739, 19598485111, 19614182070, 19629309742, 19643868269, 19657857769, 19671278339, 19684130053, 19696412924,
  19708126980, 19719272226, 19729848644, 19739856191, 19749294800, 19758164381, 19766464818, 19774195930, 19781357552, 19787949494,
  19793971539, 19799423444, 19804304941, 19808616244, 19812357964, 19815529654, 19818130925, 19820161273, 19821620165, 19822507128,
  19822821568, 19822562861, 19821730906, 19820325014, 19818344462, 19815788497, 19812656332, 19808947146, 19804660085, 19799794358,
  19794349040, 19788323169, 19781715747, 19774525841, 19766752376, 19758394237, 19749450378, 19739919602, 19729801005, 19719093417,
  19707795508, 19695905906, 19683423191, 19670345897, 19656672631, 19642401828, 19627531872, 19612061095, 19595987776, 19579310269,
  19562026741, 19544135299, 19525633991, 19506521002, 19486794359, 19466451719, 19445490989, 19423909935, 19401706118, 19378877264,
  19355420764, 19331334228, 19306614848, 19281259956, 19255266731, 19228632247, 19201353503, 19173427375, 19144850607, 19115619852,
  19085731646, 19055182402, 19023968416, 18992085816, 18959530730, 18926298986, 18892386252, 18857788024, 18822499616, 18786516148,
  18749832536, 18712443472, 18674343414, 18635526565, 18595986920, 18555718089, 18514713360, 18472965670, 18430467567, 18387211173,
  18343188139, 18298389591, 18252806089, 18206427484, 18159242862, 18111240427, 18062407343, 18012729545, 17962191460, 17910775655,
  17858462311, 17805227588, 17751608501, 17697603344, 17643210386, 17588427887, 17533315686, 17477901029, 17422089495, 17365879280,
  17309264297, 17252246970, 17194825440, 17136997826, 17078762229, 17020112341, 16961050613, 16901575084, 16841683773, 16781374678,
  16720641253, 16659476869, 16597888568, 16535883477, 16473440985, 16410554233, 16347239768, 16283490699, 16219309565, 16154718055,
  16089680394, 16024189438, 15958247679, 15891862544, 15825021828, 15757723101, 15689963895, 15621741732, 15553054092, 15483903530,
  15414287496, 15344198237, 15273633097, 15202594664, 15131080249, 15059097773, 14986633853, 14913669503, 14840212661, 14766260444,
  14691903545, 14616967660, 14541533072, 14465596766, 14389155687, 14312206736, 14234746772, 14156772610, 14078281021, 13999262826,
  13919720610, 13839651001, 13759050578, 13677915871, 13596243356, 13514023267, 13431258174, 13347944391, 13264078189, 13179655755,
  13094666764, 13009113771, 12922992807, 12836299812, 12749030674, 12661181214, 12572747183, 12483724261, 12394101129, 12303880255,
  12213057096, 12121627028, 12029585346, 11936927263, 11843735680, 11750078970, 11655775789, 11560835743, 11465238547, 11368978695,
  11272065969, 11174479273, 11076212808, 10977355684, 10877806702, 10777559674, 10676608317, 10574946186, 10472566718, 10369463228,
  10265646005, 10161090879, 10055790719, 9949738201, 9842943871, 9735382040, 9627044908, 9517943174, 9408049890, 9297414238,
  9185989349, 9073746956, 8960678042, 8846773318, 8732023276, 8616439013, 8499989605, 8382664757, 8264453914, 8145346182,
  8025352856, 7904439908, 7782595465, 7659807321, 7536097201, 7411435936, 7285758125, 7159104296, 7031447956, 6902751968,
  6773042169, 6642258375, 6510435985, 6377500577, 6243473325, 6108325408, 5972035973, 5834589077, 5695960413, 5556124468,
  5415062306, 5272750252, 5129163764, 4984279070, 4838063810, 4690513895, 4541573938, 4391212048, 4239394601, 4086085791,
  3931247346, 3774839400, 3616818306, 3457138536, 3295750639, 3132613042, 2967653741, 2800810780, 2632016951, 2461198528,
  2288274585, 2113156421, 1935745149, 1755934819, 1573593858, 1388580704, 1200732487, 1009858599, 815735087, 618088141,
  416582401, 210790239, 0]

private def c172_out : List Nat :=
[0, 152905392, 305217487, 456936162, 608061307, 758592822, 908530614, 1057874599, 1206624700, 1354780847,
  1502342977, 1649311035, 1795684972, 1941464747, 2086650324, 2231241674, 2375238775, 2518641611, 2661450172, 2803664453,
  2945284455, 3086310185, 3226741656, 3366578885, 3505821895, 3644470714, 3782525375, 3919985916, 4056852382, 4193124819,
  4328803280, 4463887822, 4598378504, 4732275392, 4865578553, 4998288059, 5130403985, 5261926411, 5392855418, 5523191092,
  5652933521, 5782082796, 5910639012, 6038602266, 6165972658, 6292750290, 6418935266, 6544527693, 6669527682, 6793935343,
  6917750789, 7040974134, 7163605494, 7285644987, 7407092731, 7527948845, 7648213451, 7767886671, 7886968628, 8005459445,
  8123359246, 8240668155, 8357386298, 8473513799, 8589050784, 8703997377, 8818353703, 8932119887, 9045296052, 9157882322,
  9269878819, 9381285665, 9492102981, 9602330887, 9711969501, 9821018941, 9929479321, 10037350756, 10144633358, 10251327236,
  10357432499, 10462949253, 10567877604, 10672217661, 10775969531, 10879133317, 10981709119, 11083697033, 11185097152, 11285909565,
  11386134356, 11485771609, 11584821403, 11683283812, 11781158906, 11878446750, 11975147403, 12071260919, 12166787348, 12261726733,
  12356079112, 12449844516, 12543022972, 12635614499, 12727619111, 12819036815, 12909867610, 13000111491, 13089768446, 13178838456,
  13267321493, 13355217521, 13442526496, 13529248366, 13615383071, 13700930541, 13785890697, 13870263450, 13954048703, 14037246349,
  14119856269, 14201878334, 14283312406, 14364158336, 14444415962, 14524085111, 14603165597, 14681657222, 14759559776, 14836873035,
  14913596762, 14989730705, 15065274598, 15140228161, 15214591097, 15288363095, 15361543826, 15434132946, 15506130091, 15577534881,
  15648346917, 15718565780, 15788191032, 15857222214, 15925658845, 15993500424, 16060746424, 16127396296, 16193449464, 16258905327,
  16323763256, 16388022594, 16451682653, 16514742716, 16577202031, 16639059813, 16700315240, 16760967450, 16821015542, 16880458571,
  16939295547, 16997525429, 17055147124, 17112159482, 17168561290, 17224351270, 17279528067, 17334090244, 17388036272, 17441364515,
  17494073208, 17546163718, 17597637395, 17648495570, 17698739557, 17748371010, 17797391732, 17845802966, 17893605938, 17940801831,
  17987391835, 18033377122, 18078758848, 18123538150, 18167716121, 18211293863, 18254272460, 18296652978, 18338436466, 18379623927,
  18420216321, 18460214643, 18499619924, 18538433069, 18576654938, 18614286481, 18651328604, 18687782221, 18723648369, 18758927869,
  18793621496, 18827730035, 18861254311, 18894195071, 18926553046, 18958328946, 18989523464, 19020137274, 19050171060, 19079625489,
  19108501177, 19136798723, 19164518736, 19191661807, 19218228568, 19244219572, 19269635256, 19294476102, 19318742571, 19342435650,
  19365555307, 19388101976, 19410076072, 19431477989, 19452308100, 19472566759, 19492254299, 19511371032, 19529917215, 19547893119,
  19565298993, 19582135065, 19598401541, 19614098606, 19629226388, 19643785027, 19657774642, 19671195330, 19684047165, 19696330160,
  19708044343, 19719189719, 19729766269, 19739773951, 19749212698, 19758082419, 19766382999, 19774114257, 19781276027, 19787868120,
  19793890318, 19799342379, 19804224035, 19808535499, 19812277383, 19815449239, 19818050679, 19820081199, 19821540265, 19822427404,
  19822742023, 19822483498, 19821651727, 19820246021, 19818265658, 19815709884, 19812577913, 19808868923, 19804582060, 19799716534,
  19794271420, 19788245755, 19781638540, 19774448844, 19766675591, 19758317666, 19749374024, 19739843467, 19729725092, 19719017727,
  19707720044, 19695830670, 19683348186, 19670271125, 19656598094, 19642327527, 19627457810, 19611987274, 19595914198, 19579236937,
  19561953656, 19544062463, 19525561406, 19506448671, 19486722284, 19466379902, 19445419432, 19423838639, 19401635085, 19378806497,
  19355350264, 19331263998, 19306544890, 19281190271, 19255197321, 19228563114, 19201284650, 19173358803, 19144782317, 19115551847,
  19085663928, 19055114973, 19023901277, 18992018969, 18959464177, 18926232729, 18892320292, 18857722363, 18822434256, 18786451091,
  18749767784, 18712379027, 18674279277, 18635462738, 18595923404, 18555654886, 18514650472, 18472903098, 18430405313, 18387149239,
  18343126527, 18298328302, 18252745124, 18206366845, 18159182551, 18111180446, 18062347693, 18012670228, 17962132477, 17910717007,
  17858404001, 17805169617, 17751550869, 17697546051, 17643153432, 17588371272, 17533259410, 17477845092, 17422033897, 17365824021,
  17309209377, 17252192389, 17194771198, 17136943924, 17078708666, 17020059117, 16960997728, 16901522538, 16841631566, 16781322810,
  16720589724, 16659425679, 16597837717, 16535832965, 16473390812, 16410504399, 16347190273, 16283441543, 16219260748, 16154669577,
  16089632255, 16024141638, 15958200218, 15891815422, 15824975045, 15757676657, 15689917790, 15621695966, 15553008665, 15483858442,
  15414242747, 15344153827, 15273589026, 15202550932, 15131036856, 15059054719, 14986591138, 14913627127, 14840170624, 14766218746,
  14691862186, 14616926640, 14541492391, 14465556424, 14389115684, 14312167072, 14234707447, 14156733624, 14078242374, 13999224518,
  13919682641, 13839613371, 13759013287, 13677878919, 13596206743, 13513986993, 13431222239, 13347908795, 13264042932, 13179620837,
  13094632185, 13009079531, 12922958906, 12836266250, 12748997451, 12661148330, 12572714638, 12483692055, 12394069262, 12303848727,
  12213025907, 12121596178, 12029554835, 11936897091, 11843705847, 11750049476, 11655746634, 11560806927, 11465210070, 11368950557,
  11272038170, 11174451813, 11076185687, 10977328902, 10877780259, 10777533570, 10676582552, 10574920760, 10472541631, 10369438480,
  10265621596, 10161066809, 10055766988, 9949714809, 9842920818, 9735359326, 9627022533, 9517921138, 9408028193, 9297392880,
  9185968330, 9073726276, 8960657701, 8846753316, 8732003613, 8616419689, 8499970620, 8382646111, 8264435607, 8145328214,
  8025335227, 7904422618, 7782578514, 7659790709, 7536080928, 7411420002, 7285742530, 7159089040, 7031433039, 6902737390,
  6773027930, 6642244475, 6510422424, 6377487355, 6243460442, 6108312864, 5972023768, 5834577211, 5695948886, 5556113280,
  5415051457, 5272739742, 5129153593, 4984269238, 4838054317, 4690504741, 4541565123, 4391203572, 4239386464, 4086077993,
  3931239887, 3774832280, 3616811525, 3457132094, 3295744536, 3132607278, 2967648316, 2800805694, 2632012204, 2461194120,
  2288270516, 2113152691, 1935741758, 1755931767, 1573591145, 1388578330, 1200730453, 1009856904, 815733731, 618087124,
  416581723, 210789900, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 512 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 382 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 93286737 94009890 1000000 tailC_130_1024 382 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 243456989434 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    243456989434 * 723153 ^ 80 ≤ 2 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 512, (runPrimalTours 512 130 1024 80 (gsInitList180 512)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 512) (b := 130) (epsP := 1024) (s_sub_b := 382) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 93286737) (bp := 94009890) (p := 723153) (q := 1000000)
    (D := 1000000000) (A := 243456989434) (B := 2) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 512 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 342) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 512 172 44000 14 c170_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 340) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 512 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 340) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 512 172 44000 25 c170_out = c172_out := by
  have ha0 : runPrimalTours 512 172 44000 14 c170_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 512 172 44000 25 c170_out = c172_out :=
    (congrArg (fun t => runPrimalTours 512 172 44000 t c170_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 512 172 44000 14 11 c170_out).trans
        ((congrArg (runPrimalTours 512 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 512 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 512 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 152905391 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 512 W14_D_FIN W14_EPS_172 (runCone 512 w14OuterCone c172_out) = 152905391 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 152905391 D24 (952911 * 952911) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 512 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 512 512 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 512 512 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 512, (gsSchedUQ24_180 512 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 512 w14OuterStages = (runPrimalTours 512 172 W14_EPS_172 25 (runPrimalTours 512 170 W14_EPS_172 7 (runPrimalTours 512 130 W14_EPS_PRE 80 (gsInitList180 512)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 512 w14OuterStages = (runPrimalTours 512 172 44000 25 (runPrimalTours 512 170 44000 7 (runPrimalTours 512 130 1024 80 (gsInitList180 512)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 512, (runPrimalTours 512 170 44000 7 (runPrimalTours 512 130 1024 80 (gsInitList180 512))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 512 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 512) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 512) (le_refl 512)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 512) (le_refl 512)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 152905391 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 512 W14_D_FIN W14_EPS_172
            (runCone 512 w14OuterCone (gsSchedUQ24_180 512 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 512 W14_D_FIN W14_EPS_172 (runCone 512 w14OuterCone c172_out) := hmono_n
      _ = 152905391 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((152905391 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((952911 * 952911 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
