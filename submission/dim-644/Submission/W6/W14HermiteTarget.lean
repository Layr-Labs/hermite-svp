import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 644` Hermite Multiplier (`gamma = 3018027 / 10000 = 301.802700`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x1 -> 170x9 -> 171x3 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `191588191` (`gamma_exact = 301.802562 <= 301.802700`).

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
def W14_GAMMA_NUM : Nat := 3018027
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 9 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 16 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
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
[0, 1624145984, 3243240192, 4857282624, 6466273280, 8070212160, 9669099264, 11262934592, 12851718144, 14435449920,
  16014129920, 17587758144, 19156334592, 20719859264, 22278332160, 23831753280, 25380122624, 26923440192, 28461705984, 29994920000,
  31523082240, 33046192704, 34564251392, 36077258304, 37585213440, 39088116800, 40585968384, 42078768192, 43566516224, 45049212480,
  46526856960, 47999449664, 49466990592, 50929479744, 52386917120, 53839302720, 55286636544, 56728918592, 58166148864, 59598327360,
  61025454080, 62447529024, 63864552192, 65276523584, 66683443200, 68085311040, 69482127104, 70873891392, 72260603904, 73642264640,
  75018873600, 76390430784, 77756936192, 79118389824, 80474791680, 81826141760, 83172440064, 84513686592, 85849881344, 87181024320,
  88507115520, 89828154944, 91144142592, 92455078464, 93760962560, 95061794880, 96357575424, 97648304192, 98933981184, 100214606400,
  101490179840, 102760701504, 104026171392, 105286589504, 106541955840, 107792270400, 109037533184, 110277744192, 111512903424, 112743010880,
  113968066560, 115188070464, 116403022592, 117612922944, 118817771520, 120017568320, 121212313344, 122402006592, 123586648064, 124766237760,
  125940775680, 127110261824, 128274696192, 129434078784, 130588409600, 131737688640, 132881915904, 134021091392, 135155215104, 136284287040,
  137408307200, 138527275584, 139641192192, 140750057024, 141853870080, 142952631360, 144046340864, 145134998592, 146218604544, 147297158720,
  148370661120, 149439111744, 150502510592, 151560857664, 152614152960, 153662396480, 154705588224, 155743728192, 156776816384, 157804852800,
  158827837440, 159845770304, 160858651392, 161866480704, 162869258240, 163866984000, 164859657984, 165847280192, 166829850624, 167807369280,
  168779836160, 169747251264, 170709614592, 171666926144, 172619185920, 173566393920, 174508550144, 175445654592, 176377707264, 177304708160,
  178226657280, 179143554624, 180055400192, 180962193984, 181863936000, 182760626240, 183652264704, 184538851392, 185420386304, 186296869440,
  187168300800, 188034680384, 188896008192, 189752284224, 190603508480, 191449680960, 192290801664, 193126870592, 193957887744, 194783853120,
  195604766720, 196420628544, 197231438592, 198037196864, 198837903360, 199633558080, 200424161024, 201209712192, 201990211584, 202765659200,
  203536055040, 204301399104, 205061691392, 205816931904, 206567120640, 207312257600, 208052342784, 208787376192, 209517357824, 210242287680,
  210962165760, 211676992064, 212386766592, 213091489344, 213791160320, 214485779520, 215175346944, 215859862592, 216539326464, 217213738560,
  217883098880, 218547407424, 219206664192, 219860869184, 220510022400, 221154123840, 221793173504, 222427171392, 223056117504, 223680011840,
  224298854400, 224912645184, 225521384192, 226125071424, 226723706880, 227317290560, 227905822464, 228489302592, 229067730944, 229641107520,
  230209432320, 230772705344, 231330926592, 231884096064, 232432213760, 232975279680, 233513293824, 234046256192, 234574166784, 235097025600,
  235614832640, 236127587904, 236635291392, 237137943104, 237635543040, 238128091200, 238615587584, 239098032192, 239575425024, 240047766080,
  240515055360, 240977292864, 241434478592, 241886612544, 242333694720, 242775725120, 243212703744, 243644630592, 244071505664, 244493328960,
  244910100480, 245321820224, 245728488192, 246130104384, 246526668800, 246918181440, 247304642304, 247686051392, 248062408704, 248433714240,
  248799968000, 249161169984, 249517320192, 249868418624, 250214465280, 250555460160, 250891403264, 251222294592, 251548134144, 251868921920,
  252184657920, 252495342144, 252800974592, 253101555264, 253397084160, 253687561280, 253972986624, 254253360192, 254528681984, 254798952000,
  255064170240, 255324336704, 255579451392, 255829514304, 256074525440, 256314484800, 256549392384, 256779248192, 257004052224, 257223804480,
  257438504960, 257648153664, 257852750592, 258052295744, 258246789120, 258436230720, 258620620544, 258799958592, 258974244864, 259143479360,
  259307662080, 259466793024, 259620872192, 259769899584, 259913875200, 260052799040, 260186671104, 260315491392, 260439259904, 260557976640,
  260671641600, 260780254784, 260883816192, 260982325824, 261075783680, 261164189760, 261247544064, 261325846592, 261399097344, 261467296320,
  261530443520, 261588538944, 261641582592, 261689574464, 261732514560, 261770402880, 261803239424, 261831024192, 261853757184, 261871438400,
  261884067840, 261891645504, 261894171392, 261891645504, 261884067840, 261871438400, 261853757184, 261831024192, 261803239424, 261770402880,
  261732514560, 261689574464, 261641582592, 261588538944, 261530443520, 261467296320, 261399097344, 261325846592, 261247544064, 261164189760,
  261075783680, 260982325824, 260883816192, 260780254784, 260671641600, 260557976640, 260439259904, 260315491392, 260186671104, 260052799040,
  259913875200, 259769899584, 259620872192, 259466793024, 259307662080, 259143479360, 258974244864, 258799958592, 258620620544, 258436230720,
  258246789120, 258052295744, 257852750592, 257648153664, 257438504960, 257223804480, 257004052224, 256779248192, 256549392384, 256314484800,
  256074525440, 255829514304, 255579451392, 255324336704, 255064170240, 254798952000, 254528681984, 254253360192, 253972986624, 253687561280,
  253397084160, 253101555264, 252800974592, 252495342144, 252184657920, 251868921920, 251548134144, 251222294592, 250891403264, 250555460160,
  250214465280, 249868418624, 249517320192, 249161169984, 248799968000, 248433714240, 248062408704, 247686051392, 247304642304, 246918181440,
  246526668800, 246130104384, 245728488192, 245321820224, 244910100480, 244493328960, 244071505664, 243644630592, 243212703744, 242775725120,
  242333694720, 241886612544, 241434478592, 240977292864, 240515055360, 240047766080, 239575425024, 239098032192, 238615587584, 238128091200,
  237635543040, 237137943104, 236635291392, 236127587904, 235614832640, 235097025600, 234574166784, 234046256192, 233513293824, 232975279680,
  232432213760, 231884096064, 231330926592, 230772705344, 230209432320, 229641107520, 229067730944, 228489302592, 227905822464, 227317290560,
  226723706880, 226125071424, 225521384192, 224912645184, 224298854400, 223680011840, 223056117504, 222427171392, 221793173504, 221154123840,
  220510022400, 219860869184, 219206664192, 218547407424, 217883098880, 217213738560, 216539326464, 215859862592, 215175346944, 214485779520,
  213791160320, 213091489344, 212386766592, 211676992064, 210962165760, 210242287680, 209517357824, 208787376192, 208052342784, 207312257600,
  206567120640, 205816931904, 205061691392, 204301399104, 203536055040, 202765659200, 201990211584, 201209712192, 200424161024, 199633558080,
  198837903360, 198037196864, 197231438592, 196420628544, 195604766720, 194783853120, 193957887744, 193126870592, 192290801664, 191449680960,
  190603508480, 189752284224, 188896008192, 188034680384, 187168300800, 186296869440, 185420386304, 184538851392, 183652264704, 182760626240,
  181863936000, 180962193984, 180055400192, 179143554624, 178226657280, 177304708160, 176377707264, 175445654592, 174508550144, 173566393920,
  172619185920, 171666926144, 170709614592, 169747251264, 168779836160, 167807369280, 166829850624, 165847280192, 164859657984, 163866984000,
  162869258240, 161866480704, 160858651392, 159845770304, 158827837440, 157804852800, 156776816384, 155743728192, 154705588224, 153662396480,
  152614152960, 151560857664, 150502510592, 149439111744, 148370661120, 147297158720, 146218604544, 145134998592, 144046340864, 142952631360,
  141853870080, 140750057024, 139641192192, 138527275584, 137408307200, 136284287040, 135155215104, 134021091392, 132881915904, 131737688640,
  130588409600, 129434078784, 128274696192, 127110261824, 125940775680, 124766237760, 123586648064, 122402006592, 121212313344, 120017568320,
  118817771520, 117612922944, 116403022592, 115188070464, 113968066560, 112743010880, 111512903424, 110277744192, 109037533184, 107792270400,
  106541955840, 105286589504, 104026171392, 102760701504, 101490179840, 100214606400, 98933981184, 97648304192, 96357575424, 95061794880,
  93760962560, 92455078464, 91144142592, 89828154944, 88507115520, 87181024320, 85849881344, 84513686592, 83172440064, 81826141760,
  80474791680, 79118389824, 77756936192, 76390430784, 75018873600, 73642264640, 72260603904, 70873891392, 69482127104, 68085311040,
  66683443200, 65276523584, 63864552192, 62447529024, 61025454080, 59598327360, 58166148864, 56728918592, 55286636544, 53839302720,
  52386917120, 50929479744, 49466990592, 47999449664, 46526856960, 45049212480, 43566516224, 42078768192, 40585968384, 39088116800,
  37585213440, 36077258304, 34564251392, 33046192704, 31523082240, 29994920000, 28461705984, 26923440192, 25380122624, 23831753280,
  22278332160, 20719859264, 19156334592, 17587758144, 16014129920, 14435449920, 12851718144, 11262934592, 9669099264, 8070212160,
  6466273280, 4857282624, 3243240192, 1624145984, 0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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

private def tailC_171_44000 : List Nat :=
[50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983,
  49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834,
  48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652,
  47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646,
  46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553,
  45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610,
  44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092,
  42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552,
  41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523,
  39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290,
  37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725,
  35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760,
  33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114,
  30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643,
  26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115,
  21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384,
  14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 232206982, 463694494, 694462538, 924511113, 1153840220, 1382449859, 1610340029, 1837510731, 2063961964,
  2289693727, 2514706020, 2738998841, 2962572190, 3185426065, 3407560465, 3628975388, 3849670833, 4069646798, 4288903280,
  4507440278, 4725257789, 4942355810, 5158734339, 5374393374, 5589332912, 5803552949, 6017053483, 6229834511, 6441896030,
  6653238037, 6863860528, 7073763500, 7282946950, 7491410875, 7699155271, 7906180136, 8112485465, 8318071256, 8522937505,
  8727084209, 8930511366, 9133218972, 9335207024, 9536475519, 9737024454, 9936853827, 10135963635, 10334353876, 10532024547,
  10728975646, 10925207172, 11120719122, 11315511495, 11509584290, 11702937505, 11895571139, 12087485192, 12278679663, 12469154551,
  12658909857, 12847945581, 13036261723, 13223858283, 13410735263, 13596892664, 13782330487, 13967048734, 14151047407, 14334326508,
  14516886040, 14698726005, 14879846407, 15060247249, 15239928535, 15418890269, 15597132455, 15774655097, 15951458200, 16127541769,
  16302905810, 16477550328, 16651475329, 16824680819, 16997166804, 17168933291, 17339980286, 17510307797, 17679915830, 17848804393,
  18016973493, 18184423137, 18351153334, 18517164091, 18682455416, 18847027317, 19010879803, 19174012881, 19336426559, 19498120846,
  19659095749, 19819351277, 19978887437, 20137704237, 20295801685, 20453179788, 20609838553, 20765777987, 20920998097, 21075498889,
  21229280368, 21382342540, 21534685410, 21686308983, 21837213262, 21987398250, 22136863950, 22285610363, 22433637490, 22580945331,
  22727533885, 22873403150, 23018553123, 23162983800, 23306695174, 23449687239, 23591959986, 23733513404, 23874347482, 24014462205,
  24153857559, 24292533528, 24430490094, 24567727238, 24704244941, 24840043182, 24975121941, 25109481196, 25243120925, 25376041106,
  25508241717, 25639722735, 25770484138, 25900525903, 26029848008, 26158450432, 26286333153, 26413496149, 26539939400, 26665662886,
  26790666588, 26914950487, 27038514565, 27161358806, 27283483193, 27404887712, 27525572348, 27645537088, 27764781921, 27883306835,
  28001111822, 28118196873, 28234561981, 28350207140, 28465132346, 28579337595, 28692822886, 28805588219, 28917633595, 29028959016,
  29139564487, 29249450013, 29358615601, 29467061260, 29574787000, 29681792833, 29788078772, 29893644831, 29998491027, 30102617377,
  30206023901, 30308710619, 30410677552, 30511924724, 30612452160, 30712259885, 30811347927, 30909716314, 31007365075, 31104294241,
  31200503843, 31295993914, 31390764488, 31484815599, 31578147282, 31670759573, 31762652510, 31853826129, 31944280469, 32034015569,
  32123031467, 32211328203, 32298905816, 32385764347, 32471903835, 32557324320, 32642025842, 32726008441, 32809272156, 32891817025,
  32973643088, 33054750382, 33135138944, 33214808810, 33293760016, 33371992595, 33449506581, 33526302005, 33602378897, 33677737286,
  33752377198, 33826298657, 33899501686, 33971986305, 34043752532, 34114800382, 34185129867, 34254740996, 34323633775, 34391808207,
  34459264291, 34526002022, 34592021391, 34657322384, 34721904984, 34785769168, 34848914908, 34911342172, 34973050920, 35034041108,
  35094312684, 35153865591, 35212699764, 35270815131, 35328211612, 35384889118, 35440847553, 35496086810, 35550606774, 35604407318,
  35657488304, 35709849584, 35761490997, 35812412368, 35862613508, 35912094213, 35960854263, 36008893420, 36056211463, 36102808190,
  36148683417, 36193836975, 36238268712, 36281978491, 36324966197, 36367231724, 36408774981, 36449595892, 36489694394, 36529070440,
  36567723994, 36605655033, 36642863548, 36679349541, 36715113026, 36750154027, 36784472581, 36818068734, 36850942543, 36883094075,
  36914523405, 36945230618, 36975215808, 37004479077, 37033020535, 37060840300, 37087938496, 37114315255, 37139970715, 37164905021,
  37189118323, 37212610778, 37235382546, 37257433793, 37278764689, 37299375408, 37319266128, 37338437031, 37356888307, 37374620157,
  37391632785, 37407926395, 37423501194, 37438357386, 37452495179, 37465914778, 37478616388, 37490600219, 37501866479, 37512415374,
  37522247108, 37531361881, 37539759891, 37547441332, 37554406396, 37560655270, 37566188138, 37571005177, 37575106561, 37578492457,
  37581163028, 37583118431, 37584358815, 37584884326, 37584695103, 37583791277, 37582172971, 37579840298, 37576793363, 37573032260,
  37568557075, 37563367882, 37557464744, 37550847712, 37543516826, 37535472114, 37526713590, 37517241255, 37507055097, 37496155090,
  37484541192, 37472213344, 37459171473, 37445415487, 37430945277, 37415760716, 37399861658, 37383247937, 37365919368, 37347875743,
  37329116833, 37309642386, 37289452127, 37268545756, 37246922947, 37224583348, 37201526580, 37177752234, 37153259873, 37128049028,
  37102119200, 37075469854, 37048100421, 37020010295, 36991198831, 36961665345, 36931409109, 36900429353, 36868725259, 36836295962,
  36803140546, 36769258039, 36734647412, 36699307577, 36663237380, 36626435598, 36588900935, 36550632017, 36511627385, 36471885487,
  36431404673, 36390183181, 36348219130, 36305510502, 36262055129, 36217850666, 36172894558, 36127188928, 36080735945, 36033537656,
  35985595947, 35936912751, 35887489964, 35837330165, 35786434573, 35734805014, 35682443277, 35629351114, 35575530240, 35520982332,
  35465709030, 35409711937, 35352992573, 35295552466, 35237393106, 35178515945, 35118922398, 35058613842, 34997591568, 34935856876,
  34873411030, 34810255253, 34746390731, 34681818561, 34616539851, 34550555670, 34483867048, 34416474975, 34348380402, 34279584240,
  34210087358, 34139890534, 34068994557, 33997400175, 33925108097, 33852118988, 33778433471, 33704052804, 33628978760, 33553211703,
  33476752070, 33399600136, 33321756134, 33243220369, 33163992982, 33084074068, 33003464407, 32922163995, 32840172780, 32757490663,
  32674117494, 32590053076, 32505297162, 32419849584, 32333709992, 32246877983, 32159353100, 32071134971, 31982223031, 31892616657,
  31802315314, 31711318265, 31619625156, 31527235275, 31434147699, 31340361443, 31245875457, 31150688627, 31054799932, 30958208123,
  30860911879, 30762909810, 30664200453, 30564782442, 30464654161, 30363813914, 30262259926, 30159990601, 30057004132, 29953298224,
  29848870909, 29743720033, 29637843172, 29531238120, 29423902224, 29315833125, 29207027910, 29097483851, 28987198019, 28876167348,
  28764388674, 28651858669, 28538573836, 28424530559, 28309725068, 28194153433, 28077811572, 27960695187, 27842799980, 27724121263,
  27604654137, 27484393483, 27363333947, 27241469922, 27118795539, 26995304638, 26870990757, 26745847105, 26619866624, 26493041758,
  26365364532, 26236826519, 26107418790, 25977131864, 25845955653, 25713879389, 25580891574, 25446979790, 25312130630, 25176329545,
  25039560637, 24901806420, 24763047453, 24623261892, 24482424826, 24340506559, 24198112643, 24055251001, 23911908254, 23768065418,
  23623730434, 23478900421, 23333666075, 23187853095, 23041541768, 22894729081, 22747411982, 22599587376, 22451252124, 22302403045,
  22153036912, 22003144550, 21852728547, 21701785535, 21550312096, 21398304763, 21245760017, 21092668095, 20939031570, 20784846761,
  20630109942, 20474817305, 20318958527, 20162536169, 20005546266, 19847984762, 19689847549, 19531130452, 19371829227, 19211939559,
  19051450133, 18890363422, 18728674888, 18566379912, 18403473795, 18239951754, 18075896696, 17911376999, 17746211325, 17580409286,
  17413950603, 17246829776, 17079056592, 16910609963, 16741484095, 16571768105, 16401360801, 16230256002, 16058447432, 15885928654,
  15712693111, 15538734127, 15364061999, 15188652564, 15012498701, 14835593094, 14657946298, 14479532633, 14300344308, 14120392032,
  13939648867, 13758164006, 13575890590, 13392800363, 13208884320, 13024133183, 12838537456, 12652108249, 12464814651, 12276646381,
  12087592897, 11897643320, 11706808960, 11515055804, 11322371996, 11128745347, 10934197598, 10738699600, 10542185970, 10344697257,
  10146206987, 9946678046, 9746136293, 9544521568, 9341869295, 9138105079, 8933250121, 8727275629, 8520160780, 8311889665,
  8102438010, 7891780337, 7679897750, 7466766614, 7252362429, 7036661471, 6819631429, 6601268267, 6381516654, 6160344761,
  5937719030, 5713603727, 5487960657, 5260750040, 5031928322, 4801450076, 4569265965, 4335334541, 4099583942, 3861952368,
  3622372791, 3380771690, 3137068375, 2891174420, 2642991264, 2392413347, 2139309574, 1883538981, 1624939464, 1363321438,
  1098462383, 830090637, 557874423, 281393274, 0]

private def eVec130 : List Nat :=
[0, 6667617, 13321076, 19960242, 26584982, 33195161, 39790647, 46371306, 52937007, 59487619,
  66023011, 72543053, 79047616, 85536571, 92009791, 98467147, 104908514, 111333766, 117742776, 124135421,
  130511576, 136871118, 143213924, 149539872, 155848842, 162140712, 168415362, 174672673, 180912527, 187134805,
  193339390, 199526165, 205695016, 211845825, 217978480, 224092866, 230188870, 236266379, 242325283, 248365469,
  254386827, 260389249, 266372624, 272336845, 278281804, 284207394, 290113509, 296000045, 301866895, 307713956,
  313541126, 319348300, 325135378, 330902258, 336648841, 342375025, 348080713, 353765806, 359430207, 365073818,
  370696544, 376298289, 381878959, 387438460, 392976699, 398493583, 403989021, 409462921, 414915193, 420345749,
  425754498, 431141353, 436506228, 441849034, 447169686, 452468100, 457744191, 462997874, 468229068, 473437690,
  478623659, 483786893, 488927314, 494044841, 499139396, 504210902, 509259282, 514284458, 519286356, 524264901,
  529220018, 534151635, 539059678, 543944077, 548804759, 553641654, 558454693, 563243806, 568008926, 572749984,
  577466915, 582159652, 586828130, 591472284, 596092051, 600687367, 605258170, 609804398, 614325991, 618822887,
  623295029, 627742356, 632164811, 636562337, 640934877, 645282375, 649604775, 653902025, 658174069, 662420855,
  666642330, 670838443, 675009143, 679154380, 683274105, 687368268, 691436821, 695479718, 699496911, 703488355,
  707454005, 711393815, 715307742, 719195744, 723057777, 726893800, 730703773, 734487654, 738245405, 741976987,
  745682361, 749361492, 753014341, 756640874, 760241056, 763814851, 767362227, 770883152, 774377592, 777845516,
  781286895, 784701698, 788089896, 791451461, 794786366, 798094583, 801376087, 804630853, 807858855, 811060070,
  814234475, 817382048, 820502767, 823596611, 826663560, 829703595, 832716698, 835702850, 838662034, 841594234,
  844499435, 847377621, 850228778, 853052892, 855849952, 858619945, 861362859, 864078684, 866767411, 869429030,
  872063532, 874670910, 877251158, 879804268, 882330235, 884829054, 887300721, 889745232, 892162586, 894552778,
  896915809, 899251677, 901560382, 903841925, 906096307, 908323529, 910523596, 912696509, 914842273, 916960892,
  919052372, 921116718, 923153937, 925164036, 927147023, 929102907, 931031695, 932933399, 934808028, 936655594,
  938476107, 940269580, 942036026, 943775459, 945487891, 947173338, 948831815, 950463338, 952067922, 953645585,
  955196345, 956720219, 958217226, 959687385, 961130717, 962547240, 963936977, 965299948, 966636176, 967945683,
  969228492, 970484626, 971714111, 972916969, 974093227, 975242910, 976366044, 977462656, 978532773, 979576423,
  980593634, 981584434, 982548852, 983486919, 984398664, 985284118, 986143312, 986976277, 987783046, 988563650,
  989318123, 990046497, 990748807, 991425087, 992075372, 992699695, 993298094, 993870603, 994417260, 994938102,
  995433168, 995902499, 996346134, 996764115, 997156484, 997523286, 997864563, 998180361, 998470726, 998735704,
  998975342, 999189689, 999378794, 999542706, 999681476, 999795154, 999883793, 999947444, 999986162, 1000000000,
  999989012, 999953254, 999892781, 999807649, 999697916, 999563639, 999404875, 999221685, 999014126, 998782259,
  998526144, 998245841, 997941412, 997612918, 997260422, 996883987, 996483675, 996059550, 995611677, 995140119,
  994644942, 994126210, 993583990, 993018347, 992429348, 991817060, 991181549, 990522883, 989841131, 989136360,
  988408638, 987658035, 986884619, 986088460, 985269628, 984428192, 983564222, 982677790, 981768965, 980837818,
  979884422, 978908846, 977911164, 976891446, 975849764, 974786192, 973700800, 972593663, 971464852, 970314441,
  969142502, 967949109, 966734335, 965498254, 964240939, 962962465, 961662905, 960342333, 959000823, 957638449,
  956255287, 954851410, 953426893, 951981810, 950516236, 949030246, 947523914, 945997317, 944450527, 942883621,
  941296673, 939689758, 938062952, 936416329, 934749965, 933063934, 931358313, 929633175, 927888597, 926124652,
  924341418, 922538968, 920717377, 918876722, 917017076, 915138515, 913241114, 911324949, 909390093, 907436622,
  905464610, 903474133, 901465265, 899438081, 897392656, 895329063, 893247379, 891147676, 889030030, 886894514,
  884741204, 882570172, 880381493, 878175241, 875951490, 873710314, 871451786, 869176039, 866883207, 864573420,
  862246809, 859903503, 857543632, 855167321, 852774698, 850365889, 847941017, 845500206, 843043579, 840571257,
  838083362, 835580013, 833061329, 830527427, 827978426, 825414440, 822835586, 820241978, 817633728, 815010951,
  812373757, 809722258, 807056563, 804376782, 801683023, 798975394, 796254001, 793518950, 790770346, 788008294,
  785232896, 782444256, 779642476, 776827656, 773999897, 771159299, 768305959, 765439977, 762561449, 759670472,
  756767141, 753851553, 750923800, 747983977, 745032176, 742068490, 739093009, 736105826, 733107029, 730096708,
  727074952, 724041848, 720997484, 717941947, 714875323, 711797696, 708709151, 705609773, 702499645, 699378849,
  696247468, 693105583, 689953274, 686790622, 683617707, 680434607, 677241401, 674038166, 670824980, 667601919,
  664369060, 661126476, 657874245, 654612438, 651341131, 648060396, 644770306, 641470933, 638162348, 634844622,
  631517825, 628182027, 624837298, 621483706, 618121319, 614750204, 611370430, 607982063, 604585168, 601179812,
  597766059, 594343974, 590913621, 587475063, 584028365, 580573588, 577110795, 573640047, 570161405, 566674930,
  563180683, 559678723, 556169110, 552651902, 549127157, 545594935, 542055292, 538508285, 534953971, 531392407,
  527823647, 524247748, 520664765, 517074751, 513477760, 509873848, 506263066, 502645468, 499021106, 495390031,
  491752297, 488107954, 484457052, 480799642, 477135775, 473465500, 469795225, 466124950, 462454675, 458784400,
  455114125, 451443850, 447773575, 444103300, 440433025, 436762750, 433092475, 429422200, 425751925, 422081650,
  418411375, 414741100, 411070825, 407400550, 403730275, 400060000, 396389725, 392719450, 389049175, 385378900,
  381708625, 378038350, 374368075, 370697800, 367027525, 363357250, 359686975, 356016700, 352346425, 348676150,
  345005875, 341335600, 337665325, 333995050, 330324775, 326654500, 322984225, 319313950, 315643675, 311973400,
  308303125, 304632850, 300962575, 297292300, 293622025, 289951750, 286281475, 282611200, 278940925, 275270650,
  271600375, 267930100, 264259825, 260589550, 256919275, 253249000, 249578725, 245908450, 242238175, 238567900,
  234897625, 231227350, 227557075, 223886800, 220216525, 216546250, 212875975, 209205700, 205535425, 201865150,
  198194875, 194524600, 190854325, 187184050, 183513775, 179843500, 176173225, 172502950, 168832675, 165162400,
  161492125, 157821850, 154151575, 150481300, 146811025, 143140750, 139470475, 135800200, 132129925, 128459650,
  124789375, 121119100, 117448825, 113778550, 110108275, 106438000, 102767725, 99097450, 95427175, 91756900,
  88086624, 84416348, 80746072, 77075796, 73405520, 69735244, 66064968, 62394692, 58724416, 55054140,
  51383864, 47713588, 44043312, 40373036, 36702760, 33032484, 29362208, 25691932, 22021656, 18351380,
  14681104, 11010828, 7340552, 3670276, 0]

private def u130 : List Nat :=
[0, 232206983, 463694495, 694462539, 924511114, 1153840221, 1382449860, 1610340030, 1837510732, 2063961965,
  2289693728, 2514706021, 2738998842, 2962572191, 3185426066, 3407560466, 3628975390, 3849670835, 4069646800, 4288903282,
  4507440280, 4725257791, 4942355812, 5158734341, 5374393376, 5589332914, 5803552951, 6017053485, 6229834513, 6441896032,
  6653238039, 6863860530, 7073763503, 7282946953, 7491410878, 7699155274, 7906180139, 8112485468, 8318071259, 8522937508,
  8727084212, 8930511369, 9133218975, 9335207027, 9536475522, 9737024457, 9936853830, 10135963638, 10334353880, 10532024551,
  10728975650, 10925207176, 11120719126, 11315511499, 11509584294, 11702937509, 11895571143, 12087485196, 12278679667, 12469154555,
  12658909861, 12847945585, 13036261727, 13223858287, 13410735267, 13596892668, 13782330492, 13967048739, 14151047412, 14334326513,
  14516886045, 14698726010, 14879846412, 15060247254, 15239928540, 15418890274, 15597132460, 15774655102, 15951458205, 16127541774,
  16302905815, 16477550333, 16651475334, 16824680824, 16997166809, 17168933297, 17339980292, 17510307803, 17679915836, 17848804399,
  18016973499, 18184423143, 18351153340, 18517164097, 18682455422, 18847027323, 19010879809, 19174012887, 19336426565, 19498120852,
  19659095755, 19819351283, 19978887443, 20137704243, 20295801691, 20453179795, 20609838560, 20765777994, 20920998104, 21075498896,
  21229280375, 21382342547, 21534685417, 21686308990, 21837213269, 21987398257, 22136863957, 22285610370, 22433637497, 22580945338,
  22727533892, 22873403157, 23018553130, 23162983807, 23306695181, 23449687246, 23591959993, 23733513411, 23874347489, 24014462213,
  24153857567, 24292533536, 24430490102, 24567727246, 24704244949, 24840043190, 24975121949, 25109481204, 25243120933, 25376041114,
  25508241725, 25639722743, 25770484146, 25900525911, 26029848016, 26158450440, 26286333161, 26413496157, 26539939408, 26665662894,
  26790666596, 26914950495, 27038514573, 27161358814, 27283483201, 27404887720, 27525572357, 27645537097, 27764781930, 27883306844,
  28001111831, 28118196882, 28234561990, 28350207149, 28465132355, 28579337604, 28692822895, 28805588228, 28917633604, 29028959025,
  29139564496, 29249450022, 29358615610, 29467061269, 29574787009, 29681792842, 29788078781, 29893644840, 29998491036, 30102617386,
  30206023910, 30308710628, 30410677561, 30511924733, 30612452169, 30712259894, 30811347936, 30909716323, 31007365084, 31104294250,
  31200503852, 31295993923, 31390764498, 31484815609, 31578147292, 31670759583, 31762652520, 31853826139, 31944280479, 32034015579,
  32123031477, 32211328213, 32298905826, 32385764357, 32471903845, 32557324330, 32642025852, 32726008451, 32809272166, 32891817035,
  32973643098, 33054750392, 33135138954, 33214808820, 33293760026, 33371992605, 33449506591, 33526302015, 33602378907, 33677737296,
  33752377208, 33826298667, 33899501696, 33971986315, 34043752542, 34114800392, 34185129877, 34254741006, 34323633785, 34391808217,
  34459264301, 34526002032, 34592021401, 34657322394, 34721904994, 34785769178, 34848914918, 34911342182, 34973050930, 35034041118,
  35094312694, 35153865601, 35212699774, 35270815141, 35328211622, 35384889128, 35440847563, 35496086820, 35550606784, 35604407328,
  35657488314, 35709849594, 35761491007, 35812412378, 35862613518, 35912094223, 35960854273, 36008893430, 36056211473, 36102808200,
  36148683427, 36193836985, 36238268722, 36281978501, 36324966207, 36367231734, 36408774991, 36449595902, 36489694404, 36529070450,
  36567724004, 36605655043, 36642863558, 36679349551, 36715113036, 36750154037, 36784472591, 36818068744, 36850942553, 36883094085,
  36914523415, 36945230628, 36975215818, 37004479087, 37033020545, 37060840310, 37087938506, 37114315265, 37139970725, 37164905031,
  37189118333, 37212610788, 37235382556, 37257433803, 37278764699, 37299375418, 37319266138, 37338437041, 37356888317, 37374620167,
  37391632795, 37407926405, 37423501204, 37438357396, 37452495189, 37465914788, 37478616398, 37490600229, 37501866489, 37512415384,
  37522247118, 37531361891, 37539759901, 37547441342, 37554406406, 37560655280, 37566188148, 37571005187, 37575106571, 37578492467,
  37581163038, 37583118441, 37584358825, 37584884336, 37584695113, 37583791287, 37582172981, 37579840308, 37576793373, 37573032270,
  37568557085, 37563367892, 37557464754, 37550847722, 37543516836, 37535472124, 37526713600, 37517241265, 37507055107, 37496155100,
  37484541202, 37472213354, 37459171483, 37445415497, 37430945287, 37415760726, 37399861668, 37383247947, 37365919378, 37347875753,
  37329116843, 37309642396, 37289452137, 37268545766, 37246922957, 37224583358, 37201526590, 37177752244, 37153259883, 37128049038,
  37102119210, 37075469864, 37048100431, 37020010305, 36991198841, 36961665355, 36931409119, 36900429363, 36868725269, 36836295972,
  36803140556, 36769258049, 36734647422, 36699307586, 36663237389, 36626435607, 36588900944, 36550632026, 36511627394, 36471885496,
  36431404682, 36390183190, 36348219139, 36305510511, 36262055138, 36217850675, 36172894567, 36127188937, 36080735954, 36033537665,
  35985595956, 35936912760, 35887489973, 35837330174, 35786434582, 35734805023, 35682443286, 35629351123, 35575530249, 35520982341,
  35465709039, 35409711946, 35352992582, 35295552475, 35237393115, 35178515954, 35118922407, 35058613851, 34997591577, 34935856885,
  34873411039, 34810255262, 34746390740, 34681818570, 34616539860, 34550555678, 34483867056, 34416474983, 34348380410, 34279584248,
  34210087366, 34139890542, 34068994565, 33997400183, 33925108105, 33852118996, 33778433479, 33704052812, 33628978768, 33553211711,
  33476752078, 33399600144, 33321756142, 33243220377, 33163992990, 33084074076, 33003464415, 32922164003, 32840172788, 32757490671,
  32674117502, 32590053084, 32505297170, 32419849592, 32333710000, 32246877991, 32159353108, 32071134979, 31982223039, 31892616664,
  31802315321, 31711318272, 31619625163, 31527235282, 31434147706, 31340361450, 31245875464, 31150688634, 31054799939, 30958208130,
  30860911886, 30762909817, 30664200460, 30564782449, 30464654168, 30363813921, 30262259933, 30159990608, 30057004139, 29953298231,
  29848870916, 29743720040, 29637843179, 29531238127, 29423902231, 29315833132, 29207027917, 29097483858, 28987198026, 28876167355,
  28764388680, 28651858675, 28538573842, 28424530565, 28309725074, 28194153439, 28077811578, 27960695193, 27842799986, 27724121269,
  27604654143, 27484393489, 27363333953, 27241469928, 27118795545, 26995304644, 26870990763, 26745847111, 26619866630, 26493041764,
  26365364538, 26236826525, 26107418796, 25977131870, 25845955659, 25713879395, 25580891580, 25446979796, 25312130635, 25176329550,
  25039560642, 24901806425, 24763047458, 24623261897, 24482424831, 24340506564, 24198112648, 24055251006, 23911908259, 23768065423,
  23623730439, 23478900426, 23333666080, 23187853100, 23041541773, 22894729086, 22747411987, 22599587381, 22451252129, 22302403050,
  22153036917, 22003144555, 21852728552, 21701785540, 21550312101, 21398304768, 21245760021, 21092668099, 20939031574, 20784846765,
  20630109946, 20474817309, 20318958531, 20162536173, 20005546270, 19847984766, 19689847553, 19531130456, 19371829231, 19211939563,
  19051450137, 18890363426, 18728674892, 18566379916, 18403473799, 18239951758, 18075896700, 17911377003, 17746211329, 17580409290,
  17413950607, 17246829780, 17079056596, 16910609966, 16741484098, 16571768108, 16401360804, 16230256005, 16058447435, 15885928657,
  15712693114, 15538734130, 15364062002, 15188652567, 15012498704, 14835593097, 14657946301, 14479532636, 14300344311, 14120392035,
  13939648870, 13758164009, 13575890593, 13392800366, 13208884323, 13024133186, 12838537459, 12652108252, 12464814654, 12276646384,
  12087592899, 11897643322, 11706808962, 11515055806, 11322371998, 11128745349, 10934197600, 10738699602, 10542185972, 10344697259,
  10146206989, 9946678048, 9746136295, 9544521570, 9341869297, 9138105081, 8933250123, 8727275631, 8520160782, 8311889667,
  8102438012, 7891780339, 7679897752, 7466766616, 7252362431, 7036661473, 6819631431, 6601268268, 6381516655, 6160344762,
  5937719031, 5713603728, 5487960658, 5260750041, 5031928323, 4801450077, 4569265966, 4335334542, 4099583943, 3861952369,
  3622372792, 3380771691, 3137068376, 2891174421, 2642991265, 2392413348, 2139309575, 1883538982, 1624939465, 1363321439,
  1098462384, 830090638, 557874424, 281393275, 0]

private def c169_out : List Nat :=
[0, 222095577, 443531449, 664307260, 884422655, 1103877283, 1322670793, 1540802837, 1758273070, 1975081148,
  2191226730, 2406709476, 2621529049, 2835685114, 3049177338, 3262005390, 3474168942, 3685667666, 3896501238, 4106669336,
  4316171639, 4525007829, 4733177589, 4940680606, 5147516567, 5353685162, 5559186083, 5764019024, 5968183681, 6171679751,
  6374506936, 6576664937, 6778153458, 6978972205, 7179120886, 7378599211, 7577406892, 7775543643, 7973009179, 8169803219,
  8365925482, 8561375689, 8756153564, 8950258832, 9143691220, 9336450457, 9528536274, 9719948403, 9910686578, 10100750536,
  10290140014, 10478854752, 10666894491, 10854258974, 11040947945, 11226961151, 11412298339, 11596959259, 11780943662, 11964251300,
  12146881927, 12328835298, 12510111171, 12690709303, 12870629454, 13049871385, 13228434859, 13406319639, 13583525490, 13760052177,
  13935899468, 14111067131, 14285554936, 14459362653, 14632490053, 14804936908, 14976702992, 15147788078, 15318191942, 15487914358,
  15656955103, 15825313953, 15992990686, 16159985079, 16326296910, 16491925957, 16656871999, 16821134814, 16984714180, 17147609876,
  17309821681, 17471349373, 17632192731, 17792351534, 17951825561, 18110614593, 18268718410, 18426136793, 18582869525, 18738916388,
  18894277166, 19048951644, 19202939607, 19356240843, 19508855140, 19660782287, 19812022075, 19962574296, 20112438744, 20261615214,
  20410103503, 20557903409, 20705014731, 20851437272, 20997170834, 21142215223, 21286570245, 21430235710, 21573211427, 21715497210,
  21857092873, 21997998232, 22138213105, 22277737313, 22416570678, 22554713025, 22692164180, 22828923971, 22964992229, 23100368787,
  23235053479, 23369046143, 23502346617, 23634954743, 23766870364, 23898093325, 24028623475, 24158460663, 24287604741, 24416055563,
  24543812985, 24670876866, 24797247065, 24922923445, 25047905871, 25172194208, 25295788324, 25418688090, 25540893377, 25662404059,
  25783220011, 25903341111, 26022767238, 26141498271, 26259534094, 26376874589, 26493519642, 26609469140, 26724722970, 26839281022,
  26953143187, 27066309356, 27178779422, 27290553280, 27401630824, 27512011950, 27621696556, 27730684538, 27838975796, 27946570228,
  28053467733, 28159668211, 28265171563, 28369977689, 28474086489, 28577497865, 28680211716, 28782227944, 28883546448, 28984167128,
  29084089884, 29183314614, 29281841216, 29379669587, 29476799623, 29573231218, 29668964266, 29763998660, 29858334290, 29951971044,
  30044908809, 30137147470, 30228686909, 30319527006, 30409667638, 30499108680, 30587850003, 30675891475, 30763232961, 30849874321,
  30935815412, 31021056087, 31105596193, 31189435574, 31272574067, 31355011505, 31436747714, 31517782515, 31598115721, 31677747140,
  31756676570, 31834903803, 31912428622, 31989250800, 32065370101, 32140786278, 32215499073, 32289508215, 32362813421, 32435414421,
  32507310959, 32578502794, 32648989697, 32718771452, 32787847854, 32856218717, 32923883861, 32990843119, 33057096336, 33122643367,
  33187484079, 33251618350, 33315046067, 33377767128, 33439781441, 33501088923, 33561689501, 33621583110, 33680769694, 33739249207,
  33797021608, 33854086867, 33910444959, 33966095869, 34021039587, 34075276110, 34128805443, 34181627595, 34233742583, 34285150428,
  34335851158, 34385844806, 34435131410, 34483711011, 34531583656, 34578749396, 34625208285, 34670960381, 34716005745, 34760344446,
  34803976563, 34846902176, 34889121367, 34930634220, 34971440820, 35011541252, 35050935602, 35089623957, 35127606406, 35164883039,
  35201453946, 35237319213, 35272478927, 35306933173, 35340682034, 35373725590, 35406063921, 35437697102, 35468625205, 35498848301,
  35528366456, 35557179732, 35585288188, 35612691878, 35639390853, 35665385160, 35690674840, 35715259929, 35739140456, 35762316442,
  35784787903, 35806554848, 35827617277, 35847975182, 35867628547, 35886577348, 35904821551, 35922361112, 35939195978, 35955326085,
  35970751360, 35985471717, 35999487058, 36012797274, 36025402241, 36037301823, 36048495870, 36058984217, 36068766685, 36077843079,
  36086213188, 36093876783, 36100833619, 36107083433, 36112625941, 36117460841, 36121587810, 36125006503, 36127716553, 36129717571,
  36131009144, 36131590834, 36131462176, 36130622678, 36129071818, 36126809046, 36123833779, 36120145402, 36115743265, 36110626681,
  36104794926, 36098247235, 36090982802, 36083000773, 36074300249, 36064880279, 36054739858, 36043877923, 36032293350, 36019984947,
  36006951451, 35993191519, 35978703724, 35963486541, 35947538342, 35930857378, 35913441762, 35895289444, 35876401969, 35856780919,
  35836427788, 35815343948, 35793530812, 35770989765, 35747722722, 35723730555, 35699014606, 35673576191, 35647416601, 35620537099,
  35592938924, 35564623288, 35535591377, 35505844316, 35475383237, 35444209247, 35412323426, 35379726827, 35346420476, 35312405334,
  35277682374, 35242252539, 35206116745, 35169275881, 35131730769, 35093482242, 35054531103, 35014878127, 34974524061, 34933469622,
  34891715498, 34849262347, 34806110757, 34762261326, 34717714622, 34672471183, 34626531515, 34579896093, 34532565880, 34484542238,
  34435825448, 34386415846, 34336313646, 34285519028, 34234032229, 34181853360, 34128982497, 34075420243, 34021166598, 33966221526,
  33910584954, 33854256772, 33797236830, 33739524941, 33681120980, 33622024678, 33562235728, 33501753780, 33440578549, 33378709600,
  33316146453, 33252888696, 33188935759, 33124287367, 33058942969, 32992901850, 32926163246, 32858726343, 32790590275, 32721754248,
  32652217289, 32581978369, 32511036404, 32439390252, 32367038845, 32293980918, 32220215146, 32145740138, 32070554640, 31994657234,
  31918046123, 31840719760, 31762676450, 31683914291, 31604431542, 31524226119, 31443296158, 31361639367, 31279253593, 31196136525,
  31112285742, 31027698744, 30942372902, 30856305452, 30769493533, 30681934163, 30593624232, 30504560508, 30414739587, 30324158061,
  30232812215, 30140698168, 30047811862, 29954149053, 29859705296, 29764475936, 29668456089, 29571640630, 29474024173, 29375601119,
  29276365476, 29176310922, 29075430776, 28973717962, 28871164967, 28767763801, 28663505937, 28558382273, 28452382988, 28345497482,
  28237714260, 28129020773, 28019403229, 27908846311, 27797332829, 27684843207, 27571354155, 27457475562, 27343267267, 27228756516,
  27113848888, 26998542580, 26882831503, 26766718082, 26650200458, 26533276751, 26415945060, 26298199078, 26180041256, 26061469633,
  25942482228, 25823077039, 25703247520, 25582987042, 25462302647, 25341201462, 25219662876, 25097680030, 24975269471, 24852424308,
  24729147080, 24605459476, 24481325721, 24356738671, 24231700818, 24106219589, 23980282779, 23853887958, 23727032658, 23599714401,
  23471930667, 23343684011, 23214971883, 23085786530, 22956125296, 22825990769, 22695380261, 22564301691, 22432741678, 22300681234,
  22168128299, 22035079988, 21901626995, 21767595016, 21633064334, 21498031934, 21362494761, 21226449716, 21089893658, 20952823402,
  20815235719, 20677121430, 20538483120, 20399317417, 20259620900, 20119390099, 19978621490, 19837305307, 19695444120, 19553034243,
  19410071947, 19266553419, 19122468334, 18977819247, 18832602189, 18686813101, 18540447870, 18393502316, 18245972191, 18097853175,
  17949133949, 17799816981, 17649897728, 17499371566, 17348233790, 17196479613, 17044191936, 16891439132, 16738039857, 16584003717,
  16429310427, 16273954482, 16117945662, 15961262873, 15803900314, 15645947097, 15487302021, 15327958899, 15167911448, 15007153223,
  14845677661, 14683478077, 14520564760, 14356913540, 14192517287, 14027368676, 13861478252, 13694820327, 13527387101, 13359189273,
  13190199895, 13020468149, 12849947166, 12678608679, 12506443672, 12333442855, 12159596719, 11984916362, 11809370860, 11632949918,
  11455642981, 11277439155, 11098349736, 10918340694, 10737400157, 10555515919, 10372709705, 10188952347, 10004178442, 9818428519,
  9631676085, 9443884003, 9255078110, 9065198222, 8874279738, 8682248236, 8489124890, 8294880879, 8099495350, 7902952361,
  7705227604, 7506295565, 7306137310, 7104729163, 6902046581, 6698065793, 6492754440, 6286108431, 6078072380, 5868614396,
  5657700855, 5445295951, 5231361412, 5015857372, 4798740184, 4579964320, 4359480329, 4137246638, 3913191243, 3687252188,
  3459362265, 3229447748, 2997427711, 2763213453, 2526706087, 2287799663, 2046362608, 1802253360, 1555309050, 1305339068,
  1052119462, 795376422, 534774588, 269886332, 0]

private def c170_out : List Nat :=
[0, 194719505, 388837646, 582354385, 775269685, 967583510, 1159295824, 1350406593, 1540915782, 1730823359,
  1920129291, 2108833546, 2296936094, 2484436905, 2671335950, 2857633200, 3043328628, 3228422208, 3412913914, 3596803721,
  3780091605, 3962777544, 4144861515, 4326343497, 4507223470, 4687501415, 4867177313, 5046251147, 5224722900, 5402592557,
  5579860103, 5756525524, 5932588807, 6108049939, 6282908910, 6457165709, 6630820327, 6803872756, 6976322987, 7148171014,
  7319416831, 7490060433, 7660101815, 7829540974, 7998377907, 8166612612, 8334245088, 8501275334, 8667703351, 8833529140,
  8998752702, 9163374040, 9327393158, 9490810059, 9653624747, 9815837228, 9977447508, 10138455593, 10298861489, 10458665205,
  10617866748, 10776466127, 10934463351, 11091858429, 11248651371, 11404842187, 11560430888, 11715417484, 11869801987, 12023584407,
  12176764756, 12329343045, 12481319286, 12632693491, 12783465671, 12933635838, 13083204004, 13232170180, 13380534378, 13528296609,
  13675456884, 13822015213, 13967971607, 14113326075, 14258078627, 14402229272, 14545778019, 14688724875, 14831069848, 14972812943,
  15113954167, 15254493524, 15394431018, 15533766651, 15672500426, 15810632343, 15948162401, 16085090599, 16221416934, 16357141401,
  16492263993, 16626784704, 16760703523, 16894020440, 17026735441, 17158848512, 17290359636, 17421268793, 17551575963, 17681281121,
  17810384241, 17938885295, 18066784251, 18194081075, 18320775730, 18446868175, 18572358367, 18697246259, 18821531801, 18945214939,
  19068295615, 19190773767, 19312649329, 19433922231, 19554592398, 19674659750, 19794124202, 19912985664, 20031244040, 20148899229,
  20265951123, 20382399608, 20498244562, 20613485858, 20728123360, 20842156924, 20955586396, 21068411615, 21180632427, 21292248688,
  21403260265, 21513667038, 21623468895, 21732665732, 21841257454, 21949243974, 22056625212, 22163401097, 22269571564, 22375136558,
  22480096029, 22584449935, 22688198242, 22791340921, 22893877951, 22995809317, 23097135011, 23197855031, 23297969380, 23397478068,
  23496381110, 23594678528, 23692370349, 23789456606, 23885937337, 23981812586, 24077082401, 24171746836, 24265805948, 24359259799,
  24452108456, 24544351990, 24635990475, 24727023990, 24817452617, 24907276443, 24996495557, 25085110053, 25173120027, 25260525579,
  25347326812, 25433523832, 25519116746, 25604105666, 25688490708, 25772271987, 25855449622, 25938023733, 26019994442, 26101361873,
  26182126151, 26262287405, 26341845763, 26420801355, 26499154312, 26576904766, 26654052851, 26730598701, 26806542450, 26881884233,
  26956624186, 27030762444, 27104299143, 27177234418, 27249568405, 27321301239, 27392433054, 27462963985, 27532894164, 27602223724,
  27670952797, 27739081513, 27806610000, 27873538386, 27939866796, 28005595355, 28070724185, 28135253406, 28199183139, 28262513508,
  28325244635, 28387376638, 28448909632, 28509843728, 28570179035, 28629915657, 28689053695, 28747593248, 28805534412, 28862877277,
  28919621929, 28975768448, 29031316911, 29086267388, 29140619945, 29194374643, 29247531535, 29300090670, 29352052091, 29403415834,
  29454181929, 29504350400, 29553921264, 29602894532, 29651270209, 29699048292, 29746228771, 29792811626, 29838796830, 29884184348,
  29928974137, 29973166143, 30016760304, 30059756547, 30102154792, 30143954947, 30185156911, 30225760571, 30265765805, 30305172480,
  30343980449, 30382189555, 30419799629, 30456810488, 30493221936, 30529033765, 30564245753, 30598857663, 30632869243, 30666280228,
  30699090335, 30731299267, 30762906709, 30793912329, 30824315778, 30854116688, 30883314673, 30911909326, 30939900221, 30967286911,
  30994068927, 31020245777, 31045816946, 31070781894, 31095140056, 31118890839, 31142033624, 31164567761, 31186492571, 31207807343,
  31228511332, 31248603758, 31268083804, 31286950614, 31305203290, 31322840890, 31339862424, 31356266853, 31372053084, 31387219966,
  31401766283, 31415690752, 31428992014, 31441668625, 31453719046, 31465141629, 31475934595, 31486099366, 31495637346, 31504550283,
  31512840074, 31520508051, 31527555526, 31533983768, 31539794052, 31544987637, 31549565761, 31553529644, 31556880463, 31559619401,
  31561747624, 31563266278, 31564176491, 31564479347, 31564175882, 31563267170, 31561754320, 31559638312, 31556920081, 31553600654,
  31549681010, 31545162139, 31540045151, 31534330941, 31528020355, 31521114249, 31513613519, 31505518982, 31496831437, 31487551664,
  31477680423, 31467218455, 31456166512, 31444525326, 31432295580, 31419477936, 31406073069, 31392081633, 31377504326, 31362341761,
  31346594437, 31330262898, 31313347666, 31295849793, 31277769302, 31259106686, 31239862418, 31220036950, 31199630713, 31178644118,
  31157077554, 31134931389, 31112205935, 31088901516, 31065018436, 31040556977, 31015517398, 30989899936, 30963704769, 30936932090,
  30909582068, 30881654850, 30853150559, 30824069257, 30794411021, 30764175903, 30733363932, 30701975112, 30670009422, 30637466818,
  30604347229, 30570650518, 30536376564, 30501525219, 30466096310, 30430089637, 30393504972, 30356342577, 30318603115, 30280286177,
  30241391414, 30201918359, 30161866516, 30121235449, 30080024601, 30038233384, 29995861737, 29952909005, 29909374500, 29865257500,
  29820557252, 29775272966, 29729403819, 29682949053, 29635907772, 29588279044, 29540061898, 29491255433, 29441858600, 29391870311,
  29341289548, 29290115140, 29238346212, 29185981618, 29133020054, 29079460169, 29025300567, 28970539802, 28915176504, 28859209128,
  28802636078, 28745455704, 28687666304, 28629266250, 28570253725, 28510626853, 28450383696, 28389522456, 28328041174, 28265937517,
  28203209405, 28139854614, 28075870715, 28011255445, 27946006201, 27880120602, 27813595844, 27746429265, 27678618047, 27610159268,
  27541049929, 27471286905, 27400866939, 27329786683, 27258042668, 27185631302, 27112548874, 27038791505, 26964355315, 26889236119,
  26813429571, 26736931152, 26659736159, 26581839692, 26503236645, 26423921685, 26343889242, 26263133490, 26181648391, 26099427519,
  26016464122, 25932751092, 25848280929, 25763045702, 25677037004, 25590245896, 25502662868, 25414277692, 25325079368, 25235056003,
  25144194651, 25052481127, 24959899717, 24866432828, 24772060454, 24676758521, 24581068787, 24484989512, 24388580535, 24291869102,
  24194760791, 24097253800, 23999342041, 23901027938, 23802309632, 23703185242, 23603652869, 23503706204, 23403347699, 23302575394,
  23201387306, 23099781434, 22997751233, 22895290073, 22792404996, 22689103129, 22585363861, 22481180333, 22376569092, 22271523247,
  22166045336, 22060157050, 21953822613, 21847034881, 21739796346, 21632114435, 21523976943, 21415381440, 21306325458, 21196806519,
  21086822103, 20976374764, 20865461954, 20754075919, 20642214003, 20529878794, 20417067603, 20303788351, 20190027655, 20075766529,
  19961012911, 19845763918, 19730110242, 19613877580, 19497146216, 19379913134, 19262175279, 19143929552, 19025172812, 18905901874,
  18786113509, 18665798538, 18544959546, 18423593161, 18301695962, 18179264478, 18056295187, 17932778322, 17808716452, 17684105893,
  17558942914, 17433223704, 17306937936, 17180088166, 17052670426, 16924680655, 16796114741, 16666968505, 16537237698, 16406918000,
  16275998091, 16144480441, 16012360506, 15879633662, 15746295204, 15612340345, 15477851986, 15342898500, 15207298542, 15071061720,
  14934167748, 14796611120, 14658401617, 14519518145, 14379954904, 14239801004, 14098955246, 13957411442, 13815163309, 13672204402,
  13528528158, 13384127891, 13239013892, 13093161990, 12946565054, 12799215760, 12651124654, 12502266047, 12352632139, 12202233628,
  12051043567, 11899111139, 11746389474, 11592850305, 11438484615, 11283283115, 11127236297, 10970355258, 10812609074, 10653987450,
  10494479831, 10334075322, 10172785220, 10010575495, 9847434275, 9683349355, 9518342459, 9352384418, 9185409831, 9017459226,
  8848506110, 8678513346, 8507506771, 8335426200, 8162307033, 7988074849, 7812750820, 7636306127, 7458719915, 7279976243,
  7100050803, 6918918082, 6736559144, 6552950314, 6368067049, 6181885579, 5994373543, 5805526852, 5615290118, 5423631452,
  5230517228, 5035911642, 4839776420, 4642071698, 4442753828, 4241777282, 4039092609, 3834658236, 3628402159, 3420262422,
  3210171817, 2998056618, 2783835899, 2567420959, 2348712911, 2127605804, 1903968067, 1677658137, 1448513144, 1216342480,
  980922191, 741978469, 499175953, 252087015, 0]

private def c171_out : List Nat :=
[0, 193239230, 385881680, 577927327, 769376148, 960228121, 1150483225, 1340141438, 1529202740, 1717667112,
  1905534535, 2092804991, 2279478463, 2465554934, 2651034388, 2835916810, 3020202186, 3203890502, 3386981745, 3569475903,
  3751372965, 3932672920, 4113375759, 4293481473, 4472990053, 4651901493, 4830215785, 5007932924, 5185052905, 5361575723,
  5537501375, 5712829858, 5887561170, 6061695310, 6235232277, 6408172072, 6580514696, 6752260150, 6923408437, 7093959559,
  7263913521, 7433270327, 7602029982, 7770192492, 7937757863, 8104726102, 8271097216, 8436871214, 8602048105, 8766627898,
  8930610603, 9093996231, 9256784792, 9418976298, 9580570762, 9741568195, 9901968611, 10061772022, 10220978443, 10379587887,
  10537600369, 10695015903, 10851834504, 11008056187, 11163680968, 11318708862, 11473139884, 11626974050, 11780211375, 11932851875,
  12084895565, 12236342461, 12387192579, 12537445933, 12687102539, 12836162411, 12984625564, 13132492011, 13279761767, 13426434845,
  13572511258, 13717991018, 13862874136, 14007160624, 14150850492, 14293943750, 14436440406, 14578340468, 14719643944, 14860350839,
  15000461158, 15139974905, 15278892082, 15417212691, 15554936731, 15692064201, 15828595098, 15964529418, 16099867154, 16234608299,
  16368752842, 16502300772, 16635252076, 16767606737, 16899364738, 17030526058, 17161090674, 17291058562, 17420429693, 17549204038,
  17677381562, 17804962230, 17931946001, 18058332834, 18184122682, 18309315495, 18433911220, 18557909800, 18681311174, 18804115276,
  18926322037, 19047931382, 19168943231, 19289357501, 19409174102, 19528392939, 19647013911, 19765036911, 19882461825, 19999288534,
  20115516909, 20231146816, 20346178111, 20460610642, 20574444248, 20687678776, 20800314083, 20912350034, 21023786505, 21134623385,
  21244860569, 21354497962, 21463535475, 21571973029, 21679810551, 21787047975, 21893685244, 21999722307, 22105159120, 22209995647,
  22314231857, 22417867727, 22520903239, 22623338383, 22725173153, 22826407551, 22927041583, 23027075261, 23126508604, 23225341634,
  23323574381, 23421206879, 23518239168, 23614671293, 23710503302, 23805735249, 23900367193, 23994399195, 24087831322, 24180663644,
  24272896235, 24364529173, 24455562539, 24545996418, 24635830898, 24725066071, 24813702031, 24901738876, 24989176707, 25076015626,
  25162255740, 25247897155, 25332939985, 25417384343, 25501230343, 25584478101, 25667127736, 25749179368, 25830633119, 25911489111,
  25991747469, 26071408319, 26150471787, 26228938000, 26306807086, 26384079174, 26460754394, 26536832874, 26612314745, 26687200137,
  26761489179, 26835182001, 26908278732, 26980779502, 27052684438, 27123993668, 27194707319, 27264825516, 27334348385, 27403276049,
  27471608629, 27539346246, 27606489019, 27673037065, 27738990498, 27804349432, 27869113980, 27933284259, 27996860382, 28059842460,
  28122230601, 28184024909, 28245225484, 28305832422, 28365845816, 28425265758, 28484092335, 28542325629, 28599965718, 28657012675,
  28713466568, 28769327459, 28824595406, 28879270461, 28933352670, 28986842073, 29039738705, 29092042594, 29143753762, 29194872224,
  29245397989, 29295331060, 29344671434, 29393419100, 29441574038, 29489136222, 29536105616, 29582482178, 29628265855, 29673456586,
  29718054301, 29762058920, 29805470354, 29848288503, 29890513259, 29932144501, 29973182098, 30013625910, 30053475784, 30092731554,
  30131393044, 30169460064, 30206932411, 30243809869, 30280092209, 30315779188, 30350870547, 30385366013, 30419265298, 30452568097,
  30485274090, 30517382938, 30548894286, 30579807761, 30610122970, 30639839501, 30668956922, 30697474781, 30725392604, 30752709895,
  30779426134, 30805540776, 30831053252, 30855962965, 30880269292, 30903971580, 30927069146, 30949561277, 30971447225, 30992726208,
  31013397407, 31033459964, 31052912981, 31071755514, 31089986574, 31107605122, 31124610066, 31141000255, 31156774477, 31171931451,
  31186469822, 31200388149, 31213684899, 31226358432, 31238406976, 31249831928, 31260634667, 31270816553, 31280379290, 31289324729,
  31297654159, 31305368852, 31312470035, 31318958943, 31324836792, 31330104782, 31334764093, 31338815862, 31342261233, 31345101333,
  31347337269, 31348970132, 31350000967, 31350430774, 31350260589, 31349491484, 31348124403, 31346160245, 31343600000, 31340444613,
  31336695037, 31332352347, 31327417403, 31321891017, 31315774012, 31309067249, 31301771512, 31293887568, 31285416163, 31276358026,
  31266713865, 31256484400, 31245670333, 31234272314, 31222290976, 31209726962, 31196580895, 31182853443, 31168545190, 31153656606,
  31138188204, 31122140479, 31105514452, 31088310118, 31070527944, 31052168374, 31033231833, 31013718725, 30993629434, 30972964322,
  30951723730, 30929907945, 30907517265, 30884551969, 30861012312, 30836898529, 30812210832, 30786949376, 30761114328, 30734705834,
  30707724017, 30680168977, 30652040753, 30623339399, 30594064945, 30564217397, 30533796737, 30502802924, 30471235890, 30439095544,
  30406381728, 30373094300, 30339233093, 30304797913, 30269788540, 30234204727, 30198046714, 30161315138, 30124009573, 30086129652,
  30047674890, 30008644773, 29969038849, 29928856543, 29888097250, 29846760891, 29804846794, 29762354256, 29719282541, 29675630879,
  29631398466, 29586584465, 29541188103, 29495208471, 29448644622, 29401495573, 29353760408, 29305438067, 29256527449, 29207027523,
  29156937107, 29106255312, 29054980982, 29003112800, 28950649406, 28897589393, 28843931307, 28789673767, 28734815219, 28679354058,
  28623288626, 28566617213, 28509338184, 28451449713, 28392949918, 28333836855, 28274108718, 28213763542, 28152798991, 28091212980,
  28029003279, 27966167457, 27902703246, 27838608040, 27773879456, 27708514689, 27642511074, 27575865793, 27508575923, 27440638465,
  27372050296, 27302808160, 27232908711, 27162348483, 27091123888, 27019231220, 26946666604, 26873426164, 26799505724, 26724900945,
  26649607317, 26573620147, 26496934545, 26419545418, 26341447446, 26262635075, 26183102493, 26102843680, 26021852229, 25940121410,
  25857644137, 25774412936, 25690419903, 25605656662, 25520114307, 25433783364, 25346653646, 25258714197, 25169953174, 25080357686,
  24989913610, 24898605304, 24806415256, 24713323555, 24619306246, 24524902867, 24430111687, 24334930966, 24239420543, 24143607664,
  24047397908, 23950789471, 23853776266, 23756360717, 23658540965, 23560315129, 23461681310, 23362633200, 23263173250, 23163299499,
  23063009966, 22962302649, 22861171002, 22759608396, 22657621873, 22555218560, 22452377846, 22349092872, 22245380185, 22141232894,
  22036653538, 21931663806, 21826227923, 21720338745, 21613998764, 21507215407, 21399976469, 21292279520, 21184122092, 21075501707,
  20966415845, 20856867061, 20746852805, 20636365324, 20525401962, 20413965307, 20302052670, 20189671972, 20076809830, 19963447258,
  19849592194, 19735241755, 19620486634, 19505152527, 19389319717, 19272985189, 19156145888, 19038798715, 18920940529, 18802568145,
  18683678334, 18564261917, 18444321479, 18323853648, 18202855003, 18081322073, 17959251336, 17836633025, 17713469710, 17589757705,
  17465493281, 17340672625, 17215285412, 17089334197, 16962815011, 16835723794, 16708056434, 16579808752, 16450976499, 16321555355,
  16191534001, 16060914905, 15929693524, 15797865234, 15665425330, 15532369025, 15398779220, 15264724288, 15130022884, 14994684616,
  14858689198, 14722031124, 14584720176, 14446735258, 14308070571, 14168815225, 14028868021, 13888222771, 13746873192, 13604812839,
  13462035149, 13318533437, 13174317992, 13029364644, 12883666262, 12737215522, 12590022970, 12442062917, 12293327563, 12143827607,
  11993536100, 11842502226, 11690679115, 11538038500, 11384571364, 11230268418, 11075120154, 10919137669, 10762290039, 10604566969,
  10445957904, 10286451950, 10126060402, 9964749232, 9802506567, 9639320201, 9475211859, 9310152372, 9144076339, 8977024288,
  8808969726, 8639875516, 8469767495, 8298585479, 8126364867, 7953031237, 7778605763, 7603059624, 7426371967, 7248526849,
  7069499963, 6889265796, 6707805412, 6525095136, 6341110426, 6155827510, 5969214028, 5781265891, 5591927712, 5401167600,
  5208951930, 5015244898, 4820008230, 4623202062, 4424782746, 4224704754, 4022918635, 3819382816, 3614025293, 3406784110,
  3197592059, 2986375414, 2773053249, 2557536863, 2339727369, 2119518817, 1896779634, 1671368258, 1443121819, 1211849709,
  977327975, 739282807, 497378845, 251188461, 0]

private def c172_m0 : List Nat :=
[0, 191598652, 382605181, 573019582, 762841849, 952071978, 1140709964, 1328755805, 1516209497, 1703071038,
  1889340427, 2075017663, 2260102746, 2444595677, 2628496456, 2811805086, 2994521569, 3176645909, 3358178109, 3539118175,
  3719466111, 3899221924, 4078385620, 4256957207, 4434936693, 4612324087, 4789119398, 4965322636, 5140933812, 5315952938,
  5490380026, 5664215088, 5837458138, 6010109190, 6182168259, 6353635359, 6524510507, 6694793719, 6864485012, 7033584404,
  7202091912, 7370007555, 7537331353, 7704063325, 7870203491, 8035751871, 8200708487, 8365073360, 8528846513, 8692027968,
  8854617747, 9016615874, 9178022372, 9338837265, 9499060578, 9658692334, 9817732559, 9976181277, 10134038513, 10291304292,
  10447978640, 10604061582, 10759553143, 10914453349, 11068762225, 11222479796, 11375606088, 11528141125, 11680084933, 11831437536,
  11982198958, 12132369223, 12281948355, 12430936378, 12579333314, 12727139186, 12874354016, 13020977825, 13167010634, 13312452462,
  13457303329, 13601563253, 13745232252, 13888310343, 14030797541, 14172693861, 14313999317, 14454713921, 14594837684, 14734370616,
  14873312725, 15011664019, 15149424504, 15286594183, 15423173059, 15559161132, 15694558402, 15829364865, 15963580516, 16097205348,
  16230239352, 16362682517, 16494534828, 16625796269, 16756466821, 16886546462, 17016035168, 17144932912, 17273239663, 17400955388,
  17528080049, 17654613607, 17780556017, 17905907232, 18030667201, 18154835868, 18278413173, 18401399052, 18523793435, 18645596250,
  18766807417, 18887426852, 19007454466, 19126890163, 19245733842, 19363985394, 19481644704, 19598711651, 19715186105, 19831067927,
  19946356972, 20061053083, 20175156113, 20288665924, 20401582386, 20513905377, 20625634786, 20736770514, 20847312468, 20957260563,
  21066614722, 21175374876, 21283540962, 21391112924, 21498090714, 21604474290, 21710263616, 21815458664, 21920059411, 22024065842,
  22127477946, 22230295718, 22332519160, 22434148279, 22535183087, 22635623601, 22735469845, 22834721846, 22933379638, 23031443259,
  23128912753, 23225788167, 23322069553, 23417756968, 23512850473, 23607350132, 23701256013, 23794568188, 23887286732, 23979411724,
  24070943246, 24161881384, 24252226225, 24341977862, 24431136388, 24519701902, 24607674503, 24695054293, 24781841376, 24868035859,
  24953637853, 25038647469, 25123064819, 25206890018, 25290123181, 25372764426, 25454813871, 25536271637, 25617137844, 25697412615,
  25777096072, 25856188339, 25934689540, 26012599799, 26089919242, 26166647993, 26242786178, 26318333921, 26393291347, 26467658581,
  26541435747, 26614622968, 26687220367, 26759228066, 26830646186, 26901474846, 26971714165, 27041364260, 27110425247, 27178897240,
  27246780350, 27314074688, 27380780362, 27446897478, 27512426143, 27577366466, 27641718553, 27705482508, 27768658430, 27831246416,
  27893246559, 27954658947, 28015483666, 28075720799, 28135370425, 28194432618, 28252907449, 28310794982, 28368095277, 28424808387,
  28480934363, 28536473248, 28591425079, 28645789889, 28699567704, 28752758544, 28805362421, 28857379343, 28908809310, 28959652317,
  29009908352, 29059577395, 29108659419, 29157154388, 29205062258, 29252382977, 29299116485, 29345262713, 29390821581, 29435793001,
  29480176876, 29523973098, 29567181549, 29609802100, 29651834613, 29693278939, 29734134916, 29774402371, 29814081119, 29853170962,
  29891671689, 29929583077, 29966904888, 30003636871, 30039778761, 30075330276, 30110291121, 30144660984, 30178439537, 30211626435,
  30244221315, 30276223797, 30307633481, 30338449949, 30368672763, 30398301464, 30427335572, 30455774585, 30483617977, 30510865198,
  30537515673, 30563568801, 30589023953, 30613880471, 30638137669, 30661794829, 30684851200, 30707305996, 30729158395, 30750407536,
  30771052518, 30791092396, 30810526179, 30829352828, 30847571249, 30865180292, 30882178745, 30898565329, 30914338690, 30929497391,
  30944039903, 30957964590, 30971269687, 30983956561, 30996026563, 31007481024, 31018321258, 31028548919, 31038165810, 31047173175,
  31055572240, 31063364188, 31070550209, 31077131476, 31083109145, 31088484353, 31093258193, 31097431768, 31101006162, 31103982441,
  31106361653, 31108144803, 31109332850, 31109926790, 31109927654, 31109336347, 31108153729, 31106380750, 31104018317, 31101067345,
  31097528869, 31093403711, 31088692647, 31083396462, 31077515980, 31071051950, 31064005102, 31056376146, 31048165776, 31039374666,
  31030003500, 31020052945, 31009523618, 30998416117, 30986731052, 30974469014, 30961630635, 30948216468, 30934226951, 30919662565,
  30904523773, 30888811561, 30872525897, 30855667215, 30838235930, 30820232437, 30801657109, 30782510300, 30762792344, 30742503552,
  30721644182, 30700214504, 30678214768, 30655645202, 30632506012, 30608797384, 30584519445, 30559672336, 30534256176, 30508271062,
  30481717067, 30454594206, 30426902506, 30398641973, 30369812588, 30340414308, 30310447068, 30279910776, 30248805317, 30217130511,
  30184886192, 30152072170, 30118688229, 30084734126, 30050209592, 30015114843, 29979450489, 29943216083, 29906411237, 29869035446,
  29831088178, 29792568959, 29753477196, 29713812266, 29673574067, 29632761909, 29591375071, 29549412800, 29506874308, 29463758775,
  29420065346, 29375793232, 29330941507, 29285509209, 29239495340, 29192898968, 29145719017, 29097954373, 29049603989, 29000666669,
  28951141510, 28901027340, 28850322831, 28799026610, 28747137258, 28694653308, 28641573368, 28587895872, 28533619205, 28478741699,
  28423261633, 28367177362, 28310487052, 28253188810, 28195280685, 28136760861, 28077627366, 28017877857, 27957510241, 27896522283,
  27834911545, 27772675754, 27709812300, 27646318793, 27582192426, 27517430530, 27452030285, 27385988765, 27319302969, 27251969772,
  27183985919, 27115348064, 27046052742, 26976096367, 26905475233, 26834185470, 26762223206, 26689584269, 26616264326, 26542258874,
  26467563227, 26392172505, 26316081625, 26239285278, 26161777922, 26083553760, 26004606787, 25924930614, 25844518529, 25763363468,
  25681457980, 25598794187, 25515363740, 25431157764, 25346166821, 25260380761, 25173788671, 25086378754, 24998138174, 24909052867,
  24819107260, 24728283919, 24636563026, 24543920741, 24450894091, 24357481372, 24263680852, 24169490791, 24074971028, 23980148809,
  23884929712, 23789311935, 23693289390, 23596864501, 23500035409, 23402800233, 23305157074, 23207099623, 23108630332, 23009747241,
  22910448367, 22810731709, 22710590722, 22610018775, 22509022912, 22407610259, 22305760204, 22203465890, 22100743863, 21997587232,
  21893998535, 21789999463, 21685554240, 21580655722, 21475306401, 21369513704, 21263265426, 21156559137, 21049392369, 20941762644,
  20833667442, 20725109317, 20616085721, 20506588900, 20396616198, 20286170203, 20175248226, 20063858188, 19951986706, 19839614794,
  19726750390, 19613390611, 19499626149, 19385282701, 19270440551, 19155096683, 19039248041, 18922891528, 18806024002, 18688642278,
  18570743127, 18452317370, 18333367592, 18213890420, 18093882435, 17973340165, 17852260087, 17730632436, 17608459780, 17485738434,
  17362464669, 17238634673, 17114238119, 16989277563, 16863749037, 16737648480, 16610971780, 16483714757, 16355873164, 16227442680,
  16098411985, 15968783549, 15838552828, 15707715198, 15576265954, 15444200309, 15311601164, 15178536892, 15044826148, 14910478540,
  14775473782, 14639806368, 14503486079, 14366491821, 14228817794, 14090553108, 13951596564, 13811941974, 13671583055, 13530513362,
  13388726332, 13246215279, 13102990494, 12959027805, 12814320083, 12668860003, 12522658111, 12375688718, 12227944024, 12079434727,
  11930133880, 11780090666, 11629258214, 11477608259, 11325131783, 11171819497, 11017661893, 10862670068, 10706813097, 10550080686,
  10392462281, 10233946986, 10074546098, 9914225587, 9752973581, 9590777875, 9427660193, 9263591366, 9098505993, 8932444602,
  8765380700, 8597277150, 8428159789, 8257968432, 8086738479, 7914395509, 7740960694, 7566405215, 7390708217, 7213853759,
  7035817533, 6856574026, 6676104302, 6494384686, 6311390635, 6127098379, 5941475557, 5754518080, 5566170560, 5376401107,
  5185176097, 4992459724, 4798213716, 4602398208, 4404969552, 4205882220, 4005086760, 3802541600, 3598174737, 3391924213,
  3183722822, 2973496836, 2761165331, 2546639605, 2329820771, 2110602878, 1888854355, 1664433639, 1437177860, 1206896410,
  973365335, 736310827, 495397525, 250197801, 0]

private def c172_out : List Nat :=
[0, 191592218, 382592332, 573000336, 762816225, 952039994, 1140671639, 1328711157, 1516158546, 1703013803,
  1889276927, 2074947918, 2260026775, 2444513499, 2628408091, 2811710554, 2994420890, 3176539102, 3358065195, 3538999173,
  3719341042, 3899090808, 4078248478, 4256814059, 4434787559, 4612168988, 4788958355, 4965155670, 5140760944, 5315774189,
  5490195417, 5664024640, 5837261873, 6009907129, 6181960423, 6353421770, 6524291187, 6694568689, 6864254294, 7033348020,
  7201849884, 7369759906, 7537078104, 7703804498, 7869939108, 8035481956, 8200433062, 8364792448, 8528560136, 8691736148,
  8854320508, 9016313238, 9177714362, 9338523905, 9498741890, 9658368342, 9817403285, 9975846745, 10133698746, 10290959314,
  10447628474, 10603706251, 10759192671, 10914087760, 11068391542, 11222104043, 11375225289, 11527755304, 11679694114, 11831041743,
  11981798215, 12131963555, 12281537786, 12430520932, 12578913015, 12726714059, 12873924085, 13020543114, 13166571167, 13312008265,
  13456854426, 13601109669, 13744774012, 13887847471, 14030330062, 14172221800, 14313522698, 14454232769, 14594352024, 14733880474,
  14872818126, 15011164988, 15148921066, 15286086363, 15422660883, 15558644625, 15694037589, 15828839772, 15963051168, 16096671771,
  16229701571, 16362140557, 16493988715, 16625246029, 16755912479, 16885988044, 17015472700, 17144366419, 17272669171, 17400380923,
  17527501637, 17654031274, 17779969789, 17905317135, 18030073260, 18154238109, 18277811622, 18400793735, 18523184379, 18644983480,
  18766190960, 18886806734, 19006830713, 19126262801, 19245102897, 19363350893, 19481006673, 19598070116, 19714541092, 19830419463,
  19945705083, 20060397795, 20174497453, 20288003918, 20400917060, 20513236758, 20624962901, 20736095388, 20846634128, 20956579036,
  21065930034, 21174687053, 21282850030, 21390418910, 21497393644, 21603774191, 21709560515, 21814752587, 21919350385, 22023353893,
  22126763100, 22229578002, 22331798600, 22433424902, 22534456919, 22634894669, 22734738175, 22833987465, 22932642572, 23030703534,
  23128170396, 23225043205, 23321322012, 23417006875, 23512097854, 23606595013, 23700498420, 23793808147, 23886524270, 23978646867,
  24070176020, 24161111815, 24251454341, 24341203688, 24430359951, 24518923227, 24606893617, 24694271222, 24781056146, 24867248496,
  24952848383, 25037855918, 25122271214, 25206094384, 25289325544, 25371964812, 25454012306, 25535468147, 25616332455, 25696605353,
  25776286963, 25855377408, 25933876813, 26011785302, 26089103000, 26165830032, 26241966523, 26317512599, 26392468383, 26466834001,
  26540609576, 26613795232, 26686391091, 26758397275, 26829813905, 26900641101, 26970878981, 27040527663, 27109587262, 27178057891,
  27245939663, 27313232688, 27379937074, 27446052927, 27511580354, 27576519464, 27640870363, 27704633154, 27767807938, 27830394810,
  27892393864, 27953805188, 28014628867, 28074864984, 28134513619, 28193574846, 28252048735, 28309935351, 28367234753, 28423946995,
  28480072126, 28535610191, 28590561227, 28644925265, 28698702332, 28751892448, 28804495626, 28856511873, 28907941189, 28958783568,
  29009038999, 29058707462, 29107788929, 29156283365, 29204190726, 29251510960, 29298244006, 29344389795, 29389948248, 29434919276,
  29479302782, 29523098658, 29566306786, 29608927038, 29650959275, 29692403348, 29733259095, 29773526343, 29813204907, 29852294588,
  29890795177, 29928706449, 29966028167, 30002760080, 30038901922, 30074453412, 30109414254, 30143784137, 30177562732, 30210749694,
  30243344660, 30275347250, 30306757065, 30337573686, 30367796675, 30397425573, 30426459900, 30454899154, 30482742808, 30509990313,
  30536641094, 30562694549, 30588150050, 30613006940, 30637264531, 30660922105, 30683978911, 30706434164, 30728287041, 30749536682,
  30770182185, 30790222605, 30809656951, 30828484183, 30846703208, 30864312876, 30881311976, 30897699227, 30913473276, 30928632686,
  30943175927, 30957101363, 30970407230, 30983094895, 30995165707, 31006620998, 31017462082, 31027690614, 31037308396, 31046316671,
  31054716665, 31062509562, 31069696552, 31076278807, 31082257483, 31087633716, 31092408601, 31096583239, 31100158715, 31103136094,
  31105516425, 31107300712, 31108489915, 31109085029, 31109087085, 31108496987, 31107315596, 31105543863, 31103182693, 31100233001,
  31096695823, 31092571980, 31087862248, 31082567413, 31076688298, 31070225651, 31063180203, 31055552664, 31047343727, 31038554067,
  31029184368, 31019235296, 31008707468, 30997601482, 30985917948, 30973657457, 30960820641, 30947408053, 30933420130, 30918857354,
  30903720187, 30888009616, 30871725608, 30854868598, 30837439000, 30819437208, 30800863597, 30781718520, 30762002310, 30741715279,
  30720857684, 30699429796, 30677431864, 30654864116, 30631726759, 30608019978, 30583743900, 30558898666, 30533484395, 30507501184,
  30480949106, 30453828175, 30426138419, 30397879843, 30369052429, 30339656134, 30309690891, 30279156610, 30248053175, 30216380406,
  30184138138, 30151326179, 30117944314, 30083992300, 30049469868, 30014377233, 29978715006, 29942482739, 29905680044, 29868306417,
  29830361325, 29791844294, 29752754732, 29713092014, 29672856039, 29632046118, 29590661529, 29548701518, 29506165298, 29463052048,
  29419360914, 29375091107, 29330241700, 29284811732, 29238800204, 29192206184, 29145028596, 29097266326, 29048918327, 28999983404,
  28950460652, 28900348900, 28849646820, 28798353039, 28746466137, 28693984648, 28640907179, 28587232165, 28532957990, 28478082987,
  28422605434, 28366523686, 28309835909, 28252540211, 28194634639, 28136117379, 28076986457, 28017239531, 27956874508, 27895889153,
  27834281028, 27772047859, 27709187037, 27645696172, 27581572456, 27516813221, 27451415646, 27385376805, 27318693697, 27251363198,
  27183382052, 27114746913, 27045454316, 26975500674, 26904882283, 26833595272, 26761635768, 26688999600, 26615682435, 26541679769,
  26466986918, 26391599000, 26315510932, 26238717406, 26161212880, 26082991556, 26004047429, 25924374110, 25843964888, 25762812698,
  25680910089, 25598249183, 25514821631, 25430618559, 25345630527, 25259847386, 25173258223, 25085851241, 24997613604, 24908531248,
  24818588599, 24727768223, 24636050303, 24543410999, 24450387330, 24356977592, 24263180053, 24168992973, 24074476191, 23979656952,
  23884440836, 23788826040, 23692806475, 23596384567, 23499558456, 23402326261, 23304686083, 23206631613, 23108165303, 23009285193,
  22909989300, 22810275623, 22710137617, 22609568651, 22508575769, 22407166097, 22305319023, 22203027689, 22100308643, 21997154992,
  21893569276, 21789573185, 21685130943, 21580235406, 21474889066, 21369099350, 21262854053, 21156150745, 21048986958, 20941360214,
  20833267993, 20724712849, 20615692234, 20506198394, 20396228673, 20285785659, 20174866663, 20063479606, 19951611105, 19839242174,
  19726380751, 19613023953, 19499262472, 19384922005, 19270082836, 19154741949, 19038896288, 18922542756, 18805678211, 18688299468,
  18570403298, 18451980522, 18333033724, 18213559533, 18093554529, 17973015240, 17851938143, 17730313473, 17608143798, 17485425433,
  17362154649, 17238327634, 17113934061, 16988976486, 16863450941, 16737353365, 16610679646, 16483425604, 16355586992, 16227159489,
  16098131775, 15968506319, 15838278578, 15707443929, 15575997666, 15443935002, 15311338838, 15178277547, 15044569784, 14910225157,
  14775223380, 14639558947, 14503241639, 14366250362, 14228579316, 14090317611, 13951364048, 13811712439, 13671356501, 13530289789,
  13388505740, 13245997668, 13102775864, 12958816156, 12814111415, 12668654316, 12522455405, 12375488993, 12227747280, 12079240964,
  11929943098, 11779902865, 11629073394, 11477426420, 11324952925, 11171643620, 11017488997, 10862500153, 10706646163, 10549916733,
  10392301309, 10233788995, 10074391088, 9914073558, 9752824533, 9590631808, 9427517107, 9263451261, 9098368869, 8932310459,
  8765249538, 8597148969, 8428034589, 8257846213, 8086619241, 7914279251, 7740847417, 7566294919, 7390600902, 7213749425,
  7035716180, 6856475654, 6676008911, 6494292276, 6311301206, 6127011931, 5941392090, 5754437594, 5566093055, 5376326583,
  5185104554, 4992391162, 4798148135, 4602335608, 4404909933, 4205825582, 4005033103, 3802490924, 3598127042, 3391879499,
  3183681089, 2973458084, 2761129560, 2546606814, 2329790961, 2110576049, 1888830507, 1664412772, 1437159974, 1206881505,
  973353411, 736301884, 495391563, 250194820, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 644 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 514 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105290058 106106260 1000000 tailC_130_1024 514 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 365845159874 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    365845159874 * 816202 ^ 120 ≤ 10 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 10 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 644, (runPrimalTours 644 130 1024 120 (gsInitList180 644)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 644) (b := 130) (epsP := 1024) (s_sub_b := 514) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105290058) (bp := 106106260) (p := 816202) (q := 1000000)
    (D := 1000000000) (A := 365845159874) (B := 10) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 644 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 475) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 644 170 44000 9 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 474) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 644 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 473) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 644 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 472) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 644 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 472) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 644 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 644 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 644 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 644 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 644 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 644 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 644 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 644 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 191588191 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 644 W14_D_FIN W14_EPS_172 (runCone 644 w14OuterCone c172_out) = 191588191 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 191588191 D24 (3018027 * 3018027) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 644 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 644 644 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 644 644 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 644, (gsSchedUQ24_180 644 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 644 w14OuterStages = (runPrimalTours 644 172 W14_EPS_172 16 (runPrimalTours 644 171 W14_EPS_172 3 (runPrimalTours 644 170 W14_EPS_172 9 (runPrimalTours 644 169 W14_EPS_172 1 (runPrimalTours 644 130 W14_EPS_PRE 120 (gsInitList180 644)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 644 w14OuterStages = (runPrimalTours 644 172 44000 16 (runPrimalTours 644 171 44000 3 (runPrimalTours 644 170 44000 9 (runPrimalTours 644 169 44000 1 (runPrimalTours 644 130 1024 120 (gsInitList180 644)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 644, (runPrimalTours 644 169 44000 1 (runPrimalTours 644 130 1024 120 (gsInitList180 644))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 644, (runPrimalTours 644 170 44000 9 (runPrimalTours 644 169 44000 1 (runPrimalTours 644 130 1024 120 (gsInitList180 644)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h1 r hr
  have h3 : ∀ r ≤ 644, (runPrimalTours 644 171 44000 3 (runPrimalTours 644 170 44000 9 (runPrimalTours 644 169 44000 1 (runPrimalTours 644 130 1024 120 (gsInitList180 644))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 644 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 644) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 644) (le_refl 644)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 644) (le_refl 644)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 191588191 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 644 W14_D_FIN W14_EPS_172
            (runCone 644 w14OuterCone (gsSchedUQ24_180 644 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 644 W14_D_FIN W14_EPS_172 (runCone 644 w14OuterCone c172_out) := hmono_n
      _ = 191588191 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((191588191 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3018027 * 3018027 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
