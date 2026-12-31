import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 620` Hermite Multiplier (`gamma = 2445516 / 10000 = 244.551600`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x9 -> 171x2 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `184529073` (`gamma_exact = 244.543920 <= 244.551600`).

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
def W14_GAMMA_NUM : Nat := 2445516
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1563524672, 3121997568, 4675418688, 6223788032, 7767105600, 9305371392, 10838585408, 12366747648, 13889858112,
  15407916800, 16920923712, 18428878848, 19931782208, 21429633792, 22922433600, 24410181632, 25892877888, 27370522368, 28843115072,
  30310656000, 31773145152, 33230582528, 34682968128, 36130301952, 37572584000, 39009814272, 40441992768, 41869119488, 43291194432,
  44708217600, 46120188992, 47527108608, 48928976448, 50325792512, 51717556800, 53104269312, 54485930048, 55862539008, 57234096192,
  58600601600, 59962055232, 61318457088, 62669807168, 64016105472, 65357352000, 66693546752, 68024689728, 69350780928, 70671820352,
  71987808000, 73298743872, 74604627968, 75905460288, 77201240832, 78491969600, 79777646592, 81058271808, 82333845248, 83604366912,
  84869836800, 86130254912, 87385621248, 88635935808, 89881198592, 91121409600, 92356568832, 93586676288, 94811731968, 96031735872,
  97246688000, 98456588352, 99661436928, 100861233728, 102055978752, 103245672000, 104430313472, 105609903168, 106784441088, 107953927232,
  109118361600, 110277744192, 111432075008, 112581354048, 113725581312, 114864756800, 115998880512, 117127952448, 118251972608, 119370940992,
  120484857600, 121593722432, 122697535488, 123796296768, 124890006272, 125978664000, 127062269952, 128140824128, 129214326528, 130282777152,
  131346176000, 132404523072, 133457818368, 134506061888, 135549253632, 136587393600, 137620481792, 138648518208, 139671502848, 140689435712,
  141702316800, 142710146112, 143712923648, 144710649408, 145703323392, 146690945600, 147673516032, 148651034688, 149623501568, 150590916672,
  151553280000, 152510591552, 153462851328, 154410059328, 155352215552, 156289320000, 157221372672, 158148373568, 159070322688, 159987220032,
  160899065600, 161805859392, 162707601408, 163604291648, 164495930112, 165382516800, 166264051712, 167140534848, 168011966208, 168878345792,
  169739673600, 170595949632, 171447173888, 172293346368, 173134467072, 173970536000, 174801553152, 175627518528, 176448432128, 177264293952,
  178075104000, 178880862272, 179681568768, 180477223488, 181267826432, 182053377600, 182833876992, 183609324608, 184379720448, 185145064512,
  185905356800, 186660597312, 187410786048, 188155923008, 188896008192, 189631041600, 190361023232, 191085953088, 191805831168, 192520657472,
  193230432000, 193935154752, 194634825728, 195329444928, 196019012352, 196703528000, 197382991872, 198057403968, 198726764288, 199391072832,
  200050329600, 200704534592, 201353687808, 201997789248, 202636838912, 203270836800, 203899782912, 204523677248, 205142519808, 205756310592,
  206365049600, 206968736832, 207567372288, 208160955968, 208749487872, 209332968000, 209911396352, 210484772928, 211053097728, 211616370752,
  212174592000, 212727761472, 213275879168, 213818945088, 214356959232, 214889921600, 215417832192, 215940691008, 216458498048, 216971253312,
  217478956800, 217981608512, 218479208448, 218971756608, 219459252992, 219941697600, 220419090432, 220891431488, 221358720768, 221820958272,
  222278144000, 222730277952, 223177360128, 223619390528, 224056369152, 224488296000, 224915171072, 225336994368, 225753765888, 226165485632,
  226572153600, 226973769792, 227370334208, 227761846848, 228148307712, 228529716800, 228906074112, 229277379648, 229643633408, 230004835392,
  230360985600, 230712084032, 231058130688, 231399125568, 231735068672, 232065960000, 232391799552, 232712587328, 233028323328, 233339007552,
  233644640000, 233945220672, 234240749568, 234531226688, 234816652032, 235097025600, 235372347392, 235642617408, 235907835648, 236168002112,
  236423116800, 236673179712, 236918190848, 237158150208, 237393057792, 237622913600, 237847717632, 238067469888, 238282170368, 238491819072,
  238696416000, 238895961152, 239090454528, 239279896128, 239464285952, 239643624000, 239817910272, 239987144768, 240151327488, 240310458432,
  240464537600, 240613564992, 240757540608, 240896464448, 241030336512, 241159156800, 241282925312, 241401642048, 241515307008, 241623920192,
  241727481600, 241825991232, 241919449088, 242007855168, 242091209472, 242169512000, 242242762752, 242310961728, 242374108928, 242432204352,
  242485248000, 242533239872, 242576179968, 242614068288, 242646904832, 242674689600, 242697422592, 242715103808, 242727733248, 242735310912,
  242737836800, 242735310912, 242727733248, 242715103808, 242697422592, 242674689600, 242646904832, 242614068288, 242576179968, 242533239872,
  242485248000, 242432204352, 242374108928, 242310961728, 242242762752, 242169512000, 242091209472, 242007855168, 241919449088, 241825991232,
  241727481600, 241623920192, 241515307008, 241401642048, 241282925312, 241159156800, 241030336512, 240896464448, 240757540608, 240613564992,
  240464537600, 240310458432, 240151327488, 239987144768, 239817910272, 239643624000, 239464285952, 239279896128, 239090454528, 238895961152,
  238696416000, 238491819072, 238282170368, 238067469888, 237847717632, 237622913600, 237393057792, 237158150208, 236918190848, 236673179712,
  236423116800, 236168002112, 235907835648, 235642617408, 235372347392, 235097025600, 234816652032, 234531226688, 234240749568, 233945220672,
  233644640000, 233339007552, 233028323328, 232712587328, 232391799552, 232065960000, 231735068672, 231399125568, 231058130688, 230712084032,
  230360985600, 230004835392, 229643633408, 229277379648, 228906074112, 228529716800, 228148307712, 227761846848, 227370334208, 226973769792,
  226572153600, 226165485632, 225753765888, 225336994368, 224915171072, 224488296000, 224056369152, 223619390528, 223177360128, 222730277952,
  222278144000, 221820958272, 221358720768, 220891431488, 220419090432, 219941697600, 219459252992, 218971756608, 218479208448, 217981608512,
  217478956800, 216971253312, 216458498048, 215940691008, 215417832192, 214889921600, 214356959232, 213818945088, 213275879168, 212727761472,
  212174592000, 211616370752, 211053097728, 210484772928, 209911396352, 209332968000, 208749487872, 208160955968, 207567372288, 206968736832,
  206365049600, 205756310592, 205142519808, 204523677248, 203899782912, 203270836800, 202636838912, 201997789248, 201353687808, 200704534592,
  200050329600, 199391072832, 198726764288, 198057403968, 197382991872, 196703528000, 196019012352, 195329444928, 194634825728, 193935154752,
  193230432000, 192520657472, 191805831168, 191085953088, 190361023232, 189631041600, 188896008192, 188155923008, 187410786048, 186660597312,
  185905356800, 185145064512, 184379720448, 183609324608, 182833876992, 182053377600, 181267826432, 180477223488, 179681568768, 178880862272,
  178075104000, 177264293952, 176448432128, 175627518528, 174801553152, 173970536000, 173134467072, 172293346368, 171447173888, 170595949632,
  169739673600, 168878345792, 168011966208, 167140534848, 166264051712, 165382516800, 164495930112, 163604291648, 162707601408, 161805859392,
  160899065600, 159987220032, 159070322688, 158148373568, 157221372672, 156289320000, 155352215552, 154410059328, 153462851328, 152510591552,
  151553280000, 150590916672, 149623501568, 148651034688, 147673516032, 146690945600, 145703323392, 144710649408, 143712923648, 142710146112,
  141702316800, 140689435712, 139671502848, 138648518208, 137620481792, 136587393600, 135549253632, 134506061888, 133457818368, 132404523072,
  131346176000, 130282777152, 129214326528, 128140824128, 127062269952, 125978664000, 124890006272, 123796296768, 122697535488, 121593722432,
  120484857600, 119370940992, 118251972608, 117127952448, 115998880512, 114864756800, 113725581312, 112581354048, 111432075008, 110277744192,
  109118361600, 107953927232, 106784441088, 105609903168, 104430313472, 103245672000, 102055978752, 100861233728, 99661436928, 98456588352,
  97246688000, 96031735872, 94811731968, 93586676288, 92356568832, 91121409600, 89881198592, 88635935808, 87385621248, 86130254912,
  84869836800, 83604366912, 82333845248, 81058271808, 79777646592, 78491969600, 77201240832, 75905460288, 74604627968, 73298743872,
  71987808000, 70671820352, 69350780928, 68024689728, 66693546752, 65357352000, 64016105472, 62669807168, 61318457088, 59962055232,
  58600601600, 57234096192, 55862539008, 54485930048, 53104269312, 51717556800, 50325792512, 48928976448, 47527108608, 46120188992,
  44708217600, 43291194432, 41869119488, 40441992768, 39009814272, 37572584000, 36130301952, 34682968128, 33230582528, 31773145152,
  30310656000, 28843115072, 27370522368, 25892877888, 24410181632, 22922433600, 21429633792, 19931782208, 18428878848, 16920923712,
  15407916800, 13889858112, 12366747648, 10838585408, 9305371392, 7767105600, 6223788032, 4675418688, 3121997568, 1563524672,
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
[0, 223607914, 446496328, 668665239, 890114644, 1110844540, 1330854923, 1550145791, 1768717140, 1986568967,
  2203701268, 2420114041, 2635807282, 2850780988, 3065035155, 3278569781, 3491384862, 3703480395, 3914856377, 4125512805,
  4335449676, 4544666987, 4753164736, 4960942920, 5168001537, 5374340584, 5579960060, 5784859962, 5989040289, 6192501038,
  6395242209, 6597263800, 6798565811, 6999148240, 7199011087, 7398154352, 7596578034, 7794282134, 7991266652, 8187531589,
  8383076945, 8577902722, 8772008921, 8965395544, 9158062593, 9350010070, 9541237978, 9731746320, 9921535099, 10110604318,
  10298953980, 10486584090, 10673494652, 10859685670, 11045157150, 11229909096, 11413941513, 11597254408, 11779847785, 11961721651,
  12142876013, 12323310876, 12503026248, 12682022135, 12860298544, 13037855483, 13214692959, 13390810980, 13566209553, 13740888687,
  13914848389, 14088088667, 14260609529, 14432410983, 14603493038, 14773855701, 14943498981, 15112422885, 15280627422, 15448112599,
  15614878423, 15780924902, 15946252043, 16110859853, 16274748339, 16437917507, 16600367363, 16762097912, 16923109159, 17083401108,
  17242973763, 17401827127, 17559961203, 17717375992, 17874071496, 18030047714, 18185304645, 18339842287, 18493660637, 18646759690,
  18799139441, 18950799882, 19101741005, 19251962800, 19401465254, 19550248354, 19698312085, 19845656430, 19992281372, 20138186892,
  20283372971, 20427839588, 20571586723, 20714614354, 20856922459, 20998511017, 21139380004, 21279529399, 21418959178, 21557669320,
  21695659802, 21832930602, 21969481699, 22105313072, 22240424700, 22374816563, 22508488641, 22641440917, 22773673372, 22905185989,
  23035978753, 23166051648, 23295404660, 23424037777, 23551950986, 23679144277, 23805617640, 23931371067, 24056404551, 24180718086,
  24304311668, 24427185294, 24549338962, 24670772672, 24791486424, 24911480222, 25030754069, 25149307971, 25267141936, 25384255971,
  25500650087, 25616324296, 25731278611, 25845513047, 25959027619, 26071822346, 26183897246, 26295252340, 26405887650, 26515803199,
  26624999011, 26733475113, 26841231531, 26948268294, 27054585431, 27160182973, 27265060952, 27369219400, 27472658350, 27575377837,
  27677377896, 27778658564, 27879219877, 27979061873, 28078184590, 28176588066, 28274272341, 28371237453, 28467483443, 28563010350,
  28657818214, 28751907076, 28845276974, 28937927949, 29029860040, 29121073286, 29211567725, 29301343395, 29390400333, 29478738576,
  29566358158, 29653259114, 29739441477, 29824905278, 29909650547, 29993677312, 30076985600, 30159575436, 30241446842, 30322599838,
  30403034442, 30482750668, 30561748529, 30640028035, 30717589191, 30794431999, 30870556459, 30945962566, 31020650311, 31094619681,
  31167870657, 31240403217, 31312217334, 31383312974, 31453690099, 31523348663, 31592288616, 31660509900, 31728012450, 31794796193,
  31860861050, 31926206933, 31990833744, 32054741378, 32117929718, 32180398638, 32242148001, 32303177658, 32363487447, 32423077194,
  32481946710, 32540095792, 32597524219, 32654231752, 32710218171, 32765483275, 32820026879, 32873848814, 32926948928, 32979327084,
  33030983166, 33081917069, 33132128702, 33181617989, 33230384868, 33278429290, 33325751220, 33372350636, 33418227528, 33463381897,
  33507813758, 33551523136, 33594510066, 33636774595, 33678316780, 33719136688, 33759234394, 33798609983, 33837263549, 33875195195,
  33912405029, 33948893170, 33984659742, 34019704877, 34054028713, 34087631395, 34120513074, 34152673905, 34184114049, 34214833672,
  34244832944, 34274112039, 34302671136, 34330510416, 34357630068, 34384030295, 34409711299, 34434673286, 34458916461, 34482441030,
  34505247199, 34527335174, 34548705161, 34569357369, 34589292006, 34608509278, 34627009388, 34644792537, 34661858923, 34678208741,
  34693842181, 34708759432, 34722960676, 34736446091, 34749215851, 34761270124, 34772609072, 34783232851, 34793141611, 34802335498,
  34810814652, 34818579203, 34825629274, 34831964978, 34837586419, 34842493693, 34846686884, 34850166067, 34852931305, 34854982649,
  34856320139, 34856943803, 34856853655, 34856049696, 34854531914, 34852300284, 34849354762, 34845695291, 34841321796, 34836234186,
  34830432352, 34823916167, 34816685486, 34808740142, 34800079949, 34790704700, 34780614166, 34769808096, 34758286214, 34746048220,
  34733093788, 34719422566, 34705034174, 34689928205, 34674104220, 34657561752, 34640300300, 34622319330, 34603618273, 34584196523,
  34564053436, 34543188326, 34521600467, 34499289087, 34476253370, 34452492450, 34428005410, 34402791279, 34376849029, 34350177570,
  34322775749, 34294642343, 34265776057, 34236175516, 34205839260, 34174765739, 34142953301, 34110400185, 34077104510, 34043064259,
  34008277262, 33972741175, 33936453443, 33899416190, 33861631583, 33823101670, 33783828337, 33743813518, 33703059108, 33661567686,
  33619340470, 33576379287, 33532685926, 33488262139, 33443109641, 33397230109, 33350625184, 33303296468, 33255245481, 33206473750,
  33156982766, 33106773981, 33055848810, 33004208630, 32951854732, 32898788417, 32845010947, 32790523546, 32735327400, 32679423606,
  32622813272, 32565497468, 32507477223, 32448753527, 32389327331, 32329199545, 32268371040, 32206842592, 32144614991, 32081688986,
  32018065284, 31953744551, 31888727411, 31823015121, 31756609453, 31689510773, 31621719516, 31553235959, 31484060333, 31414192944,
  31343633933, 31272383395, 31200442111, 31127810076, 31054487238, 30980473497, 30905768705, 30830372664, 30754285126, 30677505925,
  30600034710, 30521871077, 30443014570, 30363464818, 30283221254, 30202283256, 30120650290, 30038321617, 29955296884, 29871575380,
  29787156181, 29702038301, 29616220691, 29529702237, 29442481919, 29354558486, 29265930619, 29176596927, 29086555946, 28995806312,
  28904346407, 28812174537, 28719288925, 28625687976, 28531369884, 28436332352, 28340573414, 28244090915, 28146882431, 28048945755,
  27950278235, 27850877513, 27750740674, 27649864991, 27548247536, 27445885242, 27342774944, 27238913316, 27134296860, 27028921959,
  26922784844, 26815881585, 26708208101, 26599760092, 26490533262, 26380522921, 26269724171, 26158131893, 26045740733, 25932545085,
  25818539078, 25703716553, 25588071049, 25471595774, 25354283670, 25236127180, 25117118331, 24997248695, 24876509343, 24754890794,
  24632382960, 24508975072, 24384655633, 24259412225, 24133231442, 24006098733, 23877998201, 23748912361, 23618821770, 23487704585,
  23355535896, 23222286005, 23088560466, 22954367201, 22819692831, 22684518371, 22548851764, 22412690128, 22276124159, 22138979556,
  22001336605, 21863192295, 21724543572, 21585387342, 21445720466, 21305539763, 21164842006, 21023618021, 20881870394, 20739595758,
  20596790695, 20453451739, 20309575369, 20165151824, 20020183676, 19874667243, 19728598800, 19581974539, 19434784138, 19287030156,
  19138708629, 18989815501, 18840346664, 18690297943, 18539665095, 18388443803, 18236622753, 18084204418, 17931184261, 17777557662,
  17623319921, 17468466257, 17313079576, 17157228256, 17000730958, 16843597295, 16685806988, 16527354537, 16368249729, 16208471476,
  16048013984, 15886966371, 15725227443, 15562791020, 15399650826, 15235800424, 15071233258, 14905942650, 14739938898, 14573197840,
  14405712354, 14237475124, 14068496704, 13898751415, 13728231467, 13556947567, 13384872778, 13212056293, 13038451253, 12864029403,
  12688781737, 12512698977, 12335771627, 12158010797, 11979385575, 11799885681, 11619500573, 11438219372, 11256053389, 11072968609,
  10888953177, 10703994904, 10518115532, 10331285911, 10143440658, 9954620321, 9764798428, 9573937863, 9382064487, 9189118139,
  8995134243, 8800038403, 8603851821, 8406545705, 8208099232, 8008496493, 7807713214, 7605723918, 7402509707, 7198046947,
  6992311139, 6785278557, 6576916892, 6367222106, 6156138869, 5943635353, 5729677998, 5514231071, 5297256377, 5078714137,
  4858560795, 4636750926, 4413235191, 4187972144, 3960889921, 3731926723, 3501015523, 3268082798, 3033047859, 2795822280,
  2556307501, 2314397960, 2069962563, 1822860346, 1572929205, 1319979556, 1063788877, 804085508, 540537670, 272724898,
  0]

private def eVec130 : List Nat :=
[0, 7006005, 13995935, 20969638, 27926963, 34867762, 41791886, 48699187, 55589518, 62462734,
  69318687, 76157234, 82978231, 89781535, 96567004, 103334495, 110083869, 116814986, 123527706, 130221892,
  136897406, 143554111, 150191872, 156810553, 163410021, 169990142, 176550784, 183091815, 189613105, 196114523,
  202595940, 209057228, 215498260, 221918908, 228319048, 234698554, 241057301, 247395168, 253712031, 260007768,
  266282260, 272535386, 278767027, 284977066, 291165384, 297331865, 303476394, 309598857, 315699138, 321777126,
  327832707, 333865771, 339876208, 345863907, 351828760, 357770660, 363689499, 369585170, 375457570, 381306593,
  387132136, 392934096, 398712372, 404466862, 410197467, 415904087, 421586624, 427244981, 432879061, 438488768,
  444074008, 449634686, 455170710, 460681987, 466168425, 471629935, 477066426, 482477811, 487864000, 493224907,
  498560446, 503870531, 509155078, 514414003, 519647224, 524854659, 530036227, 535191847, 540321440, 545424928,
  550502233, 555553279, 560577989, 565576289, 570548105, 575493362, 580411990, 585303915, 590169067, 595007377,
  599818776, 604603194, 609360565, 614090822, 618793900, 623469733, 628118257, 632739410, 637333129, 641899353,
  646438020, 650949072, 655432450, 659888095, 664315950, 668715959, 673088068, 677432221, 681748364, 686036446,
  690296414, 694528218, 698731807, 702907133, 707054147, 711172801, 715263051, 719324849, 723358152, 727362915,
  731339096, 735286653, 739205545, 743095732, 746957174, 750789833, 754593672, 758368654, 762114744, 765831907,
  769520109, 773179317, 776809498, 780410623, 783982659, 787525579, 791039354, 794523955, 797979356, 801405531,
  804802456, 808170105, 811508457, 814817487, 818097176, 821347501, 824568444, 827759985, 830922106, 834054790,
  837158021, 840231782, 843276060, 846290840, 849276109, 852231856, 855158068, 858054735, 860921847, 863759396,
  866567374, 869345772, 872094585, 874813806, 877503432, 880163457, 882793879, 885394695, 887965903, 890507502,
  893019492, 895501874, 897954649, 900377820, 902771388, 905135358, 907469733, 909774520, 912049724, 914295351,
  916511409, 918697906, 920854850, 922982252, 925080121, 927148468, 929187305, 931196644, 933176498, 935126881,
  937047807, 938939291, 940801349, 942633997, 944437253, 946211134, 947955658, 949670844, 951356713, 953013284,
  954640578, 956238617, 957807423, 959347019, 960857429, 962338675, 963790784, 965213780, 966607689, 967972537,
  969308352, 970615161, 971892992, 973141875, 974361837, 975552910, 976715124, 977848509, 978953097, 980028920,
  981076012, 982094404, 983084130, 984045226, 984977725, 985881665, 986757084, 987604019, 988422511, 989212601,
  989974330, 990707742, 991412881, 992089791, 992738519, 993359112, 993951617, 994516084, 995052561, 995561101,
  996041753, 996494571, 996919608, 997316917, 997686555, 998028575, 998343036, 998629993, 998889505, 999121631,
  999326430, 999503962, 999654288, 999777469, 999873568, 999942647, 999984769, 1000000000, 999988403, 999950044,
  999884988, 999793303, 999675054, 999530310, 999359138, 999161608, 998937788, 998687747, 998411556, 998109286,
  997781007, 997426791, 997046709, 996640835, 996209240, 995751999, 995269183, 994760868, 994227128, 993668037,
  993083671, 992474104, 991839412, 991179672, 990494960, 989785353, 989050926, 988291759, 987507927, 986699510,
  985866585, 985009230, 984127524, 983221546, 982291374, 981337088, 980358768, 979356493, 978330343, 977280398,
  976206738, 975109444, 973988596, 972844274, 971676561, 970485536, 969271282, 968033878, 966773408, 965489951,
  964183591, 962854408, 961502484, 960127902, 958730743, 957311090, 955869025, 954404629, 952917985, 951409177,
  949878285, 948325392, 946750582, 945153936, 943535536, 941895467, 940233809, 938550647, 936846061, 935120136,
  933372953, 931604595, 929815145, 928004685, 926173298, 924321066, 922448072, 920554399, 918640128, 916705342,
  914750124, 912774555, 910778718, 908762695, 906726568, 904670419, 902594330, 900498383, 898382660, 896247242,
  894092211, 891917648, 889723636, 887510323, 885277858, 883026388, 880756060, 878467019, 876159408, 873833370,
  871489048, 869126581, 866746110, 864347772, 861931706, 859498048, 857046932, 854578494, 852092867, 849590182,
  847070571, 844534164, 841981091, 839411479, 836825456, 834223148, 831604680, 828970177, 826319761, 823653557,
  820971684, 818274263, 815561414, 812833256, 810089906, 807331482, 804558098, 801769871, 798966914, 796149341,
  793317265, 790470796, 787610045, 784735123, 781846138, 778943198, 776026412, 773095885, 770151722, 767194030,
  764222912, 761238471, 758240810, 755230030, 752206233, 749169518, 746119985, 743057733, 739982859, 736895460,
  733795633, 730683474, 727559076, 724422535, 721273944, 718113396, 714940981, 711756793, 708560921, 705353455,
  702134484, 698904097, 695662382, 692409425, 689145314, 685870134, 682583971, 679286908, 675979029, 672660418,
  669331158, 665991330, 662641015, 659280295, 655909248, 652527956, 649136496, 645734946, 642323385, 638901890,
  635470536, 632029399, 628578555, 625118079, 621648045, 618168525, 614679594, 611181323, 607673784, 604157049,
  600631189, 597096273, 593552371, 589999552, 586437886, 582867439, 579288280, 575700475, 572104092, 568499195,
  564885851, 561264124, 557634080, 553995781, 550349292, 546694675, 543031994, 539361309, 535682683, 531996176,
  528301850, 524599764, 520889979, 517172552, 513447544, 509715012, 505975015, 502227609, 498472852, 494710801,
  490941510, 487165037, 483388564, 479612091, 475835618, 472059145, 468282672, 464506199, 460729726, 456953253,
  453176780, 449400307, 445623834, 441847361, 438070888, 434294415, 430517942, 426741469, 422964996, 419188523,
  415412050, 411635577, 407859104, 404082631, 400306158, 396529685, 392753212, 388976739, 385200266, 381423793,
  377647320, 373870847, 370094374, 366317901, 362541428, 358764955, 354988482, 351212009, 347435536, 343659063,
  339882590, 336106117, 332329644, 328553171, 324776698, 321000225, 317223752, 313447279, 309670806, 305894333,
  302117860, 298341387, 294564914, 290788441, 287011968, 283235495, 279459022, 275682549, 271906076, 268129603,
  264353130, 260576657, 256800184, 253023711, 249247238, 245470765, 241694292, 237917819, 234141346, 230364873,
  226588400, 222811927, 219035454, 215258981, 211482508, 207706035, 203929562, 200153089, 196376616, 192600143,
  188823670, 185047197, 181270724, 177494251, 173717778, 169941305, 166164832, 162388359, 158611886, 154835413,
  151058940, 147282467, 143505994, 139729521, 135953048, 132176575, 128400102, 124623629, 120847156, 117070683,
  113294210, 109517737, 105741264, 101964791, 98188318, 94411845, 90635372, 86858899, 83082426, 79305953,
  75529480, 71753006, 67976532, 64200058, 60423584, 56647110, 52870636, 49094162, 45317688, 41541214,
  37764740, 33988266, 30211792, 26435318, 22658844, 18882370, 15105896, 11329422, 7552948, 3776474,
  0]

private def u130 : List Nat :=
[0, 223607915, 446496329, 668665240, 890114645, 1110844541, 1330854924, 1550145792, 1768717141, 1986568968,
  2203701269, 2420114042, 2635807283, 2850780989, 3065035156, 3278569782, 3491384863, 3703480396, 3914856378, 4125512806,
  4335449677, 4544666988, 4753164737, 4960942921, 5168001538, 5374340585, 5579960061, 5784859963, 5989040290, 6192501039,
  6395242210, 6597263801, 6798565812, 6999148241, 7199011088, 7398154353, 7596578035, 7794282135, 7991266653, 8187531590,
  8383076946, 8577902723, 8772008922, 8965395545, 9158062594, 9350010071, 9541237979, 9731746321, 9921535100, 10110604319,
  10298953981, 10486584091, 10673494653, 10859685671, 11045157151, 11229909097, 11413941514, 11597254409, 11779847786, 11961721652,
  12142876014, 12323310877, 12503026249, 12682022136, 12860298545, 13037855484, 13214692960, 13390810981, 13566209554, 13740888688,
  13914848390, 14088088668, 14260609530, 14432410984, 14603493039, 14773855702, 14943498982, 15112422886, 15280627423, 15448112600,
  15614878424, 15780924904, 15946252045, 16110859855, 16274748341, 16437917509, 16600367365, 16762097914, 16923109161, 17083401110,
  17242973765, 17401827129, 17559961205, 17717375994, 17874071498, 18030047716, 18185304647, 18339842289, 18493660639, 18646759692,
  18799139443, 18950799884, 19101741007, 19251962802, 19401465256, 19550248356, 19698312087, 19845656432, 19992281374, 20138186894,
  20283372973, 20427839590, 20571586725, 20714614356, 20856922461, 20998511019, 21139380006, 21279529401, 21418959180, 21557669322,
  21695659804, 21832930604, 21969481701, 22105313074, 22240424702, 22374816565, 22508488643, 22641440919, 22773673374, 22905185991,
  23035978755, 23166051650, 23295404662, 23424037779, 23551950988, 23679144279, 23805617642, 23931371069, 24056404553, 24180718088,
  24304311670, 24427185296, 24549338964, 24670772674, 24791486426, 24911480224, 25030754071, 25149307973, 25267141938, 25384255973,
  25500650089, 25616324298, 25731278613, 25845513049, 25959027621, 26071822348, 26183897248, 26295252342, 26405887652, 26515803201,
  26624999013, 26733475115, 26841231533, 26948268296, 27054585433, 27160182975, 27265060954, 27369219402, 27472658352, 27575377839,
  27677377898, 27778658566, 27879219879, 27979061875, 28078184592, 28176588068, 28274272343, 28371237455, 28467483445, 28563010352,
  28657818216, 28751907078, 28845276976, 28937927951, 29029860042, 29121073288, 29211567727, 29301343397, 29390400335, 29478738578,
  29566358160, 29653259116, 29739441479, 29824905280, 29909650549, 29993677314, 30076985602, 30159575438, 30241446844, 30322599840,
  30403034444, 30482750670, 30561748531, 30640028037, 30717589193, 30794432001, 30870556461, 30945962568, 31020650313, 31094619683,
  31167870659, 31240403219, 31312217336, 31383312976, 31453690101, 31523348665, 31592288618, 31660509902, 31728012452, 31794796195,
  31860861052, 31926206935, 31990833746, 32054741380, 32117929720, 32180398640, 32242148003, 32303177660, 32363487449, 32423077196,
  32481946712, 32540095794, 32597524221, 32654231754, 32710218173, 32765483277, 32820026881, 32873848816, 32926948930, 32979327086,
  33030983168, 33081917071, 33132128704, 33181617991, 33230384870, 33278429292, 33325751222, 33372350638, 33418227530, 33463381899,
  33507813760, 33551523138, 33594510068, 33636774597, 33678316782, 33719136690, 33759234396, 33798609985, 33837263551, 33875195197,
  33912405031, 33948893172, 33984659744, 34019704879, 34054028715, 34087631397, 34120513076, 34152673907, 34184114051, 34214833674,
  34244832946, 34274112041, 34302671138, 34330510418, 34357630070, 34384030297, 34409711301, 34434673288, 34458916463, 34482441032,
  34505247201, 34527335176, 34548705163, 34569357371, 34589292008, 34608509280, 34627009390, 34644792539, 34661858925, 34678208743,
  34693842183, 34708759434, 34722960678, 34736446093, 34749215853, 34761270126, 34772609074, 34783232853, 34793141613, 34802335500,
  34810814654, 34818579205, 34825629276, 34831964980, 34837586421, 34842493695, 34846686886, 34850166069, 34852931307, 34854982651,
  34856320141, 34856943805, 34856853657, 34856049698, 34854531916, 34852300286, 34849354764, 34845695293, 34841321798, 34836234188,
  34830432354, 34823916169, 34816685488, 34808740144, 34800079951, 34790704702, 34780614168, 34769808098, 34758286216, 34746048222,
  34733093790, 34719422568, 34705034176, 34689928207, 34674104222, 34657561754, 34640300302, 34622319332, 34603618275, 34584196525,
  34564053438, 34543188328, 34521600469, 34499289089, 34476253372, 34452492452, 34428005412, 34402791281, 34376849031, 34350177572,
  34322775751, 34294642345, 34265776059, 34236175518, 34205839262, 34174765741, 34142953303, 34110400187, 34077104512, 34043064261,
  34008277264, 33972741177, 33936453445, 33899416192, 33861631585, 33823101672, 33783828339, 33743813520, 33703059110, 33661567688,
  33619340472, 33576379289, 33532685928, 33488262141, 33443109643, 33397230111, 33350625186, 33303296470, 33255245483, 33206473752,
  33156982768, 33106773983, 33055848812, 33004208632, 32951854734, 32898788419, 32845010949, 32790523548, 32735327402, 32679423608,
  32622813274, 32565497470, 32507477225, 32448753529, 32389327333, 32329199547, 32268371042, 32206842594, 32144614993, 32081688988,
  32018065286, 31953744553, 31888727413, 31823015123, 31756609455, 31689510775, 31621719518, 31553235961, 31484060335, 31414192946,
  31343633935, 31272383397, 31200442113, 31127810078, 31054487240, 30980473499, 30905768707, 30830372666, 30754285128, 30677505927,
  30600034712, 30521871079, 30443014572, 30363464820, 30283221256, 30202283258, 30120650292, 30038321619, 29955296886, 29871575382,
  29787156183, 29702038303, 29616220693, 29529702239, 29442481921, 29354558488, 29265930621, 29176596929, 29086555948, 28995806314,
  28904346409, 28812174539, 28719288927, 28625687978, 28531369886, 28436332354, 28340573416, 28244090917, 28146882433, 28048945757,
  27950278237, 27850877515, 27750740676, 27649864993, 27548247538, 27445885244, 27342774946, 27238913318, 27134296862, 27028921961,
  26922784846, 26815881587, 26708208103, 26599760094, 26490533264, 26380522923, 26269724173, 26158131895, 26045740735, 25932545087,
  25818539080, 25703716555, 25588071051, 25471595776, 25354283672, 25236127182, 25117118333, 24997248697, 24876509345, 24754890796,
  24632382962, 24508975074, 24384655635, 24259412227, 24133231444, 24006098735, 23877998203, 23748912363, 23618821771, 23487704586,
  23355535897, 23222286006, 23088560467, 22954367202, 22819692832, 22684518372, 22548851765, 22412690129, 22276124160, 22138979557,
  22001336606, 21863192296, 21724543573, 21585387343, 21445720467, 21305539764, 21164842007, 21023618022, 20881870395, 20739595759,
  20596790696, 20453451740, 20309575370, 20165151825, 20020183677, 19874667244, 19728598801, 19581974540, 19434784139, 19287030157,
  19138708630, 18989815502, 18840346665, 18690297944, 18539665096, 18388443804, 18236622754, 18084204419, 17931184262, 17777557663,
  17623319922, 17468466258, 17313079577, 17157228257, 17000730959, 16843597296, 16685806989, 16527354538, 16368249730, 16208471477,
  16048013985, 15886966372, 15725227444, 15562791021, 15399650827, 15235800425, 15071233259, 14905942651, 14739938899, 14573197841,
  14405712355, 14237475125, 14068496705, 13898751416, 13728231468, 13556947568, 13384872779, 13212056294, 13038451254, 12864029404,
  12688781738, 12512698978, 12335771628, 12158010798, 11979385576, 11799885682, 11619500574, 11438219373, 11256053390, 11072968610,
  10888953178, 10703994905, 10518115533, 10331285912, 10143440659, 9954620322, 9764798429, 9573937864, 9382064488, 9189118140,
  8995134244, 8800038404, 8603851822, 8406545706, 8208099233, 8008496494, 7807713215, 7605723919, 7402509708, 7198046948,
  6992311140, 6785278558, 6576916893, 6367222107, 6156138870, 5943635354, 5729677999, 5514231072, 5297256378, 5078714138,
  4858560796, 4636750927, 4413235192, 4187972145, 3960889922, 3731926724, 3501015524, 3268082799, 3033047860, 2795822281,
  2556307502, 2314397961, 2069962564, 1822860347, 1572929206, 1319979557, 1063788878, 804085509, 540537671, 272724899,
  0]

private def c170_out : List Nat :=
[0, 187709887, 374817649, 561323262, 747226701, 932527943, 1117226965, 1301323745, 1484818264, 1667710501,
  1850000438, 2031688057, 2212773341, 2393256274, 2573136841, 2752415028, 2931090822, 3109164210, 3286635181, 3463503724,
  3639769829, 3815433488, 3990494692, 4164953433, 4338809705, 4512063503, 4684714821, 4856763655, 5028210001, 5199053857,
  5369295220, 5538934089, 5707970463, 5876404342, 6044235727, 6211464619, 6378091019, 6544114930, 6709536354, 6874355294,
  7038571754, 7202185738, 7365197250, 7527606295, 7689412878, 7850617004, 8011218678, 8171217906, 8330614694, 8489409048,
  8647600973, 8805190476, 8962177562, 9118562238, 9274344509, 9429524381, 9584101859, 9738076948, 9891449654, 10044219981,
  10196387933, 10347953513, 10498916725, 10649277572, 10799036055, 10948192175, 11096745933, 11244697329, 11392046362, 11538793029,
  11684937327, 11830479252, 11975418799, 12119755961, 12263490730, 12406623097, 12549153051, 12691080579, 12832405668, 12973128302,
  13113248463, 13252766132, 13391681287, 13529993905, 13667703961, 13804811426, 13941316270, 14077218459, 14212517959, 14347214730,
  14481308732, 14614799920, 14747688246, 14879973660, 15011656108, 15142735531, 15273211868, 15403085053, 15532355016, 15661021683,
  15789084975, 15916544809, 16043401096, 16169653743, 16295302650, 16420347712, 16544788818, 16668625850, 16791858684, 16914487188,
  17036511223, 17157930641, 17278745287, 17398954994, 17518559606, 17637558976, 17755952968, 17873741459, 17990924333, 18107501484,
  18223472814, 18338838233, 18453597659, 18567751017, 18681298241, 18794239272, 18906574058, 19018302555, 19129424725, 19239940539,
  19349849973, 19459153009, 19567849637, 19675939852, 19783423656, 19890301057, 19996572068, 20102236709, 20207295005, 20311746987,
  20415592692, 20518832161, 20621465441, 20723492584, 20824913646, 20925728687, 21025937773, 21125540972, 21224538358, 21322930008,
  21420716003, 21517896429, 21614471373, 21710440928, 21805805188, 21900564253, 21994718225, 22088267208, 22181211310, 22273550640,
  22365285313, 22456415444, 22546941151, 22636862552, 22726179770, 22814892927, 22903002149, 22990507562, 23077409294, 23163707475,
  23249402235, 23334493707, 23418982022, 23502867315, 23586149719, 23668829369, 23750906400, 23832380947, 23913253146, 23993523132,
  24073191040, 24152257004, 24230721160, 24308583641, 24385844580, 24462504109, 24538562360, 24614019462, 24688875545, 24763130736,
  24836785161, 24909838944, 24982292207, 25054145070, 25125397655, 25196050086, 25266102484, 25335554968, 25404407653, 25472660651,
  25540314071, 25607368018, 25673822592, 25739677893, 25804934017, 25869591055, 25933649093, 25997108212, 26059968488, 26122229993,
  26183892793, 26244956949, 26305422516, 26365289542, 26424558071, 26483228140, 26541299780, 26598773015, 26655647863, 26711924335,
  26767602438, 26822682169, 26877163518, 26931046467, 26984330989, 27037017050, 27089104607, 27140593608, 27191483992, 27241775687,
  27291468613, 27340562680, 27389057786, 27436953821, 27484250663, 27530948179, 27577046225, 27622544644, 27667443267, 27711741913,
  27755440388, 27798538484, 27841035980, 27882932640, 27924228214, 27964922437, 28005015028, 28044505690, 28083394110, 28121679957,
  28159362883, 28196442522, 28232918488, 28268790376, 28304057761, 28338720197, 28372777216, 28406228328, 28439073020, 28471310752,
  28502940960, 28533963054, 28564376414, 28594180393, 28623374313, 28651957464, 28679929102, 28707288449, 28734034690, 28760166969,
  28785684390, 28810586012, 28834870847, 28858537857, 28881585951, 28904013978, 28925820725, 28947004911, 28967565176, 28987500079,
  29006808082, 29025487539, 29043536672, 29060956908, 29077749655, 29093916664, 29109459837, 29124380509, 29138679997, 29152359574,
  29165420519, 29177864094, 29189691542, 29200904087, 29211502909, 29221489196, 29230864117, 29239628822, 29247784443, 29255332067,
  29262272735, 29268607525, 29274337548, 29279463789, 29283987186, 29287908770, 29291229524, 29293950440, 29296072634, 29297597002,
  29298524395, 29298855673, 29298591734, 29297733400, 29296281472, 29294236734, 29291599950, 29288371864, 29284553232, 29280144789,
  29275147221, 29269561194, 29263387385, 29256626453, 29249279097, 29241345935, 29232827470, 29223724247, 29214036792, 29203766161,
  29192912379, 29181475942, 29169457327, 29156856989, 29143675362, 29129912860, 29115569875, 29100646778, 29085143884, 29069061521,
  29052399995, 29035159590, 29017340569, 28998943172, 28979967580, 28960413989, 28940282570, 28919573473, 28898286825, 28876422690,
  28853981147, 28830962252, 28807366036, 28783192506, 28758441645, 28733113409, 28707207732, 28680724479, 28653663531, 28626024744,
  28597807947, 28569012942, 28539639505, 28509687899, 28479158790, 28448051772, 28416366499, 28384102506, 28351259299, 28317836445,
  28283833390, 28249249547, 28214084859, 28178338672, 28142010301, 28105099028, 28067604100, 28029524731, 27990860100, 27951609451,
  27911771891, 27871346489, 27830332278, 27788728358, 27746533683, 27703747167, 27660367794, 27616394396, 27571826100, 27526661762,
  27480900080, 27434539706, 27387579245, 27340017254, 27291852365, 27243083035, 27193707670, 27143724623, 27093132193, 27041928755,
  26990112494, 26937681535, 26884633943, 26830967922, 26776681514, 26721772390, 26666238471, 26610077535, 26553287155, 26495865070,
  26437808678, 26379115601, 26319783037, 26259808325, 26199188650, 26137921092, 26076002653, 26013430210, 25950200508, 25886310201,
  25821755822, 25756533781, 25690640369, 25624071708, 25556823920, 25488892822, 25420274070, 25350963146, 25280955350, 25210245783,
  25138829340, 25066700691, 24993854268, 24920284246, 24845984588, 24770948871, 24695170344, 24618641901, 24541356043, 24463304841,
  24384479890, 24304872252, 24224472419, 24143270165, 24061254491, 23978413506, 23894734266, 23810202586, 23724802755, 23638517181,
  23551325859, 23463204718, 23374695776, 23285797293, 23196569108, 23107038466, 23017110947, 22926784748, 22836053780, 22744920469,
  22653382955, 22561439357, 22469087775, 22376321902, 22283144189, 22189552676, 22095545380, 22001120300, 21906270891, 21810990522,
  21715286237, 21619165162, 21522606685, 21425603948, 21328173499, 21230308445, 21132011326, 21033303832, 20934150187, 20834543247,
  20734485503, 20633984384, 20533027684, 20431612973, 20329737782, 20227399634, 20124596010, 20021329463, 19917597445, 19813392202,
  19708711078, 19603556661, 19497926262, 19391827802, 19285247898, 19178167563, 19070594737, 18962526536, 18854053652, 18745001782,
  18635451209, 18525398919, 18414841855, 18303776920, 18192200972, 18080110826, 17967503252, 17854369073, 17740710872, 17626525278,
  17511808870, 17396558178, 17280769678, 17164433605, 17047552527, 16930122759, 16812140572, 16693602154, 16574497178, 16454828200,
  16334591251, 16213782272, 16092397150, 15970431705, 15847881690, 15724742784, 15601003667, 15476666808, 15351727664, 15226181611,
  15100023944, 14973249877, 14845942310, 14718169616, 14589750450, 14460694419, 14330981239, 14200605403, 14069576692, 13937874012,
  13805491563, 13672518455, 13538853489, 13404490477, 13269423136, 13133645021, 12997149569, 12859930094, 12721996887, 12583325776,
  12443909632, 12303741130, 12162830816, 12021153000, 11878699883, 11735482164, 11591472895, 11446721259, 11301180385, 11154822008,
  11007637110, 10859616402, 10710750376, 10561050129, 10410484736, 10259043903, 10106717076, 9953493359, 9799384049, 9644355116,
  9488394688, 9331490560, 9173664456, 9014887207, 8855093412, 8694323599, 8532551274, 8369739302, 8205913518, 8041013739,
  7875075364, 7708023971, 7539880734, 7370616832, 7200211412, 7028648532, 6855903884, 6681951955, 6506773809, 6330345771,
  6152643298, 5973642620, 5793311376, 5611645477, 5428589535, 5244111660, 5058178228, 4870753433, 4681799003, 4491275073,
  4299137995, 4105342241, 3909838359, 3712584777, 3513509492, 3312550546, 3109640732, 2904706324, 2697666396, 2488432247,
  2276904991, 2062978676, 1846521731, 1627392593, 1405428392, 1180438520, 952199023, 720436093, 484814369, 244906223,
  0]

private def c171_out : List Nat :=
[0, 186465154, 372332482, 557601971, 742273607, 926347379, 1109823275, 1292701284, 1474981397, 1656663604,
  1837747898, 2018234271, 2198122717, 2377413230, 2556105804, 2734200436, 2911697122, 3088595860, 3264896647, 3440599482,
  3615704364, 3790211294, 3964120272, 4137431300, 4310144380, 4482259514, 4653776706, 4824695960, 4995017280, 5164740672,
  5333866141, 5502393694, 5670323337, 5837655078, 6004388924, 6170524883, 6336062964, 6501003176, 6665345528, 6829090029,
  6992236689, 7154785518, 7316736526, 7478089724, 7638845122, 7799002730, 7958562560, 8117524621, 8275888925, 8433655481,
  8590824300, 8747395393, 8903368769, 9058744438, 9213522410, 9367702694, 9521285298, 9674270231, 9826657501, 9978447115,
  10129639079, 10280233400, 10430230083, 10579629132, 10728430551, 10876634343, 11024240510, 11171249052, 11317659970, 11463473261,
  11608688923, 11753306952, 11897327343, 12040750089, 12183575181, 12325802609, 12467432362, 12608464426, 12748898786, 12888735424,
  13027974321, 13166615456, 13304658804, 13442104339, 13578952033, 13715201854, 13850853769, 13985907740, 14120363728, 14254221690,
  14387481579, 14520143347, 14652206940, 14783672302, 14914539372, 15044808086, 15174478375, 15303550166, 15432023381, 15559897939,
  15687173751, 15813850725, 15939928763, 16065407760, 16190287606, 16314568185, 16438249373, 16561331040, 16683813047, 16805695248,
  16926977488, 17047659602, 17167741434, 17287222838, 17406103678, 17524383830, 17642063179, 17759141618, 17875619048, 17991495378,
  18106770524, 18221444411, 18335516970, 18448988140, 18561857867, 18674126105, 18785792813, 18896857959, 19007321515, 19117183462,
  19226443784, 19335102474, 19443159530, 19550614956, 19657468760, 19763720957, 19869371568, 19974420620, 20078868144, 20182714177,
  20285958760, 20388601939, 20490643765, 20592084292, 20692923580, 20793161692, 20892798695, 20991834659, 21090269660, 21188103776,
  21285337088, 21381969681, 21478001644, 21573433069, 21668264050, 21762494684, 21856125072, 21949155315, 22041585521, 22133415796,
  22224646251, 22315276996, 22405308145, 22494739813, 22583572117, 22671805175, 22759439107, 22846474033, 22932910076, 23018747359,
  23103986005, 23188626140, 23272667888, 23356111376, 23438956729, 23521204073, 23602853535, 23683905240, 23764359315, 23844215885,
  23923475075, 24002137010, 24080201813, 24157669607, 24234540513, 24310814653, 24386492146, 24461573109, 24536057658, 24609945908,
  24683237972, 24755933960, 24828033984, 24899538158, 24970446594, 25040759400, 25110476682, 25179598542, 25248125079, 25316056387,
  25383392558, 25450133681, 25516279843, 25581831124, 25646787601, 25711149345, 25774916423, 25838088897, 25900666823, 25962650252,
  26024039229, 26084833794, 26145033980, 26204639815, 26263651320, 26322068510, 26379891393, 26437119972, 26493754243, 26549794195,
  26605239808, 26660091056, 26714347902, 26768010304, 26821078209, 26873551556, 26925430275, 26976714286, 27027403501, 27077497820,
  27126997134, 27175901323, 27224210258, 27271923798, 27319041790, 27365564069, 27411490460, 27456820772, 27501554805, 27545692342,
  27589233156, 27632177003, 27674523627, 27716272755, 27757424099, 27797977356, 27837932207, 27877288314, 27916045324, 27954202863,
  27991760541, 28028717946, 28065074648, 28100830197, 28135984119, 28170535920, 28204485081, 28237831059, 28270573286, 28302711168,
  28334244082, 28365171377, 28395492372, 28425206355, 28454312581, 28482810269, 28510698601, 28537976722, 28564643735, 28590698698,
  28616140625, 28640968478, 28665181167, 28688777543, 28711756396, 28734116448, 28755856344, 28776974647, 28797469826, 28817340242,
  28836584126, 28855202884, 28873197904, 28890570556, 28907322551, 28923455750, 28938971450, 28953870932, 28968155432, 28981826193,
  28994884441, 29007331382, 29019168206, 29030396058, 29041016091, 29051029440, 29060437221, 29069240532, 29077440426, 29085037912,
  29092034034, 29098429871, 29104226376, 29109424456, 29114025109, 29118029287, 29121437951, 29124252185, 29126472855, 29128100782,
  29129136795, 29129581764, 29129436480, 29128701717, 29127378230, 29125466753, 29122968004, 29119882709, 29116211576, 29111955264,
  29107114413, 29101689672, 29095681673, 29089091089, 29081918512, 29074164419, 29065829331, 29056913748, 29047418698, 29037344184,
  29026690679, 29015458634, 29003648481, 28991260630, 28978295472, 28964753375, 28950634688, 28935939702, 28920668724, 28904822038,
  28888399906, 28871402569, 28853830246, 28835683097, 28816961296, 28797664995, 28777794324, 28757349388, 28736330232, 28714736917,
  28692569478, 28669827928, 28646512254, 28622622421, 28598158368, 28573120008, 28547507191, 28521319780, 28494557613, 28467220502,
  28439308233, 28410820565, 28381757742, 28352120409, 28321908144, 28291120585, 28259757253, 28227817640, 28195301299, 28162207661,
  28128536126, 28094286620, 28059458477, 28024050998, 27988063453, 27951495077, 27914345072, 27876612605, 27838296908, 27799397077,
  27759912172, 27719841213, 27679183290, 27637937347, 27596102289, 27553677090, 27510660572, 27467051852, 27422849777, 27378053036,
  27332660274, 27286670088, 27240081029, 27192891720, 27145100613, 27096706107, 27047706549, 26998100233, 26947885528, 26897060614,
  26845623612, 26793572583, 26740905726, 26687621080, 26633716314, 26579189346, 26524037952, 26468259703, 26411852337, 26354813252,
  26297140069, 26238829987, 26179880346, 26120288332, 26060051026, 25999165433, 25937628433, 25875436776, 25812587119, 25749076001,
  25684899837, 25620054924, 25554537392, 25488343370, 25421468685, 25353909001, 25285659813, 25216716431, 25147073970, 25076727340,
  25005671225, 24933900074, 24861408079, 24788189224, 24714237106, 24639544998, 24564105819, 24487912098, 24410955934, 24333228954,
  24254722256, 24175426370, 24095331113, 24014425532, 23932697786, 23850134990, 23766723023, 23682446246, 23597287151, 23511225831,
  23424238333, 23336864765, 23249103396, 23160952486, 23072471874, 22983688806, 22894508861, 22804930236, 22714946842, 22624561104,
  22533771163, 22442575139, 22350971131, 22258952832, 22166522693, 22073678753, 21980419031, 21886741525, 21792639689, 21698106894,
  21603150182, 21507776680, 21411965777, 21315710614, 21219027738, 21121910258, 21024360713, 20926400793, 20827994721, 20729135354,
  20629825184, 20530071638, 20429862511, 20329195374, 20228067757, 20126477183, 20024421132, 19921902159, 19818917714, 19715460044,
  19611526494, 19507119650, 19402236825, 19296885938, 19191053608, 19084720847, 18977895595, 18870574967, 18762849657, 18654545361,
  18545742362, 18436437645, 18326628155, 18216310793, 18105482418, 17994139846, 17882279846, 17769893241, 17656982614, 17543544594,
  17429575760, 17315072642, 17200031716, 17084443217, 16968309713, 16851627519, 16734392906, 16616602061, 16498244659, 16379323255,
  16259833880, 16139772475, 16019134927, 15897917056, 15776114614, 15653723281, 15530731738, 15407142453, 15282950883, 15158152404,
  15032742311, 14906715817, 14780155824, 14653130703, 14525459111, 14397150654, 14268185048, 14138556786, 14008275649, 13877320543,
  13745685668, 13613460134, 13480542741, 13346927302, 13212607534, 13077576992, 12941829113, 12805357212, 12668171578, 12530248041,
  12391579471, 12252158543, 12111995802, 11971065560, 11829360017, 11686889872, 11543628177, 11399624114, 11254830814, 11109220010,
  10962782686, 10815509552, 10667391099, 10518438425, 10368620606, 10217927347, 10066348093, 9913871950, 9760510214, 9606228855,
  9451016001, 9294859446, 9137780915, 8979751240, 8820705018, 8660682779, 8499658028, 8337593629, 8174515419, 8010363214,
  7845172413, 7678868594, 7511472931, 7342956603, 7173298757, 7002483451, 6830486377, 6657282021, 6482851449, 6307170985,
  6130216086, 5951962981, 5772379311, 5591460986, 5409152618, 5225422317, 5040236459, 4853559238, 4665352382, 4475576026,
  4284186522, 4091138341, 3896382033, 3699876025, 3501548313, 3301336941, 3099174701, 2894987867, 2688695513, 2480208938,
  2269429256, 2056250515, 1840541143, 1622159579, 1400942952, 1176700653, 949208730, 718193373, 483319222, 244158649,
  0]

private def c172_m0 : List Nat :=
[0, 184538209, 368484345, 551838419, 734600441, 916770423, 1098348378, 1279334317, 1459728255, 1639530205,
  1818740182, 1997358201, 2175384278, 2352818430, 2529660673, 2705911025, 2881569504, 3056636128, 3231110917, 3404993890,
  3578285068, 3750984471, 3923092120, 4094608037, 4265532244, 4435864763, 4605605617, 4774754829, 4943312423, 5111278422,
  5278652851, 5445435734, 5611627096, 5777226961, 5942235355, 6106652303, 6270477830, 6433711961, 6596354722, 6758406138,
  6919866234, 7080735036, 7241012569, 7400698857, 7559793926, 7718297801, 7876210505, 8033532063, 8190262499, 8346401835,
  8501950095, 8656907301, 8811273475, 8965048639, 9118232813, 9270826017, 9422828270, 9574239590, 9725059996, 9875289504,
  10024928129, 10173975886, 10322432789, 10470298850, 10617574081, 10764258491, 10910352089, 11055854882, 11200766876, 11345088074,
  11488818479, 11631958092, 11774506912, 11916464935, 12057832157, 12198608570, 12338794165, 12478388931, 12617392853, 12755805915,
  12893628098, 13030859381, 13167499739, 13303549145, 13439007568, 13573874975, 13708151329, 13841836589, 13974930712, 14107433650,
  14239345351, 14370665760, 14501394817, 14631532458, 14761078614, 14890033211, 15018396171, 15146167409, 15273346836, 15399934356,
  15525929867, 15651333262, 15776144425, 15900363235, 16023989561, 16147023266, 16269464203, 16391312216, 16512567158, 16633228891,
  16753297285, 16872772218, 16991653579, 17109941268, 17227635193, 17344735269, 17461241419, 17577153573, 17692471669, 17807195651,
  17921325471, 18034861086, 18147802462, 18260149569, 18371902385, 18483060894, 18593625086, 18703594956, 18812970505, 18921751741,
  19029938675, 19137531326, 19244529716, 19350933872, 19456743828, 19561959623, 19666581300, 19770608907, 19874042496, 19976882124,
  20079127851, 20180779741, 20281837862, 20382302287, 20482173090, 20581450350, 20680134150, 20778224575, 20875721713, 20972625656,
  21068936498, 21164654336, 21259779271, 21354311404, 21448250840, 21541597684, 21634352049, 21726514045, 21818083784, 21909061381,
  21999446951, 22089240612, 22178442482, 22267052682, 22355071333, 22442498556, 22529334474, 22615579211, 22701232891, 22786295638,
  22870767578, 22954648835, 23037939534, 23120639801, 23202749760, 23284269536, 23365199252, 23445539032, 23525288999, 23604449274,
  23683019979, 23761001233, 23838393154, 23915195860, 23991409467, 24067034088, 24142069835, 24216516818, 24290375146, 24363644925,
  24436326261, 24508419263, 24579924038, 24650840689, 24721169316, 24790910015, 24860062879, 24928627997, 24996605454, 25063995333,
  25130797714, 25197012670, 25262640272, 25327680584, 25392133666, 25455999572, 25519278352, 25581970049, 25644074701, 25705592340,
  25766522992, 25826866676, 25886623406, 25945793189, 26004376025, 26062371909, 26119780828, 26176602764, 26232837688, 26288485565,
  26343546351, 26398019994, 26451906434, 26505205601, 26557917417, 26610041792, 26661578630, 26712527822, 26762889251, 26812662788,
  26861848295, 26910445622, 26958454608, 27005875079, 27052706851, 27098949725, 27144603491, 27189667925, 27234142790, 27278027835,
  27321322794, 27364027386, 27406141315, 27447664269, 27488595920, 27528935923, 27568683916, 27607839518, 27646402330, 27684371933,
  27721747889, 27758529739, 27794717004, 27830309180, 27865305742, 27899706141, 27933509801, 27966716121, 27999324472, 28031334197,
  28062744608, 28093554988, 28123764586, 28153372616, 28182378256, 28210780645, 28238578882, 28265772022, 28292359074, 28318338998,
  28343710701, 28368473033, 28392624782, 28416164668, 28439091338, 28461403355, 28483099189, 28504177205, 28524635637, 28544475853,
  28563699203, 28582307019, 28600300614, 28617681643, 28634451908, 28650612654, 28666165106, 28681110447, 28695449868, 28709184541,
  28722315622, 28734844247, 28746771511, 28758098516, 28768826346, 28778956067, 28788488727, 28797425331, 28805766838, 28813514244,
  28820668579, 28827230749, 28833201614, 28838582124, 28843373185, 28847575713, 28851190743, 28854219096, 28856661549, 28858518887,
  28859791933, 28860481436, 28860588126, 28860112715, 28859055894, 28857418338, 28855200732, 28852403742, 28849027986, 28845074061,
  28840542577, 28835434125, 28829749338, 28823488767, 28816652851, 28809242071, 28801256890, 28792698294, 28783566251, 28773861196,
  28763583543, 28752733686, 28741311999, 28729318836, 28716754530, 28703619393, 28689913682, 28675637668, 28660791601, 28645375708,
  28629390197, 28612835252, 28595711000, 28578017583, 28559755119, 28540923706, 28521523417, 28501554266, 28481016280, 28459909465,
  28438233803, 28415989251, 28393175742, 28369793186, 28345841467, 28321320405, 28296229835, 28270569566, 28244339382, 28217539040,
  28190168272, 28162227292, 28133716711, 28104636082, 28074985017, 28044763012, 28013969533, 27982604107, 27950666141, 27918155012,
  27885070618, 27851412269, 27817179244, 27782370789, 27746986117, 27711024408, 27674484807, 27637366524, 27599668634, 27561390175,
  27522530148, 27483087622, 27443061520, 27402450729, 27361254202, 27319470742, 27277099446, 27234139143, 27190588505, 27146446158,
  27101710683, 27056380614, 27010454558, 26963930950, 26916808174, 26869084563, 26820758395, 26771828025, 26722291619, 26672147285,
  26621393070, 26570027161, 26518047583, 26465451994, 26412238302, 26358404271, 26303947463, 26248865605, 26193156087, 26136816520,
  26079844096, 26022236146, 25963989849, 25905102280, 25845570439, 25785391200, 25724561308, 25663077416, 25600936061, 25538133655,
  25474666493, 25410530705, 25345722419, 25280237462, 25214071502, 25147220036, 25079678378, 25011441648, 24942504762, 24872862412,
  24802509056, 24731438897, 24659645929, 24587123764, 24513865690, 24439864643, 24365113171, 24289603396, 24213326970, 24136275018,
  24058438101, 23979806070, 23900368011, 23820112128, 23739025585, 23657094317, 23574302751, 23490633454, 23406066607, 23320578371,
  23234705770, 23148447100, 23061800629, 22974764617, 22887398903, 22799730732, 22711665684, 22623201956, 22534333459, 22445062619,
  22355387576, 22265306449, 22174817339, 22083913937, 21992598695, 21900869653, 21808724828, 21716162219, 21623175281, 21529757383,
  21435915569, 21341656965, 21246960959, 21151820693, 21056252715, 20960250132, 20863815484, 20766970461, 20669679287, 20571934818,
  20473739546, 20375100898, 20276006669, 20176454429, 20076441710, 19975966034, 19875024881, 19773620805, 19671751258, 19569408486,
  19466589833, 19363297887, 19259529959, 19155293970, 19050576537, 18945358674, 18839648319, 18733442589, 18626832176, 18519642777,
  18411954676, 18303764857, 18195070264, 18085867800, 17976154323, 17865926648, 17755181546, 17643909838, 17532114108, 17419790985,
  17306937049, 17193548828, 17079622799, 16965149197, 16850130590, 16734563293, 16618443577, 16501767630, 16384525125, 16266718618,
  16148344141, 16029397633, 15909874982, 15789772008, 15669084464, 15547808029, 15425931383, 15303456995, 15180380322, 15056696741,
  14932401546, 14807489950, 14682044854, 14556134631, 14429577936, 14302384377, 14174533668, 14046020303, 13916854063, 13787013854,
  13656493876, 13525383239, 13393580744, 13261080203, 13127875333, 12993959689, 12859326708, 12723969704, 12587898968, 12451090328,
  12313536655, 12175230624, 12036182781, 11896367437, 11755776792, 11614421544, 11472274746, 11329385581, 11185707178, 11041211272,
  10895888845, 10749730608, 10602727053, 10454889277, 10306186355, 10156607993, 10006143637, 9854782391, 9702535552, 9549369090,
  9395271133, 9240229476, 9084265843, 8927351065, 8769419741, 8610512399, 8450602546, 8289653045, 8127689733, 7964652425,
  7800576521, 7635387599, 7469106833, 7301705403, 7133162454, 6963462045, 6792579868, 6620490410, 6447174735, 6272609168,
  6096769166, 5919630959, 5741162186, 5561358758, 5380165287, 5197549883, 5013478922, 4827916598, 4640824639, 4452163180,
  4261888573, 4069955290, 3876313879, 3680922768, 3483709954, 3284613479, 3083566137, 2880494200, 2675316744, 2467945066,
  2258280281, 2046216437, 1831621963, 1614355296, 1394253566, 1171126165, 944749139, 714848680, 481089427, 243043752,
  0]

private def c172_out : List Nat :=
[0, 184530492, 368468935, 551815339, 734569716, 916732077, 1098302435, 1279280802, 1459667192, 1639461619,
  1818664098, 1997274644, 2175293273, 2352720001, 2529554846, 2705797826, 2881448958, 3056508262, 3230975756, 3404851460,
  3578135395, 3750827581, 3922928040, 4094436793, 4265353862, 4435679270, 4605413040, 4774555195, 4943105759, 5111064756,
  5278432209, 5445208144, 5611392585, 5776985557, 5941987085, 6106397195, 6270215912, 6433443261, 6596079268, 6758123958,
  6919577357, 7080439490, 7240710382, 7400390058, 7559478544, 7717975864, 7875882042, 8033197103, 8189921071, 8346053969,
  8501595820, 8656546646, 8810906470, 8964675312, 9117853194, 9270440135, 9422436155, 9573841273, 9724655506, 9874878871,
  10024511383, 10173553058, 10322003909, 10469863948, 10617133187, 10763811636, 10909899303, 11055396196, 11200302320, 11344617679,
  11488342276, 11631476112, 11774019185, 11915971492, 12057333029, 12198103788, 12338283761, 12477872935, 12616871297, 12755278831,
  12893095517, 13030321334, 13166956258, 13303000261, 13438453313, 13573315380, 13707586426, 13841266410, 13974355289, 14106853015,
  14238759536, 14370074797, 14500798738, 14630931295, 14760472399, 14889421977, 15017779949, 15145546232, 15272720736, 15399303365,
  15525294018, 15650692587, 15775498957, 15899713006, 16023334604, 16146363613, 16268799887, 16390643270, 16511893615, 16632550783,
  16752614645, 16872085079, 16990961973, 17109245228, 17226934752, 17344030460, 17460532275, 17576440127, 17691753954, 17806473700,
  17920599316, 18034130761, 18147067999, 18259411002, 18371159747, 18482314218, 18592874405, 18702840303, 18812211913, 18920989243,
  19029172305, 19136761116, 19243755699, 19350156082, 19455962298, 19561174386, 19665792389, 19769816355, 19873246337, 19976082390,
  20078324575, 20179972956, 20281027602, 20381488584, 20481355978, 20580629862, 20679310319, 20777397434, 20874891295, 20971791994,
  21068099624, 21163814284, 21258936073, 21353465093, 21447401449, 21540745247, 21633496598, 21725655612, 21817222403, 21908197084,
  21998579771, 22088370582, 22177569635, 22266177050, 22354192949, 22441617453, 22528450685, 22614692768, 22700343826, 22785403984,
  22869873367, 22953752100, 23037040307, 23119738114, 23201845646, 23283363027, 23364290380, 23444627830, 23524375498, 23603533507,
  23682101977, 23760081028, 23837470779, 23914271347, 23990482847, 24066105393, 24141139098, 24215584071, 24289440420, 24362708251,
  24435387671, 24507478789, 24578981712, 24649896542, 24720223380, 24789962321, 24859113459, 24927676882, 24995652675, 25063040921,
  25129841700, 25196055086, 25261681149, 25326719953, 25391171558, 25455036018, 25518313382, 25581003694, 25643106992, 25704623307,
  25765552666, 25825895088, 25885650587, 25944819169, 26003400835, 26061395579, 26118803389, 26175624245, 26231858120, 26287504978,
  26342564775, 26397037459, 26450922970, 26504221238, 26556932184, 26609055720, 26660591748, 26711540160, 26761900838, 26811673654,
  26860858469, 26909455134, 26957463487, 27004883355, 27051714553, 27097956882, 27143610132, 27188674079, 27233148487, 27277033103,
  27320327661, 27363031881, 27405145467, 27446668107, 27487599473, 27527939220, 27567686985, 27606842387, 27645405027, 27683374487,
  27720750328, 27757532091, 27793719297, 27829311442, 27864308001, 27898708424, 27932512136, 27965718536, 27998326995, 28030336855,
  28061747429, 28092558000, 28122767816, 28152376091, 28181382003, 28209784692, 28237583256, 28264776750, 28291364183, 28317344515,
  28342716652, 28367479445, 28391631682, 28415172083, 28438099294, 28460411878, 28482108306, 28503186942, 28523646021, 28543486910,
  28562710959, 28581319499, 28599313845, 28616695650, 28633466717, 28649628289, 28665181592, 28680127809, 28694468131, 28708203730,
  28721335761, 28733865361, 28745793624, 28757121652, 28767850529, 28777981320, 28787515075, 28796452797, 28804795446, 28812544016,
  28819699539, 28826262920, 28832235018, 28837616785, 28842409125, 28846612954, 28850229307, 28853259006, 28855702827, 28857561554,
  28858836012, 28859526949, 28859635094, 28859161159, 28858105836, 28856469799, 28854253733, 28851458304, 28848084129, 28844131806,
  28839601945, 28834495136, 28828812012, 28822553125, 28815718913, 28808309857, 28800326420, 28791769588, 28782639328, 28772936075,
  28762660244, 28751812228, 28740392402, 28728401119, 28715838712, 28702705493, 28689001719, 28674727660, 28659883566, 28644469665,
  28628486164, 28611933247, 28594811042, 28577119689, 28558859308, 28540029995, 28520631824, 28500664808, 28480128975, 28459024331,
  28437350856, 28415108508, 28392297221, 28368916904, 28344967441, 28320448651, 28295360370, 28269702406, 28243474544, 28216676541,
  28189308127, 28161369518, 28132861324, 28103783098, 28074134452, 28043914881, 28013123853, 27981760893, 27949825409, 27917316777,
  27884234895, 27850579074, 27816348592, 27781542695, 27746160596, 27710201475, 27673664477, 27636548812, 27598853554, 27560577742,
  27521720376, 27482280525, 27442257114, 27401649027, 27360455218, 27318674491, 27276305942, 27233348400, 27189800536, 27145660977,
  27100928304, 27055601051, 27009677824, 26963157058, 26916037138, 26868316396, 26819993110, 26771065635, 26721532137, 26671390724,
  26620639444, 26569276482, 26517299864, 26464707248, 26411496541, 26357665508, 26303211710, 26248132875, 26192426392, 26136089872,
  26079120507, 26021515628, 25963272415, 25904387942, 25844859208, 25784683088, 25723856326, 25662375577, 25600237376, 25537438135,
  25473974150, 25409841551, 25345036465, 25279554720, 25213391983, 25146543750, 25079005337, 25010771863, 24941838244, 24872199171,
  24801849103, 24730782243, 24658992585, 24586473740, 24513218997, 24439221291, 24364473171, 24288966759, 24212693706, 24135645137,
  24057811613, 23979182985, 23899748340, 23819495881, 23738412771, 23656484947, 23573696834, 23490031000, 23405467626, 23319982872,
  23234113754, 23147858566, 23061215577, 22974183047, 22886820815, 22799156127, 22711094562, 22622634317, 22533769303, 22444501945,
  22354830384, 22264752740, 22174267112, 22083367193, 21992055434, 21900329874, 21808188532, 21715629406, 21622645950, 21529231535,
  21435393203, 21341138081, 21246445558, 21151308775, 21055744279, 20959745179, 20863314014, 20766472473, 20669184781, 20571443794,
  20473252004, 20374616838, 20275526091, 20175977333, 20075968096, 19975495902, 19874558231, 19773157638, 19671291573, 19568952283,
  19466137112, 19362848648, 19259084203, 19154851696, 19050137746, 18944923365, 18839216493, 18733014245, 18626407315, 18519221399,
  18411536780, 18303350443, 18194659333, 18085460351, 17975750356, 17865526163, 17754784543, 17643516317, 17531724070, 17419404430,
  17306553976, 17193169238, 17079246692, 16964776572, 16849761448, 16734197634, 16618081401, 16501408936, 16384169914, 16266366890,
  16147995895, 16029052870, 15909533702, 15789434211, 15668750149, 15547477196, 15425604033, 15303133128, 15180059938, 15056379839,
  14932088126, 14807180012, 14681738398, 14555831657, 14429278445, 14302088368, 14174241141, 14045731259, 13916568502, 13786731775,
  13656215279, 13525108125, 13393309112, 13260812053, 13127610665, 12993698503, 12859069004, 12723715483, 12587648229, 12450843072,
  12313292882, 12174990333, 12035945972, 11896134110, 11755546947, 11614195182, 11472051867, 11329166184, 11185491264, 11040998840,
  10895679896, 10749525142, 10602525069, 10454690775, 10305991336, 10156416457, 10005955583, 9854597820, 9702354464, 9549191485,
  9395097011, 9240058836, 9084098685, 8927187390, 8769259548, 8610355688, 8450449317, 8289503298, 8127543468, 7964509643,
  7800437222, 7635251783, 7468974500, 7301576552, 7133037086, 6963340159, 6792461465, 6620375489, 6447063296, 6272501211,
  6096664692, 5919529967, 5741064676, 5561264730, 5380074742, 5197462821, 5013395343, 4827836502, 4640748026, 4452090049,
  4261818924, 4069889123, 3876251195, 3680863567, 3483654235, 3284561243, 3083517383, 2880448929, 2675274955, 2467906760,
  2258245457, 2046185096, 1831594104, 1614330919, 1394232672, 1171108753, 944735210, 714838233, 481082462, 243040269,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 620 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 490 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103587774 104390780 1000000 tailC_130_1024 490 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 341800254418 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    341800254418 * 803006 ^ 120 ≤ 2 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 620, (runPrimalTours 620 130 1024 120 (gsInitList180 620)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 620) (b := 130) (epsP := 1024) (s_sub_b := 490) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103587774) (bp := 104390780) (p := 803006) (q := 1000000)
    (D := 1000000000) (A := 341800254418) (B := 2) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 620 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 450) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 620 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 449) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 620 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 448) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 620 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 448) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 620 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 620 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 620 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 620 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 620 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 620 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 620 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 620 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 184529073 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 620 W14_D_FIN W14_EPS_172 (runCone 620 w14OuterCone c172_out) = 184529073 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 184529073 D24 (2445516 * 2445516) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 620 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 620 620 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 620 620 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 620, (gsSchedUQ24_180 620 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 620 w14OuterStages = (runPrimalTours 620 172 W14_EPS_172 18 (runPrimalTours 620 171 W14_EPS_172 2 (runPrimalTours 620 170 W14_EPS_172 9 (runPrimalTours 620 130 W14_EPS_PRE 120 (gsInitList180 620))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 620 w14OuterStages = (runPrimalTours 620 172 44000 18 (runPrimalTours 620 171 44000 2 (runPrimalTours 620 170 44000 9 (runPrimalTours 620 130 1024 120 (gsInitList180 620))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 620, (runPrimalTours 620 170 44000 9 (runPrimalTours 620 130 1024 120 (gsInitList180 620))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 620, (runPrimalTours 620 171 44000 2 (runPrimalTours 620 170 44000 9 (runPrimalTours 620 130 1024 120 (gsInitList180 620)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 620 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 620) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 620) (le_refl 620)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 620) (le_refl 620)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 184529073 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 620 W14_D_FIN W14_EPS_172
            (runCone 620 w14OuterCone (gsSchedUQ24_180 620 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 620 W14_D_FIN W14_EPS_172 (runCone 620 w14OuterCone c172_out) := hmono_n
      _ = 184529073 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((184529073 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2445516 * 2445516 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
