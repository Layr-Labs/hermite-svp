import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 532` Hermite Multiplier (`gamma = 1134685 / 10000 = 113.468500`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 169x2 -> 170x2 -> 171x2 -> 172x25` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `158763632` (`gamma_exact = 113.468464 <= 113.468500`).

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
def W14_GAMMA_NUM : Nat := 1134685
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 2 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 25 W14_EPS_172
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
[0, 1341246528, 2677441280, 4008584256, 5334675456, 6655714880, 7971702528, 9282638400, 10588522496, 11889354816,
  13185135360, 14475864128, 15761541120, 17042166336, 18317739776, 19588261440, 20853731328, 22114149440, 23369515776, 24619830336,
  25865093120, 27105304128, 28340463360, 29570570816, 30795626496, 32015630400, 33230582528, 34440482880, 35645331456, 36845128256,
  38039873280, 39229566528, 40414208000, 41593797696, 42768335616, 43937821760, 45102256128, 46261638720, 47415969536, 48565248576,
  49709475840, 50848651328, 51982775040, 53111846976, 54235867136, 55354835520, 56468752128, 57577616960, 58681430016, 59780191296,
  60873900800, 61962558528, 63046164480, 64124718656, 65198221056, 66266671680, 67330070528, 68388417600, 69441712896, 70489956416,
  71533148160, 72571288128, 73604376320, 74632412736, 75655397376, 76673330240, 77686211328, 78694040640, 79696818176, 80694543936,
  81687217920, 82674840128, 83657410560, 84634929216, 85607396096, 86574811200, 87537174528, 88494486080, 89446745856, 90393953856,
  91336110080, 92273214528, 93205267200, 94132268096, 95054217216, 95971114560, 96882960128, 97789753920, 98691495936, 99588186176,
  100479824640, 101366411328, 102247946240, 103124429376, 103995860736, 104862240320, 105723568128, 106579844160, 107431068416, 108277240896,
  109118361600, 109954430528, 110785447680, 111611413056, 112432326656, 113248188480, 114058998528, 114864756800, 115665463296, 116461118016,
  117251720960, 118037272128, 118817771520, 119593219136, 120363614976, 121128959040, 121889251328, 122644491840, 123394680576, 124139817536,
  124879902720, 125614936128, 126344917760, 127069847616, 127789725696, 128504552000, 129214326528, 129919049280, 130618720256, 131313339456,
  132002906880, 132687422528, 133366886400, 134041298496, 134710658816, 135374967360, 136034224128, 136688429120, 137337582336, 137981683776,
  138620733440, 139254731328, 139883677440, 140507571776, 141126414336, 141740205120, 142348944128, 142952631360, 143551266816, 144144850496,
  144733382400, 145316862528, 145895290880, 146468667456, 147036992256, 147600265280, 148158486528, 148711656000, 149259773696, 149802839616,
  150340853760, 150873816128, 151401726720, 151924585536, 152442392576, 152955147840, 153462851328, 153965503040, 154463102976, 154955651136,
  155443147520, 155925592128, 156402984960, 156875326016, 157342615296, 157804852800, 158262038528, 158714172480, 159161254656, 159603285056,
  160040263680, 160472190528, 160899065600, 161320888896, 161737660416, 162149380160, 162556048128, 162957664320, 163354228736, 163745741376,
  164132202240, 164513611328, 164889968640, 165261274176, 165627527936, 165988729920, 166344880128, 166695978560, 167042025216, 167383020096,
  167718963200, 168049854528, 168375694080, 168696481856, 169012217856, 169322902080, 169628534528, 169929115200, 170224644096, 170515121216,
  170800546560, 171080920128, 171356241920, 171626511936, 171891730176, 172151896640, 172407011328, 172657074240, 172902085376, 173142044736,
  173376952320, 173606808128, 173831612160, 174051364416, 174266064896, 174475713600, 174680310528, 174879855680, 175074349056, 175263790656,
  175448180480, 175627518528, 175801804800, 175971039296, 176135222016, 176294352960, 176448432128, 176597459520, 176741435136, 176880358976,
  177014231040, 177143051328, 177266819840, 177385536576, 177499201536, 177607814720, 177711376128, 177809885760, 177903343616, 177991749696,
  178075104000, 178153406528, 178226657280, 178294856256, 178358003456, 178416098880, 178469142528, 178517134400, 178560074496, 178597962816,
  178630799360, 178658584128, 178681317120, 178698998336, 178711627776, 178719205440, 178721731328, 178719205440, 178711627776, 178698998336,
  178681317120, 178658584128, 178630799360, 178597962816, 178560074496, 178517134400, 178469142528, 178416098880, 178358003456, 178294856256,
  178226657280, 178153406528, 178075104000, 177991749696, 177903343616, 177809885760, 177711376128, 177607814720, 177499201536, 177385536576,
  177266819840, 177143051328, 177014231040, 176880358976, 176741435136, 176597459520, 176448432128, 176294352960, 176135222016, 175971039296,
  175801804800, 175627518528, 175448180480, 175263790656, 175074349056, 174879855680, 174680310528, 174475713600, 174266064896, 174051364416,
  173831612160, 173606808128, 173376952320, 173142044736, 172902085376, 172657074240, 172407011328, 172151896640, 171891730176, 171626511936,
  171356241920, 171080920128, 170800546560, 170515121216, 170224644096, 169929115200, 169628534528, 169322902080, 169012217856, 168696481856,
  168375694080, 168049854528, 167718963200, 167383020096, 167042025216, 166695978560, 166344880128, 165988729920, 165627527936, 165261274176,
  164889968640, 164513611328, 164132202240, 163745741376, 163354228736, 162957664320, 162556048128, 162149380160, 161737660416, 161320888896,
  160899065600, 160472190528, 160040263680, 159603285056, 159161254656, 158714172480, 158262038528, 157804852800, 157342615296, 156875326016,
  156402984960, 155925592128, 155443147520, 154955651136, 154463102976, 153965503040, 153462851328, 152955147840, 152442392576, 151924585536,
  151401726720, 150873816128, 150340853760, 149802839616, 149259773696, 148711656000, 148158486528, 147600265280, 147036992256, 146468667456,
  145895290880, 145316862528, 144733382400, 144144850496, 143551266816, 142952631360, 142348944128, 141740205120, 141126414336, 140507571776,
  139883677440, 139254731328, 138620733440, 137981683776, 137337582336, 136688429120, 136034224128, 135374967360, 134710658816, 134041298496,
  133366886400, 132687422528, 132002906880, 131313339456, 130618720256, 129919049280, 129214326528, 128504552000, 127789725696, 127069847616,
  126344917760, 125614936128, 124879902720, 124139817536, 123394680576, 122644491840, 121889251328, 121128959040, 120363614976, 119593219136,
  118817771520, 118037272128, 117251720960, 116461118016, 115665463296, 114864756800, 114058998528, 113248188480, 112432326656, 111611413056,
  110785447680, 109954430528, 109118361600, 108277240896, 107431068416, 106579844160, 105723568128, 104862240320, 103995860736, 103124429376,
  102247946240, 101366411328, 100479824640, 99588186176, 98691495936, 97789753920, 96882960128, 95971114560, 95054217216, 94132268096,
  93205267200, 92273214528, 91336110080, 90393953856, 89446745856, 88494486080, 87537174528, 86574811200, 85607396096, 84634929216,
  83657410560, 82674840128, 81687217920, 80694543936, 79696818176, 78694040640, 77686211328, 76673330240, 75655397376, 74632412736,
  73604376320, 72571288128, 71533148160, 70489956416, 69441712896, 68388417600, 67330070528, 66266671680, 65198221056, 64124718656,
  63046164480, 61962558528, 60873900800, 59780191296, 58681430016, 57577616960, 56468752128, 55354835520, 54235867136, 53111846976,
  51982775040, 50848651328, 49709475840, 48565248576, 47415969536, 46261638720, 45102256128, 43937821760, 42768335616, 41593797696,
  40414208000, 39229566528, 38039873280, 36845128256, 35645331456, 34440482880, 33230582528, 32015630400, 30795626496, 29570570816,
  28340463360, 27105304128, 25865093120, 24619830336, 23369515776, 22114149440, 20853731328, 19588261440, 18317739776, 17042166336,
  15761541120, 14475864128, 13185135360, 11889354816, 10588522496, 9282638400, 7971702528, 6655714880, 5334675456, 4008584256,
  2677441280, 1341246528, 0]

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
[0, 192102304, 383485315, 574149035, 764093467, 953318612, 1141824471, 1329611044, 1516678330, 1703026327,
  1888655032, 2073564440, 2257754546, 2441225343, 2623976821, 2806008971, 2987321781, 3167915236, 3347789322, 3526944023,
  3705379321, 3883095197, 4060091631, 4236368604, 4411926095, 4586764082, 4760882543, 4934281456, 5106960799, 5278920549,
  5450160684, 5620681181, 5790482018, 5959563174, 6127924627, 6295566355, 6462488338, 6628690556, 6794172990, 6958935621,
  7122978431, 7286301404, 7448904523, 7610787774, 7771951142, 7932394614, 8092118179, 8251121825, 8409405544, 8566969327,
  8723813167, 8879937058, 9035340996, 9190024977, 9343989000, 9497233065, 9649757173, 9801561326, 9952645529, 10103009787,
  10252654107, 10401578498, 10549782970, 10697267535, 10844032206, 10990076997, 11135401925, 11280007007, 11423892263, 11567057713,
  11709503378, 11851229282, 11992235450, 12132521907, 12272088681, 12410935800, 12549063293, 12686471191, 12823159525, 12959128328,
  13094377634, 13228907477, 13362717892, 13495808915, 13628180584, 13759832935, 13890766007, 14020979839, 14150474469, 14279249937,
  14407306282, 14534643545, 14661261765, 14787160982, 14912341236, 15036802567, 15160545014, 15283568615, 15405873410, 15527459436,
  15648326730, 15768475328, 15887905266, 16006616577, 16124609295, 16241883451, 16358439075, 16474276196, 16589394840, 16703795031,
  16817476792, 16930440143, 17042685102, 17154211684, 17265019901, 17375109762, 17484481273, 17593134437, 17701069253, 17808285716,
  17914783816, 18020563541, 18125624873, 18229967789, 18333592261, 18436498257, 18538685737, 18640154657, 18740904965, 18840936604,
  18940249509, 19038843608, 19136718821, 19233875059, 19330312226, 19426030215, 19521028911, 19615308187, 19708867905, 19801707917,
  19893828062, 19985228165, 20075908037, 20165867474, 20255106256, 20343624145, 20431420920, 20518496379, 20604850338, 20690482628,
  20775393097, 20859581608, 20943048046, 21025792305, 21107814294, 21189113937, 21269691171, 21349545949, 21428678235, 21507088006,
  21584775253, 21661739978, 21737982195, 21813501928, 21888299214, 21962374099, 22035726640, 22108356904, 22180264966, 22251450911,
  22321914833, 22391656834, 22460677024, 22528975521, 22596552449, 22663407940, 22729542132, 22794955170, 22859647204, 22923618391,
  22986868891, 23049398870, 23111208498, 23172297949, 23232667401, 23292317036, 23351247044, 23409457626, 23466948986, 23523721328,
  23579774859, 23635109783, 23689726308, 23743624639, 23796804981, 23849267544, 23901012536, 23952040163, 24002350629, 24051944134,
  24100820876, 24148981049, 24196424845, 24243152451, 24289164051, 24334459822, 24379039938, 24422904566, 24466053869, 24508488004,
  24550207120, 24591211363, 24631500872, 24671075778, 24709936204, 24748082263, 24785514060, 24822231689, 24858235236, 24893524775,
  24928100369, 24961962069, 24995109915, 25027543935, 25059264143, 25090270540, 25120563114, 25150141839, 25179006673, 25207157557,
  25234594418, 25261317164, 25287325686, 25312619857, 25337199531, 25361064542, 25384214705, 25406649812, 25428369634, 25449373919,
  25469662392, 25489234753, 25508090676, 25526229809, 25543651773, 25560356159, 25576342530, 25591610417, 25606159321, 25619988707,
  25633098006, 25645486612, 25657153880, 25668099126, 25678321622, 25687820598, 25696595236, 25704644671, 25711967987, 25718564212,
  25724432317, 25729571214, 25733979749, 25737656699, 25740600768, 25742810582, 25744284682, 25745021516, 25745019434, 25744276674,
  25742791355, 25740561459, 25737584818, 25733859087, 25729381711, 25724154813, 25718180561, 25711461004, 25703998027, 25695793563,
  25686849508, 25677168441, 25666751581, 25655600754, 25643717749, 25631104318, 25617762176, 25603693000, 25588898430, 25573380069,
  25557139437, 25540178062, 25522497434, 25504099005, 25484984190, 25465154366, 25444610824, 25423354864, 25401387750, 25378710705,
  25355324915, 25331231477, 25306431499, 25280926050, 25254716160, 25227802819, 25200186978, 25171869548, 25142851398, 25113133306,
  25082716061, 25051600411, 25019787065, 24987276688, 24954069903, 24920167968, 24885572656, 24850284331, 24814303430, 24777630228,
  24740264958, 24702207925, 24663459270, 24624019088, 24583888159, 24543066479, 24501553996, 24459350610, 24416456173, 24372870487,
  24328593305, 24283624459, 24237963599, 24191610322, 24144564171, 24096824774, 24048391565, 23999263923, 23949441312, 23898922995,
  23847708618, 23795797469, 23743188625, 23689881101, 23635873847, 23581165749, 23525755786, 23469642709, 23412825197, 23355301860,
  23297071235, 23238131956, 23178482407, 23118120892, 23057045636, 22995255043, 22932747306, 22869520130, 22805571547, 22740899403,
  22675501274, 22609374954, 22542517790, 22474927423, 22406600940, 22337535613, 22267728513, 22197176574, 22125876632, 22053825359,
  21981019258, 21907454713, 21833127954, 21758035051, 21682171922, 21605534269, 21528117794, 21449917809, 21370929415, 21291147493,
  21210566689, 21129181396, 21046985745, 20963973576, 20880138427, 20795473507, 20709971758, 20623625624, 20536427130, 20448367849,
  20359438852, 20269630658, 20178933179, 20087335647, 19994826564, 19901393512, 19807023084, 19711700731, 19615410555, 19518135070,
  19419854835, 19320548006, 19220189672, 19118750137, 19016834953, 18914452043, 18811588028, 18708223924, 18604367672, 18500016391,
  18395260777, 18289926529, 18184093934, 18077759979, 17970921612, 17863575738, 17755719218, 17647348871, 17538461470, 17429047840,
  17319110569, 17208646289, 17097651582, 16986122981, 16874056967, 16761443777, 16648285984, 16534579907, 16420321820, 16305507915,
  16190127869, 16074184243, 15957673071, 15840590299, 15722931818, 15604693453, 15485870960, 15366460024, 15246449330, 15125841351,
  15004631549, 14882815305, 14760387920, 14637344611, 14513768285, 14389727320, 14265040378, 14139717071, 14013737120, 13887095025,
  13759800573, 13631832675, 13503185539, 13373948281, 13244019709, 13113393642, 12982063804, 12850023757, 12717266946, 12583786694,
  12449593298, 12314662595, 12178987464, 12042560589, 11905392525, 11767457592, 11628747999, 11489274455, 11349010022, 11208003893,
  11066209209, 10923597714, 10780160403, 10635887998, 10490771003, 10344820528, 10198005662, 10050316124, 9901741372, 9752270527,
  9601914899, 9450640475, 9298435398, 9145287481, 8991218464, 8836199198, 8680164300, 8523154319, 8365142781, 8206092572,
  8046029551, 7884893558, 7722720017, 7559434533, 7395058307, 7229562547, 7062926430, 6895134047, 6726161124, 6555982183,
  6384578328, 6211925924, 6038000471, 5862778245, 5686226935, 5508342505, 5329069624, 5148376463, 4966229464, 4782592893,
  4597428555, 4410696670, 4222353684, 4032354170, 3840648791, 3647196099, 3451924231, 3254771389, 3055670544, 2854548175,
  2651323592, 2445908369, 2238203945, 2028104760, 1815479719, 1600187857, 1382067072, 1160927778, 936547455, 708654441,
  476916959, 240914542, 0]

private def eVec130 : List Nat :=
[0, 8589416, 17151880, 25687160, 34195023, 42675242, 51127589, 59551836, 67947761, 76315140,
  84653753, 92963381, 101243805, 109494810, 117716182, 125907708, 134069178, 142200382, 150301113, 158371166,
  166410335, 174418420, 182395219, 190340534, 198254167, 206135925, 213985613, 221803039, 229588014, 237340351,
  245059861, 252746363, 260399672, 268019608, 275605993, 283158649, 290677400, 298162075, 305612501, 313028509,
  320409930, 327756600, 335068354, 342345029, 349586466, 356792507, 363962994, 371097773, 378196691, 385259597,
  392286343, 399276781, 406230765, 413148153, 420028803, 426872575, 433679331, 440448936, 447181255, 453876156,
  460533509, 467153185, 473735058, 480279003, 486784896, 493252618, 499682048, 506073070, 512425567, 518739426,
  525014536, 531250785, 537448066, 543606273, 549725300, 555805046, 561845408, 567846287, 573807587, 579729211,
  585611066, 591453060, 597255102, 603017103, 608738977, 614420638, 620062004, 625662992, 631223524, 636743519,
  642222903, 647661600, 653059537, 658416643, 663732848, 669008084, 674242284, 679435385, 684587322, 689698035,
  694767464, 699795550, 704782238, 709727471, 714631197, 719493364, 724313922, 729092822, 733830017, 738525463,
  743179114, 747790929, 752360866, 756888887, 761374954, 765819030, 770221081, 774581073, 778898974, 783174755,
  787408386, 791599840, 795749090, 799856113, 803920886, 807943385, 811923592, 815861488, 819757054, 823610274,
  827421135, 831189622, 834915723, 838599428, 842240727, 845839612, 849396076, 852910115, 856381723, 859810898,
  863197638, 866541943, 869843814, 873103252, 876320262, 879494848, 882627017, 885716778, 888764143, 891769127,
  894731745, 897652017, 900529963, 903365606, 906158972, 908910088, 911618984, 914285690, 916910241, 919492672,
  922033020, 924531324, 926987626, 929401970, 931774399, 934104961, 936393703, 938640677, 940845934, 943009527,
  945131513, 947211946, 949250887, 951248395, 953204532, 955119360, 956992944, 958825350, 960616645, 962366898,
  964076180, 965744561, 967372115, 968958915, 970505038, 972010559, 973475557, 974900110, 976284299, 977628205,
  978931911, 980195501, 981419059, 982602671, 983746424, 984850406, 985914705, 986939412, 987924618, 988870414,
  989776892, 990644148, 991472275, 992261368, 993011524, 993722840, 994395413, 995029343, 995624729, 996181670,
  996700269, 997180626, 997622844, 998027027, 998393277, 998721699, 999012398, 999265480, 999481051, 999659218,
  999800088, 999903769, 999970370, 1000000000, 999992768, 999948785, 999868160, 999751006, 999597433, 999407554,
  999181480, 998919325, 998621202, 998287224, 997917506, 997512161, 997071304, 996595051, 996083517, 995536817,
  994955068, 994338385, 993686886, 993000687, 992279906, 991524658, 990735064, 989911239, 989053302, 988161372,
  987235567, 986276005, 985282806, 984256088, 983195971, 982102573, 980976015, 979816415, 978623894, 977398572,
  976140567, 974850002, 973526994, 972171665, 970784135, 969364525, 967912953, 966429542, 964914411, 963367682,
  961789473, 960179907, 958539103, 956867182, 955164265, 953430589, 951666393, 949871909, 948047372, 946193013,
  944309060, 942395742, 940453285, 938481912, 936481846, 934453308, 932396517, 930311690, 928199043, 926058789,
  923891142, 921696311, 919474507, 917225935, 914950803, 912649315, 910321673, 907968079, 905588732, 903183830,
  900753571, 898298148, 895817755, 893312586, 890782829, 888228675, 885650310, 883047922, 880421695, 877771812,
  875098456, 872401807, 869682043, 866939344, 864173885, 861385841, 858575386, 855742693, 852887933, 850011275,
  847112887, 844192938, 841251592, 838289015, 835305369, 832300818, 829275520, 826229637, 823163327, 820076746,
  816970050, 813843395, 810696934, 807530819, 804345201, 801140231, 797916057, 794672827, 791410687, 788129784,
  784830261, 781512261, 778175928, 774821400, 771448820, 768058325, 764650054, 761224143, 757780727, 754319942,
  750841921, 747346797, 743834700, 740305763, 736760114, 733197882, 729619194, 726024177, 722412957, 718785658,
  715142404, 711483318, 707808521, 704118135, 700412278, 696691071, 692954631, 689203076, 685436522, 681655083,
  677858876, 674048012, 670222605, 666382768, 662528610, 658660242, 654777774, 650881313, 646970968, 643046844,
  639109050, 635157688, 631192864, 627214682, 623223243, 619218651, 615201005, 611170408, 607126957, 603070753,
  599001893, 594920474, 590826594, 586720348, 582601830, 578471137, 574328360, 570173594, 566006930, 561828460,
  557638275, 553436464, 549223118, 544998325, 540773532, 536548739, 532323946, 528099153, 523874360, 519649567,
  515424774, 511199981, 506975188, 502750395, 498525602, 494300809, 490076016, 485851223, 481626430, 477401637,
  473176844, 468952051, 464727258, 460502465, 456277672, 452052879, 447828086, 443603293, 439378500, 435153707,
  430928914, 426704121, 422479328, 418254535, 414029742, 409804949, 405580156, 401355363, 397130570, 392905777,
  388680984, 384456191, 380231398, 376006605, 371781812, 367557019, 363332226, 359107433, 354882640, 350657847,
  346433054, 342208261, 337983468, 333758675, 329533882, 325309089, 321084296, 316859503, 312634710, 308409917,
  304185124, 299960331, 295735538, 291510745, 287285952, 283061159, 278836366, 274611573, 270386780, 266161987,
  261937194, 257712401, 253487608, 249262815, 245038022, 240813229, 236588436, 232363643, 228138850, 223914057,
  219689264, 215464471, 211239678, 207014885, 202790092, 198565299, 194340506, 190115713, 185890920, 181666127,
  177441334, 173216541, 168991748, 164766955, 160542162, 156317369, 152092576, 147867783, 143642990, 139418197,
  135193404, 130968611, 126743818, 122519025, 118294232, 114069438, 109844644, 105619850, 101395056, 97170262,
  92945468, 88720674, 84495880, 80271086, 76046292, 71821498, 67596704, 63371910, 59147116, 54922322,
  50697528, 46472734, 42247940, 38023146, 33798352, 29573558, 25348764, 21123970, 16899176, 12674382,
  8449588, 4224794, 0]

private def u130 : List Nat :=
[0, 192102305, 383485316, 574149036, 764093468, 953318613, 1141824472, 1329611045, 1516678331, 1703026328,
  1888655033, 2073564442, 2257754548, 2441225345, 2623976823, 2806008973, 2987321783, 3167915238, 3347789324, 3526944025,
  3705379323, 3883095199, 4060091634, 4236368607, 4411926098, 4586764085, 4760882546, 4934281459, 5106960802, 5278920552,
  5450160687, 5620681184, 5790482021, 5959563177, 6127924631, 6295566359, 6462488342, 6628690560, 6794172994, 6958935625,
  7122978435, 7286301408, 7448904527, 7610787778, 7771951146, 7932394618, 8092118184, 8251121830, 8409405549, 8566969332,
  8723813172, 8879937063, 9035341001, 9190024982, 9343989005, 9497233070, 9649757178, 9801561331, 9952645534, 10103009792,
  10252654113, 10401578504, 10549782976, 10697267541, 10844032212, 10990077003, 11135401931, 11280007013, 11423892269, 11567057719,
  11709503384, 11851229288, 11992235456, 12132521913, 12272088688, 12410935807, 12549063300, 12686471198, 12823159532, 12959128335,
  13094377641, 13228907484, 13362717899, 13495808922, 13628180591, 13759832942, 13890766014, 14020979846, 14150474476, 14279249945,
  14407306290, 14534643553, 14661261773, 14787160990, 14912341244, 15036802575, 15160545022, 15283568623, 15405873418, 15527459444,
  15648326738, 15768475336, 15887905274, 16006616585, 16124609303, 16241883459, 16358439083, 16474276205, 16589394849, 16703795040,
  16817476801, 16930440152, 17042685111, 17154211693, 17265019910, 17375109771, 17484481282, 17593134446, 17701069262, 17808285725,
  17914783825, 18020563550, 18125624882, 18229967798, 18333592270, 18436498266, 18538685746, 18640154666, 18740904975, 18840936614,
  18940249519, 19038843618, 19136718831, 19233875069, 19330312236, 19426030225, 19521028921, 19615308197, 19708867915, 19801707927,
  19893828072, 19985228175, 20075908047, 20165867484, 20255106266, 20343624155, 20431420930, 20518496389, 20604850348, 20690482638,
  20775393107, 20859581618, 20943048056, 21025792315, 21107814304, 21189113947, 21269691182, 21349545960, 21428678246, 21507088017,
  21584775264, 21661739989, 21737982206, 21813501939, 21888299225, 21962374110, 22035726651, 22108356915, 22180264977, 22251450922,
  22321914844, 22391656845, 22460677035, 22528975532, 22596552460, 22663407951, 22729542143, 22794955181, 22859647215, 22923618402,
  22986868902, 23049398881, 23111208509, 23172297960, 23232667412, 23292317047, 23351247055, 23409457637, 23466948997, 23523721339,
  23579774870, 23635109794, 23689726319, 23743624650, 23796804992, 23849267555, 23901012547, 23952040174, 24002350640, 24051944145,
  24100820887, 24148981060, 24196424856, 24243152462, 24289164062, 24334459833, 24379039949, 24422904577, 24466053880, 24508488015,
  24550207131, 24591211374, 24631500883, 24671075789, 24709936215, 24748082274, 24785514071, 24822231700, 24858235247, 24893524786,
  24928100380, 24961962080, 24995109926, 25027543946, 25059264154, 25090270551, 25120563125, 25150141850, 25179006684, 25207157568,
  25234594429, 25261317175, 25287325697, 25312619868, 25337199542, 25361064553, 25384214716, 25406649823, 25428369645, 25449373930,
  25469662403, 25489234764, 25508090687, 25526229820, 25543651784, 25560356170, 25576342541, 25591610428, 25606159332, 25619988718,
  25633098017, 25645486623, 25657153891, 25668099137, 25678321633, 25687820609, 25696595247, 25704644682, 25711967998, 25718564223,
  25724432328, 25729571225, 25733979760, 25737656710, 25740600779, 25742810593, 25744284693, 25745021527, 25745019445, 25744276685,
  25742791366, 25740561470, 25737584829, 25733859098, 25729381722, 25724154824, 25718180572, 25711461015, 25703998038, 25695793574,
  25686849519, 25677168452, 25666751592, 25655600765, 25643717760, 25631104329, 25617762187, 25603693011, 25588898441, 25573380080,
  25557139448, 25540178073, 25522497445, 25504099016, 25484984201, 25465154377, 25444610835, 25423354874, 25401387760, 25378710715,
  25355324925, 25331231487, 25306431509, 25280926060, 25254716170, 25227802829, 25200186988, 25171869558, 25142851408, 25113133316,
  25082716071, 25051600421, 25019787075, 24987276698, 24954069913, 24920167978, 24885572666, 24850284341, 24814303440, 24777630238,
  24740264968, 24702207935, 24663459280, 24624019098, 24583888169, 24543066489, 24501554006, 24459350620, 24416456183, 24372870497,
  24328593314, 24283624468, 24237963608, 24191610331, 24144564180, 24096824783, 24048391574, 23999263932, 23949441321, 23898923004,
  23847708627, 23795797478, 23743188634, 23689881110, 23635873856, 23581165758, 23525755795, 23469642718, 23412825206, 23355301869,
  23297071244, 23238131965, 23178482416, 23118120901, 23057045645, 22995255052, 22932747315, 22869520138, 22805571555, 22740899411,
  22675501282, 22609374962, 22542517798, 22474927431, 22406600948, 22337535621, 22267728521, 22197176582, 22125876640, 22053825367,
  21981019266, 21907454721, 21833127962, 21758035059, 21682171930, 21605534277, 21528117802, 21449917817, 21370929423, 21291147501,
  21210566697, 21129181403, 21046985752, 20963973583, 20880138434, 20795473514, 20709971765, 20623625631, 20536427137, 20448367856,
  20359438859, 20269630665, 20178933186, 20087335654, 19994826571, 19901393519, 19807023091, 19711700738, 19615410562, 19518135077,
  19419854842, 19320548013, 19220189679, 19118750143, 19016834959, 18914452049, 18811588034, 18708223930, 18604367678, 18500016397,
  18395260783, 18289926535, 18184093940, 18077759985, 17970921618, 17863575744, 17755719224, 17647348877, 17538461476, 17429047846,
  17319110575, 17208646295, 17097651588, 16986122987, 16874056973, 16761443782, 16648285989, 16534579912, 16420321825, 16305507920,
  16190127874, 16074184248, 15957673076, 15840590304, 15722931823, 15604693458, 15485870965, 15366460029, 15246449335, 15125841356,
  15004631554, 14882815310, 14760387925, 14637344616, 14513768290, 14389727325, 14265040382, 14139717075, 14013737124, 13887095029,
  13759800577, 13631832679, 13503185543, 13373948285, 13244019713, 13113393646, 12982063808, 12850023761, 12717266950, 12583786698,
  12449593302, 12314662599, 12178987468, 12042560593, 11905392529, 11767457596, 11628748003, 11489274459, 11349010025, 11208003896,
  11066209212, 10923597717, 10780160406, 10635888001, 10490771006, 10344820531, 10198005665, 10050316127, 9901741375, 9752270530,
  9601914902, 9450640478, 9298435401, 9145287484, 8991218467, 8836199201, 8680164303, 8523154322, 8365142784, 8206092574,
  8046029553, 7884893560, 7722720019, 7559434535, 7395058309, 7229562549, 7062926432, 6895134049, 6726161126, 6555982185,
  6384578330, 6211925926, 6038000473, 5862778247, 5686226937, 5508342507, 5329069626, 5148376465, 4966229466, 4782592895,
  4597428557, 4410696671, 4222353685, 4032354171, 3840648792, 3647196100, 3451924232, 3254771390, 3055670545, 2854548176,
  2651323593, 2445908370, 2238203946, 2028104761, 1815479720, 1600187858, 1382067073, 1160927779, 936547456, 708654442,
  476916960, 240914543, 0]

private def c169_out : List Nat :=
[0, 175579331, 350514918, 524806463, 698453669, 871456241, 1043813887, 1215526315, 1386593235, 1557014358,
  1726789398, 1895918069, 2064400086, 2232235167, 2399423030, 2565963394, 2731855979, 2897100508, 3061696702, 3225644286,
  3388942983, 3551592519, 3713592619, 3874943010, 4035643419, 4195693574, 4355093202, 4513842032, 4671939792, 4829386210,
  4986181015, 5142323936, 5297814701, 5452653038, 5606838675, 5760371340, 5913250758, 6065476656, 6217048759, 6367966791,
  6518230475, 6667839532, 6816793683, 6965092646, 7112736139, 7259723877, 7406055573, 7551730937, 7696749679, 7841111504,
  7984816115, 8127863212, 8270252491, 8411983646, 8553056366, 8693470337, 8833225239, 8972320749, 9110756538, 9248532272,
  9385647611, 9522102208, 9657895711, 9793027761, 9927497989, 10061306019, 10194451466, 10326933935, 10458753041, 10589908411,
  10720399684, 10850226507, 10979388538, 11107885446, 11235716912, 11362882623, 11489382278, 11615215583, 11740382254, 11864882016,
  11988714602, 12111879755, 12234377225, 12356206771, 12477368159, 12597861163, 12717685564, 12836841151, 12955327719, 13073145072,
  13190293018, 13306771373, 13422579959, 13537718605, 13652187144, 13765985415, 13879113263, 13991570539, 14103357098, 14214472800,
  14324917510, 14434691097, 14543793434, 14652224399, 14759983874, 14867071743, 14973487895, 15079232222, 15184304622, 15288705001,
  15392433267, 15495489332, 15597873107, 15699584507, 15800623446, 15900989841, 16000683610, 16099704673, 16198052951, 16295728366,
  16392730839, 16489060291, 16584716643, 16679699813, 16774009721, 16867646284, 16960609419, 17052899039, 17144515058, 17235457387,
  17325725934, 17415320605, 17504241304, 17592487932, 17680060389, 17766958570, 17853182367, 17938731666, 18023606350, 18107806296,
  18191331378, 18274181464, 18356356415, 18437856086, 18518680327, 18598828982, 18678301887, 18757098870, 18835219754, 18912664353,
  18989432472, 19065523908, 19140938449, 19215675872, 19289735946, 19363118428, 19435823066, 19507849595, 19579197739, 19649867210,
  19719857708, 19789168918, 19857800513, 19925752150, 19993023471, 20059614104, 20125523659, 20190751729, 20255297890, 20319161700,
  20382342698, 20444840401, 20506654306, 20567783888, 20628228598, 20687987862, 20747061082, 20805447631, 20863146855, 20920158071,
  20976480564, 21032113585, 21087056351, 21141308040, 21194867792, 21247734704, 21299907828, 21351386166, 21402168670, 21452254234,
  21501641691, 21550329807, 21598317272, 21645602694, 21692184587, 21738061358, 21783231286, 21827696248, 21871458465, 21914520306,
  21956883566, 21998550020, 22039521396, 22079799426, 22119385821, 22158282271, 22196490444, 22234011961, 22270848448, 22307001511,
  22342472733, 22377263676, 22411375855, 22444810736, 22477569819, 22509654636, 22541066589, 22571807030, 22601877402, 22631279098,
  22660013519, 22688082184, 22715486393, 22742227395, 22768306448, 22793724844, 22818483797, 22842584499, 22866028120, 22888815809,
  22910948693, 22932427907, 22953254564, 22973429726, 22992954432, 23011829731, 23030056648, 23047636251, 23064569521, 23080857321,
  23096500557, 23111500111, 23125857397, 23139572790, 23152647137, 23165081263, 23176875969, 23188032034, 23198550212, 23208431236,
  23217675814, 23226284596, 23234258243, 23241597393, 23248302659, 23254374631, 23259813874, 23264620892, 23268796200, 23272340290,
  23275253628, 23277536656, 23279189750, 23280213301, 23280607672, 23280373202, 23279510203, 23278018960, 23275899732, 23273152750,
  23269778177, 23265776189, 23261146935, 23255890536, 23250007083, 23243496640, 23236359760, 23228597397, 23220209427, 23211195783,
  23201556279, 23191290698, 23180398881, 23168880545, 23156735376, 23143963587, 23130564792, 23116538571, 23101884469, 23086601996,
  23070690625, 23054149793, 23036979002, 23019177612, 23000744947, 22981680290, 22961982992, 22941652254, 22920687237, 22899087170,
  22876851127, 22853978478, 22830468320, 22806319588, 22781531170, 22756101906, 22730030585, 22703316071, 22675957050, 22647952156,
  22619299968, 22589999009, 22560047877, 22529444978, 22498188658, 22466277198, 22433709020, 22400482381, 22366595163, 22332045499,
  22296831376, 22260950575, 22224401042, 22187180379, 22149286411, 22110716536, 22071468294, 22031539067, 21990926130, 21949626680,
  21907637786, 21864956385, 21821579318, 21777503306, 21732724943, 21687240704, 21641046892, 21594139809, 21546515450, 21498169645,
  21449098051, 21399296138, 21348759176, 21297482227, 21245460125, 21192687464, 21139158578, 21084867589, 21029808227, 20973973892,
  20917357626, 20859952077, 20801749456, 20742741496, 20682919394, 20622273771, 20560794526, 20498470780, 20435290755, 20371241614,
  20306309271, 20240478103, 20173730596, 20106046808, 20037402705, 19968369061, 19899005715, 19829339913, 19759277234, 19688815875,
  19617949747, 19546681275, 19475008600, 19402929842, 19330443100, 19257542067, 19184229194, 19110502520, 19036360064, 18961799824,
  18886815254, 18811399725, 18735560279, 18659304043, 18582610406, 18505472509, 18427906899, 18349906685, 18271474406, 18192631752,
  18113342946, 18033600845, 17953407941, 17872771661, 17791679800, 17710129929, 17628119578, 17545646270, 17462707485, 17379305778,
  17295438599, 17211098196, 17126281912, 17040992334, 16955226775, 16868993154, 16782278090, 16695062595, 16607354609, 16519151247,
  16430543203, 16341356173, 16251670440, 16161482989, 16070790765, 15979590669, 15887879560, 15795654254, 15702911520, 15609642181,
  15515848820, 15421528066, 15326676498, 15231290646, 15135366986, 15038895753, 14941879515, 14844314587, 14746197240, 14647523661,
  14548283525, 14448479387, 14348107278, 14247163139, 14145642857, 14043542252, 13940857076, 13837583009, 13733708732, 13629236713,
  13524162409, 13418481196, 13312188369, 13205279141, 13097836414, 12989928559, 12881374233, 12772183042, 12662334702, 12551823706,
  12440659835, 12328821995, 12216304386, 12103196118, 11989395991, 11874897818, 11759695316, 11643782040, 11527151427, 11409796792,
  11291728424, 11172922153, 11053370849, 10933067187, 10812021712, 10690208736, 10567620459, 10444267580, 10320123151, 10195236354,
  10069560320, 9943066782, 9815746724, 9687590856, 9558589669, 9428754261, 9298053708, 9166477715, 9034015727, 8900656850,
  8766412380, 8631248287, 8495152699, 8358113411, 8220152146, 8081239737, 7941310781, 7800405808, 7658498323, 7515551190,
  7371590246, 7226555307, 7080481772, 6933295219, 6785016822, 6635617760, 6485077180, 6333379140, 6180499332, 6026412242,
  5871098936, 5714535738, 5556698105, 5397562266, 5237095862, 5075294803, 4912103701, 4747490666, 4581422074, 4413862119,
  4244772529, 4074113439, 3901841201, 3727910286, 3552271244, 3374882502, 3195672056, 3014577950, 2831532976, 2646463408,
  2459288320, 2269919011, 2078256595, 1884195120, 1687603014, 1488338716, 1286239355, 1081114323, 872739666, 660841575,
  445084690, 225041383, 0]

private def c170_out : List Nat :=
[0, 166306583, 331991932, 497055877, 661498247, 825318869, 988517568, 1151094166, 1313048482, 1474380333,
  1635089534, 1795175895, 1954639223, 2113479323, 2271695996, 2429289037, 2586258239, 2742603390, 2898324273, 3053420666,
  3207892341, 3361739065, 3514960598, 3667556695, 3819527102, 3970871558, 4121589793, 4271681549, 4421146582, 4569984660,
  4718195563, 4865779082, 5012735017, 5159063178, 5304763386, 5449835472, 5594279275, 5738094645, 5881281440, 6023839528,
  6165768785, 6307069097, 6447740357, 6587782467, 6727195337, 6865978886, 7004133039, 7141657730, 7278552900, 7414818498,
  7550454479, 7685460808, 7819837455, 7953584397, 8086701619, 8219189111, 8351046869, 8482274896, 8612873200, 8742841795,
  8872180700, 9000889941, 9128969548, 9256419557, 9383240008, 9509430946, 9634992421, 9759924489, 9884227209, 10007900644,
  10130944862, 10253359934, 10375145938, 10496302953, 10616831062, 10736730350, 10856000907, 10974642825, 11092656199, 11210041128,
  11326797713, 11442926056, 11558426264, 11673298444, 11787542706, 11901159162, 12014147925, 12126509111, 12238242837, 12349349220,
  12459828380, 12569680437, 12678905512, 12787503727, 12895475204, 13002820066, 13109538436, 13215630437, 13321096192, 13425935825,
  13530149458, 13633737213, 13736699211, 13839035574, 13940746421, 14041831870, 14142292043, 14242127063, 14341337054, 14439922135,
  14537882425, 14635218039, 14731929090, 14828015688, 14923477940, 15018315953, 15112529829, 15206119668, 15299085565, 15391427612,
  15483145895, 15574240497, 15664711497, 15754558967, 15843782977, 15932383589, 16020360862, 16107714848, 16194445594, 16280553142,
  16366037526, 16450898777, 16535136920, 16618751971, 16701743941, 16784112833, 16865858641, 16946981353, 17027480949, 17107357400,
  17186610667, 17265240704, 17343247456, 17420630858, 17497390834, 17573527300, 17649040162, 17723929314, 17798194640, 17871836012,
  17944853291, 18017246324, 18089014948, 18160158985, 18230678245, 18300572525, 18369841605, 18438485254, 18506503223, 18573895249,
  18640661053, 18706800338, 18772312790, 18837198079, 18901455854, 18965085746, 19028087366, 19090460305, 19152204133, 19213318396,
  19273802619, 19333656301, 19392878917, 19451469915, 19509428715, 19566754709, 19623447259, 19679505696, 19734929317, 19789717384,
  19843869123, 19897383721, 19950260323, 20002498031, 20054095900, 20105052934, 20155368085, 20205040246, 20254068248, 20302450853,
  20350186747, 20397274532, 20443712715, 20489499696, 20534633742, 20579116412, 20622949247, 20666134130, 20708673093, 20750567601,
  20791819100, 20832428992, 20872398683, 20911729562, 20950422998, 20988480341, 21025902896, 21062691974, 21098848867, 21134374848,
  21169271171, 21203539043, 21237179627, 21270194118, 21302583748, 21334349620, 21365492789, 21396014402, 21425915559, 21455197369,
  21483861060, 21511907644, 21539338085, 21566153355, 21592354465, 21617942348, 21642917917, 21667282065, 21691035665, 21714179570,
  21736714644, 21758641730, 21779961621, 21800675090, 21820782919, 21840285871, 21859184751, 21877480281, 21895173065, 21912263753,
  21928752972, 21944641879, 21959930600, 21974619732, 21988709851, 22002201511, 22015095245, 22027391564, 22039090958, 22050193894,
  22060700784, 22070612050, 22079928095, 22088649297, 22096776012, 22104308574, 22111247257, 22117592348, 22123344111, 22128502787,
  22133068593, 22137041684, 22140422228, 22143210371, 22145406231, 22147009904, 22148021460, 22148440943, 22148268372, 22147503698,
  22146146889, 22144197885, 22141656599, 22138522918, 22134796700, 22130478293, 22125568444, 22120066830, 22113973185, 22107287126,
  22100008240, 22092136173, 22083670451, 22074610567, 22064956541, 22054707799, 22043863733, 22032423701, 22020387029, 22007753006,
  21994520887, 21980689992, 21966259503, 21951228564, 21935596281, 21919361828, 21902524233, 21885082483, 21867035634, 21848382590,
  21829122549, 21809254439, 21788777029, 21767689040, 21745989148, 21723675980, 21700748236, 21677204442, 21653043072, 21628262548,
  21602861235, 21576837576, 21550189822, 21522916165, 21495014736, 21466483804, 21437321477, 21407525489, 21377093827, 21346024333,
  21314314643, 21281962559, 21248965542, 21215321277, 21181027024, 21146080184, 21110478004, 21074217623, 21037296105, 20999710387,
  20961457275, 20922533481, 20882935598, 20842660095, 20801703322, 20760061459, 20717730685, 20674706875, 20630985742, 20586562826,
  20541433482, 20495592868, 20449035936, 20401757410, 20353751778, 20305013269, 20255535901, 20205313305, 20154338785, 20102605288,
  20050105369, 19996831150, 19942774280, 19887925873, 19832276474, 19775815908, 19718533228, 19660416593, 19601453110, 19541628646,
  19480927539, 19419332247, 19356822815, 19293375221, 19229539826, 19165314890, 19100760252, 19035903158, 18970649186, 18904996534,
  18838939114, 18772479350, 18705615383, 18638345332, 18570667298, 18502574973, 18434070807, 18365152841, 18295819092, 18226067559,
  18155891697, 18085284876, 18014254138, 17942806610, 17870921681, 17798592492, 17725835590, 17652644084, 17579020513, 17504986566,
  17430506468, 17355573075, 17280188879, 17204361307, 17128078154, 17051336990, 16974135347, 16896470747, 16818340670, 16739747670,
  16660689199, 16581157503, 16501149926, 16420669056, 16339712204, 16258287291, 16176380934, 16093974147, 16011074868, 15927680214,
  15843880877, 15759502554, 15674625529, 15589246786, 15503363270, 15416971882, 15330069481, 15242652882, 15154718856, 15066258224,
  14977273571, 14887761525, 14797718665, 14707141520, 14616026568, 14524364042, 14432156511, 14339400291, 14246091651, 14152226780,
  14057795351, 13962799920, 13867236519, 13771101087, 13674389512, 13577097615, 13479221147, 13380755788, 13281690219, 13182026908,
  13081761312, 12980888807, 12879404688, 12777304168, 12674670148, 12571571001, 12467825382, 12363442899, 12258403266, 12152700977,
  12046345813, 11939316680, 11831607778, 11723308217, 11614316798, 11504627333, 11394233539, 11283128971, 11171307066, 11058761138,
  10945501478, 10831503915, 10716761318, 10601266363, 10485029596, 10368025328, 10250245759, 10131701588, 10012365866, 9892287777,
  9771420451, 9649735621, 9527224270, 9403877109, 9279684630, 9154657930, 9028766085, 8901998800, 8774345520, 8645795350,
  8516359587, 8386004202, 8254717322, 8122486741, 7989334184, 7855230482, 7720110234, 7584013968, 7446915191, 7308776766,
  7169624530, 7029398299, 6888133471, 6745755626, 6602285937, 6457695583, 6311963710, 6165074377, 6017003276, 5867724894,
  5717220295, 5565465804, 5412436879, 5258109748, 5102452051, 4945459699, 4787077304, 4627272977, 4466013092, 4303261845,
  4138980962, 3973130579, 3805667048, 3636544841, 3465714507, 3293134473, 3118732735, 2942447337, 2764211071, 2583950211,
  2401583831, 2217023230, 2030169521, 1840916753, 1649133355, 1454677764, 1257387110, 1057070785, 853504835, 646415452,
  435467275, 220232676, 0]

private def c171_out : List Nat :=
[0, 161907860, 323212090, 483912597, 644009284, 803502051, 962390793, 1120675404, 1278355772, 1435431782,
  1591903315, 1747770247, 1903032450, 2057689790, 2211742129, 2365189323, 2518031222, 2670267671, 2821898507, 2972923561,
  3123342658, 3273155613, 3422362233, 3570962317, 3718955674, 3866342121, 4013121488, 4159293617, 4304858358, 4449815572,
  4594165127, 4737906900, 4881040776, 5023566649, 5165484420, 5306793999, 5447495303, 5587588257, 5727072794, 5865948853,
  6004216381, 6141875330, 6278925662, 6415367343, 6551200347, 6686424653, 6821040247, 6955047120, 7088445271, 7221234705,
  7353415432, 7484987468, 7615950833, 7746305554, 7876051662, 8005189192, 8133718186, 8261638688, 8388950748, 8515654419,
  8641749760, 8767236832, 8892115702, 9016386439, 9140049116, 9263103811, 9385550605, 9507389581, 9628620825, 9749244427,
  9869260482, 9988669085, 10107470333, 10225664327, 10343251169, 10460230964, 10576603819, 10692369842, 10807529144, 10922081836,
  11036028032, 11149367847, 11262101397, 11374228799, 11485750171, 11596665632, 11706975301, 11816679299, 11925777745, 12034270761,
  12142158467, 12249440984, 12356118432, 12462190931, 12567658602, 12672521563, 12776779933, 12880433830, 12983483370, 13085928669,
  13187769841, 13289006998, 13389640251, 13489669710, 13589095485, 13687917690, 13786136437, 13883751834, 13980763986, 14077172996,
  14172978963, 14268181983, 14362782149, 14456779551, 14550174277, 14642966410, 14735156029, 14826743208, 14917728015, 15008110515,
  15097890768, 15187068828, 15275644744, 15363618559, 15450990310, 15537760030, 15623927744, 15709493471, 15794457224, 15878819012,
  15962578835, 16045736688, 16128292557, 16210246420, 16291598249, 16372348006, 16452495645, 16532041112, 16610984343, 16689325266,
  16767063798, 16844199849, 16920733316, 16996664087, 17071992040, 17146717043, 17220838951, 17294357608, 17367272846, 17439584484,
  17511292329, 17582396175, 17652895803, 17722790978, 17792081453, 17860766966, 17928847238, 17996321976, 18063190871, 18129453595,
  18195109804, 18260159137, 18324601212, 18388435630, 18451661970, 18514279793, 18576288637, 18637688018, 18698477429, 18758656338,
  18818224189, 18877180399, 18935524357, 18993255424, 19050372931, 19106876178, 19162764431, 19218036923, 19272692848, 19326731363,
  19380151584, 19432952582, 19485133382, 19536692961, 19587630241, 19637944086, 19687633300, 19736696617, 19785132696, 19832940114,
  19880117352, 19926662786, 19972574660, 20017854421, 20062503498, 20106523301, 20149915582, 20192682242, 20234824619, 20276344032,
  20317241757, 20357519077, 20397177256, 20436217540, 20474641157, 20512449290, 20549643130, 20586223849, 20622192602, 20657550524,
  20692298706, 20726438193, 20759970066, 20792895440, 20825215305, 20856930604, 20888042370, 20918551592, 20948459267, 20977766512,
  21006474230, 21034583276, 21062094515, 21089008850, 21115327107, 21141050094, 21166178599, 21190713391, 21214655220, 21238004846,
  21260763011, 21282930406, 21304507703, 21325495585, 21345894715, 21365705799, 21384929461, 21403566209, 21421616595, 21439081152,
  21455960939, 21472255989, 21487966806, 21503093872, 21517637649, 21531598579, 21544977081, 21557773554, 21569988376, 21581621869,
  21592674369, 21603146188, 21613037618, 21622348929, 21631080368, 21639232125, 21646804402, 21653797379, 21660211213, 21666046038,
  21671301927, 21675978967, 21680077222, 21683596732, 21686537511, 21688899551, 21690682817, 21691887250, 21692512725, 21692559132,
  21692026336, 21690914174, 21689222458, 21686950972, 21684099987, 21680670172, 21676661131, 21672072527, 21666903907, 21661154787,
  21654824744, 21647913234, 21640419682, 21632344037, 21623685658, 21614443870, 21604617966, 21594207206, 21583210814, 21571627982,
  21559457965, 21546699881, 21533352813, 21519415805, 21504887969, 21489768272, 21474055642, 21457749074, 21440847413, 21423349797,
  21405255096, 21386562021, 21367269238, 21347375366, 21326878977, 21305778716, 21284073055, 21261760415, 21238839165, 21215307618,
  21191164164, 21166407004, 21141034280, 21115044072, 21088434600, 21061203924, 21033349731, 21004869959, 20975762405, 20946024660,
  20915654480, 20884649284, 20853006711, 20820723980, 20787798449, 20754227323, 20720007703, 20685136612, 20649610949, 20613427482,
  20576582887, 20539073720, 20500896415, 20462047288, 20422522486, 20382318156, 20341430143, 20299854129, 20257585626, 20214619961,
  20170952267, 20126577471, 20081490274, 20035685142, 19989156285, 19941897703, 19893903010, 19845165496, 19795678095, 19745433354,
  19694423388, 19642639840, 19590073825, 19536715888, 19482555862, 19427582810, 19371784908, 19315149285, 19257661837, 19199306940,
  19140067101, 19079922429, 19018848986, 18957389473, 18895542159, 18833305304, 18770738747, 18707869734, 18644603844, 18580939274,
  18516869935, 18452398252, 18387522366, 18322240397, 18256550444, 18190446200, 18123930116, 18057000231, 17989654564, 17921891113,
  17853703332, 17785084592, 17716041935, 17646582488, 17576685640, 17506344532, 17435575711, 17364372286, 17292736796, 17220690931,
  17148198914, 17075253602, 17001857487, 16928017996, 16853722924, 16778969842, 16703756280, 16628079761, 16551937765, 16475332847,
  16398262457, 16320718842, 16242699346, 16164206557, 16085237787, 16005800955, 15925882680, 15845463974, 15764552777, 15683146204,
  15601334949, 15518944708, 15436055764, 15352665102, 15268769667, 15184366360, 15099452040, 15014023522, 14928077577, 14841605027,
  14754608455, 14667084490, 14579029711, 14490440648, 14401313777, 14311639333, 14221419884, 14130651745, 14039331187, 13947454397,
  13855011050, 13762003701, 13668428381, 13574281031, 13479557538, 13384253722, 13288365335, 13191888057, 13094810569, 12997135339,
  12898857824, 12799973400, 12700477362, 12600364923, 12499718985, 12398607919, 12296850382, 12194455980, 12091404428, 11987690221,
  11883323139, 11778282088, 11672561268, 11566249789, 11459246451, 11351545067, 11243139354, 11134022867, 11024189043, 10913631197,
  10802359618, 10690350136, 10577595621, 10464088748, 10349840062, 10234823875, 10119032387, 10002476297, 9885128657, 9767038649,
  9648159404, 9528462655, 9407939386, 9286580307, 9164375909, 9041337290, 8917433526, 8792654322, 8666989123, 8540427035,
  8412979354, 8284612050, 8155313251, 8025070751, 7893906275, 7761790655, 7628658488, 7494550304, 7359439608, 7223289264,
  7086125109, 6947886959, 6808610213, 6668220449, 6526738841, 6384136568, 6240392777, 6095491526, 5949408507, 5802118206,
  5653601689, 5503835280, 5352794436, 5200455386, 5046785771, 4891781501, 4735387188, 4577570942, 4418299139, 4257535973,
  4095243172, 3931380871, 3765905422, 3598771296, 3429929043, 3259337090, 3086923433, 2912626116, 2736377931, 2558105152,
  2377726853, 2195154333, 2010288706, 1823024020, 1633228703, 1440761194, 1245458622, 1047130378, 845552510, 640451208,
  431491112, 218244594, 0]

private def c172_m0 : List Nat :=
[0, 158765637, 316940069, 474523241, 631515093, 787915561, 943724576, 1098942064, 1253567947, 1407602140,
  1561044554, 1713895093, 1866153656, 2017820134, 2168894413, 2319376371, 2469265877, 2618562794, 2767266976, 2915378266,
  3062896518, 3209821592, 3356153359, 3501891698, 3647036497, 3791587657, 3935545085, 4078908696, 4221678413, 4363854167,
  4505435895, 4646423541, 4786817057, 4926616401, 5065821537, 5204432437, 5342449078, 5479871444, 5616699525, 5752933317,
  5888572820, 6023618042, 6158068995, 6291925696, 6425188168, 6557856439, 6689930542, 6821410516, 6952296404, 7082588254,
  7212286118, 7341390052, 7469900117, 7597816377, 7725138901, 7851867760, 7978003029, 8103544787, 8228493117, 8352848103,
  8476609834, 8599778402, 8722353900, 8844336426, 8965726080, 9086522964, 9206727182, 9326338841, 9445358051, 9563784924,
  9681619571, 9798862107, 9915512648, 10031571311, 10147038215, 10261913480, 10376197227, 10489889577, 10602990653, 10715500579,
  10827419479, 10938747477, 11049484699, 11159631269, 11269187312, 11378152953, 11486528317, 11594313528, 11701508711, 11808113988,
  11914129482, 12019555315, 12124391608, 12228638480, 12332296050, 12435364436, 12537843752, 12639734112, 12741035629, 12841748412,
  12941872570, 13041408208, 13140355433, 13238714355, 13336485079, 13433667709, 13530262345, 13626269083, 13721688015, 13816519231,
  13910762815, 14004418851, 14097487418, 14189968590, 14281862437, 14373169023, 14463888408, 14554020646, 14643565787, 14732523874,
  14820894945, 14908679031, 14995876159, 15082486348, 15168509612, 15253945957, 15338795384, 15423057887, 15506733454, 15589822066,
  15672323695, 15754238305, 15835565852, 15916306284, 15996459541, 16076025553, 16155004241, 16233395517, 16311199283, 16388415431,
  16465043844, 16541084392, 16616536938, 16691401331, 16765677411, 16839365003, 16912463923, 16984973973, 17056894942, 17128226606,
  17198968728, 17269121057, 17338683326, 17407655255, 17476036548, 17543826893, 17611025962, 17677633409, 17743648872, 17809071971,
  17873902306, 17938139459, 18001782991, 18064832443, 18127287335, 18189147165, 18250411407, 18311079511, 18371150902, 18430624979,
  18489501112, 18547778645, 18605456890, 18662535129, 18719012612, 18774888552, 18830162127, 18884832477, 18938898699, 18992359849,
  19045214936, 19097462920, 19149102708, 19200133150, 19250553034, 19300361080, 19349555934, 19398136159, 19446100226, 19493446499,
  19540173213, 19586281735, 19631773415, 19676649584, 19720911557, 19764560987, 19807599677, 19850028870, 19891849792, 19933063627,
  19973671564, 20013674777, 20053074420, 20091871630, 20130067501, 20167663135, 20204659616, 20241058010, 20276859365, 20312064686,
  20346674932, 20380691098, 20414114215, 20446945188, 20479184877, 20510834232, 20541894159, 20572365573, 20602249510, 20631546791,
  20660258192, 20688384498, 20715926533, 20742885045, 20769260764, 20795054401, 20820266648, 20844898180, 20868949681, 20892421818,
  20915315207, 20937630447, 20959368147, 20980528897, 21001113331, 21021122000, 21040555343, 21059413841, 21077697955, 21095408673,
  21112545962, 21129110256, 21145101970, 21160521498, 21175369214, 21189645472, 21203350604, 21216484923, 21229048686, 21241042163,
  21252465603, 21263319235, 21273603265, 21283317878, 21292463201, 21301039375, 21309046520, 21316484731, 21323354083, 21329654589,
  21335386277, 21340549152, 21345143195, 21349168364, 21352624592, 21355511789, 21357829839, 21359578561, 21360757790, 21361367335,
  21361406980, 21360876483, 21359775575, 21358104470, 21355863779, 21353053055, 21349671909, 21345719838, 21341196307, 21336100844,
  21330432855, 21324191717, 21317377328, 21309988999, 21302026008, 21293487601, 21284372991, 21274681357, 21264411845, 21253563665,
  21242135891, 21230127562, 21217537678, 21204365308, 21190609376, 21176268768, 21161342437, 21145829187, 21129728113, 21113038045,
  21095757655, 21077885569, 21059420367, 21040360584, 21020704826, 21000451528, 20979599075, 20958145799, 20936089979, 20913429969,
  20890163935, 20866289984, 20841806165, 20816710663, 20791001504, 20764676346, 20737733096, 20710169519, 20681983177, 20653171796,
  20623732767, 20593663700, 20562961786, 20531624358, 20499648595, 20467031571, 20433770285, 20399861612, 20365302297, 20330088993,
  20294218236, 20257686439, 20220489897, 20182624740, 20144087095, 20104872790, 20064977492, 20024396698, 19983125723, 19941159686,
  19898493503, 19855121866, 19811039233, 19766239806, 19720717581, 19674466168, 19627478856, 19579748580, 19531267890, 19482028907,
  19432023282, 19381242140, 19329676043, 19277314841, 19224147621, 19170162586, 19115346899, 19059686497, 19003165806, 18945767393,
  18887471440, 18828254106, 18768652407, 18708664639, 18648289070, 18587523960, 18526429148, 18465031880, 18403237734, 18341044908,
  18278447314, 18215447376, 18152043235, 18088233010, 18024014802, 17959382302, 17894337962, 17828879822, 17763005899, 17696714192,
  17629998156, 17562851161, 17495280249, 17427292547, 17358867444, 17289998081, 17220701005, 17150969325, 17080805579, 17010231458,
  16939211186, 16867737619, 16795813249, 16723445503, 16650622176, 16577340838, 16503599021, 16429394247, 16354723996, 16279590822,
  16203992177, 16127920307, 16051372556, 15974351512, 15896854486, 15818889399, 15740442868, 15661495907, 15582056454, 15502121626,
  15421782115, 15340863618, 15259446419, 15177527502, 15095103812, 15012172250, 14928729675, 14844772902, 14760298702, 14675297896,
  14589773069, 14503720849, 14417137815, 14330020496, 14242365370, 14154162670, 14065414965, 13976118570, 13886269756, 13795864711,
  13704893108, 13613357503, 13521253928, 13428578322, 13335326573, 13241494502, 13147077860, 13052072327, 12956466583, 12860263098,
  12763457328, 12666044649, 12568020356, 12469379662, 12370205468, 12270566147, 12170280354, 12069357697, 11967777890, 11865535427,
  11762640089, 11659070782, 11554821706, 11449981971, 11344450378, 11238220739, 11131286771, 11023642029, 10915279950, 10806193848,
  10696394014, 10585856277, 10474573506, 10362538377, 10249761436, 10136216994, 10021897251, 9906812905, 9790937009, 9674318746,
  9556911245, 9438686241, 9319634716, 9199747381, 9079014728, 8957447854, 8835015835, 8711708376, 8587514922, 8462424578,
  8336448641, 8209553081, 8081726026, 7952955271, 7823262540, 7692618664, 7560958242, 7428321802, 7294682851, 7160004252,
  7024311842, 6887545436, 6749740434, 6610822415, 6470812551, 6329682023, 6187409976, 6043980469, 5899369194, 5753550638,
  5606505865, 5458211200, 5308642100, 5157774795, 5005576924, 4852044398, 4697121829, 4540777328, 4382977269, 4223685848,
  4062864791, 3900474234, 3736470529, 3570808148, 3403437640, 3234317432, 3063375520, 2890549947, 2715773507, 2538972473,
  2360065919, 2178965144, 1995571261, 1809778319, 1621454747, 1430458982, 1236628154, 1039771655, 839665531, 636035974,
  428547623, 216772850, 0]

private def c172_out : List Nat :=
[0, 158763637, 316936078, 474517267, 631507145, 787905648, 943712706, 1098928246, 1253552189, 1407584451,
  1561024943, 1713873569, 1866130227, 2017794810, 2168867203, 2319347283, 2469234921, 2618529979, 2767232310, 2915341759,
  3062858178, 3209781430, 3356111384, 3501847918, 3646990922, 3791540296, 3935495947, 4078857791, 4221625751, 4363799757,
  4505379746, 4646365663, 4786757459, 4926555093, 5065758529, 5204367738, 5342382698, 5479803393, 5616629812, 5752861951,
  5888499811, 6023543400, 6157992730, 6291847818, 6425108687, 6557775364, 6689847883, 6821326283, 6952210607, 7082500903,
  7212197223, 7341299623, 7469808164, 7597722910, 7725043929, 7851771293, 7977905078, 8103445362, 8228392227, 8352745759,
  8476506046, 8599673179, 8722247253, 8844228365, 8965616615, 9086412105, 9206614939, 9326225224, 9445243071, 9563668590,
  9681501894, 9798743097, 9915392315, 10031449666, 10146915267, 10261789239, 10376071703, 10489762781, 10602862596, 10715371271,
  10827288930, 10938615697, 11049351698, 11159497057, 11269051899, 11378016350, 11486390534, 11594174575, 11701368598, 11807972725,
  11913987080, 12019411784, 12124246958, 12228492721, 12332149193, 12435216490, 12537694728, 12639584020, 12740884479, 12841596215,
  12941719335, 13041253946, 13140200154, 13238558069, 13336327797, 13433509441, 13530103101, 13626108872, 13721526848, 13816357118,
  13910599766, 14004254876, 14097322527, 14189802793, 14281695744, 14373001445, 14463719955, 14553851328, 14643395614, 14732352856,
  14820723092, 14908506353, 14995702666, 15082312050, 15168334519, 15253770079, 15338618731, 15422880469, 15506555281, 15589643148,
  15672144041, 15754057926, 15835384758, 15916124485, 15996277047, 16075842374, 16154820387, 16233210997, 16311014107, 16388229609,
  16464857385, 16540897307, 16616349236, 16691213023, 16765488505, 16839175510, 16912273853, 16984783335, 17056703746, 17128034862,
  17198776445, 17268928244, 17338489994, 17407461413, 17475842206, 17543632060, 17610830648, 17677437624, 17743452625, 17808875271,
  17873705163, 17937941882, 18001584990, 18064634028, 18127088515, 18188947950, 18250211806, 18310879534, 18370950558, 18430424277,
  18489300062, 18547577256, 18605255171, 18662333090, 18718810261, 18774685899, 18829959181, 18884629247, 18938695195, 18992156080,
  19045010911, 19097258648, 19148898198, 19199928411, 19250348075, 19300155910, 19349350562, 19397930595, 19445894479, 19493240578,
  19539967126, 19586075492, 19631567024, 19676443055, 19720704898, 19764354207, 19807392784, 19849821873, 19891642700, 19932856448,
  19973464307, 20013467450, 20052867031, 20091664188, 20129860014, 20167455612, 20204452065, 20240850439, 20276651782, 20311857098,
  20346467348, 20380483526, 20413906663, 20446737663, 20478977387, 20510626785, 20541686763, 20572158236, 20602042239, 20631339594,
  20660051076, 20688177470, 20715719601, 20742678216, 20769054046, 20794847801, 20820060174, 20844691839, 20868743480, 20892215764,
  20915109307, 20937424708, 20959162576, 20980323502, 21000908118, 21020916976, 21040350515, 21059209215, 21077493539, 21095204473,
  21112341985, 21128906509, 21144898460, 21160318231, 21175166197, 21189442711, 21203148106, 21216282694, 21228846732, 21240840491,
  21252264219, 21263118145, 21273402476, 21283117396, 21292263032, 21300839526, 21308846996, 21316285539, 21323155228, 21329456077,
  21335188114, 21340351344, 21344945748, 21348971284, 21352427885, 21355315460, 21357633894, 21359383006, 21360562631, 21361172578,
  21361212631, 21360682547, 21359582057, 21357911376, 21355671114, 21352860825, 21349480120, 21345528494, 21341005415, 21335910409,
  21330242882, 21324002211, 21317188295, 21309800443, 21301837934, 21293300015, 21284185898, 21274494762, 21264225753, 21253378081,
  21241950821, 21229943010, 21217353650, 21204181808, 21190426409, 21176086339, 21161160551, 21145647848, 21129547327, 21112857816,
  21095577987, 21077706467, 21059241837, 21040182630, 21020527453, 21000274741, 20979422878, 20957970196, 20935914974, 20913255567,
  20889990140, 20866116801, 20841633598, 20816538717, 20790830184, 20764505656, 20737563040, 20710000101, 20681814401, 20653003667,
  20623565288, 20593496876, 20562795622, 20531458857, 20499483761, 20466867408, 20433606797, 20399698804, 20365140172, 20329927556,
  20294057491, 20257526389, 20220330547, 20182466093, 20143929155, 20104715561, 20064820978, 20024240903, 19982970650, 19941005339,
  19898339886, 19854968982, 19810887086, 19766088401, 19720566921, 19674316257, 19627329697, 19579600177, 19531120246, 19481882025,
  19431877166, 19381096794, 19329531470, 19277171045, 19224004605, 19170020353, 19115205454, 19059545843, 19003025946, 18945628330,
  18887333177, 18828116647, 18768515752, 18708528788, 18648154023, 18587389717, 18526295709, 18464899244, 18403105902, 18340913880,
  18278317089, 18215317955, 18151914618, 18088105197, 18023887793, 17959256097, 17894212561, 17828755225, 17762882106, 17696591203,
  17629875971, 17562729779, 17495159671, 17427172773, 17358748473, 17289879913, 17220583641, 17150852764, 17080689822, 17010116505,
  16939097037, 16867624274, 16795700708, 16723333766, 16650511243, 16577230709, 16503489695, 16429285725, 16354616278, 16279483908,
  16203886067, 16127815001, 16051268054, 15974247814, 15896751592, 15818787309, 15740341582, 15661395425, 15581956776, 15502022752,
  15421684045, 15340766352, 15259349957, 15177431844, 15095008957, 15012078199, 14928636428, 14844680459, 14760207063, 14675207061,
  14589683037, 14503631620, 14417049390, 14329932875, 14242278552, 14154076656, 14065329755, 13976034164, 13886186154, 13795781913,
  13704811114, 13613276313, 13521173542, 13428498740, 13335247795, 13241416527, 13147000689, 13051995960, 12956391020, 12860188338,
  12763383371, 12665971496, 12567948007, 12469308117, 12370134727, 12270496210, 12170211221, 12069289368, 11967710365, 11865468706,
  11762574172, 11659005669, 11554757397, 11449918466, 11344387677, 11238158842, 11131225678, 11023581740, 10915220465, 10806135167,
  10696336137, 10585799203, 10474517236, 10362482911, 10249706774, 10136163136, 10021844197, 9906760655, 9790885563, 9674268104,
  9556861407, 9438637207, 9319586486, 9199699955, 9078968106, 8957402036, 8834970820, 8711664164, 8587471514, 8462381974,
  8336406841, 8209512085, 8081685834, 7952915883, 7823223956, 7692580884, 7560921266, 7428285630, 7294647482, 7159969687,
  7024278081, 6887512479, 6749708281, 6610791065, 6470782005, 6329652281, 6187381038, 6043952335, 5899341864, 5753524112,
  5606480143, 5458186282, 5308617986, 5157751485, 5005554418, 4852022696, 4697100931, 4540757233, 4382957978, 4223667360,
  4062847107, 3900457354, 3736454453, 3570792876, 3403423171, 3234303766, 3063362658, 2890537889, 2715762253, 2538962022,
  2360056272, 2178956300, 1995563221, 1809771083, 1621448315, 1430453354, 1236623330, 1039767635, 839662315, 636033562,
  428546015, 216772046, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 532 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 402 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 95592612 96333640 1000000 tailC_130_1024 402 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 260446304838 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    260446304838 * 741028 ^ 80 ≤ 11 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 11 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 532, (runPrimalTours 532 130 1024 80 (gsInitList180 532)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 532) (b := 130) (epsP := 1024) (s_sub_b := 402) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 95592612) (bp := 96333640) (p := 741028) (q := 1000000)
    (D := 1000000000) (A := 260446304838) (B := 11) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 532 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 363) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 532 170 44000 2 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 362) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 532 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 361) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 532 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 360) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 532 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 360) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 532 172 44000 25 c171_out = c172_out := by
  have ha0 : runPrimalTours 532 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 532 172 44000 25 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 532 172 44000 t c171_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 532 172 44000 14 11 c171_out).trans
        ((congrArg (runPrimalTours 532 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 532 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 532 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 158763632 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 532 W14_D_FIN W14_EPS_172 (runCone 532 w14OuterCone c172_out) = 158763632 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 158763632 D24 (1134685 * 1134685) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 532 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 532 532 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 532 532 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 532, (gsSchedUQ24_180 532 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 532 w14OuterStages = (runPrimalTours 532 172 W14_EPS_172 25 (runPrimalTours 532 171 W14_EPS_172 2 (runPrimalTours 532 170 W14_EPS_172 2 (runPrimalTours 532 169 W14_EPS_172 2 (runPrimalTours 532 130 W14_EPS_PRE 80 (gsInitList180 532)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 532 w14OuterStages = (runPrimalTours 532 172 44000 25 (runPrimalTours 532 171 44000 2 (runPrimalTours 532 170 44000 2 (runPrimalTours 532 169 44000 2 (runPrimalTours 532 130 1024 80 (gsInitList180 532)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 532, (runPrimalTours 532 169 44000 2 (runPrimalTours 532 130 1024 80 (gsInitList180 532))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 532, (runPrimalTours 532 170 44000 2 (runPrimalTours 532 169 44000 2 (runPrimalTours 532 130 1024 80 (gsInitList180 532)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  have h3 : ∀ r ≤ 532, (runPrimalTours 532 171 44000 2 (runPrimalTours 532 170 44000 2 (runPrimalTours 532 169 44000 2 (runPrimalTours 532 130 1024 80 (gsInitList180 532))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 532 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 532) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 532) (le_refl 532)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 532) (le_refl 532)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 158763632 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 532 W14_D_FIN W14_EPS_172
            (runCone 532 w14OuterCone (gsSchedUQ24_180 532 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 532 W14_D_FIN W14_EPS_172 (runCone 532 w14OuterCone c172_out) := hmono_n
      _ = 158763632 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((158763632 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1134685 * 1134685 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
