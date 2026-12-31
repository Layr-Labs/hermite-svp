import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 573` Hermite Multiplier (`gamma = 1621462 / 10000 = 162.146200`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x1 -> 170x7 -> 171x2 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `170741660` (`gamma_exact = 162.146135 <= 162.146200`).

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
def W14_GAMMA_NUM : Nat := 1621462
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 7 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 21 W14_EPS_172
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
[0, 1444807936, 2884564096, 4319268480, 5748921088, 7173521920, 8593070976, 10007568256, 11417013760, 12821407488,
  14220749440, 15615039616, 17004278016, 18388464640, 19767599488, 21141682560, 22510713856, 23874693376, 25233621120, 26587497088,
  27936321280, 29280093696, 30618814336, 31952483200, 33281100288, 34604665600, 35923179136, 37236640896, 38545050880, 39848409088,
  41146715520, 42439970176, 43728173056, 45011324160, 46289423488, 47562471040, 48830466816, 50093410816, 51351303040, 52604143488,
  53851932160, 55094669056, 56332354176, 57564987520, 58792569088, 60015098880, 61232576896, 62445003136, 63652377600, 64854700288,
  66051971200, 67244190336, 68431357696, 69613473280, 70790537088, 71962549120, 73129509376, 74291417856, 75448274560, 76600079488,
  77746832640, 78888534016, 80025183616, 81156781440, 82283327488, 83404821760, 84521264256, 85632654976, 86738993920, 87840281088,
  88936516480, 90027700096, 91113831936, 92194912000, 93270940288, 94341916800, 95407841536, 96468714496, 97524535680, 98575305088,
  99621022720, 100661688576, 101697302656, 102727864960, 103753375488, 104773834240, 105789241216, 106799596416, 107804899840, 108805151488,
  109800351360, 110790499456, 111775595776, 112755640320, 113730633088, 114700574080, 115665463296, 116625300736, 117580086400, 118529820288,
  119474502400, 120414132736, 121348711296, 122278238080, 123202713088, 124122136320, 125036507776, 125945827456, 126850095360, 127749311488,
  128643475840, 129532588416, 130416649216, 131295658240, 132169615488, 133038520960, 133902374656, 134761176576, 135614926720, 136463625088,
  137307271680, 138145866496, 138979409536, 139807900800, 140631340288, 141449728000, 142263063936, 143071348096, 143874580480, 144672761088,
  145465889920, 146253966976, 147036992256, 147814965760, 148587887488, 149355757440, 150118575616, 150876342016, 151629056640, 152376719488,
  153119330560, 153856889856, 154589397376, 155316853120, 156039257088, 156756609280, 157468909696, 158176158336, 158878355200, 159575500288,
  160267593600, 160954635136, 161636624896, 162313562880, 162985449088, 163652283520, 164314066176, 164970797056, 165622476160, 166269103488,
  166910679040, 167547202816, 168178674816, 168805095040, 169426463488, 170042780160, 170654045056, 171260258176, 171861419520, 172457529088,
  173048586880, 173634592896, 174215547136, 174791449600, 175362300288, 175928099200, 176488846336, 177044541696, 177595185280, 178140777088,
  178681317120, 179216805376, 179747241856, 180272626560, 180792959488, 181308240640, 181818470016, 182323647616, 182823773440, 183318847488,
  183808869760, 184293840256, 184773758976, 185248625920, 185718441088, 186183204480, 186642916096, 187097575936, 187547184000, 187991740288,
  188431244800, 188865697536, 189295098496, 189719447680, 190138745088, 190552990720, 190962184576, 191366326656, 191765416960, 192159455488,
  192548442240, 192932377216, 193311260416, 193685091840, 194053871488, 194417599360, 194776275456, 195129899776, 195478472320, 195821993088,
  196160462080, 196493879296, 196822244736, 197145558400, 197463820288, 197777030400, 198085188736, 198388295296, 198686350080, 198979353088,
  199267304320, 199550203776, 199828051456, 200100847360, 200368591488, 200631283840, 200888924416, 201141513216, 201389050240, 201631535488,
  201868968960, 202101350656, 202328680576, 202550958720, 202768185088, 202980359680, 203187482496, 203389553536, 203586572800, 203778540288,
  203965456000, 204147319936, 204324132096, 204495892480, 204662601088, 204824257920, 204980862976, 205132416256, 205278917760, 205420367488,
  205556765440, 205688111616, 205814406016, 205935648640, 206051839488, 206162978560, 206269065856, 206370101376, 206466085120, 206557017088,
  206642897280, 206723725696, 206799502336, 206870227200, 206935900288, 206996521600, 207052091136, 207102608896, 207148074880, 207188489088,
  207223851520, 207254162176, 207279421056, 207299628160, 207314783488, 207324887040, 207329938816, 207329938816, 207324887040, 207314783488,
  207299628160, 207279421056, 207254162176, 207223851520, 207188489088, 207148074880, 207102608896, 207052091136, 206996521600, 206935900288,
  206870227200, 206799502336, 206723725696, 206642897280, 206557017088, 206466085120, 206370101376, 206269065856, 206162978560, 206051839488,
  205935648640, 205814406016, 205688111616, 205556765440, 205420367488, 205278917760, 205132416256, 204980862976, 204824257920, 204662601088,
  204495892480, 204324132096, 204147319936, 203965456000, 203778540288, 203586572800, 203389553536, 203187482496, 202980359680, 202768185088,
  202550958720, 202328680576, 202101350656, 201868968960, 201631535488, 201389050240, 201141513216, 200888924416, 200631283840, 200368591488,
  200100847360, 199828051456, 199550203776, 199267304320, 198979353088, 198686350080, 198388295296, 198085188736, 197777030400, 197463820288,
  197145558400, 196822244736, 196493879296, 196160462080, 195821993088, 195478472320, 195129899776, 194776275456, 194417599360, 194053871488,
  193685091840, 193311260416, 192932377216, 192548442240, 192159455488, 191765416960, 191366326656, 190962184576, 190552990720, 190138745088,
  189719447680, 189295098496, 188865697536, 188431244800, 187991740288, 187547184000, 187097575936, 186642916096, 186183204480, 185718441088,
  185248625920, 184773758976, 184293840256, 183808869760, 183318847488, 182823773440, 182323647616, 181818470016, 181308240640, 180792959488,
  180272626560, 179747241856, 179216805376, 178681317120, 178140777088, 177595185280, 177044541696, 176488846336, 175928099200, 175362300288,
  174791449600, 174215547136, 173634592896, 173048586880, 172457529088, 171861419520, 171260258176, 170654045056, 170042780160, 169426463488,
  168805095040, 168178674816, 167547202816, 166910679040, 166269103488, 165622476160, 164970797056, 164314066176, 163652283520, 162985449088,
  162313562880, 161636624896, 160954635136, 160267593600, 159575500288, 158878355200, 158176158336, 157468909696, 156756609280, 156039257088,
  155316853120, 154589397376, 153856889856, 153119330560, 152376719488, 151629056640, 150876342016, 150118575616, 149355757440, 148587887488,
  147814965760, 147036992256, 146253966976, 145465889920, 144672761088, 143874580480, 143071348096, 142263063936, 141449728000, 140631340288,
  139807900800, 138979409536, 138145866496, 137307271680, 136463625088, 135614926720, 134761176576, 133902374656, 133038520960, 132169615488,
  131295658240, 130416649216, 129532588416, 128643475840, 127749311488, 126850095360, 125945827456, 125036507776, 124122136320, 123202713088,
  122278238080, 121348711296, 120414132736, 119474502400, 118529820288, 117580086400, 116625300736, 115665463296, 114700574080, 113730633088,
  112755640320, 111775595776, 110790499456, 109800351360, 108805151488, 107804899840, 106799596416, 105789241216, 104773834240, 103753375488,
  102727864960, 101697302656, 100661688576, 99621022720, 98575305088, 97524535680, 96468714496, 95407841536, 94341916800, 93270940288,
  92194912000, 91113831936, 90027700096, 88936516480, 87840281088, 86738993920, 85632654976, 84521264256, 83404821760, 82283327488,
  81156781440, 80025183616, 78888534016, 77746832640, 76600079488, 75448274560, 74291417856, 73129509376, 71962549120, 70790537088,
  69613473280, 68431357696, 67244190336, 66051971200, 64854700288, 63652377600, 62445003136, 61232576896, 60015098880, 58792569088,
  57564987520, 56332354176, 55094669056, 53851932160, 52604143488, 51351303040, 50093410816, 48830466816, 47562471040, 46289423488,
  45011324160, 43728173056, 42439970176, 41146715520, 39848409088, 38545050880, 37236640896, 35923179136, 34604665600, 33281100288,
  31952483200, 30618814336, 29280093696, 27936321280, 26587497088, 25233621120, 23874693376, 22510713856, 21141682560, 19767599488,
  18388464640, 17004278016, 15615039616, 14220749440, 12821407488, 11417013760, 10007568256, 8593070976, 7173521920, 5748921088,
  4319268480, 2884564096, 1444807936, 0]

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
[0, 206772629, 412825698, 618159211, 822773172, 1026667584, 1229842453, 1432297783, 1634033579, 1835049847,
  2035346592, 2234923820, 2433781537, 2631919749, 2829338463, 3026037685, 3222017422, 3417277682, 3611818472, 3805639799,
  3998741670, 4191124094, 4382787078, 4573730630, 4763954758, 4953459471, 5142244776, 5330310681, 5517657195, 5704284325,
  5890192080, 6075380467, 6259849494, 6443599169, 6626629499, 6808940491, 6990532152, 7171404489, 7351557507, 7530991213,
  7709705612, 7887700709, 8064976508, 8241533014, 8417370229, 8592488155, 8766886795, 8940566149, 9113526217, 9285766998,
  9457288490, 9628090690, 9798173593, 9967537194, 10136181486, 10304106459, 10471312104, 10637798409, 10803565359, 10968612940,
  11132941136, 11296549928, 11459439299, 11621609228, 11783059696, 11943790682, 12103802164, 12263094120, 12421666528, 12579519366,
  12736652611, 12893066241, 13048760233, 13203734565, 13357989216, 13511524163, 13664339386, 13816434864, 13967810577, 14118466506,
  14268402632, 14417618937, 14566115405, 14713892019, 14860948764, 15007285627, 15152902594, 15297799654, 15441976795, 15585434009,
  15728171286, 15870188620, 16011486006, 16152063439, 16291920915, 16431058433, 16569475993, 16707173596, 16844151244, 16980408942,
  17115946695, 17250764510, 17384862396, 17518240363, 17650898423, 17782836589, 17914054875, 18044553298, 18174331875, 18303390626,
  18431729570, 18559348730, 18686248129, 18812427792, 18937887744, 19062628013, 19186648627, 19309949615, 19432531008, 19554392837,
  19675535135, 19795957936, 19915661274, 20034645184, 20152909702, 20270454866, 20387280712, 20503387279, 20618774606, 20733442731,
  20847391694, 20960621534, 21073132292, 21184924007, 21295996719, 21406350468, 21515985294, 21624901235, 21733098331, 21840576620,
  21947336141, 22053376930, 22158699023, 22263302456, 22367187262, 22470353475, 22572801126, 22674530245, 22775540861, 22875833000,
  22975406686, 23074261942, 23172398788, 23269817242, 23366517319, 23462499031, 23557762387, 23652307393, 23746134052, 23839242363,
  23931632321, 24023303916, 24114257136, 24204491963, 24294008374, 24382806341, 24470885832, 24558246807, 24644889222, 24730813025,
  24816018159, 24900504559, 24984272153, 25067320861, 25149650594, 25231261256, 25312152740, 25392324931, 25471777702, 25550510915,
  25628524422, 25705818062, 25782391660, 25858245027, 25933377959, 26007790236, 26081481620, 26154451890, 26226700844, 26298228298,
  26369034083, 26439118047, 26508480053, 26577119986, 26645037739, 26712233223, 26778706360, 26844457089, 26909485361, 26973791141,
  27037374407, 27100235149, 27162373369, 27223789081, 27284482309, 27344453090, 27403701470, 27462227506, 27520031264, 27577112821,
  27633472261, 27689109678, 27744025174, 27798218859, 27851690850, 27904441273, 27956470259, 28007777946, 28058364479, 28108230008,
  28157374690, 28205798685, 28253502159, 28300485282, 28346748228, 28392291175, 28437114305, 28481217808, 28524601885, 28567266740,
  28609212577, 28650439602, 28690948021, 28730738041, 28769809867, 28808163704, 28845799762, 28882718249, 28918919371, 28954403331,
  28989170331, 29023220568, 29056554236, 29089171527, 29121072628, 29152257722, 29182726988, 29212480598, 29241518721, 29269841519,
  29297449149, 29324341760, 29350519498, 29375982502, 29400730903, 29424764824, 29448084378, 29470689670, 29492580794, 29513757836,
  29534220870, 29553969958, 29573005152, 29591326493, 29608934008, 29625827711, 29642007603, 29657473672, 29672225892, 29686264221,
  29699588600, 29712198956, 29724095197, 29735277214, 29745744880, 29755498049, 29764536555, 29772860213, 29780468815, 29787362132,
  29793539912, 29799001880, 29803747736, 29807777154, 29811089782, 29813685241, 29815563122, 29816722988, 29817164370, 29816886769,
  29815889650, 29814172444, 29811734545, 29808575308, 29804694049, 29800090040, 29794762511, 29788710644, 29781933574, 29774430385,
  29766200105, 29757241705, 29747554097, 29737136127, 29725986572, 29714104136, 29701487445, 29688135040, 29674045369, 29659216782,
  29643647517, 29627335692, 29610279291, 29592476145, 29573923909, 29554620028, 29534566625, 29513765868, 29492219806, 29469930324,
  29446899355, 29423128795, 29398621223, 29373377858, 29347400525, 29320691015, 29293251079, 29265082432, 29236186751, 29206565676,
  29176220810, 29145153673, 29113365793, 29080858659, 29047633725, 29013692405, 28979036076, 28943666028, 28907583563, 28870789943,
  28833286393, 28795074098, 28756154155, 28716527672, 28676195718, 28635159323, 28593419477, 28550977131, 28507833196, 28463988541,
  28419443944, 28374200194, 28328258039, 28281618188, 28234281305, 28186248015, 28137519575, 28088097758, 28037982928, 27987175521,
  27935675814, 27883484039, 27830600501, 27777025341, 27722758654, 27667801220, 27612153035, 27555814047, 27498784156, 27441063214,
  27382651023, 27323547335, 27263751984, 27203264619, 27142084837, 27080212181, 27017646279, 26954386565, 26890432418, 26825783302,
  26760438480, 26694397598, 26627659944, 26560224595, 26492090566, 26423256807, 26353722204, 26283485736, 26212546154, 26140902137,
  26068552295, 25995495165, 25921729381, 25847253327, 25772065307, 25696163545, 25619546447, 25542212205, 25464158524, 25385383436,
  25305884787, 25225660153, 25144707328, 25063023659, 24980606787, 24897453799, 24813561967, 24728928362, 24643549918, 24557423471,
  24470545693, 24382913087, 24294522037, 24205368773, 24115449365, 24024759731, 23933295573, 23841052593, 23748026103, 23654211203,
  23559602776, 23464195467, 23367983669, 23270961513, 23173122839, 23074461185, 22974969760, 22874641506, 22773468867, 22671443868,
  22568558082, 22464802580, 22360167881, 22254643897, 22148219860, 22040884272, 21932624715, 21823427782, 21713278923, 21602162242,
  21490060252, 21376953512, 21262820178, 21147635339, 21031369298, 20914627609, 20797418194, 20679727674, 20561537065, 20442854308,
  20323676522, 20204094403, 20083933650, 19963274550, 19842114090, 19720449218, 19598276838, 19475593813, 19352396960, 19228683054,
  19104442919, 18979679143, 18854388358, 18728567146, 18602212040, 18475319521, 18347879826, 18219895528, 18091362946, 17962278354,
  17832637944, 17702431393, 17571661262, 17440323585, 17308414308, 17175929322, 17042864452, 16909215454, 16774978013, 16640140814,
  16504706330, 16368670023, 16232027274, 16094773383, 15956903569, 15818500738, 15679633268, 15540119821, 15399970009, 15259163553,
  15117694953, 14975573995, 14832779592, 14689305951, 14545242188, 14400487111, 14255034539, 14108878196, 13962011644, 13814428328,
  13666121571, 13517101670, 13367344462, 13216842826, 13065589446, 12913594877, 12760833438, 12607297340, 12452997291, 12297906353,
  12142073719, 11985452530, 11828014530, 11669750714, 11510651804, 11350708304, 11189931324, 11028289953, 10865773909, 10702372652,
  10538075301, 10372893168, 10206792239, 10039760657, 9871786234, 9702890712, 9533044941, 9362183538, 9190347051, 9017509008,
  8843632294, 8668742768, 8492780270, 8315780224, 8137668235, 7958465504, 7778143239, 7596680617, 7414061728, 7230262299,
  7045256853, 6859026493, 6671547584, 6482795626, 6292746895, 6101369080, 5908658145, 5714558759, 5519039093, 5322065589,
  5123602513, 4923611670, 4722053280, 4518883788, 4314057769, 4107525884, 3899246687, 3689148314, 3477168967, 3263241617,
  3047292742, 2829241653, 2608999925, 2386468996, 2161543306, 1934091760, 1703973393, 1471026103, 1235060304, 995853475,
  753133956, 506569969, 255741047, 0]

private def eVec130 : List Nat :=
[0, 7774332, 15527705, 23259929, 30970817, 38660182, 46327839, 53973604, 61597293, 69198726,
  76777722, 84334100, 91867683, 99378295, 106865758, 114329900, 121770545, 129187523, 136580662, 143949792,
  151294745, 158615353, 165911451, 173182873, 180429456, 187651038, 194847457, 202018552, 209164166, 216284140,
  223378319, 230446547, 237488670, 244504535, 251493991, 258456887, 265393075, 272302407, 279184736, 286039916,
  292867804, 299668256, 306441131, 313186288, 319903588, 326592893, 333254065, 339886970, 346491473, 353067440,
  359614739, 366133241, 372622814, 379083332, 385514666, 391916690, 398289281, 404632314, 410945667, 417229219,
  423482850, 429706442, 435899876, 442063038, 448195811, 454298083, 460369741, 466410674, 472420772, 478399927,
  484348031, 490264978, 496150664, 502004985, 507827839, 513619126, 519378746, 525106600, 530802592, 536466626,
  542098608, 547698444, 553266045, 558801318, 564304174, 569774527, 575212290, 580617378, 585989706, 591329192,
  596635756, 601909317, 607149797, 612357118, 617531206, 622671984, 627779379, 632853321, 637893737, 642900560,
  647873719, 652813149, 657718784, 662590560, 667428414, 672232284, 677002110, 681737833, 686439395, 691106738,
  695739809, 700338553, 704902917, 709432850, 713928301, 718389221, 722815563, 727207280, 731564327, 735886660,
  740174235, 744427012, 748644949, 752828008, 756976150, 761089340, 765167540, 769210717, 773218838, 777191871,
  781129784, 785032548, 788900134, 792732516, 796529666, 800291561, 804018175, 807709486, 811365473, 814986114,
  818571391, 822121285, 825635779, 829114857, 832558504, 835966705, 839339449, 842676723, 845978516, 849244819,
  852475624, 855670923, 858830709, 861954976, 865043721, 868096940, 871114631, 874096792, 877043423, 879954524,
  882830097, 885670145, 888474671, 891243680, 893977177, 896675169, 899337662, 901964666, 904556190, 907112243,
  909632838, 912117985, 914567699, 916981992, 919360879, 921704377, 924012501, 926285269, 928522700, 930724811,
  932891624, 935023159, 937119437, 939180481, 941206315, 943196962, 945152448, 947072798, 948958041, 950808208,
  952623329, 954403438, 956148570, 957858760, 959534046, 961174468, 962780066, 964350883, 965886962, 967388348,
  968855086, 970287226, 971684815, 973047904, 974376545, 975670790, 976930693, 978156310, 979347697, 980504911,
  981628010, 982717056, 983772108, 984793229, 985780482, 986733931, 987653640, 988539676, 989392107, 990210999,
  990996423, 991748447, 992467143, 993152582, 993804838, 994423982, 995010091, 995563237, 996083499, 996570951,
  997025672, 997447740, 997837233, 998194232, 998518816, 998811067, 999071065, 999298895, 999494637, 999658377,
  999790198, 999890185, 999958424, 999995000, 1000000000, 999973511, 999915621, 999826417, 999705989, 999554425,
  999371815, 999158249, 998913818, 998638612, 998332723, 997996243, 997629263, 997231877, 996804177, 996346256,
  995858209, 995340129, 994792111, 994214249, 993606638, 992969374, 992302553, 991606269, 990880620, 990125701,
  989341610, 988528443, 987686298, 986815271, 985915461, 984986965, 984029881, 983044308, 982030343, 980988086,
  979917635, 978819089, 977692546, 976538107, 975355870, 974145935, 972908401, 971643368, 970350936, 969031204,
  967684273, 966310242, 964909211, 963481281, 962026551, 960545123, 959037095, 957502570, 955941646, 954354424,
  952741005, 951101489, 949435976, 947744567, 946027363, 944284462, 942515967, 940721977, 938902593, 937057915,
  935188043, 933293077, 931373117, 929428264, 927458617, 925464277, 923445434, 921402275, 919334989, 917243760,
  915128772, 912990209, 910828252, 908643081, 906434875, 904203809, 901950062, 899673806, 897375215, 895054461,
  892711714, 890347144, 887960918, 885553203, 883124165, 880673966, 878202771, 875710740, 873198035, 870664813,
  868111232, 865537450, 862943622, 860329902, 857696442, 855043395, 852370912, 849679142, 846968233, 844238332,
  841489586, 838722140, 835936137, 833131720, 830309031, 827468210, 824609397, 821732731, 818838348, 815926385,
  812996977, 810050258, 807086362, 804105420, 801107564, 798092924, 795061628, 792013806, 788949584, 785869088,
  782772444, 779659775, 776531206, 773386857, 770226851, 767051309, 763860349, 760654090, 757432650, 754196146,
  750944694, 747678408, 744397402, 741101791, 737791685, 734467198, 731128438, 727775517, 724408543, 721027624,
  717632868, 714224381, 710802268, 707366634, 703917583, 700455220, 696979645, 693490960, 689989267, 686474666,
  682947255, 679407134, 675854399, 672289149, 668711479, 665121485, 661519262, 657904904, 654278503, 650640154,
  646989947, 643327974, 639654325, 635969091, 632272360, 628564220, 624844761, 621114067, 617372227, 613619326,
  609855448, 606080679, 602295102, 598498800, 594691855, 590874351, 587046367, 583207984, 579359283, 575500342,
  571631241, 567752058, 563862870, 559963754, 556054787, 552136044, 548207601, 544269532, 540321911, 536364812,
  532398307, 528422469, 524437370, 520443081, 516439673, 512436265, 508432857, 504429449, 500426041, 496422633,
  492419225, 488415817, 484412409, 480409001, 476405593, 472402185, 468398777, 464395369, 460391961, 456388553,
  452385145, 448381737, 444378329, 440374921, 436371513, 432368105, 428364697, 424361289, 420357881, 416354473,
  412351065, 408347657, 404344249, 400340841, 396337433, 392334025, 388330617, 384327209, 380323801, 376320393,
  372316985, 368313577, 364310169, 360306761, 356303353, 352299945, 348296537, 344293129, 340289721, 336286313,
  332282905, 328279497, 324276089, 320272681, 316269273, 312265865, 308262457, 304259049, 300255641, 296252233,
  292248825, 288245417, 284242009, 280238601, 276235193, 272231785, 268228377, 264224969, 260221561, 256218153,
  252214745, 248211337, 244207929, 240204521, 236201113, 232197705, 228194297, 224190889, 220187481, 216184073,
  212180665, 208177257, 204173849, 200170441, 196167033, 192163625, 188160217, 184156809, 180153401, 176149993,
  172146585, 168143177, 164139769, 160136360, 156132951, 152129542, 148126133, 144122724, 140119315, 136115906,
  132112497, 128109088, 124105679, 120102270, 116098861, 112095452, 108092043, 104088634, 100085225, 96081816,
  92078407, 88074998, 84071589, 80068180, 76064771, 72061362, 68057953, 64054544, 60051135, 56047726,
  52044317, 48040908, 44037499, 40034090, 36030681, 32027272, 28023863, 24020454, 20017045, 16013636,
  12010227, 8006818, 4003409, 0]

private def u130 : List Nat :=
[0, 206772630, 412825699, 618159212, 822773173, 1026667585, 1229842454, 1432297784, 1634033580, 1835049848,
  2035346593, 2234923821, 2433781538, 2631919750, 2829338464, 3026037686, 3222017423, 3417277683, 3611818473, 3805639800,
  3998741671, 4191124095, 4382787079, 4573730631, 4763954759, 4953459472, 5142244777, 5330310682, 5517657196, 5704284326,
  5890192081, 6075380468, 6259849495, 6443599170, 6626629500, 6808940492, 6990532153, 7171404490, 7351557508, 7530991214,
  7709705613, 7887700710, 8064976509, 8241533015, 8417370230, 8592488156, 8766886796, 8940566150, 9113526218, 9285766999,
  9457288491, 9628090691, 9798173594, 9967537195, 10136181487, 10304106460, 10471312105, 10637798410, 10803565360, 10968612941,
  11132941137, 11296549929, 11459439300, 11621609229, 11783059697, 11943790683, 12103802165, 12263094121, 12421666529, 12579519367,
  12736652612, 12893066242, 13048760234, 13203734567, 13357989218, 13511524165, 13664339388, 13816434866, 13967810579, 14118466508,
  14268402634, 14417618939, 14566115407, 14713892021, 14860948766, 15007285629, 15152902596, 15297799656, 15441976797, 15585434011,
  15728171288, 15870188622, 16011486008, 16152063441, 16291920917, 16431058435, 16569475995, 16707173598, 16844151246, 16980408944,
  17115946697, 17250764512, 17384862398, 17518240365, 17650898425, 17782836591, 17914054877, 18044553300, 18174331877, 18303390628,
  18431729572, 18559348732, 18686248131, 18812427794, 18937887746, 19062628015, 19186648629, 19309949617, 19432531010, 19554392839,
  19675535137, 19795957938, 19915661276, 20034645186, 20152909704, 20270454868, 20387280714, 20503387281, 20618774608, 20733442733,
  20847391696, 20960621536, 21073132294, 21184924009, 21295996721, 21406350470, 21515985296, 21624901237, 21733098333, 21840576622,
  21947336143, 22053376932, 22158699025, 22263302458, 22367187264, 22470353477, 22572801128, 22674530247, 22775540863, 22875833002,
  22975406688, 23074261944, 23172398790, 23269817244, 23366517321, 23462499033, 23557762389, 23652307395, 23746134054, 23839242365,
  23931632323, 24023303918, 24114257138, 24204491965, 24294008376, 24382806343, 24470885834, 24558246809, 24644889224, 24730813027,
  24816018161, 24900504561, 24984272155, 25067320863, 25149650596, 25231261258, 25312152742, 25392324933, 25471777704, 25550510917,
  25628524424, 25705818064, 25782391662, 25858245029, 25933377961, 26007790238, 26081481622, 26154451892, 26226700846, 26298228300,
  26369034085, 26439118049, 26508480055, 26577119988, 26645037741, 26712233225, 26778706362, 26844457091, 26909485363, 26973791143,
  27037374409, 27100235151, 27162373371, 27223789083, 27284482311, 27344453092, 27403701472, 27462227508, 27520031266, 27577112823,
  27633472263, 27689109680, 27744025176, 27798218861, 27851690852, 27904441275, 27956470261, 28007777948, 28058364481, 28108230010,
  28157374692, 28205798687, 28253502161, 28300485284, 28346748230, 28392291177, 28437114307, 28481217810, 28524601887, 28567266742,
  28609212579, 28650439604, 28690948023, 28730738043, 28769809869, 28808163706, 28845799764, 28882718251, 28918919373, 28954403333,
  28989170333, 29023220570, 29056554238, 29089171529, 29121072630, 29152257724, 29182726990, 29212480600, 29241518723, 29269841521,
  29297449151, 29324341762, 29350519500, 29375982504, 29400730905, 29424764826, 29448084380, 29470689672, 29492580796, 29513757838,
  29534220872, 29553969960, 29573005154, 29591326495, 29608934010, 29625827713, 29642007605, 29657473674, 29672225894, 29686264223,
  29699588602, 29712198958, 29724095199, 29735277216, 29745744882, 29755498051, 29764536557, 29772860215, 29780468817, 29787362134,
  29793539914, 29799001882, 29803747738, 29807777156, 29811089784, 29813685243, 29815563124, 29816722990, 29817164372, 29816886771,
  29815889652, 29814172446, 29811734547, 29808575310, 29804694051, 29800090042, 29794762513, 29788710646, 29781933576, 29774430387,
  29766200107, 29757241707, 29747554099, 29737136129, 29725986574, 29714104138, 29701487447, 29688135042, 29674045371, 29659216784,
  29643647519, 29627335694, 29610279293, 29592476147, 29573923911, 29554620030, 29534566627, 29513765870, 29492219808, 29469930326,
  29446899357, 29423128797, 29398621225, 29373377860, 29347400527, 29320691017, 29293251081, 29265082434, 29236186753, 29206565678,
  29176220812, 29145153675, 29113365795, 29080858661, 29047633727, 29013692407, 28979036078, 28943666030, 28907583565, 28870789945,
  28833286395, 28795074100, 28756154157, 28716527674, 28676195720, 28635159325, 28593419479, 28550977133, 28507833198, 28463988543,
  28419443946, 28374200196, 28328258041, 28281618190, 28234281307, 28186248017, 28137519577, 28088097760, 28037982930, 27987175523,
  27935675816, 27883484041, 27830600503, 27777025343, 27722758656, 27667801222, 27612153037, 27555814049, 27498784158, 27441063216,
  27382651025, 27323547337, 27263751986, 27203264621, 27142084839, 27080212183, 27017646281, 26954386567, 26890432420, 26825783304,
  26760438482, 26694397600, 26627659946, 26560224597, 26492090568, 26423256809, 26353722206, 26283485738, 26212546156, 26140902139,
  26068552297, 25995495167, 25921729383, 25847253329, 25772065309, 25696163547, 25619546449, 25542212207, 25464158526, 25385383438,
  25305884789, 25225660155, 25144707330, 25063023661, 24980606789, 24897453801, 24813561969, 24728928364, 24643549920, 24557423473,
  24470545695, 24382913089, 24294522039, 24205368775, 24115449367, 24024759733, 23933295575, 23841052595, 23748026105, 23654211205,
  23559602778, 23464195469, 23367983671, 23270961515, 23173122841, 23074461187, 22974969762, 22874641508, 22773468869, 22671443870,
  22568558084, 22464802582, 22360167883, 22254643899, 22148219862, 22040884274, 21932624717, 21823427784, 21713278925, 21602162244,
  21490060254, 21376953514, 21262820180, 21147635341, 21031369300, 20914627611, 20797418196, 20679727676, 20561537067, 20442854309,
  20323676523, 20204094404, 20083933651, 19963274551, 19842114091, 19720449219, 19598276839, 19475593814, 19352396961, 19228683055,
  19104442920, 18979679144, 18854388359, 18728567147, 18602212041, 18475319522, 18347879827, 18219895529, 18091362947, 17962278355,
  17832637945, 17702431394, 17571661263, 17440323586, 17308414309, 17175929323, 17042864453, 16909215455, 16774978014, 16640140815,
  16504706331, 16368670024, 16232027275, 16094773384, 15956903570, 15818500739, 15679633269, 15540119822, 15399970010, 15259163554,
  15117694954, 14975573996, 14832779593, 14689305952, 14545242189, 14400487112, 14255034540, 14108878197, 13962011645, 13814428329,
  13666121572, 13517101671, 13367344463, 13216842827, 13065589447, 12913594878, 12760833439, 12607297341, 12452997292, 12297906354,
  12142073720, 11985452531, 11828014531, 11669750715, 11510651805, 11350708305, 11189931325, 11028289954, 10865773910, 10702372653,
  10538075302, 10372893169, 10206792240, 10039760658, 9871786235, 9702890713, 9533044942, 9362183539, 9190347052, 9017509009,
  8843632295, 8668742769, 8492780271, 8315780225, 8137668236, 7958465505, 7778143240, 7596680618, 7414061729, 7230262300,
  7045256854, 6859026494, 6671547585, 6482795627, 6292746896, 6101369081, 5908658146, 5714558760, 5519039094, 5322065590,
  5123602514, 4923611671, 4722053281, 4518883789, 4314057770, 4107525885, 3899246688, 3689148315, 3477168968, 3263241618,
  3047292743, 2829241654, 2608999926, 2386468997, 2161543307, 1934091761, 1703973394, 1471026104, 1235060305, 995853476,
  753133957, 506569970, 255741048, 0]

private def c169_out : List Nat :=
[0, 196662760, 392666008, 588009393, 782692566, 976715180, 1170076889, 1362777350, 1554816219, 1746193155,
  1936907818, 2126959869, 2316348970, 2505074784, 2693136975, 2880535209, 3067269151, 3253338468, 3438742827, 3623481895,
  3807555341, 3990962835, 4173704046, 4355778646, 4537186308, 4717926705, 4897999513, 5077404407, 5256141066, 5434209169,
  5611608398, 5788338435, 5964398964, 6139789672, 6314510247, 6488560379, 6661939760, 6834648084, 7006685048, 7178050349,
  7348743688, 7518764768, 7688113294, 7856788974, 8024791516, 8192120633, 8358776039, 8524757451, 8690064589, 8854697174,
  9018654930, 9181937584, 9344544865, 9506476506, 9667732240, 9828311805, 9988214940, 10147441388, 10305990893, 10463863203,
  10621058068, 10777575240, 10933414475, 11088575532, 11243058171, 11396862155, 11549987251, 11702433227, 11854199854, 12005286906,
  12155694160, 12305421394, 12454468390, 12602834932, 12750520806, 12897525801, 13043849708, 13189492320, 13334453433, 13478732845,
  13622330356, 13765245768, 13907478885, 14049029514, 14189897463, 14330082543, 14469584566, 14608403345, 14746538697, 14883990439,
  15020758391, 15156842373, 15292242207, 15426957717, 15560988728, 15694335067, 15826996560, 15958973037, 16090264327, 16220870261,
  16350790670, 16480025386, 16608574242, 16736437071, 16863613708, 16990103986, 17115907740, 17241024804, 17365455012, 17489198199,
  17612254199, 17734622846, 17856303973, 17977297413, 18097602998, 18217220558, 18336149923, 18454390922, 18571943382, 18688807128,
  18804981984, 18920467772, 19035264312, 19149371422, 19262788917, 19375516608, 19487554306, 19598901816, 19709558941, 19819525480,
  19928801229, 20037385978, 20145279514, 20252481618, 20358992067, 20464810632, 20569937078, 20674371164, 20778112642, 20881161257,
  20983516746, 21085178838, 21186147253, 21286421702, 21386001886, 21484887494, 21583078203, 21680573678, 21777373598, 21873477656,
  21968885559, 22063597028, 22157611796, 22250929609, 22343550231, 22435473433, 22526698998, 22617226723, 22707056414, 22796187890,
  22884620981, 22972355526, 23059391377, 23145728393, 23231366445, 23316305413, 23400545187, 23484085664, 23566926752, 23649068366,
  23730510429, 23811252873, 23891295636, 23970638665, 24049281913, 24127225340, 24204468913, 24281012605, 24356856394, 24432000265,
  24506444208, 24580188219, 24653232297, 24725576447, 24797220678, 24868165003, 24938409439, 25007954007, 25076798735, 25144943661,
  25212388825, 25279134270, 25345180039, 25410526178, 25475172733, 25539119751, 25602367280, 25664915371, 25726764076, 25787913445,
  25848363529, 25908114376, 25967166033, 26025518546, 26083171960, 26140126316, 26196381653, 26251938008, 26306795415, 26360953904,
  26414413501, 26467174230, 26519236110, 26570599157, 26621263383, 26671228795, 26720495394, 26769063174, 26816932124, 26864102225,
  26910573452, 26956345772, 27001419145, 27045793521, 27089468842, 27132445043, 27174722047, 27216299769, 27257178113, 27297356974,
  27336836234, 27375615765, 27413695425, 27451075059, 27487754501, 27523733570, 27559012071, 27593589794, 27627466514, 27660641989,
  27693115962, 27724888157, 27755958281, 27786326022, 27815991048, 27844953008, 27873211528, 27900766212, 27927616643, 27953762379,
  27979202954, 28003937875, 28027966623, 28051288648, 28073903373, 28095810187, 28117008448, 28137497479, 28157276566, 28176344959,
  28194701866, 28212346455, 28229277846, 28245495113, 28260997280, 28275783316, 28289852133, 28303202580, 28315833441, 28327743428,
  28338931173, 28349395223, 28359134031, 28368145942, 28376429183, 28383981843, 28390801848, 28396890719, 28402250014, 28406881204,
  28410785638, 28413964704, 28416419765, 28418152712, 28419164395, 28419456132, 28419029217, 28417884918, 28416024476, 28413449108,
  28410160003, 28406158326, 28401445178, 28396021672, 28389888892, 28383047896, 28375499716, 28367245357, 28358285759, 28348621873,
  28338254622, 28327184901, 28315413579, 28302941456, 28289769345, 28275898030, 28261328265, 28246060777, 28230096263, 28213435391,
  28196078800, 28178027057, 28159280742, 28139840403, 28119706559, 28098879697, 28077360273, 28055149231, 28032247914, 28008656585,
  27984375561, 27959405037, 27933745175, 27907396194, 27880358187, 27852631212, 27824215854, 27795112095, 27765319881, 27734839122,
  27703669690, 27671811418, 27639264102, 27606027599, 27572101625, 27537485854, 27502179919, 27466183519, 27429496202, 27392117472,
  27354046900, 27315283899, 27275828179, 27235679172, 27194836147, 27153298325, 27111064875, 27068134916, 27024507637, 26980182050,
  26935157111, 26889431720, 26843004720, 26795875027, 26748041362, 26699502384, 26650256688, 26600303004, 26549639900, 26498265563,
  26446178432, 26393376799, 26339858745, 26285622517, 26230666015, 26174987362, 26118584252, 26061454517, 26003595832, 25945005762,
  25885681794, 25825621285, 25764821457, 25703279436, 25640992227, 25577956705, 25514169626, 25449627572, 25384327122, 25318264549,
  25251435957, 25183837277, 25115464252, 25046312423, 24976377123, 24905653455, 24834136282, 24761820205, 24688699613, 24614768502,
  24540020537, 24464449025, 24388046878, 24310806572, 24232720103, 24153778933, 24073973950, 23993295318, 23911732428, 23829273772,
  23745906790, 23661617678, 23576391108, 23490209879, 23403054403, 23314901380, 23226358816, 23137486550, 23048311827, 22958740227,
  22868769947, 22778394898, 22687617506, 22596435911, 22504848232, 22412852570, 22320442616, 22227620822, 22134385228, 22040733851,
  21946664690, 21852171200, 21757246750, 21661898384, 21566133228, 21469930670, 21373283852, 21276209322, 21178700187, 21080758987,
  20982407412, 20883609686, 20784358665, 20684656840, 20584511640, 20483910859, 20382852067, 20281332795, 20179350566, 20076902861,
  19973992233, 19870616134, 19766766810, 19662441605, 19557643107, 19452368627, 19346626086, 19240402101, 19133677686, 19026460779,
  18918748497, 18810631532, 18701935581, 18592740927, 18483044556, 18372843411, 18262134395, 18150914366, 18039180139, 17926928485,
  17814150225, 17700847943, 17587018268, 17472657779, 17357763006, 17242330425, 17126350271, 17009825112, 16892751263, 16775124995,
  16656942496, 16538193439, 16418880380, 16298999350, 16178546290, 16057517087, 15935907561, 15813713465, 15690930478, 15567547280,
  15443566340, 15318983115, 15193792981, 15067991233, 14941573085, 14814621437, 14687204662, 14559141415, 14430441303, 14301084042,
  14171064125, 14040391333, 13909044572, 13777018042, 13644400853, 13511091806, 13377084713, 13242373291, 13106951095, 12970811562,
  12833948006, 12696370718, 12558055526, 12418995301, 12279182718, 12138628323, 11997306426, 11855209228, 11712347428, 11568694078,
  11424298361, 11279113406, 11133110948, 10986281969, 10838617180, 10690107073, 10540762745, 10390553271, 10239468357, 10087497449,
  9934629651, 9780876260, 9626203246, 9470598737, 9314050528, 9156580343, 8998159013, 8838721137, 8678307243, 8516890837,
  8354434784, 8190964919, 8026421059, 7860838603, 7694143129, 7526355811, 7357447828, 7187398327, 7016191366, 6843802637,
  6670206627, 6495384400, 6319312281, 6141965727, 5963320968, 5783345643, 5602035663, 5419335640, 5235213684, 5049636171,
  4862567295, 4673968784, 4483800773, 4292019614, 4098579779, 3903431816, 3706534153, 3507814787, 3307211760, 3104657865,
  2900079376, 2693395368, 2484517138, 2273345801, 2059775405, 1843674379, 1624901160, 1403292878, 1178658925, 950775347,
  719368336, 484102531, 244550304, 0]

private def c170_out : List Nat :=
[0, 173534300, 346467407, 518799319, 690530033, 861659547, 1032187859, 1202114966, 1371440866, 1540165555,
  1708289031, 1875811291, 2042732331, 2209052147, 2374770735, 2539888090, 2704404207, 2868319079, 3031632700, 3194345063,
  3356456159, 3517965980, 3678874515, 3839181754, 3998887685, 4157992295, 4316495569, 4474397492, 4631698047, 4788397216,
  4944494978, 5099991313, 5254886197, 5409179605, 5562871511, 5715961886, 5868450698, 6020337915, 6171623502, 6322307421,
  6472389632, 6621870092, 6770748755, 6919025573, 7066700495, 7213773466, 7360244428, 7506113320, 7651380077, 7796044631,
  7940106909, 8083566834, 8226424325, 8368679297, 8510331660, 8651381318, 8791828171, 8931672113, 9070913032, 9209550811,
  9347585325, 9485016443, 9621844027, 9758067932, 9893688003, 10028704078, 10163115985, 10296923561, 10430126653, 10562725119,
  10694718829, 10826107662, 10956891505, 11087070254, 11216643813, 11345612094, 11473975017, 11601732510, 11728884507, 11855430951,
  11981371793, 12106706989, 12231436503, 12355560306, 12479078376, 12601990695, 12724297255, 12845998052, 12967093088, 13087582371,
  13207465914, 13326743738, 13445415869, 13563482339, 13680943184, 13797798446, 13914048171, 14029692410, 14144731219, 14259164658,
  14372992791, 14486215687, 14598833418, 14710846061, 14822253695, 14933056404, 15043254276, 15152847401, 15261835873, 15370219790,
  15477999252, 15585174361, 15691745223, 15797711949, 15903074649, 16007833435, 16111988423, 16215539730, 16318487475, 16420831779,
  16522572764, 16623710554, 16724245275, 16824177053, 16923506015, 17022232290, 17120356008, 17217877299, 17314796293, 17411113122,
  17506827917, 17601940809, 17696451930, 17790361411, 17883669383, 17976375977, 18068481323, 18159985550, 18250888787, 18341191162,
  18430892801, 18519993829, 18608494371, 18696394548, 18783694481, 18870394289, 18956494089, 19041993998, 19126894138, 19211194626,
  19294895578, 19377997106, 19460499318, 19542402320, 19623706213, 19704411095, 19784517063, 19864024208, 19942932619, 20021242379,
  20098953566, 20176066254, 20252580510, 20328496398, 20403813976, 20478533295, 20552654402, 20626177337, 20699102134, 20771428821,
  20843157420, 20914287945, 20984820405, 21054754803, 21124091135, 21192829387, 21260969539, 21328511562, 21395455418, 21461801062,
  21527548439, 21592697485, 21657248126, 21721200280, 21784553853, 21847308742, 21909464833, 21971022002, 22031980115, 22092339024,
  22152098570, 22211258582, 22269818876, 22327779256, 22385139511, 22441899418, 22498058739, 22553617222, 22608574599, 22662930586,
  22716684885, 22769837181, 22822387141, 22874334414, 22925678631, 22976419405, 23026556329, 23076088975, 23125016896, 23173339622,
  23221056660, 23268167494, 23314671584, 23360568364, 23405857240, 23450537592, 23494608770, 23538070094, 23580920852, 23623160299,
  23664787655, 23705802102, 23746202783, 23785988800, 23825159210, 23863713023, 23901649200, 23938966647, 23975664212, 24011740681,
  24047194769, 24082025116, 24116230279, 24149808718, 24182758785, 24215078701, 24246769892, 24277833764, 24308272068, 24338086705,
  24367279009, 24395850295, 24423801836, 24451134910, 24477850778, 24503950681, 24529435843, 24554307443, 24578566668, 24602214686,
  24625252646, 24647681679, 24669502872, 24690717264, 24711325932, 24731329987, 24750730412, 24769528145, 24787724216, 24805319607,
  24822315309, 24838712437, 24854511887, 24869714508, 24884321159, 24898332738, 24911750066, 24924573944, 24936805154, 24948444459,
  24959492602, 24969950338, 24979818402, 24989097479, 24997788235, 25005891346, 25013407469, 25020337303, 25026681465, 25032440456,
  25037614822, 25042205088, 25046212309, 25049636509, 25052478184, 25054737809, 25056415839, 25057512708, 25058028828, 25057964590,
  25057320365, 25056096467, 25054293223, 25051910939, 25048949898, 25045410363, 25041292572, 25036596706, 25031322959, 25025471503,
  25019042487, 25012036037, 25004452216, 24996291103, 24987552753, 24978237196, 24968344439, 24957874463, 24946827225, 24935202657,
  24923000624, 24910221007, 24896863661, 24882928413, 24868415066, 24853323394, 24837653661, 24821406531, 24804581598, 24787178515,
  24769196817, 24750636009, 24731495658, 24711775208, 24691474073, 24670592194, 24649128917, 24627083557, 24604455394, 24581243675,
  24557447614, 24533066389, 24508099243, 24482545283, 24456403578, 24429673159, 24402353126, 24374442433, 24345939993, 24316844790,
  24287155655, 24256871714, 24225991823, 24194514679, 24162438934, 24129763192, 24096486010, 24062606019, 24028121676, 23993031386,
  23957333502, 23921026322, 23884108221, 23846577382, 23808431931, 23769669932, 23730289589, 23690288943, 23649665664, 23608417673,
  23566542748, 23524038461, 23480902551, 23437132415, 23392725675, 23347679528, 23301991313, 23255658215, 23208677312, 23161045606,
  23112759974, 23063817161, 23014213820, 22963946484, 22913011562, 22861405344, 22809123952, 22756163508, 22702519828, 22648188568,
  22593165210, 22537445052, 22481023196, 22423894536, 22366053742, 22307495245, 22248213219, 22188201629, 22127454049, 22065963729,
  22003723562, 21940726050, 21876963262, 21812426792, 21747107703, 21680996486, 21614082915, 21546355991, 21477803821, 21408413462,
  21338170729, 21267059909, 21195063410, 21122161228, 21048329290, 20974109551, 20899500271, 20824561289, 20749319851, 20673681536,
  20597644541, 20521202777, 20444358669, 20367110358, 20289455964, 20211393586, 20132916917, 20054028408, 19974726098, 19895008006,
  19814872130, 19734311924, 19653320759, 19571905677, 19490073805, 19407804532, 19325090999, 19241949753, 19158373903, 19074365988,
  18989947698, 18905083256, 18819765519, 18733996979, 18647785063, 18561117566, 18473992059, 18386406072, 18298357128, 18209842707,
  18120865364, 18031422549, 17941506510, 17851114590, 17760249376, 17668908181, 17577098924, 17484808224, 17392017093, 17298733471,
  17204954473, 17110770793, 17016008127, 16920746758, 16824983672, 16728715812, 16631940080, 16534653335, 16436852393, 16338534023,
  16239689048, 16140320051, 16040423661, 15939996457, 15839034969, 15737535673, 15635488804, 15532896930, 15429756366, 15326063383,
  15221814168, 15116998396, 15011618622, 14905670877, 14799151102, 14692055184, 14584378943, 14476118131, 14367268428, 14257818515,
  14147770860, 14037120920, 13925864071, 13813995608, 13701510744, 13588492381, 13475008890, 13360878928, 13246112101, 13130688125,
  13014601493, 12897861986, 12780448510, 12662355265, 12543671361, 12424295598, 12304221789, 12183443651, 12061954739, 11939748490,
  11816818219, 11693174215, 11568792308, 11443665368, 11317786070, 11191164959, 11063776347, 10935612434, 10806683919, 10676963854,
  10546501421, 10415249751, 10283180577, 10150284883, 10016553379, 9881976556, 9746565512, 9610289323, 9473137694, 9335100070,
  9196165557, 9056345451, 8915605722, 8773934498, 8631319574, 8487782673, 8343294628, 8197790037, 8051309428, 7903826307,
  7755303538, 7605766958, 7455156383, 7303507212, 7150745023, 6996890990, 6841916292, 6685800076, 6528526400, 6370070956,
  6210408230, 6049519288, 5887380454, 5723967185, 5559255710, 5393213670, 5225836975, 5057070237, 4886881566, 4715237338,
  4542101747, 4367436521, 4191201795, 4013353921, 3833847370, 3652632692, 3469668314, 3284882232, 3098212490, 2909591880,
  2718946676, 2526195952, 2331251007, 2134012955, 1934375844, 1732208102, 1527368168, 1319693171, 1108992503, 895042210,
  677568483, 456235962, 230617019, 0]

private def c171_out : List Nat :=
[0, 172350316, 344104035, 515261164, 685821710, 855785680, 1025153081, 1193923919, 1362098199, 1529675928,
  1696657110, 1863041750, 2028829852, 2194021419, 2358616455, 2522614961, 2686016938, 2848822387, 3011031308, 3172643699,
  3333659558, 3494078881, 3653901664, 3813127900, 3971757583, 4129790704, 4287227253, 4444067218, 4600310586, 4755957342,
  4911007470, 5065460951, 5219317764, 5372577887, 5525241295, 5677307961, 5828777856, 5979650948, 6129927202, 6279606581,
  6428689045, 6577174552, 6725063055, 6872354506, 7019048851, 7165146035, 7310645997, 7455548675, 7599854000, 7743561901,
  7886672302, 8029185122, 8171100275, 8312417671, 8453137215, 8593258804, 8732782332, 8871707686, 9010034745, 9147763384,
  9284893468, 9421424856, 9557357399, 9692690938, 9827425306, 9961560344, 10095095902, 10228031842, 10360368037, 10492104369,
  10623240728, 10753777011, 10883713124, 11013048981, 11141784503, 11269919619, 11397454265, 11524388384, 11650721926, 11776454848,
  11901587114, 12026118694, 12150049565, 12273379710, 12396109117, 12518237782, 12639765705, 12760692893, 12881019357, 13000745115,
  13119870190, 13238394612, 13356318414, 13473641634, 13590364315, 13706486506, 13822008258, 13936929627, 14051250673, 14164971461,
  14278092058, 14390612537, 14502532973, 14613853444, 14724574033, 14834694825, 14944215909, 15053137377, 15161459324, 15269181846,
  15376305042, 15482829017, 15588753876, 15694079725, 15798806672, 15902934828, 16006464305, 16109395217, 16211727680, 16313461810,
  16414597726, 16515135547, 16615075393, 16714417385, 16813161646, 16911308297, 17008857462, 17105809264, 17202163826, 17297921272,
  17393081725, 17487645308, 17581612144, 17674982355, 17767756063, 17859933389, 17951514453, 18042499374, 18132888270, 18222681258,
  18311878453, 18400479968, 18488485915, 18575896404, 18662711543, 18748931440, 18834556208, 18919585955, 19004020788, 19087860809,
  19171106118, 19253756811, 19335812980, 19417274714, 19498142100, 19578415221, 19658094156, 19737178979, 19815669758, 19893566558,
  19970869437, 20047578450, 20123693645, 20199215065, 20274142746, 20348476720, 20422217012, 20495363640, 20567916617, 20639875949,
  20711241635, 20782013670, 20852192040, 20921776723, 20990767689, 21059164900, 21126968310, 21194177865, 21260793502, 21326815148,
  21392242720, 21457076127, 21521315268, 21584960031, 21648010294, 21710465925, 21772326781, 21833592707, 21894263536, 21954339089,
  22013819174, 22072703587, 22130992111, 22188684515, 22245780553, 22302279966, 22358182480, 22413487805, 22468195635, 22522305648,
  22575817505, 22628730849, 22681045305, 22732760480, 22783875961, 22834391315, 22884306089, 22933619808, 22982331975, 23030442069,
  23077949545, 23124853832, 23171154334, 23216850426, 23261941455, 23306426738, 23350305561, 23393577175, 23436240799, 23478295612,
  23519740757, 23560575334, 23600798400, 23640408966, 23679405993, 23717788388, 23755555000, 23792704617, 23829235958, 23865147668,
  23900438306, 23935106340, 23969150128, 24002567900, 24035361058, 24067530987, 24099079054, 24130006968, 24160316586, 24190009203,
  24219086096, 24247548499, 24275397652, 24302634778, 24329261081, 24355277747, 24380685919, 24405486747, 24429681362, 24453270878,
  24476256391, 24498638951, 24520419564, 24541599271, 24562179149, 24582160148, 24601543172, 24620329216, 24638519231, 24656114175,
  24673115128, 24689522954, 24705338472, 24720562509, 24735195931, 24749239528, 24762694070, 24775560310, 24787838980, 24799530795,
  24810636479, 24821156738, 24831092228, 24840443586, 24849211460, 24857396478, 24864999312, 24872020551, 24878460670, 24884320187,
  24889599600, 24894299936, 24898421194, 24901963845, 24904928339, 24907315104, 24909124549, 24910357062, 24911013010, 24911092739,
  24910596538, 24909524712, 24907877542, 24905655289, 24902858191, 24899486465, 24895540269, 24891019776, 24885925135, 24880256473,
  24874013894, 24867197442, 24859807174, 24851843124, 24843305303, 24834193696, 24824508266, 24814248949, 24803415658, 24792008239,
  24780026555, 24767470441, 24754339708, 24740634139, 24726353491, 24711498007, 24696068329, 24680064034, 24663484758, 24646330021,
  24628599312, 24610292182, 24591408061, 24571946347, 24551906964, 24531289244, 24510092488, 24488315962, 24465958901, 24443020504,
  24419499937, 24395396431, 24370709079, 24345436939, 24319579031, 24293134442, 24266102115, 24238480953, 24210269928, 24181467860,
  24152073865, 24122086789, 24091505319, 24060328098, 24028553722, 23996180740, 23963207774, 23929633274, 23895455637, 23860673210,
  23825284284, 23789287227, 23752680218, 23715461376, 23677628760, 23639180568, 23600114838, 23560429236, 23520121680, 23479189944,
  23437631598, 23395444378, 23352625681, 23309173127, 23265083913, 23220355377, 23174984704, 23128968974, 23082305191, 23034990233,
  22987020849, 22938393694, 22889105306, 22839152099, 22788530368, 22737236243, 22685265850, 22632615015, 22579279402, 22525254504,
  22470535630, 22415117893, 22358996202, 22302165239, 22244619453, 22186353035, 22127359967, 22067633845, 22007167940, 21945955170,
  21883988063, 21821258718, 21757758760, 21693479285, 21628410823, 21562543189, 21495865429, 21428365701, 21360031119, 21290847561,
  21220799386, 21149869085, 21078036750, 21005278428, 20932134036, 20858601843, 20784680109, 20710428673, 20635874781, 20560924012,
  20485574563, 20409820345, 20333663783, 20257103018, 20180136170, 20102761338, 20024972215, 19946771252, 19868156488, 19789125942,
  19709677612, 19629804952, 19549501333, 19468773797, 19387629471, 19306047744, 19224021757, 19141568057, 19058679753, 18975359384,
  18891628639, 18807451743, 18722821552, 18637740558, 18552216188, 18466236237, 18379798275, 18292899834, 18205538436, 18117711561,
  18029421764, 17940666495, 17851438001, 17761733626, 17671555958, 17580902309, 17489780598, 17398177444, 17306073859, 17213477783,
  17120386331, 17026890197, 16932815077, 16838241254, 16743165713, 16647585399, 16551497213, 16454898014, 16357784617, 16260153793,
  16161996363, 16063314912, 15964106068, 15864366410, 15764092468, 15663280718, 15561921394, 15460017066, 15357564048, 15254558611,
  15150996942, 15046868716, 14942176488, 14836916289, 14731084060, 14624675688, 14517686993, 14410113727, 14301951570, 14193189203,
  14083829094, 13973866700, 13863297397, 13752116480, 13640319162, 13527988344, 13415192399, 13301749983, 13187670702, 13072934271,
  12957535185, 12841483224, 12724757294, 12607351594, 12489355236, 12370667019, 12251280756, 12131190164, 12010388798, 11888870095,
  11766627370, 11643670912, 11519976551, 11395537157, 11270345405, 11144411840, 11017710774, 10890234407, 10761993438, 10632960919,
  10503186032, 10372621908, 10241240280, 10109032132, 9975988174, 9842098897, 9707375399, 9571786756, 9435322673, 9297972595,
  9159725628, 9020593068, 8880540885, 8739557207, 8597629828, 8454780473, 8310979974, 8166162928, 8020369864, 7873574289,
  7725739066, 7576890032, 7426967003, 7276005378, 7123930735, 6970764248, 6816477096, 6661048426, 6504462296, 6346694398,
  6187719218, 6027517822, 5866066534, 5703340811, 5539316882, 5373962388, 5207273238, 5039194046, 4869692921, 4698736239,
  4526288194, 4352310514, 4176763333, 3999603004, 3820783999, 3640256867, 3457980035, 3273881499, 3087899303, 2899966239,
  2710008581, 2517945403, 2323688004, 2127137497, 1928187932, 1726707736, 1522555347, 1315567896, 1105554773, 892292026,
  675505845, 454860870, 229929473, 0]

private def c172_m0 : List Nat :=
[0, 170744855, 340898636, 510461367, 679433069, 847813764, 1015603474, 1182802220, 1349410021, 1515426897,
  1680852866, 1845687946, 2009932153, 2173585504, 2336648013, 2499119693, 2661000557, 2822290617, 2982989882, 3143098361,
  3302616061, 3461542987, 3619879144, 3777624534, 3934779158, 4091343015, 4247316102, 4402698413, 4557489942, 4711690679,
  4865300613, 5018319730, 5170748013, 5322585444, 5473832001, 5624487659, 5774552392, 5924026168, 6072908955, 6221200715,
  6368901408, 6516010991, 6662529415, 6808456630, 6953792579, 7098537203, 7242690438, 7386252214, 7529222458, 7671601091,
  7813388029, 7954583183, 8095186457, 8235197749, 8374616951, 8513443949, 8651678620, 8789320835, 8926370455, 9062827335,
  9198691318, 9333962257, 9468640013, 9602724457, 9736215467, 9869112932, 10001416752, 10133126835, 10264243097, 10394765460,
  10524693854, 10654028217, 10782768493, 10910914633, 11038466596, 11165424346, 11291787855, 11417557100, 11542732065, 11667312740,
  11791299120, 11914691206, 12037489005, 12159692530, 12281301798, 12402316832, 12522737660, 12642564315, 12761796836, 12880435266,
  12998479653, 13115930048, 13232786509, 13349049096, 13464717873, 13579792908, 13694274273, 13808162043, 13921456297, 14034157118,
  14146264590, 14257778802, 14368699846, 14479027815, 14588762807, 14697904922, 14806454262, 14914410931, 15021775036, 15128546687,
  15234725996, 15340313075, 15445308038, 15549711001, 15653522081, 15756741397, 15859369068, 15961405216, 16062849963, 16163703431,
  16263965744, 16363637026, 16462717402, 16561206996, 16659105934, 16756414340, 16853132339, 16949260056, 17044797616, 17139745142,
  17234102758, 17327870586, 17421048749, 17513637367, 17605636559, 17697046445, 17787867141, 17878098763, 17967741425, 18056795238,
  18145260313, 18233136758, 18320424679, 18407124182, 18493235377, 18578758370, 18663693264, 18748040160, 18831799153, 18914970336,
  18997553798, 19079549623, 19160957896, 19241778695, 19322012095, 19401658165, 19480716970, 19559188569, 19637073017, 19714370363,
  19791080651, 19867203918, 19942740196, 20017689512, 20092051885, 20165827328, 20239015848, 20311617445, 20383632114, 20455059843,
  20525900612, 20596154393, 20665821151, 20734900842, 20803393414, 20871298807, 20938616950, 21005347765, 21071491164, 21137047048,
  21202015310, 21266395833, 21330188487, 21393393134, 21456009625, 21518037798, 21579477479, 21640328484, 21700590615, 21760263661,
  21819347398, 21877841589, 21935745982, 21993060311, 22049784296, 22105917641, 22161460034, 22216411147, 22270770634, 22324538133,
  22377713264, 22430295627, 22482284803, 22533680355, 22584481823, 22634688727, 22684300565, 22733316811, 22781736916, 22829560304,
  22876786373, 22923414495, 22969444013, 23014874239, 23059704456, 23103933912, 23147561821, 23190587362, 23233009673, 23274827853,
  23316040958, 23356647996, 23396647927, 23436039658, 23474822039, 23512993858, 23550553835, 23587500617, 23623832767, 23659548755,
  23694646945, 23729125572, 23762986004, 23796229590, 23828857662, 23860871534, 23892272859, 23923063441, 23953244523, 23982817330,
  24011783046, 24040142862, 24067897949, 24095049463, 24121598541, 24147546277, 24172893773, 24197642112, 24221792361, 24245345568,
  24268302737, 24290664828, 24312432835, 24333607790, 24354190598, 24374182118, 24393583302, 24412395055, 24430618292, 24448254048,
  24465303145, 24481766359, 24497644475, 24512938317, 24527648633, 24541776153, 24555321588, 24568285631, 24580668955, 24592472246,
  24603696169, 24614341342, 24624408362, 24633897840, 24642810365, 24651146571, 24658907010, 24666092119, 24672702380, 24678738255,
  24684200731, 24689089776, 24693405823, 24697149287, 24700320563, 24702920024, 24704948024, 24706404896, 24707290952, 24707606449,
  24707351658, 24706526828, 24705132187, 24703167941, 24700634276, 24697531318, 24693859209, 24689618068, 24684807991, 24679429052,
  24673481264, 24666964656, 24659879233, 24652224976, 24644001842, 24635209765, 24625848654, 24615918393, 24605418802, 24594349716,
  24582710944, 24570502270, 24557723451, 24544374219, 24530454788, 24515965768, 24500906713, 24485277235, 24469076829, 24452304961,
  24434961159, 24417044829, 24398555348, 24379492614, 24359855937, 24339644596, 24318857837, 24297494873, 24275554883, 24253037013,
  24229940473, 24206264337, 24182007643, 24157169393, 24131748655, 24105744353, 24079155372, 24051980667, 24024219040, 23995869588,
  23966931140, 23937402367, 23907281897, 23876568310, 23845260139, 23813355991, 23780854302, 23747753456, 23714051785, 23679747567,
  23644839158, 23609324723, 23573202370, 23536470147, 23499126239, 23461168672, 23422595105, 23383403444, 23343591454, 23303156697,
  23262096900, 23220409452, 23178091964, 23135141629, 23091555777, 23047331588, 23002466137, 22956956422, 22910799319, 22863991572,
  22816529835, 22768410643, 22719630409, 22670185429, 22620071832, 22569285745, 22517822997, 22465679255, 22412850015, 22359330592,
  22305116106, 22250201472, 22194581383, 22138250296, 22081202414, 22023431732, 21964931861, 21905696089, 21845717353, 21784988200,
  21723500753, 21661246663, 21598217055, 21534402490, 21469792818, 21404377127, 21338143619, 21271079459, 21203170582, 21134401415,
  21064754524, 20994210091, 20922744277, 20850894098, 20778657849, 20706033799, 20633020208, 20559676915, 20486031166, 20411988540,
  20337547234, 20262701159, 20187452740, 20111800118, 20035741413, 19959274724, 19882393744, 19805100924, 19727394303, 19649271900,
  19570731713, 19491767196, 19412371720, 19332552327, 19252316144, 19171642560, 19090524716, 19008979159, 18926998998, 18844586772,
  18761764171, 18678495418, 18594773370, 18510600519, 18425984292, 18340912484, 18255382666, 18169392368, 18082939113, 17996020381,
  17908638727, 17820791601, 17732471251, 17643675020, 17554405495, 17464659989, 17374446421, 17283751410, 17192555968, 17100868035,
  17008684726, 16916096735, 16822929758, 16729264078, 16635096681, 16540424510, 16445244467, 16349553411, 16253348158, 16156625477,
  16059376191, 15961602883, 15863302182, 15764470667, 15665104868, 15565201261, 15464750081, 15363753896, 15262209021, 15160111727,
  15057458201, 14954238118, 14850454033, 14746101977, 14641177891, 14535677662, 14429597110, 14322931987, 14215677973, 14107823749,
  13999371783, 13890317532, 13780656372, 13670383598, 13559494423, 13448071749, 13336183947, 13223649674, 13110478536, 12996650249,
  12882159306, 12767015488, 12651197701, 12534700145, 12417611930, 12299831856, 12181353736, 12062171287, 11942278064, 11821667504,
  11700332922, 11578284607, 11455498389, 11331967138, 11207683529, 11082658107, 10956865184, 10830296960, 10702964134, 10574839758,
  10445973014, 10316317033, 10185843548, 10054543543, 9922407728, 9789426594, 9655611239, 9520930739, 9385374799, 9248932864,
  9111594040, 8973369623, 8834225583, 8694150048, 8553130813, 8411189601, 8268297245, 8124388343, 7979503423, 7833615991,
  7686688911, 7538748020, 7389733134, 7239679652, 7088513152, 6936254808, 6782875799, 6628355272, 6472677285, 6315817530,
  6157750493, 5998457240, 5837914095, 5676096515, 5512980729, 5348534378, 5182753372, 5015582323, 4846989341, 4676940802,
  4505400900, 4332331363, 4157692326, 3981440141, 3803529279, 3623910290, 3442541601, 3259351208, 3074277155, 2887252234,
  2698202719, 2507047684, 2313698428, 2118056065, 1920014643, 1719442590, 1516198345, 1310119037, 1101014058, 888659454,
  672781416, 453044584, 229021330, 0]

private def c172_out : List Nat :=
[0, 170741758, 340892453, 510452108, 679420746, 847798389, 1015585058, 1182780774, 1349385557, 1515399426,
  1680822400, 1845654497, 2009895733, 2173546124, 2336605685, 2499074430, 2660952371, 2822239519, 2982935884, 3143041475,
  3302556300, 3461480364, 3619813671, 3777556223, 3934708021, 4091269065, 4247239351, 4402618874, 4557407627, 4711605601,
  4865212785, 5018229164, 5170654723, 5322489442, 5473733300, 5624386272, 5774448331, 5923919447, 6072799587, 6221088713,
  6368786785, 6515893760, 6662409590, 6808334223, 6953667604, 7098409673, 7242560366, 7386119614, 7529087344, 7671463476,
  7813247927, 7954440607, 8095041420, 8235050265, 8374467034, 8513291612, 8651523877, 8789163699, 8926210941, 9062665456,
  9198527088, 9333795690, 9468471123, 9602553258, 9736041973, 9868937157, 10001238710, 10132946540, 10264060562, 10394580699,
  10524506882, 10653839048, 10782577141, 10910721113, 11038270921, 11165226531, 11291587914, 11417355047, 11542527914, 11667106505,
  11791090816, 11914480847, 12037276606, 12159478105, 12281085362, 12402098399, 12522517244, 12642341931, 12761572498, 12880208988,
  12998251450, 13115699935, 13232554499, 13348815204, 13464482113, 13579555295, 13694034821, 13807920767, 13921213212, 14033912238,
  14146017930, 14257530376, 14368449668, 14478775900, 14588509170, 14697649577, 14806197224, 14914152214, 15021514654, 15128284655,
  15234462328, 15340047786, 15445041142, 15549442513, 15653252015, 15756469768, 15859095891, 15961130505, 16062573732, 16163425695,
  16263686518, 16363356324, 16462435238, 16560923385, 16658820890, 16756127878, 16852844473, 16948970801, 17044506986, 17139453152,
  17233809422, 17327575919, 17420752764, 17513340078, 17605337982, 17696746593, 17787566029, 17877796405, 17967437835, 18056490431,
  18144954303, 18232829559, 18320116306, 18406814649, 18492924698, 18578446559, 18663380336, 18747726128, 18831484032, 18914654140,
  18997236541, 19079231319, 19160638559, 19241458339, 19321690734, 19401335813, 19480393641, 19558864278, 19636747777, 19714044188,
  19790753555, 19866875915, 19942411300, 20017359736, 20091721243, 20165495834, 20238683516, 20311284289, 20383298148, 20454725081,
  20525565067, 20595818080, 20665484083, 20734563033, 20803054878, 20870959557, 20938277000, 21005007128, 21071149853, 21136705078,
  21201672694, 21266052584, 21329844619, 21393048660, 21455664559, 21517692153, 21579131269, 21639981722, 21700243314, 21759915834,
  21818999058, 21877492750, 21935396657, 21992710514, 22049434040, 22105566939, 22161108899, 22216059592, 22270418672, 22324185778,
  22377360528, 22429942523, 22481931345, 22533326555, 22584127694, 22634334282, 22683945817, 22732961773, 22781381600, 22829204723,
  22876430540, 22923058423, 22969087714, 23014517726, 23059347741, 23103577008, 23147204741, 23190230118, 23232652278, 23274470320,
  23315683299, 23356290223, 23396290053, 23435681695, 23474464000, 23512635755, 23550195681, 23587142423, 23623474545, 23659190518,
  23694288705, 23728767341, 23762627794, 23795871413, 23828499530, 23860513459, 23891914853, 23922705515, 23952886689, 23982459600,
  24011425432, 24039785374, 24067540600, 24094692264, 24121241503, 24147189411, 24172537090, 24197285623, 24221436077, 24244989500,
  24267946896, 24290309224, 24312077480, 24333252694, 24353835772, 24373827573, 24393229048, 24412041102, 24430264650, 24447900728,
  24464950158, 24481413714, 24497292183, 24512586388, 24527297077, 24541424980, 24554970808, 24567935253, 24580318989, 24592122701,
  24603347056, 24613992670, 24624060141, 24633550079, 24642463074, 24650799759, 24658560686, 24665746293, 24672357061, 24678393453,
  24683856454, 24688746033, 24693062624, 24696806641, 24699978478, 24702578509, 24704607088, 24706064548, 24706951200, 24707267302,
  24707013124, 24706188916, 24704794905, 24702831298, 24700298280, 24697195978, 24693524533, 24689284064, 24684474667, 24679096417,
  24673149326, 24666633423, 24659548713, 24651895177, 24643672772, 24634881432, 24625521066, 24615591558, 24605092728, 24594024410,
  24582386414, 24570178523, 24557400495, 24544052061, 24530133436, 24515645230, 24500586996, 24484958346, 24468758775, 24451987750,
  24434644798, 24416729325, 24398240708, 24379178845, 24359543046, 24339332590, 24318546723, 24297184658, 24275245574, 24252728617,
  24229632997, 24205957788, 24181702028, 24156864718, 24131444926, 24105441577, 24078853556, 24051679817, 24023919163, 23995570691,
  23966633229, 23937105449, 23906985977, 23876273394, 23844966234, 23813063104, 23780562439, 23747462623, 23713761988, 23679458813,
  23644551452, 23609038071, 23572916778, 23536185621, 23498842785, 23460886296, 23422313812, 23383123240, 23343312345, 23302878689,
  23261819999, 23220133664, 23177817295, 23134868084, 23091283362, 23047060309, 23002195999, 22956687431, 22910531479, 22863724889,
  22816264314, 22768146290, 22719367230, 22669923429, 22619811016, 22569026118, 22517564564, 22465422021, 22412593985, 22359075772,
  22304862500, 22249949086, 22194330222, 22138000365, 22080953718, 22023184276, 21964685650, 21905451128, 21845473646, 21784745753,
  21723259570, 21661006748, 21597978413, 21534165126, 21469556737, 21404142333, 21337910118, 21270847255, 21202939680, 21134171819,
  21064526239, 20993983122, 20922518627, 20850669767, 20778434838, 20705812108, 20632799837, 20559457864, 20485813435, 20411772128,
  20337332141, 20262487386, 20187240287, 20111588985, 20035531599, 19959066230, 19882186570, 19804895069, 19727189768, 19649068684,
  19570529816, 19491566619, 19412172463, 19332354390, 19252119527, 19171447263, 19090330739, 19008786502, 18926807661, 18844396754,
  18761575472, 18678308039, 18594587311, 18510415780, 18425800873, 18340730385, 18255201886, 18169212908, 18082760973, 17995843561,
  17908463226, 17820617420, 17732298389, 17643503477, 17554235272, 17464491085, 17374278837, 17283585145, 17192391023, 17100704409,
  17008522420, 16915935748, 16822770090, 16729105730, 16634939652, 16540268801, 16445090078, 16349400342, 16253196408, 16156475047,
  16059227080, 15961455092, 15863155711, 15764325516, 15664961036, 15565058749, 15464608888, 15363614022, 15262070467, 15159974492,
  15057322286, 14954103522, 14850320756, 14745970020, 14641047253, 14535548343, 14429469111, 14322805308, 14215552614, 14107699710,
  13999249064, 13890196133, 13780536293, 13670264839, 13559376984, 13447955629, 13336069147, 13223536193, 13110366375, 12996539407,
  12882049783, 12766907284, 12651090816, 12534594579, 12417507683, 12299728929, 12181252129, 12062071000, 11942179097, 11821569857,
  11700236594, 11578189599, 11455404701, 11331874769, 11207592479, 11082568377, 10956776774, 10830209870, 10702878364, 10574755307,
  10445889883, 10316235222, 10185763057, 10054464371, 9922329875, 9789350061, 9655536026, 9520856846, 9385302226, 9248861611,
  9111524106, 8973301008, 8834158288, 8694084073, 8553066157, 8411126265, 8268235228, 8124327645, 7979444044, 7833557932,
  7686632172, 7538692601, 7389679035, 7239626872, 7088461692, 6936204667, 6782826978, 6628307770, 6472631102, 6315772666,
  6157706949, 5998415015, 5837873189, 5676056929, 5512942463, 5348497431, 5182717744, 5015548014, 4846956352, 4676909132,
  4505370550, 4332302332, 4157664614, 3981413748, 3803504206, 3623886537, 3442519168, 3259330095, 3074257362, 2887233761,
  2698185566, 2507031851, 2313683915, 2118042871, 1920002768, 1719432035, 1516189109, 1310111120, 1101007460, 888654175,
  672777457, 453041945, 229020011, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 573 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 443 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99705906 100478820 1000000 tailC_130_1024 443 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 297013592416 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    297013592416 * 772914 ^ 100 ≤ 2 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 573, (runPrimalTours 573 130 1024 100 (gsInitList180 573)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 573) (b := 130) (epsP := 1024) (s_sub_b := 443) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99705906) (bp := 100478820) (p := 772914) (q := 1000000)
    (D := 1000000000) (A := 297013592416) (B := 2) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 573 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 404) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 573 170 44000 7 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 403) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 573 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 402) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 573 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 401) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 573 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 401) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 573 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 573 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 573 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 573 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 573 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 573 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 573 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 573 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 170741660 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 573 W14_D_FIN W14_EPS_172 (runCone 573 w14OuterCone c172_out) = 170741660 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 170741660 D24 (1621462 * 1621462) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 573 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 573 573 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 573 573 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 573, (gsSchedUQ24_180 573 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 573 w14OuterStages = (runPrimalTours 573 172 W14_EPS_172 21 (runPrimalTours 573 171 W14_EPS_172 2 (runPrimalTours 573 170 W14_EPS_172 7 (runPrimalTours 573 169 W14_EPS_172 1 (runPrimalTours 573 130 W14_EPS_PRE 100 (gsInitList180 573)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 573 w14OuterStages = (runPrimalTours 573 172 44000 21 (runPrimalTours 573 171 44000 2 (runPrimalTours 573 170 44000 7 (runPrimalTours 573 169 44000 1 (runPrimalTours 573 130 1024 100 (gsInitList180 573)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 573, (runPrimalTours 573 169 44000 1 (runPrimalTours 573 130 1024 100 (gsInitList180 573))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 573, (runPrimalTours 573 170 44000 7 (runPrimalTours 573 169 44000 1 (runPrimalTours 573 130 1024 100 (gsInitList180 573)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr
  have h3 : ∀ r ≤ 573, (runPrimalTours 573 171 44000 2 (runPrimalTours 573 170 44000 7 (runPrimalTours 573 169 44000 1 (runPrimalTours 573 130 1024 100 (gsInitList180 573))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 573 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 573) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 573) (le_refl 573)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 573) (le_refl 573)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 170741660 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 573 W14_D_FIN W14_EPS_172
            (runCone 573 w14OuterCone (gsSchedUQ24_180 573 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 573 W14_D_FIN W14_EPS_172 (runCone 573 w14OuterCone c172_out) := hmono_n
      _ = 170741660 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((170741660 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1621462 * 1621462 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
