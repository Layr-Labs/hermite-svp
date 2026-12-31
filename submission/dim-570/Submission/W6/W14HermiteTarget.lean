import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 570` Hermite Multiplier (`gamma = 1579603 / 10000 = 157.960300`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x2 -> 170x5 -> 171x3 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `169864065` (`gamma_exact = 157.960283 <= 157.960300`).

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
def W14_GAMMA_NUM : Nat := 1579603
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 5 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1437230272, 2869408768, 4296535488, 5718610432, 7135633600, 8547604992, 9954524608, 11356392448, 12753208512,
  14144972800, 15531685312, 16913346048, 18289955008, 19661512192, 21028017600, 22389471232, 23745873088, 25097223168, 26443521472,
  27784768000, 29120962752, 30452105728, 31778196928, 33099236352, 34415224000, 35726159872, 37032043968, 38332876288, 39628656832,
  40919385600, 42205062592, 43485687808, 44761261248, 46031782912, 47297252800, 48557670912, 49813037248, 51063351808, 52308614592,
  53548825600, 54783984832, 56014092288, 57239147968, 58459151872, 59674104000, 60884004352, 62088852928, 63288649728, 64483394752,
  65673088000, 66857729472, 68037319168, 69211857088, 70381343232, 71545777600, 72705160192, 73859491008, 75008770048, 76152997312,
  77292172800, 78426296512, 79555368448, 80679388608, 81798356992, 82912273600, 84021138432, 85124951488, 86223712768, 87317422272,
  88406080000, 89489685952, 90568240128, 91641742528, 92710193152, 93773592000, 94831939072, 95885234368, 96933477888, 97976669632,
  99014809600, 100047897792, 101075934208, 102098918848, 103116851712, 104129732800, 105137562112, 106140339648, 107138065408, 108130739392,
  109118361600, 110100932032, 111078450688, 112050917568, 113018332672, 113980696000, 114938007552, 115890267328, 116837475328, 117779631552,
  118716736000, 119648788672, 120575789568, 121497738688, 122414636032, 123326481600, 124233275392, 125135017408, 126031707648, 126923346112,
  127809932800, 128691467712, 129567950848, 130439382208, 131305761792, 132167089600, 133023365632, 133874589888, 134720762368, 135561883072,
  136397952000, 137228969152, 138054934528, 138875848128, 139691709952, 140502520000, 141308278272, 142108984768, 142904639488, 143695242432,
  144480793600, 145261292992, 146036740608, 146807136448, 147572480512, 148332772800, 149088013312, 149838202048, 150583339008, 151323424192,
  152058457600, 152788439232, 153513369088, 154233247168, 154948073472, 155657848000, 156362570752, 157062241728, 157756860928, 158446428352,
  159130944000, 159810407872, 160484819968, 161154180288, 161818488832, 162477745600, 163131950592, 163781103808, 164425205248, 165064254912,
  165698252800, 166327198912, 166951093248, 167569935808, 168183726592, 168792465600, 169396152832, 169994788288, 170588371968, 171176903872,
  171760384000, 172338812352, 172912188928, 173480513728, 174043786752, 174602008000, 175155177472, 175703295168, 176246361088, 176784375232,
  177317337600, 177845248192, 178368107008, 178885914048, 179398669312, 179906372800, 180409024512, 180906624448, 181399172608, 181886668992,
  182369113600, 182846506432, 183318847488, 183786136768, 184248374272, 184705560000, 185157693952, 185604776128, 186046806528, 186483785152,
  186915712000, 187342587072, 187764410368, 188181181888, 188592901632, 188999569600, 189401185792, 189797750208, 190189262848, 190575723712,
  190957132800, 191333490112, 191704795648, 192071049408, 192432251392, 192788401600, 193139500032, 193485546688, 193826541568, 194162484672,
  194493376000, 194819215552, 195140003328, 195455739328, 195766423552, 196072056000, 196372636672, 196668165568, 196958642688, 197244068032,
  197524441600, 197799763392, 198070033408, 198335251648, 198595418112, 198850532800, 199100595712, 199345606848, 199585566208, 199820473792,
  200050329600, 200275133632, 200494885888, 200709586368, 200919235072, 201123832000, 201323377152, 201517870528, 201707312128, 201891701952,
  202071040000, 202245326272, 202414560768, 202578743488, 202737874432, 202891953600, 203040980992, 203184956608, 203323880448, 203457752512,
  203586572800, 203710341312, 203829058048, 203942723008, 204051336192, 204154897600, 204253407232, 204346865088, 204435271168, 204518625472,
  204596928000, 204670178752, 204738377728, 204801524928, 204859620352, 204912664000, 204960655872, 205003595968, 205041484288, 205074320832,
  205102105600, 205124838592, 205142519808, 205155149248, 205162726912, 205165252800, 205162726912, 205155149248, 205142519808, 205124838592,
  205102105600, 205074320832, 205041484288, 205003595968, 204960655872, 204912664000, 204859620352, 204801524928, 204738377728, 204670178752,
  204596928000, 204518625472, 204435271168, 204346865088, 204253407232, 204154897600, 204051336192, 203942723008, 203829058048, 203710341312,
  203586572800, 203457752512, 203323880448, 203184956608, 203040980992, 202891953600, 202737874432, 202578743488, 202414560768, 202245326272,
  202071040000, 201891701952, 201707312128, 201517870528, 201323377152, 201123832000, 200919235072, 200709586368, 200494885888, 200275133632,
  200050329600, 199820473792, 199585566208, 199345606848, 199100595712, 198850532800, 198595418112, 198335251648, 198070033408, 197799763392,
  197524441600, 197244068032, 196958642688, 196668165568, 196372636672, 196072056000, 195766423552, 195455739328, 195140003328, 194819215552,
  194493376000, 194162484672, 193826541568, 193485546688, 193139500032, 192788401600, 192432251392, 192071049408, 191704795648, 191333490112,
  190957132800, 190575723712, 190189262848, 189797750208, 189401185792, 188999569600, 188592901632, 188181181888, 187764410368, 187342587072,
  186915712000, 186483785152, 186046806528, 185604776128, 185157693952, 184705560000, 184248374272, 183786136768, 183318847488, 182846506432,
  182369113600, 181886668992, 181399172608, 180906624448, 180409024512, 179906372800, 179398669312, 178885914048, 178368107008, 177845248192,
  177317337600, 176784375232, 176246361088, 175703295168, 175155177472, 174602008000, 174043786752, 173480513728, 172912188928, 172338812352,
  171760384000, 171176903872, 170588371968, 169994788288, 169396152832, 168792465600, 168183726592, 167569935808, 166951093248, 166327198912,
  165698252800, 165064254912, 164425205248, 163781103808, 163131950592, 162477745600, 161818488832, 161154180288, 160484819968, 159810407872,
  159130944000, 158446428352, 157756860928, 157062241728, 156362570752, 155657848000, 154948073472, 154233247168, 153513369088, 152788439232,
  152058457600, 151323424192, 150583339008, 149838202048, 149088013312, 148332772800, 147572480512, 146807136448, 146036740608, 145261292992,
  144480793600, 143695242432, 142904639488, 142108984768, 141308278272, 140502520000, 139691709952, 138875848128, 138054934528, 137228969152,
  136397952000, 135561883072, 134720762368, 133874589888, 133023365632, 132167089600, 131305761792, 130439382208, 129567950848, 128691467712,
  127809932800, 126923346112, 126031707648, 125135017408, 124233275392, 123326481600, 122414636032, 121497738688, 120575789568, 119648788672,
  118716736000, 117779631552, 116837475328, 115890267328, 114938007552, 113980696000, 113018332672, 112050917568, 111078450688, 110100932032,
  109118361600, 108130739392, 107138065408, 106140339648, 105137562112, 104129732800, 103116851712, 102098918848, 101075934208, 100047897792,
  99014809600, 97976669632, 96933477888, 95885234368, 94831939072, 93773592000, 92710193152, 91641742528, 90568240128, 89489685952,
  88406080000, 87317422272, 86223712768, 85124951488, 84021138432, 82912273600, 81798356992, 80679388608, 79555368448, 78426296512,
  77292172800, 76152997312, 75008770048, 73859491008, 72705160192, 71545777600, 70381343232, 69211857088, 68037319168, 66857729472,
  65673088000, 64483394752, 63288649728, 62088852928, 60884004352, 59674104000, 58459151872, 57239147968, 56014092288, 54783984832,
  53548825600, 52308614592, 51063351808, 49813037248, 48557670912, 47297252800, 46031782912, 44761261248, 43485687808, 42205062592,
  40919385600, 39628656832, 38332876288, 37032043968, 35726159872, 34415224000, 33099236352, 31778196928, 30452105728, 29120962752,
  27784768000, 26443521472, 25097223168, 23745873088, 22389471232, 21028017600, 19661512192, 18289955008, 16913346048, 15531685312,
  14144972800, 12753208512, 11356392448, 9954524608, 8547604992, 7135633600, 5718610432, 4296535488, 2869408768, 1437230272,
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
[0, 205698450, 410677352, 614936711, 818476531, 1021296817, 1223397575, 1424778810, 1625440528, 1825382735,
  2024605437, 2223108640, 2420892352, 2617956579, 2814301329, 3009926608, 3204832424, 3399018785, 3592485699, 3785233173,
  3977261215, 4168569833, 4359159035, 4549028830, 4738179225, 4926610229, 5114321849, 5301314093, 5487586970, 5673140487,
  5857974652, 6042089472, 6225484954, 6408161105, 6590117931, 6771355439, 6951873635, 7131672524, 7310752111, 7489112400,
  7666753395, 7843675100, 8019877516, 8195360646, 8370124490, 8544169048, 8717494319, 8890100301, 9061986991, 9233154384,
  9403602475, 9573331256, 9742340719, 9910630854, 10078201648, 10245053088, 10411185159, 10576597844, 10741291126, 10905264986,
  11068519405, 11231054363, 11392869838, 11553965809, 11714342255, 11873999153, 12032936481, 12191154216, 12348652336, 12505430818,
  12661489640, 12816828780, 12971448217, 13125347930, 13278527898, 13430988101, 13582728520, 13733749136, 13884049931, 14033630889,
  14182491993, 14330633228, 14478054581, 14624756038, 14770737587, 14915999218, 15060540921, 15204362688, 15347464512, 15489846387,
  15631508309, 15772450275, 15912672283, 16052174333, 16190956426, 16329018564, 16466360752, 16602982995, 16738885300, 16874067676,
  17008530133, 17142272682, 17275295337, 17407598113, 17539181026, 17670044093, 17800187333, 17929610767, 18058314417, 18186298306,
  18313562459, 18440106901, 18565931660, 18691036763, 18815422241, 18939088124, 19062034443, 19184261231, 19305768521, 19426556348,
  19546624748, 19665973756, 19784603409, 19902513745, 20019704802, 20136176618, 20251929233, 20366962686, 20481277016, 20594872263,
  20707748468, 20819905670, 20931343909, 21042063224, 21152063655, 21261345241, 21369908020, 21477752030, 21584877308, 21691283891,
  21796971813, 21901941109, 22006191812, 22109723953, 22212537562, 22314632667, 22416009295, 22516667471, 22616607217, 22715828553,
  22814331497, 22912116064, 23009182266, 23105530112, 23201159608, 23296070757, 23390263557, 23483738004, 23576494089, 23668531799,
  23759851116, 23850452017, 23940334474, 24029498454, 24117943919, 24205670823, 24292679116, 24378968740, 24464539630, 24549391714,
  24633524912, 24716939135, 24799634287, 24881610261, 24962866941, 25043404201, 25123221904, 25202319901, 25280698031, 25358356119,
  25435293976, 25511511398, 25587008165, 25661784038, 25735838798, 25809172242, 25881784186, 25953674461, 26024842915, 26095289411,
  26165013833, 26234016076, 26302296049, 26369853676, 26436688895, 26502801657, 26568191927, 26632859683, 26696804915, 26760027625,
  26822527826, 26884305544, 26945360814, 27005693684, 27065304210, 27124192458, 27182358505, 27239802435, 27296524342, 27352524328,
  27407802503, 27462358984, 27516193896, 27569307371, 27621699548, 27673370571, 27724320590, 27774549761, 27824058246, 27872846210,
  27920913823, 27968261259, 28014888696, 28060796316, 28105984308, 28150452875, 28194202220, 28237232547, 28279544062, 28321136971,
  28362011480, 28402167796, 28441606123, 28480326671, 28518329648, 28555615260, 28592183710, 28628035199, 28663169925, 28697588083,
  28731289864, 28764275455, 28796545039, 28828098794, 28858936894, 28889059507, 28918466795, 28947158915, 28975136016, 29002398244,
  29028945738, 29054778629, 29079897040, 29104301084, 29127990865, 29150966479, 29173228011, 29194775534, 29215609112, 29235728796,
  29255134627, 29273826632, 29291804825, 29309069206, 29325619764, 29341456474, 29356579292, 29370988161, 29384683007, 29397663737,
  29409930244, 29421482399, 29432320058, 29442443054, 29451851201, 29460544293, 29468522100, 29475784370, 29482330828, 29488161174,
  29493275082, 29497672200, 29501352149, 29504314520, 29506558875, 29508084747, 29508891635, 29508979006, 29508346290, 29506992881,
  29504918134, 29502121364, 29498601845, 29494358806, 29489391429, 29483698849, 29477280149, 29470134359, 29462260449, 29453657331,
  29444323851, 29434258786, 29423460840, 29411928639, 29399660724, 29386655543, 29372911445, 29358426670, 29343199335, 29327227424,
  29310508767, 29293041021, 29274821630, 29255852717, 29236136450, 29215674877, 29194469885, 29172523406, 29149837336, 29126414254,
  29102255379, 29077362536, 29051737515, 29025382069, 28998297911, 28970486720, 28941950135, 28912689759, 28882707112, 28852003721,
  28820581077, 28788440633, 28755583803, 28722011964, 28687726406, 28652728431, 28617019301, 28580600241, 28543472436, 28505636983,
  28467094990, 28427847526, 28387895621, 28347240265, 28305882409, 28263822963, 28221062798, 28177602691, 28133443431, 28088585766,
  28043030404, 27996778011, 27949829211, 27902185261, 27853847934, 27804817594, 27755094677, 27704679460, 27653572175, 27601773127,
  27549282457, 27496100260, 27442227316, 27387663621, 27332409123, 27276463722, 27219827270, 27162499569, 27104480371, 27045769510,
  26986366635, 26926271342, 26865483176, 26804001764, 26741826540, 26678956883, 26615392257, 26551131925, 26486175533, 26420522369,
  26354171510, 26287121971, 26219372702, 26150922589, 26081770611, 26011915519, 25941355992, 25870090640, 25798118000, 25725436706,
  25652045142, 25577941612, 25503124340, 25427591732, 25351341980, 25274372788, 25196682190, 25118268031, 25039127887, 24959259551,
  24878660372, 24797327990, 24715259492, 24632452149, 24548903034, 24464609080, 24379567123, 24293773835, 24207225719, 24119919159,
  24031850384, 23943015466, 23853410322, 23763030654, 23671872164, 23579930163, 23487199753, 23393675816, 23299352997, 23204225689,
  23108288023, 23011533839, 22913956675, 22815549740, 22716305976, 22616217827, 22515277318, 22413476022, 22310805010, 22207254801,
  22102815307, 21997475760, 21891224662, 21784049595, 21675937152, 21566872783, 21456840592, 21345823092, 21233800842, 21120751998,
  21006651649, 20891470098, 20775812899, 20659687974, 20543081944, 20425975825, 20308377558, 20190284262, 20071786633, 19952710370,
  19833135760, 19713059790, 19592479408, 19471391518, 19349792983, 19227680620, 19105051204, 18981895559, 18858216273, 18734009977,
  18609273255, 18484002639, 18358194610, 18231839405, 18104939597, 17977491505, 17849491403, 17720935482, 17591813421, 17462127779,
  17331874592, 17201049805, 17069649309, 16937668928, 16805104420, 16671951468, 16538198759, 16403848765, 16268896948, 16133338689,
  15997169288, 15860383964, 15723065623, 15585282643, 15446853686, 15307788364, 15168066398, 15027682287, 14886645819, 14744935906,
  14602546755, 14459567482, 14315896895, 14171528813, 14026456960, 13880674898, 13734176072, 13586953805, 13439018394, 13290345676,
  13140928530, 12990759640, 12839849561, 12688172612, 12535721004, 12382505445, 12228498997, 12073750853, 11918214154, 11761860644,
  11604681318, 11446666898, 11287807888, 11128115398, 10967558517, 10806126963, 10643810196, 10480597335, 10316499692, 10151483253,
  9985536161, 9818646228, 9650835196, 9482073915, 9312297002, 9141545005, 8969791452, 8796999228, 8623194192, 8448316184,
  8272400628, 8095373129, 7917254887, 7738017112, 7557638980, 7376104581, 7193389642, 7009468686, 6824322815, 6637928395,
  6450260927, 6261296686, 6071003361, 5879376916, 5686362020, 5491926844, 5296037830, 5098659244, 4899752891, 4699278991,
  4497193989, 4293452460, 4088005065, 3880810358, 3671796475, 3460901618, 3248058758, 3033194373, 2816227774, 2597070536,
  2375624097, 2151782897, 1925415841, 1696381964, 1464519164, 1229637855, 991515516, 749880487, 504400990, 254656558,
  0]

private def eVec130 : List Nat :=
[0, 7828881, 15636429, 23422450, 31186755, 38929155, 46649461, 54347487, 62023047, 69675956,
  77306033, 84913093, 92496958, 100057447, 107594382, 115107587, 122596885, 130062102, 137503064, 144919600,
  152311539, 159678711, 167020948, 174338082, 181629949, 188896383, 196137221, 203352300, 210541461, 217704543,
  224841388, 231951839, 239035740, 246092936, 253123274, 260126603, 267102770, 274051626, 280973024, 287866815,
  294732855, 301570997, 308381100, 315163020, 321916617, 328641752, 335338285, 342006080, 348645000, 355254912,
  361835681, 368387175, 374909264, 381401818, 387864707, 394297806, 400700988, 407074127, 413417102, 419729789,
  426012067, 432263818, 438484922, 444675263, 450834724, 456963192, 463060554, 469126696, 475161510, 481164886,
  487136715, 493076892, 498985310, 504861868, 510706461, 516518988, 522299351, 528047449, 533763187, 539446468,
  545097197, 550715283, 556300632, 561853154, 567372761, 572859365, 578312878, 583733217, 589120297, 594474036,
  599794353, 605081168, 610334404, 615553982, 620739827, 625891865, 631010024, 636094230, 641144414, 646160508,
  651142442, 656090151, 661003570, 665882635, 670727283, 675537454, 680313087, 685054125, 689760509, 694432184,
  699069096, 703671190, 708238415, 712770721, 717268056, 721730374, 726157627, 730549770, 734906758, 739228547,
  743515096, 747766364, 751982312, 756162901, 760308094, 764417855, 768492150, 772530946, 776534209, 780501909,
  784434016, 788330502, 792191339, 796016500, 799805961, 803559698, 807277687, 810959907, 814606338, 818216960,
  821791755, 825330705, 828833795, 832301010, 835732336, 839127760, 842487271, 845810858, 849098511, 852350223,
  855565985, 858745793, 861889639, 864997521, 868069435, 871105378, 874105351, 877069353, 879997384, 882889447,
  885745545, 888565681, 891349861, 894098090, 896810375, 899486725, 902127147, 904731652, 907300251, 909832954,
  912329774, 914790725, 917215822, 919605078, 921958511, 924276138, 926557977, 928804045, 931014364, 933188953,
  935327834, 937431029, 939498561, 941530455, 943526735, 945487430, 947412567, 949302179, 951156296, 952974954,
  954758188, 956506034, 958218532, 959895722, 961537644, 963144343, 964715862, 966252247, 967753546, 969219807,
  970651081, 972047418, 973408870, 974735493, 976027339, 977284467, 978506933, 979694795, 980848114, 981966951,
  983051367, 984101425, 985117189, 986098725, 987046099, 987959378, 988838631, 989683925, 990495332, 991272922,
  992016768, 992726942, 993403518, 994046571, 994656175, 995232408, 995775346, 996285067, 996761650, 997205173,
  997615718, 997993365, 998338195, 998650291, 998929735, 999176612, 999391005, 999572999, 999722680, 999840133,
  999925446, 999978706, 1000000000, 999989417, 999947045, 999872974, 999767294, 999630095, 999461469, 999261506,
  999030297, 998767937, 998474516, 998150129, 997794868, 997408827, 996992102, 996544785, 996066973, 995558761,
  995020244, 994451518, 993852680, 993223826, 992565054, 991876460, 991158141, 990410197, 989632723, 988825820,
  987989585, 987124117, 986229515, 985305878, 984353306, 983371897, 982361752, 981322970, 980255652, 979159898,
  978035808, 976883482, 975703021, 974494527, 973258098, 971993838, 970701846, 969382224, 968035074, 966660495,
  965258591, 963829461, 962373208, 960889934, 959379739, 957842726, 956278996, 954688650, 953071792, 951428521,
  949758940, 948063151, 946341255, 944593354, 942819550, 941019944, 939194638, 937343734, 935467332, 933565535,
  931638444, 929686160, 927708785, 925706511, 923679531, 921628034, 919552208, 917452241, 915328319, 913180626,
  911009345, 908814657, 906596742, 904355779, 902091945, 899805417, 897496368, 895164972, 892811401, 890435825,
  888038414, 885619336, 883178757, 880716842, 878233757, 875729663, 873204723, 870659096, 868092942, 865506419,
  862899683, 860272889, 857626193, 854959748, 852273704, 849568213, 846843425, 844099488, 841336549, 838554754,
  835754249, 832935177, 830097682, 827241904, 824367985, 821476064, 818566279, 815638769, 812693669, 809731114,
  806751240, 803754178, 800740062, 797709023, 794661190, 791596693, 788515660, 785418219, 782304495, 779174614,
  776028699, 772866876, 769689265, 766495988, 763287165, 760062918, 756823363, 753568618, 750298802, 747014028,
  743714414, 740400071, 737071115, 733727658, 730369810, 726997683, 723611386, 720211029, 716796719, 713368565,
  709926671, 706471145, 703002091, 699519613, 696023815, 692514798, 688992665, 685457516, 681909451, 678348570,
  674774972, 671188754, 667590013, 663978846, 660355348, 656719615, 653071739, 649411815, 645739936, 642056192,
  638360677, 634653479, 630934689, 627204396, 623462689, 619709656, 615945383, 612169956, 608383463, 604585987,
  600777614, 596958427, 593128510, 589287944, 585436812, 581575196, 577703175, 573820830, 569928240, 566025484,
  562112641, 558189787, 554257000, 550314357, 546361932, 542399802, 538428040, 534446722, 530455920, 526455708,
  522446158, 518427342, 514408526, 510389710, 506370894, 502352078, 498333262, 494314446, 490295630, 486276814,
  482257998, 478239182, 474220366, 470201550, 466182734, 462163918, 458145102, 454126286, 450107470, 446088654,
  442069838, 438051022, 434032206, 430013390, 425994574, 421975758, 417956942, 413938126, 409919310, 405900494,
  401881678, 397862862, 393844046, 389825230, 385806414, 381787598, 377768782, 373749966, 369731150, 365712334,
  361693518, 357674702, 353655886, 349637070, 345618254, 341599438, 337580622, 333561806, 329542990, 325524174,
  321505358, 317486542, 313467726, 309448909, 305430092, 301411275, 297392458, 293373641, 289354824, 285336007,
  281317190, 277298373, 273279556, 269260739, 265241922, 261223105, 257204288, 253185471, 249166654, 245147837,
  241129020, 237110203, 233091386, 229072569, 225053752, 221034935, 217016118, 212997301, 208978484, 204959667,
  200940850, 196922033, 192903216, 188884399, 184865582, 180846765, 176827948, 172809131, 168790314, 164771497,
  160752680, 156733863, 152715046, 148696229, 144677412, 140658595, 136639778, 132620961, 128602144, 124583327,
  120564510, 116545693, 112526876, 108508059, 104489242, 100470425, 96451608, 92432791, 88413974, 84395157,
  80376340, 76357523, 72338706, 68319889, 64301072, 60282255, 56263438, 52244621, 48225804, 44206987,
  40188170, 36169353, 32150536, 28131719, 24112902, 20094085, 16075268, 12056451, 8037634, 4018817,
  0]

private def u130 : List Nat :=
[0, 205698451, 410677353, 614936712, 818476532, 1021296818, 1223397576, 1424778811, 1625440529, 1825382736,
  2024605438, 2223108641, 2420892353, 2617956580, 2814301330, 3009926609, 3204832425, 3399018786, 3592485700, 3785233174,
  3977261216, 4168569834, 4359159036, 4549028831, 4738179226, 4926610230, 5114321850, 5301314094, 5487586971, 5673140488,
  5857974653, 6042089473, 6225484955, 6408161106, 6590117932, 6771355440, 6951873636, 7131672525, 7310752112, 7489112401,
  7666753396, 7843675101, 8019877517, 8195360647, 8370124491, 8544169049, 8717494320, 8890100302, 9061986992, 9233154385,
  9403602476, 9573331257, 9742340720, 9910630855, 10078201649, 10245053089, 10411185160, 10576597845, 10741291127, 10905264987,
  11068519406, 11231054364, 11392869839, 11553965810, 11714342256, 11873999154, 12032936482, 12191154217, 12348652337, 12505430819,
  12661489641, 12816828781, 12971448218, 13125347932, 13278527900, 13430988103, 13582728522, 13733749138, 13884049933, 14033630891,
  14182491995, 14330633230, 14478054583, 14624756040, 14770737589, 14915999220, 15060540923, 15204362690, 15347464514, 15489846389,
  15631508311, 15772450277, 15912672285, 16052174335, 16190956428, 16329018566, 16466360754, 16602982997, 16738885302, 16874067678,
  17008530135, 17142272684, 17275295339, 17407598115, 17539181028, 17670044095, 17800187335, 17929610769, 18058314419, 18186298308,
  18313562461, 18440106903, 18565931662, 18691036765, 18815422243, 18939088126, 19062034445, 19184261233, 19305768523, 19426556350,
  19546624750, 19665973758, 19784603411, 19902513747, 20019704804, 20136176620, 20251929235, 20366962688, 20481277018, 20594872265,
  20707748470, 20819905672, 20931343911, 21042063226, 21152063657, 21261345243, 21369908022, 21477752032, 21584877310, 21691283893,
  21796971815, 21901941111, 22006191814, 22109723955, 22212537564, 22314632669, 22416009297, 22516667473, 22616607219, 22715828555,
  22814331499, 22912116066, 23009182268, 23105530114, 23201159610, 23296070759, 23390263559, 23483738006, 23576494091, 23668531801,
  23759851118, 23850452019, 23940334476, 24029498456, 24117943921, 24205670825, 24292679118, 24378968742, 24464539632, 24549391716,
  24633524914, 24716939137, 24799634289, 24881610263, 24962866943, 25043404203, 25123221906, 25202319903, 25280698033, 25358356121,
  25435293978, 25511511400, 25587008167, 25661784040, 25735838800, 25809172244, 25881784188, 25953674463, 26024842917, 26095289413,
  26165013835, 26234016078, 26302296051, 26369853678, 26436688897, 26502801659, 26568191929, 26632859685, 26696804917, 26760027627,
  26822527828, 26884305546, 26945360816, 27005693686, 27065304212, 27124192460, 27182358507, 27239802437, 27296524344, 27352524330,
  27407802505, 27462358986, 27516193898, 27569307373, 27621699550, 27673370573, 27724320592, 27774549763, 27824058248, 27872846212,
  27920913825, 27968261261, 28014888698, 28060796318, 28105984310, 28150452877, 28194202222, 28237232549, 28279544064, 28321136973,
  28362011482, 28402167798, 28441606125, 28480326673, 28518329650, 28555615262, 28592183712, 28628035201, 28663169927, 28697588085,
  28731289866, 28764275457, 28796545041, 28828098796, 28858936896, 28889059509, 28918466797, 28947158917, 28975136018, 29002398246,
  29028945740, 29054778631, 29079897042, 29104301086, 29127990867, 29150966481, 29173228013, 29194775536, 29215609114, 29235728798,
  29255134629, 29273826634, 29291804827, 29309069208, 29325619766, 29341456476, 29356579294, 29370988163, 29384683009, 29397663739,
  29409930246, 29421482401, 29432320060, 29442443056, 29451851203, 29460544295, 29468522102, 29475784372, 29482330830, 29488161176,
  29493275084, 29497672202, 29501352151, 29504314522, 29506558877, 29508084749, 29508891637, 29508979008, 29508346292, 29506992883,
  29504918136, 29502121366, 29498601847, 29494358808, 29489391431, 29483698851, 29477280151, 29470134361, 29462260451, 29453657333,
  29444323853, 29434258788, 29423460842, 29411928641, 29399660726, 29386655545, 29372911447, 29358426672, 29343199337, 29327227426,
  29310508769, 29293041023, 29274821632, 29255852719, 29236136452, 29215674879, 29194469887, 29172523408, 29149837338, 29126414256,
  29102255381, 29077362538, 29051737517, 29025382071, 28998297913, 28970486722, 28941950137, 28912689761, 28882707114, 28852003723,
  28820581079, 28788440635, 28755583805, 28722011966, 28687726408, 28652728433, 28617019303, 28580600243, 28543472438, 28505636985,
  28467094992, 28427847528, 28387895623, 28347240267, 28305882411, 28263822965, 28221062800, 28177602693, 28133443433, 28088585768,
  28043030406, 27996778013, 27949829213, 27902185263, 27853847936, 27804817596, 27755094679, 27704679462, 27653572177, 27601773129,
  27549282459, 27496100262, 27442227318, 27387663623, 27332409125, 27276463724, 27219827272, 27162499571, 27104480373, 27045769512,
  26986366637, 26926271344, 26865483178, 26804001766, 26741826542, 26678956885, 26615392259, 26551131927, 26486175535, 26420522371,
  26354171512, 26287121973, 26219372704, 26150922591, 26081770613, 26011915521, 25941355994, 25870090642, 25798118002, 25725436708,
  25652045144, 25577941614, 25503124342, 25427591734, 25351341982, 25274372790, 25196682192, 25118268033, 25039127889, 24959259553,
  24878660374, 24797327992, 24715259494, 24632452151, 24548903036, 24464609082, 24379567125, 24293773837, 24207225721, 24119919161,
  24031850386, 23943015468, 23853410324, 23763030656, 23671872166, 23579930165, 23487199755, 23393675818, 23299352999, 23204225691,
  23108288025, 23011533841, 22913956677, 22815549742, 22716305978, 22616217829, 22515277320, 22413476024, 22310805012, 22207254803,
  22102815309, 21997475762, 21891224664, 21784049597, 21675937154, 21566872785, 21456840594, 21345823094, 21233800844, 21120752000,
  21006651651, 20891470100, 20775812901, 20659687976, 20543081946, 20425975827, 20308377559, 20190284263, 20071786634, 19952710371,
  19833135761, 19713059791, 19592479409, 19471391519, 19349792984, 19227680621, 19105051205, 18981895560, 18858216274, 18734009978,
  18609273256, 18484002640, 18358194611, 18231839406, 18104939598, 17977491506, 17849491404, 17720935483, 17591813422, 17462127780,
  17331874593, 17201049806, 17069649310, 16937668929, 16805104421, 16671951469, 16538198760, 16403848766, 16268896949, 16133338690,
  15997169289, 15860383965, 15723065624, 15585282644, 15446853687, 15307788365, 15168066399, 15027682288, 14886645820, 14744935907,
  14602546756, 14459567483, 14315896896, 14171528814, 14026456961, 13880674899, 13734176073, 13586953806, 13439018395, 13290345677,
  13140928531, 12990759641, 12839849562, 12688172613, 12535721005, 12382505446, 12228498998, 12073750854, 11918214155, 11761860645,
  11604681319, 11446666899, 11287807889, 11128115399, 10967558518, 10806126964, 10643810197, 10480597336, 10316499693, 10151483254,
  9985536162, 9818646229, 9650835197, 9482073916, 9312297003, 9141545006, 8969791453, 8796999229, 8623194193, 8448316185,
  8272400629, 8095373130, 7917254888, 7738017113, 7557638981, 7376104582, 7193389643, 7009468687, 6824322816, 6637928396,
  6450260928, 6261296687, 6071003362, 5879376917, 5686362021, 5491926845, 5296037831, 5098659245, 4899752892, 4699278992,
  4497193990, 4293452461, 4088005066, 3880810359, 3671796476, 3460901619, 3248058759, 3033194374, 2816227775, 2597070537,
  2375624098, 2151782898, 1925415842, 1696381965, 1464519165, 1229637856, 991515517, 749880488, 504400991, 254656559,
  0]

private def c169_out : List Nat :=
[0, 189187380, 377730824, 565630003, 752884590, 939494261, 1125458693, 1310777565, 1495450558, 1679477353,
  1862857635, 2045591091, 2227677408, 2409116275, 2589907385, 2770050431, 2949545109, 3128391117, 3306588154, 3484135921,
  3661034122, 3837282463, 4012880651, 4187828396, 4362125409, 4535771404, 4708766096, 4881109203, 5052800444, 5223839541,
  5394226217, 5563960197, 5733041208, 5901468979, 6069243241, 6236363726, 6402830169, 6568642306, 6733799875, 6898302616,
  7062150269, 7225342578, 7387879287, 7549760142, 7710984891, 7871553283, 8031465068, 8190719999, 8349317828, 8507258310,
  8664541201, 8821166258, 8977133239, 9132441904, 9287092012, 9441083325, 9594415605, 9747088615, 9899102118, 10050455879,
  10201149663, 10351183236, 10500556363, 10649268811, 10797320347, 10944710737, 11091439749, 11237507150, 11382912707, 11527656186,
  11671737355, 11815155979, 11957911825, 12100004657, 12241434241, 12382200339, 12522302715, 12661741130, 12800515345, 12938625118,
  13076070207, 13212850369, 13348965357, 13484414924, 13619198819, 13753316790, 13886768583, 14019553939, 14151672598, 14283124297,
  14413908769, 14544025743, 14673474944, 14802256094, 14930368909, 15057813102, 15184588379, 15310694442, 15436130987, 15560897703,
  15684994272, 15808420370, 15931175664, 16053259813, 16174672467, 16295413265, 16415481858, 16534877907, 16653601084, 16771651072,
  16889027564, 17005730262, 17121758881, 17237113143, 17351792780, 17465797532, 17579127149, 17691781389, 17803760020, 17915062817,
  18025689564, 18135640052, 18244914081, 18353511458, 18461431997, 18568675520, 18675241855, 18781130837, 18886342308, 18990876116,
  19094732116, 19197910167, 19300410136, 19402231894, 19503375318, 19603840290, 19703626696, 19802734429, 19901163385, 19998913465,
  20095984573, 20192376619, 20288089514, 20383123175, 20477477521, 20571152475, 20664147965, 20756463929, 20848100305, 20939057035,
  21029334061, 21118931327, 21207848779, 21296086363, 21383644026, 21470521719, 21556719393, 21642236999, 21727074488, 21811231810,
  21894708915, 21977505751, 22059622267, 22141058409, 22221814122, 22301889350, 22381284034, 22459998114, 22538031527, 22615384207,
  22692056087, 22768047096, 22843357162, 22917986208, 22991934154, 23065200915, 23137786400, 23209690516, 23280913163, 23351454236,
  23421313624, 23490491210, 23558986872, 23626800479, 23693931895, 23760380976, 23826147570, 23891231519, 23955632654, 24019350799,
  24082385768, 24144737365, 24206405385, 24267389612, 24327689819, 24387305768, 24446237209, 24504483879, 24562045504, 24618921795,
  24675112450, 24730617151, 24785435567, 24839567350, 24893012136, 24945769543, 24997839172, 25049220606, 25099913408, 25149917121,
  25199231267, 25247855344, 25295788828, 25343031170, 25389581795, 25435440102, 25480605460, 25525077211, 25568854663, 25611937091,
  25654323736, 25696013800, 25737006446, 25777300795, 25816895921, 25855790852, 25893984562, 25931475968, 25968263926, 26004347225,
  26039724578, 26074394616, 26108355876, 26141606788, 26174145652, 26205974378, 26237095216, 26267510565, 26297222252, 26326232081,
  26354541810, 26382153201, 26409067994, 26435287908, 26460814641, 26485649843, 26509795170, 26533252254, 26556022708, 26578108123,
  26599510041, 26620229957, 26640269398, 26659629924, 26678312964, 26696319898, 26713652196, 26730311278, 26746298572, 26761615624,
  26776263760, 26790244256, 26803558395, 26816207496, 26828192799, 26839515521, 26850176858, 26860177985, 26869520053, 26878204224,
  26886231636, 26893603374, 26900320503, 26906384096, 26911795203, 26916554915, 26920664239, 26924124061, 26926935310, 26929098893,
  26930616248, 26931487773, 26931714338, 26931296791, 26930235956, 26928532635, 26926187605, 26923201621, 26919575414, 26915309657,
  26910405032, 26904862200, 26898681796, 26891864431, 26884410692, 26876321104, 26867596205, 26858236507, 26848242498, 26837614640,
  26826353331, 26814458982, 26801931977, 26788772676, 26774981411, 26760558488, 26745504185, 26729818753, 26713502376, 26696555250,
  26678977543, 26660769396, 26641930919, 26622462196, 26602363798, 26581636700, 26560280796, 26538296039, 26515682261, 26492439263,
  26468566905, 26444064923, 26418933021, 26393171430, 26366779783, 26339757678, 26312104677, 26283820308, 26254904062, 26225355394,
  26195173823, 26164358728, 26132909448, 26100825285, 26068105605, 26034749628, 26000756531, 25966125560, 25930855806, 25894946655,
  25858397221, 25821206456, 25783373263, 25744896498, 25705774968, 25666007551, 25625592951, 25584529816, 25542816741, 25500452266,
  25457435004, 25413763376, 25369435743, 25324450402, 25278805790, 25232500179, 25185531466, 25137897799, 25089597181, 25040627406,
  24990986435, 24940671885, 24889681596, 24838012980, 24785663591, 24732630825, 24678911972, 24624504242, 24569404719, 24513610353,
  24457118000, 24399924393, 24342026142, 24283419734, 24224101486, 24164067713, 24103314423, 24041837460, 23979632494, 23916695008,
  23853020285, 23788603400, 23723439200, 23657522292, 23590847022, 23523407525, 23455197543, 23386210490, 23316439420, 23245876992,
  23174515431, 23102346481, 23029361351, 22955550675, 22880904363, 22805411549, 22729060466, 22651838289, 22573730943, 22494722818,
  22414796411, 22333931792, 22252104938, 22169888543, 22087342446, 22004493893, 21921248462, 21837604351, 21753555472, 21669104249,
  21584248823, 21498987313, 21413317820, 21327234036, 21240738411, 21153828986, 21066503778, 20978760786, 20890593465, 20801995185,
  20712972988, 20623534001, 20533657613, 20443336965, 20352588604, 20261405639, 20169790609, 20077765203, 19985293646, 19892368794,
  19798993139, 19705174108, 19610899496, 19516166873, 19420973771, 19325317712, 19229196176, 19132611717, 19035561787, 18938038632,
  18840039596, 18741567267, 18642618956, 18543202584, 18443304768, 18342906522, 18242015784, 18140629671, 18038838875, 17936469093,
  17833600609, 17730230407, 17626355432, 17521972585, 17417078725, 17311670667, 17205745182, 17099293091, 16992316979, 16884813474,
  16776779155, 16668210551, 16559104140, 16449450155, 16339251165, 16228503486, 16117203387, 16005347057, 15892924169, 15779937279,
  15666382419, 15552255528, 15437552494, 15322269138, 15206401211, 15089944393, 14972887365, 14855232595, 14736975540, 14618111576,
  14498635998, 14378544019, 14257918540, 14136827934, 14015090856, 13892716914, 13769685822, 13645992074, 13521645451, 13396624859,
  13270924498, 13144633478, 13017650600, 12889969676, 12761584423, 12632488396, 12502675032, 12372137645, 12240886526, 12108897504,
  11976163448, 11842677034, 11708448808, 11573453081, 11437682053, 11301146423, 11163819242, 11025749694, 10886890909, 10747214620,
  10606711810, 10465373190, 10323189252, 10180171093, 10036287789, 9891529045, 9745884306, 9599342677, 9451915455, 9303568611,
  9154290272, 9004068232, 8852924216, 8700829055, 8547717348, 8393629623, 8238539387, 8082409503, 7925265808, 7767048118,
  7607791831, 7447422527, 7285961379, 7123379566, 6959656234, 6794775442, 6628712882, 6461443041, 6292946983, 6123201033,
  5952180649, 5779862059, 5606212903, 5431229092, 5254855238, 5077059452, 4897808108, 4717065402, 4534793060, 4350951218,
  4165496228, 3978382562, 3789560769, 3598989276, 3406596079, 3212319222, 3016091497, 2817839178, 2617481339, 2414929279,
  2210084111, 2002839884, 1793065027, 1580617977, 1365335864, 1147028080, 925470671, 700389829, 471450193, 238224135,
  0]

private def c170_out : List Nat :=
[0, 173418653, 346233359, 518444099, 690050855, 861053609, 1031452342, 1201247035, 1370437670, 1539024227,
  1707006688, 1874385033, 2041159242, 2207329295, 2372895172, 2537856851, 2702214311, 2865967530, 3029116484, 3191661149,
  3353601501, 3514937514, 3675669162, 3835796417, 3995319250, 4154237631, 4312551529, 4470260911, 4627365743, 4783865990,
  4939761614, 5095052576, 5249738835, 5403820348, 5557297070, 5710168955, 5862435953, 6014098012, 6165155078, 6315607095,
  6465454003, 6614695739, 6763332238, 6911363432, 7058789249, 7205609614, 7351824447, 7497433666, 7642437184, 7786834911,
  7930626750, 8073812602, 8216392363, 8358365922, 8499733164, 8640493968, 8780648208, 8920195750, 9059136454, 9197470174,
  9335196756, 9472316037, 9608827845, 9744732001, 9880028334, 10014716683, 10148796899, 10282268844, 10415132390, 10547387417,
  10679033814, 10810071479, 10940500317, 11070320243, 11199531177, 11328133050, 11456125798, 11583509366, 11710283705, 11836448775,
  11962004542, 12086950978, 12211288062, 12335015781, 12458134127, 12580643098, 12702542698, 12823832938, 12944513834, 13064585410,
  13184047693, 13302900718, 13421144522, 13538779150, 13655804651, 13772221077, 13888028487, 14003226943, 14117816512, 14231797264,
  14345169274, 14457932621, 14570087387, 14681633658, 14792571524, 14902901078, 15012622417, 15121735641, 15230240852, 15338138154,
  15445427658, 15552109475, 15658183717, 15763650500, 15868509941, 15972762160, 16076407278, 16179445418, 16281876705, 16383701265,
  16484919226, 16585530716, 16685535865, 16784934805, 16883727666, 16981914582, 17079495684, 17176471106, 17272840982, 17368605444,
  17463764627, 17558318663, 17652267686, 17745611828, 17838351220, 17930485995, 18022016282, 18112942211, 18203263910, 18292981506,
  18382095124, 18470604888, 18558510920, 18645813340, 18732512269, 18818607832, 18904100150, 18988989343, 19073275526, 19156958812,
  19240039310, 19322517125, 19404392359, 19485665113, 19566335483, 19646403562, 19725869437, 19804733191, 19882994902, 19960654642,
  20037712479, 20114168476, 20190022689, 20265275170, 20339925963, 20413975108, 20487422638, 20560268579, 20632512951, 20704155768,
  20775197039, 20845636764, 20915474936, 20984711539, 21053346550, 21121379937, 21188811661, 21255641672, 21321869911, 21387496311,
  21452520795, 21516943275, 21580763655, 21643981826, 21706597670, 21768611059, 21830021851, 21890829894, 21951035022, 22010637058,
  22069635812, 22128031080, 22185822645, 22243010276, 22299593726, 22355572735, 22410947025, 22465716305, 22519880266, 22573438581,
  22626390907, 22678736882, 22730476124, 22781608234, 22832132791, 22882049354, 22931357460, 22980056624, 23028146336, 23075626063,
  23122495246, 23168753299, 23214399608, 23259433531, 23303854394, 23347661493, 23390854090, 23433431412, 23475392649, 23516736951,
  23557463426, 23597571140, 23637059110, 23675926303, 23714171634, 23751793958, 23788792068, 23825164687, 23860910462, 23896027957,
  23930515641, 23964371873, 23997594881, 24030186109, 24062146981, 24093479267, 24124184884, 24154265185, 24183721502, 24212555125,
  24240767350, 24268359455, 24295332699, 24321688322, 24347427521, 24372551499, 24397061440, 24420958511, 24444243859, 24466918587,
  24488983752, 24510440445, 24531289794, 24551532799, 24571170413, 24590203682, 24608633604, 24626461186, 24643687558, 24660313631,
  24676340271, 24691768352, 24706598786, 24720832409, 24734470038, 24747512470, 24759960483, 24771814835, 24783076295, 24793745613,
  24803823489, 24813310602, 24822207643, 24830515283, 24838234236, 24845365133, 24851908489, 24857864864, 24863234796, 24868019354,
  24872218576, 24875832972, 24878863030, 24881309219, 24883171985, 24884451755, 24885148933, 24885263903, 24884796991, 24883748538,
  24882118863, 24879908262, 24877117009, 24873745356, 24869793497, 24865261638, 24860149964, 24854458636, 24848187792, 24841337507,
  24833907873, 24825898957, 24817310801, 24808143423, 24798396817, 24788070952, 24777165771, 24765681151, 24753616984, 24740973137,
  24727749449, 24713945734, 24699561778, 24684597855, 24669054641, 24652931741, 24636228819, 24618945420, 24601081062, 24582635321,
  24563607653, 24543997482, 24523804760, 24503028845, 24481669060, 24459724697, 24437195014, 24414079234, 24390376546, 24366086204,
  24341207324, 24315738985, 24289680230, 24263030167, 24235787761, 24207951935, 24179521682, 24150495842, 24120873552, 24090653678,
  24059834927, 24028415959, 23996395388, 23963771781, 23930543778, 23896709845, 23862268397, 23827217796, 23791556349, 23755282440,
  23718394262, 23680889949, 23642767574, 23604025349, 23564661326, 23524673183, 23484058849, 23442816111, 23400942550, 23358435913,
  23315293607, 23271513261, 23227092081, 23182027415, 23136316455, 23089956288, 23042943925, 22995276250, 22946950016, 22897961885,
  22848308397, 22797985970, 22746990902, 22695319323, 22642967362, 22589930844, 22536205432, 22481786615, 22426669700, 22370849796,
  22314321805, 22257080404, 22199120032, 22140434871, 22081018891, 22020865676, 21959968482, 21898320210, 21835913368, 21772740033,
  21708791807, 21644059759, 21578534388, 21512205474, 21445062026, 21377092157, 21308282931, 21238620170, 21168088169, 21096669342,
  21024343691, 20951087151, 20877442810, 20803408928, 20729045344, 20654379303, 20579316385, 20503854787, 20427988420, 20351719710,
  20275046797, 20197967800, 20120480819, 20042579547, 19964266435, 19885539523, 19806396828, 19726836349, 19646851541, 19566435773,
  19485596089, 19404339615, 19322645739, 19240507603, 19157941755, 19074941302, 18991508784, 18907665891, 18823376847, 18738634508,
  18653441365, 18567804847, 18481712748, 18395162638, 18308152048, 18220678501, 18132739478, 18044337532, 17955470115, 17866129473,
  17776312950, 17686023134, 17595257336, 17504023477, 17412308174, 17320092440, 17227384215, 17134180615, 17040572332, 16946385063,
  16851699091, 16756511402, 16660818939, 16564618605, 16467907258, 16370681713, 16272938740, 16174669162, 16075875562, 15976554569,
  15876702762, 15776316671, 15675392772, 15573921300, 15471904823, 15369339656, 15266222070, 15162548253, 15058307878, 14953503501,
  14848131153, 14742186775, 14635666254, 14528565410, 14420879996, 14312605691, 14203731175, 14094258917, 13984184374, 13873502922,
  13762209856, 13650300390, 13537857424, 13424949331, 13311394766, 13197203336, 13082354757, 12966843522, 12850679412, 12733841333,
  12616323485, 12498214978, 12379414613, 12259916202, 12139713462, 12018799948, 11897169097, 11774814223, 11651745617, 11527939107,
  11403387564, 11278083663, 11152037950, 11025224735, 10897636219, 10769283101, 10640138433, 10510251397, 10379575124, 10248081347,
  10115761050, 9982604943, 9848603518, 9713767872, 9578067080, 9441490848, 9304028622, 9165669506, 9026424797, 8886260465,
  8745164638, 8603125111, 8460163608, 8316250960, 8171321766, 8025416554, 7878508830, 7730561459, 7581600276, 7431565098,
  7280491324, 7128304532, 6975025896, 6820626595, 6665085776, 6508387497, 6350507450, 6191420122, 6031106577, 5869543140,
  5706705268, 5542569191, 5377102548, 5210301250, 5042109909, 4872496635, 4701427804, 4528867610, 4354777781, 4179118452,
  4001845975, 3822914822, 3642275541, 3459886560, 3275675876, 3089581531, 2901536318, 2711466511, 2519291184, 2324921636,
  2128258981, 1929197267, 1727604923, 1523340386, 1316240786, 1106115515, 892740619, 675842290, 455085167, 230041622,
  0]

private def c171_out : List Nat :=
[0, 171342625, 342088950, 512238981, 681792725, 850750188, 1019111375, 1186876291, 1354044941, 1520617328,
  1686593456, 1851973327, 2016756942, 2180944303, 2344535409, 2507530260, 2669928853, 2831731185, 2992937252, 3153547049,
  3313560568, 3472977802, 3631798740, 3790023372, 3947651684, 4104683662, 4261119290, 4416958550, 4572201421, 4726847881,
  4880897906, 5034351469, 5187208542, 5339469092, 5491133086, 5642200487, 5792671256, 5942545350, 6091822724, 6240503328,
  6388587111, 6536074017, 6682963987, 6829256958, 6974952862, 7120051629, 7264553183, 7408457444, 7551764326, 7694473740,
  7836585591, 7978099778, 8119016195, 8259334729, 8399055261, 8538177665, 8676701809, 8814627552, 8951954745, 9088683231,
  9224812843, 9360343424, 9495274825, 9629606906, 9763339539, 9896472606, 10029005999, 10160939617, 10292273368, 10423007166,
  10553140934, 10682674602, 10811608108, 10939941397, 11067674420, 11194807136, 11321339511, 11447271516, 11572603131, 11697334340,
  11821465133, 11944995508, 12067925467, 12190255019, 12311984178, 12433112963, 12553641398, 12673569515, 12792897350, 12911624944,
  13029752342, 13147279594, 13264206755, 13380533883, 13496261041, 13611388296, 13725915718, 13839843382, 13953171366, 14065899751,
  14178028623, 14289558069, 14400488181, 14510819054, 14620550785, 14729683474, 14838217224, 14946152139, 15053488330, 15160225906,
  15266364979, 15371905663, 15476848073, 15581192327, 15684938544, 15788086844, 15890637348, 15992590180, 16093945463, 16194703323,
  16294863885, 16394427275, 16493393620, 16591763048, 16689535685, 16786711660, 16883291100, 16979274132, 17074660884, 17169451482,
  17263646052, 17357244719, 17450247609, 17542654845, 17634466550, 17725682845, 17816303850, 17906329684, 17995760464, 18084596304,
  18172837318, 18260483617, 18347535312, 18433992519, 18519855349, 18605123912, 18689798313, 18773878655, 18857365036, 18940257552,
  19022556293, 19104261349, 19185372806, 19265890745, 19345815243, 19425146371, 19503884195, 19582028776, 19659580170, 19736538429,
  19812903597, 19888675713, 19963854810, 20038440915, 20112434049, 20185834226, 20258641453, 20330855733, 20402477061, 20473505425,
  20543940805, 20613783173, 20683032493, 20751688720, 20819751801, 20887221674, 20954098268, 21020381502, 21086071286, 21151167520,
  21215670094, 21279578887, 21342893767, 21405614593, 21467741211, 21529273455, 21590211147, 21650554096, 21710302100, 21769454941,
  21828012390, 21885974203, 21943340120, 22000109868, 22056283158, 22111859685, 22166839127, 22221221146, 22275005386, 22328191473,
  22380779013, 22432767595, 22484156785, 22534946132, 22585135160, 22634723373, 22683710251, 22732095249, 22779877796, 22827057296,
  22873633125, 22919604630, 22964971128, 23009731905, 23053886213, 23097433270, 23140372256, 23182702313, 23224422542, 23265532000,
  23306029697, 23345914594, 23385185598, 23423841560, 23461881266, 23499303435, 23536106711, 23572289655, 23607850733, 23642788304,
  23677100596, 23710789008, 23743854921, 23776299697, 23808125041, 23839332806, 23869924283, 23899900744, 23929263419, 23958013544,
  23986152338, 24013681001, 24040600715, 24066912619, 24092617858, 24117717561, 24142212837, 24166104777, 24189394429, 24212082794,
  24234170909, 24255659848, 24276550556, 24296843934, 24316540974, 24335642622, 24354149832, 24372063681, 24389385030, 24406114694,
  24422253495, 24437802297, 24452761885, 24467133027, 24480916471, 24494112947, 24506723165, 24518747846, 24530187693, 24541043358,
  24551315474, 24561004687, 24570111621, 24578636945, 24586581244, 24593944990, 24600728697, 24606932861, 24612558504, 24617605624,
  24622074687, 24625966140, 24629280408, 24632017897, 24634178992, 24635764056, 24636773432, 24637207407, 24637066282, 24636350335,
  24635059824, 24633194985, 24630756031, 24627743117, 24624156412, 24619996064, 24615262196, 24609954910, 24604074245, 24597620257,
  24590592977, 24582992412, 24574818545, 24566071336, 24556750719, 24546856603, 24536388832, 24525347265, 24513731735, 24501542050,
  24488777991, 24475439312, 24461526254, 24447039455, 24431978490, 24416342993, 24400132480, 24383346439, 24365984417, 24348045841,
  24329530108, 24310437139, 24290766264, 24270516780, 24249687951, 24228279010, 24206289153, 24183717544, 24160563411, 24136825846,
  24112503903, 24087596600, 24062103022, 24036022109, 24009352762, 23982093951, 23954244494, 23925803504, 23896769824, 23867142140,
  23836919092, 23806099274, 23774681233, 23742663588, 23710044787, 23676823226, 23642997248, 23608565143, 23573525276, 23537875824,
  23501614904, 23464740574, 23427251029, 23389144304, 23350418064, 23311070224, 23271098557, 23230500630, 23189274178, 23147416595,
  23104925499, 23061798085, 23018031690, 22973623497, 22928570583, 22882869950, 22836518475, 22789512903, 22741849889, 22693525969,
  22644537554, 22594880939, 22544552250, 22493547612, 22441862850, 22389493625, 22336435428, 22282683567, 22228233153, 22173079092,
  22117216066, 22060638522, 22003340648, 21945316425, 21886559447, 21827062984, 21766819952, 21705822876, 21644063854, 21581534509,
  21518225937, 21454128665, 21389232506, 21323526505, 21256998818, 21189636557, 21121425599, 21052350302, 20982393154, 20911534246,
  20839749623, 20767578930, 20695020436, 20622072401, 20548794664, 20475214471, 20401237401, 20326861650, 20252081131, 20176898268,
  20101311202, 20025318052, 19948916919, 19872101495, 19794874231, 19717233166, 19639176319, 19560701688, 19481802727, 19402472807,
  19322718970, 19242548343, 19161940315, 19080888027, 18999408026, 18917493421, 18835146751, 18752389705, 18669186508, 18585530016,
  18501422721, 18416872050, 18331865798, 18246401535, 18160476793, 18074089094, 17987235918, 17899919820, 17812138250, 17723883455,
  17635152779, 17545948810, 17456268859, 17366120847, 17275491391, 17184361505, 17092739127, 17000621374, 16908098939, 16814997518,
  16721397394, 16627295552, 16532688937, 16437574450, 16341948950, 16245809252, 16149152127, 16051968396, 15954260644, 15856025499,
  15757259540, 15657959296, 15558121245, 15457735620, 15356804991, 15255325672, 15153293934, 15050705964, 14947551437, 14843832908,
  14739546408, 14634687877, 14529253203, 14423238207, 14316638640, 14209450182, 14101661514, 13993275104, 13884286409, 13774690805,
  13664483587, 13553659968, 13442302849, 13330480603, 13218011886, 13104906304, 12991143572, 12876718184, 12761639922, 12645887690,
  12529455689, 12412433029, 12294718511, 12176305947, 12057189054, 11937361387, 11816816383, 11695547357, 11573564598, 11450843936,
  11327378240, 11203160186, 11078200320, 10952472953, 10825970285, 10698703015, 10570644194, 10441843006, 10312252581, 10181844652,
  10050610202, 9918539942, 9785624364, 9651874565, 9517259621, 9381769237, 9245392858, 9108119590, 8969960728, 8830882244,
  8690872265, 8549918585, 8408042929, 8265216128, 8121372781, 7976553416, 7830731540, 7683870016, 7535994681, 7387045351,
  7237057425, 7085956481, 6933763693, 6780450240, 6625995269, 6470382837, 6313588637, 6155587156, 5996359458, 5835881868,
  5674129844, 5511079614, 5346698818, 5180983367, 5013877874, 4845350448, 4675367465, 4503893119, 4330889138, 4156315656,
  3980129026, 3802283720, 3622730287, 3441427154, 3258302317, 3073293820, 2886334455, 2697350496, 2506261017, 2312977317,
  2117400509, 1919424643, 1718918146, 1515739456, 1309725703, 1100686279, 888397231, 672584749, 452913473, 228955775,
  0]

private def c172_m0 : List Nat :=
[0, 169866786, 339142567, 507827365, 675921200, 843424093, 1010336062, 1176657126, 1342387303, 1507526609,
  1672075060, 1836032671, 1999399456, 2162175427, 2324360595, 2485954970, 2646958561, 2807371375, 2967193417, 3126424692,
  3285065202, 3443114948, 3600573929, 3757442141, 3913719580, 4069406238, 4224502107, 4379007175, 4532921427, 4686244848,
  4838977419, 4991119117, 5142669919, 5293629797, 5443998721, 5593776657, 5742963569, 5891559416, 6039564154, 6186977736,
  6333800110, 6480031221, 6625671009, 6770719410, 6915176354, 7059041768, 7202315574, 7344997687, 7487088017, 7628586469,
  7769492942, 7909807327, 8049529510, 8188659368, 8327196772, 8465141583, 8602493656, 8739252834, 8875418970, 9010991926,
  9145971572, 9280357786, 9414150457, 9547349485, 9679954778, 9811966252, 9943383829, 10074207439, 10204437020, 10334072516,
  10463113879, 10591561067, 10719414044, 10846672782, 10973337258, 11099407457, 11224883367, 11349764985, 11474052311, 11597745353,
  11720844123, 11843348638, 11965258921, 12086575000, 12207296908, 12327424684, 12446958371, 12565898017, 12684243674, 12801995399,
  12919153252, 13035717297, 13151687603, 13267064241, 13381847286, 13496036817, 13609632917, 13722635671, 13835045167, 13946861496,
  14058084753, 14168715035, 14278752442, 14388197077, 14497049043, 14605308447, 14712975400, 14820050012, 14926532396, 15032422666,
  15137720938, 15242427330, 15346541960, 15450064948, 15552996415, 15655336483, 15757085274, 15858242912, 15958809521, 16058785226,
  16158170152, 16256964423, 16355168165, 16452781502, 16549804559, 16646237461, 16742080332, 16837333295, 16931996472, 17026069985,
  17119553955, 17212448502, 17304753745, 17396469800, 17487596783, 17578134808, 17668083987, 17757444430, 17846216245, 17934399538,
  18021994415, 18109000986, 18195419357, 18281249632, 18366491910, 18451146287, 18535212857, 18618691708, 18701582924, 18783886590,
  18865602784, 18946731581, 19027273050, 19107227256, 19186594259, 19265374113, 19343566867, 19421172564, 19498191243, 19574622935,
  19650467666, 19725725456, 19800396319, 19874480261, 19947977282, 20020887377, 20093210534, 20164946733, 20236095946, 20306658138,
  20376633265, 20446021275, 20514822108, 20583035693, 20650661952, 20717700797, 20784152130, 20850015843, 20915291818, 20979979926,
  21044080029, 21107591978, 21170515611, 21232850755, 21294597224, 21355754821, 21416323335, 21476302541, 21535692203, 21594492070,
  21652701875, 21710321338, 21767350162, 21823788036, 21879634632, 21934889605, 21989552592, 22043623212, 22097101066, 22149985736,
  22202276783, 22253973748, 22305076151, 22355583490, 22405495239, 22454810848, 22503529742, 22551651319, 22599174951, 22646099981,
  22692425721, 22738151453, 22783276426, 22827799855, 22871720917, 22915038751, 22957752456, 22999861087, 23041363653, 23082259114,
  23122546377, 23162224292, 23201291647, 23239747162, 23277589483, 23314817174, 23351428705, 23387422440, 23422796614, 23457552594,
  23491691730, 23525215354, 23558124779, 23590421660, 23622107799, 23653184439, 23683652807, 23713514085, 23742769464, 23771420117,
  23799467198, 23826911845, 23853755151, 23879998218, 23905642131, 23930687955, 23955136738, 23978989485, 24002247156, 24024910745,
  24046981283, 24068459676, 24089346783, 24109643555, 24129350897, 24148469725, 24167001074, 24184945765, 24202304574, 24219078287,
  24235267727, 24250873643, 24265896764, 24280337802, 24294197449, 24307476379, 24320175277, 24332294809, 24343835591, 24354798223,
  24365183313, 24374991452, 24384223274, 24392879329, 24400960056, 24408465937, 24415397433, 24421755531, 24427540199, 24432751871,
  24437390962, 24441457865, 24444952955, 24447876585, 24450229088, 24452010777, 24453221908, 24453862752, 24453933558, 24453434554,
  24452365947, 24450727922, 24448520605, 24445744138, 24442398640, 24438484208, 24434000915, 24428948775, 24423327816, 24417138042,
  24410379435, 24403051953, 24395155529, 24386690072, 24377655467, 24368051533, 24357878105, 24347134992, 24335821978, 24323938820,
  24311485250, 24298461482, 24284868127, 24270704738, 24255970926, 24240666187, 24224789988, 24208341855, 24191321196, 24173727386,
  24155560324, 24136819321, 24117503655, 24097612572, 24077145285, 24056100973, 24034478782, 24012277922, 23989497467, 23966136455,
  23942193888, 23917668834, 23892560217, 23866866922, 23840587903, 23813721964, 23786268201, 23758225443, 23729592361, 23700367582,
  23670549687, 23640137210, 23609128757, 23577522763, 23545317613, 23512511639, 23479103119, 23445090408, 23410471673, 23375245020,
  23339408498, 23302960292, 23265898429, 23228220566, 23189924610, 23151008326, 23111469276, 23071305186, 23030513446, 22989091668,
  22947037043, 22904346902, 22861018425, 22817048686, 22772434685, 22727173296, 22681261264, 22634695242, 22587471767, 22539587251,
  22491037989, 22441820111, 22391929744, 22341362716, 22290114695, 22238181177, 22185557477, 22132238714, 22078219804, 22023495439,
  21968060078, 21911907923, 21855032968, 21797428825, 21739088782, 21680005775, 21620172352, 21559580635, 21498222276, 21436088400,
  21373169567, 21309455629, 21244935672, 21179597899, 21113429474, 21046416333, 20978542902, 20909791748, 20840143053, 20769572977,
  20698618536, 20627278026, 20555549715, 20483431863, 20410984309, 20338234299, 20265087411, 20191541843, 20117591507, 20043238827,
  19968481944, 19893318977, 19817748027, 19741762786, 19665365704, 19588554822, 19511328157, 19433683708, 19355614930, 19277115193,
  19198191539, 19118851095, 19039073250, 18958851145, 18878201327, 18797116905, 18715600417, 18633673554, 18551300540, 18468474231,
  18385197119, 18301476631, 18217300562, 18132666482, 18047571923, 17962014407, 17875991414, 17789505498, 17702554111, 17615129499,
  17527229006, 17438855220, 17350005452, 17260687623, 17170888350, 17080588647, 16989796452, 16898508882, 16806816629, 16714545390,
  16621775449, 16528503790, 16434727358, 16340443054, 16245647737, 16150338222, 16054511280, 15958157732, 15861280163, 15763875201,
  15665939425, 15567469364, 15468461496, 15368906054, 15268805607, 15168156471, 15066954915, 14965197128, 14862872783, 14759984436,
  14656528119, 14552499771, 14447895280, 14342710467, 14236941083, 14130582808, 14023624323, 13916068096, 13807909584, 13699144163,
  13589767128, 13479773692, 13369246756, 13258254693, 13146616158, 13034340759, 12921408210, 12807813005, 12693564925, 12578642876,
  12463041058, 12346848581, 12229964246, 12112381865, 11994095155, 11875097671, 11755382850, 11634944006, 11513791430, 11391900951,
  11269265438, 11145877567, 11021747884, 10896850700, 10771178215, 10644741128, 10517512490, 10389541485, 10260781243, 10131203497,
  10000799230, 9869559153, 9737473758, 9604554142, 9470769381, 9336109180, 9200562984, 9064119898, 8926791219, 8788542918,
  8649363122, 8509239625, 8368194152, 8226197534, 8083184370, 7939195188, 7794203495, 7648172154, 7501127002, 7353007855,
  7203850111, 7053579350, 6902216745, 6749733475, 6596108686, 6441326437, 6285362420, 6128191122, 5969793607, 5810146200,
  5649224359, 5487004312, 5323453699, 5158568431, 4992293120, 4824595877, 4655443076, 4484798913, 4312625114, 4138881815,
  3963525368, 3786510245, 3607786995, 3427314045, 3245019391, 3060841077, 2874711895, 2686558119, 2496298823, 2303845306,
  2109098681, 1911952997, 1712276683, 1509928176, 1304744606, 1096535365, 885076499, 670094200, 451253107, 228125592,
  0]

private def c172_out : List Nat :=
[0, 169864146, 339137297, 507819474, 675910698, 843410989, 1010320366, 1176638848, 1342366453, 1507503197,
  1672049097, 1836004166, 1999368419, 2162141868, 2324324525, 2485916399, 2646917499, 2807327833, 2967147406, 3126376222,
  3285014283, 3443061591, 3600518144, 3757383939, 3913658972, 4069343235, 4224436719, 4378939413, 4532851302, 4686172371,
  4838902600, 4991041968, 5142590451, 5293548021, 5443914648, 5593690298, 5742874935, 5891468518, 6039471004, 6186882345,
  6333702489, 6479931381, 6625568962, 6770615167, 6915069927, 7058933168, 7202204812, 7344884775, 7486972967, 7628469292,
  7769373649, 7909685930, 8049406020, 8188533798, 8327069133, 8465011888, 8602361916, 8739119061, 8875283176, 9010854122,
  9145831770, 9280215998, 9414006695, 9547203762, 9679807106, 9811816642, 9943232293, 10074053990, 10204281670, 10333915277,
  10462954763, 10591400086, 10719251210, 10846508107, 10973170755, 11099239137, 11224713243, 11349593069, 11473878615, 11597569889,
  11720666903, 11843169675, 11965078228, 12086392589, 12207112791, 12327238873, 12446770879, 12565708856, 12684052857, 12801802938,
  12918959159, 13035521585, 13151490283, 13266865326, 13381646789, 13495834751, 13609429294, 13722430503, 13834838466, 13946653275,
  14057875024, 14168503811, 14278539736, 14387982900, 14496833408, 14605091366, 14712756885, 14819830076, 14926311052, 15032199926,
  15137496815, 15242201836, 15346315107, 15449836749, 15552766882, 15655105628, 15756853110, 15858009452, 15958574777, 16058549211,
  16157932878, 16256725902, 16354928409, 16452540524, 16549562372, 16645994077, 16741835763, 16837087553, 16931749570, 17025821935,
  17119304770, 17212198194, 17304502326, 17396217283, 17487343180, 17577880131, 17667828248, 17757187642, 17845958420, 17934140688,
  18021734553, 18108740124, 18195157507, 18280986806, 18366228120, 18450881546, 18534947176, 18618425099, 18701315400, 18783618162,
  18865333465, 18946461382, 19027001984, 19106955335, 19186321495, 19265100518, 19343292453, 19420897343, 19497915227, 19574346136,
  19650190096, 19725447127, 19800117242, 19874200448, 19947696745, 20020606128, 20092928585, 20164664096, 20235812633, 20306374161,
  20376348635, 20445736004, 20514536207, 20582749175, 20650374828, 20717413078, 20783863828, 20849726970, 20915002385, 20979689945,
  21043789512, 21107300936, 21170224056, 21232558698, 21294304677, 21355461795, 21416029841, 21476008592, 21535397810, 21594197244,
  21652406627, 21710025679, 21767054104, 21823491591, 21879337811, 21934592418, 21989255051, 22043325328, 22096802850, 22149687199,
  22201977936, 22253674603, 22304776719, 22355283782, 22405195266, 22454510621, 22503229272, 22551350617, 22598874028, 22645798847,
  22692124388, 22737849932, 22782974728, 22827497990, 22871418896, 22914736585, 22957450156, 22999558664, 23041061117, 23081956476,
  23122243648, 23161921482, 23200988766, 23239444221, 23277286493, 23314514145, 23351125647, 23387119364, 23422493530, 23457249513,
  23491388662, 23524912309, 23557821768, 23590118692, 23621804885, 23652881590, 23683350032, 23713211394, 23742466867, 23771117623,
  23799164818, 23826609588, 23853453027, 23879696237, 23905340301, 23930386286, 23954835240, 23978688167, 24001946027, 24024609815,
  24046680561, 24068159171, 24089046504, 24109343511, 24129051097, 24148170177, 24166701787, 24184646749, 24202005838, 24218779839,
  24234969576, 24250575797, 24265599232, 24280040592, 24293900570, 24307179839, 24319879084, 24331998972, 24343540119, 24354503123,
  24364888594, 24374697122, 24383929341, 24392585802, 24400666942, 24408173244, 24415105169, 24421463704, 24427248817, 24432460941,
  24437100492, 24441167863, 24444663428, 24447587541, 24449940535, 24451722722, 24452934358, 24453575715, 24453647041, 24453148565,
  24452080493, 24450443010, 24448236243, 24445460333, 24442115399, 24438201537, 24433718822, 24428667266, 24423046898, 24416857723,
  24410099722, 24402772852, 24394877047, 24386412216, 24377378243, 24367774948, 24357602166, 24346859706, 24335547351, 24323664859,
  24311211961, 24298188871, 24284596201, 24270433503, 24255700388, 24240396353, 24224520864, 24208073448, 24191053511, 24173460430,
  24155294103, 24136553840, 24117238920, 24097348589, 24076882060, 24055838513, 24034217092, 24012017008, 23989237335, 23965877111,
  23941935338, 23917411083, 23892303271, 23866610787, 23840332585, 23813467468, 23786014533, 23757972608, 23729340365, 23700116430,
  23670299385, 23639887763, 23608880170, 23577275042, 23545070763, 23512265665, 23478858027, 23444846203, 23410228360, 23375002605,
  23339166985, 23302719687, 23265658736, 23227981790, 23189686756, 23150771399, 23111233281, 23071070129, 23030279332, 22988858501,
  22946804828, 22904115644, 22860788129, 22816819357, 22772206327, 22726945914, 22681034862, 22634469826, 22587247340, 22539363818,
  22490815555, 22441598680, 22391709321, 22341143306, 22289896302, 22237963805, 22185341130, 22132023397, 22078005522, 22023282196,
  21967847878, 21911696770, 21854822867, 21797219780, 21738880797, 21679798854, 21619966500, 21559375856, 21498018574, 21435885778,
  21372968030, 21309255181, 21244736317, 21179399641, 21113232317, 21046220281, 20978347959, 20909597918, 20839950340, 20769381385,
  20698428065, 20627088675, 20555361484, 20483244752, 20410798318, 20338049428, 20264903661, 20191359214, 20117409998, 20043058438,
  19968302675, 19893140829, 19817570999, 19741586878, 19665190917, 19588381155, 19511155611, 19433512283, 19355444625, 19276946008,
  19198023474, 19118684150, 19038907425, 18958686440, 18878037742, 18796954440, 18715439073, 18633513331, 18551141437, 18468316248,
  18385040256, 18301320888, 18217145939, 18132512980, 18047419541, 17961863145, 17875841272, 17789356477, 17702406211, 17614982720,
  17527083348, 17438710682, 17349862035, 17260545326, 17170747174, 17080448591, 16989657517, 16898371067, 16806679935, 16714409817,
  16621640996, 16528370458, 16434595146, 16340311962, 16245517765, 16150209371, 16054383549, 15958031122, 15861154673, 15763750831,
  15665816175, 15567347235, 15468340487, 15368786166, 15268686840, 15168038824, 15066838389, 14965081722, 14862758498, 14759871272,
  14656416075, 14552388848, 14447785478, 14342601785, 14236833521, 14130476366, 14023519001, 13915963894, 13807806502, 13699042201,
  13589666286, 13479673970, 13369148155, 13258157212, 13146519798, 13034245519, 12921314091, 12807720007, 12693473048, 12578552120,
  12462951423, 12346760067, 12229876852, 12112295592, 11994010002, 11875013638, 11755299937, 11634862214, 11513710758, 11391821399,
  11269187007, 11145800257, 11021671694, 10896775630, 10771104265, 10644668298, 10517440781, 10389470896, 10260711774, 10131135148,
  10000732002, 9869493046, 9737408771, 9604490275, 9470706634, 9336047553, 9200502477, 9064060512, 8926732954, 8788485773,
  8649307097, 8509184721, 8368140368, 8226144871, 8083132828, 7939144767, 7794154194, 7648123973, 7501079941, 7352961914,
  7203805291, 7053535650, 6902174165, 6749692015, 6596068347, 6441287219, 6285324323, 6128154145, 5969757751, 5810111465,
  5649190744, 5486971817, 5323422325, 5158538178, 4992263988, 4824567865, 4655416185, 4484773142, 4312600464, 4138858286,
  3963502960, 3786488957, 3607766827, 3427294997, 3245001463, 3060824269, 2874696207, 2686543551, 2496285375, 2303832978,
  2109087474, 1911942911, 1712267717, 1509920331, 1304737882, 1096529762, 885072017, 670090838, 451250866, 228124471,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 570 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 440 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99429975 100200750 1000000 tailC_130_1024 440 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 294259159848 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    294259159848 * 770775 ^ 100 ≤ 2 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 570, (runPrimalTours 570 130 1024 100 (gsInitList180 570)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 570) (b := 130) (epsP := 1024) (s_sub_b := 440) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99429975) (bp := 100200750) (p := 770775) (q := 1000000)
    (D := 1000000000) (A := 294259159848) (B := 2) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 570 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 401) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 570 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 400) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 570 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 399) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 570 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 398) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 570 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 398) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 570 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 570 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 570 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 570 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 570 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 570 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 570 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 570 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 169864065 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 570 W14_D_FIN W14_EPS_172 (runCone 570 w14OuterCone c172_out) = 169864065 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 169864065 D24 (1579603 * 1579603) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 570 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 570 570 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 570 570 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 570, (gsSchedUQ24_180 570 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 570 w14OuterStages = (runPrimalTours 570 172 W14_EPS_172 21 (runPrimalTours 570 171 W14_EPS_172 3 (runPrimalTours 570 170 W14_EPS_172 5 (runPrimalTours 570 169 W14_EPS_172 2 (runPrimalTours 570 130 W14_EPS_PRE 100 (gsInitList180 570)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 570 w14OuterStages = (runPrimalTours 570 172 44000 21 (runPrimalTours 570 171 44000 3 (runPrimalTours 570 170 44000 5 (runPrimalTours 570 169 44000 2 (runPrimalTours 570 130 1024 100 (gsInitList180 570)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 570, (runPrimalTours 570 169 44000 2 (runPrimalTours 570 130 1024 100 (gsInitList180 570))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 570, (runPrimalTours 570 170 44000 5 (runPrimalTours 570 169 44000 2 (runPrimalTours 570 130 1024 100 (gsInitList180 570)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 570, (runPrimalTours 570 171 44000 3 (runPrimalTours 570 170 44000 5 (runPrimalTours 570 169 44000 2 (runPrimalTours 570 130 1024 100 (gsInitList180 570))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 570 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 570) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 570) (le_refl 570)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 570) (le_refl 570)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 169864065 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 570 W14_D_FIN W14_EPS_172
            (runCone 570 w14OuterCone (gsSchedUQ24_180 570 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 570 W14_D_FIN W14_EPS_172 (runCone 570 w14OuterCone c172_out) := hmono_n
      _ = 169864065 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((169864065 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1579603 * 1579603 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
