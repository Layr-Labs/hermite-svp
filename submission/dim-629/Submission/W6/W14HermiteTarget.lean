import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 629` Hermite Multiplier (`gamma = 2646122 / 10000 = 264.612200`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x5 -> 171x2 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `187175521` (`gamma_exact = 264.612163 <= 264.612200`).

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
def W14_GAMMA_NUM : Nat := 2646122
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 5 W14_EPS_172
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
[0, 1586257664, 3167463552, 4743617664, 6314720000, 7880770560, 9441769344, 10997716352, 12548611584, 14094455040,
  15635246720, 17170986624, 18701674752, 20227311104, 21747895680, 23263428480, 24773909504, 26279338752, 27779716224, 29275041920,
  30765315840, 32250537984, 33730708352, 35205826944, 36675893760, 38140908800, 39600872064, 41055783552, 42505643264, 43950451200,
  45390207360, 46824911744, 48254564352, 49679165184, 51098714240, 52513211520, 53922657024, 55327050752, 56726392704, 58120682880,
  59509921280, 60894107904, 62273242752, 63647325824, 65016357120, 66380336640, 67739264384, 69093140352, 70441964544, 71785736960,
  73124457600, 74458126464, 75786743552, 77110308864, 78428822400, 79742284160, 81050694144, 82354052352, 83652358784, 84945613440,
  86233816320, 87516967424, 88795066752, 90068114304, 91336110080, 92599054080, 93856946304, 95109786752, 96357575424, 97600312320,
  98837997440, 100070630784, 101298212352, 102520742144, 103738220160, 104950646400, 106158020864, 107360343552, 108557614464, 109749833600,
  110937000960, 112119116544, 113296180352, 114468192384, 115635152640, 116797061120, 117953917824, 119105722752, 120252475904, 121394177280,
  122530826880, 123662424704, 124788970752, 125910465024, 127026907520, 128138298240, 129244637184, 130345924352, 131442159744, 132533343360,
  133619475200, 134700555264, 135776583552, 136847560064, 137913484800, 138974357760, 140030178944, 141080948352, 142126665984, 143167331840,
  144202945920, 145233508224, 146259018752, 147279477504, 148294884480, 149305239680, 150310543104, 151310794752, 152305994624, 153296142720,
  154281239040, 155261283584, 156236276352, 157206217344, 158171106560, 159130944000, 160085729664, 161035463552, 161980145664, 162919776000,
  163854354560, 164783881344, 165708356352, 166627779584, 167542151040, 168451470720, 169355738624, 170254954752, 171149119104, 172038231680,
  172922292480, 173801301504, 174675258752, 175544164224, 176408017920, 177266819840, 178120569984, 178969268352, 179812914944, 180651509760,
  181485052800, 182313544064, 183136983552, 183955371264, 184768707200, 185576991360, 186380223744, 187178404352, 187971533184, 188759610240,
  189542635520, 190320609024, 191093530752, 191861400704, 192624218880, 193381985280, 194134699904, 194882362752, 195624973824, 196362533120,
  197095040640, 197822496384, 198544900352, 199262252544, 199974552960, 200681801600, 201383998464, 202081143552, 202773236864, 203460278400,
  204142268160, 204819206144, 205491092352, 206157926784, 206819709440, 207476440320, 208128119424, 208774746752, 209416322304, 210052846080,
  210684318080, 211310738304, 211932106752, 212548423424, 213159688320, 213765901440, 214367062784, 214963172352, 215554230144, 216140236160,
  216721190400, 217297092864, 217867943552, 218433742464, 218994489600, 219550184960, 220100828544, 220646420352, 221186960384, 221722448640,
  222252885120, 222778269824, 223298602752, 223813883904, 224324113280, 224829290880, 225329416704, 225824490752, 226314513024, 226799483520,
  227279402240, 227754269184, 228224084352, 228688847744, 229148559360, 229603219200, 230052827264, 230497383552, 230936888064, 231371340800,
  231800741760, 232225090944, 232644388352, 233058633984, 233467827840, 233871969920, 234271060224, 234665098752, 235054085504, 235438020480,
  235816903680, 236190735104, 236559514752, 236923242624, 237281918720, 237635543040, 237984115584, 238327636352, 238666105344, 238999522560,
  239327888000, 239651201664, 239969463552, 240282673664, 240590832000, 240893938560, 241191993344, 241484996352, 241772947584, 242055847040,
  242333694720, 242606490624, 242874234752, 243136927104, 243394567680, 243647156480, 243894693504, 244137178752, 244374612224, 244606993920,
  244834323840, 245056601984, 245273828352, 245486002944, 245693125760, 245895196800, 246092216064, 246284183552, 246471099264, 246652963200,
  246829775360, 247001535744, 247168244352, 247329901184, 247486506240, 247638059520, 247784561024, 247926010752, 248062408704, 248193754880,
  248320049280, 248441291904, 248557482752, 248668621824, 248774709120, 248875744640, 248971728384, 249062660352, 249148540544, 249229368960,
  249305145600, 249375870464, 249441543552, 249502164864, 249557734400, 249608252160, 249653718144, 249694132352, 249729494784, 249759805440,
  249785064320, 249805271424, 249820426752, 249830530304, 249835582080, 249835582080, 249830530304, 249820426752, 249805271424, 249785064320,
  249759805440, 249729494784, 249694132352, 249653718144, 249608252160, 249557734400, 249502164864, 249441543552, 249375870464, 249305145600,
  249229368960, 249148540544, 249062660352, 248971728384, 248875744640, 248774709120, 248668621824, 248557482752, 248441291904, 248320049280,
  248193754880, 248062408704, 247926010752, 247784561024, 247638059520, 247486506240, 247329901184, 247168244352, 247001535744, 246829775360,
  246652963200, 246471099264, 246284183552, 246092216064, 245895196800, 245693125760, 245486002944, 245273828352, 245056601984, 244834323840,
  244606993920, 244374612224, 244137178752, 243894693504, 243647156480, 243394567680, 243136927104, 242874234752, 242606490624, 242333694720,
  242055847040, 241772947584, 241484996352, 241191993344, 240893938560, 240590832000, 240282673664, 239969463552, 239651201664, 239327888000,
  238999522560, 238666105344, 238327636352, 237984115584, 237635543040, 237281918720, 236923242624, 236559514752, 236190735104, 235816903680,
  235438020480, 235054085504, 234665098752, 234271060224, 233871969920, 233467827840, 233058633984, 232644388352, 232225090944, 231800741760,
  231371340800, 230936888064, 230497383552, 230052827264, 229603219200, 229148559360, 228688847744, 228224084352, 227754269184, 227279402240,
  226799483520, 226314513024, 225824490752, 225329416704, 224829290880, 224324113280, 223813883904, 223298602752, 222778269824, 222252885120,
  221722448640, 221186960384, 220646420352, 220100828544, 219550184960, 218994489600, 218433742464, 217867943552, 217297092864, 216721190400,
  216140236160, 215554230144, 214963172352, 214367062784, 213765901440, 213159688320, 212548423424, 211932106752, 211310738304, 210684318080,
  210052846080, 209416322304, 208774746752, 208128119424, 207476440320, 206819709440, 206157926784, 205491092352, 204819206144, 204142268160,
  203460278400, 202773236864, 202081143552, 201383998464, 200681801600, 199974552960, 199262252544, 198544900352, 197822496384, 197095040640,
  196362533120, 195624973824, 194882362752, 194134699904, 193381985280, 192624218880, 191861400704, 191093530752, 190320609024, 189542635520,
  188759610240, 187971533184, 187178404352, 186380223744, 185576991360, 184768707200, 183955371264, 183136983552, 182313544064, 181485052800,
  180651509760, 179812914944, 178969268352, 178120569984, 177266819840, 176408017920, 175544164224, 174675258752, 173801301504, 172922292480,
  172038231680, 171149119104, 170254954752, 169355738624, 168451470720, 167542151040, 166627779584, 165708356352, 164783881344, 163854354560,
  162919776000, 161980145664, 161035463552, 160085729664, 159130944000, 158171106560, 157206217344, 156236276352, 155261283584, 154281239040,
  153296142720, 152305994624, 151310794752, 150310543104, 149305239680, 148294884480, 147279477504, 146259018752, 145233508224, 144202945920,
  143167331840, 142126665984, 141080948352, 140030178944, 138974357760, 137913484800, 136847560064, 135776583552, 134700555264, 133619475200,
  132533343360, 131442159744, 130345924352, 129244637184, 128138298240, 127026907520, 125910465024, 124788970752, 123662424704, 122530826880,
  121394177280, 120252475904, 119105722752, 117953917824, 116797061120, 115635152640, 114468192384, 113296180352, 112119116544, 110937000960,
  109749833600, 108557614464, 107360343552, 106158020864, 104950646400, 103738220160, 102520742144, 101298212352, 100070630784, 98837997440,
  97600312320, 96357575424, 95109786752, 93856946304, 92599054080, 91336110080, 90068114304, 88795066752, 87516967424, 86233816320,
  84945613440, 83652358784, 82354052352, 81050694144, 79742284160, 78428822400, 77110308864, 75786743552, 74458126464, 73124457600,
  71785736960, 70441964544, 69093140352, 67739264384, 66380336640, 65016357120, 63647325824, 62273242752, 60894107904, 59509921280,
  58120682880, 56726392704, 55327050752, 53922657024, 52513211520, 51098714240, 49679165184, 48254564352, 46824911744, 45390207360,
  43950451200, 42505643264, 41055783552, 39600872064, 38140908800, 36675893760, 35205826944, 33730708352, 32250537984, 30765315840,
  29275041920, 27779716224, 26279338752, 24773909504, 23263428480, 21747895680, 20227311104, 18701674752, 17170986624, 15635246720,
  14094455040, 12548611584, 10997716352, 9441769344, 7880770560, 6314720000, 4743617664, 3167463552, 1586257664, 0]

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
[0, 226832349, 452945219, 678338609, 903012516, 1126966939, 1350201875, 1572717321, 1794513276, 2015589736,
  2235946699, 2455584162, 2674502122, 2892700575, 3110179519, 3326938951, 3542978867, 3758299265, 3972900141, 4186781491,
  4399943313, 4612385603, 4824108358, 5035111574, 5245395248, 5454959378, 5663803960, 5871928991, 6079334468, 6286020388,
  6491986748, 6697233546, 6901760779, 7105568445, 7308656541, 7511025065, 7712674016, 7913603391, 8113813189, 8313303409,
  8512074049, 8710125108, 8907456586, 9104068482, 9299960796, 9495133527, 9689586676, 9883320243, 10076334228, 10268628633,
  10460203459, 10651058707, 10841194379, 11030610477, 11219307003, 11407283960, 11594541351, 11781079178, 11966897445, 12151996156,
  12336375315, 12520034926, 12702974993, 12885195521, 13066696516, 13247477982, 13427539925, 13606882351, 13785505266, 13963408676,
  14140592588, 14317057008, 14492801944, 14667827402, 14842133390, 15015719915, 15188586985, 15360734607, 15532162789, 15702871540,
  15872860867, 16042130778, 16210681281, 16378512385, 16545624097, 16712016426, 16877689379, 17042642964, 17206877189, 17370392062,
  17533187590, 17695263780, 17856620639, 18017258174, 18177176391, 18336375295, 18494854892, 18652615187, 18809656185, 18965977889,
  19121580302, 19276463427, 19430627265, 19584071817, 19736797083, 19888803063, 20040089754, 20190657152, 20340505254, 20489634053,
  20638043543, 20785733715, 20932704558, 21078956061, 21224488210, 21369300990, 21513394384, 21656768375, 21799422944, 21941358072,
  22082573738, 22223069922, 22362846602, 22501903756, 22640241362, 22777859398, 22914757841, 23050936669, 23186395860, 23321135391,
  23455155240, 23588455386, 23721035807, 23852896483, 23984037395, 24114458522, 24244159846, 24373141350, 24501403016, 24628944828,
  24755766772, 24881868833, 25007250998, 25131913256, 25255855596, 25379078008, 25501580484, 25623363017, 25744425601, 25864768232,
  25984390907, 26103293624, 26221476382, 26338939183, 26455682030, 26571704926, 26687007877, 26801590890, 26915453974, 27028597139,
  27141020397, 27252723761, 27363707245, 27473970866, 27583514641, 27692338590, 27800442733, 27907827092, 28014491690, 28120436551,
  28225661702, 28330167169, 28433952981, 28537019167, 28639365758, 28740992785, 28841900281, 28942088280, 29041556816, 29140305924,
  29238335641, 29335646003, 29432237048, 29528108814, 29623261339, 29717694662, 29811408823, 29904403862, 29996679818, 30088236731,
  30179074641, 30269193588, 30358593612, 30447274752, 30535237047, 30622480535, 30709005254, 30794811241, 30879898532, 30964267163,
  31047917168, 31130848579, 31213061428, 31294555746, 31375331560, 31455388897, 31534727782, 31613348236, 31691250281, 31768433933,
  31844899208, 31920646118, 31995674672, 32069984877, 32143576734, 32216450243, 32288605399, 32360042193, 32430760611, 32500760636,
  32570042245, 32638605411, 32706450100, 32773576273, 32839983886, 32905672888, 32970643220, 33034894818, 33098427610, 33161241516,
  33223336448, 33284712308, 33345368991, 33405306380, 33464524349, 33523022761, 33580801467, 33637860305, 33694199101, 33749817666,
  33804715797, 33858893272, 33912349854, 33965085322, 34017099475, 34068392127, 34118963111, 34168812274, 34217939479, 34266344610,
  34314027562, 34360988244, 34407226580, 34452742508, 34497535979, 34541606958, 34584955423, 34627581363, 34669484781, 34710665691,
  34751124117, 34790860096, 34829873674, 34868164908, 34905733865, 34942580620, 34978705258, 35014107873, 35048788567, 35082747450,
  35115984640, 35148500261, 35180294445, 35211367330, 35241719061, 35271349789, 35300259669, 35328448862, 35355917534, 35382665855,
  35408693999, 35434002145, 35458590473, 35482459174, 35505608449, 35528038502, 35549749538, 35570741762, 35591015380, 35610570598,
  35629407622, 35647526658, 35664927915, 35681611601, 35697577921, 35712827080, 35727359278, 35741174713, 35754273579, 35766656068,
  35778322368, 35789272661, 35799507125, 35809025934, 35817829256, 35825917253, 35833290081, 35839947890, 35845890826, 35851119028,
  35855632628, 35859431747, 35862516500, 35864886990, 35866543313, 35867485553, 35867713785, 35867228072, 35866028465, 35864115004,
  35861487717, 35858146618, 35854091708, 35849322975, 35843840393, 35837643920, 35830733498, 35823109052, 35814770491, 35805717706,
  35795950570, 35785468937, 35774272642, 35762361498, 35749735298, 35736393813, 35722336791, 35707563957, 35692075011, 35675869628,
  35658947455, 35641308112, 35622951192, 35603876256, 35584082837, 35563570434, 35542338513, 35520386505, 35497713804, 35474319765,
  35450203704, 35425364894, 35399802563, 35373515895, 35346504024, 35318766033, 35290300951, 35261107750, 35231185340, 35200532568,
  35169148211, 35137030974, 35104179482, 35070592275, 35036267803, 35001204414, 34965400347, 34928853721, 34891562519, 34853524571,
  34814737533, 34775198850, 34734910646, 34693875088, 34652094224, 34609569940, 34566304170, 34522298809, 34477556436, 34432078269,
  34385866135, 34338921823, 34291247085, 34242843636, 34193713153, 34143857277, 34093277610, 34041975671, 33989952989, 33937211054,
  33883751318, 33829575196, 33774684065, 33719079216, 33662761950, 33605733529, 33547995177, 33489548080, 33430393335, 33370532050,
  33309965294, 33248694097, 33186719450, 33124042303, 33060663566, 32996584110, 32931804711, 32866326159, 32800149203, 32733274550,
  32665702866, 32597434775, 32528471533, 32458814914, 32388465283, 32317423075, 32245688566, 32173261989, 32100143649, 32026333687,
  31951832198, 31876639963, 31800756976, 31724183186, 31646918494, 31568962750, 31490315757, 31410977268, 31330947116, 31250224949,
  31168810365, 31086702907, 31003902204, 30920407689, 30836218740, 30751334823, 30665755199, 30579479515, 30492507060, 30404836910,
  30316468079, 30227399518, 30137630113, 30047158844, 29955984460, 29864105642, 29771520999, 29678229067, 29584228481, 29489517625,
  29394094803, 29297958240, 29201106340, 29103537297, 29005248814, 28906238925, 28806505474, 28706046038, 28604858411, 28502939940,
  28400288266, 28296900476, 28192773842, 28087905435, 27982292190, 27875930941, 27768818362, 27660950954, 27552325102, 27442937036,
  27332782826, 27221858391, 27110159431, 26997681650, 26884420358, 26770370657, 26655527428, 26539885317, 26423438717, 26306181759,
  26188108283, 26069211828, 25949485602, 25828922546, 25707515105, 25585255305, 25462134717, 25338144413, 25213274912, 25087516127,
  24960857288, 24833286898, 24704792539, 24575360805, 24444977145, 24313625662, 24181288870, 24047947328, 23913579192, 23778159551,
  23641658709, 23504682218, 23367238002, 23229312680, 23090887269, 22951969710, 22812557123, 22672740202, 22532344648, 22391450746,
  22250055485, 22108155811, 21965748630, 21822830803, 21679399149, 21535450441, 21390975504, 21245976926, 21100451339, 20954395325,
  20807805418, 20660678097, 20513003601, 20364784501, 20216017117, 20066697723, 19916822511, 19766381159, 19615376226, 19463803748,
  19311659669, 19158939881, 19005640209, 18851756409, 18697284166, 18542212165, 18386542879, 18230271770, 18073394220, 17915905528,
  17757800913, 17599163281, 17440061010, 17280312761, 17119928147, 16958886889, 16797183487, 16634827728, 16471798524, 16308090081,
  16143791516, 15978801637, 15813114263, 15646723118, 15479621765, 15311803648, 15143262089, 14974007386, 14804015377, 14633278940,
  14461790758, 14289561387, 14116565147, 13942794247, 13768259396, 13592933656, 13416866220, 13240010229, 13062337427, 12883838809,
  12704505098, 12524326797, 12343315016, 12161438843, 11978687998, 11795051939, 11610519787, 11425102852, 11238767121, 11051500738,
  10863291514, 10674161191, 10484080618, 10292984413, 10100913125, 9907840280, 9713728764, 9518604437, 9322407137, 9125172290,
  8926825499, 8727387966, 8526830899, 8325133475, 8122279785, 7918245555, 7713005307, 7506540145, 7298826434, 7089839674,
  6879556141, 6667943525, 6454997788, 6240663600, 6024909132, 5807700826, 5589002948, 5368777303, 5146984111, 4923579818,
  4698518998, 4471752312, 4243238313, 4012905139, 3780690990, 3546528838, 3310345162, 3072059272, 2831582742, 2588817011,
  2343656519, 2095970171, 1845617003, 1592434911, 1336234311, 1076792681, 813838361, 547039572, 275975849, 0]

private def eVec130 : List Nat :=
[0, 6875314, 13735310, 20579843, 27408769, 34221945, 41019229, 47800479, 54565553, 61314311,
  68046613, 74762321, 81461296, 88143401, 94808499, 101456455, 108087132, 114700397, 121296116, 127874155,
  134434384, 140976669, 147500881, 154006889, 160494565, 166963780, 173414406, 179846317, 186259386, 192653487,
  199028498, 205384293, 211720750, 218037746, 224335161, 230612872, 236870762, 243108709, 249326597, 255524308,
  261701724, 267858730, 273995212, 280111053, 286206142, 292280365, 298333610, 304365766, 310376723, 316366371,
  322334601, 328281306, 334206379, 340109712, 345991201, 351850741, 357688228, 363503558, 369296630, 375067342,
  380815594, 386541284, 392244316, 397924589, 403582007, 409216474, 414827892, 420416168, 425981208, 431522917,
  437041203, 442535975, 448007142, 453454613, 458878300, 464278113, 469653966, 475005771, 480333442, 485636894,
  490916043, 496170805, 501401098, 506606839, 511787947, 516944342, 522075945, 527182676, 532264458, 537321214,
  542352867, 547359343, 552340565, 557296461, 562226958, 567131983, 572011464, 576865332, 581693516, 586495947,
  591272557, 596023279, 600748046, 605446792, 610119452, 614765962, 619386259, 623980279, 628547962, 633089245,
  637604069, 642092374, 646554102, 650989194, 655397593, 659779244, 664134090, 668462076, 672763150, 677037257,
  681284346, 685504365, 689697262, 693862989, 698001497, 702112736, 706196661, 710253223, 714282378, 718284080,
  722258286, 726204951, 730124035, 734015495, 737879290, 741715381, 745523728, 749304294, 753057040, 756781931,
  760478931, 764148004, 767789117, 771402237, 774987331, 778544368, 782073316, 785574147, 789046832, 792491341,
  795907647, 799295725, 802655548, 805987092, 809290333, 812565246, 815811811, 819030005, 822219807, 825381198,
  828514158, 831618670, 834694715, 837742277, 840761340, 843751889, 846713910, 849647389, 852552313, 855428670,
  858276450, 861095641, 863886235, 866648223, 869381596, 872086347, 874762470, 877409959, 880028809, 882619016,
  885180576, 887713487, 890217747, 892693354, 895140308, 897558610, 899948260, 902309259, 904641611, 906945319,
  909220386, 911466817, 913684617, 915873793, 918034351, 920166298, 922269642, 924344393, 926390559, 928408151,
  930397180, 932357657, 934289593, 936193003, 938067900, 939914296, 941732208, 943521651, 945282641, 947015193,
  948719327, 950395058, 952042407, 953661393, 955252034, 956814352, 958348366, 959854100, 961331575, 962780814,
  964201840, 965594677, 966959349, 968295883, 969604302, 970884634, 972136905, 973361142, 974557374, 975725628,
  976865934, 977978321, 979062819, 980119458, 981148270, 982149286, 983122537, 984068058, 984985880, 985876037,
  986738563, 987573493, 988380862, 989160706, 989913061, 990637967, 991335462, 992005586, 992648382, 993263891,
  993852156, 994413222, 994947133, 995453936, 995933678, 996386407, 996812170, 997211019, 997583002, 997928172,
  998246579, 998538278, 998803321, 999041763, 999253659, 999439064, 999598036, 999730630, 999836906, 999916921,
  999970735, 999998408, 1000000000, 999975572, 999925186, 999848904, 999746789, 999618904, 999465313, 999286082,
  999081274, 998850956, 998595193, 998314052, 998007601, 997675906, 997319035, 996937057, 996530042, 996098057,
  995641173, 995159460, 994652988, 994121828, 993566052, 992985731, 992380937, 991751742, 991098219, 990420442,
  989718482, 988992415, 988242313, 987468251, 986670303, 985848545, 985003051, 984133896, 983241156, 982324907,
  981385225, 980422185, 979435865, 978426341, 977393689, 976337987, 975259312, 974157741, 973033352, 971886222,
  970716430, 969524053, 968309169, 967071858, 965812196, 964530264, 963226138, 961899899, 960551624, 959181394,
  957789286, 956375381, 954939756, 953482492, 952003668, 950503364, 948981657, 947438629, 945874359, 944288926,
  942682410, 941054890, 939406447, 937737159, 936047107, 934336370, 932605028, 930853161, 929080848, 927288169,
  925475204, 923642032, 921788732, 919915386, 918022071, 916108868, 914175856, 912223115, 910250723, 908258761,
  906247306, 904216440, 902166240, 900096787, 898008158, 895900433, 893773690, 891628009, 889463468, 887280146,
  885078120, 882857471, 880618340, 878360870, 876085202, 873791476, 871479831, 869150404, 866803334, 864438754,
  862056801, 859657607, 857241305, 854808027, 852357904, 849891064, 847407637, 844907750, 842391530, 839859102,
  837310592, 834746122, 832165816, 829569795, 826958180, 824331092, 821688649, 819030969, 816358170, 813670368,
  810967678, 808250214, 805518092, 802771422, 800010318, 797234889, 794445247, 791641501, 788823758, 785992128,
  783146716, 780287629, 777414972, 774528849, 771629364, 768716619, 765790717, 762851759, 759899845, 756935075,
  753957547, 750967361, 747964613, 744949400, 741921818, 738881961, 735829925, 732765804, 729689689, 726601673,
  723501848, 720390305, 717267134, 714132424, 710986264, 707828743, 704659946, 701479962, 698288876, 695086774,
  691873741, 688649860, 685415214, 682169888, 678913962, 675647519, 672370640, 669083404, 665785891, 662478180,
  659160351, 655832480, 652494645, 649146922, 645789388, 642422118, 639045187, 635658670, 632262639, 628857168,
  625442331, 622018198, 618584841, 615142332, 611690741, 608230137, 604760590, 601282168, 597794941, 594298975,
  590794339, 587281097, 583759318, 580229066, 576690407, 573143405, 569588125, 566024630, 562452983, 558873247,
  555285485, 551689757, 548086126, 544474652, 540855396, 537228417, 533593774, 529951527, 526301735, 522644454,
  518979743, 515307660, 511628260, 507941600, 504247735, 500546722, 496838615, 493123469, 489401338, 485672275,
  481936335, 478200395, 474464455, 470728515, 466992575, 463256635, 459520695, 455784755, 452048815, 448312875,
  444576935, 440840995, 437105055, 433369115, 429633175, 425897235, 422161295, 418425355, 414689415, 410953475,
  407217535, 403481595, 399745655, 396009715, 392273775, 388537835, 384801895, 381065955, 377330015, 373594075,
  369858135, 366122195, 362386255, 358650315, 354914375, 351178435, 347442495, 343706555, 339970615, 336234675,
  332498735, 328762795, 325026855, 321290915, 317554975, 313819035, 310083095, 306347155, 302611215, 298875275,
  295139335, 291403395, 287667455, 283931515, 280195575, 276459634, 272723693, 268987752, 265251811, 261515870,
  257779929, 254043988, 250308047, 246572106, 242836165, 239100224, 235364283, 231628342, 227892401, 224156460,
  220420519, 216684578, 212948637, 209212696, 205476755, 201740814, 198004873, 194268932, 190532991, 186797050,
  183061109, 179325168, 175589227, 171853286, 168117345, 164381404, 160645463, 156909522, 153173581, 149437640,
  145701699, 141965758, 138229817, 134493876, 130757935, 127021994, 123286053, 119550112, 115814171, 112078230,
  108342289, 104606348, 100870407, 97134466, 93398525, 89662584, 85926643, 82190702, 78454761, 74718820,
  70982879, 67246938, 63510997, 59775056, 56039115, 52303174, 48567233, 44831292, 41095351, 37359410,
  33623469, 29887528, 26151587, 22415646, 18679705, 14943764, 11207823, 7471882, 3735941, 0]

private def u130 : List Nat :=
[0, 226832350, 452945220, 678338610, 903012517, 1126966940, 1350201876, 1572717322, 1794513277, 2015589737,
  2235946700, 2455584163, 2674502123, 2892700576, 3110179520, 3326938952, 3542978868, 3758299266, 3972900142, 4186781492,
  4399943314, 4612385604, 4824108359, 5035111575, 5245395249, 5454959379, 5663803961, 5871928992, 6079334469, 6286020389,
  6491986749, 6697233547, 6901760780, 7105568446, 7308656542, 7511025066, 7712674017, 7913603392, 8113813190, 8313303410,
  8512074050, 8710125109, 8907456587, 9104068483, 9299960797, 9495133528, 9689586677, 9883320244, 10076334229, 10268628634,
  10460203460, 10651058708, 10841194381, 11030610479, 11219307005, 11407283962, 11594541353, 11781079180, 11966897447, 12151996158,
  12336375317, 12520034928, 12702974995, 12885195523, 13066696518, 13247477984, 13427539927, 13606882353, 13785505268, 13963408678,
  14140592590, 14317057010, 14492801946, 14667827404, 14842133392, 15015719917, 15188586987, 15360734609, 15532162791, 15702871542,
  15872860869, 16042130780, 16210681283, 16378512387, 16545624099, 16712016428, 16877689381, 17042642966, 17206877191, 17370392064,
  17533187592, 17695263782, 17856620641, 18017258176, 18177176393, 18336375297, 18494854894, 18652615189, 18809656187, 18965977891,
  19121580304, 19276463429, 19430627267, 19584071819, 19736797085, 19888803065, 20040089756, 20190657154, 20340505256, 20489634055,
  20638043545, 20785733717, 20932704560, 21078956063, 21224488212, 21369300992, 21513394386, 21656768378, 21799422947, 21941358075,
  22082573741, 22223069925, 22362846605, 22501903759, 22640241365, 22777859401, 22914757844, 23050936672, 23186395863, 23321135394,
  23455155243, 23588455389, 23721035810, 23852896486, 23984037398, 24114458525, 24244159849, 24373141353, 24501403019, 24628944831,
  24755766775, 24881868836, 25007251001, 25131913259, 25255855599, 25379078011, 25501580487, 25623363020, 25744425604, 25864768235,
  25984390910, 26103293627, 26221476385, 26338939186, 26455682033, 26571704929, 26687007880, 26801590893, 26915453977, 27028597142,
  27141020400, 27252723764, 27363707248, 27473970869, 27583514644, 27692338593, 27800442736, 27907827095, 28014491693, 28120436554,
  28225661705, 28330167172, 28433952984, 28537019170, 28639365761, 28740992788, 28841900284, 28942088283, 29041556819, 29140305927,
  29238335644, 29335646006, 29432237051, 29528108817, 29623261342, 29717694665, 29811408826, 29904403865, 29996679821, 30088236734,
  30179074644, 30269193591, 30358593615, 30447274755, 30535237050, 30622480538, 30709005257, 30794811244, 30879898535, 30964267166,
  31047917171, 31130848582, 31213061431, 31294555749, 31375331563, 31455388900, 31534727785, 31613348239, 31691250284, 31768433936,
  31844899211, 31920646121, 31995674675, 32069984880, 32143576737, 32216450246, 32288605402, 32360042196, 32430760614, 32500760639,
  32570042248, 32638605414, 32706450103, 32773576276, 32839983889, 32905672891, 32970643223, 33034894821, 33098427613, 33161241519,
  33223336451, 33284712311, 33345368994, 33405306383, 33464524352, 33523022764, 33580801470, 33637860308, 33694199104, 33749817669,
  33804715800, 33858893275, 33912349857, 33965085325, 34017099478, 34068392130, 34118963114, 34168812277, 34217939482, 34266344613,
  34314027565, 34360988247, 34407226583, 34452742511, 34497535982, 34541606961, 34584955426, 34627581366, 34669484784, 34710665694,
  34751124120, 34790860099, 34829873677, 34868164911, 34905733868, 34942580623, 34978705261, 35014107876, 35048788570, 35082747453,
  35115984643, 35148500264, 35180294448, 35211367333, 35241719064, 35271349792, 35300259672, 35328448865, 35355917537, 35382665858,
  35408694002, 35434002148, 35458590476, 35482459177, 35505608452, 35528038505, 35549749541, 35570741765, 35591015383, 35610570601,
  35629407625, 35647526661, 35664927918, 35681611604, 35697577924, 35712827083, 35727359281, 35741174716, 35754273582, 35766656071,
  35778322371, 35789272664, 35799507128, 35809025937, 35817829259, 35825917256, 35833290084, 35839947893, 35845890829, 35851119031,
  35855632631, 35859431750, 35862516503, 35864886993, 35866543316, 35867485556, 35867713788, 35867228075, 35866028468, 35864115007,
  35861487720, 35858146621, 35854091711, 35849322978, 35843840396, 35837643923, 35830733501, 35823109055, 35814770494, 35805717709,
  35795950573, 35785468940, 35774272645, 35762361501, 35749735301, 35736393816, 35722336794, 35707563960, 35692075014, 35675869631,
  35658947458, 35641308115, 35622951195, 35603876259, 35584082840, 35563570437, 35542338516, 35520386508, 35497713807, 35474319768,
  35450203707, 35425364897, 35399802566, 35373515898, 35346504027, 35318766036, 35290300954, 35261107753, 35231185343, 35200532571,
  35169148214, 35137030977, 35104179485, 35070592278, 35036267806, 35001204417, 34965400350, 34928853724, 34891562522, 34853524574,
  34814737536, 34775198853, 34734910649, 34693875091, 34652094227, 34609569943, 34566304173, 34522298812, 34477556439, 34432078272,
  34385866138, 34338921826, 34291247088, 34242843639, 34193713156, 34143857280, 34093277613, 34041975674, 33989952992, 33937211057,
  33883751321, 33829575199, 33774684068, 33719079219, 33662761953, 33605733532, 33547995180, 33489548083, 33430393338, 33370532053,
  33309965297, 33248694100, 33186719453, 33124042306, 33060663569, 32996584113, 32931804714, 32866326162, 32800149206, 32733274553,
  32665702869, 32597434778, 32528471536, 32458814917, 32388465286, 32317423078, 32245688569, 32173261992, 32100143652, 32026333690,
  31951832201, 31876639966, 31800756979, 31724183189, 31646918497, 31568962753, 31490315760, 31410977271, 31330947119, 31250224952,
  31168810368, 31086702910, 31003902207, 30920407692, 30836218743, 30751334826, 30665755202, 30579479518, 30492507063, 30404836913,
  30316468082, 30227399521, 30137630116, 30047158847, 29955984463, 29864105645, 29771521002, 29678229070, 29584228483, 29489517627,
  29394094805, 29297958242, 29201106342, 29103537299, 29005248816, 28906238927, 28806505476, 28706046040, 28604858413, 28502939942,
  28400288268, 28296900478, 28192773844, 28087905437, 27982292192, 27875930943, 27768818364, 27660950956, 27552325104, 27442937038,
  27332782828, 27221858393, 27110159433, 26997681652, 26884420360, 26770370659, 26655527430, 26539885319, 26423438719, 26306181761,
  26188108285, 26069211830, 25949485604, 25828922548, 25707515107, 25585255307, 25462134719, 25338144415, 25213274914, 25087516129,
  24960857290, 24833286900, 24704792541, 24575360807, 24444977147, 24313625664, 24181288872, 24047947330, 23913579194, 23778159553,
  23641658711, 23504682220, 23367238004, 23229312682, 23090887271, 22951969712, 22812557125, 22672740204, 22532344650, 22391450748,
  22250055487, 22108155813, 21965748632, 21822830805, 21679399151, 21535450443, 21390975506, 21245976928, 21100451341, 20954395327,
  20807805420, 20660678099, 20513003603, 20364784503, 20216017119, 20066697725, 19916822513, 19766381161, 19615376228, 19463803750,
  19311659671, 19158939883, 19005640211, 18851756411, 18697284168, 18542212167, 18386542881, 18230271772, 18073394222, 17915905530,
  17757800914, 17599163282, 17440061011, 17280312762, 17119928148, 16958886890, 16797183488, 16634827729, 16471798525, 16308090082,
  16143791517, 15978801638, 15813114264, 15646723119, 15479621766, 15311803649, 15143262090, 14974007387, 14804015378, 14633278941,
  14461790759, 14289561388, 14116565148, 13942794248, 13768259397, 13592933657, 13416866221, 13240010230, 13062337428, 12883838810,
  12704505099, 12524326798, 12343315017, 12161438844, 11978687999, 11795051940, 11610519788, 11425102853, 11238767122, 11051500739,
  10863291515, 10674161192, 10484080619, 10292984414, 10100913126, 9907840281, 9713728765, 9518604438, 9322407138, 9125172291,
  8926825500, 8727387967, 8526830900, 8325133476, 8122279786, 7918245556, 7713005308, 7506540146, 7298826435, 7089839675,
  6879556142, 6667943526, 6454997789, 6240663601, 6024909133, 5807700827, 5589002949, 5368777304, 5146984112, 4923579819,
  4698518999, 4471752313, 4243238314, 4012905140, 3780690991, 3546528839, 3310345163, 3072059273, 2831582743, 2588817012,
  2343656520, 2095970172, 1845617004, 1592434912, 1336234312, 1076792682, 813838362, 547039573, 275975850, 0]

private def c169_out : List Nat :=
[0, 205284868, 409933841, 613946628, 817322938, 1020062480, 1222164965, 1423630102, 1624457603, 1824647180,
  2024198544, 2223111409, 2421385488, 2619020496, 2816016148, 3012372160, 3208088249, 3403164133, 3597599531, 3791394162,
  3984547748, 4177060010, 4368930671, 4560159455, 4750746088, 4940690295, 5129991804, 5318650344, 5506665645, 5694037438,
  5880765455, 6066849430, 6252289097, 6437084193, 6621234456, 6804739624, 6987599437, 7169813637, 7351381967, 7532304171,
  7712579995, 7892209186, 8071191492, 8249526664, 8427214452, 8604254610, 8780646891, 8956391051, 9131486847, 9305934037,
  9479732381, 9652881639, 9825381574, 9997231950, 10168432531, 10338983084, 10508883376, 10678133177, 10846732256, 11014680384,
  11181977334, 11348622879, 11514616794, 11679958854, 11844648837, 12008686521, 12172071684, 12334804107, 12496883570, 12658309856,
  12819082747, 12979202027, 13138667480, 13297478891, 13455636047, 13613138733, 13769986737, 13926179847, 14081717851, 14236600537,
  14390827695, 14544399114, 14697314584, 14849573895, 15001176837, 15152123200, 15302412775, 15452045352, 15601020721, 15749338671,
  15896998993, 16044001476, 16190345909, 16336032080, 16481059777, 16625428787, 16769138897, 16912189891, 17054581554, 17196313670,
  17337386020, 17477798385, 17617550544, 17756642275, 17895073353, 18032843553, 18169952646, 18306400402, 18442186588, 18577310969,
  18711773308, 18845573363, 18978710891, 19111185644, 19242997371, 19374145818, 19504630726, 19634451833, 19763608870, 19892101565,
  20019929639, 20147092809, 20273590784, 20399423268, 20524589956, 20649090536, 20772924709, 20896092191, 21018592715, 21140426025,
  21261591880, 21382090048, 21501920312, 21621082464, 21739576309, 21857401664, 21974558357, 22091046225, 22206865118, 22322014896,
  22436495429, 22550306598, 22663448293, 22775920414, 22887722872, 22998855586, 23109318483, 23219111502, 23328234589, 23436687699,
  23544470798, 23651583859, 23758026863, 23863799799, 23968902664, 24073335463, 24177098209, 24280190920, 24382613623, 24484366351,
  24585449144, 24685862049, 24785605119, 24884678413, 24983081996, 25080815940, 25177880323, 25274275227, 25370000742, 25465056960,
  25559443980, 25653161908, 25746210853, 25838590927, 25930302249, 26021344940, 26111719126, 26201424938, 26290462509, 26378831977,
  26466533484, 26553567173, 26639933193, 26725631694, 26810662829, 26895026755, 26978723630, 27061753616, 27144116875, 27225813574,
  27306843879, 27387207959, 27466905984, 27545938127, 27624304560, 27702005457, 27779040994, 27855411346, 27931116690, 28006157203,
  28080533061, 28154244441, 28227291520, 28299674475, 28371393482, 28442448720, 28512840373, 28582568622, 28651633648, 28720035631,
  28787774747, 28854851171, 28921265075, 28987016630, 29052106006, 29116533370, 29180298886, 29243402716, 29305845016, 29367625940,
  29428745637, 29489204253, 29549001929, 29608138801, 29666615002, 29724430659, 29781585894, 29838080824, 29893915561, 29949090211,
  30003604875, 30057459650, 30110654624, 30163189880, 30215065493, 30266281532, 30316838057, 30366735121, 30415972769, 30464551038,
  30512469955, 30559729539, 30606329801, 30652270741, 30697552350, 30742174608, 30786137488, 30829440948, 30872084937, 30914069393,
  30955394240, 30996059391, 31036064745, 31075410191, 31114095601, 31152120835, 31189485737, 31226190138, 31262233852, 31297616678,
  31332338397, 31366398774, 31399797555, 31432534469, 31464609225, 31496021512, 31526770999, 31556857335, 31586280144, 31615039028,
  31643133566, 31670563309, 31697327784, 31723426489, 31748858894, 31773624438, 31797722529, 31821152542, 31843913816, 31866005654,
  31887427319, 31908178032, 31928256971, 31947663266, 31966395997, 31984454191, 32001836815, 32018542773, 32034570900, 32049919955,
  32064588611, 32078575446, 32091878929, 32104497395, 32116432592, 32127686613, 32138261699, 32148159518, 32157381719, 32165929905,
  32173805683, 32181010640, 32187546343, 32193414338, 32198616124, 32203153206, 32207027069, 32210239177, 32212790974, 32214683856,
  32215919172, 32216498304, 32216422669, 32215693554, 32214312196, 32212279923, 32209598016, 32206267762, 32202290569, 32197667626,
  32192400071, 32186489051, 32179935749, 32172741271, 32164906700, 32156433100, 32147321512, 32137572956, 32127188463, 32116169041,
  32104515648, 32092229218, 32079310697, 32065761009, 32051581118, 32036771905, 32021334133, 32005268607, 31988576110, 31971257957,
  31953314424, 31934746261, 31915554196, 31895738933, 31875301155, 31854241521, 31832560669, 31810259212, 31787337707, 31763796722,
  31739636802, 31714858468, 31689462219, 31663448528, 31636817808, 31609570486, 31581706964, 31553227619, 31524132803, 31494422806,
  31464097931, 31433158456, 31401604632, 31369436686, 31336654817, 31303259199, 31269249979, 31234627237, 31199391065, 31163541530,
  31127078670, 31090002495, 31052312987, 31014010618, 30975096262, 30935569716, 30895430833, 30854679348, 30813314965, 30771337448,
  30728746436, 30685541537, 30641722889, 30597290030, 30552242463, 30506579658, 30460301050, 30413406038, 30365893985, 30317764319,
  30269016329, 30219649264, 30169662336, 30119054824, 30067825858, 30015974527, 29963499991, 29910401252, 29856677612, 29802328098,
  29747351577, 29691746868, 29635512742, 29578647922, 29521151203, 29463021206, 29404256497, 29344855590, 29284816942, 29224139086,
  29162820363, 29100859054, 29038253376, 28975001688, 28911102183, 28846552680, 28781351249, 28715495817, 28648984101, 28581813985,
  28513983011, 28445488943, 28376329119, 28306501018, 28236001963, 28164829170, 28092979776, 28020450793, 27947239097, 27873341473,
  27798754584, 27723474967, 27647499040, 27570823049, 27493443240, 27415355552, 27336555759, 27257039463, 27176802079, 27095838822,
  27014144701, 26931714495, 26848542744, 26764623730, 26679951521, 26594519794, 26508321898, 26421350822, 26333599162, 26245059077,
  26155722250, 26065579826, 25974622377, 25882839751, 25790221019, 25696754352, 25602426865, 25507224423, 25411131354, 25314130095,
  25216200657, 25117318958, 25018047718, 24918446776, 24818543377, 24718243101, 24617544145, 24516440420, 24414934352, 24313024081,
  24210707726, 24107983387, 24004844757, 23901294287, 23797330017, 23692949964, 23588152127, 23482929961, 23377276835, 23271199793,
  23164705961, 23057774727, 22950399233, 22842596027, 22734358216, 22625688340, 22516608089, 22407081687, 22297101990, 22186671489,
  22075797613, 21964468156, 21852680688, 21740432740, 21627721835, 21514545454, 21400906150, 21286801375, 21172223375, 21057169494,
  20941642320, 20825639164, 20709167947, 20592215286, 20474762194, 20356816611, 20238375653, 20119530012, 20000105385, 19880182055,
  19759757008, 19638827187, 19517389495, 19395440790, 19272977887, 19149997556, 19026490620, 18902459662, 18777901311, 18652812146,
  18527188697, 18401027440, 18274318610, 18147064775, 18019262250, 17890907306, 17761996131, 17632518398, 17502476663, 17371866957,
  17240685221, 17108927342, 16976589140, 16843666368, 16710154704, 16576042830, 16441333214, 16306021313, 16170102503, 16033572079,
  15896425255, 15758744931, 15620599480, 15481807557, 15342378769, 15202292832, 15061544239, 14920142771, 14778067334, 14635312128,
  14491966263, 14347928540, 14203192771, 14057752673, 13911601801, 13764733591, 13617141359, 13468835394, 13319791526, 13170002625,
  13019461366, 12868178295, 12716127722, 12563301848, 12409711372, 12255329346, 12100204952, 11944291321, 11787560186, 11630002531,
  11471609066, 11312370283, 11152297279, 10991359129, 10829545539, 10666845955, 10503249481, 10338767414, 10173365724, 10007032539,
  9839755654, 9671556793, 9502406787, 9332240235, 9161097665, 8988952583, 8815767854, 8641569313, 8466296777, 8289985645,
  8112561495, 7934045501, 7754408842, 7573630665, 7391695028, 7208577623, 7024252937, 6838702034, 6651901239, 6463826009,
  6274452574, 6083748573, 5891709917, 5698281218, 5503430586, 5307124397, 5109326845, 4909999658, 4709102971, 4506593136,
  4302424625, 4096547986, 3888921647, 3679473605, 3468141902, 3254859331, 3039552166, 2822139481, 2602532575, 2380632562,
  2156333490, 1929503787, 1700001892, 1467664934, 1232302305, 993690051, 751554364, 505559883, 255278980, 0]

private def c170_out : List Nat :=
[0, 191545872, 382486317, 572821284, 762550721, 951674578, 1140192806, 1328105357, 1515412184, 1702113242,
  1888208485, 2073697870, 2258581355, 2442858898, 2626530459, 2809595999, 2992055480, 3173908864, 3355156116, 3535797201,
  3715832085, 3895260736, 4074083122, 4252299212, 4429908977, 4606912388, 4783309418, 4959100040, 5134284229, 5308861960,
  5482833210, 5656197957, 5828956178, 6001107853, 6172652963, 6343591488, 6513923411, 6683648714, 6852767381, 7021279397,
  7189184748, 7356483420, 7523175400, 7689260676, 7854739236, 8019611070, 8183876167, 8347534518, 8510586115, 8673030949,
  8834869012, 8996100298, 9156724799, 9316742510, 9476153424, 9634957536, 9793154840, 9950745332, 10107729007, 10264105861,
  10419875889, 10575039087, 10729595451, 10883544977, 11036887660, 11189623497, 11341752483, 11493274614, 11644189885, 11794498291,
  11944199827, 12093294487, 12241782265, 12389663154, 12536937148, 12683604238, 12829664416, 12975117673, 13119963998, 13264203381,
  13407835810, 13550861272, 13693279753, 13835091237, 13976295708, 14116893148, 14256883538, 14396266858, 14535043084, 14673212193,
  14810774159, 14947728954, 15084076549, 15219816911, 15354950007, 15489475800, 15623394252, 15756705322, 15889408965, 16021505135,
  16152993783, 16283874855, 16414148296, 16543814047, 16672872045, 16801322223, 16929164511, 17056398835, 17183025117, 17309043273,
  17434453216, 17559254853, 17683448087, 17807032814, 17930008926, 18052376308, 18174134839, 18295284391, 18415824830, 18535756013,
  18655077789, 18773789999, 18891892474, 19009385056, 19126267595, 19242539953, 19358202005, 19473253633, 19587694730, 19701525195,
  19814744937, 19927353873, 20039351928, 20150739035, 20261515134, 20371680173, 20481234107, 20590176899, 20698508519, 20806228944,
  20913338156, 21019836146, 21125722910, 21230998450, 21335662776, 21439715902, 21543157848, 21645988642, 21748208316, 21849816909,
  21950814465, 22051201032, 22150976664, 22250141419, 22348695361, 22446638558, 22543971081, 22640693006, 22736804414, 22832305390,
  22927196021, 23021476399, 23115146620, 23208206783, 23300656990, 23392497348, 23483727965, 23574348952, 23664360423, 23753762498,
  23842555297, 23930738941, 24018313554, 24105279262, 24191636194, 24277384480, 24362524251, 24447055641, 24530978785, 24614293819,
  24697000880, 24779100107, 24860591639, 24941475615, 25021752177, 25101421465, 25180483620, 25258938784, 25336787099, 25414028706,
  25490663747, 25566692362, 25642114692, 25716930876, 25791141054, 25864745364, 25937743943, 26010136927, 26081924450, 26153106645,
  26223683644, 26293655576, 26363022569, 26431784752, 26499942256, 26567495210, 26634443741, 26700787972, 26766528023, 26831664009,
  26896196044, 26960124236, 27023448694, 27086169521, 27148286816, 27209800673, 27270711183, 27331018429, 27390722492, 27449823446,
  27508321360, 27566216298, 27623508318, 27680197471, 27736283803, 27791767354, 27846648157, 27900926238, 27954601618, 28007674312,
  28060144326, 28112011659, 28163276303, 28213938240, 28263997445, 28313453884, 28362307514, 28410558283, 28458206129, 28505250981,
  28551692758, 28597531369, 28642766712, 28687398675, 28731427135, 28774851956, 28817672992, 28859890084, 28901503059, 28942511734,
  28982915910, 29022715376, 29061909906, 29100499259, 29138483180, 29175861399, 29212633628, 29248799564, 29284358886, 29319311256,
  29353656318, 29387393696, 29420522995, 29453043799, 29484955673, 29516258160, 29546950779, 29577033026, 29606504373, 29635364266,
  29663612124, 29691247338, 29718269271, 29744677255, 29770470590, 29795648544, 29820210348, 29844155197, 29867482245, 29890190607,
  29912279352, 29933747503, 29954594032, 29974817857, 29994417839, 30013392775, 30031741394, 30049462347, 30066554202, 30083015433,
  30098844404, 30114039347, 30128601710, 30142532924, 30155834761, 30168509145, 30180557432, 30191980959, 30202781021, 30212958919,
  30222515934, 30231453330, 30239772352, 30247474201, 30254560084, 30261031190, 30266888691, 30272133737, 30276767436, 30280790849,
  30284205072, 30287011237, 30289210347, 30290803360, 30291791326, 30292175247, 30291956135, 30291135123, 30289713127, 30287691016,
  30285069668, 30281850001, 30278032853, 30273619046, 30268609380, 30263004637, 30256805579, 30250012980, 30242627592, 30234650119,
  30226081245, 30216921664, 30207172051, 30196833124, 30185905517, 30174389749, 30162286383, 30149595961, 30136319557, 30122457211,
  30108009437, 30092976727, 30077359552, 30061158363, 30044373590, 30027005640, 30009054901, 29990521703, 29971406389, 29951709282,
  29931430681, 29910570864, 29889130087, 29867108546, 29844506451, 29821323990, 29797561327, 29773218603, 29748295897, 29722793304,
  29696710893, 29670048711, 29642806779, 29614985093, 29586583625, 29557602321, 29528041062, 29497899743, 29467178233, 29435876375,
  29403993986, 29371530854, 29338487257, 29304863873, 29270660311, 29235876236, 29200511198, 29164564717, 29128036372, 29090925622,
  29053231893, 29014955141, 28976094725, 28936649973, 28896620178, 28856004601, 28814802469, 28773012972, 28730635368, 28687668775,
  28644112275, 28599964912, 28555225799, 28509893902, 28463968147, 28417447530, 28370330894, 28322617378, 28274305850, 28225395020,
  28175883550, 28125770058, 28075053112, 28023731355, 27971803255, 27919267230, 27866121644, 27812364806, 27757995103, 27703010730,
  27647409824, 27591190460, 27534350853, 27476889056, 27418802750, 27360089867, 27300748195, 27240775318, 27180168985, 27118926605,
  27057045809, 26994523806, 26931357945, 26867545422, 26803083325, 26737968667, 26672198335, 26605769084, 26538677577, 26470920358,
  26402493846, 26333394341, 26263617975, 26193160879, 26122018880, 26050187643, 25977662660, 25904439239, 25830512491, 25755877321,
  25680528407, 25604460190, 25527666854, 25450142372, 25371880329, 25292873983, 25213116236, 25132599599, 25051316151, 24969257495,
  24886414703, 24802778275, 24718337993, 24633082867, 24547001014, 24460079498, 24372304144, 24283659247, 24194127224, 24103688079,
  24012317748, 23920559616, 23828411943, 23735934568, 23643154737, 23549978029, 23456402640, 23362422483, 23268039982, 23173253278,
  23078060491, 22982459720, 22886444658, 22790017756, 22693177053, 22595920568, 22498246299, 22400147700, 22301618142, 22202664667,
  22103294402, 22003486736, 21903234810, 21802555171, 21701440928, 21599894620, 21497937936, 21395535101, 21292678971, 21189372038,
  21085621729, 20981415839, 20876751938, 20771627558, 20666040221, 20559987407, 20453471671, 20346490463, 20239036030, 20131105716,
  20022702109, 19913822520, 19804474870, 19694645776, 19584316252, 19473494236, 19362176845, 19250454772, 19138153713, 19025353951,
  18912052471, 18798246218, 18683932093, 18569106955, 18453767619, 18337910856, 18221527487, 18104620097, 17987185314, 17869219717,
  17750719836, 17631682147, 17512096884, 17391966617, 17271287660, 17150056284, 17028268676, 16905914511, 16782996344, 16659510206,
  16535452037, 16410817725, 16285603091, 16159803886, 16033415790, 15906427484, 15778841436, 15650653103, 15521857861, 15392451005,
  15262427748, 15131870991, 15000849107, 14869180752, 14736875532, 14603913162, 14470288136, 14336010236, 14201058366, 14065426727,
  13929204429, 13792290273, 13654678071, 13516361540, 13377334235, 13237589593, 13097120929, 12955938532, 12814018232, 12671352898,
  12527935206, 12383775702, 12238848697, 12093146391, 11946679483, 11799421025, 11651420199, 11502630136, 11353022569, 11202588481,
  11051318583, 10899203367, 10746253930, 10592439348, 10437749326, 10282173309, 10125700403, 9968341903, 9810063781, 9650854164,
  9490700846, 9329625552, 9167599113, 9004556128, 8840537125, 8675515611, 8509454449, 8342379476, 8174230508, 8005042944,
  7834742362, 7663349936, 7490836845, 7317182236, 7142370166, 6966376328, 6789175209, 6610747873, 6431070645, 6250118983,
  6067869115, 5884288681, 5699373592, 5513068461, 5325341397, 5136158776, 4945484792, 4753281173, 4559508053, 4364121785,
  4167076841, 3968323770, 3767820999, 3565496524, 3361288389, 3155129386, 2946945789, 2736656672, 2524173334, 2309396888,
  2092221384, 1872515249, 1650136921, 1424923531, 1196684469, 965195783, 730183663, 491312749, 248155413, 0]

private def c171_out : List Nat :=
[0, 189706307, 378813132, 567320444, 755228214, 942536413, 1129245014, 1315353990, 1500863316, 1685772966,
  1870082917, 2053793146, 2236903630, 2419414349, 2601325282, 2782636410, 2963347714, 3143459177, 3322970782, 3501882514,
  3680194357, 3857906297, 4035018321, 4211530417, 4387442573, 4562754778, 4737467023, 4911579298, 5085091595, 5258003906,
  5430316225, 5602028545, 5773140861, 5943653168, 6113565463, 6282877743, 6451590005, 6619702247, 6787214468, 6954126667,
  7120438845, 7286151002, 7451263139, 7615775258, 7779687362, 7942999452, 8105711532, 8267823606, 8429335677, 8590247750,
  8750559829, 8910271919, 9069384024, 9227896150, 9385808302, 9543120486, 9699832707, 9855944970, 10011457281, 10166369646,
  10320682070, 10474394558, 10627507116, 10780019748, 10931932459, 11083245253, 11233958133, 11384071104, 11533584168, 11682497328,
  11830810585, 11978523941, 12125637396, 12272150950, 12418064602, 12563378349, 12708092189, 12852206118, 12995720130, 13138634219,
  13280948378, 13422662598, 13563776868, 13704291177, 13844205511, 13983519855, 14122234193, 14260348506, 14397862774, 14534776974,
  14671091082, 14806805071, 14941918912, 15076432573, 15210346021, 15343659218, 15476372126, 15608484702, 15739996900, 15870908673,
  16001219968, 16130930730, 16260040900, 16388550416, 16516459210, 16643767212, 16770474347, 16896580536, 17022085694, 17146989731,
  17271292554, 17394994062, 17518094149, 17640592703, 17762489607, 17883784735, 18004477955, 18124569127, 18244058103, 18362944727,
  18481228833, 18598910264, 18715988872, 18832464521, 18948337086, 19063606450, 19178272506, 19292335155, 19405794304, 19518649870,
  19630901776, 19742549954, 19853594342, 19964034887, 20073871542, 20183104266, 20291733027, 20399757798, 20507178559, 20613995296,
  20720208002, 20825816675, 20930821319, 21035221944, 21139018565, 21242211204, 21344799889, 21446784652, 21548165530, 21648942566,
  21749115808, 21848685307, 21947651119, 22046013304, 22143771928, 22240927058, 22337478767, 22433427132, 22528772233, 22623514153,
  22717652978, 22811188799, 22904121710, 22996451807, 23088179190, 23179303960, 23269826222, 23359746085, 23449063659, 23537779056,
  23625892389, 23713403774, 23800313328, 23886621171, 23972327424, 24057432209, 24141935649, 24225837870, 24309138997, 24391839157,
  24473938478, 24555437087, 24636335114, 24716632687, 24796329935, 24875426988, 24953923975, 25031821025, 25109118267, 25185815829,
  25261913839, 25337412424, 25412311710, 25486611822, 25560312885, 25633415021, 25705918351, 25777822996, 25849129073, 25919836698,
  25989945986, 26059457052, 26128370014, 26196684987, 26264402084, 26331521415, 26398043085, 26463967197, 26529293850, 26594023139,
  26658155157, 26721689995, 26784627738, 26846968466, 26908712255, 26969859175, 27030409293, 27090362668, 27149719357, 27208479408,
  27266642866, 27324209768, 27381180147, 27437554027, 27493331429, 27548512364, 27603096840, 27657084857, 27710476409, 27763271480,
  27815470048, 27867072082, 27918077544, 27968486385, 28018298550, 28067513972, 28116132576, 28164154279, 28211578985, 28258406591,
  28304636981, 28350270030, 28395305602, 28439743549, 28483583712, 28526825918, 28569469984, 28611515712, 28652962892, 28693811300,
  28734060698, 28773710834, 28812761440, 28851212234, 28889062917, 28926313175, 28962962676, 28999011070, 29034457989, 29069303047,
  29103545839, 29137185939, 29170222901, 29202656257, 29234485517, 29265710168, 29296329672, 29326343466, 29355750960, 29384551537,
  29412744552, 29440329328, 29467305158, 29493671301, 29519426983, 29544571391, 29569103674, 29593022940, 29616328253, 29639018631,
  29661093042, 29682550401, 29703389565, 29723609328, 29743208417, 29762185483, 29780539094, 29798267723, 29815369737, 29831843373,
  29847690047, 29862911157, 29877508084, 29891482550, 29904836426, 29917571021, 29929687625, 29941187484, 29952071853, 29962341967,
  29971999043, 29981044281, 29989478836, 29997303870, 30004520528, 30011129937, 30017133204, 30022531393, 30027325522, 30031516644,
  30035105849, 30038094098, 30040482308, 30042271487, 30043462596, 30044056606, 30044054608, 30043457480, 30042266050, 30040481158,
  30038103682, 30035134422, 30031574161, 30027423663, 30022683671, 30017354911, 30011438119, 30004934012, 29997843256, 29990166500,
  29981904402, 29973057603, 29963626784, 29953612545, 29943015371, 29931835792, 29920074316, 29907731980, 29894808794, 29881305239,
  29867221775, 29852558841, 29837316856, 29821496218, 29805097304, 29788120470, 29770566015, 29752434254, 29733725478, 29714439957,
  29694577940, 29674139652, 29653125262, 29631534952, 29609368880, 29586627184, 29563309976, 29539417309, 29514949250, 29489905843,
  29464287107, 29438093037, 29411323603, 29383978753, 29356058407, 29327562420, 29298490664, 29268842983, 29238619197, 29207819097,
  29176442449, 29144489505, 29111960915, 29078856265, 29045175199, 29010917245, 28976081902, 28940668728, 28904677161, 28868106608,
  28830957001, 28793227680, 28754917953, 28716027095, 28676554348, 28636498921, 28595859986, 28554636782, 28512828411, 28470433938,
  28427452390, 28383882863, 28339724306, 28294975631, 28249635817, 28203703692, 28157178378, 28110058729, 28062343440, 28014031161,
  27965120495, 27915609999, 27865498301, 27814783858, 27763465075, 27711540305, 27659007847, 27605866076, 27552113177, 27497747276,
  27442766440, 27387168873, 27330952620, 27274115353, 27216654997, 27158569333, 27099855938, 27040512554, 26980536585, 26919925656,
  26858676971, 26796787875, 26734255560, 26671077111, 26607249539, 26542769728, 26477634433, 26411840316, 26345383920, 26278261666,
  26210469855, 26142004622, 26072862101, 26003038123, 25932528357, 25861328303, 25789433275, 25716838393, 25643538571, 25569528497,
  25494802626, 25419355154, 25343180069, 25266270973, 25188621142, 25110223500, 25031070581, 24951154488, 24870466852, 24788998776,
  24706740793, 24623682725, 24539813623, 24455121651, 24369593926, 24283216333, 24195973237, 24107847133, 24018818118, 23928862244,
  23838520300, 23747790555, 23656671269, 23565222281, 23473470837, 23381322516, 23288775515, 23195823745, 23102469631, 23008711314,
  22914546914, 22819974530, 22724987855, 22629589340, 22533777024, 22437548926, 22340903044, 22243832832, 22146331661, 22048406573,
  21950064695, 21851285416, 21752061877, 21652410625, 21552324769, 21451806848, 21350878552, 21249504104, 21147676361, 21045397815,
  20942675893, 20839498390, 20735862877, 20631766884, 20527207934, 20422183507, 20316696158, 20210743338, 20104317293, 19997415367,
  19890040147, 19782188946, 19673869683, 19565068977, 19455767840, 19345974212, 19235685208, 19124991522, 19013718850, 18901947475,
  18789674383, 18676896517, 18563610779, 18449814029, 18335503081, 18220674705, 18105319724, 17989440721, 17873034325, 17756097115,
  17638625621, 17520616319, 17402059444, 17282957564, 17163306994, 17043104005, 16922344784, 16801019006, 16679129226, 16556671475,
  16433641694, 16310035770, 16185849523, 16061078705, 15935718996, 15809759077, 15683201416, 15556041470, 15428274615, 15299896146,
  15170901276, 15041372907, 14911379410, 14780739442, 14649462609, 14517528627, 14384931989, 14251682476, 14117758994, 13983155743,
  13847961833, 13712076064, 13575492250, 13438204106, 13300205188, 13161488933, 13022048656, 12881894646, 12741002733, 12599365787,
  12456976483, 12313845366, 12169946748, 12025272829, 11879834308, 11733604237, 11586631798, 11438870122, 11290290942, 11140885242,
  10990643732, 10839556903, 10687635853, 10534849658, 10381188023, 10226640393, 10071195874, 9914865762, 9757616027, 9599434797,
  9440309867, 9280262960, 9119264909, 8957250312, 8794259697, 8630266570, 8465233795, 8299187209, 8132066628, 7963907451,
  7794635256, 7624271217, 7452786513, 7280160291, 7106376609, 6931411159, 6755238427, 6577839479, 6399190639, 6219267364,
  6038045883, 5855493837, 5671607136, 5486330392, 5299631715, 5111477481, 4921831884, 4730656652, 4537911920, 4343554040,
  4147537483, 3949812799, 3750338415, 3549042327, 3345862579, 3140731963, 2933576753, 2724316023, 2512861072, 2299113014,
  2082965897, 1864288149, 1642938209, 1418753206, 1191542532, 961082233, 727098500, 489255974, 247127025, 0]

private def c172_m0 : List Nat :=
[0, 187188951, 373785755, 559790415, 745202935, 930023321, 1114251579, 1297887716, 1480931739, 1663383656,
  1845243476, 2026511208, 2207186862, 2387270449, 2566761981, 2745661469, 2923968927, 3101684367, 3278807804, 3455339252,
  3631278726, 3806626242, 3981381816, 4155545466, 4329117208, 4502097061, 4674485044, 4846281175, 5017485474, 5188097961,
  5358118657, 5527547582, 5696384759, 5864630209, 6032283954, 6199346018, 6365816423, 6531695193, 6696982352, 6861677923,
  7025781932, 7189294402, 7352215359, 7514544827, 7676282832, 7837429399, 7997984553, 8157948319, 8317320723, 8476101790,
  8634291545, 8791890014, 8948897221, 9105313191, 9261137949, 9416371519, 9571013925, 9725065191, 9878525340, 10031394395,
  10183672379, 10335359313, 10486455219, 10636960117, 10786874027, 10936196968, 11084928959, 11233070017, 11380620158, 11527579399,
  11673947754, 11819725237, 11964911860, 12109507634, 12253512569, 12396926674, 12539749955, 12681982419, 12823624069, 12964674908,
  13105134936, 13245004152, 13384282553, 13522970134, 13661066888, 13798572806, 13935487876, 14071812084, 14207545413, 14342687845,
  14477239357, 14611199926, 14744569524, 14877348121, 15009535683, 15141132173, 15272137551, 15402551772, 15532374790, 15661606552,
  15790247004, 15918296085, 16045753731, 16172619873, 16298894437, 16424577344, 16549668511, 16674167847, 16798075258, 16921390641,
  17044113889, 17166244886, 17287783510, 17408729632, 17529083114, 17648843809, 17768011561, 17886586223, 18004567657, 18121955732,
  18238750327, 18354951331, 18470558644, 18585572174, 18699991836, 18813817553, 18927049255, 19039686880, 19151730372, 19263179682,
  19374034768, 19484295596, 19593962136, 19703034366, 19811512270, 19919395837, 20026685063, 20133379950, 20239480504, 20344986738,
  20449898669, 20554216320, 20657939718, 20761068897, 20863603896, 20965544758, 21066891531, 21167644267, 21267803022, 21367367857,
  21466338836, 21564716028, 21662499504, 21759689340, 21856285614, 21952288409, 22047697810, 22142513905, 22236736786, 22330366547,
  22423403285, 22515847101, 22607698096, 22698956375, 22789622044, 22879695215, 22969175998, 23058064505, 23146360851, 23234065152,
  23321177525, 23407698089, 23493626964, 23578964271, 23663710132, 23747864669, 23831428007, 23914400269, 23996781580, 24078572065,
  24159771848, 24240381055, 24320399811, 24399828241, 24478666469, 24556914620, 24634572816, 24711641181, 24788119836, 24864008902,
  24939308499, 25014018745, 25088139758, 25161671653, 25234614544, 25306968543, 25378733761, 25449910305, 25520498282, 25590497798,
  25659908963, 25728731882, 25796966660, 25864613396, 25931672186, 25998143124, 26064026298, 26129321793, 26194029692, 26258150075,
  26321683016, 26384628585, 26446986847, 26508757862, 26569941683, 26630538360, 26690547937, 26749970451, 26808805935, 26867054414,
  26924715909, 26981790432, 27038277991, 27094178586, 27149492212, 27204218856, 27258358499, 27311911114, 27364876665, 27417255108,
  27469046391, 27520250454, 27570867227, 27620896632, 27670338580, 27719192973, 27767459704, 27815138655, 27862229698, 27908732694,
  27954647494, 27999973936, 28044711847, 28088861042, 28132421323, 28175392480, 28217774288, 28259566511, 28300768897, 28341381181,
  28381403082, 28420834304, 28459674535, 28497923447, 28535580695, 28572645917, 28609118732, 28644998741, 28680285525, 28714978646,
  28749077646, 28782582044, 28815491338, 28847805003, 28879522488, 28910643219, 28941166594, 28971091985, 29000418734, 29029146154,
  29057273528, 29084800104, 29111725097, 29138047685, 29163767007, 29188882161, 29213392203, 29237296142, 29260592938, 29283281498,
  29305360672, 29326829248, 29347685946, 29367929413, 29387558212, 29406570814, 29424965583, 29442740754, 29459897694, 29476437753,
  29492362263, 29507672539, 29522370234, 29536457151, 29549934535, 29562803610, 29575065561, 29586721578, 29597772833, 29608220482,
  29618065662, 29627309468, 29635953001, 29643997345, 29651443567, 29658292715, 29664545794, 29670203763, 29675267618, 29679738389,
  29683616982, 29686904257, 29689601165, 29691708611, 29693227511, 29694158901, 29694503602, 29694262390, 29693436050, 29692025407,
  29690031209, 29687454186, 29684295049, 29680554491, 29676233186, 29671331819, 29665851057, 29659791516, 29653153795, 29645938504,
  29638146233, 29629777616, 29620833204, 29611313435, 29601218792, 29590549736, 29579307254, 29567491314, 29555102351, 29542140779,
  29528606992, 29514501365, 29499824251, 29484575983, 29468756874, 29452367181, 29435407174, 29417877104, 29399777198, 29381107663,
  29361868684, 29342060388, 29321682917, 29300736389, 29279220901, 29257136528, 29234483283, 29211261194, 29187470266, 29163110481,
  29138181796, 29112684145, 29086617437, 29059981557, 29032776325, 29005001575, 28976657117, 28947742735, 28918258186, 28888203201,
  28857577995, 28826383179, 28794618307, 28762282990, 28729376723, 28695898974, 28661849269, 28627227016, 28592031591, 28556262892,
  28519920230, 28483002883, 28445510098, 28407441087, 28368795031, 28329571075, 28289768429, 28249386167, 28208423328, 28166878913,
  28124751991, 28082041485, 28038746282, 27994865335, 27950397448, 27905341717, 27859696971, 27813461882, 27766635076, 27719215135,
  27671200592, 27622590054, 27573381957, 27523574685, 27473166570, 27422155891, 27370541002, 27318320070, 27265491203, 27212052448,
  27158001991, 27103337858, 27048057707, 26992159446, 26935640839, 26878499448, 26820733000, 26762338885, 26703314714, 26643657679,
  26583365111, 26522434190, 26460861991, 26398645512, 26335781629, 26272267086, 26208098537, 26143272518, 26077785442, 26011633604,
  25944813133, 25877320158, 25809150506, 25740299845, 25670763671, 25600537299, 25529615849, 25457994237, 25385667155, 25312629061,
  25238874157, 25164396439, 25089189518, 25013246681, 24936560865, 24859124619, 24780930064, 24701968852, 24622232109, 24541710395,
  24460393561, 24378270694, 24295329997, 24211558634, 24126942541, 24041466144, 23955112010, 23867860322, 23779687239, 23691129791,
  23602186273, 23512854955, 23423134096, 23333083534, 23242730516, 23151980621, 23060832046, 22969278702, 22877323014, 22784963123,
  22692197149, 22599023191, 22505434942, 22411434853, 22317020964, 22222191292, 22126943836, 22031272051, 21935169306, 21838642645,
  21741699194, 21644318341, 21546493228, 21448240403, 21349552973, 21250433478, 21150903608, 21050927587, 20950498271, 20849618151,
  20748294656, 20646515580, 20544278493, 20441580926, 20338420402, 20234794402, 20130705479, 20026151085, 19921123466, 19815619966,
  19709643173, 19603190398, 19496269562, 19388867282, 19280964571, 19172569369, 19063678792, 18954383532, 18844509286, 18734136337,
  18623261671, 18511882231, 18399994920, 18287596596, 18174684074, 18061254124, 17947297569, 17832816992, 17717809022, 17602270238,
  17486197170, 17369586294, 17252427845, 17134724391, 17016472247, 16897667684, 16778306890, 16658379538, 16537888184, 16416828859,
  16295197504, 16172990006, 16050202185, 15926829794, 15802868511, 15678307018, 15553147783, 15427386263, 15301017834, 15174037791,
  15046441348, 14918311405, 14789716335, 14660474793, 14530596386, 14400060830, 14268862618, 14137011531, 14004486475, 13871281650,
  13737486166, 13602998824, 13467813436, 13331923718, 13195323227, 13058005398, 12919963547, 12781207963, 12641714476, 12501475956,
  12360485078, 12218752388, 12076252196, 11932976703, 11788936608, 11644104963, 11498530950, 11352167700, 11204986946, 11056979672,
  10908136588, 10758448186, 10607925563, 10456537794, 10304274585, 10151125381, 9997079288, 9842147602, 9686296293, 9529513489,
  9371786985, 9213138505, 9053538880, 8892922709, 8731330520, 8568735819, 8405101471, 8240453311, 8074731156, 7907970405,
  7740096636, 7571131023, 7401044745, 7229816949, 7057431693, 6883864669, 6709090364, 6533089842, 6355839428, 6177314579,
  5997491525, 5816337905, 5633849630, 5449971312, 5264671061, 5077915253, 4889668082, 4699891276, 4508544970, 4315585516,
  4120967386, 3924641128, 3726565170, 3526667509, 3324886187, 3121153997, 2915397213, 2707534909, 2497478384, 2285128752,
  2070380061, 1853100739, 1633149225, 1410362648, 1184550400, 955488527, 722903221, 486459121, 245728599, 0]

private def c172_out : List Nat :=
[0, 187177683, 373763251, 559756709, 745158062, 929967315, 1114184475, 1297809548, 1480842542, 1663283465,
  1845132326, 2026389135, 2207053902, 2387126638, 2566607354, 2745496063, 2923792777, 3101497510, 3278610276, 3455131090,
  3631059968, 3806396925, 3981141978, 4155295144, 4328856440, 4501825885, 4674203497, 4845989296, 5017183301, 5187785533,
  5357796012, 5527214760, 5696041798, 5864277149, 6031920834, 6198972877, 6365433301, 6531302130, 6696579388, 6861265098,
  7025359286, 7188861976, 7351773193, 7514092962, 7675821308, 7836958257, 7997503834, 8157458065, 8316820975, 8475592589,
  8633772933, 8791362032, 8948359912, 9104766597, 9260582112, 9415806481, 9570439729, 9724481879, 9877932955, 10030792979,
  10183061974, 10334739963, 10485826966, 10636323004, 10786228097, 10935542265, 11084265526, 11232397898, 11379939397, 11526890040,
  11673249840, 11819018812, 11964196968, 12108784320, 12252780877, 12396186648, 12539001640, 12681225859, 12822859309, 12963901992,
  13104353909, 13244215059, 13383485439, 13522165045, 13660253868, 13797751900, 13934659129, 14070975542, 14206701122, 14341835850,
  14476379704, 14610332660, 14743694691, 14876465767, 15008645853, 15140234914, 15271232908, 15401639792, 15531455519, 15660680037,
  15789313290, 15917355219, 16044805759, 16171664841, 16297932392, 16423608333, 16548692580, 16673185044, 16797085629, 16920394233,
  17043110748, 17165235059, 17286767045, 17407706575, 17528053512, 17647807709, 17766969011, 17885537270, 18003512347, 18120894113,
  18237682447, 18353877237, 18469478383, 18584485793, 18698899383, 18812719075, 18925944800, 19038576495, 19150614104, 19262057579,
  19372906878, 19483161966, 19592822814, 19701889399, 19810361706, 19918239724, 20025523448, 20132212880, 20238308027, 20343808901,
  20448715520, 20553027906, 20656746088, 20759870098, 20862399975, 20964335763, 21065677510, 21166425267, 21266579091, 21366139042,
  21465105185, 21563477588, 21661256323, 21758441465, 21855033092, 21951031287, 22046436136, 22141247726, 22235466149, 22329091500,
  22422123875, 22514563375, 22606410102, 22697664160, 22788325655, 22878394699, 22967871402, 23056755877, 23145048237, 23232748599,
  23319857080, 23406373799, 23492298876, 23577632431, 23662374587, 23746525466, 23830085192, 23913053889, 23995431681, 24077218694,
  24158415052, 24239020880, 24319036303, 24398461446, 24477296434, 24555541390, 24633196438, 24710261701, 24786737300, 24862623356,
  24937919988, 25012627316, 25086745456, 25160274524, 25233214634, 25305565897, 25377328424, 25448502323, 25519087700, 25589084662,
  25658493317, 25727313772, 25795546131, 25863190493, 25930246954, 25996715607, 26062596541, 26127889841, 26192595590, 26256713868,
  26320244748, 26383188301, 26445544591, 26507313677, 26568495614, 26629090451, 26689098232, 26748518995, 26807352771, 26865599586,
  26923259460, 26980332407, 27036818433, 27092717538, 27148029717, 27202754958, 27256893241, 27310444539, 27363408816, 27415786028,
  27467576123, 27518779041, 27569394711, 27619423055, 27668863985, 27717717403, 27765983201, 27813661261, 27860751455, 27907253644,
  27953167679, 27998493398, 28043230628, 28087379184, 28130938867, 28173909467, 28216290760, 28258082510, 28299284464, 28339896357,
  28379917908, 28419348820, 28458188783, 28496437468, 28534094529, 28571159604, 28607632313, 28643512256, 28678799015, 28713492151,
  28747591206, 28781095699, 28814005128, 28846318968, 28878036668, 28909157653, 28939681322, 28969607046, 28998934167, 29027661999,
  29055789824, 29083316890, 29110242412, 29136565567, 29162285495, 29187401294, 29211912019, 29235816680, 29259114236, 29281803594,
  29303883604, 29325353054, 29346210665, 29366455082, 29386084869, 29405098496, 29423494328, 29441270599, 29458428677, 29474969911,
  29490895633, 29506207156, 29520906135, 29534994373, 29548473113, 29561343580, 29573606958, 29585264437, 29596317190, 29606766372,
  29616613120, 29625858527, 29634503696, 29642549710, 29649997636, 29656848522, 29663103372, 29668763145, 29673828837, 29678301479,
  29682181975, 29685471186, 29688170062, 29690279509, 29691800441, 29692733894, 29693080690, 29692841605, 29692017424, 29690608970,
  29688616992, 29686042220, 29682885364, 29679147118, 29674828155, 29669929160, 29664450799, 29658393689, 29651758429, 29644545628,
  29636755876, 29628389806, 29619447970, 29609930807, 29599838797, 29589172403, 29577932611, 29566119389, 29553733171, 29540774372,
  29527243386, 29513140587, 29498466328, 29483220943, 29467404743, 29451017986, 29434060942, 29416533860, 29398436969, 29379770475,
  29360534563, 29340729360, 29320355007, 29299411623, 29277899304, 29255818125, 29233168099, 29209949254, 29186161595, 29161805103,
  29136879736, 29111385427, 29085322086, 29058689596, 29031487778, 29003716466, 28975375469, 28946464571, 28916983530, 28886932077,
  28856310426, 28825119188, 28793357916, 28761026221, 28728123600, 28694649519, 28660603504, 28625984963, 28590793272, 28555028329,
  28518689444, 28481775896, 28444286932, 28406221764, 28367579571, 28328359499, 28288560759, 28248182424, 28207223532, 28165683085,
  28123560151, 28080853654, 28037562480, 27993685582, 27949221764, 27904170122, 27858529485, 27812298525, 27765475868, 27718060095,
  27670049739, 27621443408, 27572239536, 27522436508, 27472032656, 27421026259, 27369415671, 27317199059, 27264374530, 27210940131,
  27156894049, 27102234309, 27046958569, 26991064737, 26934550577, 26877413651, 26819651685, 26761262070, 26702242416, 26642589915,
  26582301899, 26521375547, 26459807934, 26397596058, 26334736794, 26271226887, 26207062991, 26142241641, 26076759251, 26010612115,
  25943796363, 25876308122, 25808143221, 25739297326, 25669765934, 25599544360, 25528627724, 25457010941, 25384688704, 25311655470,
  25237905442, 25163432615, 25088230600, 25012292685, 24935611806, 24858180511, 24779990922, 24701034691, 24621302943, 24540786239,
  24459474429, 24377356601, 24294420957, 24210654661, 24126043649, 24040572348, 23954223324, 23866976759, 23778808813, 23690256502,
  23601318121, 23511991940, 23422276218, 23332230793, 23241882912, 23151138154, 23059994716, 22968446509, 22876495958, 22784141204,
  22691380367, 22598211546, 22504628434, 22410633482, 22316224730, 22221400195, 22126157876, 22030491228, 21934393620, 21837872096,
  21740933782, 21643558066, 21545738090, 21447490402, 21348808109, 21249693751, 21150169018, 21050198134, 20949773955, 20848898972,
  20747580614, 20645806675, 20543574725, 20440882295, 20337726908, 20234106045, 20130022259, 20025473002, 19920450520, 19814952157,
  19708980501, 19602532863, 19495617164, 19388220021, 19280322447, 19171932382, 19063046942, 18953756819, 18843887710, 18733519898,
  18622650369, 18511276066, 18399393892, 18287000705, 18174093320, 18060668507, 17946717089, 17832241649, 17717238816, 17601705169,
  17485637238, 17369031499, 17251878187, 17134179870, 17015932863, 16897133437, 16777777780, 16657855565, 16537369348, 16416315160,
  16294688942, 16172486581, 16049703897, 15926336643, 15802380497, 15677824141, 15552670043, 15426913660, 15300550368, 15173575462,
  15045984156, 14917859350, 14789269417, 14660033012, 14530159742, 14399629323, 14268436248, 14136590298, 14004070379, 13870870691,
  13737080344, 13602598139, 13467417888, 13331533307, 13194937953, 13057625261, 12919588547, 12780838100, 12641349750, 12501116367,
  12360130626, 12218403073, 12075908018, 11932637662, 11788602704, 11643776196, 11498207320, 11351849207, 11204673590, 11056671453,
  10907833506, 10758150240, 10607632754, 10456250122, 10303992050, 10150847983, 9996807027, 9841880478, 9686034306, 9529256639,
  9371535272, 9212891929, 9053297441, 8892686407, 8731099355, 8568509791, 8404880580, 8240237557, 8074520539, 7907764925,
  7739896293, 7570935817, 7400854676, 7229632017, 7057251898, 6883690011, 6708920843, 6532925458, 6355680181, 6177160469,
  5997342552, 5816194069, 5633710931, 5449837750, 5264542636, 5077791965, 4889549931, 4699778262, 4508437093, 4315482776,
  4120869783, 3924548662, 3726477841, 3526585317, 3324809132, 3121082079, 2915330432, 2707473265, 2497421877, 2285077382,
  2070333828, 1853059643, 1633113266, 1410331826, 1184524715, 955467979, 722887810, 486448847, 245723462, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 629 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 499 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104246190 105054300 1000000 tailC_130_1024 499 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 350723369294 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    350723369294 * 808110 ^ 120 ≤ 3 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 629, (runPrimalTours 629 130 1024 120 (gsInitList180 629)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 629) (b := 130) (epsP := 1024) (s_sub_b := 499) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104246190) (bp := 105054300) (p := 808110) (q := 1000000)
    (D := 1000000000) (A := 350723369294) (B := 3) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 629 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 460) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 629 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 459) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 629 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 458) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 629 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 457) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 629 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 457) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 629 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 629 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 629 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 629 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 629 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 629 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 629 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 629 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 187175521 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 629 W14_D_FIN W14_EPS_172 (runCone 629 w14OuterCone c172_out) = 187175521 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 187175521 D24 (2646122 * 2646122) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 629 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 629 629 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 629 629 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 629, (gsSchedUQ24_180 629 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 629 w14OuterStages = (runPrimalTours 629 172 W14_EPS_172 18 (runPrimalTours 629 171 W14_EPS_172 2 (runPrimalTours 629 170 W14_EPS_172 5 (runPrimalTours 629 169 W14_EPS_172 3 (runPrimalTours 629 130 W14_EPS_PRE 120 (gsInitList180 629)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 629 w14OuterStages = (runPrimalTours 629 172 44000 18 (runPrimalTours 629 171 44000 2 (runPrimalTours 629 170 44000 5 (runPrimalTours 629 169 44000 3 (runPrimalTours 629 130 1024 120 (gsInitList180 629)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 629, (runPrimalTours 629 169 44000 3 (runPrimalTours 629 130 1024 120 (gsInitList180 629))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 629, (runPrimalTours 629 170 44000 5 (runPrimalTours 629 169 44000 3 (runPrimalTours 629 130 1024 120 (gsInitList180 629)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 629, (runPrimalTours 629 171 44000 2 (runPrimalTours 629 170 44000 5 (runPrimalTours 629 169 44000 3 (runPrimalTours 629 130 1024 120 (gsInitList180 629))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 629 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 629) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 629) (le_refl 629)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 629) (le_refl 629)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 187175521 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 629 W14_D_FIN W14_EPS_172
            (runCone 629 w14OuterCone (gsSchedUQ24_180 629 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 629 W14_D_FIN W14_EPS_172 (runCone 629 w14OuterCone c172_out) := hmono_n
      _ = 187175521 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((187175521 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2646122 * 2646122 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
