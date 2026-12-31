import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1024` Hermite Multiplier (`gamma = 89871565 / 10000 = 8987.156500`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x18 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `305464509` (`gamma_exact = 8987.156443 <= 8987.156500`).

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
def W14_GAMMA_NUM : Nat := 89871565
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 18 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2583983424, 5162915072, 7736794944, 10305623040, 12869399360, 15428123904, 17981796672, 20530417664, 23073986880,
  25612504320, 28145969984, 30674383872, 33197745984, 35716056320, 38229314880, 40737521664, 43240676672, 45738779904, 48231831360,
  50719831040, 53202778944, 55680675072, 58153519424, 60621312000, 63084052800, 65541741824, 67994379072, 70441964544, 72884498240,
  75321980160, 77754410304, 80181788672, 82604115264, 85021390080, 87433613120, 89840784384, 92242903872, 94639971584, 97031987520,
  99418951680, 101800864064, 104177724672, 106549533504, 108916290560, 111277995840, 113634649344, 115986251072, 118332801024, 120674299200,
  123010745600, 125342140224, 127668483072, 129989774144, 132306013440, 134617200960, 136923336704, 139224420672, 141520452864, 143811433280,
  146097361920, 148378238784, 150654063872, 152924837184, 155190558720, 157451228480, 159706846464, 161957412672, 164202927104, 166443389760,
  168678800640, 170909159744, 173134467072, 175354722624, 177569926400, 179780078400, 181985178624, 184185227072, 186380223744, 188570168640,
  190755061760, 192934903104, 195109692672, 197279430464, 199444116480, 201603750720, 203758333184, 205907863872, 208052342784, 210191769920,
  212326145280, 214455468864, 216579740672, 218698960704, 220813128960, 222922245440, 225026310144, 227125323072, 229219284224, 231308193600,
  233392051200, 235470857024, 237544611072, 239613313344, 241676963840, 243735562560, 245789109504, 247837604672, 249881048064, 251919439680,
  253952779520, 255981067584, 258004303872, 260022488384, 262035621120, 264043702080, 266046731264, 268044708672, 270037634304, 272025508160,
  274008330240, 275986100544, 277958819072, 279926485824, 281889100800, 283846664000, 285799175424, 287746635072, 289689042944, 291626399040,
  293558703360, 295485955904, 297408156672, 299325305664, 301237402880, 303144448320, 305046441984, 306943383872, 308835273984, 310722112320,
  312603898880, 314480633664, 316352316672, 318218947904, 320080527360, 321937055040, 323788530944, 325634955072, 327476327424, 329312648000,
  331143916800, 332970133824, 334791299072, 336607412544, 338418474240, 340224484160, 342025442304, 343821348672, 345612203264, 347398006080,
  349178757120, 350954456384, 352725103872, 354490699584, 356251243520, 358006735680, 359757176064, 361502564672, 363242901504, 364978186560,
  366708419840, 368433601344, 370153731072, 371868809024, 373578835200, 375283809600, 376983732224, 378678603072, 380368422144, 382053189440,
  383732904960, 385407568704, 387077180672, 388741740864, 390401249280, 392055705920, 393705110784, 395349463872, 396988765184, 398623014720,
  400252212480, 401876358464, 403495452672, 405109495104, 406718485760, 408322424640, 409921311744, 411515147072, 413103930624, 414687662400,
  416266342400, 417839970624, 419408547072, 420972071744, 422530544640, 424083965760, 425632335104, 427175652672, 428713918464, 430247132480,
  431775294720, 433298405184, 434816463872, 436329470784, 437837425920, 439340329280, 440838180864, 442330980672, 443818728704, 445301424960,
  446779069440, 448251662144, 449719203072, 451181692224, 452639129600, 454091515200, 455538849024, 456981131072, 458418361344, 459850539840,
  461277666560, 462699741504, 464116764672, 465528736064, 466935655680, 468337523520, 469734339584, 471126103872, 472512816384, 473894477120,
  475271086080, 476642643264, 478009148672, 479370602304, 480727004160, 482078354240, 483424652544, 484765899072, 486102093824, 487433236800,
  488759328000, 490080367424, 491396355072, 492707290944, 494013175040, 495314007360, 496609787904, 497900516672, 499186193664, 500466818880,
  501742392320, 503012913984, 504278383872, 505538801984, 506794168320, 508044482880, 509289745664, 510529956672, 511765115904, 512995223360,
  514220279040, 515440282944, 516655235072, 517865135424, 519069984000, 520269780800, 521464525824, 522654219072, 523838860544, 525018450240,
  526192988160, 527362474304, 528526908672, 529686291264, 530840622080, 531989901120, 533134128384, 534273303872, 535407427584, 536536499520,
  537660519680, 538779488064, 539893404672, 541002269504, 542106082560, 543204843840, 544298553344, 545387211072, 546470817024, 547549371200,
  548622873600, 549691324224, 550754723072, 551813070144, 552866365440, 553914608960, 554957800704, 555995940672, 557029028864, 558057065280,
  559080049920, 560097982784, 561110863872, 562118693184, 563121470720, 564119196480, 565111870464, 566099492672, 567082063104, 568059581760,
  569032048640, 569999463744, 570961827072, 571919138624, 572871398400, 573818606400, 574760762624, 575697867072, 576629919744, 577556920640,
  578478869760, 579395767104, 580307612672, 581214406464, 582116148480, 583012838720, 583904477184, 584791063872, 585672598784, 586549081920,
  587420513280, 588286892864, 589148220672, 590004496704, 590855720960, 591701893440, 592543014144, 593379083072, 594210100224, 595036065600,
  595856979200, 596672841024, 597483651072, 598289409344, 599090115840, 599885770560, 600676373504, 601461924672, 602242424064, 603017871680,
  603788267520, 604553611584, 605313903872, 606069144384, 606819333120, 607564470080, 608304555264, 609039588672, 609769570304, 610494500160,
  611214378240, 611929204544, 612638979072, 613343701824, 614043372800, 614737992000, 615427559424, 616112075072, 616791538944, 617465951040,
  618135311360, 618799619904, 619458876672, 620113081664, 620762234880, 621406336320, 622045385984, 622679383872, 623308329984, 623932224320,
  624551066880, 625164857664, 625773596672, 626377283904, 626975919360, 627569503040, 628158034944, 628741515072, 629319943424, 629893320000,
  630461644800, 631024917824, 631583139072, 632136308544, 632684426240, 633227492160, 633765506304, 634298468672, 634826379264, 635349238080,
  635867045120, 636379800384, 636887503872, 637390155584, 637887755520, 638380303680, 638867800064, 639350244672, 639827637504, 640299978560,
  640767267840, 641229505344, 641686691072, 642138825024, 642585907200, 643027937600, 643464916224, 643896843072, 644323718144, 644745541440,
  645162312960, 645574032704, 645980700672, 646382316864, 646778881280, 647170393920, 647556854784, 647938263872, 648314621184, 648685926720,
  649052180480, 649413382464, 649769532672, 650120631104, 650466677760, 650807672640, 651143615744, 651474507072, 651800346624, 652121134400,
  652436870400, 652747554624, 653053187072, 653353767744, 653649296640, 653939773760, 654225199104, 654505572672, 654780894464, 655051164480,
  655316382720, 655576549184, 655831663872, 656081726784, 656326737920, 656566697280, 656801604864, 657031460672, 657256264704, 657476016960,
  657690717440, 657900366144, 658104963072, 658304508224, 658499001600, 658688443200, 658872833024, 659052171072, 659226457344, 659395691840,
  659559874560, 659719005504, 659873084672, 660022112064, 660166087680, 660305011520, 660438883584, 660567703872, 660691472384, 660810189120,
  660923854080, 661032467264, 661136028672, 661234538304, 661327996160, 661416402240, 661499756544, 661578059072, 661651309824, 661719508800,
  661782656000, 661840751424, 661893795072, 661941786944, 661984727040, 662022615360, 662055451904, 662083236672, 662105969664, 662123650880,
  662136280320, 662143857984, 662146383872, 662143857984, 662136280320, 662123650880, 662105969664, 662083236672, 662055451904, 662022615360,
  661984727040, 661941786944, 661893795072, 661840751424, 661782656000, 661719508800, 661651309824, 661578059072, 661499756544, 661416402240,
  661327996160, 661234538304, 661136028672, 661032467264, 660923854080, 660810189120, 660691472384, 660567703872, 660438883584, 660305011520,
  660166087680, 660022112064, 659873084672, 659719005504, 659559874560, 659395691840, 659226457344, 659052171072, 658872833024, 658688443200,
  658499001600, 658304508224, 658104963072, 657900366144, 657690717440, 657476016960, 657256264704, 657031460672, 656801604864, 656566697280,
  656326737920, 656081726784, 655831663872, 655576549184, 655316382720, 655051164480, 654780894464, 654505572672, 654225199104, 653939773760,
  653649296640, 653353767744, 653053187072, 652747554624, 652436870400, 652121134400, 651800346624, 651474507072, 651143615744, 650807672640,
  650466677760, 650120631104, 649769532672, 649413382464, 649052180480, 648685926720, 648314621184, 647938263872, 647556854784, 647170393920,
  646778881280, 646382316864, 645980700672, 645574032704, 645162312960, 644745541440, 644323718144, 643896843072, 643464916224, 643027937600,
  642585907200, 642138825024, 641686691072, 641229505344, 640767267840, 640299978560, 639827637504, 639350244672, 638867800064, 638380303680,
  637887755520, 637390155584, 636887503872, 636379800384, 635867045120, 635349238080, 634826379264, 634298468672, 633765506304, 633227492160,
  632684426240, 632136308544, 631583139072, 631024917824, 630461644800, 629893320000, 629319943424, 628741515072, 628158034944, 627569503040,
  626975919360, 626377283904, 625773596672, 625164857664, 624551066880, 623932224320, 623308329984, 622679383872, 622045385984, 621406336320,
  620762234880, 620113081664, 619458876672, 618799619904, 618135311360, 617465951040, 616791538944, 616112075072, 615427559424, 614737992000,
  614043372800, 613343701824, 612638979072, 611929204544, 611214378240, 610494500160, 609769570304, 609039588672, 608304555264, 607564470080,
  606819333120, 606069144384, 605313903872, 604553611584, 603788267520, 603017871680, 602242424064, 601461924672, 600676373504, 599885770560,
  599090115840, 598289409344, 597483651072, 596672841024, 595856979200, 595036065600, 594210100224, 593379083072, 592543014144, 591701893440,
  590855720960, 590004496704, 589148220672, 588286892864, 587420513280, 586549081920, 585672598784, 584791063872, 583904477184, 583012838720,
  582116148480, 581214406464, 580307612672, 579395767104, 578478869760, 577556920640, 576629919744, 575697867072, 574760762624, 573818606400,
  572871398400, 571919138624, 570961827072, 569999463744, 569032048640, 568059581760, 567082063104, 566099492672, 565111870464, 564119196480,
  563121470720, 562118693184, 561110863872, 560097982784, 559080049920, 558057065280, 557029028864, 555995940672, 554957800704, 553914608960,
  552866365440, 551813070144, 550754723072, 549691324224, 548622873600, 547549371200, 546470817024, 545387211072, 544298553344, 543204843840,
  542106082560, 541002269504, 539893404672, 538779488064, 537660519680, 536536499520, 535407427584, 534273303872, 533134128384, 531989901120,
  530840622080, 529686291264, 528526908672, 527362474304, 526192988160, 525018450240, 523838860544, 522654219072, 521464525824, 520269780800,
  519069984000, 517865135424, 516655235072, 515440282944, 514220279040, 512995223360, 511765115904, 510529956672, 509289745664, 508044482880,
  506794168320, 505538801984, 504278383872, 503012913984, 501742392320, 500466818880, 499186193664, 497900516672, 496609787904, 495314007360,
  494013175040, 492707290944, 491396355072, 490080367424, 488759328000, 487433236800, 486102093824, 484765899072, 483424652544, 482078354240,
  480727004160, 479370602304, 478009148672, 476642643264, 475271086080, 473894477120, 472512816384, 471126103872, 469734339584, 468337523520,
  466935655680, 465528736064, 464116764672, 462699741504, 461277666560, 459850539840, 458418361344, 456981131072, 455538849024, 454091515200,
  452639129600, 451181692224, 449719203072, 448251662144, 446779069440, 445301424960, 443818728704, 442330980672, 440838180864, 439340329280,
  437837425920, 436329470784, 434816463872, 433298405184, 431775294720, 430247132480, 428713918464, 427175652672, 425632335104, 424083965760,
  422530544640, 420972071744, 419408547072, 417839970624, 416266342400, 414687662400, 413103930624, 411515147072, 409921311744, 408322424640,
  406718485760, 405109495104, 403495452672, 401876358464, 400252212480, 398623014720, 396988765184, 395349463872, 393705110784, 392055705920,
  390401249280, 388741740864, 387077180672, 385407568704, 383732904960, 382053189440, 380368422144, 378678603072, 376983732224, 375283809600,
  373578835200, 371868809024, 370153731072, 368433601344, 366708419840, 364978186560, 363242901504, 361502564672, 359757176064, 358006735680,
  356251243520, 354490699584, 352725103872, 350954456384, 349178757120, 347398006080, 345612203264, 343821348672, 342025442304, 340224484160,
  338418474240, 336607412544, 334791299072, 332970133824, 331143916800, 329312648000, 327476327424, 325634955072, 323788530944, 321937055040,
  320080527360, 318218947904, 316352316672, 314480633664, 312603898880, 310722112320, 308835273984, 306943383872, 305046441984, 303144448320,
  301237402880, 299325305664, 297408156672, 295485955904, 293558703360, 291626399040, 289689042944, 287746635072, 285799175424, 283846664000,
  281889100800, 279926485824, 277958819072, 275986100544, 274008330240, 272025508160, 270037634304, 268044708672, 266046731264, 264043702080,
  262035621120, 260022488384, 258004303872, 255981067584, 253952779520, 251919439680, 249881048064, 247837604672, 245789109504, 243735562560,
  241676963840, 239613313344, 237544611072, 235470857024, 233392051200, 231308193600, 229219284224, 227125323072, 225026310144, 222922245440,
  220813128960, 218698960704, 216579740672, 214455468864, 212326145280, 210191769920, 208052342784, 205907863872, 203758333184, 201603750720,
  199444116480, 197279430464, 195109692672, 192934903104, 190755061760, 188570168640, 186380223744, 184185227072, 181985178624, 179780078400,
  177569926400, 175354722624, 173134467072, 170909159744, 168678800640, 166443389760, 164202927104, 161957412672, 159706846464, 157451228480,
  155190558720, 152924837184, 150654063872, 148378238784, 146097361920, 143811433280, 141520452864, 139224420672, 136923336704, 134617200960,
  132306013440, 129989774144, 127668483072, 125342140224, 123010745600, 120674299200, 118332801024, 115986251072, 113634649344, 111277995840,
  108916290560, 106549533504, 104177724672, 101800864064, 99418951680, 97031987520, 94639971584, 92242903872, 89840784384, 87433613120,
  85021390080, 82604115264, 80181788672, 77754410304, 75321980160, 72884498240, 70441964544, 67994379072, 65541741824, 63084052800,
  60621312000, 58153519424, 55680675072, 53202778944, 50719831040, 48231831360, 45738779904, 43240676672, 40737521664, 38229314880,
  35716056320, 33197745984, 30674383872, 28145969984, 25612504320, 23073986880, 20530417664, 17981796672, 15428123904, 12869399360,
  10305623040, 7736794944, 5162915072, 2583983424, 0]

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

private def sStar130 : List Nat :=
[0, 368584035, 736448564, 1103593588, 1470019107, 1835725121, 2200711630, 2564978634, 2928526133, 3291354126,
  3653462614, 4014851597, 4375521075, 4735471048, 5094701516, 5453212479, 5811003936, 6168075888, 6524428335, 6880061277,
  7234974714, 7589168646, 7942643073, 8295397995, 8647433412, 8998749323, 9349345729, 9699222630, 10048380026, 10396817917,
  10744536303, 11091535184, 11437814560, 11783374431, 12128214797, 12472335658, 12815737014, 13158418865, 13500381211, 13841624052,
  14182147388, 14521951219, 14861035545, 15199400366, 15537045682, 15873971493, 16210177799, 16545664600, 16880431896, 17214479687,
  17547807973, 17880416755, 18212306032, 18543475804, 18873926071, 19203656833, 19532668090, 19860959842, 20188532089, 20515384831,
  20841518068, 21166931800, 21491626028, 21815600751, 22138855969, 22461391682, 22783207890, 23104304593, 23424681791, 23744339484,
  24063277672, 24381496355, 24698995533, 25015775206, 25331835374, 25647176037, 25961797195, 26275698848, 26588880996, 26901343639,
  27213086777, 27524110410, 27834414538, 28143999161, 28452864279, 28761009892, 29068436000, 29375142602, 29681129699, 29986397291,
  30290945378, 30594773960, 30897883036, 31200272607, 31501942673, 31802893233, 32103124288, 32402635838, 32701427882, 32999500421,
  33296853455, 33593486983, 33889401006, 34184595523, 34479070535, 34772826042, 35065862043, 35358178539, 35649775529, 35940653014,
  36230810993, 36520249467, 36808968435, 37096967898, 37384247855, 37670808307, 37956649253, 38241770694, 38526172629, 38809855059,
  39092817983, 39375061402, 39656585315, 39937389723, 40217474625, 40496840022, 40775485914, 41053412300, 41330619181, 41607106557,
  41882874427, 42157922792, 42432251652, 42705861007, 42978750857, 43250921201, 43522372040, 43793103374, 44063115203, 44332407527,
  44600980346, 44868833661, 45135967471, 45402381776, 45668076576, 45933051871, 46197307662, 46460843948, 46723660730, 46985758007,
  47247135780, 47507794048, 47767732812, 48026952071, 48285451826, 48543232077, 48800292823, 49056634065, 49312255803, 49567158037,
  49821340767, 50074803992, 50327547713, 50579571930, 50830876643, 51081461852, 51331327557, 51580473758, 51828900455, 52076607648,
  52323595337, 52569863522, 52815412203, 53060241379, 53304351051, 53547741219, 53790411883, 54032363043, 54273594698, 54514106849,
  54753899496, 54992972638, 55231326276, 55468960409, 55705875038, 55942070162, 56177545781, 56412301896, 56646338506, 56879655611,
  57112253211, 57344131306, 57575289895, 57805728979, 58035448558, 58264448631, 58492729199, 58720290261, 58947131817, 59173253867,
  59398656411, 59623339449, 59847302981, 60070547007, 60293071527, 60514876540, 60735962047, 60956328047, 61175974540, 61394901526,
  61613109005, 61830596977, 62047365442, 62263414400, 62478743851, 62693353795, 62907244232, 63120415161, 63332866583, 63544598497,
  63755610904, 63965903803, 64175477195, 64384331079, 64592465456, 64799880325, 65006575687, 65212551541, 65417807888, 65622344727,
  65826162059, 66029259884, 66231638202, 66433297013, 66634236317, 66834456114, 67033956404, 67232737187, 67430798464, 67628140234,
  67824762498, 68020665256, 68215848508, 68410312255, 68604056496, 68797081232, 68989386463, 69180972189, 69371838411, 69561985129,
  69751412343, 69940120053, 70128108259, 70315376962, 70501926162, 70687755859, 70872866054, 71057256747, 71240927938, 71423879627,
  71606111815, 71787624502, 71968417688, 72148491373, 72327845558, 72506480242, 72684395426, 72861591110, 73038067294, 73213823979,
  73388861164, 73563178850, 73736777037, 73909655725, 74081814914, 74253254603, 74423974793, 74593975484, 74763256676, 74931818369,
  75099660563, 75266783257, 75433186452, 75598870147, 75763834343, 75928079039, 76091604234, 76254409929, 76416496123, 76577862816,
  76738510008, 76898437698, 77057645886, 77216134572, 77373903755, 77530953435, 77687283611, 77842894283, 77997785451, 78151957114,
  78305409271, 78458141922, 78610155066, 78761448703, 78912022833, 79061877455, 79211012568, 79359428172, 79507124266, 79654100849,
  79800357921, 79945895482, 80090713531, 80234812067, 80378191090, 80520850600, 80662790595, 80804011076, 80944512042, 81084293492,
  81223355426, 81361697844, 81499320745, 81636224129, 81772407995, 81907872344, 82042617175, 82176642487, 82309948281, 82442534556,
  82574401313, 82705548551, 82835976270, 82965684470, 83094673151, 83222942314, 83350491958, 83477322084, 83603432692, 83728823782,
  83853495355, 83977447411, 84100679951, 84223192975, 84344986483, 84466060477, 84586414957, 84706049923, 84824965377, 84943161319,
  85060637751, 85177394673, 85293432086, 85408749992, 85523348391, 85637227285, 85750386675, 85862826563, 85974546949, 86085547835,
  86195829223, 86305391113, 86414233508, 86522356408, 86629759816, 86736443732, 86842408159, 86947653098, 87052178550, 87155984517,
  87259071001, 87361438003, 87463085524, 87564013566, 87664222130, 87763711218, 87862480831, 87960530970, 88057861637, 88154472832,
  88250364556, 88345536810, 88439989595, 88533722911, 88626736759, 88719031138, 88810606049, 88901461492, 88991597466, 89081013971,
  89169711007, 89257688572, 89344946666, 89431485287, 89517304435, 89602404108, 89686784304, 89770445021, 89853386258, 89935608013,
  90017110283, 90097893066, 90177956360, 90257300162, 90335924469, 90413829279, 90491014589, 90567480396, 90643226697, 90718253489,
  90792560768, 90866148532, 90939016777, 91011165500, 91082594697, 91153304366, 91223294503, 91292565105, 91361116168, 91428947690,
  91496059667, 91562452096, 91628124974, 91693078298, 91757312065, 91820826272, 91883620917, 91945695997, 92007051510, 92067687453,
  92127603825, 92186800623, 92245277846, 92303035492, 92360073559, 92416392046, 92471990953, 92526870278, 92581030021, 92634470182,
  92687190760, 92739191756, 92790473170, 92841035003, 92890877255, 92939999928, 92988403023, 93036086542, 93083050487, 93129294860,
  93174819664, 93219624902, 93263710577, 93307076692, 93349723250, 93391650256, 93432857714, 93473345628, 93513114004, 93552162846,
  93590492159, 93628101950, 93664992223, 93701162985, 93736614243, 93771346002, 93805358270, 93838651053, 93871224358, 93903078193,
  93934212565, 93964627482, 93994322951, 94023298981, 94051555579, 94079092753, 94105910511, 94132008861, 94157387812, 94182047371,
  94205987547, 94229208347, 94251709780, 94273491853, 94294554573, 94314897948, 94334521985, 94353426692, 94371612074, 94389078138,
  94405824890, 94421852335, 94437160478, 94451749323, 94465618874, 94478769134, 94491200106, 94502911791, 94513904191, 94524177305,
  94533731132, 94542565670, 94550680916, 94558076865, 94564753512, 94570710849, 94575948868, 94580467559, 94584266909, 94587346905,
  94589707532, 94591348773, 94592270611, 94592473027, 94591956002, 94590719515, 94588763546, 94586088073, 94582693074, 94578578528,
  94573744411, 94568190702, 94561917377, 94554924415, 94547211793, 94538779489, 94529627482, 94519755751, 94509164275, 94497853034,
  94485822008, 94473071180, 94459600531, 94445410044, 94430499704, 94414869495, 94398519403, 94381449416, 94363659521, 94345149708,
  94325919967, 94305970290, 94285300670, 94263911101, 94241801579, 94218972101, 94195422665, 94171153271, 94146163919, 94120454613,
  94094025356, 94066876154, 94039007015, 94010417946, 93981108958, 93951080063, 93920331274, 93888862606, 93856674074, 93823765697,
  93790137493, 93755789483, 93720721689, 93684934134, 93648426842, 93611199840, 93573253154, 93534586813, 93495200847, 93455095285,
  93414270160, 93372725504, 93330461350, 93287477733, 93243774689, 93199352253, 93154210462, 93108349354, 93061768967, 93014469339,
  92966450510, 92917712518, 92868255404, 92818079207, 92767183967, 92715569725, 92663236519, 92610184390, 92556413377, 92501923519,
  92446714854, 92390787420, 92334141254, 92276776393, 92218692871, 92159890723, 92100369982, 92040130679, 91979172844, 91917496505,
  91855101689, 91791988421, 91728156723, 91663606615, 91598338115, 91532351237, 91465645994, 91398222396, 91330080448, 91261220153,
  91191641509, 91121344512, 91050329153, 90978595419, 90906143291, 90832972747, 90759083760, 90684476296, 90609150317, 90533105777,
  90456342626, 90378860806, 90300660252, 90221740892, 90142102645, 90061745424, 89980669131, 89898873661, 89816358897, 89733124713,
  89649170972, 89564497525, 89479104210, 89392990853, 89306157265, 89218603243, 89130328566, 89041332995, 88951616310, 88861178310,
  88770018810, 88678137641, 88585534651, 88492209703, 88398162681, 88303393480, 88207902009, 88111688192, 88014751967, 87917093285,
  87818712111, 87719608423, 87619782211, 87519233476, 87417962233, 87315968507, 87213252333, 87109813758, 87005652839, 86900769643,
  86795164245, 86688836730, 86581787192, 86474015734, 86365522465, 86256307502, 86146370970, 86035713001, 85924333733, 85812233311,
  85699411886, 85585869613, 85471606653, 85356623172, 85240919340, 85124495332, 85007351325, 84889487501, 84770904049, 84651601172,
  84531579072, 84410837955, 84289378026, 84167199491, 84044302556, 83920687427, 83796354310, 83671303414, 83545534947, 83419049115,
  83291846121, 83163926166, 83035289448, 82905936162, 82775866498, 82645080645, 82513578785, 82381361096, 82248427752, 82114778921,
  81980414765, 81845335440, 81709541096, 81573031879, 81435807929, 81297869376, 81159216343, 81019848943, 80879767280, 80738971450,
  80597461537, 80455237616, 80312299750, 80168647990, 80024282376, 79879202936, 79733409684, 79586902621, 79439681735, 79291747001,
  79143098375, 78993735800, 78843659201, 78692868487, 78541363550, 78389144261, 78236210476, 78082562028, 77928198731, 77773120378,
  77617326740, 77460817566, 77303592580, 77145651482, 76986993946, 76827619620, 76667528124, 76506719051, 76345191962, 76182946390,
  76019981834, 75856297760, 75691893599, 75526768745, 75360922554, 75194354340, 75027063377, 74859048893, 74690310072, 74520846048,
  74350655904, 74179738669, 74008093315, 73835718752, 73662613827, 73488777318, 73314207928, 73138904283, 72962864923, 72786088298,
  72608572756, 72430316536, 72251317757, 72071574402, 71891084301, 71709845110, 71527854274, 71345113917, 71161626206, 70977393189,
  70792416753, 70606698830, 70420241316, 70233046790, 70045116470, 69856452183, 69667055718, 69476928827, 69286073225, 69094490589,
  68902182560, 68709150740, 68515396649, 68320921814, 68125727726, 67929815837, 67733187562, 67535844278, 67337787276, 67139017857,
  66939537283, 66739346778, 66538447528, 66336840630, 66134527192, 65931508284, 65727784935, 65523358135, 65318228835, 65112397945,
  64905866336, 64698634784, 64490704079, 64282074970, 64072748164, 63862724327, 63652004083, 63440588689, 63228479917, 63015678133,
  62802183772, 62587997111, 62373118381, 62157547888, 61941285773, 61724332131, 61506687743, 61288352604, 61069326662, 60849609817,
  60629201921, 60408102776, 60186312134, 59963829829, 59740655510, 59516788773, 59292229162, 59066976306, 58841029638, 58614388536,
  58387052466, 58159020689, 57930292852, 57700868244, 57470745941, 57239924957, 57008404243, 56776182685, 56543259263, 56309632726,
  56075301755, 55840264959, 55604520874, 55368068136, 55130905127, 54893030153, 54654441437, 54415137384, 54175116188, 53934375552,
  53692913510, 53450727907, 53207816319, 52964176539, 52719805915, 52474702089, 52228862146, 51982283359, 51734962800, 51486897402,
  51238084000, 50988519268, 50738199708, 50487121703, 50235281484, 49982675121, 49729298533, 49475147420, 49220217486, 48964504041,
  48708002187, 48450706805, 48192612541, 47933713789, 47674004678, 47413479049, 47152130441, 46889952062, 46626936854, 46363077260,
  46098365307, 45832792567, 45566350111, 45299028458, 45030817520, 44761706528, 44491683985, 44220737473, 43948853586, 43676017773,
  43402214137, 43127425193, 42851631498, 42574811209, 42296939416, 42017986421, 41738557778, 41458661409, 41178283935, 40897406371,
  40616036660, 40334171920, 40051902847, 39769055140, 39485709085, 39201861671, 38917509844, 38632650510, 38347280530, 38061396723,
  37774995862, 37488068773, 37200618042, 36912640302, 36624132135, 36335090075, 36045510601, 35755383952, 35464712700, 35173493163,
  34881721616, 34589394251, 34296500746, 34003043660, 33709019029, 33414422797, 33119250856, 32823499031, 32527163079, 32230238683,
  31932714529, 31634593090, 31335869829, 31036540126, 30736599281, 30436042513, 30134952728, 29833398304, 29531197902, 29228361135,
  28924867724, 28620712169, 28315904257, 28010422900, 27704262304, 27397511587, 27090069555, 26781930028, 26473086730, 26163533224,
  25853262954, 25542269242, 25230562386, 24918118224, 24604929634, 24290989300, 23976307776, 23660859383, 23344636331, 23027649327,
  22709871434, 22391351845, 22072043701, 21751918747, 21430967977, 21109182113, 20786551659, 20463087725, 20138759399, 19813556401,
  19487468189, 19160483884, 18832614797, 18503826913, 18174108377, 17843447000, 17511864524, 17179331799, 16845783442, 16511260001,
  16175735004, 15839171335, 15501594855, 15162945403, 14823258403, 14482459459, 14140569773, 13797560553, 13453410976, 13108105133,
  12761618750, 12413926350, 12065009035, 11714843171, 11363404259, 11010668573, 10656603804, 10301205914, 9944419573, 9586212953,
  9226552494, 8865402463, 8502724665, 8138479321, 7772622875, 7405109902, 7035891063, 6664924912, 6292139585, 5917473283,
  5540858979, 5162223150, 4781485107, 4398556424, 4013338541, 3625725896, 3235587395, 2842782074, 2447147829, 2048495076,
  1646601293, 1241194820, 831943878, 418428002, 0]

private def eVec130 : List Nat :=
[0, 3747945, 7492781, 11234474, 14972992, 18708302, 22440369, 26169162, 29894647, 33616791,
  37335562, 41050927, 44762852, 48471305, 52176254, 55877666, 59575509, 63269749, 66960355, 70647295,
  74330535, 78010045, 81685791, 85357742, 89025865, 92690130, 96350503, 100006953, 103659448, 107307957,
  110952447, 114592889, 118229248, 121861496, 125489599, 129113527, 132733249, 136348733, 139959948, 143566863,
  147169447, 150767670, 154361500, 157950907, 161535860, 165116328, 168692281, 172263688, 175830518, 179392743,
  182950330, 186503250, 190051473, 193594969, 197133708, 200667659, 204196792, 207721079, 211240489, 214754993,
  218264561, 221769163, 225268770, 228763353, 232252883, 235737329, 239216663, 242690856, 246159880, 249623703,
  253082299, 256535639, 259983692, 263426432, 266863829, 270295854, 273722480, 277143678, 280559420, 283969677,
  287374422, 290773626, 294167261, 297555300, 300937715, 304314477, 307685560, 311050936, 314410576, 317764455,
  321112543, 324454815, 327791243, 331121800, 334446458, 337765191, 341077972, 344384774, 347685570, 350980334,
  354269039, 357551659, 360828167, 364098537, 367362743, 370620758, 373872556, 377118112, 380357399, 383590392,
  386817064, 390037391, 393251347, 396458905, 399660041, 402854729, 406042944, 409224662, 412399855, 415568501,
  418730573, 421886047, 425034898, 428177101, 431312632, 434441467, 437563580, 440678948, 443787546, 446889350,
  449984336, 453072480, 456153758, 459228146, 462295620, 465356157, 468409734, 471456325, 474495909, 477528462,
  480553961, 483572382, 486583702, 489587899, 492584950, 495574831, 498557520, 501532995, 504501232, 507462210,
  510415905, 513362297, 516301362, 519233078, 522157424, 525074377, 527983916, 530886018, 533780663, 536667829,
  539547494, 542419636, 545284235, 548141269, 550990717, 553832559, 556666772, 559493337, 562312232, 565123437,
  567926931, 570722694, 573510706, 576290945, 579063392, 581828027, 584584830, 587333780, 590074858, 592808044,
  595533319, 598250662, 600960055, 603661478, 606354911, 609040336, 611717733, 614387083, 617048367, 619701567,
  622346664, 624983639, 627612473, 630233149, 632845647, 635449949, 638046038, 640633894, 643213501, 645784840,
  648347893, 650902643, 653449072, 655987162, 658516897, 661038258, 663551228, 666055791, 668551929, 671039625,
  673518862, 675989625, 678451895, 680905656, 683350892, 685787586, 688215723, 690635285, 693046258, 695448624,
  697842368, 700227473, 702603926, 704971708, 707330806, 709681204, 712022886, 714355837, 716680042, 718995485,
  721302153, 723600029, 725889100, 728169351, 730440766, 732703332, 734957034, 737201858, 739437789, 741664814,
  743882919, 746092089, 748292311, 750483571, 752665856, 754839151, 757003445, 759158722, 761304971, 763442177,
  765570329, 767689412, 769799414, 771900323, 773992126, 776074810, 778148362, 780212771, 782268024, 784314110,
  786351015, 788378728, 790397237, 792406531, 794406597, 796397425, 798379002, 800351318, 802314361, 804268119,
  806212583, 808147740, 810073580, 811990092, 813897266, 815795091, 817683556, 819562651, 821432366, 823292690,
  825143614, 826985127, 828817220, 830639882, 832453105, 834256878, 836051192, 837836037, 839611405, 841377285,
  843133669, 844880549, 846617914, 848345756, 850064067, 851772837, 853472059, 855161724, 856841823, 858512348,
  860173291, 861824645, 863466400, 865098550, 866721087, 868334002, 869937289, 871530940, 873114948, 874689305,
  876254004, 877809038, 879354400, 880890084, 882416083, 883932389, 885438997, 886935899, 888423091, 889900564,
  891368314, 892826334, 894274618, 895713160, 897141955, 898560996, 899970279, 901369797, 902759546, 904139520,
  905509713, 906870122, 908220740, 909561563, 910892587, 912213805, 913525215, 914826811, 916118589, 917400545,
  918672674, 919934972, 921187436, 922430061, 923662843, 924885780, 926098867, 927302100, 928495477, 929678994,
  930852647, 932016434, 933170352, 934314398, 935448568, 936572860, 937687271, 938791800, 939886443, 940971198,
  942046062, 943111034, 944166112, 945211293, 946246576, 947271959, 948287440, 949293018, 950288691, 951274457,
  952250316, 953216267, 954172307, 955118436, 956054654, 956980959, 957897350, 958803828, 959700391, 960587039,
  961463772, 962330589, 963187490, 964034475, 964871545, 965698699, 966515937, 967323260, 968120669, 968908163,
  969685744, 970453411, 971211166, 971959010, 972696944, 973424968, 974143084, 974851293, 975549597, 976237996,
  976916493, 977585088, 978243785, 978892583, 979531487, 980160496, 980779614, 981388843, 981988184, 982577641,
  983157216, 983726910, 984286728, 984836671, 985376743, 985906946, 986427284, 986937759, 987438374, 987929134,
  988410041, 988881099, 989342311, 989793681, 990235213, 990666910, 991088777, 991500818, 991903036, 992295436,
  992678022, 993050799, 993413771, 993766942, 994110318, 994443903, 994767701, 995081718, 995385960, 995680430,
  995965134, 996240077, 996505266, 996760704, 997006399, 997242355, 997468578, 997685074, 997891849, 998088909,
  998276261, 998453909, 998621861, 998780123, 998928702, 999067603, 999196834, 999316401, 999426312, 999526572,
  999617189, 999698170, 999769522, 999831253, 999883369, 999925879, 999958789, 999982108, 999995842, 1000000000,
  999994589, 999979618, 999955095, 999921026, 999877422, 999824289, 999761637, 999689474, 999607808, 999516647,
  999416001, 999305879, 999186288, 999057239, 998918739, 998770799, 998613427, 998446633, 998270425, 998084814,
  997889809, 997685418, 997471653, 997248523, 997016037, 996774206, 996523039, 996262546, 995992738, 995713624,
  995425216, 995127523, 994820556, 994504325, 994178840, 993844113, 993500155, 993146975, 992784586, 992412997,
  992032219, 991642265, 991243145, 990834870, 990417452, 989990902, 989555232, 989110452, 988656576, 988193614,
  987721578, 987240480, 986750332, 986251147, 985742935, 985225710, 984699484, 984164269, 983620077, 983066921,
  982504814, 981933768, 981353796, 980764910, 980167125, 979560452, 978944905, 978320497, 977687242, 977045151,
  976394240, 975734521, 975066008, 974388714, 973702654, 973007841, 972304288, 971592011, 970871022, 970141337,
  969402968, 968655931, 967900240, 967135908, 966362952, 965581384, 964791221, 963992475, 963185164, 962369300,
  961544899, 960711977, 959870547, 959020626, 958162228, 957295369, 956420064, 955536329, 954644179, 953743630,
  952834696, 951917395, 950991742, 950057752, 949115441, 948164826, 947205923, 946238747, 945263315, 944279643,
  943287747, 942287644, 941279350, 940262881, 939238255, 938205487, 937164595, 936115594, 935058503, 933993337,
  932920114, 931838850, 930749563, 929652269, 928546986, 927433731, 926312521, 925183373, 924046305, 922901335,
  921748478, 920587754, 919419179, 918242771, 917058548, 915866527, 914666726, 913459164, 912243857, 911020823,
  909790081, 908551648, 907305543, 906051783, 904790386, 903521371, 902244756, 900960559, 899668798, 898369491,
  897062657, 895748314, 894426481, 893097175, 891760416, 890416222, 889064611, 887705601, 886339212, 884965463,
  883584371, 882195955, 880800235, 879397228, 877986954, 876569431, 875144678, 873712715, 872273559, 870827231,
  869373749, 867913133, 866445402, 864970576, 863488674, 861999717, 860503725, 859000716, 857490713, 855973735,
  854449802, 852918935, 851381155, 849836481, 848284936, 846726539, 845161312, 843589276, 842010452, 840424861,
  838832525, 837233464, 835627700, 834015255, 832396150, 830770406, 829138046, 827499092, 825853564, 824201485,
  822542876, 820877760, 819206159, 817528094, 815843589, 814152664, 812455342, 810751645, 809041596, 807325216,
  805602529, 803873556, 802138320, 800396843, 798649147, 796895256, 795135191, 793368975, 791596631, 789818181,
  788033648, 786243054, 784446421, 782643773, 780835132, 779020520, 777199961, 775373476, 773541089, 771702822,
  769858697, 768008738, 766152966, 764291406, 762424078, 760551006, 758672212, 756787720, 754897550, 753001727,
  751100273, 749193210, 747280561, 745362348, 743438593, 741509320, 739574551, 737634308, 735688614, 733737491,
  731780961, 729819047, 727851771, 725879156, 723901223, 721917996, 719929496, 717935745, 715936766, 713932580,
  711923211, 709908680, 707889008, 705864219, 703834334, 701799375, 699759364, 697714322, 695664272, 693609236,
  691549235, 689484291, 687414425, 685339659, 683260016, 681175515, 679086180, 676992031, 674893090, 672789378,
  670680916, 668567726, 666449829, 664327247, 662199999, 660068109, 657931595, 655790481, 653644785, 651494530,
  649339736, 647180425, 645016616, 642848330, 640675589, 638498412, 636316821, 634130848, 631940529, 629745896,
  627546982, 625343821, 623136445, 620924886, 618709177, 616489350, 614265436, 612037467, 609805474, 607569488,
  605329539, 603085658, 600837876, 598586222, 596330726, 594071418, 591808327, 589541482, 587270912, 584996646,
  582718711, 580437137, 578151952, 575863182, 573570856, 571275001, 568975644, 566672812, 564366532, 562056831,
  559743734, 557427267, 555107458, 552784331, 550457911, 548128225, 545795298, 543459153, 541119817, 538777313,
  536431667, 534082901, 531731041, 529376109, 527018131, 524657128, 522293124, 519926143, 517556207, 515183339,
  512807562, 510428897, 508047368, 505662996, 503275803, 500885810, 498493040, 496097514, 493699252, 491298276,
  488894607, 486488266, 484079272, 481667647, 479253411, 476836583, 474417184, 471995234, 469570751, 467143757,
  464714269, 462282307, 459847890, 457411038, 454971768, 452530099, 450086050, 447639640, 445190885, 442739805,
  440286417, 437830739, 435372788, 432912583, 430450140, 427985476, 425518609, 423049556, 420578333, 418104958,
  415629446, 413151814, 410672078, 408190255, 405706361, 403220411, 400732422, 398242409, 395750388, 393256373,
  390760381, 388262427, 385762526, 383260692, 380756941, 378251287, 375743745, 373234330, 370723055, 368209936,
  365694986, 363178220, 360659651, 358139293, 355617161, 353093267, 350567625, 348040250, 345511153, 342980349,
  340447850, 337913669, 335377820, 332840315, 330301167, 327760389, 325219611, 322678833, 320138055, 317597277,
  315056499, 312515721, 309974943, 307434165, 304893387, 302352609, 299811831, 297271053, 294730275, 292189497,
  289648719, 287107941, 284567163, 282026385, 279485607, 276944829, 274404051, 271863273, 269322495, 266781717,
  264240939, 261700161, 259159383, 256618605, 254077827, 251537049, 248996271, 246455493, 243914715, 241373937,
  238833159, 236292381, 233751603, 231210825, 228670047, 226129269, 223588491, 221047713, 218506935, 215966157,
  213425379, 210884601, 208343823, 205803045, 203262267, 200721489, 198180711, 195639933, 193099155, 190558377,
  188017599, 185476821, 182936043, 180395265, 177854487, 175313709, 172772931, 170232153, 167691375, 165150597,
  162609819, 160069041, 157528263, 154987485, 152446707, 149905929, 147365151, 144824373, 142283595, 139742817,
  137202039, 134661261, 132120483, 129579705, 127038927, 124498149, 121957371, 119416593, 116875815, 114335037,
  111794259, 109253481, 106712703, 104171925, 101631147, 99090369, 96549591, 94008813, 91468035, 88927257,
  86386479, 83845701, 81304923, 78764145, 76223367, 73682589, 71141811, 68601033, 66060254, 63519475,
  60978696, 58437917, 55897138, 53356359, 50815580, 48274801, 45734022, 43193243, 40652464, 38111685,
  35570906, 33030127, 30489348, 27948569, 25407790, 22867011, 20326232, 17785453, 15244674, 12703895,
  10163116, 7622337, 5081558, 2540779, 0]

private def u130 : List Nat :=
[0, 368584036, 736448565, 1103593589, 1470019108, 1835725122, 2200711631, 2564978635, 2928526135, 3291354128,
  3653462616, 4014851599, 4375521077, 4735471050, 5094701518, 5453212482, 5811003939, 6168075891, 6524428338, 6880061280,
  7234974717, 7589168649, 7942643077, 8295397999, 8647433416, 8998749327, 9349345733, 9699222634, 10048380030, 10396817922,
  10744536308, 11091535189, 11437814565, 11783374436, 12128214802, 12472335663, 12815737020, 13158418871, 13500381217, 13841624058,
  14182147394, 14521951225, 14861035551, 15199400373, 15537045689, 15873971500, 16210177806, 16545664607, 16880431903, 17214479694,
  17547807980, 17880416763, 18212306040, 18543475812, 18873926079, 19203656841, 19532668098, 19860959850, 20188532098, 20515384840,
  20841518077, 21166931809, 21491626037, 21815600760, 22138855978, 22461391691, 22783207900, 23104304603, 23424681801, 23744339494,
  24063277682, 24381496365, 24698995543, 25015775217, 25331835385, 25647176048, 25961797206, 26275698859, 26588881007, 26901343650,
  27213086788, 27524110422, 27834414550, 28143999173, 28452864291, 28761009904, 29068436012, 29375142614, 29681129711, 29986397304,
  30290945391, 30594773973, 30897883049, 31200272620, 31501942686, 31802893246, 32103124301, 32402635852, 32701427896, 32999500435,
  33296853469, 33593486997, 33889401020, 34184595537, 34479070549, 34772826057, 35065862058, 35358178554, 35649775544, 35940653029,
  36230811008, 36520249482, 36808968450, 37096967914, 37384247871, 37670808323, 37956649269, 38241770710, 38526172645, 38809855075,
  39092817999, 39375061419, 39656585332, 39937389740, 40217474642, 40496840039, 40775485931, 41053412317, 41330619198, 41607106574,
  41882874445, 42157922810, 42432251670, 42705861025, 42978750875, 43250921219, 43522372058, 43793103392, 44063115222, 44332407546,
  44600980365, 44868833680, 45135967490, 45402381795, 45668076595, 45933051890, 46197307681, 46460843968, 46723660750, 46985758027,
  47247135800, 47507794068, 47767732832, 48026952091, 48285451846, 48543232097, 48800292844, 49056634086, 49312255824, 49567158058,
  49821340788, 50074804013, 50327547734, 50579571951, 50830876664, 51081461874, 51331327579, 51580473780, 51828900477, 52076607670,
  52323595359, 52569863544, 52815412225, 53060241401, 53304351074, 53547741242, 53790411906, 54032363066, 54273594721, 54514106872,
  54753899519, 54992972661, 55231326299, 55468960432, 55705875062, 55942070186, 56177545805, 56412301920, 56646338530, 56879655635,
  57112253235, 57344131330, 57575289919, 57805729003, 58035448583, 58264448656, 58492729224, 58720290286, 58947131842, 59173253892,
  59398656436, 59623339474, 59847303006, 60070547032, 60293071553, 60514876566, 60735962073, 60956328073, 61175974566, 61394901552,
  61613109031, 61830597003, 62047365468, 62263414426, 62478743877, 62693353822, 62907244259, 63120415188, 63332866610, 63544598524,
  63755610931, 63965903830, 64175477222, 64384331106, 64592465483, 64799880352, 65006575715, 65212551569, 65417807916, 65622344755,
  65826162087, 66029259912, 66231638230, 66433297041, 66634236345, 66834456142, 67033956432, 67232737216, 67430798493, 67628140263,
  67824762527, 68020665285, 68215848537, 68410312284, 68604056525, 68797081261, 68989386492, 69180972218, 69371838440, 69561985159,
  69751412373, 69940120083, 70128108289, 70315376992, 70501926192, 70687755889, 70872866084, 71057256777, 71240927968, 71423879657,
  71606111845, 71787624532, 71968417719, 72148491404, 72327845589, 72506480273, 72684395457, 72861591141, 73038067325, 73213824010,
  73388861195, 73563178881, 73736777068, 73909655756, 74081814945, 74253254635, 74423974825, 74593975516, 74763256708, 74931818401,
  75099660595, 75266783289, 75433186484, 75598870179, 75763834375, 75928079071, 76091604266, 76254409961, 76416496155, 76577862848,
  76738510041, 76898437731, 77057645919, 77216134605, 77373903788, 77530953468, 77687283644, 77842894316, 77997785484, 78151957147,
  78305409304, 78458141955, 78610155099, 78761448736, 78912022866, 79061877488, 79211012602, 79359428206, 79507124300, 79654100883,
  79800357955, 79945895516, 80090713565, 80234812101, 80378191124, 80520850634, 80662790629, 80804011110, 80944512076, 81084293526,
  81223355460, 81361697878, 81499320779, 81636224164, 81772408030, 81907872379, 82042617210, 82176642522, 82309948316, 82442534591,
  82574401348, 82705548586, 82835976305, 82965684505, 83094673186, 83222942349, 83350491993, 83477322119, 83603432727, 83728823817,
  83853495390, 83977447446, 84100679987, 84223193011, 84344986519, 84466060513, 84586414993, 84706049959, 84824965413, 84943161355,
  85060637787, 85177394709, 85293432122, 85408750028, 85523348427, 85637227321, 85750386711, 85862826599, 85974546985, 86085547871,
  86195829259, 86305391149, 86414233544, 86522356444, 86629759852, 86736443768, 86842408196, 86947653135, 87052178587, 87155984554,
  87259071038, 87361438040, 87463085561, 87564013603, 87664222167, 87763711255, 87862480868, 87960531007, 88057861674, 88154472869,
  88250364593, 88345536847, 88439989632, 88533722948, 88626736796, 88719031175, 88810606086, 88901461529, 88991597503, 89081014008,
  89169711044, 89257688609, 89344946703, 89431485324, 89517304472, 89602404145, 89686784342, 89770445059, 89853386296, 89935608051,
  90017110321, 90097893104, 90177956398, 90257300200, 90335924507, 90413829317, 90491014627, 90567480434, 90643226735, 90718253527,
  90792560806, 90866148570, 90939016815, 91011165538, 91082594735, 91153304404, 91223294541, 91292565143, 91361116206, 91428947728,
  91496059705, 91562452134, 91628125012, 91693078336, 91757312103, 91820826310, 91883620955, 91945696035, 92007051548, 92067687491,
  92127603863, 92186800661, 92245277884, 92303035530, 92360073597, 92416392084, 92471990991, 92526870316, 92581030059, 92634470220,
  92687190798, 92739191794, 92790473208, 92841035041, 92890877293, 92939999966, 92988403061, 93036086580, 93083050525, 93129294898,
  93174819702, 93219624940, 93263710615, 93307076730, 93349723288, 93391650294, 93432857752, 93473345666, 93513114042, 93552162884,
  93590492197, 93628101988, 93664992261, 93701163023, 93736614281, 93771346040, 93805358308, 93838651091, 93871224396, 93903078231,
  93934212603, 93964627520, 93994322989, 94023299019, 94051555617, 94079092791, 94105910549, 94132008899, 94157387850, 94182047409,
  94205987585, 94229208385, 94251709818, 94273491891, 94294554611, 94314897986, 94334522023, 94353426730, 94371612112, 94389078176,
  94405824928, 94421852373, 94437160516, 94451749361, 94465618912, 94478769172, 94491200144, 94502911829, 94513904229, 94524177343,
  94533731170, 94542565708, 94550680954, 94558076903, 94564753550, 94570710887, 94575948906, 94580467597, 94584266947, 94587346943,
  94589707570, 94591348811, 94592270649, 94592473065, 94591956040, 94590719553, 94588763584, 94586088111, 94582693112, 94578578566,
  94573744449, 94568190740, 94561917415, 94554924453, 94547211831, 94538779527, 94529627520, 94519755789, 94509164313, 94497853072,
  94485822046, 94473071218, 94459600569, 94445410082, 94430499742, 94414869533, 94398519441, 94381449454, 94363659559, 94345149746,
  94325920005, 94305970328, 94285300708, 94263911139, 94241801617, 94218972138, 94195422702, 94171153308, 94146163956, 94120454650,
  94094025393, 94066876191, 94039007052, 94010417983, 93981108995, 93951080100, 93920331311, 93888862643, 93856674111, 93823765734,
  93790137530, 93755789520, 93720721726, 93684934171, 93648426879, 93611199877, 93573253191, 93534586850, 93495200884, 93455095322,
  93414270197, 93372725541, 93330461387, 93287477770, 93243774726, 93199352290, 93154210498, 93108349390, 93061769003, 93014469375,
  92966450546, 92917712554, 92868255440, 92818079243, 92767184003, 92715569761, 92663236555, 92610184426, 92556413413, 92501923555,
  92446714890, 92390787456, 92334141290, 92276776429, 92218692907, 92159890759, 92100370018, 92040130715, 91979172880, 91917496541,
  91855101725, 91791988456, 91728156758, 91663606650, 91598338150, 91532351272, 91465646029, 91398222431, 91330080483, 91261220188,
  91191641544, 91121344547, 91050329188, 90978595454, 90906143326, 90832972782, 90759083795, 90684476331, 90609150352, 90533105812,
  90456342661, 90378860841, 90300660286, 90221740926, 90142102679, 90061745458, 89980669165, 89898873695, 89816358931, 89733124747,
  89649171006, 89564497559, 89479104244, 89392990887, 89306157299, 89218603277, 89130328600, 89041333029, 88951616344, 88861178344,
  88770018844, 88678137674, 88585534684, 88492209736, 88398162714, 88303393513, 88207902042, 88111688225, 88014752000, 87917093318,
  87818712144, 87719608456, 87619782244, 87519233509, 87417962266, 87315968540, 87213252366, 87109813791, 87005652871, 86900769675,
  86795164277, 86688836762, 86581787224, 86474015766, 86365522497, 86256307534, 86146371002, 86035713033, 85924333765, 85812233343,
  85699411918, 85585869645, 85471606685, 85356623204, 85240919372, 85124495363, 85007351356, 84889487532, 84770904080, 84651601203,
  84531579103, 84410837986, 84289378057, 84167199522, 84044302587, 83920687458, 83796354341, 83671303445, 83545534978, 83419049146,
  83291846151, 83163926196, 83035289478, 82905936192, 82775866528, 82645080675, 82513578815, 82381361126, 82248427782, 82114778951,
  81980414795, 81845335470, 81709541126, 81573031909, 81435807958, 81297869405, 81159216372, 81019848972, 80879767309, 80738971479,
  80597461566, 80455237645, 80312299779, 80168648019, 80024282405, 79879202965, 79733409713, 79586902650, 79439681763, 79291747029,
  79143098403, 78993735828, 78843659229, 78692868515, 78541363578, 78389144289, 78236210504, 78082562056, 77928198759, 77773120406,
  77617326768, 77460817593, 77303592607, 77145651509, 76986993973, 76827619647, 76667528151, 76506719078, 76345191989, 76182946417,
  76019981861, 75856297787, 75691893626, 75526768772, 75360922580, 75194354366, 75027063403, 74859048919, 74690310098, 74520846074,
  74350655930, 74179738695, 74008093341, 73835718778, 73662613853, 73488777344, 73314207954, 73138904308, 72962864948, 72786088323,
  72608572781, 72430316561, 72251317782, 72071574427, 71891084326, 71709845135, 71527854299, 71345113942, 71161626231, 70977393213,
  70792416777, 70606698854, 70420241340, 70233046814, 70045116494, 69856452207, 69667055742, 69476928851, 69286073249, 69094490613,
  68902182584, 68709150763, 68515396672, 68320921837, 68125727749, 67929815860, 67733187585, 67535844301, 67337787299, 67139017880,
  66939537306, 66739346801, 66538447550, 66336840652, 66134527214, 65931508306, 65727784957, 65523358157, 65318228857, 65112397967,
  64905866358, 64698634806, 64490704101, 64282074992, 64072748185, 63862724348, 63652004104, 63440588710, 63228479938, 63015678154,
  62802183793, 62587997132, 62373118402, 62157547909, 61941285794, 61724332151, 61506687763, 61288352624, 61069326682, 60849609837,
  60629201941, 60408102796, 60186312154, 59963829849, 59740655530, 59516788793, 59292229181, 59066976325, 58841029657, 58614388555,
  58387052485, 58159020708, 57930292871, 57700868263, 57470745960, 57239924976, 57008404262, 56776182703, 56543259281, 56309632744,
  56075301773, 55840264977, 55604520892, 55368068154, 55130905145, 54893030171, 54654441455, 54415137402, 54175116205, 53934375569,
  53692913527, 53450727924, 53207816336, 52964176556, 52719805932, 52474702106, 52228862163, 51982283376, 51734962816, 51486897418,
  51238084016, 50988519284, 50738199724, 50487121719, 50235281500, 49982675137, 49729298549, 49475147436, 49220217502, 48964504056,
  48708002202, 48450706820, 48192612556, 47933713804, 47674004693, 47413479064, 47152130456, 46889952077, 46626936869, 46363077274,
  46098365321, 45832792581, 45566350125, 45299028472, 45030817534, 44761706542, 44491683999, 44220737487, 43948853600, 43676017787,
  43402214150, 43127425206, 42851631511, 42574811222, 42296939429, 42017986434, 41738557791, 41458661422, 41178283948, 40897406384,
  40616036672, 40334171932, 40051902859, 39769055152, 39485709097, 39201861683, 38917509856, 38632650522, 38347280542, 38061396735,
  37774995874, 37488068784, 37200618053, 36912640313, 36624132146, 36335090086, 36045510612, 35755383963, 35464712711, 35173493174,
  34881721627, 34589394261, 34296500756, 34003043670, 33709019039, 33414422807, 33119250866, 32823499041, 32527163089, 32230238693,
  31932714539, 31634593099, 31335869838, 31036540135, 30736599290, 30436042522, 30134952737, 29833398313, 29531197911, 29228361144,
  28924867733, 28620712178, 28315904265, 28010422908, 27704262312, 27397511595, 27090069563, 26781930036, 26473086738, 26163533232,
  25853262962, 25542269250, 25230562393, 24918118231, 24604929641, 24290989307, 23976307783, 23660859390, 23344636338, 23027649334,
  22709871441, 22391351852, 22072043707, 21751918753, 21430967983, 21109182119, 20786551665, 20463087731, 20138759405, 19813556407,
  19487468195, 19160483890, 18832614803, 18503826918, 18174108382, 17843447005, 17511864529, 17179331804, 16845783447, 16511260006,
  16175735009, 15839171340, 15501594860, 15162945407, 14823258407, 14482459463, 14140569777, 13797560557, 13453410980, 13108105137,
  12761618754, 12413926354, 12065009039, 11714843174, 11363404262, 11010668576, 10656603807, 10301205917, 9944419576, 9586212956,
  9226552497, 8865402466, 8502724668, 8138479324, 7772622877, 7405109904, 7035891065, 6664924914, 6292139587, 5917473285,
  5540858981, 5162223152, 4781485109, 4398556426, 4013338542, 3625725897, 3235587396, 2842782075, 2447147830, 2048495077,
  1646601294, 1241194821, 831943879, 418428003, 0]

private def c169_out : List Nat :=
[0, 347034808, 693433681, 1039196336, 1384322492, 1728811869, 2072664186, 2415879164, 2758456524, 3100395989,
  3441697281, 3782360123, 4122384240, 4461769357, 4800515199, 5138621492, 5476087963, 5812914340, 6149100351, 6484645725,
  6819550192, 7153813482, 7487435327, 7820415458, 8152753607, 8484449508, 8815502894, 9145913500, 9475681061, 9804805314,
  10133285994, 10461122839, 10788315587, 11114863977, 11440767748, 11766026640, 12090640394, 12414608752, 12737931455, 13060608246,
  13382638869, 13704023068, 14024760587, 14344851173, 14664294571, 14983090528, 15301238792, 15618739111, 15935591234, 16251794911,
  16567349892, 16882255928, 17196512771, 17510120173, 17823077887, 18135385666, 18447043266, 18758050441, 19068406946, 19378112539,
  19687166976, 19995570015, 20303321414, 20610420933, 20916868331, 21222663369, 21527805807, 21832295408, 22136131934, 22439315148,
  22741844813, 23043720694, 23344942557, 23645510167, 23945423290, 24244681693, 24543285144, 24841233412, 25138526266, 25435163475,
  25731144810, 26026470042, 26321138942, 26615151283, 26908506838, 27201205380, 27493246684, 27784630525, 28075356678, 28365424920,
  28654835027, 28943586778, 29231679950, 29519114322, 29805889674, 30092005786, 30377462439, 30662259414, 30946396494, 31229873461,
  31512690099, 31794846192, 32076341524, 32357175881, 32637349049, 32916860814, 33195710964, 33473899286, 33751425569, 34028289603,
  34304491177, 34580030082, 34854906108, 35129119048, 35402668694, 35675554838, 35947777275, 36219335799, 36490230204, 36760460286,
  37030025842, 37298926668, 37567162561, 37834733320, 38101638743, 38367878629, 38633452779, 38898360992, 39162603070, 39426178815,
  39689088029, 39951330515, 40212906077, 40473814519, 40734055646, 40993629263, 41252535176, 41510773192, 41768343118, 42025244762,
  42281477932, 42537042438, 42791938089, 43046164695, 43299722067, 43552610017, 43804828356, 44056376898, 44307255455, 44557463841,
  44807001871, 45055869359, 45304066121, 45551591974, 45798446733, 46044630217, 46290142242, 46534982628, 46779151193, 47022647757,
  47265472140, 47507624163, 47749103647, 47989910413, 48230044284, 48469505083, 48708292634, 48946406760, 49183847287, 49420614039,
  49656706842, 49892125522, 50126869907, 50360939823, 50594335099, 50827055562, 51059101042, 51290471369, 51521166373, 51751185884,
  51980529733, 52209197753, 52437189775, 52664505633, 52891145160, 53117108189, 53342394556, 53567004095, 53790936641, 54014192031,
  54236770102, 54458670690, 54679893634, 54900438771, 55120305941, 55339494982, 55558005735, 55775838040, 55992991737, 56209466669,
  56425262677, 56640379604, 56854817292, 57068575586, 57281654329, 57494053367, 57705772544, 57916811706, 58127170699, 58336849371,
  58545847568, 58754165138, 58961801930, 59168757793, 59375032576, 59580626129, 59785538303, 59989768948, 60193317916, 60396185060,
  60598370232, 60799873285, 61000694072, 61200832448, 61400288268, 61599061387, 61797151660, 61994558944, 62191283096, 62387323973,
  62582681433, 62777355335, 62971345537, 63164651899, 63357274280, 63549212541, 63740466543, 63931036148, 64120921217, 64310121613,
  64498637199, 64686467838, 64873613394, 65060073732, 65245848717, 65430938214, 65615342089, 65799060209, 65982092440, 66164438650,
  66346098706, 66527072477, 66707359832, 66886960640, 67065874771, 67244102095, 67421642482, 67598495804, 67774661932, 67950140737,
  68124932093, 68299035872, 68472451947, 68645180191, 68817220479, 68988572685, 69159236684, 69329212351, 69498499561, 69667098190,
  69835008114, 70002229210, 70168761355, 70334604426, 70499758301, 70664222858, 70827997975, 70991083531, 71153479406, 71315185478,
  71476201628, 71636527735, 71796163680, 71955109344, 72113364608, 72270929354, 72427803464, 72583986820, 72739479305, 72894280802,
  73048391194, 73201810365, 73354538199, 73506574581, 73657919396, 73808572529, 73958533866, 74107803293, 74256380696, 74404265963,
  74551458980, 74697959636, 74843767819, 74988883417, 75133306319, 75277036414, 75420073593, 75562417745, 75704068762, 75845026534,
  75985290953, 76124861911, 76263739301, 76401923015, 76539412947, 76676208991, 76812311041, 76947718991, 77082432737, 77216452175,
  77349777201, 77482407712, 77614343605, 77745584777, 77876131127, 78005982553, 78135138955, 78263600232, 78391366284, 78518437012,
  78644812317, 78770492101, 78895476266, 79019764714, 79143357349, 79266254074, 79388454794, 79509959413, 79630767836, 79750879969,
  79870295717, 79989014988, 80107037689, 80224363727, 80340993010, 80456925447, 80572160947, 80686699419, 80800540774, 80913684922,
  81026131773, 81137881239, 81248933232, 81359287664, 81468944448, 81577903497, 81686164724, 81793728044, 81900593370, 82006760617,
  82112229700, 82217000535, 82321073037, 82424447123, 82527122709, 82629099711, 82730378047, 82830957633, 82930838388, 83030020229,
  83128503074, 83226286841, 83323371449, 83419756816, 83515442861, 83610429502, 83704716659, 83798304250, 83891192194, 83983380411,
  84074868819, 84165657337, 84255745884, 84345134378, 84433822738, 84521810882, 84609098729, 84695686195, 84781573199, 84866759657,
  84951245486, 85035030601, 85118114919, 85200498354, 85282180821, 85363162235, 85443442510, 85523021560, 85601899300, 85680075643,
  85757550503, 85834323795, 85910395433, 85985765331, 86060433403, 86134399564, 86207663730, 86280225815, 86352085736, 86423243408,
  86493698748, 86563451673, 86632502101, 86700849950, 86768495138, 86835437585, 86901677210, 86967213934, 87032047678, 87096178365,
  87159605917, 87222330257, 87284351310, 87345669000, 87406283254, 87466193998, 87525401159, 87583904666, 87641704448, 87698800435,
  87755192559, 87810880751, 87865864944, 87920145072, 87973721069, 88026592872, 88078760417, 88130223642, 88180982486, 88231036888,
  88280386789, 88329032131, 88376972856, 88424208908, 88470740232, 88516566772, 88561688476, 88606105290, 88649817163, 88692824043,
  88735125881, 88776722628, 88817614235, 88857800654, 88897281839, 88936057743, 88974128322, 89011493530, 89048153324, 89084107661,
  89119356497, 89153899791, 89187737502, 89220869588, 89253296009, 89285016725, 89316031696, 89346340884, 89375944249, 89404841753,
  89433033357, 89460519023, 89487298713, 89513372389, 89538740013, 89563401547, 89587356954, 89610606195, 89633149231, 89654986024,
  89676116535, 89696540725, 89716258554, 89735269981, 89753574966, 89771173467, 89788065441, 89804250845, 89819729634, 89834501764,
  89848567188, 89861925858, 89874577725, 89886522739, 89897760847, 89908291996, 89918116131, 89927233194, 89935643125, 89943345864,
  89950341346, 89956629505, 89962210271, 89967083573, 89971249337, 89974707484, 89977457933, 89979500600, 89980835396, 89981462228,
  89981381000, 89980591611, 89979093954, 89976887919, 89973973389, 89970350241, 89966018347, 89960977572, 89955227773, 89948768800,
  89941600494, 89933722710, 89925135317, 89915838200, 89905831257, 89895114397, 89883687542, 89871550625, 89858703590, 89845146393,
  89830879001, 89815901391, 89800213552, 89783815483, 89766707193, 89748888702, 89730360038, 89711121241, 89691172358, 89670513447,
  89649144575, 89627065817, 89604277257, 89580778989, 89556571113, 89531653740, 89506026990, 89479690988, 89452645868, 89424891771,
  89396428847, 89367257251, 89337377146, 89306788700, 89275492090, 89243487498, 89210775113, 89177355129, 89143227747, 89108393173,
  89072851619, 89036603303, 88999648447, 88961987280, 88923620034, 88884546946, 88844768261, 88804284226, 88763095091, 88721201111,
  88678602546, 88635299657, 88591292712, 88546581980, 88501167734, 88455050251, 88408229810, 88360706693, 88312481185, 88263553573,
  88213924147, 88163593198, 88112561020, 88060827909, 88008394162, 87955260078, 87901425956, 87846892098, 87791658807, 87735726385,
  87679095137, 87621765366, 87563737378, 87505011478, 87445587970, 87385467160, 87324649352, 87263134850, 87200923958, 87138016978,
  87074414215, 87010115978, 86945122575, 86879434312, 86813051492, 86745974416, 86678203383, 86609738689, 86540580627, 86470729491,
  86400185570, 86328949151, 86257020516, 86184399943, 86111087707, 86037084077, 85962389320, 85887003696, 85810927462, 85734160869,
  85656704163, 85578557585, 85499721369, 85420195745, 85339980936, 85259077160, 85177484630, 85095203552, 85012234124, 84928576536,
  84844230972, 84759197607, 84673476609, 84587068136, 84499972339, 84412189359, 84323719328, 84234562368, 84144718592, 84054188103,
  83962970993, 83871067345, 83778477229, 83685200704, 83591237817, 83496588602, 83401253082, 83305231265, 83208523148, 83111128712,
  83013047924, 82914280737, 82814827087, 82714686896, 82613860069, 82512346494, 82410146041, 82307258563, 82203683892, 82099421843,
  81994472208, 81888834762, 81782509255, 81675495416, 81567792950, 81459401538, 81350320834, 81240550466, 81130090034, 81018939109,
  80907097231, 80794563909, 80681338617, 80567420795, 80452809845, 80337505129, 80221505967, 80104811635, 79987421362, 79869334325,
  79750549648, 79631066396, 79510883569, 79390000099, 79268414840, 79146126562, 79023133938, 78899435532, 78775029773, 78649918543,
  78524104065, 78397588710, 78270374277, 78142462544, 78013855242, 77884554105, 77754560848, 77623877163, 77492504721, 77360445147,
  77227700069, 77094271095, 76960159811, 76825367783, 76689896528, 76553747515, 76416922246, 76279422257, 76141248951, 76002403684,
  75862887901, 75722702999, 75581850379, 75440331565, 75298147859, 75155300512, 75011790784, 74867619971, 74722789289, 74577299933,
  74431153075, 74284349866, 74136891436, 73988778922, 73840013441, 73690596056, 73540527809, 73389809750, 73238442908, 73086428353,
  72933767068, 72780459919, 72626507813, 72471911636, 72316672804, 72160791694, 72004269155, 71847106014, 71689303075, 71530861118,
  71371780901, 71212063158, 71051708599, 70890717877, 70729091655, 70566830573, 70403935247, 70240406268, 70076244203, 69911449558,
  69746022851, 69579964576, 69413275201, 69245955169, 69078004860, 68909424665, 68740214951, 68570376058, 68399908300, 68228811964,
  68057087310, 67884734572, 67711753915, 67538145517, 67363909529, 67189046073, 67013555243, 66837437104, 66660692211, 66483321521,
  66305324911, 66126702316, 65947453552, 65767578403, 65587076713, 65405948200, 65224192552, 65041809984, 64858800112, 64675162517,
  64490896746, 64306002311, 64120478686, 63934325311, 63747541688, 63560127181, 63372081114, 63183402772, 62994091508, 62804146525,
  62613566985, 62422352118, 62230501000, 62038013004, 61844887227, 61651122607, 61456718033, 61261672345, 61065984336, 60869652870,
  60672676635, 60475054267, 60276784346, 60077865397, 59878296020, 59678074622, 59477199549, 59275669085, 59073481653, 58870635512,
  58667128545, 58462958887, 58258124527, 58052623246, 57846452992, 57639611368, 57432096201, 57223904891, 57015034978, 56805483846,
  56595248771, 56384326952, 56172715460, 55960411231, 55747411110, 55533711818, 55319309951, 55104201984, 54888384223, 54671852970,
  54454604222, 54236633811, 54017937394, 53798510442, 53578348227, 53357445812, 53135798033, 52913399485, 52690244503, 52466327210,
  52241641337, 52016180286, 51789937101, 51562904429, 51335074484, 51106438999, 50876989172, 50646715626, 50415608262, 50183656201,
  49950847666, 49717169821, 49482608582, 49247148327, 49010771543, 48773458289, 48535184533, 48296521236, 48057528237, 47818232781,
  47578540448, 47338449435, 47097953653, 46857055528, 46615753200, 46374044788, 46131928392, 45889397705, 45646455178, 45403098851,
  45159326741, 44915136847, 44670522624, 44425477441, 44180008342, 43934122453, 43687799162, 43441031611, 43193836348, 42946206480,
  42698144547, 42449672239, 42200753780, 41951382026, 41701559468, 41451293535, 41200572021, 40949392496, 40697752491, 40445649529,
  40193081091, 39940049730, 39686552898, 39432582841, 39178136903, 38923217672, 38667822459, 38411959185, 38155614467, 37898769318,
  37641431678, 37383598663, 37125360965, 36866544281, 36607228894, 36347411790, 36087089912, 35826260163, 35564919401, 35303064441,
  35040692053, 34777793060, 34514370045, 34250419637, 33985938415, 33720922909, 33455369595, 33189268708, 32922622816, 32655428234,
  32387681233, 32119378001, 31850508211, 31581074419, 31311072656, 31040498863, 30769348927, 30497618668, 30225303839, 29952400119,
  29678896188, 29404794515, 29130090557, 28854779690, 28578857209, 28302318328, 28025245947, 27747708439, 27469524459, 27190703614,
  26911225620, 26631084970, 26350291445, 26068823951, 25786676688, 25503938766, 25220508986, 24936381160, 24651549005, 24366006076,
  24079745809, 23792761520, 23505063498, 23216627573, 22927446615, 22637513299, 22346838171, 22055395541, 21763177610, 21470195077,
  21176420994, 20881904543, 20586598855, 20290475663, 19993525951, 19695740429, 19397109589, 19097644528, 18797314321, 18496108674,
  18194017033, 17891028502, 17587154378, 17282360631, 16976635389, 16669966447, 16362375529, 16053833466, 15744274857, 15433740230,
  15122203091, 14809626305, 14496035707, 14181371114, 13865667925, 13548851718, 13230943667, 12911914951, 12591744717, 12270417023,
  11947907561, 11624190818, 11299247858, 10973055006, 10645587719, 10316822227, 9986726169, 9655295456, 9322474700, 8988232011,
  8652533765, 8315344156, 7976624912, 7636336168, 7294434276, 6950873708, 6605605012, 6258586616, 5909746517, 5559022757,
  5206348129, 4851648907, 4494844165, 4135845202, 3774553132, 3410862003, 3044640243, 2675746291, 2304017276, 1929262590,
  1551258279, 1169730535, 784343997, 394671037, 0]

private def c170_m0 : List Nat :=
[0, 312803651, 625003274, 936598813, 1247590209, 1557977406, 1867760347, 2176938975, 2485513233, 2793483064,
  3100848412, 3407609220, 3713765433, 4019316994, 4324263847, 4628605937, 4932343208, 5235475604, 5538003070, 5839925551,
  6141242991, 6441955336, 6742062531, 7041564521, 7340461251, 7638752667, 7936438715, 8233519341, 8529994491, 8825864111,
  9121128147, 9415786546, 9709839254, 10003286218, 10296127384, 10588362700, 10879992113, 11171015570, 11461433018, 11751244405,
  12040449678, 12329048786, 12617041676, 12904428296, 13191208595, 13477382521, 13762950022, 14047911047, 14332265545, 14616013465,
  14899154755, 15181689365, 15463617244, 15744938342, 16025652608, 16305759992, 16585260444, 16864153914, 17142440352, 17420119708,
  17697191933, 17973656977, 18249514791, 18524765326, 18799408533, 19073444363, 19346872768, 19619693698, 19891907106, 20163512943,
  20434511161, 20704901712, 20974684549, 21243859623, 21512426888, 21780386295, 22047737798, 22314481349, 22580616902, 22846144410,
  23111063826, 23375375104, 23639078198, 23902173061, 24164659648, 24426537913, 24687807810, 24948469293, 25208522317, 25467966838,
  25726802810, 25985030188, 26242648928, 26499658985, 26756060315, 27011852873, 27267036616, 27521611500, 27775577481, 28028934516,
  28281682561, 28533821573, 28785351510, 29036272328, 29286583985, 29536286439, 29785379647, 30033863568, 30281738159, 30529003379,
  30775659186, 31021705539, 31267142397, 31511969719, 31756187464, 31999795591, 32242794060, 32485182831, 32726961864, 32968131119,
  33208690557, 33448640138, 33687979822, 33926709571, 34164829346, 34402339108, 34639238819, 34875528441, 35111207935, 35346277264,
  35580736390, 35814585275, 36047823883, 36280452176, 36512470117, 36743877670, 36974674798, 37204861465, 37434437635, 37663403272,
  37891758340, 38119502804, 38346636629, 38573159780, 38799072222, 39024373920, 39249064839, 39473144946, 39696614206, 39919472586,
  40141720052, 40363356570, 40584382107, 40804796631, 41024600108, 41243792505, 41462373791, 41680343932, 41897702897, 42114450654,
  42330587171, 42546112417, 42761026360, 42975328969, 43189020213, 43402100061, 43614568483, 43826425448, 44037670926, 44248304886,
  44458327299, 44667738135, 44876537364, 45084724957, 45292300884, 45499265116, 45705617625, 45911358381, 46116487355, 46321004519,
  46524909844, 46728203302, 46930884864, 47132954503, 47334412190, 47535257897, 47735491596, 47935113260, 48134122861, 48332520371,
  48530305763, 48727479009, 48924040083, 49119988957, 49315325604, 49510049996, 49704162107, 49897661911, 50090549380, 50282824488,
  50474487208, 50665537514, 50855975380, 51045800779, 51235013686, 51423614074, 51611601917, 51798977190, 51985739867, 52171889923,
  52357427332, 52542352069, 52726664108, 52910363425, 53093449995, 53275923793, 53457784794, 53639032974, 53819668308, 53999690772,
  54179100343, 54357896996, 54536080708, 54713651455, 54890609214, 55066953961, 55242685674, 55417804329, 55592309904, 55766202377,
  55939481725, 56112147926, 56284200958, 56455640800, 56626467430, 56796680827, 56966280969, 57135267836, 57303641408, 57471401664,
  57638548584, 57805082148, 57971002336, 58136309129, 58301002507, 58465082452, 58628548945, 58791401968, 58953641503, 59115267531,
  59276280035, 59436678998, 59596464403, 59755636233, 59914194471, 60072139102, 60229470109, 60386187477, 60542291190, 60697781233,
  60852657592, 61006920252, 61160569199, 61313604419, 61466025899, 61617833625, 61769027585, 61919607766, 62069574156, 62218926742,
  62367665513, 62515790458, 62663301566, 62810198826, 62956482227, 63102151760, 63247207415, 63391649182, 63535477053, 63678691018,
  63821291069, 63963277198, 64104649397, 64245407659, 64385551976, 64525082342, 64663998750, 64802301194, 64939989667, 65077064164,
  65213524680, 65349371210, 65484603748, 65619222291, 65753226834, 65886617373, 66019393904, 66151556425, 66283104932, 66414039422,
  66544359892, 66674066340, 66803158764, 66931637162, 67059501533, 67186751875, 67313388186, 67439410466, 67564818713, 67689612927,
  67813793108, 67937359255, 68060311368, 68182649447, 68304373492, 68425483503, 68545979480, 68665861424, 68785129335, 68903783214,
  69021823062, 69139248878, 69256060664, 69372258420, 69487842147, 69602811845, 69717167515, 69830909158, 69944036773, 70056550361,
  70168449923, 70279735458, 70390406966, 70500464446, 70609907898, 70718737321, 70826952714, 70934554076, 71041541405, 71147914698,
  71253673954, 71358819169, 71463350339, 71567267461, 71670570530, 71773259542, 71875334490, 71976795368, 72077642170, 72177874887,
  72277493511, 72376498033, 72474888443, 72572664732, 72669826889, 72766374904, 72862308766, 72957628465, 73052333989, 73146425326,
  73239902466, 73332765396, 73425014106, 73516648584, 73607668819, 73698074800, 73787866516, 73877043956, 73965607109, 74053555965,
  74140890514, 74227610747, 74313716654, 74399208227, 74484085457, 74568348336, 74651996856, 74735031011, 74817450794, 74899256199,
  74980447221, 75061023855, 75140986097, 75220333944, 75299067393, 75377186442, 75454691090, 75531581336, 75607857180, 75683518623,
  75758565666, 75832998312, 75906816564, 75980020426, 76052609903, 76124585001, 76195945726, 76266692085, 76336824086, 76406341739,
  76475245053, 76543534039, 76611208709, 76678269075, 76744715150, 76810546948, 76875764485, 76940367777, 77004356840, 77067731692,
  77130492352, 77192638839, 77254171173, 77315089376, 77375393469, 77435083476, 77494159420, 77552621325, 77610469217, 77667703122,
  77724323067, 77780329080, 77835721189, 77890499423, 77944663813, 77998214389, 78051151183, 78103474226, 78155183552, 78206279195,
  78256761188, 78306629567, 78355884367, 78404525625, 78452553377, 78499967661, 78546768515, 78592955977, 78638530087, 78683490884,
  78727838409, 78771572702, 78814693803, 78857201754, 78899096597, 78940378374, 78981047127, 79021102898, 79060545730, 79099375666,
  79137592749, 79175197022, 79212188528, 79248567310, 79284333411, 79319486874, 79354027743, 79387956060, 79421271867, 79453975207,
  79486066122, 79517544654, 79548410844, 79578664733, 79608306361, 79637335768, 79665752993, 79693558075, 79720751051, 79747331959,
  79773300834, 79798657712, 79823402627, 79847535613, 79871056702, 79893965924, 79916263309, 79937948886, 79959022682, 79979484722,
  79999335030, 80018573628, 80037200537, 80055215776, 80072619361, 80089411307, 80105591627, 80121160332, 80136117430, 80150462927,
  80164196826, 80177319127, 80189829829, 80201728927, 80213016412, 80223692274, 80233756499, 80243209068, 80252049961, 80260279152,
  80267896613, 80274902311, 80281296208, 80287078263, 80292248429, 80296806655, 80300752885, 80304087058, 80306809106, 80308918956,
  80310416529, 80311301739, 80311574493, 80311234692, 80310282227, 80308716982, 80306538833, 80303747645, 80300343292, 80296325659,
  80291694641, 80286450145, 80280592087, 80274120391, 80267034990, 80259335824, 80251022841, 80242095997, 80232555257, 80222400591,
  80211631978, 80200249403, 80188252860, 80175642347, 80162417871, 80148579445, 80134127087, 80119060822, 80103380682, 80087086703,
  80070178928, 80052657406, 80034522191, 80015773343, 79996410928, 79976435016, 79955845683, 79934643009, 79912827078, 79890397980,
  79867355808, 79843700659, 79819432635, 79794551842, 79769058388, 79742952386, 79716233953, 79688903208, 79660960274, 79632405278,
  79603238349, 79573459620, 79543069224, 79512067299, 79480453987, 79448229430, 79415393772, 79381947160, 79347889741, 79313221666,
  79277943087, 79242054156, 79205555029, 79168445861, 79130726809, 79092398031, 79053459686, 79013911933, 78973754933, 78932988846,
  78891613832, 78849630053, 78807037670, 78763836843, 78720027733, 78675610501, 78630585305, 78584952305, 78538711660, 78491863526,
  78444408060, 78396345417, 78347675750, 78298399212, 78248515953, 78198026121, 78146929864, 78095227326, 78042918652, 77990003991,
  77936483489, 77882357288, 77827625528, 77772288344, 77716345869, 77659798231, 77602645554, 77544887962, 77486525574, 77427558505,
  77367986864, 77307810756, 77247030280, 77185645530, 77123656596, 77061063561, 76997866503, 76934065494, 76869660599, 76804651879,
  76739039386, 76672823168, 76606003264, 76538579708, 76470552529, 76401921746, 76332687372, 76262849410, 76192407856, 76121362697,
  76049713912, 75977461470, 75904605331, 75831145446, 75757081756, 75682414192, 75607142674, 75531267112, 75454787406, 75377703444,
  75300015102, 75221722245, 75142824725, 75063322381, 74983215040, 74902502515, 74821184605, 74739261094, 74656731753, 74573596337,
  74489854585, 74405506221, 74320550951, 74234988465, 74148818435, 74062040513, 73974654335, 73886659514, 73798055645, 73708842302,
  73619019037, 73528585379, 73437540833, 73345884880, 73253616975, 73160736546, 73067242993, 72973135688, 72878413971, 72783077151,
  72687124504, 72590555270, 72493368652, 72395563813, 72297139875, 72198095916, 72098430967, 71998144008, 71897233965, 71795699706,
  71693540036, 71590753691, 71487339331, 71383295531, 71278620771, 71173313424, 71067371729, 70960797136, 70853591076, 70745755325,
  70637291808, 70528201883, 70418486889, 70308148123, 70197186887, 70085604464, 69973402121, 69860581103, 69747142613, 69633087861,
  69518418038, 69403134315, 69287237847, 69170729742, 69053611062, 68935882906, 68817546407, 68698602571, 68579052357, 68458896816,
  68338136952, 68216773778, 68094808429, 67972241824, 67849074832, 67725308333, 67600943246, 67475980412, 67350420653, 67224264772,
  67097513552, 66970167756, 66842228160, 66713695518, 66584570535, 66454853896, 66324546297, 66193648415, 66062160968, 65930084593,
  65797419810, 65664167183, 65530327257, 65395901105, 65260888770, 65125290767, 64989107589, 64852339710, 64714987581, 64577051633,
  64438532276, 64299429898, 64159744831, 64019477420, 63878627988, 63737196836, 63595184243, 63452590466, 63309415703, 63165660165,
  63021324041, 62876407497, 62730910675, 62584833656, 62438176535, 62290939383, 62143122248, 61994725152, 61845748093, 61696191043,
  61546053951, 61395336698, 61244039180, 61092161268, 60939702806, 60786663611, 60633043473, 60478842672, 60324061887, 60168700727,
  60012758860, 59856235836, 59699131175, 59541444459, 59383175147, 59224322667, 59064886975, 58904867432, 58744263367, 58583074074,
  58421298815, 58258936818, 58095987274, 57932449442, 57768322441, 57603605355, 57438297229, 57272397176, 57105904164, 56938817119,
  56771135039, 56602856767, 56433981444, 56264507939, 56094434962, 55923761177, 55752485202, 55580605607, 55408121035, 55235029956,
  55061330788, 54887021897, 54712101593, 54536568263, 54360420103, 54183655251, 54006271784, 53828267917, 53649641704, 53470390827,
  53290513218, 53110006668, 52928868760, 52747097245, 52564689532, 52381643254, 52197955620, 52013623980, 51828645531, 51643017362,
  51456736487, 51269799793, 51082204037, 50893945882, 50705021872, 50515428428, 50325161851, 50134218274, 49942593828, 49750284342,
  49557285481, 49363592737, 49169201420, 48974106642, 48778303308, 48581786096, 48384549450, 48186587553, 47987894379, 47788463514,
  47588288217, 47387361391, 47185675548, 46983222767, 46779994652, 46575982275, 46371176137, 46165566022, 45959140940, 45751889008,
  45543797292, 45334851616, 45125036277, 44914333693, 44702723868, 44490182738, 44277253807, 44063935335, 43850287161, 43636336531,
  43421989024, 43207242837, 42992091881, 42776538581, 42560581078, 42344217492, 42127445922, 41910260061, 41692662360, 41474650858,
  41256223574, 41037378506, 40818109108, 40598408751, 40378284477, 40157743413, 39936764948, 39715342223, 39493491785, 39271206743,
  39048489636, 38825362154, 38601788520, 38377761591, 38153283859, 37928362751, 37702986062, 37477151363, 37250856184, 37024098048,
  36796874435, 36569187900, 36341035893, 36112410662, 35883309550, 35653735144, 35423684757, 35193166308, 34962166416, 34730666093,
  34498673279, 34266185089, 34033292217, 33799820359, 33565849798, 33331377520, 33096400468, 32860915544, 32624919607, 32388409473,
  32151381911, 31913827744, 31675749555, 31437143973, 31198007577, 30958336897, 30718128409, 30477372348, 30236071282, 29994221526,
  29751819351, 29508860944, 29265335980, 29021247014, 28776590077, 28531361110, 28285556000, 28039170567, 27792200563, 27544641668,
  27296482563, 27047725716, 26798366584, 26548400543, 26297822888, 26046628832, 25794901277, 25542708594, 25289869440, 25036393421,
  24782260253, 24527464429, 24272015730, 24015893062, 23759090625, 23501697529, 23243612574, 22984829573, 22725342243, 22465144139,
  22204228698, 21942589235, 21680236039, 21417144940, 21153308808, 20888720318, 20623390015, 20357292211, 20090419106, 19822781399,
  19554352142, 19285180517, 19015219655, 18744441289, 18472836403, 18200395707, 17927109692, 17652989456, 17378004075, 17102143254,
  16825396438, 16547752733, 16269223435, 15989774514, 15709394098, 15428069982, 15145823889, 14862626652, 14578412869, 14293223068,
  14007030755, 13719798794, 13431553022, 13142233255, 12851874892, 12560403511, 12267840286, 11974156396, 11679330988, 11383348120,
  11086183484, 10787811566, 10488213432, 10187365406, 9885242945, 9581822278, 9277071046, 8970985159, 8663509229, 8354611366,
  8044257946, 7732413163, 7419038745, 7104094827, 6787537761, 6469322018, 6149398148, 5827724578, 5504229304, 5178850370,
  4851520568, 4522166172, 4190706256, 3857052119, 3521104875, 3182758572, 2841881638, 2498332512, 2151948323, 1802538463,
  1449878978, 1093696059, 733654346, 369326211, 0]

private def c170_out : List Nat :=
[0, 309941085, 619281250, 928020462, 1236158688, 1543695894, 1850632048, 2156967117, 2462701068, 2767833868,
  3072365485, 3376295886, 3679625038, 3982352910, 4284479469, 4586004682, 4886928518, 5187250944, 5486971929, 5786091441,
  6084609447, 6382525916, 6679840817, 6976554118, 7272665787, 7568175793, 7863084104, 8157390690, 8451095519, 8744198560,
  9036699782, 9328599154, 9619896645, 9910592224, 10200685861, 10490177525, 10779067185, 11067354811, 11355040372, 11642123838,
  11928605179, 12214484365, 12499761366, 12784436151, 13068508691, 13351978955, 13634846914, 13917112538, 14198775798, 14479836663,
  14760295105, 15040151094, 15319404600, 15598055595, 15876104049, 16153549933, 16430393218, 16706633875, 16982271875, 17257307189,
  17531739788, 17805569644, 18078796728, 18351421012, 18623442467, 18894861065, 19165676778, 19435889578, 19705499436, 19974506324,
  20242910215, 20510711080, 20777908892, 21044503623, 21310495246, 21575883733, 21840669056, 22104851189, 22368430104, 22631405773,
  22893778170, 23155547268, 23416713039, 23677275457, 23937234496, 24196590128, 24455342327, 24713491067, 24971036321, 25227978063,
  25484316267, 25740050907, 25995181956, 26249709389, 26503633180, 26756953304, 27009669735, 27261782447, 27513291415, 27764196614,
  28014498019, 28264195604, 28513289345, 28761779216, 29009665193, 29256947252, 29503625368, 29749699516, 29995169672, 30240035812,
  30484297912, 30727955948, 30971009897, 31213459734, 31455305436, 31696546979, 31937184340, 32177217496, 32416646423, 32655471099,
  32893691501, 33131307605, 33368319390, 33604726832, 33840529910, 34075728601, 34310322883, 34544312734, 34777698132, 35010479055,
  35242655481, 35474227389, 35705194758, 35935557566, 36165315793, 36394469417, 36623018417, 36850962773, 37078302464, 37305037469,
  37531167768, 37756693341, 37981614168, 38205930229, 38429641504, 38652747973, 38875249617, 39097146416, 39318438351, 39539125402,
  39759207551, 39978684778, 40197557065, 40415824393, 40633486743, 40850544097, 41066996436, 41282843743, 41498085999, 41712723186,
  41926755286, 42140182281, 42353004154, 42565220887, 42776832463, 42987838864, 43198240073, 43408036073, 43617226847, 43825812377,
  44033792647, 44241167640, 44447937340, 44654101729, 44859660791, 45064614510, 45268962869, 45472705852, 45675843443, 45878375625,
  46080302382, 46281623698, 46482339556, 46682449941, 46881954837, 47080854227, 47279148096, 47476836427, 47673919205, 47870396414,
  48066268038, 48261534061, 48456194467, 48650249240, 48843698365, 49036541825, 49228779605, 49420411689, 49611438062, 49801858708,
  49991673611, 50180882755, 50369486125, 50557483705, 50744875480, 50931661434, 51117841552, 51303415818, 51488384216, 51672746732,
  51856503350, 52039654054, 52222198830, 52404137662, 52585470535, 52766197434, 52946318344, 53125833250, 53304742138, 53483044992,
  53660741798, 53837832541, 54014317206, 54190195780, 54365468247, 54540134594, 54714194806, 54887648869, 55060496769, 55232738493,
  55404374026, 55575403355, 55745826467, 55915643348, 56084853985, 56253458365, 56421456475, 56588848302, 56755633833, 56921813056,
  57087385959, 57252352529, 57416712754, 57580466623, 57743614124, 57906155245, 58068089975, 58229418303, 58390140218, 58550255709,
  58709764765, 58868667376, 59026963532, 59184653223, 59341736439, 59498213171, 59654083409, 59809347144, 59964004367, 60118055070,
  60271499244, 60424336880, 60576567971, 60728192509, 60879210486, 61029621895, 61179426729, 61328624981, 61477216644, 61625201712,
  61772580178, 61919352037, 62065517283, 62211075911, 62356027915, 62500373291, 62644112034, 62787244139, 62929769602, 63071688419,
  63213000587, 63353706102, 63493804960, 63633297159, 63772182696, 63910461568, 64048133773, 64185199309, 64321658174, 64457510367,
  64592755886, 64727394730, 64861426898, 64994852389, 65127671203, 65259883339, 65391488797, 65522487577, 65652879680, 65782665106,
  65911843855, 66040415929, 66168381328, 66295740053, 66422492105, 66548637486, 66674176198, 66799108242, 66923433620, 67047152333,
  67170264384, 67292769775, 67414668507, 67535960584, 67656646007, 67776724778, 67896196900, 68015062376, 68133321207, 68250973396,
  68368018945, 68484457857, 68600290134, 68715515778, 68830134791, 68944147175, 69057552932, 69170352063, 69282544570, 69394130455,
  69505109719, 69615482362, 69725248386, 69834407790, 69942960575, 70050906741, 70158246287, 70264979213, 70371105517, 70476625197,
  70581538251, 70685844677, 70789544471, 70892637630, 70995124149, 71097004023, 71198277246, 71298943811, 71399003712, 71498456940,
  71597303487, 71695543343, 71793176498, 71890202942, 71986622664, 72082435653, 72177641897, 72272241385, 72366234104, 72459620042,
  72552399187, 72644571526, 72736137046, 72827095735, 72917447581, 73007192570, 73096330691, 73184861931, 73272786277, 73360103718,
  73446814242, 73532917838, 73618414495, 73703304201, 73787586946, 73871262720, 73954331514, 74036793318, 74118648123, 74199895921,
  74280536704, 74360570465, 74439997198, 74518816896, 74597029554, 74674635167, 74751633730, 74828025240, 74903809694, 74978987090,
  75053557426, 75127520701, 75200876915, 75273626068, 75345768162, 75417303199, 75488231182, 75558552114, 75628266000, 75697372845,
  75765872655, 75833765436, 75901051197, 75967729945, 76033801690, 76099266441, 76164124209, 76228375006, 76292018844, 76355055737,
  76417485698, 76479308742, 76540524884, 76601134141, 76661136530, 76720532069, 76779320777, 76837502673, 76895077777, 76952046110,
  77008407694, 77064162551, 77119310704, 77173852177, 77227786994, 77281115181, 77333836763, 77385951767, 77437460220, 77488362150,
  77538657585, 77588346554, 77637429087, 77685905213, 77733774964, 77781038370, 77827695464, 77873746277, 77919190843, 77964029194,
  78008261364, 78051887387, 78094907297, 78137321129, 78179128917, 78220330697, 78260926504, 78300916373, 78340300340, 78379078441,
  78417250711, 78454817187, 78491777904, 78528132898, 78563882205, 78599025861, 78633563900, 78667496359, 78700823272, 78733544674,
  78765660599, 78797171081, 78828076153, 78858375849, 78888070201, 78917159241, 78945643000, 78973521508, 79000794795, 79027462890,
  79053525821, 79078983615, 79103836298, 79128083894, 79151726428, 79174763922, 79197196397, 79219023872, 79240246366, 79260863896,
  79280876478, 79300284124, 79319086847, 79337284656, 79354877559, 79371865562, 79388248669, 79404026881, 79419200198, 79433768616,
  79447732129, 79461090729, 79473844405, 79485993142, 79497536923, 79508475728, 79518809532, 79528538309, 79537662028, 79546180654,
  79554094149, 79561402470, 79568105570, 79574203398, 79579695898, 79584583009, 79588864665, 79592540794, 79595611319, 79598076157,
  79599935219, 79601188409, 79601835625, 79601876756, 79601311684, 79600140283, 79598362418, 79595977944, 79592986725, 79589388635,
  79585183559, 79580371393, 79574952043, 79568925422, 79562291451, 79555050059, 79547201184, 79538744771, 79529680773, 79520009149,
  79509729866, 79498842899, 79487348228, 79475245841, 79462535733, 79449217904, 79435292361, 79420759118, 79405618193, 79389869612,
  79373513404, 79356549606, 79338978260, 79320799413, 79302013119, 79282619436, 79262618427, 79242010158, 79220794702, 79198972135,
  79176542538, 79153505995, 79129862595, 79105612430, 79080755596, 79055292193, 79029222324, 79002546095, 78975263616, 78947375000,
  78918880364, 78889779825, 78860073505, 78829761527, 78798844020, 78767321113, 78735192935, 78702459620, 78669121302, 78635178117,
  78600630203, 78565477699, 78529720746, 78493359486, 78456394062, 78418824618, 78380651299, 78341874250, 78302493617, 78262509547,
  78221922186, 78180731681, 78138938178, 78096541825, 78053542767, 78009941150, 77965737120, 77920930822, 77875522399, 77829511994,
  77782899749, 77735685805, 77687870301, 77639453374, 77590435160, 77540815794, 77490595408, 77439774131, 77388352095, 77336329434,
  77283706278, 77230482756, 77176658993, 77122235109, 77067211222, 77011587447, 76955363892, 76898540667, 76841117876, 76783095619,
  76724473990, 76665253080, 76605432973, 76545013748, 76483995481, 76422378240, 76360162088, 76297347082, 76233933273, 76169920707,
  76105309421, 76040099448, 75974290813, 75907883536, 75840877629, 75773273098, 75705069940, 75636268144, 75566867691, 75496868553,
  75426270695, 75355074071, 75283278626, 75210884297, 75137891009, 75064298679, 74990107213, 74915316505, 74839926440, 74763936893,
  74687347725, 74610158785, 74532369911, 74453980928, 74374991647, 74295401867, 74215211372, 74134419933, 74053027305, 73971033228,
  73888437427, 73805239611, 73721439473, 73637036687, 73552030910, 73466421781, 73380208920, 73293391927, 73205970381, 73117943843,
  73029311849, 72940073914, 72850229529, 72759778160, 72668719248, 72577052207, 72484776422, 72391891251, 72298396020, 72204290023,
  72109572522, 72014242742, 71918299873, 71821743063, 71724571420, 71626784008, 71528379843, 71429357891, 71329717064, 71229456217,
  71128574140, 71027069554, 70924941106, 70822187357, 70718806773, 70614797712, 70510158400, 70404890263, 70298994708, 70192473487,
  70085328501, 69977561084, 69869172553, 69760164180, 69650537245, 69540293009, 69429432714, 69317957584, 69205868799, 69093167546,
  68979854994, 68865932292, 68751400573, 68636260922, 68520514381, 68404162026, 68287204969, 68169644194, 68051480639, 67932715333,
  67813349261, 67693383414, 67572818906, 67451656635, 67329897450, 67207542211, 67084591816, 66961047086, 66836908823, 66712177810,
  66586854810, 66460940567, 66334435836, 66207341353, 66079657803, 65951385851, 65822526175, 65693079433, 65563046324, 65432427465,
  65301223358, 65169434549, 65037061564, 64904105458, 64770566255, 64636444452, 64501740525, 64366454929, 64230588097, 64094140443,
  63957112359, 63819504216, 63681316327, 63542549021, 63403202604, 63263277360, 63122773550, 62981691415, 62840031135, 62697792906,
  62554976899, 62411583264, 62267612126, 62123063550, 61977937615, 61832234376, 61685953864, 61539096086, 61391661024, 61243648635,
  61095058851, 60945891538, 60796146577, 60645823823, 60494923104, 60343444223, 60191386955, 60038751564, 59885538714, 59731748000,
  59577379074, 59422431472, 59266904700, 59110798325, 58954111792, 58796844514, 58638996433, 58480566896, 58321555217, 58161960678,
  58001782526, 57841019974, 57679672201, 57517738451, 57355217831, 57192109410, 57028412220, 56864125361, 56699247786, 56533778410,
  56367716217, 56201060037, 56033808998, 55865961956, 55697517608, 55528474606, 55358831555, 55188587012, 55017739608, 54846287801,
  54674229996, 54501564546, 54328289749, 54154403981, 53979905426, 53804792209, 53629062394, 53452714186, 53275745627, 53098154386,
  52919938385, 52741095402, 52561623009, 52381518945, 52200780609, 52019405622, 51837391181, 51654734626, 51471433142, 51287483807,
  51102883624, 50917629470, 50731718090, 50545146137, 50357910145, 50170006522, 49981431560, 49792181381, 49602252106, 49411639552,
  49220339375, 49028347057, 48835657898, 48642266998, 48448169253, 48253359332, 48057831667, 47861580432, 47664599591, 47466882720,
  47268423068, 47069213529, 46869246605, 46668514365, 46467008405, 46264719786, 46061639000, 45857755822, 45653059252, 45447537398,
  45241177316, 45033964822, 44825884204, 44616917870, 44407045816, 44196243969, 43985054321, 43773475132, 43561566241, 43349354894,
  43136746670, 42923739765, 42710328092, 42496514075, 42282295855, 42067671551, 41852639264, 41637192686, 41421334268, 41205062049,
  40988374048, 40771268262, 40553738147, 40335777073, 40117392082, 39898590301, 39679351119, 39459667677, 39239556522, 39019010763,
  38798032939, 38576644739, 38354810388, 38132522742, 37909784293, 37686602468, 37462965062, 37238869645, 37014313749, 36789294896,
  36563810566, 36337863314, 36111450590, 35884564641, 35657202811, 35429367688, 35201056583, 34972277417, 34743016807, 34513255767,
  34283002235, 34052253328, 33821099738, 33589367162, 33357135884, 33124402888, 32891165119, 32657419478, 32423162824, 32188391972,
  31953103693, 31717288808, 31480949902, 31244083603, 31006686490, 30768755092, 30530285887, 30291269108, 30051707325, 29811596852,
  29570933959, 29329714835, 29087929154, 28845579470, 28602661816, 28359172131, 28115106303, 27870460153, 27625229432, 27379409820,
  27132989998, 26885972434, 26638352585, 26390125827, 26141287455, 25891832682, 25641844409, 25391391009, 25140291137, 24888554401,
  24636160515, 24383103973, 24129394556, 23875011170, 23619948015, 23364294201, 23107948529, 22850904811, 22593156764, 22334697943,
  22075521785, 21815621605, 21555007692, 21293655876, 21031559026, 20768709818, 20505118798, 20240760277, 19975626455, 19709728031,
  19443038056, 19175605714, 18907384135, 18638345052, 18368479448, 18097778034, 17826231302, 17553850349, 17280604251, 17006482713,
  16731475180, 16455570758, 16178780742, 15901071104, 15622429971, 15342845137, 15062338327, 14780880372, 14498405871, 14214955352,
  13930502322, 13645009644, 13358503155, 13070922671, 12782303591, 12492571493, 12201747551, 11909802944, 11616716818, 11322473232,
  11027047878, 10730415243, 10432556391, 10133447647, 9833064469, 9531383085, 9228371135, 8924024530, 8618287882, 8311129302,
  8002515164, 7692409664, 7380774528, 7067569892, 6752752108, 6436275648, 6118091061, 5798156774, 5476400783, 5152761132,
  4827170613, 4499555500, 4169834867, 3837920013, 3503712051, 3167105030, 2827967379, 2486157535, 2141512628, 1793842050,
  1442921847, 1088478211, 730175781, 367586929, 0]

private def c171_out : List Nat :=
[0, 307367068, 614137217, 920310425, 1225886671, 1530865934, 1835248193, 2139033427, 2442221615, 2744812736,
  3046806769, 3348203693, 3649003488, 3949206133, 4248811606, 4547819888, 4846230958, 5144044795, 5441261378, 5737880687,
  6033902702, 6329327402, 6624154767, 6918384777, 7212017412, 7505052651, 7797490474, 8089330861, 8380573792, 8671219247,
  8961267205, 9250717647, 9539570553, 9827825903, 10115483678, 10402543857, 10689006421, 10974871350, 11260138624, 11544808224,
  11828880130, 12112354323, 12395230783, 12677509490, 12959190425, 13240273569, 13520758903, 13800646407, 14079936062, 14358627848,
  14636721747, 14914217739, 15191115805, 15467415926, 15743118083, 16018222257, 16292728429, 16566636580, 16839946692, 17112658745,
  17384772721, 17656288601, 17927206366, 18197525998, 18467247478, 18736370787, 19004895907, 19272822820, 19540151507, 19806881949,
  20073014129, 20338548028, 20603483627, 20867820909, 21131559855, 21394700448, 21657242669, 21919186500, 22180531924, 22441278922,
  22701427477, 22960977570, 23219929184, 23478282302, 23736036906, 23993192978, 24249750500, 24505709456, 24761069827, 25015831597,
  25269994748, 25523559263, 25776525125, 26028892317, 26280660821, 26531830621, 26782401700, 27032374041, 27281747627, 27530522441,
  27778698467, 28026275688, 28273254088, 28519633651, 28765414360, 29010596198, 29255179150, 29499163199, 29742548329, 29985334524,
  30227521769, 30469110047, 30710099343, 30950489641, 31190280926, 31429473181, 31668066392, 31906060543, 32143455619, 32380251604,
  32616448484, 32852046243, 33087044866, 33321444339, 33555244647, 33788445775, 34021047708, 34253050432, 34484453932, 34715258194,
  34945463204, 35175068948, 35404075411, 35632482579, 35860290439, 36087498976, 36314108177, 36540118028, 36765528515, 36990339625,
  37214551345, 37438163661, 37661176560, 37883590028, 38105404053, 38326618621, 38547233720, 38767249336, 38986665457, 39205482070,
  39423699163, 39641316723, 39858334737, 40074753193, 40290572079, 40505791382, 40720411090, 40934431191, 41147851673, 41360672524,
  41572893732, 41784515285, 41995537171, 42205959379, 42415781896, 42625004711, 42833627813, 43041651189, 43249074828, 43455898719,
  43662122850, 43867747209, 44072771785, 44277196567, 44481021543, 44684246701, 44886872031, 45088897520, 45290323158, 45491148933,
  45691374833, 45891000847, 46090026963, 46288453170, 46486279456, 46683505810, 46880132220, 47076158675, 47271585163, 47466411672,
  47660638191, 47854264708, 48047291212, 48239717690, 48431544131, 48622770523, 48813396855, 49003423114, 49192849289, 49381675368,
  49569901339, 49757527191, 49944552911, 50130978488, 50316803910, 50502029165, 50686654241, 50870679127, 51054103810, 51236928279,
  51419152522, 51600776527, 51781800283, 51962223778, 52142047000, 52321269938, 52499892580, 52677914914, 52855336929, 53032158613,
  53208379955, 53384000944, 53559021569, 53733441818, 53907261680, 54080481144, 54253100199, 54425118834, 54596537039, 54767354802,
  54937572113, 55107188962, 55276205338, 55444621230, 55612436629, 55779651524, 55946265905, 56112279763, 56277693087, 56442505868,
  56606718097, 56770329764, 56933340860, 57095751376, 57257561303, 57418770632, 57579379355, 57739387463, 57898794948, 58057601802,
  58215808017, 58373413585, 58530418498, 58686822749, 58842626331, 58997829236, 59152431458, 59306432989, 59459833824, 59612633956,
  59764833379, 59916432086, 60067430072, 60217827332, 60367623860, 60516819651, 60665414700, 60813409002, 60960802552, 61107595346,
  61253787380, 61399378650, 61544369153, 61688758884, 61832547841, 61975736020, 62118323418, 62260310032, 62401695860, 62542480900,
  62682665149, 62822248605, 62961231267, 63099613133, 63237394202, 63374574472, 63511153943, 63647132613, 63782510482, 63917287550,
  64051463816, 64185039280, 64318013942, 64450387802, 64582160861, 64713333119, 64843904576, 64973875234, 65103245093, 65232014154,
  65360182418, 65487749887, 65614716561, 65741082443, 65866847533, 65992011833, 66116575345, 66240538070, 66363900010, 66486661167,
  66608821543, 66730381139, 66851339957, 66971697999, 67091455266, 67210611760, 67329167483, 67447122436, 67564476621, 67681230039,
  67797382691, 67912934579, 68027885703, 68142236064, 68255985663, 68369134500, 68481682575, 68593629889, 68704976440, 68815722229,
  68925867254, 69035411514, 69144355007, 69252697731, 69360439683, 69467580861, 69574121261, 69680060879, 69785399710, 69890137749,
  69994274991, 70097811429, 70200747056, 70303081864, 70404815844, 70505948986, 70606481281, 70706412717, 70805743283, 70904472967,
  71002601757, 71100129640, 71197056603, 71293382632, 71389107713, 71484231832, 71578754975, 71672677128, 71765998277, 71858718407,
  71950837503, 72042355551, 72133272537, 72223588446, 72313303265, 72402416979, 72490929574, 72578841037, 72666151354, 72752860513,
  72838968501, 72924475305, 73009380913, 73093685314, 73177388497, 73260490451, 73342991166, 73424890632, 73506188839, 73586885779,
  73666981444, 73746475827, 73825368920, 73903660718, 73981351214, 74058440403, 74134928281, 74210814844, 74286100089, 74360784014,
  74434866617, 74508347897, 74581227854, 74653506488, 74725183800, 74796259793, 74866734469, 74936607831, 75005879884, 75074550633,
  75142620083, 75210088241, 75276955114, 75343220711, 75408885040, 75473948110, 75538409932, 75602270517, 75665529877, 75728188025,
  75790244974, 75851700738, 75912555332, 75972808771, 76032461072, 76091512252, 76149962329, 76207811321, 76265059247, 76321706126,
  76377751980, 76433196829, 76488040695, 76542283600, 76595925568, 76648966622, 76701406786, 76753246084, 76804484542, 76855122186,
  76905159042, 76954595137, 77003430499, 77051665155, 77099299134, 77146332464, 77192765174, 77238597294, 77283828854, 77328459884,
  77372490414, 77415920475, 77458750098, 77500979314, 77542608154, 77583636649, 77624064831, 77663892731, 77703120381, 77741747812,
  77779775055, 77817202142, 77854029103, 77890255970, 77925882773, 77960909542, 77995336307, 78029163098, 78062389945, 78095016876,
  78127043919, 78158471102, 78189298451, 78219525993, 78249153754, 78278181759, 78306610031, 78334438593, 78361667468, 78388296676,
  78414326237, 78439756170, 78464586493, 78488817221, 78512448370, 78535479953, 78557911981, 78579744465, 78600977413, 78621610831,
  78641644725, 78661079097, 78679913948, 78698149277, 78715785080, 78732821352, 78749258084, 78765095265, 78780332881, 78794970916,
  78809009351, 78822448164, 78835287329, 78847526818, 78859166598, 78870206634, 78880646886, 78890487311, 78899727861, 78908368485,
  78916409127, 78923849725, 78930690215, 78936930525, 78942570580, 78947610297, 78952049590, 78955888364, 78959126520, 78961763951,
  78963800542, 78965236171, 78966070708, 78966304014, 78965935941, 78964966349, 78963395108, 78961222096, 78958447202, 78955070327,
  78951091379, 78946510275, 78941326940, 78935541306, 78929153312, 78922162906, 78914570042, 78906374682, 78897576794, 78888176353,
  78878173341, 78867567747, 78856359565, 78844548796, 78832135446, 78819119529, 78805501063, 78791280071, 78776456583, 78761030634,
  78745002264, 78728371519, 78711138450, 78693303113, 78674865567, 78655825878, 78636184115, 78615940351, 78595094663, 78573647132,
  78551597844, 78528946886, 78505694351, 78481840334, 78457384934, 78432328253, 78406670395, 78380411469, 78353551587, 78326090861,
  78298029407, 78269367343, 78240104793, 78210241879, 78179778725, 78148715458, 78117052206, 78084789099, 78051926269, 78018463848,
  77984401971, 77949740773, 77914480390, 77878620958, 77842162615, 77805105500, 77767449751, 77729195507, 77690342908, 77650892092,
  77610843199, 77570196367, 77528951735, 77487109440, 77444669620, 77401632412, 77357997951, 77313766372, 77268937808, 77223512392,
  77177490254, 77130871524, 77083656328, 77035844793, 76987437042, 76938433196, 76888833377, 76838637711, 76787846319, 76736459321,
  76684476832, 76631898965, 76578725828, 76524957526, 76470594159, 76415635828, 76360082627, 76303934647, 76247191974, 76189854688,
  76131922865, 76073396576, 76014275886, 75954560854, 75894251535, 75833347976, 75771850219, 75709758301, 75647072250, 75583792090,
  75519917837, 75455449501, 75390387087, 75324730591, 75258480001, 75191635297, 75124196451, 75056163428, 74987536182, 74918314660,
  74848498798, 74778088523, 74707083754, 74635484398, 74563290352, 74490501504, 74417117730, 74343138896, 74268564855, 74193395449,
  74117630508, 74041269848, 73964313274, 73886760577, 73808611534, 73729865907, 73650523445, 73570583882, 73490046935, 73408912307,
  73327179683, 73244848731, 73161919103, 73078390431, 72994262328, 72909534389, 72824206189, 72738277281, 72651747197, 72564615447,
  72476881517, 72388544869, 72299604939, 72210061137, 72119912845, 72029159416, 71937800174, 71845834410, 71753261383, 71660080317,
  71566290398, 71471890774, 71376880552, 71281258794, 71185024517, 71088176688, 70990714219, 70892635966, 70793940722, 70694627212,
  70594694085, 70494139907, 70392963150, 70291162178, 70188735225, 70085683694, 69982008970, 69877712419, 69772795750, 69667260820,
  69561108924, 69454341339, 69346959298, 69238964041, 69130356791, 69021138751, 68911311108, 68800875004, 68689831589, 68578181994,
  68465927333, 68353068701, 68239607149, 68125543682, 68010879341, 67895615203, 67779752217, 67663291288, 67546233410, 67428579534,
  67310330618, 67191487741, 67072051769, 66952023518, 66831403817, 66710193531, 66588393449, 66466004342, 66343026962, 66219462042,
  66095310296, 65970572448, 65845249203, 65719341218, 65592849129, 65465773584, 65338115212, 65209874684, 65081052589, 64951649401,
  64821665639, 64691101800, 64559958911, 64428236971, 64295936451, 64163057800, 64029601447, 63895567801, 63760957249, 63625770158,
  63490006873, 63353667685, 63216752896, 63079262789, 62941197624, 62802557640, 62663343053, 62523554021, 62383190716, 62242253288,
  62100741863, 61958656546, 61815997379, 61672764420, 61528957704, 61384577240, 61239623014, 61094094988, 60947993099, 60801317259,
  60654067314, 60506243126, 60357844531, 60208871339, 60059323334, 59909200273, 59758502398, 59607230351, 59455383709, 59302962108,
  59149965067, 58996392076, 58842242686, 58687516326, 58532212394, 58376330814, 58219870919, 58062832008, 57905213348, 57747014173,
  57588233683, 57428871043, 57268925484, 57108396099, 56947281946, 56785582045, 56623295483, 56460421202, 56296958106, 56132905167,
  55968261205, 55803025334, 55637196401, 55470773094, 55303754055, 55136137879, 54967923116, 54799108387, 54629692142, 54459672779,
  54289048644, 54117818028, 53945979299, 53773530636, 53600470158, 53426795924, 53252506131, 53077598817, 52902071649, 52725922544,
  52549149276, 52371749416, 52193720699, 52015060522, 51835766504, 51655835843, 51475265876, 51294053789, 51112196662, 50929691497,
  50746535174, 50562724440, 50378255952, 50193126247, 50007331738, 49820868722, 49633733327, 49445921679, 49257429605, 49068252768,
  48878386661, 48687826593, 48496567678, 48304604823, 48111932712, 47918545792, 47724438255, 47529604083, 47334036871, 47137729891,
  46940676061, 46742867908, 46544297530, 46344956554, 46144836075, 45943926623, 45742218013, 45539699291, 45336358615, 45132183098,
  44927158618, 44721269536, 44514498341, 44306825125, 44098225935, 43889240675, 43679867615, 43470105014, 43260012710, 43049617950,
  42838826313, 42627635996, 42416040910, 42204043480, 41991641847, 41778834131, 41565618431, 41351988440, 41137946609, 40923490978,
  40708619564, 40493330366, 40277616839, 40061472352, 39844903949, 39627918756, 39410496161, 39192629306, 38974334739, 38755605567,
  38536444330, 38316872718, 38096854955, 37876383897, 37655462035, 37434096798, 37212275980, 36989997151, 36767257842, 36544055576,
  36320387834, 36096257169, 35871661033, 35646591672, 35421046430, 35195027895, 34968533378, 34741570799, 34514126777, 34286182324,
  34057745380, 33828813061, 33599476059, 33369560071, 33139145380, 32908228972, 32676807790, 32444878737, 32212438671, 31979484407,
  31746012715, 31512014418, 31277492099, 31042442387, 30806861861, 30570747051, 30334094433, 30096894242, 29859149046, 29620855160,
  29382008855, 29142606319, 28902637225, 28662104129, 28421003062, 28179329965, 27937080725, 27694251162, 27450837029, 27206834004,
  26962230769, 26717029792, 26471226530, 26224816359, 25977794574, 25730156389, 25481984704, 25233347891, 24984064607, 24734144458,
  24483567160, 24232327206, 23980434377, 23727867579, 23474621012, 23220783786, 22966254702, 22711027572, 22455096112, 22198453879,
  21941094308, 21683010715, 21424213389, 21164678160, 20904397898, 20643365278, 20381590846, 20119048912, 19855731677, 19591649840,
  19326776453, 19061160698, 18794755706, 18527533210, 18259484194, 17990599368, 17720869223, 17450304858, 17178875347, 16906570396,
  16633379450, 16359291615, 16084318187, 15808425136, 15531600590, 15253832344, 14975142122, 14695500755, 14414842842, 14133208911,
  13850572468, 13566896378, 13282206476, 12996442579, 12709640086, 12421724575, 12132717220, 11842589200, 11551319662, 11258892664,
  10965283898, 10670467851, 10374425587, 10077133431, 9778566840, 9478702043, 9177506681, 8874976664, 8571056604, 8265714611,
  7958917061, 7650628148, 7340809600, 7029421552, 6716420356, 6401760484, 6085392484, 5767274784, 5447335381, 5125512317,
  4801738385, 4475939859, 4148035813, 3817937546, 3485546172, 3150755739, 2813434675, 2473441419, 2130613100, 1784759110,
  1435655495, 1083028447, 726542605, 365770341, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1024 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 894 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 119141304 120064880 1000000 tailC_130_1024 894 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 852319474461 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    852319474461 * 923576 ^ 300 ≤ 38 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 38 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1024, (runPrimalTours 1024 130 1024 300 (gsInitList180 1024)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1024) (b := 130) (epsP := 1024) (s_sub_b := 894) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 119141304) (bp := 120064880) (p := 923576) (q := 1000000)
    (D := 1000000000) (A := 852319474461) (B := 38) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1024 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 855) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1024 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 854) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1024 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 854) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1024 170 44000 18 c169_out = c170_out := by
  have ha0 : runPrimalTours 1024 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1024 170 44000 18 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1024 170 44000 t c169_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 1024 170 44000 14 4 c169_out).trans
        ((congrArg (runPrimalTours 1024 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1024 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 853) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1024 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1024 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 305464509 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1024 W14_D_FIN W14_EPS_172 (runCone 1024 w14OuterCone c171_out) = 305464509 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 305464509 D24 (89871565 * 89871565) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1024 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1024 1024 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1024 1024 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1024, (gsSchedUQ24_180 1024 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1024 w14OuterStages = (runPrimalTours 1024 171 W14_EPS_172 5 (runPrimalTours 1024 170 W14_EPS_172 18 (runPrimalTours 1024 169 W14_EPS_172 3 (runPrimalTours 1024 130 W14_EPS_PRE 300 (gsInitList180 1024))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1024 w14OuterStages = (runPrimalTours 1024 171 44000 5 (runPrimalTours 1024 170 44000 18 (runPrimalTours 1024 169 44000 3 (runPrimalTours 1024 130 1024 300 (gsInitList180 1024))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1024, (runPrimalTours 1024 169 44000 3 (runPrimalTours 1024 130 1024 300 (gsInitList180 1024))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1024, (runPrimalTours 1024 170 44000 18 (runPrimalTours 1024 169 44000 3 (runPrimalTours 1024 130 1024 300 (gsInitList180 1024)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1024 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1024) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1024) (le_refl 1024)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1024) (le_refl 1024)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 305464509 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1024 W14_D_FIN W14_EPS_172
            (runCone 1024 w14OuterCone (gsSchedUQ24_180 1024 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1024 W14_D_FIN W14_EPS_172 (runCone 1024 w14OuterCone c171_out) := hmono_n
      _ = 305464509 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((305464509 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((89871565 * 89871565 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
