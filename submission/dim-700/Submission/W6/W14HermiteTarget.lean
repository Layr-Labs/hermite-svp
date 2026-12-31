import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 700` Hermite Multiplier (`gamma = 4931628 / 10000 = 493.162800`)

Certifies the complete Wave-16 outer schedule (`130x160 -> 169x3 -> 170x8 -> 171x2 -> 172x13` + 3-sweep `172`-cone [514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `208065633` (`gamma_exact = 493.162667 <= 493.162800`).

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
def W14_GAMMA_NUM : Nat := 4931628
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 160 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 8 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 13 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨514, 172, W14_EPS_172⟩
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
[0, 1765595712, 3526139648, 5281631808, 7032072192, 8777460800, 10517797632, 12253082688, 13983315968, 15708497472,
  17428627200, 19143705152, 20853731328, 22558705728, 24258628352, 25953499200, 27643318272, 29328085568, 31007801088, 32682464832,
  34352076800, 36016636992, 37676145408, 39330602048, 40980006912, 42624360000, 44263661312, 45897910848, 47527108608, 49151254592,
  50770348800, 52384391232, 53993381888, 55597320768, 57196207872, 58790043200, 60378826752, 61962558528, 63541238528, 65114866752,
  66683443200, 68246967872, 69805440768, 71358861888, 72907231232, 74450548800, 75988814592, 77522028608, 79050190848, 80573301312,
  82091360000, 83604366912, 85112322048, 86615225408, 88113076992, 89605876800, 91093624832, 92576321088, 94053965568, 95526558272,
  96994099200, 98456588352, 99914025728, 101366411328, 102813745152, 104256027200, 105693257472, 107125435968, 108552562688, 109974637632,
  111391660800, 112803632192, 114210551808, 115612419648, 117009235712, 118401000000, 119787712512, 121169373248, 122545982208, 123917539392,
  125284044800, 126645498432, 128001900288, 129353250368, 130699548672, 132040795200, 133376989952, 134708132928, 136034224128, 137355263552,
  138671251200, 139982187072, 141288071168, 142588903488, 143884684032, 145175412800, 146461089792, 147741715008, 149017288448, 150287810112,
  151553280000, 152813698112, 154069064448, 155319379008, 156564641792, 157804852800, 159040012032, 160270119488, 161495175168, 162715179072,
  163930131200, 165140031552, 166344880128, 167544676928, 168739421952, 169929115200, 171113756672, 172293346368, 173467884288, 174637370432,
  175801804800, 176961187392, 178115518208, 179264797248, 180409024512, 181548200000, 182682323712, 183811395648, 184935415808, 186054384192,
  187168300800, 188277165632, 189380978688, 190479739968, 191573449472, 192662107200, 193745713152, 194824267328, 195897769728, 196966220352,
  198029619200, 199087966272, 200141261568, 201189505088, 202232696832, 203270836800, 204303924992, 205331961408, 206354946048, 207372878912,
  208385760000, 209393589312, 210396366848, 211394092608, 212386766592, 213374388800, 214356959232, 215334477888, 216306944768, 217274359872,
  218236723200, 219194034752, 220146294528, 221093502528, 222035658752, 222972763200, 223904815872, 224831816768, 225753765888, 226670663232,
  227582508800, 228489302592, 229391044608, 230287734848, 231179373312, 232065960000, 232947494912, 233823978048, 234695409408, 235561788992,
  236423116800, 237279392832, 238130617088, 238976789568, 239817910272, 240653979200, 241484996352, 242310961728, 243131875328, 243947737152,
  244758547200, 245564305472, 246365011968, 247160666688, 247951269632, 248736820800, 249517320192, 250292767808, 251063163648, 251828507712,
  252588800000, 253344040512, 254094229248, 254839366208, 255579451392, 256314484800, 257044466432, 257769396288, 258489274368, 259204100672,
  259913875200, 260618597952, 261318268928, 262012888128, 262702455552, 263386971200, 264066435072, 264740847168, 265410207488, 266074516032,
  266733772800, 267387977792, 268037131008, 268681232448, 269320282112, 269954280000, 270583226112, 271207120448, 271825963008, 272439753792,
  273048492800, 273652180032, 274250815488, 274844399168, 275432931072, 276016411200, 276594839552, 277168216128, 277736540928, 278299813952,
  278858035200, 279411204672, 279959322368, 280502388288, 281040402432, 281573364800, 282101275392, 282624134208, 283141941248, 283654696512,
  284162400000, 284665051712, 285162651648, 285655199808, 286142696192, 286625140800, 287102533632, 287574874688, 288042163968, 288504401472,
  288961587200, 289413721152, 289860803328, 290302833728, 290739812352, 291171739200, 291598614272, 292020437568, 292437209088, 292848928832,
  293255596800, 293657212992, 294053777408, 294445290048, 294831750912, 295213160000, 295589517312, 295960822848, 296327076608, 296688278592,
  297044428800, 297395527232, 297741573888, 298082568768, 298418511872, 298749403200, 299075242752, 299396030528, 299711766528, 300022450752,
  300328083200, 300628663872, 300924192768, 301214669888, 301500095232, 301780468800, 302055790592, 302326060608, 302591278848, 302851445312,
  303106560000, 303356622912, 303601634048, 303841593408, 304076500992, 304306356800, 304531160832, 304750913088, 304965613568, 305175262272,
  305379859200, 305579404352, 305773897728, 305963339328, 306147729152, 306327067200, 306501353472, 306670587968, 306834770688, 306993901632,
  307147980800, 307297008192, 307440983808, 307579907648, 307713779712, 307842600000, 307966368512, 308085085248, 308198750208, 308307363392,
  308410924800, 308509434432, 308602892288, 308691298368, 308774652672, 308852955200, 308926205952, 308994404928, 309057552128, 309115647552,
  309168691200, 309216683072, 309259623168, 309297511488, 309330348032, 309358132800, 309380865792, 309398547008, 309411176448, 309418754112,
  309421280000, 309418754112, 309411176448, 309398547008, 309380865792, 309358132800, 309330348032, 309297511488, 309259623168, 309216683072,
  309168691200, 309115647552, 309057552128, 308994404928, 308926205952, 308852955200, 308774652672, 308691298368, 308602892288, 308509434432,
  308410924800, 308307363392, 308198750208, 308085085248, 307966368512, 307842600000, 307713779712, 307579907648, 307440983808, 307297008192,
  307147980800, 306993901632, 306834770688, 306670587968, 306501353472, 306327067200, 306147729152, 305963339328, 305773897728, 305579404352,
  305379859200, 305175262272, 304965613568, 304750913088, 304531160832, 304306356800, 304076500992, 303841593408, 303601634048, 303356622912,
  303106560000, 302851445312, 302591278848, 302326060608, 302055790592, 301780468800, 301500095232, 301214669888, 300924192768, 300628663872,
  300328083200, 300022450752, 299711766528, 299396030528, 299075242752, 298749403200, 298418511872, 298082568768, 297741573888, 297395527232,
  297044428800, 296688278592, 296327076608, 295960822848, 295589517312, 295213160000, 294831750912, 294445290048, 294053777408, 293657212992,
  293255596800, 292848928832, 292437209088, 292020437568, 291598614272, 291171739200, 290739812352, 290302833728, 289860803328, 289413721152,
  288961587200, 288504401472, 288042163968, 287574874688, 287102533632, 286625140800, 286142696192, 285655199808, 285162651648, 284665051712,
  284162400000, 283654696512, 283141941248, 282624134208, 282101275392, 281573364800, 281040402432, 280502388288, 279959322368, 279411204672,
  278858035200, 278299813952, 277736540928, 277168216128, 276594839552, 276016411200, 275432931072, 274844399168, 274250815488, 273652180032,
  273048492800, 272439753792, 271825963008, 271207120448, 270583226112, 269954280000, 269320282112, 268681232448, 268037131008, 267387977792,
  266733772800, 266074516032, 265410207488, 264740847168, 264066435072, 263386971200, 262702455552, 262012888128, 261318268928, 260618597952,
  259913875200, 259204100672, 258489274368, 257769396288, 257044466432, 256314484800, 255579451392, 254839366208, 254094229248, 253344040512,
  252588800000, 251828507712, 251063163648, 250292767808, 249517320192, 248736820800, 247951269632, 247160666688, 246365011968, 245564305472,
  244758547200, 243947737152, 243131875328, 242310961728, 241484996352, 240653979200, 239817910272, 238976789568, 238130617088, 237279392832,
  236423116800, 235561788992, 234695409408, 233823978048, 232947494912, 232065960000, 231179373312, 230287734848, 229391044608, 228489302592,
  227582508800, 226670663232, 225753765888, 224831816768, 223904815872, 222972763200, 222035658752, 221093502528, 220146294528, 219194034752,
  218236723200, 217274359872, 216306944768, 215334477888, 214356959232, 213374388800, 212386766592, 211394092608, 210396366848, 209393589312,
  208385760000, 207372878912, 206354946048, 205331961408, 204303924992, 203270836800, 202232696832, 201189505088, 200141261568, 199087966272,
  198029619200, 196966220352, 195897769728, 194824267328, 193745713152, 192662107200, 191573449472, 190479739968, 189380978688, 188277165632,
  187168300800, 186054384192, 184935415808, 183811395648, 182682323712, 181548200000, 180409024512, 179264797248, 178115518208, 176961187392,
  175801804800, 174637370432, 173467884288, 172293346368, 171113756672, 169929115200, 168739421952, 167544676928, 166344880128, 165140031552,
  163930131200, 162715179072, 161495175168, 160270119488, 159040012032, 157804852800, 156564641792, 155319379008, 154069064448, 152813698112,
  151553280000, 150287810112, 149017288448, 147741715008, 146461089792, 145175412800, 143884684032, 142588903488, 141288071168, 139982187072,
  138671251200, 137355263552, 136034224128, 134708132928, 133376989952, 132040795200, 130699548672, 129353250368, 128001900288, 126645498432,
  125284044800, 123917539392, 122545982208, 121169373248, 119787712512, 118401000000, 117009235712, 115612419648, 114210551808, 112803632192,
  111391660800, 109974637632, 108552562688, 107125435968, 105693257472, 104256027200, 102813745152, 101366411328, 99914025728, 98456588352,
  96994099200, 95526558272, 94053965568, 92576321088, 91093624832, 89605876800, 88113076992, 86615225408, 85112322048, 83604366912,
  82091360000, 80573301312, 79050190848, 77522028608, 75988814592, 74450548800, 72907231232, 71358861888, 69805440768, 68246967872,
  66683443200, 65114866752, 63541238528, 61962558528, 60378826752, 58790043200, 57196207872, 55597320768, 53993381888, 52384391232,
  50770348800, 49151254592, 47527108608, 45897910848, 44263661312, 42624360000, 40980006912, 39330602048, 37676145408, 36016636992,
  34352076800, 32682464832, 31007801088, 29328085568, 27643318272, 25953499200, 24258628352, 22558705728, 20853731328, 19143705152,
  17428627200, 15708497472, 13983315968, 12253082688, 10517797632, 8777460800, 7032072192, 5281631808, 3526139648, 1765595712,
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
[0, 252282074, 503844630, 754687668, 1004811188, 1254215189, 1502899671, 1750864635, 1998110080, 2244636006,
  2490442413, 2735529302, 2979896672, 3223544524, 3466472858, 3708681674, 3950170973, 4190940755, 4430991020, 4670321769,
  4908933003, 5146824722, 5383996927, 5620449619, 5856182799, 6091196467, 6325490624, 6559065272, 6791920411, 7024056043,
  7255472168, 7486168788, 7716145904, 7945403517, 8173941629, 8401760241, 8628859354, 8855238970, 9080899090, 9305839716,
  9530060849, 9753562491, 9976344643, 10198407307, 10419750485, 10640374178, 10860278387, 11079463114, 11297928361, 11515674129,
  11732700419, 11949007233, 12164594572, 12379462437, 12593610829, 12807039750, 13019749200, 13231739180, 13443009691, 13653560733,
  13863392306, 14072504411, 14280897048, 14488570217, 14695523917, 14901758148, 15107272909, 15312068200, 15516144020, 15719500367,
  15922137240, 16124054638, 16325252559, 16525731002, 16725489965, 16924529445, 17122849441, 17320449950, 17517330969, 17713492497,
  17908934530, 18103657066, 18297660102, 18490943635, 18683507661, 18875352178, 19066477183, 19256882672, 19446568643, 19635535092,
  19823782015, 20011309410, 20198117273, 20384205601, 20569574390, 20754223637, 20938153340, 21121363495, 21303854099, 21485625149,
  21666676642, 21847008575, 22026620946, 22205513752, 22383686991, 22561140660, 22737874757, 22913889281, 23089184229, 23263759600,
  23437615393, 23610751606, 23783168238, 23954865289, 24125842758, 24296100644, 24465638948, 24634457670, 24802556810, 24969936368,
  25136596346, 25302536745, 25467757566, 25632258811, 25796040482, 25959102581, 26121445111, 26283068075, 26443971475, 26604155315,
  26763619599, 26922364331, 27080389515, 27237695155, 27394281256, 27550147824, 27705294863, 27859722379, 28013430378, 28166418866,
  28318687849, 28470237334, 28621067327, 28771177836, 28920568867, 29069240428, 29217192526, 29364425169, 29510938364, 29656732119,
  29801806442, 29946161342, 30089796826, 30232712902, 30374909578, 30516386863, 30657144764, 30797183290, 30936502448, 31075102246,
  31212982692, 31350143793, 31486585556, 31622307988, 31757311096, 31891594886, 32025159363, 32158004533, 32290130401, 32421536972,
  32552224249, 32682192235, 32811440933, 32939970344, 33067780469, 33194871308, 33321242860, 33446895123, 33571828094, 33696041769,
  33819536141, 33942311204, 34064366949, 34185703365, 34306320441, 34426218163, 34545396515, 34663855482, 34781595046, 34898615188,
  35014915889, 35130497128, 35245358885, 35359501138, 35472923865, 35585627044, 35697610653, 35808874669, 35919419070, 36029243833,
  36138348937, 36246734359, 36354400078, 36461346072, 36567572321, 36673078805, 36777865505, 36881932402, 36985279479, 37087906718,
  37189814103, 37291001620, 37391469254, 37491216992, 37590244823, 37688552736, 37786140721, 37883008770, 37979156876, 38074585033,
  38169293237, 38263281485, 38356549775, 38449098106, 38540926480, 38632034900, 38722423369, 38812091893, 38901040479, 38989269136,
  39076777874, 39163566705, 39249635642, 39334984699, 39419613893, 39503523241, 39586712763, 39669182479, 39750932411, 39831962582,
  39912273016, 39991863740, 40070734780, 40148886165, 40226317924, 40303030088, 40379022688, 40454295757, 40528849329, 40602683438,
  40675798119, 40748193409, 40819869344, 40890825962, 40961063300, 41030581398, 41099380294, 41167460028, 41234820640, 41301462169,
  41367384655, 41432588138, 41497072658, 41560838255, 41623884968, 41686212836, 41747821897, 41808712189, 41868883749, 41928336613,
  41987070817, 42045086395, 42102383379, 42158961801, 42214821692, 42269963079, 42324385989, 42378090446, 42431076473, 42483344090,
  42534893315, 42585724163, 42635836646, 42685230773, 42733906550, 42781863980, 42829103062, 42875623791, 42921426158, 42966510149,
  43010875747, 43054522929, 43097451668, 43139661930, 43181153676, 43221926862, 43261981437, 43301317342, 43339934513, 43377832878,
  43415012357, 43451472862, 43487214295, 43522236551, 43556539513, 43590123055, 43622987040, 43655131318, 43686555729, 43717260098,
  43747244236, 43776507940, 43805050988, 43832873143, 43859974184, 43886353910, 43912012135, 43936948692, 43961163427, 43984656205,
  44007426909, 44029475434, 44050801689, 44071405598, 44091287098, 44110446142, 44128882694, 44146596731, 44163588244, 44179857235,
  44195403718, 44210227717, 44224329269, 44237708420, 44250365227, 44262299757, 44273512085, 44284002296, 44293770484, 44302816751,
  44311141207, 44318743970, 44325625164, 44331784921, 44337223379, 44341940683, 44345936983, 44349212436, 44351767202, 44353601447,
  44354715341, 44355109058, 44354782777, 44353736678, 44351970952, 44349485800, 44346281426, 44342358035, 44337715832, 44332355023,
  44326275814, 44319478411, 44311963020, 44303729850, 44294779109, 44285111002, 44274725734, 44263623505, 44251804513, 44239268952,
  44226017014, 44212048887, 44197364753, 44181964790, 44165849172, 44149018067, 44131471636, 44113210037, 44094233419, 44074541928,
  44054135703, 44033014876, 44011179568, 43988629893, 43965365956, 43941387851, 43916695664, 43891289469, 43865169329, 43838335295,
  43810787407, 43782525693, 43753550167, 43723860830, 43693457670, 43662340661, 43630509761, 43597964911, 43564706038, 43530733050,
  43496045838, 43460644275, 43424528215, 43387697493, 43350151922, 43311891295, 43272915383, 43233223934, 43192816673, 43151693300,
  43109853490, 43067296890, 43024023120, 42980031772, 42935322409, 42889894562, 42843747732, 42796881384, 42749294949, 42700987821,
  42651959355, 42602208867, 42551735629, 42500538871, 42448617775, 42395971477, 42342599059, 42288499550, 42233671922, 42178115085,
  42121827886, 42064809102, 42007057438, 41948571519, 41889349885, 41829390986, 41768693170, 41707254676, 41645073623, 41582147993,
  41518475618, 41454054153, 41388881043, 41322958412, 41256288427, 41188873136, 41120714425, 41051814227, 40982174439, 40911797639,
  40840685045, 40768838484, 40696259745, 40622950580, 40548912704, 40474147794, 40398657490, 40322443395, 40245507029, 40167849920,
  40089473558, 40010379395, 39930568846, 39850043288, 39768804012, 39686852318, 39604189470, 39520816691, 39436735167, 39351945995,
  39266450283, 39180249100, 39093343476, 39005734402, 38917422827, 38828409663, 38738695780, 38648281954, 38557168975, 38465357592,
  38372848512, 38279642401, 38185739882, 38091142213, 37995851167, 37899867108, 37803190473, 37705821537, 37607760533, 37509007766,
  37409563377, 37309427461, 37208600798, 37107083384, 37004875167, 36901976048, 36798385877, 36694104457, 36589131541, 36483466962,
  36377110368, 36270061357, 36162319472, 36053884341, 35944755399, 35834932023, 35724413678, 35613199627, 35501289516, 35388682633,
  35275378055, 35161374797, 35046671809, 34931267977, 34815162280, 34698353469, 34580840224, 34462621154, 34343694795, 34224059782,
  34103714499, 33982657250, 33860886260, 33738399933, 33615196462, 33491273552, 33366629236, 33241261358, 33115167495, 32988345441,
  32860792543, 32732506442, 32603484225, 32473723164, 32343220330, 32211972658, 32079976982, 31947229976, 31813728141, 31679467862,
  31544445369, 31408656732, 31272097869, 31134764482, 30996652274, 30857756555, 30718072427, 30577594771, 30436318233, 30294237206,
  30151345821, 30007637918, 29863107035, 29717746381, 29571548898, 29424507030, 29276612803, 29127857788, 28978233057, 28827729129,
  28676335917, 28524042651, 28370837834, 28216709048, 28061642887, 27905624800, 27748638890, 27590667671, 27431691702, 27271689139,
  27110635071, 26948499802, 26785888884, 26622810241, 26459250492, 26295190654, 26130638668, 25965591653, 25800140305, 25634110324,
  25467581995, 25300552307, 25133018206, 24964976598, 24796424344, 24627358263, 24457775128, 24287665764, 24117032759, 23945872745,
  23774182304, 23601957969, 23429196221, 23255887297, 23082033770, 22907631959, 22732678138, 22557168499, 22381092720, 22204453360,
  22027246455, 21849467949, 21671113734, 21492179635, 21312661408, 21132554738, 20951848310, 20770544597, 20588639061, 20406127083,
  20223003964, 20039264921, 19854992861, 19670256163, 19484873487, 19298854446, 19112178761, 18924840932, 18736850746, 18548187115,
  18358844245, 18168911253, 17978286947, 17786965146, 17594939574, 17402203794, 17208751250, 17014575264, 16819686134, 16624059698,
  16427688834, 16230566225, 16032702427, 15834071760, 15634666433, 15434497155, 15233536988, 15031835125, 14829344707, 14626037478,
  14421904433, 14216936295, 14011123567, 13804477358, 13596966758, 13388581486, 13179311000, 12969144421, 12758093059, 12546122901,
  12333222091, 12119378440, 11904613690, 11688898690, 11472168058, 11254462343, 11035755071, 10816009128, 10595250373, 10373418646,
  10150549372, 9926568154, 9701496194, 9475304700, 9247972849, 9019484732, 8789816075, 8558941400, 8326841811, 8093493673,
  7858872486, 7622954526, 7385707483, 7147127319, 6907158704, 6665769809, 6422927076, 6178594771, 5932734699, 5685307080,
  5436268360, 5185573112, 4933171999, 4679023573, 4423055972, 4165207396, 3905410817, 3643592714, 3379672397, 3113561440,
  2845161282, 2574366363, 2301045588, 2025057993, 1746241474, 1464406447, 1179330390, 890741643, 598308427, 301610276,
  0]

private def eVec130 : List Nat :=
[0, 5989286, 11967840, 17935557, 23892330, 29838056, 35772630, 41695948, 47607907, 53508404,
  59397336, 65274601, 71140097, 76993723, 82835377, 88664960, 94482372, 100287512, 106080281, 111860581,
  117628314, 123383381, 129125686, 134855130, 140571618, 146275053, 151965340, 157642384, 163306089, 168956361,
  174593107, 180216233, 185825645, 191421253, 197002962, 202570682, 208124321, 213663790, 219188996, 224699852,
  230196266, 235678151, 241145417, 246597978, 252035745, 257458631, 262866550, 268259415, 273637142, 278999644,
  284346836, 289678636, 294994958, 300295720, 305580838, 310850231, 316103816, 321341512, 326563238, 331768913,
  336958457, 342131791, 347288836, 352429513, 357553743, 362661450, 367752556, 372826985, 377884659, 382925504,
  387949444, 392956405, 397946312, 402919091, 407874669, 412812973, 417733931, 422637471, 427523521, 432392012,
  437242871, 442076030, 446891419, 451688970, 456468613, 461230280, 465973905, 470699421, 475406761, 480095858,
  484766648, 489419066, 494053047, 498668528, 503265444, 507843733, 512403333, 516944181, 521466216, 525969377,
  530453605, 534918838, 539365017, 543792084, 548199980, 552588647, 556958028, 561308066, 565638704, 569949887,
  574241560, 578513667, 582766154, 586998967, 591212053, 595405360, 599578834, 603732425, 607866080, 611979749,
  616073382, 620146929, 624200341, 628233569, 632246565, 636239281, 640211669, 644163684, 648095280, 652006409,
  655897028, 659767092, 663616556, 667445377, 671253512, 675040918, 678807553, 682553375, 686278345, 689982420,
  693665561, 697327728, 700968882, 704588986, 708188000, 711765887, 715322611, 718858134, 722372421, 725865436,
  729337145, 732787512, 736216505, 739624088, 743010230, 746374898, 749718059, 753039684, 756339739, 759618196,
  762875023, 766110192, 769323674, 772515440, 775685461, 778833712, 781960164, 785064790, 788147566, 791208466,
  794247463, 797264535, 800259656, 803232804, 806183954, 809113085, 812020174, 814905200, 817768141, 820608977,
  823427688, 826224253, 828998654, 831750871, 834480887, 837188684, 839874243, 842537549, 845178585, 847797334,
  850393782, 852967914, 855519715, 858049170, 860556268, 863040994, 865503336, 867943282, 870360821, 872755942,
  875128633, 877478886, 879806690, 882112037, 884394918, 886655326, 888893252, 891108689, 893301631, 895472073,
  897620008, 899745432, 901848340, 903928728, 905986592, 908021931, 910034740, 912025018, 913992764, 915937976,
  917860655, 919760799, 921638410, 923493489, 925326036, 927136054, 928923545, 930688513, 932430960, 934150890,
  935848308, 937523219, 939175628, 940805541, 942412963, 943997903, 945560366, 947100361, 948617896, 950112980,
  951585621, 953035829, 954463614, 955868987, 957251958, 958612540, 959950743, 961266580, 962560064, 963831207,
  965080025, 966306530, 967510737, 968692661, 969852318, 970989722, 972104891, 973197842, 974268590, 975317154,
  976343551, 977347801, 978329920, 979289930, 980227849, 981143697, 982037494, 982909262, 983759022, 984586794,
  985392602, 986176466, 986938411, 987678459, 988396633, 989092958, 989767457, 990420155, 991051078, 991660250,
  992247697, 992813445, 993357521, 993879951, 994380762, 994859982, 995317639, 995753761, 996168376, 996561513,
  996933201, 997283469, 997612348, 997919868, 998206058, 998470951, 998714576, 998936965, 999138149, 999318162,
  999477035, 999614800, 999731491, 999827141, 999901782, 999955450, 999988178, 1000000000, 999990951, 999961066,
  999910379, 999838927, 999746745, 999633869, 999500335, 999346182, 999171446, 998976166, 998760382, 998524133,
  998267460, 997990404, 997693006, 997375308, 997037354, 996679185, 996300847, 995902384, 995483839, 995045259,
  994586690, 994108177, 993609767, 993091508, 992553447, 991995632, 991418112, 990820936, 990204153, 989567813,
  988911966, 988236663, 987541954, 986827892, 986094526, 985341911, 984570097, 983779138, 982969086, 982139995,
  981291919, 980424911, 979539026, 978634318, 977710842, 976768653, 975807807, 974828358, 973830363, 972813878,
  971778960, 970725664, 969654047, 968564167, 967456081, 966329846, 965185519, 964023158, 962842822, 961644568,
  960428455, 959194541, 957942885, 956673546, 955386581, 954082052, 952760016, 951420533, 950063662, 948689463,
  947297996, 945889321, 944463496, 943020583, 941560641, 940083731, 938589912, 937079245, 935551791, 934007610,
  932446762, 930869308, 929275308, 927664824, 926037915, 924394644, 922735069, 921059254, 919367257, 917659141,
  915934965, 914194792, 912438681, 910666694, 908878893, 907075336, 905256087, 903421205, 901570751, 899704788,
  897823374, 895926572, 894014442, 892087045, 890144442, 888186693, 886213860, 884226003, 882223183, 880205460,
  878172895, 876125548, 874063480, 871986752, 869895423, 867789554, 865669205, 863534437, 861385309, 859221882,
  857044215, 854852369, 852646402, 850426376, 848192349, 845944380, 843682531, 841406859, 839117424, 836814286,
  834497503, 832167135, 829823239, 827465921, 825095284, 822711430, 820314460, 817904476, 815481578, 813045864,
  810597435, 808136386, 805662817, 803176822, 800678497, 798167938, 795645238, 793110491, 790563789, 788005225,
  785434889, 782852872, 780259265, 777654155, 775037633, 772409784, 769770698, 767120459, 764459154, 761786868,
  759103686, 756409691, 753704966, 750989594, 748263657, 745527236, 742780412, 740023264, 737255873, 734478317,
  731690673, 728893021, 726085437, 723267996, 720440776, 717603851, 714757295, 711901184, 709035590, 706160586,
  703276246, 700382639, 697479839, 694567915, 691646938, 688716978, 685778103, 682830382, 679873883, 676908674,
  673934822, 670952392, 667961452, 664962066, 661954300, 658938218, 655913884, 652881362, 649840714, 646792003,
  643735290, 640670639, 637598109, 634517761, 631429656, 628333852, 625230410, 622119388, 619000844, 615874836,
  612741422, 609600658, 606452602, 603297308, 600134834, 596965233, 593788562, 590604874, 587414223, 584216663,
  581012247, 577801027, 574583057, 571358387, 568127070, 564889157, 561644698, 558393744, 555136345, 551872550,
  548602408, 545325969, 542043280, 538754390, 535459347, 532158197, 528850989, 525537768, 522218580, 518893472,
  515562489, 512225677, 508883079, 505534742, 502180708, 498821021, 495455726, 492084865, 488708481, 485326617,
  481939314, 478546615, 475148561, 471745193, 468336553, 464922680, 461503615, 458079397, 454650068, 451215665,
  447776227, 444331795, 440887363, 437442931, 433998499, 430554067, 427109635, 423665203, 420220771, 416776339,
  413331907, 409887475, 406443043, 402998611, 399554179, 396109747, 392665315, 389220883, 385776451, 382332019,
  378887587, 375443155, 371998723, 368554291, 365109859, 361665427, 358220995, 354776563, 351332131, 347887699,
  344443267, 340998835, 337554403, 334109971, 330665539, 327221107, 323776675, 320332243, 316887811, 313443379,
  309998947, 306554515, 303110083, 299665651, 296221219, 292776787, 289332355, 285887923, 282443491, 278999059,
  275554627, 272110195, 268665763, 265221331, 261776899, 258332467, 254888035, 251443603, 247999171, 244554739,
  241110307, 237665875, 234221443, 230777011, 227332578, 223888145, 220443712, 216999279, 213554846, 210110413,
  206665980, 203221547, 199777114, 196332681, 192888248, 189443815, 185999382, 182554949, 179110516, 175666083,
  172221650, 168777217, 165332784, 161888351, 158443918, 154999485, 151555052, 148110619, 144666186, 141221753,
  137777320, 134332887, 130888454, 127444021, 123999588, 120555155, 117110722, 113666289, 110221856, 106777423,
  103332990, 99888557, 96444124, 92999691, 89555258, 86110825, 82666392, 79221959, 75777526, 72333093,
  68888660, 65444227, 61999794, 58555361, 55110928, 51666495, 48222062, 44777629, 41333196, 37888763,
  34444330, 30999897, 27555464, 24111031, 20666598, 17222165, 13777732, 10333299, 6888866, 3444433,
  0]

private def u130 : List Nat :=
[0, 252282075, 503844631, 754687669, 1004811189, 1254215190, 1502899672, 1750864636, 1998110081, 2244636007,
  2490442414, 2735529303, 2979896673, 3223544525, 3466472859, 3708681675, 3950170974, 4190940756, 4430991021, 4670321770,
  4908933004, 5146824723, 5383996928, 5620449620, 5856182800, 6091196468, 6325490625, 6559065273, 6791920412, 7024056044,
  7255472169, 7486168789, 7716145905, 7945403518, 8173941630, 8401760242, 8628859355, 8855238971, 9080899091, 9305839717,
  9530060850, 9753562492, 9976344644, 10198407308, 10419750486, 10640374179, 10860278388, 11079463115, 11297928362, 11515674130,
  11732700420, 11949007234, 12164594573, 12379462438, 12593610830, 12807039751, 13019749201, 13231739181, 13443009692, 13653560734,
  13863392307, 14072504412, 14280897049, 14488570218, 14695523918, 14901758149, 15107272910, 15312068201, 15516144021, 15719500368,
  15922137241, 16124054639, 16325252560, 16525731003, 16725489966, 16924529446, 17122849442, 17320449951, 17517330970, 17713492498,
  17908934531, 18103657067, 18297660103, 18490943636, 18683507662, 18875352179, 19066477184, 19256882673, 19446568644, 19635535093,
  19823782016, 20011309411, 20198117274, 20384205602, 20569574391, 20754223638, 20938153341, 21121363496, 21303854100, 21485625150,
  21666676643, 21847008576, 22026620947, 22205513753, 22383686992, 22561140661, 22737874758, 22913889282, 23089184230, 23263759601,
  23437615394, 23610751607, 23783168239, 23954865290, 24125842759, 24296100645, 24465638949, 24634457671, 24802556811, 24969936369,
  25136596347, 25302536746, 25467757567, 25632258812, 25796040483, 25959102582, 26121445112, 26283068076, 26443971476, 26604155316,
  26763619600, 26922364332, 27080389516, 27237695156, 27394281257, 27550147825, 27705294864, 27859722380, 28013430379, 28166418867,
  28318687850, 28470237335, 28621067328, 28771177837, 28920568868, 29069240429, 29217192527, 29364425170, 29510938365, 29656732120,
  29801806443, 29946161343, 30089796827, 30232712903, 30374909579, 30516386864, 30657144765, 30797183291, 30936502449, 31075102247,
  31212982693, 31350143794, 31486585557, 31622307989, 31757311097, 31891594887, 32025159364, 32158004534, 32290130402, 32421536973,
  32552224250, 32682192236, 32811440934, 32939970345, 33067780470, 33194871309, 33321242861, 33446895124, 33571828095, 33696041770,
  33819536142, 33942311205, 34064366950, 34185703366, 34306320442, 34426218164, 34545396516, 34663855483, 34781595047, 34898615189,
  35014915890, 35130497129, 35245358886, 35359501139, 35472923866, 35585627045, 35697610654, 35808874670, 35919419071, 36029243834,
  36138348938, 36246734360, 36354400079, 36461346073, 36567572322, 36673078806, 36777865506, 36881932403, 36985279480, 37087906719,
  37189814104, 37291001621, 37391469255, 37491216993, 37590244824, 37688552737, 37786140722, 37883008771, 37979156877, 38074585034,
  38169293238, 38263281486, 38356549776, 38449098107, 38540926481, 38632034901, 38722423370, 38812091894, 38901040480, 38989269137,
  39076777875, 39163566706, 39249635643, 39334984700, 39419613894, 39503523242, 39586712764, 39669182480, 39750932412, 39831962583,
  39912273017, 39991863741, 40070734781, 40148886166, 40226317925, 40303030089, 40379022689, 40454295758, 40528849330, 40602683439,
  40675798120, 40748193410, 40819869345, 40890825963, 40961063301, 41030581399, 41099380295, 41167460029, 41234820641, 41301462170,
  41367384656, 41432588139, 41497072659, 41560838256, 41623884969, 41686212837, 41747821898, 41808712190, 41868883750, 41928336614,
  41987070818, 42045086396, 42102383380, 42158961802, 42214821693, 42269963080, 42324385990, 42378090447, 42431076474, 42483344091,
  42534893316, 42585724164, 42635836647, 42685230774, 42733906551, 42781863981, 42829103063, 42875623792, 42921426159, 42966510150,
  43010875748, 43054522930, 43097451669, 43139661931, 43181153677, 43221926863, 43261981438, 43301317343, 43339934514, 43377832879,
  43415012358, 43451472863, 43487214296, 43522236552, 43556539514, 43590123056, 43622987041, 43655131319, 43686555730, 43717260099,
  43747244237, 43776507941, 43805050989, 43832873144, 43859974185, 43886353911, 43912012136, 43936948693, 43961163428, 43984656206,
  44007426910, 44029475435, 44050801690, 44071405599, 44091287099, 44110446143, 44128882695, 44146596732, 44163588245, 44179857236,
  44195403719, 44210227718, 44224329270, 44237708421, 44250365228, 44262299758, 44273512086, 44284002297, 44293770485, 44302816752,
  44311141208, 44318743971, 44325625165, 44331784922, 44337223380, 44341940684, 44345936984, 44349212437, 44351767203, 44353601448,
  44354715342, 44355109059, 44354782778, 44353736679, 44351970953, 44349485801, 44346281427, 44342358036, 44337715833, 44332355024,
  44326275815, 44319478412, 44311963021, 44303729851, 44294779110, 44285111003, 44274725735, 44263623506, 44251804514, 44239268953,
  44226017015, 44212048888, 44197364754, 44181964791, 44165849173, 44149018068, 44131471637, 44113210038, 44094233420, 44074541929,
  44054135704, 44033014877, 44011179569, 43988629894, 43965365957, 43941387852, 43916695665, 43891289470, 43865169330, 43838335296,
  43810787408, 43782525694, 43753550168, 43723860831, 43693457671, 43662340662, 43630509762, 43597964912, 43564706039, 43530733051,
  43496045839, 43460644276, 43424528216, 43387697494, 43350151923, 43311891296, 43272915384, 43233223935, 43192816674, 43151693301,
  43109853491, 43067296891, 43024023121, 42980031773, 42935322410, 42889894563, 42843747733, 42796881385, 42749294950, 42700987822,
  42651959356, 42602208868, 42551735630, 42500538872, 42448617776, 42395971478, 42342599060, 42288499551, 42233671923, 42178115086,
  42121827887, 42064809103, 42007057439, 41948571520, 41889349886, 41829390987, 41768693171, 41707254677, 41645073624, 41582147994,
  41518475619, 41454054154, 41388881044, 41322958413, 41256288428, 41188873137, 41120714426, 41051814228, 40982174440, 40911797640,
  40840685046, 40768838485, 40696259746, 40622950581, 40548912705, 40474147795, 40398657491, 40322443396, 40245507030, 40167849921,
  40089473559, 40010379396, 39930568847, 39850043289, 39768804013, 39686852319, 39604189471, 39520816692, 39436735168, 39351945996,
  39266450284, 39180249101, 39093343477, 39005734403, 38917422828, 38828409664, 38738695781, 38648281955, 38557168976, 38465357593,
  38372848513, 38279642402, 38185739883, 38091142214, 37995851168, 37899867109, 37803190474, 37705821538, 37607760534, 37509007767,
  37409563378, 37309427462, 37208600799, 37107083385, 37004875168, 36901976049, 36798385878, 36694104458, 36589131542, 36483466963,
  36377110369, 36270061358, 36162319473, 36053884342, 35944755400, 35834932024, 35724413679, 35613199628, 35501289517, 35388682634,
  35275378056, 35161374798, 35046671810, 34931267978, 34815162281, 34698353470, 34580840225, 34462621155, 34343694796, 34224059783,
  34103714500, 33982657251, 33860886261, 33738399934, 33615196463, 33491273553, 33366629237, 33241261359, 33115167496, 32988345442,
  32860792544, 32732506443, 32603484226, 32473723165, 32343220331, 32211972659, 32079976983, 31947229977, 31813728142, 31679467863,
  31544445370, 31408656733, 31272097870, 31134764483, 30996652275, 30857756556, 30718072428, 30577594772, 30436318234, 30294237207,
  30151345822, 30007637919, 29863107036, 29717746382, 29571548899, 29424507031, 29276612804, 29127857789, 28978233058, 28827729130,
  28676335918, 28524042652, 28370837835, 28216709049, 28061642888, 27905624801, 27748638891, 27590667672, 27431691703, 27271689140,
  27110635072, 26948499803, 26785888885, 26622810242, 26459250493, 26295190655, 26130638669, 25965591654, 25800140306, 25634110325,
  25467581996, 25300552308, 25133018207, 24964976599, 24796424345, 24627358264, 24457775129, 24287665765, 24117032760, 23945872746,
  23774182305, 23601957970, 23429196222, 23255887298, 23082033771, 22907631960, 22732678139, 22557168500, 22381092721, 22204453361,
  22027246456, 21849467950, 21671113735, 21492179636, 21312661409, 21132554739, 20951848311, 20770544598, 20588639062, 20406127084,
  20223003965, 20039264922, 19854992862, 19670256164, 19484873488, 19298854447, 19112178762, 18924840933, 18736850747, 18548187116,
  18358844246, 18168911254, 17978286948, 17786965147, 17594939575, 17402203795, 17208751251, 17014575265, 16819686135, 16624059699,
  16427688835, 16230566226, 16032702428, 15834071761, 15634666434, 15434497156, 15233536989, 15031835126, 14829344708, 14626037479,
  14421904434, 14216936296, 14011123568, 13804477359, 13596966759, 13388581487, 13179311001, 12969144422, 12758093060, 12546122902,
  12333222092, 12119378441, 11904613691, 11688898691, 11472168059, 11254462344, 11035755072, 10816009129, 10595250374, 10373418647,
  10150549373, 9926568155, 9701496195, 9475304701, 9247972850, 9019484733, 8789816076, 8558941401, 8326841812, 8093493674,
  7858872487, 7622954527, 7385707484, 7147127320, 6907158705, 6665769810, 6422927077, 6178594772, 5932734700, 5685307081,
  5436268361, 5185573113, 4933172000, 4679023574, 4423055973, 4165207397, 3905410818, 3643592715, 3379672398, 3113561441,
  2845161283, 2574366364, 2301045589, 2025057994, 1746241475, 1464406448, 1179330391, 890741644, 598308428, 301610277,
  0]

private def c169_out : List Nat :=
[0, 230732558, 460829144, 690289476, 919113272, 1147300253, 1374850139, 1601762651, 1828037512, 2053674445,
  2278673173, 2503033422, 2726754916, 2949837383, 3172280549, 3394084142, 3615247892, 3835771528, 4055654780, 4274897380,
  4493499060, 4711459553, 4928778593, 5145455914, 5361491252, 5576884343, 5791634924, 6005742733, 6219207509, 6432028991,
  6644206919, 6855741034, 7066631077, 7276876791, 7486477919, 7695434206, 7903745395, 8111411232, 8318431464, 8524805836,
  8730534097, 8935615994, 9140051276, 9343839692, 9546980993, 9749474928, 9951321249, 10152519708, 10353070057, 10552972048,
  10752225435, 10950829971, 11148785411, 11346091509, 11542748020, 11738754699, 11934111302, 12128817585, 12322873304, 12516278215,
  12709032075, 12901134641, 13092585670, 13283384919, 13473532145, 13663027104, 13851869554, 14040059251, 14227595952, 14414479413,
  14600709391, 14786285643, 14971207925, 15155475995, 15339089610, 15522048528, 15704352506, 15886001303, 16066994678, 16247332391,
  16427014201, 16606039869, 16784409156, 16962121824, 17139177636, 17315576355, 17491317746, 17666401573, 17840827603, 18014595602,
  18187705338, 18360156580, 18531949098, 18703082663, 18873557046, 19043372020, 19212527360, 19381022840, 19548858237, 19716033329,
  19882547894, 20048401711, 20213594562, 20378126230, 20541996497, 20705205149, 20867751972, 21029636753, 21190859281, 21351419345,
  21511316737, 21670551250, 21829122678, 21987030816, 22144275461, 22300856411, 22456773465, 22612026424, 22766615090, 22920539267,
  23073798759, 23226393373, 23378322915, 23529587195, 23680186022, 23830119207, 23979386563, 24127987903, 24275923042, 24423191796,
  24569793982, 24715729418, 24860997923, 25005599318, 25149533424, 25292800064, 25435399061, 25577330240, 25718593425, 25859188443,
  25999115122, 26138373289, 26276962772, 26414883402, 26552135008, 26688717421, 26824630472, 26959873993, 27094447816, 27228351775,
  27361585702, 27494149431, 27626042796, 27757265631, 27887817770, 28017699048, 28146909299, 28275448357, 28403316056, 28530512230,
  28657036713, 28782889339, 28908069940, 29032578349, 29156414397, 29279577916, 29402068736, 29523886687, 29645031597, 29765503294,
  29885301604, 30004426352, 30122877361, 30240654454, 30357757450, 30474186168, 30589940425, 30705020034, 30819424808, 30933154557,
  31046209088, 31158588204, 31270291707, 31381319396, 31491671064, 31601346503, 31710345500, 31818667838, 31926313296, 32033281647,
  32139572660, 32245186098, 32350121718, 32454379272, 32557958503, 32660859149, 32763080937, 32864623610, 32965486925, 33065670655,
  33165174586, 33263998516, 33362142256, 33459605627, 33556388464, 33652490612, 33747911927, 33842652278, 33936711544, 34030089614,
  34122786388, 34214801777, 34306135702, 34396788093, 34486758891, 34576048046, 34664655517, 34752581272, 34839825289, 34926387554,
  35012268062, 35097466818, 35181983835, 35265819134, 35348972744, 35431444701, 35513235050, 35594343842, 35674771135, 35754516996,
  35833581496, 35911964715, 35989666738, 36066687658, 36143027573, 36218686587, 36293664810, 36367962358, 36441579354, 36514515924,
  36586772201, 36658348321, 36729244429, 36799460671, 36868997199, 36937854169, 37006031741, 37073530078, 37140349349, 37206489726,
  37271951385, 37336734504, 37400839265, 37464265853, 37527014457, 37589085267, 37650478478, 37711194285, 37771232886, 37830594482,
  37889279275, 37947287469, 38004619270, 38061274886, 38117254524, 38172558395, 38227186709, 38281139678, 38334417514, 38387020429,
  38438948637, 38490202350, 38540781782, 38590687146, 38639918654, 38688476518, 38736360953, 38783572178, 38830110410, 38875975866,
  38921168760, 38965689305, 39009537710, 39052714184, 39095218931, 39137052157, 39178214064, 39218704851, 39258524713, 39297673843,
  39336152428, 39373960652, 39411098695, 39447566732, 39483364935, 39518493469, 39552952496, 39586742173, 39619862650, 39652314072,
  39684096579, 39715210306, 39745655382, 39775431931, 39804540068, 39832979901, 39860751532, 39887855055, 39914290555, 39940058111,
  39965157791, 39989589656, 40013353758, 40036450140, 40058878835, 40080639865, 40101733244, 40122158975, 40141917050, 40161007449,
  40179430142, 40197185085, 40214272222, 40230691485, 40246442793, 40261526051, 40275941149, 40289687964, 40302766357, 40315176173,
  40326917241, 40337989375, 40348392369, 40358126002, 40367190031, 40375584197, 40383308219, 40390361797, 40396744609, 40402456310,
  40407496533, 40411864885, 40415560949, 40418584280, 40420934407, 40422610828, 40423613013, 40423940399, 40423592391, 40422568357,
  40420867628, 40418489497, 40415433214, 40411697986, 40407282972, 40402187281, 40396409968, 40389950028, 40382806395, 40374977931,
  40366463423, 40357261573, 40347370988, 40336790163, 40325517463, 40313554676, 40300903934, 40287567519, 40273547139, 40258844483,
  40243461193, 40227398915, 40210659275, 40193243879, 40175154311, 40156392108, 40136958814, 40116855951, 40096085021, 40074647505,
  40052544837, 40029778402, 40006349619, 39982259942, 39957510692, 39932103144, 39906038663, 39879318563, 39851944168, 39823916921,
  39795238045, 39765908714, 39735930109, 39705303448, 39674029870, 39642110493, 39609546414, 39576338708, 39542488429, 39507996640,
  39472864383, 39437092647, 39400682401, 39363634622, 39325950266, 39287630330, 39248675726, 39209087249, 39168865735, 39128011998,
  39086527385, 39044412203, 39001667233, 38958293232, 38914290935, 38869661055, 38824404282, 38778521282, 38732012700, 38684879121,
  38637121142, 38588739338, 38539734258, 38490106430, 38439856356, 38388984478, 38337491250, 38285377102, 38232642440, 38179287644,
  38125313031, 38070718931, 38015505649, 37959673464, 37903222629, 37846153371, 37788465891, 37730160361, 37671236888, 37611695590,
  37551536560, 37490759862, 37429365532, 37367353577, 37304724494, 37241479184, 37177617467, 37113139222, 37048044209, 36982332156,
  36916002851, 36849055959, 36781491111, 36713308470, 36644507596, 36575088018, 36505049229, 36434390687, 36363111815, 36291211999,
  36218690691, 36145547201, 36071780802, 35997390729, 35922376282, 35846736615, 35770470839, 35693578135, 35616057529, 35537908343,
  35459129627, 35379720269, 35299679110, 35219004942, 35137696509, 35055752628, 34973171940, 34889953033, 34806094441, 34721594641,
  34636452188, 34550665443, 34464232706, 34377152216, 34289422350, 34201041323, 34112006972, 34022317389, 33931970518, 33840964097,
  33749296029, 33656963875, 33563965418, 33470298015, 33375959164, 33280946207, 33185256378, 33088886833, 32991834602, 32894096581,
  32795669571, 32696550254, 32596735185, 32496220800, 32395003363, 32293079137, 32190444079, 32087093981, 31983024462, 31878230953,
  31772708688, 31666452692, 31559457761, 31451718453, 31343229065, 31233983683, 31123976000, 31013199381, 30901646833, 30789310967,
  30676183959, 30562257507, 30447522773, 30331970344, 30215590084, 30098371079, 29980301518, 29861368529, 29741557994, 29620854256,
  29499239767, 29376694553, 29253194547, 29129304999, 29005085749, 28880564043, 28755645460, 28630328197, 28504606165, 28378481789,
  28251953210, 28125018548, 27997675902, 27869918965, 27741750188, 27613167611, 27484169251, 27354753107, 27224912634, 27094641201,
  26963945852, 26832833712, 26701284171, 26569290370, 26436868857, 26304012739, 26170724556, 26037025998, 25902881289, 25768283285,
  25633234477, 25497742294, 25361794530, 25225388755, 25088522500, 24951193288, 24813398600, 24675140989, 24536417907, 24397221600,
  24257549412, 24117403931, 23976782468, 23835692943, 23694121975, 23552050576, 23409486686, 23266427421, 23122963473, 22978920539,
  22834378902, 22689335548, 22543787420, 22397731421, 22251164409, 22104083199, 21956484561, 21808359318, 21659710053, 21510533395,
  21360825923, 21210584167, 21059804603, 20908477466, 20756605324, 20604184492, 20451211241, 20297681759, 20143585719, 19988925677,
  19833697664, 19677897621, 19521521435, 19364564926, 19207023847, 19048893876, 18890163695, 18730835772, 18570905564, 18410368447,
  18249219716, 18087454585, 17925155954, 17762392195, 17598981965, 17434934870, 17270230626, 17104863726, 16938843951, 16772150207,
  16604776694, 16436812522, 16268156491, 16098802415, 15928744009, 15757974830, 15586488313, 15414277774, 15241353502, 15067691327,
  14893284119, 14718124553, 14542223175, 14365554295, 14188110114, 14009901331, 13830900998, 13651158297, 13470626359, 13289276917,
  13107100955, 12924089183, 12740232092, 12555540780, 12369984323, 12183552426, 11996234534, 11808019753, 11618919379, 11428899382,
  11237947890, 11046052698, 10853235530, 10659467217, 10464682358, 10268921481, 10072158092, 9874355056, 9675538208, 9475647365,
  9274717926, 9072675469, 8869541168, 8665286202, 8459889718, 8253335774, 8045600062, 7836657069, 7626487859, 7415068757,
  7202375220, 6988383477, 6773061169, 6556404206, 6338357200, 6118888261, 5897963765, 5675547906, 5451602412, 5226087418,
  4998959276, 4770172458, 4539677512, 4307432866, 4073366517, 3837416507, 3599515629, 3359590157, 3117559165, 2873333952,
  2626815632, 2377898253, 2126450243, 1872330041, 1615374776, 1355393840, 1092163279, 825409285, 554796497, 279897287,
  0]

private def c170_out : List Nat :=
[0, 211915122, 423228629, 633940491, 844050676, 1053559154, 1262465893, 1470770862, 1678474030, 1885575365,
  2092074836, 2297972410, 2503268055, 2707961739, 2912053428, 3115543090, 3318430691, 3520716197, 3722399573, 3923480785,
  4123959797, 4323836573, 4523111077, 4721783271, 4919853117, 5117320577, 5314185612, 5510448181, 5706108245, 5901165763,
  6095620694, 6289472997, 6482722631, 6675369554, 6867413724, 7058855099, 7249693638, 7439929298, 7629562038, 7818591816,
  8007018590, 8194842319, 8382062961, 8568680475, 8754694821, 8940105958, 9124913846, 9309118444, 9492719714, 9675717617,
  9858112114, 10039903167, 10221090738, 10401674791, 10581655289, 10761032196, 10939805478, 11117975099, 11295541026, 11472503226,
  11648861666, 11824616315, 11999767141, 12174314114, 12348257205, 12521596385, 12694331626, 12866462902, 13037990186, 13208913452,
  13379232676, 13548947834, 13718058904, 13886565863, 14054468691, 14221767367, 14388461872, 14554552188, 14720038297, 14884920183,
  15049197831, 15212871225, 15375940352, 15538405199, 15700265754, 15861522005, 16022173943, 16182221559, 16341664844, 16500503791,
  16658738393, 16816368645, 16973394542, 17129816080, 17285633256, 17440846068, 17595454514, 17749458595, 17902858310, 18055653661,
  18207844649, 18359431278, 18510413551, 18660791472, 18810565046, 18959734279, 19108299177, 19256259748, 19403615999, 19550367939,
  19696515578, 19842058925, 19986997991, 20131332787, 20275063325, 20418189617, 20560711676, 20702629515, 20843943148, 20984652588,
  21124757851, 21264258951, 21403155904, 21541448725, 21679137429, 21816222033, 21952702553, 22088579005, 22223851405, 22358519770,
  22492584117, 22626044461, 22758900820, 22891153209, 23022801645, 23153846144, 23284286721, 23414123392, 23543356172, 23671985075,
  23800010116, 23927431309, 24054248666, 24180462201, 24306071925, 24431077849, 24555479984, 24679278339, 24802472922, 24925063742,
  25047050805, 25168434116, 25289213679, 25409389497, 25528961572, 25647929904, 25766294492, 25884055333, 26001212422, 26117765753,
  26233715317, 26349061104, 26463803102, 26577941297, 26691475672, 26804406208, 26916732883, 27028455674, 27139574554, 27250089493,
  27360000459, 27469307416, 27578010325, 27686109145, 27793603830, 27900494330, 28006780592, 28112462560, 28217540171, 28322013360,
  28425882057, 28529146187, 28631805669, 28733860418, 28835310343, 28936155347, 29036395328, 29136030175, 29235059773, 29333483997,
  29431302717, 29528515793, 29625123076, 29721124409, 29816519644, 29911308641, 30005491272, 30099067421, 30192036980, 30284399851,
  30376155943, 30467305173, 30557847467, 30647782758, 30737110986, 30825832100, 30913946055, 31001452814, 31088352347, 31174644631,
  31260329649, 31345407390, 31429877851, 31513741035, 31596996950, 31679645610, 31761687035, 31843121251, 31923948290, 32004168190,
  32083780994, 32162786751, 32241185513, 32318977338, 32396162288, 32472740431, 32548711837, 32624076582, 32698834746, 32772986411,
  32846531665, 32919470599, 32991803307, 33063529887, 33134650440, 33205165070, 33275073886, 33344376997, 33413074517, 33481166561,
  33548653249, 33615534702, 33681811043, 33747482397, 33812548890, 33877010651, 33940867811, 34004120501, 34066768855, 34128813008,
  34190253095, 34251089253, 34311321620, 34370950335, 34429975537, 34488397365, 34546215959, 34603431460, 34660044008, 34716053742,
  34771460803, 34826265330, 34880467463, 34934067340, 34987065098, 35039460875, 35091254807, 35142447028, 35193037672, 35243026870,
  35292414753, 35341201449, 35389387085, 35436971786, 35483955677, 35530338886, 35576121540, 35621303761, 35665885669, 35709867380,
  35753249006, 35796030657, 35838212437, 35879794451, 35920776797, 35961159571, 36000942863, 36040126758, 36078711337, 36116696674,
  36154082840, 36190869899, 36227057910, 36262646926, 36297636993, 36332028153, 36365820440, 36399013881, 36431608498, 36463604307,
  36495001316, 36525799528, 36555998935, 36585599523, 36614601269, 36643004142, 36670808102, 36698013101, 36724619080, 36750625972,
  36776033700, 36800842176, 36825051303, 36848660973, 36871671067, 36894081457, 36915892000, 36937102543, 36957712921, 36977722955,
  36997132454, 37015941213, 37034149015, 37051755626, 37068760799, 37085164272, 37100965768, 37116164992, 37130761634, 37144755366,
  37158145843, 37170932701, 37183115557, 37194694009, 37205667635, 37216035991, 37225798613, 37234955013, 37243504679, 37251447076,
  37258781642, 37265507789, 37271624901, 37277132332, 37282029407, 37286315418, 37289989625, 37293051252, 37295499485, 37297333472,
  37298552319, 37299155087, 37299140791, 37298508395, 37297256810, 37295384889, 37292891420, 37289775124, 37286034644, 37281668541,
  37276675279, 37271053214, 37264800571, 37257918778, 37250409245, 37242273724, 37233514119, 37224131766, 37214127983, 37203504045,
  37192261233, 37180400810, 37167924020, 37154832088, 37141126197, 37126807535, 37111877272, 37096336561, 37080186535, 37063428282,
  37046062844, 37028091300, 37009514763, 36990334220, 36970550610, 36950164964, 36929178267, 36907591514, 36885405820, 36862622083,
  36839241156, 36815263899, 36790691212, 36765523918, 36739762820, 36713408703, 36686462331, 36658924451, 36630795819, 36602077171,
  36572769195, 36542872558, 36512387939, 36481315996, 36449657431, 36417412863, 36384582795, 36351167774, 36317168327, 36282585512,
  36247419354, 36211670351, 36175338981, 36138425699, 36100930942, 36062855123, 36024198637, 35984961855, 35945145093, 35904748680,
  35863772923, 35822218108, 35780084498, 35737372335, 35694081801, 35650213091, 35605766380, 35560741818, 35515139532, 35468959588,
  35422202066, 35374867022, 35326954489, 35278464475, 35229396963, 35179751911, 35129529253, 35078728856, 35027350602, 34975394347,
  34922859922, 34869747129, 34816055745, 34761786035, 34706938665, 34651513231, 34595509386, 34538926667, 34481764581, 34424022696,
  34365700458, 34306797282, 34247313111, 34187247293, 34126599144, 34065367945, 34003552945, 33941153359, 33878168367, 33814597213,
  33750439005, 33685692814, 33620357673, 33554432682, 33487916797, 33420808933, 33353108074, 33284813053, 33215922998, 33146436766,
  33076353055, 33005670519, 32934387763, 32862503345, 32790015897, 32716923878, 32643225694, 32568919699, 32494004193, 32418477551,
  32342337959, 32265583543, 32188212369, 32110222641, 32031612403, 31952379325, 31872521330, 31792036196, 31710921497, 31629174973,
  31546794023, 31463776269, 31380118910, 31295819285, 31210874581, 31125281878, 31039038178, 30952140359, 30864585168, 30776369258,
  30687489164, 30597941296, 30507721945, 30416827235, 30325253287, 30232995920, 30140050790, 30046413381, 29952078992, 29857042725,
  29761299476, 29664843915, 29567670475, 29469773331, 29371146448, 29271783403, 29171677445, 29070821469, 28969207978, 28866829042,
  28763676256, 28659740684, 28555012818, 28449482432, 28343138529, 28235969217, 28127961553, 28019101354, 27909372908, 27798758624,
  27687238498, 27574788459, 27461950619, 27348723238, 27235166155, 27121306616, 27007050199, 26892395102, 26777335236, 26661873027,
  26546006615, 26429734119, 26313053640, 26195958869, 26078452258, 25960531847, 25842195653, 25723441675, 25604263368, 25484654101,
  25364620918, 25244170945, 25123283570, 25001951935, 24880192588, 24757998636, 24635372619, 24512336227, 24388853684, 24264917846,
  24140531205, 24015701188, 23890415590, 23764671981, 23638467893, 23511800848, 23384668326, 23257072881, 23129011965, 23000477824,
  22871467802, 22741984487, 22612025190, 22481597832, 22350689030, 22219279798, 22087378074, 21954980975, 21822179193, 21688798425,
  21554918955, 21420537767, 21285651805, 21150257972, 21014353126, 20877934082, 20740997611, 20603534534, 20465547435, 20327032943,
  20187987638, 20048408048, 19908290650, 19767625679, 19626415703, 19484657037, 19342345952, 19199478636, 19056044762, 18912046886,
  18767481040, 18622343163, 18476629143, 18330334800, 18183455887, 18035988083, 17887920068, 17739254311, 17589986269, 17440111319,
  17289624755, 17138521790, 16986885325, 16834783733, 16682035669, 16528650741, 16374608663, 16219903929, 16064546320, 15908514742,
  15751803395, 15594501389, 15436507525, 15277815615, 15118419376, 14958312363, 14797488013, 14635939640, 14473677535, 14310677526,
  14146932484, 13982435084, 13817195872, 13651189159, 13484407145, 13316860528, 13148522361, 12979441827, 12809572055, 12638884780,
  12467370984, 12295021378, 12121826454, 11947797309, 11772903018, 11597133287, 11420477562, 11242924947, 11064486739, 10885128908,
  10704839582, 10523606556, 10341451554, 10158345407, 9974222714, 9789124003, 9603022781, 9415881911, 9227727230, 9038498553,
  8848231280, 8656850989, 8464378854, 8270786055, 8076051737, 7880159959, 7683086413, 7484805586, 7285298542, 7084541606,
  6882510235, 6679180659, 6474520517, 6268525720, 6061140880, 5852334107, 5642071777, 5430318084, 5217034756, 5002181928,
  4785715952, 4567591300, 4347758520, 4126176040, 3902771857, 3677484013, 3450245302, 3220981996, 2989613171, 2756050125,
  2520193971, 2281938758, 2041152915, 1797694879, 1551401780, 1302083010, 1049514615, 793422787, 533472165, 269235121,
  0]

private def c171_out : List Nat :=
[0, 210594657, 420591557, 629990677, 838791995, 1046995488, 1254601133, 1461608907, 1668018787, 1873830748,
  2079044767, 2283660820, 2487678881, 2691098926, 2893920928, 3096144862, 3297770702, 3498798420, 3699227988, 3899059379,
  4098292563, 4296927511, 4494964192, 4692402575, 4889242628, 5085484320, 5281127617, 5476172486, 5670618893, 5864466805,
  6057716187, 6250367004, 6442419222, 6633872805, 6824727719, 7014983928, 7204641398, 7393700093, 7582159978, 7770021018,
  7957283178, 8143946424, 8330010720, 8515476033, 8700342329, 8884609573, 9068277733, 9251346775, 9433816667, 9615687376,
  9796958870, 9977631119, 10157704091, 10337177756, 10516052084, 10694327046, 10872002613, 11049078758, 11225555453, 11401432671,
  11576710386, 11751388572, 11925467205, 12098946261, 12271825716, 12444105548, 12615785735, 12786866256, 12957347091, 13127228220,
  13296509624, 13465191286, 13633273188, 13800755314, 13967637649, 14133920178, 14299602887, 14464685763, 14629168793, 14793051967,
  14956335274, 15119018704, 15281102248, 15442585899, 15603469649, 15763753491, 15923437421, 16082521433, 16241005524, 16398889690,
  16556173929, 16712858240, 16868942622, 17024427075, 17179311600, 17333596198, 17487280872, 17640365624, 17792850459, 17944735381,
  18096020395, 18246705507, 18396790723, 18546276051, 18695161498, 18843447073, 18991132785, 19138218644, 19284704660, 19430590844,
  19575877208, 19720563763, 19864650522, 20008137498, 20151024704, 20293312154, 20434999862, 20576087843, 20716576111, 20856464682,
  20995753571, 21134442793, 21272532365, 21410022302, 21546912621, 21683203337, 21818894467, 21953986027, 22088478033, 22222370501,
  22355663447, 22488356887, 22620450836, 22751945310, 22882840324, 23013135892, 23142832029, 23271928748, 23400426063, 23528323987,
  23655622531, 23782321707, 23908421526, 24033921998, 24158823132, 24283124936, 24406827418, 24529930583, 24652434437, 24774338984,
  24895644226, 25016350165, 25136456800, 25255964130, 25374872153, 25493180863, 25610890254, 25728000318, 25844511045, 25960422422,
  26075734436, 26190447070, 26304560306, 26418074123, 26530988497, 26643303402, 26755018810, 26866134688, 26976651003, 27086567716,
  27195884787, 27304602171, 27412719821, 27520237685, 27627155708, 27733473831, 27839191990, 27944310117, 28048828139, 28152745979,
  28256063555, 28358780779, 28460897558, 28562413793, 28663329379, 28763644204, 28863358150, 28962471091, 29060982893, 29158893416,
  29256202509, 29352910012, 29449015774, 29544519654, 29639421522, 29733721259, 29827418754, 29920513905, 30013006617, 30104896805,
  30196184390, 30286869301, 30376951474, 30466430854, 30555307391, 30643581044, 30731251777, 30818319562, 30904784377, 30990646206,
  31075905040, 31160560876, 31244613717, 31328063570, 31410910450, 31493154376, 31574795374, 31655833475, 31736268715, 31816101136,
  31895330783, 31973957708, 32051981965, 32129403614, 32206222719, 32282439348, 32358053572, 32433065467, 32507475113, 32581282592,
  32654487990, 32727091397, 32799092906, 32870492614, 32941290619, 33011487024, 33081081932, 33150075451, 33218467692, 33286258767,
  33353448790, 33420037876, 33486026144, 33551413713, 33616200704, 33680387240, 33743973445, 33806959445, 33869345366, 33931131335,
  33992317481, 34052903933, 34112890820, 34172278273, 34231066421, 34289255396, 34346845327, 34403836346, 34460228582, 34516022165,
  34571217225, 34625813890, 34679812288, 34733212546, 34786014791, 34838219147, 34889825738, 34940834685, 34991246109, 35041060129,
  35090276861, 35138896420, 35186918922, 35234344485, 35281173225, 35327405255, 35373040685, 35418079621, 35462522165, 35506368417,
  35549618471, 35592272422, 35634330359, 35675792368, 35716658529, 35756928917, 35796603604, 35835682654, 35874166128, 35912054082,
  35949346564, 35986043617, 36022145280, 36057651584, 36092562554, 36126878208, 36160598559, 36193723613, 36226253371, 36258187825,
  36289526959, 36320270750, 36350419166, 36379972168, 36408929708, 36437291728, 36465058162, 36492228934, 36518803958, 36544783140,
  36570166374, 36594953544, 36619144523, 36642739175, 36665737351, 36688138890, 36709943619, 36731151353, 36751761893, 36771775028,
  36791190533, 36810008169, 36828227682, 36845848803, 36862871248, 36879294718, 36895118896, 36910343450, 36924968028, 36938992261,
  36952415762, 36965238123, 36977458917, 36989077697, 37000093994, 37010507316, 37020317148, 37029522950, 37038124158, 37046120181,
  37053510400, 37060294167, 37066470804, 37072039603, 37076999822, 37081350683, 37085091373, 37088221039, 37090738786, 37092643678,
  37093934730, 37094610908, 37094671126, 37094114238, 37092939037, 37091144248, 37088728520, 37085690419, 37082028416, 37077740876,
  37072826034, 37067285299, 37061120065, 37054331705, 37046921935, 37038892620, 37030245063, 37020980548, 37011100315, 37000605612,
  36989497669, 36977777697, 36965446890, 36952506397, 36938957375, 36924800962, 36910038280, 36894670430, 36878698470, 36862123412,
  36844946305, 36827168232, 36808790149, 36789812967, 36770237688, 36750065269, 36729296675, 36707932992, 36685975091, 36663423797,
  36640279943, 36616544402, 36592217970, 36567301423, 36541795520, 36515701000, 36489018584, 36461749002, 36433892965, 36405451136,
  36376424158, 36346812684, 36316617350, 36285838832, 36254477726, 36222534512, 36190009714, 36156903836, 36123217909, 36088951940,
  36054106405, 36018681759, 35982678436, 35946096851, 35908937397, 35871200446, 35832886349, 35793995403, 35754527916, 35714484175,
  35673864446, 35632668973, 35590897978, 35548551624, 35505630089, 35462133528, 35418062073, 35373415833, 35328194856, 35282399205,
  35236028919, 35189084014, 35141564480, 35093470285, 35044801370, 34995557652, 34945738983, 34895345230, 34844376233, 34792831807,
  34740711741, 34688015796, 34634744220, 34580897660, 34526475697, 34471477972, 34415904009, 34359753302, 34303025407, 34245719757,
  34187835756, 34129373332, 34070331821, 34010710528, 33950508725, 33889725649, 33828360505, 33766412463, 33703880758, 33640764488,
  33577062714, 33512774460, 33447898819, 33382434736, 33316381120, 33249736946, 33182501039, 33114672518, 33046250233, 32977232876,
  32907619093, 32837407485, 32766596604, 32695185076, 32623171354, 32550553841, 32477330886, 32403500784, 32329061908, 32254012439,
  32178350501, 32102074157, 32025181608, 31947670896, 31869539691, 31790785913, 31711407341, 31631401549, 31550766276, 31469498922,
  31387597111, 31305058043, 31221879061, 31138057352, 31053590000, 30968474012, 30882706270, 30796283526, 30709202439, 30621459549,
  30533051274, 30443973914, 30354223600, 30263796462, 30172688329, 30080894869, 29988411577, 29895233766, 29801356552, 29706774847,
  29611483338, 29515476475, 29418748452, 29321293255, 29223104483, 29124175410, 29024498957, 28924067655, 28822873605, 28720908436,
  28618163247, 28514628571, 28410294225, 28305149259, 28199181834, 28092379066, 27984726836, 27876209507, 27766809571, 27656507124,
  27545278215, 27433663236, 27321660456, 27209268135, 27096546112, 26983521633, 26870100277, 26756280241, 26642055436, 26527428287,
  26412396935, 26296959500, 26181114081, 26064854371, 25948182821, 25831097470, 25713596337, 25595677420, 25477334173, 25358559967,
  25239361844, 25119746931, 24999694617, 24879198043, 24758273756, 24636914865, 24515123909, 24392922577, 24270275094, 24147174316,
  24023622735, 23899627778, 23775177240, 23650268691, 23524899663, 23399067678, 23272770216, 23146009832, 23018783976, 22891084895,
  22762909933, 22634261678, 22505137442, 22375545144, 22245471403, 22114897231, 21983830568, 21852268529, 21720301808, 21587756101,
  21454711691, 21321165563, 21187114662, 21052555889, 20917486103, 20781902119, 20645800708, 20509172692, 20372020654, 20234341223,
  20096130978, 19957386449, 19818104112, 19678274201, 19537899286, 19396975681, 19255499657, 19113467401, 18970868588, 18827705773,
  18683974987, 18539672171, 18394793212, 18249333930, 18103290077, 17956657333, 17809424379, 17661593683, 17513160702, 17364120812,
  17214469308, 17064201403, 16913399998, 16762133466, 16610220463, 16457670595, 16304463577, 16150593904, 15996071356, 15840874839,
  15684998552, 15528531607, 15371372803, 15213515953, 15054954774, 14895682821, 14735693531, 14574980219, 14413553174, 14251388226,
  14088478245, 13924815906, 13760411754, 13595240101, 13429293147, 13262581591, 13095078485, 12926833011, 12757798300, 12587946085,
  12417267350, 12245752805, 12073392941, 11900198856, 11726139626, 11551204956, 11375384291, 11198666737, 11021063590, 10842540820,
  10663086555, 10482688589, 10301368647, 10119097561, 9935809928, 9751546277, 9566280115, 9379974305, 9192654684, 9004261068,
  8814828856, 8624283626, 8432646552, 8239888813, 8045989556, 7850932839, 7654694354, 7457248587, 7258576604, 7058654729,
  6857458419, 6654963903, 6451138822, 6245979085, 6039429306, 5831457594, 5622030325, 5411111693, 5198663426, 4984645658,
  4769014743, 4551725151, 4332727432, 4111980013, 3889410890, 3664958107, 3438554456, 3210126211, 2979592446, 2746864460,
  2511843367, 2274423215, 2034472432, 1791849456, 1546391418, 1297907708, 1046174374, 790917606, 531802044, 268400060,
  0]

private def c172_out : List Nat :=
[0, 208104689, 415617692, 622539010, 828868642, 1034606587, 1239752843, 1444307408, 1648270279, 1851641453,
  2054420927, 2256608695, 2458204753, 2659209095, 2859621714, 3059442603, 3258671753, 3457309155, 3655354799, 3852808675,
  4049670771, 4245941076, 4441619577, 4636706261, 4831201115, 5025104126, 5218415280, 5411134562, 5603261958, 5794797454,
  5985741035, 6176092685, 6365852390, 6555020135, 6743595905, 6931579684, 7118971458, 7305771212, 7491978931, 7677594601,
  7862618207, 8047049735, 8230889171, 8414136502, 8596791714, 8778854794, 8960325730, 9141204509, 9321491120, 9501185551,
  9680287791, 9858797829, 10036715656, 10214041262, 10390774637, 10566915774, 10742464664, 10917421300, 11091785675, 11265557783,
  11438737618, 11611325175, 11783320450, 11954723439, 12125534139, 12295752548, 12465378664, 12634412485, 12802854011, 12970703243,
  13137960181, 13304624827, 13470697183, 13636177252, 13801065038, 13965360545, 14129063778, 14292174743, 14454693447, 14616619896,
  14777954099, 14938696063, 15098845799, 15258403316, 15417368624, 15575741735, 15733522660, 15890711412, 16047308004, 16203312450,
  16358724765, 16513544963, 16667773060, 16821409072, 16974453016, 17126904909, 17278764769, 17430032614, 17580708463, 17730792336,
  17880284252, 18029184232, 18177492297, 18325208468, 18472332767, 18618865217, 18764805840, 18910154658, 19054911696, 19199076976,
  19342650523, 19485632361, 19628022515, 19769821009, 19911027868, 20051643117, 20191666781, 20331098885, 20469939454, 20608188514,
  20745846090, 20882912207, 21019386890, 21155270164, 21290562053, 21425262583, 21559371777, 21692889659, 21825816253, 21958151582,
  22089895669, 22221048537, 22351610207, 22481580700, 22610960037, 22739748237, 22867945320, 22995551304, 23122566207, 23248990045,
  23374822834, 23500064588, 23624715321, 23748775046, 23872243773, 23995121512, 24117408272, 24239104060, 24360208881, 24480722739,
  24600645637, 24719977576, 24838718554, 24956868568, 25074427613, 25191395681, 25307772764, 25423558850, 25538753925, 25653357972,
  25767370972, 25880792904, 25993623744, 26105863464, 26217512033, 26328569418, 26439035582, 26548910485, 26658194083, 26766886329,
  26874987170, 26982496552, 27089414414, 27195740692, 27301475317, 27406618216, 27511169310, 27615128514, 27718495739, 27821270890,
  27923453865, 28025044556, 28126042848, 28226448619, 28326261739, 28425482071, 28524109468, 28622143774, 28719584842, 28816432533,
  28912686718, 29008347276, 29103414095, 29197887075, 29291766124, 29385051158, 29477742099, 29569838878, 29661341433, 29752249708,
  29842563654, 29932283230, 30021408400, 30109939136, 30197875416, 30285217223, 30371964548, 30458117386, 30543675738, 30628639611,
  30713009019, 30796783978, 30879964512, 30962550649, 31044542422, 31125939869, 31206743035, 31286951968, 31366566719, 31445587345,
  31524013907, 31601846470, 31679085102, 31755729875, 31831780864, 31907238148, 31982101810, 32056371936, 32130048614, 32203131935,
  32275621994, 32347518889, 32418822720, 32489533589, 32559651601, 32629176862, 32698109484, 32766449578, 32834197256, 32901352633,
  32967915825, 33033886949, 33099266125, 33164053473, 33228249114, 33291853170, 33354865765, 33417287022, 33479117065, 33540356019,
  33601004010, 33661061162, 33720527601, 33779403453, 33837688842, 33895383893, 33952488731, 34009003479, 34064928260, 34120263196,
  34175008408, 34229164016, 34282730140, 34335706896, 34388094401, 34439892768, 34491102110, 34541722538, 34591754160, 34641197082,
  34690051411, 34738317257, 34785994726, 34833083922, 34879584945, 34925497892, 34970822856, 35015559926, 35059709187, 35103270723,
  35146244614, 35188630934, 35230429753, 35271641137, 35312265145, 35352301832, 35391751247, 35430613435, 35468888433, 35506576274,
  35543676984, 35580190584, 35616117087, 35651456500, 35686208824, 35720374054, 35753952178, 35786943177, 35819347023, 35851163682,
  35882393109, 35913035254, 35943090056, 35972557446, 36001437345, 36029729665, 36057434309, 36084551170, 36111080131, 36137021062,
  36162373826, 36187138274, 36211314245, 36234901566, 36257900052, 36280309505, 36302129716, 36323360460, 36344001501, 36364052588,
  36383513456, 36402383824, 36420663396, 36438351861, 36455448892, 36471954143, 36487867253, 36503187841, 36517915509, 36532049838,
  36545590390, 36558536707, 36570888309, 36582644694, 36593805337, 36604369688, 36614337173, 36623707190, 36632479112, 36640652281,
  36648226011, 36655199584, 36661572249, 36667343221, 36672511678, 36677076760, 36681037566, 36684393151, 36687142525, 36689284648,
  36690818428, 36691742714, 36692056296, 36691757893, 36690846153, 36689319639, 36687176822, 36684416067, 36681035609, 36677036816,
  36672421038, 36667189608, 36661343841, 36654885391, 36647816062, 36640137099, 36631849727, 36622955131, 36613454502, 36603349013,
  36592639820, 36581328061, 36569414830, 36556901230, 36543788346, 36530077245, 36515768975, 36500864542, 36485364906, 36469271063,
  36452584044, 36435304755, 36417434056, 36398972900, 36379922192, 36360282848, 36340055904, 36319242183, 36297842461, 36275857524,
  36253288196, 36230135227, 36206399347, 36182081267, 36157181681, 36131701264, 36105640701, 36079000658, 36051781754, 36023984587,
  35995609767, 35966657886, 35937129577, 35907025393, 35876345772, 35845091196, 35813262128, 35780859556, 35747883447, 35714334237,
  35680212340, 35645518152, 35610252047, 35574414379, 35538005481, 35501025667, 35463475194, 35425354333, 35386663334, 35347402426,
  35307571816, 35267171689, 35226202173, 35184663409, 35142555518, 35099878596, 35056632718, 35012817897, 34968434163, 34923481521,
  34877959952, 34831869415, 34785209844, 34737981148, 34690183213, 34641815858, 34592878919, 34543372206, 34493295502, 34442648566,
  34391431129, 34339643407, 34287286011, 34234358494, 34180860468, 34126791430, 34072150847, 34016938246, 33961153034, 33904794588,
  33847862807, 33790357001, 33732276450, 33673620400, 33614388065, 33554578625, 33494191226, 33433225078, 33371679256, 33309552798,
  33246844706, 33183554049, 33119679752, 33055220700, 32990175848, 32924543999, 32858324250, 32791515431, 32724116214, 32656125225,
  32587541046, 32518362211, 32448587327, 32378214830, 32307243104, 32235670483, 32163495245, 32090715745, 32017330149, 31943336566,
  31868733044, 31793517769, 31717688767, 31641243697, 31564180466, 31486496839, 31408190378, 31329258811, 31249699528, 31169510140,
  31088687839, 31007229957, 30925133674, 30842396064, 30759014127, 30674984739, 30590304644, 30504970497, 30418978833, 30332326065,
  30245008490, 30157022237, 30068363434, 29979027909, 29889011330, 29798309193, 29706916814, 29614829313, 29522041606, 29428548385,
  29334344109, 29239422981, 29143778996, 29047405765, 28950296576, 28852444366, 28753841684, 28654480652, 28554352922, 28453449619,
  28351761305, 28249277830, 28145988281, 28041880862, 27936942737, 27831159843, 27724516606, 27616995593, 27508576986, 27399236945,
  27289512540, 27179402065, 27068903789, 26958015972, 26846798453, 26735278478, 26623361626, 26511046094, 26398325793, 26285203148,
  26171676300, 26057743369, 25943402454, 25828647248, 25713480202, 25597899355, 25481902726, 25365488313, 25248649570, 25131379868,
  25013686249, 24895575840, 24777028030, 24658035960, 24538616177, 24418761790, 24298475338, 24177778510, 24056635531, 23935039257,
  23812992180, 23690501727, 23567555693, 23444151648, 23320287124, 23195959643, 23071166685, 22945910805, 22820189453, 22693994876,
  22567324418, 22440180667, 22312560935, 22184473141, 22055903904, 21926834236, 21797272077, 21667214542, 21536752325, 21405711122,
  21274171216, 21142129592, 21009583195, 20876528926, 20742963644, 20608884164, 20474287257, 20339163744, 20203516210, 20067341283,
  19930635542, 19793395517, 19655617684, 19517292277, 19378421866, 19239002765, 19099031245, 18958503493, 18817409184, 18675750873,
  18533524591, 18390726279, 18247351824, 18103397046, 17958857697, 17813729457, 17668001007, 17521674815, 17374746338, 17227210952,
  17079063952, 16930300551, 16781003650, 16631241622, 16480833123, 16329787759, 16178085245, 16025720076, 15872702032, 15719010019,
  15564638236, 15409675795, 15254021495, 15097669149, 14940612474, 14782845025, 14624360239, 14465151431, 14305228890, 14144568446,
  13983162969, 13821005134, 13658105486, 13494438337, 13329995887, 13164788835, 12998790233, 12832049263, 12664519056, 12496171345,
  12326997114, 12156987073, 11986131713, 11814442132, 11641887406, 11468457240, 11294141079, 11118928029, 10942829386, 10765811120,
  10587861359, 10408967897, 10229152459, 10048385877, 9866602748, 9683843601, 9500081943, 9315280637, 9129465520, 8942576408,
  8754648700, 8565607974, 8375475404, 8184222169, 7991827416, 7798275202, 7603541221, 7407599958, 7210432478, 7012015107,
  6812323301, 6611333289, 6409012712, 6205357479, 6000312204, 5793844996, 5585922231, 5376508103, 5165564340, 4953051076,
  4738924664, 4523139576, 4305646361, 4086403446, 3865338827, 3642390548, 3417491401, 3190567660, 2961538399, 2730314917,
  2496798327, 2260882679, 2022436400, 1781317928, 1537364394, 1290385188, 1040156358, 786404094, 528793036, 266895556,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 700 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 570 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 108672567 109514990 1000000 tailC_130_1024 570 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 425029442002 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    425029442002 * 842423 ^ 160 ≤ 1 * 1000000 ^ 160 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 700, (runPrimalTours 700 130 1024 160 (gsInitList180 700)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 700) (b := 130) (epsP := 1024) (s_sub_b := 570) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 108672567) (bp := 109514990) (p := 842423) (q := 1000000)
    (D := 1000000000) (A := 425029442002) (B := 1) (t := 160)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 700 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 531) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 700 170 44000 8 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 530) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 700 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 529) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 700 172 44000 13 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 528) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 700 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 c172_out))) := by
  have hcone_eq : w14OuterCone = [⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 700 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 c172_out))) = 208065633 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 700 W14_D_FIN W14_EPS_172 (runCone 700 w14OuterCone c172_out) = 208065633 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 208065633 D24 (4931628 * 4931628) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 700 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 700 700 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 700 700 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 700, (gsSchedUQ24_180 700 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 700 w14OuterStages = (runPrimalTours 700 172 W14_EPS_172 13 (runPrimalTours 700 171 W14_EPS_172 2 (runPrimalTours 700 170 W14_EPS_172 8 (runPrimalTours 700 169 W14_EPS_172 3 (runPrimalTours 700 130 W14_EPS_PRE 160 (gsInitList180 700)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 700 w14OuterStages = (runPrimalTours 700 172 44000 13 (runPrimalTours 700 171 44000 2 (runPrimalTours 700 170 44000 8 (runPrimalTours 700 169 44000 3 (runPrimalTours 700 130 1024 160 (gsInitList180 700)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 700, (runPrimalTours 700 169 44000 3 (runPrimalTours 700 130 1024 160 (gsInitList180 700))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 700, (runPrimalTours 700 170 44000 8 (runPrimalTours 700 169 44000 3 (runPrimalTours 700 130 1024 160 (gsInitList180 700)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h1 r hr
  have h3 : ∀ r ≤ 700, (runPrimalTours 700 171 44000 2 (runPrimalTours 700 170 44000 8 (runPrimalTours 700 169 44000 3 (runPrimalTours 700 130 1024 160 (gsInitList180 700))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 700 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 700) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 700) (le_refl 700)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 700) (le_refl 700)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 208065633 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 700 W14_D_FIN W14_EPS_172
            (runCone 700 w14OuterCone (gsSchedUQ24_180 700 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 700 W14_D_FIN W14_EPS_172 (runCone 700 w14OuterCone c172_out) := hmono_n
      _ = 208065633 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((208065633 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((4931628 * 4931628 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
