import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 642` Hermite Multiplier (`gamma = 2965559 / 10000 = 296.555900`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x1 -> 170x8 -> 171x2 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `190999724` (`gamma_exact = 296.555786 <= 296.555900`).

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
def W14_GAMMA_NUM : Nat := 2965559
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 8 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 17 W14_EPS_172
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
[0, 1619094208, 3233136640, 4842127296, 6446066176, 8044953280, 9638788608, 11227572160, 12811303936, 14389983936,
  15963612160, 17532188608, 19095713280, 20654186176, 22207607296, 23755976640, 25299294208, 26837560000, 28370774016, 29898936256,
  31422046720, 32940105408, 34453112320, 35961067456, 37463970816, 38961822400, 40454622208, 41942370240, 43425066496, 44902710976,
  46375303680, 47842844608, 49305333760, 50762771136, 52215156736, 53662490560, 55104772608, 56542002880, 57974181376, 59401308096,
  60823383040, 62240406208, 63652377600, 65059297216, 66461165056, 67857981120, 69249745408, 70636457920, 72018118656, 73394727616,
  74766284800, 76132790208, 77494243840, 78850645696, 80201995776, 81548294080, 82889540608, 84225735360, 85556878336, 86882969536,
  88204008960, 89519996608, 90830932480, 92136816576, 93437648896, 94733429440, 96024158208, 97309835200, 98590460416, 99866033856,
  101136555520, 102402025408, 103662443520, 104917809856, 106168124416, 107413387200, 108653598208, 109888757440, 111118864896, 112343920576,
  113563924480, 114778876608, 115988776960, 117193625536, 118393422336, 119588167360, 120777860608, 121962502080, 123142091776, 124316629696,
  125486115840, 126650550208, 127809932800, 128964263616, 130113542656, 131257769920, 132396945408, 133531069120, 134660141056, 135784161216,
  136903129600, 138017046208, 139125911040, 140229724096, 141328485376, 142422194880, 143510852608, 144594458560, 145673012736, 146746515136,
  147814965760, 148878364608, 149936711680, 150990006976, 152038250496, 153081442240, 154119582208, 155152670400, 156180706816, 157203691456,
  158221624320, 159234505408, 160242334720, 161245112256, 162242838016, 163235512000, 164223134208, 165205704640, 166183223296, 167155690176,
  168123105280, 169085468608, 170042780160, 170995039936, 171942247936, 172884404160, 173821508608, 174753561280, 175680562176, 176602511296,
  177519408640, 178431254208, 179338048000, 180239790016, 181136480256, 182028118720, 182914705408, 183796240320, 184672723456, 185544154816,
  186410534400, 187271862208, 188128138240, 188979362496, 189825534976, 190666655680, 191502724608, 192333741760, 193159707136, 193980620736,
  194796482560, 195607292608, 196413050880, 197213757376, 198009412096, 198800015040, 199585566208, 200366065600, 201141513216, 201911909056,
  202677253120, 203437545408, 204192785920, 204942974656, 205688111616, 206428196800, 207163230208, 207893211840, 208618141696, 209338019776,
  210052846080, 210762620608, 211467343360, 212167014336, 212861633536, 213551200960, 214235716608, 214915180480, 215589592576, 216258952896,
  216923261440, 217582518208, 218236723200, 218885876416, 219529977856, 220169027520, 220803025408, 221431971520, 222055865856, 222674708416,
  223288499200, 223897238208, 224500925440, 225099560896, 225693144576, 226281676480, 226865156608, 227443584960, 228016961536, 228585286336,
  229148559360, 229706780608, 230259950080, 230808067776, 231351133696, 231889147840, 232422110208, 232950020800, 233472879616, 233990686656,
  234503441920, 235011145408, 235513797120, 236011397056, 236503945216, 236991441600, 237473886208, 237951279040, 238423620096, 238890909376,
  239353146880, 239810332608, 240262466560, 240709548736, 241151579136, 241588557760, 242020484608, 242447359680, 242869182976, 243285954496,
  243697674240, 244104342208, 244505958400, 244902522816, 245294035456, 245680496320, 246061905408, 246438262720, 246809568256, 247175822016,
  247537024000, 247893174208, 248244272640, 248590319296, 248931314176, 249267257280, 249598148608, 249923988160, 250244775936, 250560511936,
  250871196160, 251176828608, 251477409280, 251772938176, 252063415296, 252348840640, 252629214208, 252904536000, 253174806016, 253440024256,
  253700190720, 253955305408, 254205368320, 254450379456, 254690338816, 254925246400, 255155102208, 255379906240, 255599658496, 255814358976,
  256024007680, 256228604608, 256428149760, 256622643136, 256812084736, 256996474560, 257175812608, 257350098880, 257519333376, 257683516096,
  257842647040, 257996726208, 258145753600, 258289729216, 258428653056, 258562525120, 258691345408, 258815113920, 258933830656, 259047495616,
  259156108800, 259259670208, 259358179840, 259451637696, 259540043776, 259623398080, 259701700608, 259774951360, 259843150336, 259906297536,
  259964392960, 260017436608, 260065428480, 260108368576, 260146256896, 260179093440, 260206878208, 260229611200, 260247292416, 260259921856,
  260267499520, 260270025408, 260267499520, 260259921856, 260247292416, 260229611200, 260206878208, 260179093440, 260146256896, 260108368576,
  260065428480, 260017436608, 259964392960, 259906297536, 259843150336, 259774951360, 259701700608, 259623398080, 259540043776, 259451637696,
  259358179840, 259259670208, 259156108800, 259047495616, 258933830656, 258815113920, 258691345408, 258562525120, 258428653056, 258289729216,
  258145753600, 257996726208, 257842647040, 257683516096, 257519333376, 257350098880, 257175812608, 256996474560, 256812084736, 256622643136,
  256428149760, 256228604608, 256024007680, 255814358976, 255599658496, 255379906240, 255155102208, 254925246400, 254690338816, 254450379456,
  254205368320, 253955305408, 253700190720, 253440024256, 253174806016, 252904536000, 252629214208, 252348840640, 252063415296, 251772938176,
  251477409280, 251176828608, 250871196160, 250560511936, 250244775936, 249923988160, 249598148608, 249267257280, 248931314176, 248590319296,
  248244272640, 247893174208, 247537024000, 247175822016, 246809568256, 246438262720, 246061905408, 245680496320, 245294035456, 244902522816,
  244505958400, 244104342208, 243697674240, 243285954496, 242869182976, 242447359680, 242020484608, 241588557760, 241151579136, 240709548736,
  240262466560, 239810332608, 239353146880, 238890909376, 238423620096, 237951279040, 237473886208, 236991441600, 236503945216, 236011397056,
  235513797120, 235011145408, 234503441920, 233990686656, 233472879616, 232950020800, 232422110208, 231889147840, 231351133696, 230808067776,
  230259950080, 229706780608, 229148559360, 228585286336, 228016961536, 227443584960, 226865156608, 226281676480, 225693144576, 225099560896,
  224500925440, 223897238208, 223288499200, 222674708416, 222055865856, 221431971520, 220803025408, 220169027520, 219529977856, 218885876416,
  218236723200, 217582518208, 216923261440, 216258952896, 215589592576, 214915180480, 214235716608, 213551200960, 212861633536, 212167014336,
  211467343360, 210762620608, 210052846080, 209338019776, 208618141696, 207893211840, 207163230208, 206428196800, 205688111616, 204942974656,
  204192785920, 203437545408, 202677253120, 201911909056, 201141513216, 200366065600, 199585566208, 198800015040, 198009412096, 197213757376,
  196413050880, 195607292608, 194796482560, 193980620736, 193159707136, 192333741760, 191502724608, 190666655680, 189825534976, 188979362496,
  188128138240, 187271862208, 186410534400, 185544154816, 184672723456, 183796240320, 182914705408, 182028118720, 181136480256, 180239790016,
  179338048000, 178431254208, 177519408640, 176602511296, 175680562176, 174753561280, 173821508608, 172884404160, 171942247936, 170995039936,
  170042780160, 169085468608, 168123105280, 167155690176, 166183223296, 165205704640, 164223134208, 163235512000, 162242838016, 161245112256,
  160242334720, 159234505408, 158221624320, 157203691456, 156180706816, 155152670400, 154119582208, 153081442240, 152038250496, 150990006976,
  149936711680, 148878364608, 147814965760, 146746515136, 145673012736, 144594458560, 143510852608, 142422194880, 141328485376, 140229724096,
  139125911040, 138017046208, 136903129600, 135784161216, 134660141056, 133531069120, 132396945408, 131257769920, 130113542656, 128964263616,
  127809932800, 126650550208, 125486115840, 124316629696, 123142091776, 121962502080, 120777860608, 119588167360, 118393422336, 117193625536,
  115988776960, 114778876608, 113563924480, 112343920576, 111118864896, 109888757440, 108653598208, 107413387200, 106168124416, 104917809856,
  103662443520, 102402025408, 101136555520, 99866033856, 98590460416, 97309835200, 96024158208, 94733429440, 93437648896, 92136816576,
  90830932480, 89519996608, 88204008960, 86882969536, 85556878336, 84225735360, 82889540608, 81548294080, 80201995776, 78850645696,
  77494243840, 76132790208, 74766284800, 73394727616, 72018118656, 70636457920, 69249745408, 67857981120, 66461165056, 65059297216,
  63652377600, 62240406208, 60823383040, 59401308096, 57974181376, 56542002880, 55104772608, 53662490560, 52215156736, 50762771136,
  49305333760, 47842844608, 46375303680, 44902710976, 43425066496, 41942370240, 40454622208, 38961822400, 37463970816, 35961067456,
  34453112320, 32940105408, 31422046720, 29898936256, 28370774016, 26837560000, 25299294208, 23755976640, 22207607296, 20654186176,
  19095713280, 17532188608, 15963612160, 14389983936, 12811303936, 11227572160, 9638788608, 8044953280, 6446066176, 4842127296,
  3233136640, 1619094208, 0]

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
[0, 231490309, 462261150, 692312522, 921644426, 1150256862, 1378149829, 1605323327, 1831777356, 2057511914,
  2282527001, 2506822615, 2730398756, 2953255422, 3175392611, 3396810321, 3617508551, 3837487299, 4056746562, 4275286338,
  4493106625, 4710207420, 4926588720, 5142250523, 5357192826, 5571415626, 5784918920, 5997702705, 6209766977, 6421111734,
  6631736972, 6841642688, 7050828879, 7259295541, 7467042671, 7674070266, 7880378322, 8085966837, 8290835807, 8494985229,
  8698415100, 8901125417, 9103116177, 9304387378, 9504939016, 9704771089, 9903883595, 10102276531, 10299949896, 10496903687,
  10693137903, 10888652542, 11083447602, 11277523082, 11470878982, 11663515300, 11855432036, 12046629190, 12237106761, 12426864750,
  12615903157, 12804221983, 12991821228, 13178700894, 13364860982, 13550301494, 13735022432, 13919023799, 14102305596, 14284867827,
  14466710495, 14647833603, 14828237154, 15007921153, 15186885604, 15365130512, 15542655881, 15719461716, 15895548023, 16070914807,
  16245562074, 16419489829, 16592698080, 16765186832, 16936956093, 17108005869, 17278336167, 17447946995, 17616838360, 17785010270,
  17952462732, 18119195755, 18285209346, 18450503513, 18615078264, 18778933608, 18942069552, 19104486104, 19266183273, 19427161066,
  19587419492, 19746958558, 19905778271, 20063878639, 20221259670, 20377921370, 20533863745, 20689086802, 20843590547, 20997374985,
  21150440121, 21302785959, 21454412503, 21605319756, 21755507721, 21904976399, 22053725792, 22201755899, 22349066719, 22495658250,
  22641530489, 22786683431, 22931117071, 23074831401, 23217826413, 23360102097, 23501658440, 23642495429, 23782613049, 23922011283,
  24060690114, 24198649523, 24335889491, 24472409998, 24608211022, 24743292542, 24877654537, 25011296984, 25144219860, 25276423144,
  25407906812, 25538670843, 25668715214, 25798039903, 25926644889, 26054530151, 26181695668, 26308141420, 26433867388, 26558873553,
  26683159897, 26806726403, 26929573056, 27051699840, 27173106741, 27293793747, 27413760845, 27533008025, 27651535277, 27769342593,
  27886429966, 28002797390, 28118444861, 28233372376, 28347579933, 28461067532, 28573835174, 28685882861, 28797210597, 28907818389,
  29017706243, 29126874168, 29235322174, 29343050272, 29450058476, 29556346801, 29661915262, 29766763878, 29870892667, 29974301650,
  30076990849, 30178960287, 30280209989, 30380739980, 30480550288, 30579640940, 30678011967, 30775663398, 30872595266, 30968807603,
  31064300442, 31159073818, 31253127767, 31346462324, 31439077526, 31530973411, 31622150017, 31712607382, 31802345546, 31891364548,
  31979664427, 32067245223, 32154106977, 32240249728, 32325673516, 32410378380, 32494364360, 32577631495, 32660179823, 32742009382,
  32823120209, 32903512341, 32983185812, 33062140657, 33140376909, 33217894599, 33294693757, 33370774411, 33446136588, 33520780313,
  33594705608, 33667912493, 33740400986, 33812171101, 33883222851, 33953556246, 34023171291, 34092067989, 34160246338, 34227706334,
  34294447968, 34360471227, 34425776092, 34490362542, 34554230548, 34617380077, 34679811091, 34741523544, 34802517386, 34862792559,
  34922348998, 34981186631, 35039305377, 35096705149, 35153385850, 35209347373, 35264589602, 35319112411, 35372915663, 35425999209,
  35478362887, 35530006523, 35580929929, 35631132900, 35680615216, 35729376638, 35777416946, 35824735939, 35871333432, 35917209256,
  35962363259, 36006795304, 36050505275, 36093493067, 36135758589, 36177301765, 36218122533, 36258220844, 36297596663, 36336249968,
  36374180749, 36411389008, 36447874758, 36483638025, 36518678844, 36552997263, 36586593338, 36619467135, 36651618730, 36683048209,
  36713755665, 36743741200, 36773004924, 36801546954, 36829367415, 36856466439, 36882844165, 36908500736, 36933436304, 36957651024,
  36981145057, 37003918569, 37025971730, 37047304715, 37067917701, 37087810870, 37106984411, 37125438527, 37143173420, 37160189296,
  37176486360, 37192064818, 37206924876, 37221066741, 37234490617, 37247196714, 37259185240, 37270456401, 37281010400, 37290847438,
  37299967713, 37308371420, 37316058750, 37323029890, 37329285023, 37334824327, 37339647976, 37343756138, 37347148975, 37349826643,
  37351789292, 37353037068, 37353570111, 37353388551, 37352492511, 37350882104, 37348557434, 37345518597, 37341765677, 37337298749,
  37332117876, 37326223109, 37319614488, 37312292041, 37304255783, 37295505713, 37286041820, 37275864079, 37264972446, 37253366864,
  37241047259, 37228013538, 37214265594, 37199803298, 37184626506, 37168735051, 37152128747, 37134807387, 37116770742, 37098018561,
  37078550568, 37058366463, 37037465920, 37015848587, 36993514085, 36970462005, 36946691909, 36922203330, 36896995767, 36871068687,
  36844421520, 36817053659, 36788964461, 36760153240, 36730619270, 36700361780, 36669379952, 36637672921, 36605239770, 36572079528,
  36538191167, 36503573598, 36468225666, 36432146150, 36395333753, 36357787101, 36319504735, 36280485103, 36240726554, 36200227328,
  36158985542, 36116999180, 36074266072, 36030783874, 35986550032, 35941566668, 35895835950, 35849359926, 35802140483, 35754179553,
  35705479032, 35656041499, 35605868172, 35554960878, 35503321406, 35450951508, 35397852899, 35344027257, 35289476221, 35234201394,
  35178204296, 35121486454, 35064049359, 35005894464, 34947023183, 34887436892, 34827136883, 34766124457, 34704400876, 34641967365,
  34578825109, 34514975204, 34450418760, 34385156845, 34319190489, 34252520682, 34185148375, 34117074478, 34048299862, 33978825303,
  33908651591, 33837779475, 33766209662, 33693942818, 33620979567, 33547321166, 33472969388, 33397924597, 33322187229, 33245757561,
  33168635824, 33090822324, 33012317202, 32933120554, 32853233159, 32772655013, 32691386064, 32609426212, 32526775309, 32443433157,
  32359399508, 32274674196, 32189256870, 32103147126, 32016344508, 31928848645, 31840658970, 31751774861, 31662195784, 31571921001,
  31480950158, 31389282543, 31296917233, 31203853242, 31110089522, 31015624957, 30920458528, 30824588984, 30728015006, 30630735203,
  30532748112, 30434052367, 30334646351, 30234528370, 30133696647, 30032149588, 29929885385, 29826901742, 29723196693, 29618768083,
  29513613488, 29407730701, 29301117071, 29193770238, 29085687288, 28976865494, 28867301928, 28756993523, 28645937115, 28534129376,
  28421566809, 28308245798, 28194162572, 28079313203, 27963693608, 27847299488, 27730126547, 27612170095, 27493425234, 27373886846,
  27253549576, 27132407817, 27010455699, 26887687064, 26764095449, 26639674063, 26514415848, 26388313247, 26261358287, 26133542540,
  26004857077, 25875292417, 25744838472, 25613484474, 25481218924, 25348029406, 25213902512, 25078823692, 24942777050, 24805745099,
  24667708398, 24528645102, 24388530302, 24247334300, 24105662650, 23963523274, 23820902793, 23677782222, 23534169504, 23390061757,
  23245549677, 23100458963, 22954869901, 22808779480, 22662184647, 22515082306, 22367469320, 22219342506, 22070698639, 21921528543,
  21771834806, 21621614059, 21470862886, 21319577819, 21167755338, 21015385682, 20862471423, 20709008879, 20554994325, 20400423953,
  20245287441, 20089587348, 19933319710, 19776480471, 19619065523, 19461070691, 19302491732, 19143324329, 18983557168, 18823192723,
  18662226455, 18500653745, 18338469893, 18175670118, 18012337326, 17848539895, 17684096487, 17519016714, 17353280296, 17186881734,
  17019830815, 16852106451, 16683702849, 16514709125, 16345024087, 16174641554, 16003555250, 15831758737, 15659245460, 15486008741,
  15312058878, 15137371709, 14961940112, 14785756771, 14608832240, 14431140840, 14252674781, 14073444771, 13893423872, 13712661276,
  13531110125, 13348742164, 13165548387, 12981519516, 12796646055, 12610939114, 12424367782, 12236921777, 12048590559, 11859363247,
  11669251153, 11478220262, 11286258719, 11093354335, 10899528852, 10704753120, 10508961756, 10312195308, 10114427304, 9915620629,
  9715801142, 9514908683, 9312978676, 9109936726, 8905804033, 8700551806, 8494159223, 8286610373, 8077880983, 7867945576,
  7656785254, 7444376383, 7230694464, 7015715772, 6799407996, 6581767100, 6362737753, 6142288126, 5920384660, 5696991622,
  5472070818, 5245582467, 5017483014, 4787727034, 4556265188, 4323056030, 4088027696, 3851118387, 3612261076, 3371382240,
  3128401190, 2883229500, 2635768610, 2385912958, 2133531451, 1878483123, 1620605871, 1359710111, 1095573321, 827923841,
  556429892, 280671009, 0]

private def eVec130 : List Nat :=
[0, 6694603, 13374901, 20040757, 26692037, 33328604, 39950325, 46557066, 53148693, 59725075,
  66286080, 72831576, 79361433, 85875522, 92373713, 98855879, 105321890, 111771620, 118204943, 124621733,
  131021864, 137405213, 143771655, 150121069, 156453330, 162768318, 169065912, 175345991, 181608436, 187853128,
  194079948, 200288780, 206479505, 212652009, 218806176, 224941891, 231059040, 237157509, 243237187, 249297961,
  255339720, 261362354, 267365752, 273349807, 279314409, 285259451, 291184826, 297090428, 302976151, 308841891,
  314687544, 320513007, 326318176, 332102951, 337867230, 343610912, 349333899, 355036092, 360717391, 366377700,
  372016922, 377634962, 383231723, 388807112, 394361034, 399893398, 405404110, 410893079, 416360214, 421805426,
  427228625, 432629722, 438008630, 443365261, 448699530, 454011350, 459300638, 464567308, 469811278, 475032465,
  480230787, 485406164, 490558514, 495687758, 500793817, 505876614, 510936070, 515972110, 520984657, 525973636,
  530938973, 535880594, 540798426, 545692398, 550562437, 555408474, 560230438, 565028259, 569801870, 574551203,
  579276191, 583976768, 588652868, 593304426, 597931379, 602533663, 607111216, 611663975, 616191881, 620694872,
  625172889, 629625873, 634053765, 638456510, 642834049, 647186327, 651513289, 655814880, 660091046, 664341735,
  668566893, 672766470, 676940415, 681088677, 685211207, 689307956, 693378876, 697423920, 701443041, 705436193,
  709403331, 713344412, 717259390, 721148224, 725010870, 728847288, 732657436, 736441276, 740198767, 743929871,
  747634550, 751312768, 754964488, 758589674, 762188293, 765760309, 769305691, 772824405, 776316419, 779781703,
  783220227, 786631962, 790016877, 793374947, 796706143, 800010439, 803287810, 806538231, 809761678, 812958127,
  816127555, 819269942, 822385266, 825473506, 828534643, 831568659, 834575535, 837555253, 840507798, 843433153,
  846331304, 849202235, 852045934, 854862388, 857651583, 860413510, 863148157, 865855514, 868535572, 871188323,
  873813759, 876411872, 878982656, 881526106, 884042217, 886530984, 888992403, 891426473, 893833191, 896212555,
  898564565, 900889220, 903186521, 905456470, 907699068, 909914319, 912102224, 914262789, 916396017, 918501915,
  920580488, 922631742, 924655686, 926652326, 928621672, 930563732, 932478516, 934366035, 936226300, 938059323,
  939865115, 941643690, 943395061, 945119242, 946816248, 948486094, 950128797, 951744373, 953332838, 954894211,
  956428509, 957935752, 959415959, 960869150, 962295345, 963694566, 965066834, 966412171, 967730600, 969022144,
  970286828, 971524674, 972735709, 973919958, 975077446, 976208200, 977312247, 978389614, 979440330, 980464422,
  981461919, 982432851, 983377248, 984295141, 985186559, 986051535, 986890100, 987702286, 988488126, 989247653,
  989980902, 990687905, 991368698, 992023314, 992651791, 993254163, 993830468, 994380742, 994905025, 995403357,
  995875778, 996322329, 996743054, 997137994, 997507195, 997850702, 998168560, 998460815, 998727516, 998968711,
  999184448, 999374778, 999539750, 999679416, 999793828, 999883039, 999947102, 999986071, 1000000000, 999988945,
  999952962, 999892107, 999806438, 999696011, 999560887, 999401122, 999216778, 999007913, 998774588, 998516865,
  998234805, 997928470, 997597922, 997243224, 996864441, 996461635, 996034871, 995584215, 995109731, 994611484,
  994089541, 993543969, 992974833, 992382202, 991766142, 991126722, 990464010, 989778074, 989068984, 988336808,
  987581615, 986803477, 986002462, 985178641, 984332085, 983462865, 982571051, 981656716, 980719931, 979760767,
  978779297, 977775593, 976749728, 975701773, 974631804, 973539891, 972426109, 971290531, 970133230, 968954281,
  967753757, 966531733, 965288281, 964023478, 962737397, 961430113, 960101700, 958752233, 957381788, 955990438,
  954578260, 953145329, 951691718, 950217505, 948722764, 947207570, 945672000, 944116128, 942540030, 940943782,
  939327459, 937691138, 936034893, 934358801, 932662937, 930947376, 929212196, 927457471, 925683277, 923889689,
  922076785, 920244638, 918393326, 916522923, 914633505, 912725148, 910797928, 908851919, 906887197, 904903839,
  902901918, 900881510, 898842691, 896785536, 894710120, 892616517, 890504804, 888375054, 886227343, 884061745,
  881878335, 879677187, 877458376, 875221977, 872968063, 870696769, 868408230, 866102577, 863779942, 861440456,
  859084249, 856711448, 854322183, 851916579, 849494762, 847056856, 844602987, 842133276, 839647845, 837146815,
  834630306, 832098438, 829551327, 826989093, 824411850, 821819715, 819212802, 816591225, 813955096, 811304527,
  808639630, 805960514, 803267289, 800560064, 797838947, 795104043, 792355460, 789593302, 786817674, 784028679,
  781226420, 778411000, 775582519, 772741079, 769886778, 767019716, 764139990, 761247699, 758342938, 755425804,
  752496393, 749554797, 746601112, 743635430, 740657843, 737668443, 734667321, 731654567, 728630271, 725594521,
  722547405, 719489011, 716419426, 713338735, 710247024, 707144379, 704030882, 700906617, 697771668, 694626116,
  691470044, 688303531, 685126658, 681939506, 678742152, 675534676, 672317155, 669089667, 665852289, 662605095,
  659348163, 656081566, 652805379, 649519676, 646224531, 642920015, 639606201, 636283160, 632950963, 629609682,
  626259385, 622900141, 619532021, 616155092, 612769421, 609375077, 605972125, 602560633, 599140665, 595712287,
  592275564, 588830559, 585377337, 581915961, 578446493, 574968996, 571483531, 567990160, 564488943, 560979942,
  557463215, 553938822, 550406823, 546867275, 543320237, 539765766, 536203920, 532634755, 529058328, 525474694,
  521883909, 518286028, 514681105, 511069195, 507450352, 503824628, 500192076, 496552750, 492906701, 489253982,
  485594642, 481928734, 478256307, 474577413, 470898519, 467219625, 463540731, 459861837, 456182943, 452504049,
  448825155, 445146261, 441467367, 437788473, 434109579, 430430685, 426751791, 423072897, 419394003, 415715109,
  412036215, 408357321, 404678427, 400999533, 397320639, 393641745, 389962851, 386283957, 382605063, 378926169,
  375247275, 371568381, 367889487, 364210593, 360531699, 356852805, 353173911, 349495017, 345816123, 342137229,
  338458335, 334779441, 331100547, 327421653, 323742759, 320063865, 316384970, 312706075, 309027180, 305348285,
  301669390, 297990495, 294311600, 290632705, 286953810, 283274915, 279596020, 275917125, 272238230, 268559335,
  264880440, 261201545, 257522650, 253843755, 250164860, 246485965, 242807070, 239128175, 235449280, 231770385,
  228091490, 224412595, 220733700, 217054805, 213375910, 209697015, 206018120, 202339225, 198660330, 194981435,
  191302540, 187623645, 183944750, 180265855, 176586960, 172908065, 169229170, 165550275, 161871380, 158192485,
  154513590, 150834695, 147155800, 143476905, 139798010, 136119115, 132440220, 128761325, 125082430, 121403535,
  117724640, 114045745, 110366850, 106687955, 103009060, 99330165, 95651270, 91972375, 88293480, 84614585,
  80935690, 77256795, 73577900, 69899005, 66220110, 62541215, 58862320, 55183425, 51504530, 47825635,
  44146740, 40467845, 36788950, 33110055, 29431160, 25752265, 22073370, 18394475, 14715580, 11036685,
  7357790, 3678895, 0]

private def u130 : List Nat :=
[0, 231490310, 462261151, 692312523, 921644427, 1150256863, 1378149830, 1605323328, 1831777357, 2057511915,
  2282527002, 2506822616, 2730398757, 2953255423, 3175392612, 3396810322, 3617508552, 3837487301, 4056746564, 4275286340,
  4493106627, 4710207422, 4926588722, 5142250525, 5357192828, 5571415628, 5784918922, 5997702707, 6209766979, 6421111736,
  6631736974, 6841642690, 7050828881, 7259295543, 7467042673, 7674070269, 7880378325, 8085966840, 8290835810, 8494985232,
  8698415103, 8901125420, 9103116180, 9304387381, 9504939019, 9704771092, 9903883598, 10102276534, 10299949899, 10496903690,
  10693137906, 10888652545, 11083447605, 11277523085, 11470878986, 11663515304, 11855432040, 12046629194, 12237106765, 12426864754,
  12615903161, 12804221987, 12991821232, 13178700898, 13364860986, 13550301498, 13735022436, 13919023803, 14102305600, 14284867831,
  14466710499, 14647833607, 14828237158, 15007921157, 15186885609, 15365130517, 15542655886, 15719461721, 15895548028, 16070914812,
  16245562079, 16419489834, 16592698085, 16765186837, 16936956098, 17108005874, 17278336172, 17447947000, 17616838365, 17785010275,
  17952462737, 18119195760, 18285209351, 18450503518, 18615078269, 18778933613, 18942069558, 19104486110, 19266183279, 19427161072,
  19587419498, 19746958564, 19905778277, 20063878645, 20221259676, 20377921376, 20533863751, 20689086808, 20843590553, 20997374991,
  21150440127, 21302785965, 21454412509, 21605319762, 21755507727, 21904976405, 22053725798, 22201755905, 22349066725, 22495658256,
  22641530496, 22786683438, 22931117078, 23074831408, 23217826420, 23360102104, 23501658447, 23642495436, 23782613056, 23922011290,
  24060690121, 24198649530, 24335889498, 24472410005, 24608211029, 24743292549, 24877654544, 25011296991, 25144219867, 25276423151,
  25407906819, 25538670850, 25668715221, 25798039910, 25926644896, 26054530158, 26181695675, 26308141427, 26433867395, 26558873561,
  26683159905, 26806726411, 26929573064, 27051699848, 27173106749, 27293793755, 27413760853, 27533008033, 27651535285, 27769342601,
  27886429974, 28002797398, 28118444869, 28233372384, 28347579941, 28461067540, 28573835182, 28685882869, 28797210605, 28907818397,
  29017706251, 29126874176, 29235322182, 29343050280, 29450058484, 29556346809, 29661915270, 29766763886, 29870892675, 29974301658,
  30076990857, 30178960295, 30280209997, 30380739988, 30480550296, 30579640948, 30678011976, 30775663407, 30872595275, 30968807612,
  31064300451, 31159073827, 31253127776, 31346462333, 31439077535, 31530973420, 31622150026, 31712607391, 31802345555, 31891364557,
  31979664436, 32067245232, 32154106986, 32240249737, 32325673525, 32410378389, 32494364369, 32577631504, 32660179832, 32742009391,
  32823120218, 32903512350, 32983185821, 33062140666, 33140376918, 33217894608, 33294693766, 33370774420, 33446136597, 33520780322,
  33594705617, 33667912502, 33740400995, 33812171110, 33883222860, 33953556255, 34023171300, 34092067998, 34160246347, 34227706343,
  34294447977, 34360471236, 34425776101, 34490362551, 34554230557, 34617380086, 34679811100, 34741523553, 34802517395, 34862792568,
  34922349007, 34981186640, 35039305386, 35096705158, 35153385859, 35209347382, 35264589611, 35319112420, 35372915672, 35425999218,
  35478362896, 35530006532, 35580929938, 35631132909, 35680615225, 35729376647, 35777416955, 35824735948, 35871333441, 35917209265,
  35962363268, 36006795313, 36050505284, 36093493076, 36135758598, 36177301774, 36218122542, 36258220853, 36297596672, 36336249977,
  36374180758, 36411389017, 36447874767, 36483638034, 36518678853, 36552997272, 36586593347, 36619467144, 36651618739, 36683048218,
  36713755674, 36743741209, 36773004933, 36801546963, 36829367424, 36856466448, 36882844174, 36908500745, 36933436313, 36957651033,
  36981145066, 37003918578, 37025971739, 37047304724, 37067917710, 37087810879, 37106984420, 37125438536, 37143173429, 37160189305,
  37176486369, 37192064827, 37206924885, 37221066750, 37234490626, 37247196723, 37259185249, 37270456410, 37281010409, 37290847447,
  37299967722, 37308371429, 37316058759, 37323029899, 37329285032, 37334824336, 37339647985, 37343756147, 37347148984, 37349826652,
  37351789301, 37353037077, 37353570120, 37353388560, 37352492520, 37350882113, 37348557443, 37345518606, 37341765686, 37337298758,
  37332117885, 37326223118, 37319614497, 37312292050, 37304255792, 37295505722, 37286041829, 37275864088, 37264972455, 37253366873,
  37241047268, 37228013547, 37214265603, 37199803307, 37184626515, 37168735060, 37152128756, 37134807396, 37116770751, 37098018570,
  37078550577, 37058366472, 37037465929, 37015848596, 36993514094, 36970462014, 36946691918, 36922203339, 36896995776, 36871068696,
  36844421529, 36817053668, 36788964470, 36760153249, 36730619279, 36700361789, 36669379961, 36637672930, 36605239779, 36572079537,
  36538191176, 36503573607, 36468225675, 36432146159, 36395333762, 36357787110, 36319504744, 36280485111, 36240726562, 36200227336,
  36158985550, 36116999188, 36074266080, 36030783882, 35986550040, 35941566676, 35895835958, 35849359934, 35802140491, 35754179561,
  35705479040, 35656041507, 35605868180, 35554960886, 35503321414, 35450951516, 35397852907, 35344027265, 35289476229, 35234201402,
  35178204304, 35121486462, 35064049367, 35005894472, 34947023191, 34887436900, 34827136891, 34766124465, 34704400884, 34641967373,
  34578825117, 34514975212, 34450418768, 34385156853, 34319190497, 34252520690, 34185148383, 34117074486, 34048299870, 33978825311,
  33908651599, 33837779483, 33766209669, 33693942825, 33620979574, 33547321173, 33472969395, 33397924604, 33322187236, 33245757568,
  33168635831, 33090822331, 33012317209, 32933120561, 32853233166, 32772655020, 32691386071, 32609426219, 32526775316, 32443433164,
  32359399515, 32274674203, 32189256877, 32103147133, 32016344515, 31928848652, 31840658977, 31751774868, 31662195791, 31571921008,
  31480950165, 31389282550, 31296917240, 31203853249, 31110089529, 31015624964, 30920458535, 30824588991, 30728015012, 30630735209,
  30532748118, 30434052373, 30334646357, 30234528376, 30133696653, 30032149594, 29929885391, 29826901748, 29723196699, 29618768089,
  29513613494, 29407730707, 29301117077, 29193770244, 29085687294, 28976865500, 28867301934, 28756993529, 28645937121, 28534129382,
  28421566815, 28308245804, 28194162578, 28079313209, 27963693614, 27847299494, 27730126553, 27612170101, 27493425240, 27373886852,
  27253549582, 27132407822, 27010455704, 26887687069, 26764095454, 26639674068, 26514415853, 26388313252, 26261358292, 26133542545,
  26004857082, 25875292422, 25744838477, 25613484479, 25481218929, 25348029411, 25213902517, 25078823697, 24942777055, 24805745104,
  24667708403, 24528645107, 24388530307, 24247334305, 24105662655, 23963523279, 23820902798, 23677782227, 23534169509, 23390061762,
  23245549682, 23100458968, 22954869905, 22808779484, 22662184651, 22515082310, 22367469324, 22219342510, 22070698643, 21921528547,
  21771834810, 21621614063, 21470862890, 21319577823, 21167755342, 21015385686, 20862471427, 20709008883, 20554994329, 20400423957,
  20245287445, 20089587352, 19933319714, 19776480475, 19619065527, 19461070695, 19302491736, 19143324333, 18983557172, 18823192727,
  18662226459, 18500653749, 18338469896, 18175670121, 18012337329, 17848539898, 17684096490, 17519016717, 17353280299, 17186881737,
  17019830818, 16852106454, 16683702852, 16514709128, 16345024090, 16174641557, 16003555253, 15831758740, 15659245463, 15486008744,
  15312058881, 15137371712, 14961940115, 14785756774, 14608832243, 14431140843, 14252674784, 14073444774, 13893423875, 13712661279,
  13531110128, 13348742167, 13165548389, 12981519518, 12796646057, 12610939116, 12424367784, 12236921779, 12048590561, 11859363249,
  11669251155, 11478220264, 11286258721, 11093354337, 10899528854, 10704753122, 10508961758, 10312195310, 10114427306, 9915620631,
  9715801144, 9514908685, 9312978678, 9109936728, 8905804035, 8700551808, 8494159225, 8286610375, 8077880985, 7867945578,
  7656785256, 7444376385, 7230694465, 7015715773, 6799407997, 6581767101, 6362737754, 6142288127, 5920384661, 5696991623,
  5472070819, 5245582468, 5017483015, 4787727035, 4556265189, 4323056031, 4088027697, 3851118388, 3612261077, 3371382241,
  3128401191, 2883229501, 2635768611, 2385912959, 2133531452, 1878483124, 1620605872, 1359710112, 1095573322, 827923842,
  556429893, 280671010, 0]

private def c169_out : List Nat :=
[0, 221378768, 442097827, 662156820, 881555393, 1100293194, 1318369873, 1535785082, 1752538476, 1968629712,
  2184058448, 2398824345, 2612927067, 2826366278, 3039141646, 3251252840, 3462699532, 3673481395, 3883598105, 4093049340,
  4301834780, 4509954107, 4717407005, 4924193160, 5130312261, 5335763998, 5540548063, 5744664151, 5948111958, 6150891182,
  6353001524, 6554442687, 6755214375, 6955316294, 7154748153, 7353509662, 7551600534, 7749020483, 7945769225, 8141846478,
  8337251962, 8531985399, 8726046513, 8919435030, 9112150676, 9304193182, 9495562278, 9686257697, 9876279173, 10065626443,
  10254299245, 10442297319, 10629620406, 10816268250, 11002240594, 11187537186, 11372157773, 11556102104, 11739369930, 11921961004,
  12103875080, 12285111913, 12465671259, 12645552877, 12824756526, 13003281967, 13181128961, 13358297272, 13534786664, 13710596903,
  13885727755, 14060178987, 14233950369, 14407041669, 14579452658, 14751183107, 14922232789, 15092601476, 15262288941, 15431294958,
  15599619302, 15767261748, 15934222071, 16100500047, 16266095451, 16431008060, 16595237649, 16758783995, 16921646873, 17083826060,
  17245321331, 17406132463, 17566259234, 17725701421, 17884458802, 18042531155, 18199918261, 18356619900, 18512635853, 18667965903,
  18822609833, 18976567428, 19129838474, 19282422758, 19434320068, 19585530195, 19736052929, 19885888064, 20035035394, 20183494715,
  20331265824, 20478348521, 20624742607, 20770447885, 20915464160, 21059791238, 21203428928, 21346377040, 21488635387, 21630203782,
  21771082042, 21911269985, 22050767432, 22189574205, 22327690128, 22465115028, 22601848733, 22737891074, 22873241883, 23007900996,
  23141868250, 23275143484, 23407726539, 23539617259, 23670815490, 23801321080, 23931133879, 24060253739, 24188680514, 24316414060,
  24443454236, 24569800903, 24695453922, 24820413158, 24944678478, 25068249749, 25191126842, 25313309629, 25434797983, 25555591780,
  25675690896, 25795095211, 25913804605, 26031818960, 26149138159, 26265762087, 26381690631, 26496923678, 26611461117, 26725302839,
  26838448734, 26950898695, 27062652616, 27173710391, 27284071915, 27393737084, 27502705795, 27610977945, 27718553432, 27825432155,
  27931614012, 28037098901, 28141886722, 28245977375, 28349370758, 28452066770, 28554065310, 28655366276, 28755969566, 28855875077,
  28955082705, 29053592346, 29151403894, 29248517243, 29344932285, 29440648911, 29535667009, 29629986467, 29723607171, 29816529003,
  29908751845, 30000275575, 30091100069, 30181225200, 30270650837, 30359376848, 30447403096, 30534729440, 30621355736, 30707281835,
  30792507583, 30877032822, 30960857389, 31043981115, 31126403825, 31208125339, 31289145468, 31369464019, 31449080789, 31527995569,
  31606208140, 31683718274, 31760525734, 31836630272, 31912031629, 31986729533, 32060723698, 32134013854, 32206599745, 32278481128,
  32349657772, 32420129460, 32489895987, 32558957164, 32627312812, 32694962762, 32761906857, 32828144952, 32893676913, 32958502616,
  33022621948, 33086034805, 33148741095, 33210740733, 33272033645, 33332619765, 33392499036, 33451671411, 33510136848, 33567895316,
  33624946790, 33681291252, 33736928692, 33791859106, 33846082497, 33899598875, 33952408254, 34004510656, 34055906107, 34106594639,
  34156576288, 34205851096, 34254419108, 34302280373, 34349434945, 34395882882, 34441624244, 34486659098, 34530987523, 34574609597,
  34617525402, 34659735021, 34701238537, 34742036036, 34782127602, 34821513320, 34860193280, 34898167571, 34935436281, 34971999496,
  35007857302, 35043009783, 35077457021, 35111199096, 35144236086, 35176568065, 35208195106, 35239117278, 35269334646, 35298847271,
  35327655212, 35355758521, 35383157249, 35409851443, 35435841143, 35461126383, 35485707191, 35509583589, 35532755591, 35555223206,
  35576986432, 35598045262, 35618399678, 35638049655, 35656995159, 35675236145, 35692772559, 35709604337, 35725731405, 35741153676,
  35755871052, 35769883422, 35783190662, 35795792635, 35807689191, 35818880164, 35829365375, 35839144627, 35848217708, 35856584390,
  35864244427, 35871197554, 35877443487, 35882981924, 35887812540, 35891934990, 35895348908, 35898053902, 35900049559, 35901335441,
  35901911082, 35901775989, 35900929640, 35899371484, 35897100938, 35894117385, 35890420175, 35886008621, 35880881998, 35875039541,
  35868480442, 35861203848, 35853208858, 35844494521, 35835059831, 35824903725, 35814025078, 35802422698, 35790095321, 35777041604,
  35763260118, 35748749340, 35733507639, 35717533266, 35700824334, 35683378792, 35665198184, 35646284093, 35626638011, 35606261311,
  35585155404, 35563321675, 35540762039, 35517477367, 35493469000, 35468738254, 35443286419, 35417114758, 35390224510, 35362616885,
  35334293070, 35305254188, 35275501372, 35245035728, 35213858335, 35181970246, 35149372486, 35116066017, 35082051809, 35047330806,
  35011903924, 34975772051, 34938936009, 34901396629, 34863154715, 34824211042, 34784566355, 34744221372, 34703176779, 34661433235,
  34618991326, 34575851651, 34532014777, 34487481241, 34442251549, 34396326176, 34349706085, 34302392637, 34254386112, 34205686846,
  34156295053, 34106210912, 34055434660, 34003966407, 33951806229, 33898954728, 33845411904, 33791177721, 33736252106, 33680634947,
  33624326095, 33567325362, 33509632622, 33451247607, 33392170009, 33332399478, 33271935728, 33210778323, 33148926784, 33086380698,
  33023139495, 32959202899, 32894570359, 32829241159, 32763214536, 32696489675, 32629065710, 32560941845, 32492117108, 32422590470,
  32352360846, 32281427094, 32209788144, 32137442733, 32064389534, 31990627157, 31916154347, 31840969686, 31765071376, 31688457869,
  31611127472, 31533078280, 31454308554, 31374816208, 31294599379, 31213655774, 31131983240, 31049579465, 30966442028, 30882568429,
  30797956039, 30712602092, 30626503729, 30539657966, 30452061694, 30363711679, 30274604518, 30184736802, 30094104816, 30002704679,
  29910532332, 29817583532, 29723853832, 29629338578, 29534032885, 29437931628, 29341029421, 29243320664, 29144799365, 29045459202,
  28945293494, 28844295164, 28742456699, 28639770109, 28536226866, 28431817869, 28326533295, 28220362545, 28113294124, 28005315482,
  27896412827, 27786570842, 27675772336, 27563997733, 27451223743, 27338060212, 27224566979, 27110771290, 26996578724, 26881987478,
  26766991463, 26651593104, 26535790542, 26419581897, 26302965268, 26185934348, 26068491588, 25950635027, 25832362684, 25713672557,
  25594558100, 25475012684, 25355043351, 25234657228, 25113833704, 24992565920, 24870870423, 24748740322, 24626178156, 24503205614,
  24379786921, 24255914933, 24131592142, 24006825975, 23881604227, 23755924468, 23629784230, 23503181035, 23376112363, 23248580769,
  23120583703, 22992113412, 22863167240, 22733747775, 22603852329, 22473488821, 22342643870, 22211298488, 22079460615, 21947127366,
  21814389435, 21681072518, 21547256898, 21412939560, 21278117449, 21142787466, 21006946470, 20870591276, 20733718655, 20596319428,
  20458396180, 20319945539, 20180964084, 20041448345, 19901394798, 19760793677, 19619647552, 19477952737, 19335705503, 19192902037,
  19049532014, 18905597989, 18761095993, 18616021967, 18470371798, 18324141306, 18177326243, 18029922289, 17881918125, 17733316219,
  17584112028, 17434300928, 17283878214, 17132839099, 16981266484, 16829228742, 16676544529, 16523223451, 16369245223, 16214604340,
  16059310582, 15903342854, 15746695357, 15589457202, 15431527188, 15272899128, 15113566739, 14953523576, 14792763076, 14631278554,
  14469080299, 14306144141, 14142462950, 13978029400, 13812854038, 13646911175, 13480193011, 13312710245, 13144435929, 12975419245,
  12805613324, 12634989899, 12463539954, 12291254199, 12118123125, 11944157830, 11769327390, 11593621510, 11417029635, 11239540871,
  11061166514, 10881872534, 10701647059, 10520477883, 10338386731, 10155344435, 9971285592, 9786250731, 9600213359, 9413136339,
  9225045508, 9035880682, 8845677260, 8654360820, 8461952536, 8268423587, 8073753120, 7877925192, 7680915497, 7482698520,
  7283255326, 7082562241, 6880594721, 6677328995, 6472732704, 6266801757, 6059480768, 5850737846, 5640539367, 5428849525,
  5215630048, 5000841070, 4784438944, 4566378142, 4346609213, 4125090584, 3901750251, 3676526258, 3449351397, 3220151942,
  2988846967, 2755347771, 2519555467, 2281364105, 2040642112, 1797247926, 1551018678, 1301763758, 1049259214, 793231236,
  533344464, 269171270, 0]

private def c170_out : List Nat :=
[0, 194743000, 388882843, 582419482, 775352870, 967682961, 1159409710, 1350533073, 1541053006, 1730969467,
  1920282414, 2108991807, 2297097606, 2484599772, 2671498267, 2857793054, 3043484097, 3228571362, 3413054814, 3596934420,
  3780210149, 3962881969, 4144949850, 4326413763, 4507273680, 4687529574, 4867181419, 5046229190, 5224672863, 5402512414,
  5579747822, 5756379065, 5932406123, 6107828976, 6282647607, 6456861998, 6630472133, 6803477996, 6975879573, 7147676850,
  7318869814, 7489458453, 7659442757, 7828822715, 7997598319, 8165769559, 8333336428, 8500298920, 8666657028, 8832410747,
  8997560073, 9162105002, 9326045532, 9489381660, 9652113384, 9814240704, 9975763620, 10136682132, 10296996241, 10456705949,
  10615811258, 10774312170, 10932208689, 11089500818, 11246188562, 11402271924, 11557750909, 11712625522, 11866895768, 12020561653,
  12173623182, 12326080361, 12477933196, 12629181692, 12779825856, 12929865693, 13079301209, 13228132410, 13376359301, 13523981888,
  13671000176, 13817414169, 13963223871, 14108429287, 14253030420, 14397027272, 14540419846, 14683208144, 14825392166, 14966971912,
  15107947382, 15248318574, 15388085485, 15527248111, 15665806448, 15803760490, 15941110229, 16077855656, 16213996761, 16349533533,
  16484465958, 16618794022, 16752517707, 16885636995, 17018151866, 17150062296, 17281368261, 17412069733, 17542166684, 17671659080,
  17800546888, 17928830070, 18056508585, 18183582391, 18310051440, 18435915683, 18561175067, 18685829535, 18809879027, 18933323478,
  19056162819, 19178396977, 19300025875, 19421049431, 19541467557, 19661280161, 19780487145, 19899088405, 20017083832, 20134473309,
  20251256713, 20367433914, 20483004775, 20597969149, 20712326881, 20826077808, 20939221774, 21051758634, 21163688255, 21275010514,
  21385725298, 21495832502, 21605332030, 21714223793, 21822507712, 21930183714, 22037251735, 22143711717, 22249563612, 22354807377,
  22459442977, 22563470384, 22666889576, 22769700539, 22871903264, 22973497749, 23074483999, 23174862023, 23274631838, 23373793465,
  23472346931, 23570292271, 23667629525, 23764358736, 23860479954, 23955993233, 24050898632, 24145196214, 24238886047, 24331968203,
  24424442758, 24516309792, 24607569390, 24698221639, 24788266631, 24877704460, 24966535225, 25054759028, 25142375973, 25229386169,
  25315789725, 25401586755, 25486777377, 25571361709, 25655339871, 25738711986, 25821478179, 25903638576, 25985193305, 26066142497,
  26146486283, 26226224796, 26305358170, 26383886540, 26461810042, 26539128813, 26615842990, 26691952712, 26767458117, 26842359344,
  26916656531, 26990349818, 27063439343, 27135925245, 27207807661, 27279086729, 27349762586, 27419835368, 27489305209, 27558172244,
  27626436605, 27694098423, 27761157827, 27827614945, 27893469904, 27958722827, 28023373839, 28087423069, 28150870641, 28213716679,
  28275961301, 28337604623, 28398646757, 28459087812, 28518927892, 28578167102, 28636805540, 28694843302, 28752280478, 28809117153,
  28865353407, 28920989315, 28976024948, 29030460370, 29084295640, 29137530811, 29190165930, 29242201038, 29293636170, 29344471355,
  29394706613, 29444341961, 29493377408, 29541812957, 29589648601, 29636884326, 29683520110, 29729555922, 29774991724, 29819827467,
  29864063094, 29907698538, 29950733722, 29993168560, 30035002956, 30076236802, 30116869980, 30156902363, 30196333809, 30235164166,
  30273393270, 30311020943, 30348046995, 30384471222, 30420293408, 30455513320, 30490130713, 30524145325, 30557556880, 30590365085,
  30622569631, 30654170192, 30685166423, 30715557962, 30745344427, 30774525418, 30803100513, 30831069271, 30858431228, 30885185898,
  30911332771, 30936871313, 30961800963, 30986121135, 31009831214, 31032930556, 31055418488, 31077294303, 31098557263, 31119206593,
  31139241481, 31158661077, 31177464487, 31195650776, 31213218959, 31230168003, 31246496820, 31262204264, 31277289126, 31291750127,
  31305585914, 31318795049, 31331375998, 31343327119, 31354646638, 31365335989, 31375396588, 31384830194, 31393638715, 31401823495,
  31409385857, 31416327081, 31422648455, 31428351247, 31433436707, 31437906066, 31441760512, 31445001239, 31447629423, 31449646222,
  31451052774, 31451850173, 31452039467, 31451621740, 31450598110, 31448969569, 31446737062, 31443901626, 31440464250, 31436425934,
  31431787799, 31426550749, 31420715641, 31414283341, 31407254753, 31399630705, 31391412006, 31382599445, 31373193792, 31363195798,
  31352606224, 31341425812, 31329655253, 31317295220, 31304346396, 31290809445, 31276685073, 31261973903, 31246676444, 31230793247,
  31214324844, 31197272297, 31179635636, 31161415363, 31142611960, 31123225888, 31103257587, 31082707476, 31061575953, 31039863394,
  31017570120, 30994696463, 30971242736, 30947209228, 30922596207, 30897403918, 30871632548, 30845282297, 30818353342, 30790845839,
  30762759918, 30734095650, 30704853118, 30675032383, 30644633482, 30613656426, 30582101203, 30549967775, 30517256079, 30483965987,
  30450097384, 30415650130, 30380624060, 30345018980, 30308834670, 30272071400, 30234729838, 30196809584, 30158310296, 30119231514,
  30079572749, 30039333573, 29998513435, 29957111753, 29915128474, 29872562950, 29829414499, 29785682407, 29741365927, 29696464276,
  29650976637, 29604902259, 29558240253, 29510989693, 29463149616, 29414719125, 29365697179, 29316082696, 29265874665, 29215071920,
  29163673593, 29111678545, 29059085477, 29005893045, 28952099858, 28897704478, 28842705539, 28787101503, 28730890780, 28674071727,
  28616642646, 28558601916, 28499947726, 28440678205, 28380791421, 28320285582, 28259158734, 28197408551, 28135032958, 28072029737,
  28008396464, 27944130882, 27879230393, 27813692622, 27747514770, 27680694180, 27613228041, 27545113435, 27476347369, 27406926722,
  27336848244, 27266108591, 27194704300, 27122631785, 27049887339, 26976467088, 26902367156, 26827583365, 26752111373, 26675946667,
  26599084548, 26521520121, 26443248285, 26364263712, 26284560837, 26204133839, 26122976684, 26041082951, 25958445893, 25875058407,
  25790912998, 25706001738, 25620316226, 25533847527, 25446586135, 25358521828, 25269643610, 25179939592, 25089396833, 24998001152,
  24905736840, 24812586307, 24718529553, 24623542507, 24528167661, 24432403274, 24336309184, 24239912638, 24143119215, 24045927112,
  23948330240, 23850331024, 23751927605, 23653118103, 23553900617, 23454268840, 23354225223, 23253767806, 23152894606, 23051603622,
  22949888309, 22847742036, 22745171847, 22642184868, 22538760487, 22434891846, 22330595493, 22225864535, 22120701512, 22015128114,
  21909108565, 21802635721, 21695712073, 21588345050, 21480522446, 21372241831, 21263500736, 21154296684, 21044627156, 20934494705,
  20823896783, 20712825636, 20601278608, 20489258287, 20376761984, 20263797619, 20150351811, 20036405572, 19921966842, 19807032737,
  19691693949, 19575776175, 19459359698, 19342441504, 19225018536, 19107087697, 18988645845, 18869689795, 18750216317, 18630216234,
  18509692129, 18388640631, 18267058319, 18144941723, 18022287319, 17899085342, 17775338360, 17651042688, 17526194597, 17400790275,
  17274819395, 17148284513, 17021181660, 16893506777, 16765255751, 16636424402, 16507008483, 16377003672, 16246398651, 16115195888,
  15983390840, 15850978883, 15717955312, 15584315341, 15450141870, 15315503272, 15180218202, 15044296267, 14907717183, 14770475443,
  14632580828, 14494012244, 14354763891, 14214924879, 14074394009, 13933165093, 13791231847, 13648587828, 13505226471, 13361141092,
  13216341980, 13070804965, 12924522917, 12777488511, 12629712293, 12481168573, 12331849552, 12181765929, 12030890756, 11879273215,
  11726866437, 11573642155, 11419591353, 11264704741, 11108972810, 10952406659, 10794975362, 10636668625, 10477475893, 10317386272,
  10156411058, 9994516221, 9831689889, 9667919857, 9503227849, 9337584696, 9170924997, 9003289280, 8834651051, 8664973175,
  8494281487, 8322515804, 8149711525, 7975794228, 7800785087, 7624655281, 7447383957, 7268955173, 7089344621, 6908526788,
  6726482738, 6543188796, 6358620419, 6172753837, 5985556689, 5797024886, 5607103040, 5415759261, 5222959925, 5028669226,
  4832848892, 4635459058, 4436456076, 4235794418, 4033424632, 3829305146, 3623363957, 3415539107, 3205763389, 2993963077,
  2780057245, 2563957192, 2345564032, 2124771813, 1901448963, 1675453921, 1446623816, 1214768040, 979662639, 741033805,
  498546177, 251772127, 0]

private def c171_out : List Nat :=
[0, 193281055, 385963644, 578047734, 769533293, 960420289, 1150708692, 1340398471, 1529489597, 1717982042,
  1905875778, 2093170778, 2279867015, 2465964465, 2651463103, 2836362906, 3020663851, 3204365916, 3387469080, 3569973322,
  3751878624, 3933184967, 4113892333, 4294000705, 4473510068, 4652420407, 4830731707, 5008443955, 5185557139, 5362071247,
  5537986268, 5713302193, 5888019012, 6062136717, 6235655300, 6408574755, 6580895076, 6752616258, 6923738296, 7094261187,
  7264184928, 7433509517, 7602234953, 7770361235, 7937888363, 8104816338, 8271145161, 8436874834, 8602005360, 8766536743,
  8930468986, 9093802094, 9256536073, 9418670928, 9580206665, 9741143291, 9901480813, 10061219239, 10220358577, 10378898836,
  10536840024, 10694182151, 10850925226, 11007069259, 11162614259, 11317560237, 11471907203, 11625655167, 11778804139, 11931354130,
  12083305151, 12234657211, 12385410321, 12535564492, 12685119733, 12834076053, 12982433463, 13130191971, 13277351586, 13423912317,
  13569874171, 13715237156, 13860001278, 14004166544, 14147732959, 14290700527, 14433069253, 14574839139, 14716010188, 14856582400,
  14996555775, 15135930313, 15274706010, 15412882863, 15550460867, 15687440015, 15823820300, 15959601711, 16094784237, 16229367866,
  16363352582, 16496738368, 16629525205, 16761713072, 16893301946, 17024291801, 17154682609, 17284474339, 17413666958, 17542260429,
  17670254713, 17797649768, 17924445549, 18050642006, 18176239088, 18301236738, 18425634896, 18549433499, 18672632479, 18795231763,
  18917231275, 19038630932, 19159430649, 19279630333, 19399229887, 19518229207, 19636628184, 19754426702, 19871624639, 19988221865,
  20104218243, 20219613626, 20334407861, 20448600784, 20562192240, 20675182083, 20787570179, 20899356406, 21010540649, 21121122802,
  21231102767, 21340480454, 21449255780, 21557428672, 21664999062, 21771966890, 21878332104, 21984094658, 22089254514, 22193811639,
  22297766009, 22401117604, 22503866412, 22606012426, 22707555645, 22808496074, 22908833724, 23008568612, 23107700759, 23206230194,
  23304156950, 23401481065, 23498202583, 23594321550, 23689838020, 23784752048, 23879063696, 23972773028, 24065880113, 24158385024,
  24250287838, 24341588634, 24432287496, 24522384511, 24611879769, 24700773363, 24789065391, 24876755951, 24963845145, 25050333077,
  25136219857, 25221505594, 25306190398, 25390274384, 25473757666, 25556640362, 25638922591, 25720604473, 25801686130, 25882167685,
  25962049261, 26041330985, 26120012982, 26198095379, 26275578303, 26352461882, 26428746244, 26504431518, 26579517832, 26654005315,
  26727894094, 26801184297, 26873876052, 26945969485, 27017464722, 27088361888, 27158661107, 27228362503, 27297466196, 27365972307,
  27433880954, 27501192254, 27567906322, 27634023271, 27699543215, 27764466270, 27828792551, 27892522169, 27955655231, 28018191842,
  28080132103, 28141476111, 28202223960, 28262375742, 28321931546, 28380891455, 28439255548, 28497023898, 28554196575, 28610773643,
  28666755161, 28722141182, 28776931754, 28831126919, 28884726713, 28937731166, 28990140302, 29041954138, 29093172685, 29143795948,
  29193823926, 29243256610, 29292093983, 29340336020, 29387982689, 29435033948, 29481489749, 29527350032, 29572614730, 29617283766,
  29661357053, 29704834495, 29747715985, 29790001406, 29831690631, 29872783522, 29913279928, 29953179688, 29992482628, 30031188561,
  30069297288, 30106808596, 30143722259, 30180038037, 30215755675, 30250874904, 30285395438, 30319316977, 30352639204, 30385361784,
  30417484366, 30449006580, 30479928037, 30510248329, 30539967028, 30569083685, 30597597831, 30625508973, 30652816596, 30679520158,
  30705619095, 30731112814, 30756000696, 30780282092, 30803956324, 30827022682, 30849480424, 30871328771, 30892566909, 30913193984,
  30933209102, 30952611325, 30971399667, 30989573094, 31007130519, 31024070795, 31040392715, 31056095003, 31071176307, 31085635192,
  31099470130, 31112679485, 31125261490, 31137217556, 31148549075, 31159257422, 31169344313, 31178811614, 31187660627, 31195892636,
  31203508883, 31210510615, 31216899062, 31222675436, 31227840931, 31232396696, 31236343889, 31239683648, 31242417094, 31244545330,
  31246069414, 31246990358, 31247309210, 31247027054, 31246144847, 31244663500, 31242584016, 31239907350, 31236634469, 31232766459,
  31228304191, 31223248490, 31217600189, 31211360162, 31204529204, 31197108093, 31189097588, 31180498427, 31171311331, 31161537031,
  31151176239, 31140229617, 31128697809, 31116581468, 31103881230, 31090597771, 31076731688, 31062283460, 31047253612, 31031642648,
  31015451601, 30998680476, 30981329749, 30963399876, 30944891292, 30925804411, 30906139627, 30885897312, 30865077817, 30843681439,
  30821708486, 30799159246, 30776033985, 30752332947, 30728056354, 30703204370, 30677777172, 30651774916, 30625197734, 30598045735,
  30570318968, 30542017495, 30513141356, 30483690566, 30453665117, 30423064975, 30391890083, 30360140358, 30327815652, 30294915831,
  30261440737, 30227390184, 30192763961, 30157561830, 30121784039, 30085431235, 30048502999, 30010998972, 29972918679, 29934261614,
  29895027332, 29855215268, 29814824825, 29773855931, 29732307923, 29690180105, 29647471750, 29604182095, 29560310345, 29515855670,
  29470817306, 29425194350, 29378985864, 29332190872, 29284808467, 29236837595, 29188277163, 29139126148, 29089383375, 29039047963,
  28988118762, 28936594464, 28884473715, 28831755116, 28778437220, 28724518652, 28669997867, 28614873266, 28559143199, 28502805962,
  28445859927, 28388303276, 28330134132, 28271350559, 28211950758, 28151932771, 28091294268, 28030033170, 27968147255, 27905634098,
  27842491437, 27778716674, 27714307431, 27649260910, 27583574452, 27517245246, 27450270376, 27382646848, 27314371545, 27245441219,
  27175852529, 27105602015, 27034686095, 26963101069, 26890843069, 26817908225, 26744292366, 26669991159, 26595000100, 26519314502,
  26442929482, 26365839951, 26288040596, 26209525867, 26130289960, 26050326859, 25969630164, 25888193149, 25806008735, 25723069453,
  25639367405, 25554894219, 25469640995, 25383598265, 25296755847, 25209102791, 25120627258, 25031316363, 24941155989, 24850130498,
  24758222383, 24665411739, 24571674616, 24477551423, 24383040429, 24288139894, 24192909657, 24097376964, 24001447394, 23905119144,
  23808386125, 23711250762, 23613711196, 23515765547, 23417411914, 23318643990, 23219464226, 23119870661, 23019861314, 22919434183,
  22818582722, 22717300302, 22615593965, 22513470838, 22410910310, 22307905522, 22204473021, 22100605916, 21996306746, 21891597200,
  21786441503, 21680832511, 21574772716, 21468269545, 21361310793, 21253894030, 21146016788, 21037676589, 20928870913, 20819602315,
  20709868245, 20599660950, 20488977774, 20377821305, 20266188854, 20154088342, 20041506387, 19928424001, 19814849123, 19700778870,
  19586303935, 19471250014, 19355697390, 19239643048, 19123083933, 19006016946, 18888438946, 18770346748, 18651737123, 18532600892,
  18412940640, 18292752995, 18172034536, 18050781793, 17928991242, 17806653117, 17683769988, 17560338169, 17436353931, 17311813461,
  17186706434, 17061035405, 16934796405, 16807985374, 16680598200, 16552630704, 16424078637, 16294937679, 16165196511, 16034857601,
  15903916406, 15772368302, 15640208584, 15507432465, 15374122846, 15240348100, 15105926883, 14970868801, 14835153569, 14698775681,
  14561744919, 14424040187, 14285655686, 14146680526, 14007013508, 13866648444, 13725579051, 13583798884, 13441301380, 13298079854,
  13154144595, 13009471433, 12864053237, 12717882683, 12570970317, 12423290450, 12274835282, 12125615512, 11975604192, 11824850504,
  11673307579, 11520947150, 11367760200, 11213737440, 11058869362, 10903167063, 10746599619, 10589156735, 10430827856, 10271602088,
  10111490727, 9950459743, 9788497264, 9625591084, 9461762928, 9296983627, 9131187780, 8964415915, 8796641539, 8627827515,
  8457999680, 8287097850, 8115157424, 7942103980, 7767958692, 7592692739, 7416285268, 7238720336, 7059973636, 6880019655,
  6698839457, 6516409367, 6332704843, 6147702113, 5961368817, 5773700866, 5584642873, 5394162947, 5202227464, 5008800618,
  4813844137, 4617318155, 4419179025, 4219381219, 4017875286, 3814619653, 3609542316, 3402581319, 3193669454, 2982732995,
  2769691016, 2554454816, 2336925508, 2116997142, 1894538145, 1669406955, 1441440703, 1210448779, 976207231, 738442249,
  496818473, 250908275, 0]

private def c172_m0 : List Nat :=
[0, 191014255, 381436366, 571266327, 760504135, 949149786, 1137203277, 1324664606, 1511533772, 1697810774,
  1883495611, 2068588284, 2253088794, 2436997143, 2620313334, 2803037370, 2985169254, 3166708992, 3347656588, 3528012049,
  3707775381, 3886946592, 4065525690, 4243512683, 4420907581, 4597710394, 4773921133, 4949539809, 5124566434, 5299001021,
  5472843583, 5646094134, 5818752689, 5990819263, 6162293872, 6333176532, 6503467260, 6673166073, 6842272990, 7010788029,
  7178711209, 7346042550, 7512782071, 7678929794, 7844485739, 8009449928, 8173822383, 8337603126, 8500792180, 8663389568,
  8825395314, 8986809441, 9147631973, 9307862935, 9467502352, 9626550248, 9785006648, 9942871577, 10100145061, 10256827125,
  10412917794, 10568417093, 10723325048, 10877641684, 11031367026, 11184501100, 11337043929, 11488995539, 11640355954, 11791125198,
  11941303294, 12090890266, 12239886137, 12388290929, 12536104664, 12683327364, 12829959049, 12975999738, 13121449451, 13266308207,
  13410576023, 13554252915, 13697338900, 13839833992, 13981738204, 14123051549, 14263774038, 14403905681, 14543446486, 14682396461,
  14820755611, 14958523940, 15095701451, 15232288144, 15368284018, 15503689070, 15638503295, 15772726686, 15906359233, 16039400925,
  16171851748, 16303711685, 16434980718, 16565658825, 16695745981, 16825242159, 16954147329, 17082461457, 17210184506, 17337316436,
  17463857203, 17589806759, 17715165053, 17839932029, 17964107627, 18087691783, 18210684428, 18333085488, 18454894885, 18576112534,
  18696738346, 18816772225, 18936214070, 19055063772, 19173321217, 19290986282, 19408058838, 19524538747, 19640425862, 19755720028,
  19870421097, 19984528930, 20098043398, 20210964380, 20323291764, 20435025450, 20546165346, 20656711367, 20766663436, 20876021484,
  20984785447, 21092955271, 21200530906, 21307512311, 21413899451, 21519692296, 21624890825, 21729495021, 21833504874, 21936920379,
  22039741537, 22141968356, 22243600848, 22344639031, 22445082927, 22544932564, 22644187975, 22742849200, 22840916281, 22938389266,
  23035268208, 23131553163, 23227244191, 23322341357, 23416844729, 23510754379, 23604070382, 23696792817, 23788921766, 23880457314,
  23971399550, 24061748566, 24151504455, 24240667315, 24329237246, 24417214351, 24504598733, 24591390499, 24677589760, 24763196627,
  24848211212, 24932633630, 25016463996, 25099702428, 25182349045, 25264403967, 25345867314, 25426739209, 25507019775, 25586709135,
  25665807413, 25744314734, 25822231222, 25899557003, 25976292202, 26052436944, 26127991353, 26202955555, 26277329673, 26351113830,
  26424308150, 26496912754, 26568927763, 26640353297, 26711189475, 26781436413, 26851094228, 26920163033, 26988642940, 27056534060,
  27123836500, 27190550367, 27256675767, 27322212810, 27387161602, 27451522247, 27515294844, 27578479490, 27641076277, 27703085295,
  27764506628, 27825340360, 27885586570, 27945245333, 28004316718, 28062800790, 28120697609, 28178007229, 28234729699, 28290865063,
  28346413359, 28401374619, 28455748869, 28509536129, 28562736412, 28615349726, 28667376070, 28718815439, 28769667821, 28819933197,
  28869611539, 28918702812, 28967206971, 29015123965, 29062453734, 29109196208, 29155351308, 29200918945, 29245899023, 29290291433,
  29334096058, 29377312769, 29419941428, 29461981886, 29503433981, 29544297540, 29584572378, 29624258296, 29663355085, 29701862520,
  29739780365, 29777108368, 29813846264, 29849993772, 29885550595, 29920516423, 29954890927, 29988673762, 30021864566, 30054462958,
  30086468539, 30117880890, 30148699573, 30178924130, 30208554080, 30237588922, 30266028129, 30293871152, 30321117416, 30347766319,
  30373817233, 30399269500, 30424122434, 30448375317, 30472027397, 30495077889, 30517525971, 30539370783, 30560611422, 30581246945,
  30601276360, 30620698627, 30639512654, 30657717290, 30675311323, 30692293474, 30708662389, 30724416632, 30739554673, 30754074876,
  30767975477, 30781257843, 30793923324, 30805973251, 30817408939, 30828232042, 30838444363, 30848047146, 30857041617, 30865428959,
  30873210362, 30880387000, 30886960027, 30892930581, 30898299756, 30903068655, 30907238361, 30910809940, 30913784441, 30916162869,
  30917946183, 30919135379, 30919731488, 30919735414, 30919148018, 30917970251, 30916203019, 30913847237, 30910903941, 30907373952,
  30903258046, 30898557009, 30893271665, 30887402762, 30880951030, 30873917181, 30866301907, 30858105883, 30849329793, 30839974304,
  30830040033, 30819527578, 30808437549, 30796770537, 30784527175, 30771708015, 30758313495, 30744344097, 30729800283, 30714683040,
  30698992335, 30682728604, 30665892260, 30648483698, 30630503293, 30611951398, 30592828346, 30573134449, 30552869965, 30532035164,
  30510630296, 30488655589, 30466111250, 30442997464, 30419314358, 30395062073, 30370240729, 30344850422, 30318891227, 30292363156,
  30265266239, 30237600480, 30209365861, 30180562339, 30151189848, 30121248297, 30090737571, 30059657490, 30028007888, 29995788576,
  29962999336, 29929639927, 29895710079, 29861210008, 29826140324, 29790500581, 29754290390, 29717509247, 29680156619, 29642232032,
  29603734894, 29564664581, 29525020992, 29484803437, 29444011195, 29402643512, 29360699601, 29318178642, 29275079780, 29231402226,
  29187145054, 29142307302, 29096887972, 29050886132, 29004300706, 28957130580, 28909374708, 28861031893, 28812101232, 28762581553,
  28712471529, 28661769786, 28610474905, 28558585420, 28506099938, 28453016894, 28399334673, 28345051607, 28290165974, 28234676130,
  28178580240, 28121876412, 28064562695, 28006637273, 27948098174, 27888943055, 27829169823, 27768776243, 27707759877, 27646118452,
  27583849358, 27520950206, 27457418187, 27393250634, 27328444725, 27262997536, 27196906065, 27130167188, 27062777649, 26994734102,
  26926033083, 26856671005, 26786644163, 26715948687, 26644580704, 26572536042, 26499810369, 26426399181, 26352297794, 26277501326,
  26202004694, 26125802590, 26048889473, 25971259544, 25892906799, 25813824849, 25734006982, 25653446134, 25572134854, 25490065264,
  25407229015, 25323617233, 25239220478, 25154028601, 25068030689, 24981214946, 24893568535, 24805077392, 24715725944, 24625496757,
  24534370014, 24442321874, 24349889370, 24257070796, 24163864421, 24070268505, 23976342887, 23882114813, 23787489862, 23692466231,
  23597037831, 23501207087, 23404972140, 23308331110, 23211282096, 23113818791, 23015943646, 22917654700, 22818949972, 22719827460,
  22620280618, 22520302817, 22419901099, 22319082591, 22217826682, 22116126513, 22013998631, 21911436145, 21808441594, 21705036667,
  21601185589, 21496881216, 21392126040, 21286927488, 21181273355, 21075161211, 20968588588, 20861553008, 20754051951, 20646087972,
  20537658521, 20428755845, 20319377288, 20209525438, 20099197607, 19988401714, 19877124378, 19765346611, 19653076353, 19540310719,
  19427140403, 19313391101, 19199143096, 19084393373, 18969138877, 18853376509, 18737103128, 18620315549, 18503010543, 18385178931,
  18266823298, 18147940272, 18028526432, 17908578308, 17788092376, 17667058870, 17545480360, 17423353160, 17300673541, 17177437690,
  17053635282, 16929268872, 16804334491, 16678828080, 16552745526, 16426082649, 16298835201, 16170998862, 16042562313, 15913528022,
  15783891446, 15653647961, 15522792862, 15391321362, 15259316362, 15126846235, 14993729637, 14859976174, 14725565561, 14590492293,
  14454766150, 14318366038, 14181286156, 14043615616, 13905253217, 13766192772, 13626427998, 13485952450, 13344759565, 13202842658,
  13060212018, 12916843475, 12772729899, 12627863965, 12482256218, 12335880970, 12188730421, 12040815270, 11892108569, 11742659500,
  11592421194, 11441365384, 11289483054, 11136764914, 10983201455, 10828803775, 10673540950, 10517402685, 10360378425, 10202457276,
  10043650534, 9883924169, 9723266309, 9561664748, 9399141211, 9235666530, 9071175302, 8905708056, 8739238299, 8571728894,
  8403205678, 8233608467, 8062972660, 7891223835, 7718383166, 7544421832, 7369318980, 7193058667, 7015616587, 6836967225,
  6657091646, 6475966176, 6293566271, 6109868160, 5924839484, 5738476152, 5550722778, 5361547471, 5170916607, 4978794380,
  4785142518, 4589921155, 4393086644, 4194593457, 3994392143, 3792441129, 3588668411, 3383012033, 3175404787, 2965772947,
  2754035587, 2540104006, 2323879317, 2105255570, 1884101192, 1660274621, 1433612988, 1203925683, 970988754, 734528391,
  494209234, 249603655, 0]

private def c172_out : List Nat :=
[0, 191003387, 381414660, 571233815, 760460848, 949095756, 1137138536, 1324589187, 1511447706, 1697714094,
  1883388350, 2068470475, 2252960470, 2436858337, 2620164079, 2802877699, 2984999202, 3166528592, 3347465874, 3527811055,
  3707564142, 3886725142, 4065294063, 4243270915, 4420655707, 4597448449, 4773649152, 4949257827, 5124274487, 5298699145,
  5472531814, 5645772508, 5818421242, 5990478031, 6161942892, 6332815840, 6503096893, 6672786069, 6841883385, 7010388861,
  7178302515, 7345624367, 7512354437, 7678492747, 7844039317, 8008994169, 8173357325, 8337128807, 8500308639, 8662896843,
  8824893444, 8986298465, 9147111930, 9307333864, 9466964292, 9626003238, 9784450728, 9942306787, 10099571440, 10256244712,
  10412326629, 10567817217, 10722716501, 10877024506, 11030741257, 11183866780, 11336401099, 11488344239, 11639696225, 11790457081,
  11940626830, 12090205496, 12239193102, 12387589670, 12535395223, 12682609781, 12829233366, 12975265997, 13120707694, 13265558475,
  13409818357, 13553487358, 13696565493, 13839052777, 13980949224, 14122254846, 14262969654, 14403093659, 14542626869, 14681569291,
  14819920930, 14957681791, 15094851877, 15231431188, 15367419723, 15502817479, 15637624450, 15771840630, 15905466010, 16038500578,
  16170944320, 16302797220, 16434059259, 16564730415, 16694810664, 16824299978, 16953198328, 17081505679, 17209221995, 17336347236,
  17462881357, 17588824312, 17714176048, 17838936510, 17963105639, 18086683370, 18209669634, 18332064357, 18453867461, 18575078862,
  18695698470, 18815726189, 18935161918, 19054005549, 19172256967, 19289916050, 19406982669, 19523456685, 19639337952, 19754626314,
  19869321623, 19983423742, 20096932540, 20209847896, 20322169699, 20433897849, 20545032254, 20655572829, 20765519497, 20874872188,
  20983630840, 21091795397, 21199365810, 21306342038, 21412724045, 21518511803, 21623705289, 21728304487, 21832309387, 21935719984,
  22038536279, 22140758280, 22242385999, 22343419453, 22443858665, 22543703663, 22642954480, 22741611155, 22839673732, 22937142258,
  23034016785, 23130297370, 23225984073, 23321076958, 23415576094, 23509481552, 23602793408, 23695511740, 23787636631, 23879168166,
  23970106434, 24060451526, 24150203536, 24239362561, 24327928702, 24415902060, 24503282740, 24590070848, 24676266496, 24761869794,
  24846880854, 24931299791, 25015126720, 25098361759, 25181005027, 25263056643, 25344516729, 25425385407, 25505662799, 25585349029,
  25664444221, 25742948499, 25820861988, 25898184813, 25974917100, 26051058973, 26126610557, 26201571977, 26275943356, 26349724818,
  26422916485, 26495518480, 26567530923, 26638953934, 26709787631, 26780032132, 26849687552, 26918754005, 26987231603, 27055120456,
  27122420672, 27189132357, 27255255618, 27320790564, 27385737301, 27450095933, 27513866559, 27577049276, 27639644176, 27701651349,
  27763070879, 27823902849, 27884147339, 27943804423, 28002874171, 28061356648, 28119251913, 28176560020, 28233281019, 28289414953,
  28344961860, 28399921772, 28454294715, 28508080708, 28561279765, 28613891893, 28665917092, 28717355357, 28768206675, 28818471027,
  28868148386, 28917238715, 28965741971, 29013658102, 29060987048, 29107728738, 29153883094, 29199450028, 29244429441, 29288821226,
  29332625266, 29375841431, 29418469583, 29460509573, 29501961239, 29542824408, 29583098895, 29622784501, 29661881017, 29700388218,
  29738305867, 29775633713, 29812371489, 29848518915, 29884075696, 29919041519, 29953416056, 29987198962, 30020389874, 30052988412,
  30084994177, 30116406750, 30147225692, 30177450545, 30207080829, 30236116042, 30264555657, 30292399125, 30319645870, 30346295292,
  30372346761, 30397799620, 30422653183, 30446906731, 30470559513, 30493610743, 30516059599, 30537905220, 30559146705, 30579783109,
  30599813441, 30619236661, 30638051676, 30656257336, 30673852429, 30690835675, 30707205720, 30722961128, 30738100369, 30752621807,
  30766523677, 30779807347, 30792474166, 30804525466, 30815962561, 30826787104, 30837000899, 30846605189, 30855601200, 30863990115,
  30871773125, 30878951402, 30885526101, 30891498359, 30896869270, 30901639936, 30905811441, 30909384851, 30912361215, 30914741536,
  30916526775, 30917717926, 30918316021, 30918321964, 30917736615, 30916560925, 30914795800, 30912442154, 30909501024, 30905973231,
  30901859550, 30897160767, 30891877705, 30886011113, 30879561721, 30872530240, 30864917363, 30856723763, 30847950126, 30838597117,
  30828665354, 30818155434, 30807067968, 30795403545, 30783162799, 30770346282, 30756954432, 30742987730, 30728446638, 30713332143,
  30697644213, 30681383282, 30664549764, 30647144054, 30629166526, 30610617533, 30591497408, 30571806463, 30551544956, 30530713157,
  30509311315, 30487339659, 30464798395, 30441687708, 30418007725, 30393758587, 30368940414, 30343553301, 30317597323, 30291072493,
  30263978840, 30236316368, 30208085058, 30179284869, 30149915733, 30119977560, 30089470234, 30058393575, 30026747418, 29994531572,
  29961745820, 29928389920, 29894463604, 29859967085, 29824900975, 29789264827, 29753058252, 29716280746, 29678931776, 29641010868,
  29602517429, 29563450836, 29523810987, 29483597193, 29442808731, 29401444848, 29359504758, 29316987639, 29273892637, 29230218962,
  29185965689, 29141131855, 29095716462, 29049718578, 29003137127, 28955970995, 28908219136, 28859880353, 28810953742, 28761438132,
  28711332195, 28660634557, 28609343800, 28557458457, 28504977134, 28451898267, 28398220240, 28343941386, 28289059983, 28233574386,
  28177482761, 28120783215, 28063473796, 28005552690, 27947017923, 27887867153, 27828098287, 27767709089, 27706697122, 27645060113,
  27582795451, 27519900747, 27456373193, 27392210120, 27327408708, 27261966031, 27195879088, 27129144754, 27061759774, 26993720802,
  26925024373, 26855666900, 26785644679, 26714953838, 26643590505, 26571550509, 26498829516, 26425423023, 26351326345, 26276534602,
  26201042709, 26124845359, 26047937009, 25970311862, 25891963913, 25812886773, 25733073730, 25652517720, 25571211292, 25489146568,
  25406315198, 25322708309, 25238316461, 25153129504, 25067136526, 24980325730, 24892684279, 24804198109, 24714851647, 24624627460,
  24533505729, 24441462614, 24349035135, 24256221586, 24163020236, 24069429345, 23975508752, 23881285703, 23786665777, 23691647171,
  23596223796, 23500398077, 23404168155, 23307532150, 23210488161, 23113029881, 23015159761, 22916875840, 22818176137, 22719058650,
  22619516833, 22519544057, 22419147364, 22318333881, 22217082997, 22115387853, 22013264996, 21910707535, 21807718009, 21704318107,
  21600472054, 21496172706, 21391422555, 21286229028, 21180579920, 21074472801, 20967905203, 20860874648, 20753378616, 20645419662,
  20536995236, 20428097585, 20318724053, 20208877228, 20098554421, 19987763553, 19876491242, 19764718500, 19652453266, 19539692657,
  19426527366, 19312783089, 19198540109, 19083795411, 18968545940, 18852788597, 18736520241, 18619737687, 18502437706, 18384611119,
  18266260511, 18147382510, 18027973695, 17908030596, 17787549689, 17666521208, 17544947723, 17422825548, 17300150954, 17176920128,
  17053122745, 16928761360, 16803832004, 16678330617, 16552253087, 16425595235, 16298352812, 16170521498, 16042089974, 15913060708,
  15783429157, 15653190697, 15522340623, 15390874148, 15258874173, 15126409071, 14993297498, 14859549060, 14725143472, 14590075228,
  14454354110, 14317959022, 14180884165, 14043218649, 13904861275, 13765805855, 13626046106, 13485575583, 13344387723, 13202475841,
  13059850226, 12916486708, 12772378156, 12627517246, 12481914524, 12335544301, 12188398777, 12040488651, 11891786975, 11742342931,
  11592109650, 11441058865, 11289181559, 11136468444, 10982910010, 10828517355, 10673259555, 10517126315, 10360107080, 10202190956,
  10043389239, 9883667899, 9723015064, 9561418528, 9398900016, 9235430359, 9070944156, 8905481935, 8739017203, 8571512823,
  8402994632, 8233402446, 8062771664, 7891027864, 7718192220, 7544235911, 7369138084, 7192882796, 7015445740, 6836801403,
  6656930849, 6475810403, 6293415523, 6109722437, 5924698785, 5738340478, 5550592129, 5361421847, 5170796008, 4978678806,
  4785031969, 4589815631, 4392986145, 4194497983, 3994301694, 3792355705, 3588588012, 3382936659, 3175334438, 2965707623,
  2753975288, 2540048732, 2323829068, 2105210346, 1884060993, 1660239447, 1433582839, 1203900559, 970968655, 734513317,
  494199185, 249598631, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 642 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 512 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105154608 105969760 1000000 tailC_130_1024 512 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 363811198472 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    363811198472 * 815152 ^ 120 ≤ 9 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 9 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 642, (runPrimalTours 642 130 1024 120 (gsInitList180 642)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 642) (b := 130) (epsP := 1024) (s_sub_b := 512) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105154608) (bp := 105969760) (p := 815152) (q := 1000000)
    (D := 1000000000) (A := 363811198472) (B := 9) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 642 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 473) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 642 170 44000 8 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 472) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 642 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 471) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 642 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 470) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 642 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 470) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 642 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 642 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 642 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 642 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 642 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 642 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 642 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 642 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 190999724 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 642 W14_D_FIN W14_EPS_172 (runCone 642 w14OuterCone c172_out) = 190999724 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 190999724 D24 (2965559 * 2965559) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 642 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 642 642 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 642 642 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 642, (gsSchedUQ24_180 642 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 642 w14OuterStages = (runPrimalTours 642 172 W14_EPS_172 17 (runPrimalTours 642 171 W14_EPS_172 2 (runPrimalTours 642 170 W14_EPS_172 8 (runPrimalTours 642 169 W14_EPS_172 1 (runPrimalTours 642 130 W14_EPS_PRE 120 (gsInitList180 642)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 642 w14OuterStages = (runPrimalTours 642 172 44000 17 (runPrimalTours 642 171 44000 2 (runPrimalTours 642 170 44000 8 (runPrimalTours 642 169 44000 1 (runPrimalTours 642 130 1024 120 (gsInitList180 642)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 642, (runPrimalTours 642 169 44000 1 (runPrimalTours 642 130 1024 120 (gsInitList180 642))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 642, (runPrimalTours 642 170 44000 8 (runPrimalTours 642 169 44000 1 (runPrimalTours 642 130 1024 120 (gsInitList180 642)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h1 r hr
  have h3 : ∀ r ≤ 642, (runPrimalTours 642 171 44000 2 (runPrimalTours 642 170 44000 8 (runPrimalTours 642 169 44000 1 (runPrimalTours 642 130 1024 120 (gsInitList180 642))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 642 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 642) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 642) (le_refl 642)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 642) (le_refl 642)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 190999724 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 642 W14_D_FIN W14_EPS_172
            (runCone 642 w14OuterCone (gsSchedUQ24_180 642 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 642 W14_D_FIN W14_EPS_172 (runCone 642 w14OuterCone c172_out) := hmono_n
      _ = 190999724 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((190999724 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2965559 * 2965559 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
