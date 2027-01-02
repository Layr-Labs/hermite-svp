import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 955` Hermite Multiplier (`gamma = 47807090 / 10000 = 4780.709000`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x1 -> 170x18 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `284283941` (`gamma_exact = 4780.601524 <= 4780.709000`).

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
def W14_GAMMA_NUM : Nat := 47807090
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 18 W14_EPS_172
  , .primal 171 8 W14_EPS_172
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
[0, 2409697152, 4814342528, 7213936128, 9608477952, 11997968000, 14382406272, 16761792768, 19136127488, 21505410432,
  23869641600, 26228820992, 28582948608, 30932024448, 33276048512, 35615020800, 37948941312, 40277810048, 42601627008, 44920392192,
  47234105600, 49542767232, 51846377088, 54144935168, 56438441472, 58726896000, 61010298752, 63288649728, 65561948928, 67830196352,
  70093392000, 72351535872, 74604627968, 76852668288, 79095656832, 81333593600, 83566478592, 85794311808, 88017093248, 90234822912,
  92447500800, 94655126912, 96857701248, 99055223808, 101247694592, 103435113600, 105617480832, 107794796288, 109967059968, 112134271872,
  114296432000, 116453540352, 118605596928, 120752601728, 122894554752, 125031456000, 127163305472, 129290103168, 131411849088, 133528543232,
  135640185600, 137746776192, 139848315008, 141944802048, 144036237312, 146122620800, 148203952512, 150280232448, 152351460608, 154417636992,
  156478761600, 158534834432, 160585855488, 162631824768, 164672742272, 166708608000, 168739421952, 170765184128, 172785894528, 174801553152,
  176812160000, 178817715072, 180818218368, 182813669888, 184804069632, 186789417600, 188769713792, 190744958208, 192715150848, 194680291712,
  196640380800, 198595418112, 200545403648, 202490337408, 204430219392, 206365049600, 208294828032, 210219554688, 212139229568, 214053852672,
  215963424000, 217867943552, 219767411328, 221661827328, 223551191552, 225435504000, 227314764672, 229188973568, 231058130688, 232922236032,
  234781289600, 236635291392, 238484241408, 240328139648, 242166986112, 244000780800, 245829523712, 247653214848, 249471854208, 251285441792,
  253093977600, 254897461632, 256695893888, 258489274368, 260277603072, 262060880000, 263839105152, 265612278528, 267380400128, 269143469952,
  270901488000, 272654454272, 274402368768, 276145231488, 277883042432, 279615801600, 281343508992, 283066164608, 284783768448, 286496320512,
  288203820800, 289906269312, 291603666048, 293296011008, 294983304192, 296665545600, 298342735232, 300014873088, 301681959168, 303343993472,
  305000976000, 306652906752, 308299785728, 309941612928, 311578388352, 313210112000, 314836783872, 316458403968, 318074972288, 319686488832,
  321292953600, 322894366592, 324490727808, 326082037248, 327668294912, 329249500800, 330825654912, 332396757248, 333962807808, 335523806592,
  337079753600, 338630648832, 340176492288, 341717283968, 343253023872, 344783712000, 346309348352, 347829932928, 349345465728, 350855946752,
  352361376000, 353861753472, 355357079168, 356847353088, 358332575232, 359812745600, 361287864192, 362757931008, 364222946048, 365682909312,
  367137820800, 368587680512, 370032488448, 371472244608, 372906948992, 374336601600, 375761202432, 377180751488, 378595248768, 380004694272,
  381409088000, 382808429952, 384202720128, 385591958528, 386976145152, 388355280000, 389729363072, 391098394368, 392462373888, 393821301632,
  395175177600, 396524001792, 397867774208, 399206494848, 400540163712, 401868780800, 403192346112, 404510859648, 405824321408, 407132731392,
  408436089600, 409734396032, 411027650688, 412315853568, 413599004672, 414877104000, 416150151552, 417418147328, 418681091328, 419938983552,
  421191824000, 422439612672, 423682349568, 424920034688, 426152668032, 427380249600, 428602779392, 429820257408, 431032683648, 432240058112,
  433442380800, 434639651712, 435831870848, 437019038208, 438201153792, 439378217600, 440550229632, 441717189888, 442879098368, 444035955072,
  445187760000, 446334513152, 447476214528, 448612864128, 449744461952, 450871008000, 451992502272, 453108944768, 454220335488, 455326674432,
  456427961600, 457524196992, 458615380608, 459701512448, 460782592512, 461858620800, 462929597312, 463995522048, 465056395008, 466112216192,
  467162985600, 468208703232, 469249369088, 470284983168, 471315545472, 472341056000, 473361514752, 474376921728, 475387276928, 476392580352,
  477392832000, 478388031872, 479378179968, 480363276288, 481343320832, 482318313600, 483288254592, 484253143808, 485212981248, 486167766912,
  487117500800, 488062182912, 489001813248, 489936391808, 490865918592, 491790393600, 492709816832, 493624188288, 494533507968, 495437775872,
  496336992000, 497231156352, 498120268928, 499004329728, 499883338752, 500757296000, 501626201472, 502490055168, 503348857088, 504202607232,
  505051305600, 505894952192, 506733547008, 507567090048, 508395581312, 509219020800, 510037408512, 510850744448, 511659028608, 512462260992,
  513260441600, 514053570432, 514841647488, 515624672768, 516402646272, 517175568000, 517943437952, 518706256128, 519464022528, 520216737152,
  520964400000, 521707011072, 522444570368, 523177077888, 523904533632, 524626937600, 525344289792, 526056590208, 526763838848, 527466035712,
  528163180800, 528855274112, 529542315648, 530224305408, 530901243392, 531573129600, 532239964032, 532901746688, 533558477568, 534210156672,
  534856784000, 535498359552, 536134883328, 536766355328, 537392775552, 538014144000, 538630460672, 539241725568, 539847938688, 540449100032,
  541045209600, 541636267392, 542222273408, 542803227648, 543379130112, 543949980800, 544515779712, 545076526848, 545632222208, 546182865792,
  546728457600, 547268997632, 547804485888, 548334922368, 548860307072, 549380640000, 549895921152, 550406150528, 550911328128, 551411453952,
  551906528000, 552396550272, 552881520768, 553361439488, 553836306432, 554306121600, 554770884992, 555230596608, 555685256448, 556134864512,
  556579420800, 557018925312, 557453378048, 557882779008, 558307128192, 558726425600, 559140671232, 559549865088, 559954007168, 560353097472,
  560747136000, 561136122752, 561520057728, 561898940928, 562272772352, 562641552000, 563005279872, 563363955968, 563717580288, 564066152832,
  564409673600, 564748142592, 565081559808, 565409925248, 565733238912, 566051500800, 566364710912, 566672869248, 566975975808, 567274030592,
  567567033600, 567854984832, 568137884288, 568415731968, 568688527872, 568956272000, 569218964352, 569476604928, 569729193728, 569976730752,
  570219216000, 570456649472, 570689031168, 570916361088, 571138639232, 571355865600, 571568040192, 571775163008, 571977234048, 572174253312,
  572366220800, 572553136512, 572735000448, 572911812608, 573083572992, 573250281600, 573411938432, 573568543488, 573720096768, 573866598272,
  574008048000, 574144445952, 574275792128, 574402086528, 574523329152, 574639520000, 574750659072, 574856746368, 574957781888, 575053765632,
  575144697600, 575230577792, 575311406208, 575387182848, 575457907712, 575523580800, 575584202112, 575639771648, 575690289408, 575735755392,
  575776169600, 575811532032, 575841842688, 575867101568, 575887308672, 575902464000, 575912567552, 575917619328, 575917619328, 575912567552,
  575902464000, 575887308672, 575867101568, 575841842688, 575811532032, 575776169600, 575735755392, 575690289408, 575639771648, 575584202112,
  575523580800, 575457907712, 575387182848, 575311406208, 575230577792, 575144697600, 575053765632, 574957781888, 574856746368, 574750659072,
  574639520000, 574523329152, 574402086528, 574275792128, 574144445952, 574008048000, 573866598272, 573720096768, 573568543488, 573411938432,
  573250281600, 573083572992, 572911812608, 572735000448, 572553136512, 572366220800, 572174253312, 571977234048, 571775163008, 571568040192,
  571355865600, 571138639232, 570916361088, 570689031168, 570456649472, 570219216000, 569976730752, 569729193728, 569476604928, 569218964352,
  568956272000, 568688527872, 568415731968, 568137884288, 567854984832, 567567033600, 567274030592, 566975975808, 566672869248, 566364710912,
  566051500800, 565733238912, 565409925248, 565081559808, 564748142592, 564409673600, 564066152832, 563717580288, 563363955968, 563005279872,
  562641552000, 562272772352, 561898940928, 561520057728, 561136122752, 560747136000, 560353097472, 559954007168, 559549865088, 559140671232,
  558726425600, 558307128192, 557882779008, 557453378048, 557018925312, 556579420800, 556134864512, 555685256448, 555230596608, 554770884992,
  554306121600, 553836306432, 553361439488, 552881520768, 552396550272, 551906528000, 551411453952, 550911328128, 550406150528, 549895921152,
  549380640000, 548860307072, 548334922368, 547804485888, 547268997632, 546728457600, 546182865792, 545632222208, 545076526848, 544515779712,
  543949980800, 543379130112, 542803227648, 542222273408, 541636267392, 541045209600, 540449100032, 539847938688, 539241725568, 538630460672,
  538014144000, 537392775552, 536766355328, 536134883328, 535498359552, 534856784000, 534210156672, 533558477568, 532901746688, 532239964032,
  531573129600, 530901243392, 530224305408, 529542315648, 528855274112, 528163180800, 527466035712, 526763838848, 526056590208, 525344289792,
  524626937600, 523904533632, 523177077888, 522444570368, 521707011072, 520964400000, 520216737152, 519464022528, 518706256128, 517943437952,
  517175568000, 516402646272, 515624672768, 514841647488, 514053570432, 513260441600, 512462260992, 511659028608, 510850744448, 510037408512,
  509219020800, 508395581312, 507567090048, 506733547008, 505894952192, 505051305600, 504202607232, 503348857088, 502490055168, 501626201472,
  500757296000, 499883338752, 499004329728, 498120268928, 497231156352, 496336992000, 495437775872, 494533507968, 493624188288, 492709816832,
  491790393600, 490865918592, 489936391808, 489001813248, 488062182912, 487117500800, 486167766912, 485212981248, 484253143808, 483288254592,
  482318313600, 481343320832, 480363276288, 479378179968, 478388031872, 477392832000, 476392580352, 475387276928, 474376921728, 473361514752,
  472341056000, 471315545472, 470284983168, 469249369088, 468208703232, 467162985600, 466112216192, 465056395008, 463995522048, 462929597312,
  461858620800, 460782592512, 459701512448, 458615380608, 457524196992, 456427961600, 455326674432, 454220335488, 453108944768, 451992502272,
  450871008000, 449744461952, 448612864128, 447476214528, 446334513152, 445187760000, 444035955072, 442879098368, 441717189888, 440550229632,
  439378217600, 438201153792, 437019038208, 435831870848, 434639651712, 433442380800, 432240058112, 431032683648, 429820257408, 428602779392,
  427380249600, 426152668032, 424920034688, 423682349568, 422439612672, 421191824000, 419938983552, 418681091328, 417418147328, 416150151552,
  414877104000, 413599004672, 412315853568, 411027650688, 409734396032, 408436089600, 407132731392, 405824321408, 404510859648, 403192346112,
  401868780800, 400540163712, 399206494848, 397867774208, 396524001792, 395175177600, 393821301632, 392462373888, 391098394368, 389729363072,
  388355280000, 386976145152, 385591958528, 384202720128, 382808429952, 381409088000, 380004694272, 378595248768, 377180751488, 375761202432,
  374336601600, 372906948992, 371472244608, 370032488448, 368587680512, 367137820800, 365682909312, 364222946048, 362757931008, 361287864192,
  359812745600, 358332575232, 356847353088, 355357079168, 353861753472, 352361376000, 350855946752, 349345465728, 347829932928, 346309348352,
  344783712000, 343253023872, 341717283968, 340176492288, 338630648832, 337079753600, 335523806592, 333962807808, 332396757248, 330825654912,
  329249500800, 327668294912, 326082037248, 324490727808, 322894366592, 321292953600, 319686488832, 318074972288, 316458403968, 314836783872,
  313210112000, 311578388352, 309941612928, 308299785728, 306652906752, 305000976000, 303343993472, 301681959168, 300014873088, 298342735232,
  296665545600, 294983304192, 293296011008, 291603666048, 289906269312, 288203820800, 286496320512, 284783768448, 283066164608, 281343508992,
  279615801600, 277883042432, 276145231488, 274402368768, 272654454272, 270901488000, 269143469952, 267380400128, 265612278528, 263839105152,
  262060880000, 260277603072, 258489274368, 256695893888, 254897461632, 253093977600, 251285441792, 249471854208, 247653214848, 245829523712,
  244000780800, 242166986112, 240328139648, 238484241408, 236635291392, 234781289600, 232922236032, 231058130688, 229188973568, 227314764672,
  225435504000, 223551191552, 221661827328, 219767411328, 217867943552, 215963424000, 214053852672, 212139229568, 210219554688, 208294828032,
  206365049600, 204430219392, 202490337408, 200545403648, 198595418112, 196640380800, 194680291712, 192715150848, 190744958208, 188769713792,
  186789417600, 184804069632, 182813669888, 180818218368, 178817715072, 176812160000, 174801553152, 172785894528, 170765184128, 168739421952,
  166708608000, 164672742272, 162631824768, 160585855488, 158534834432, 156478761600, 154417636992, 152351460608, 150280232448, 148203952512,
  146122620800, 144036237312, 141944802048, 139848315008, 137746776192, 135640185600, 133528543232, 131411849088, 129290103168, 127163305472,
  125031456000, 122894554752, 120752601728, 118605596928, 116453540352, 114296432000, 112134271872, 109967059968, 107794796288, 105617480832,
  103435113600, 101247694592, 99055223808, 96857701248, 94655126912, 92447500800, 90234822912, 88017093248, 85794311808, 83566478592,
  81333593600, 79095656832, 76852668288, 74604627968, 72351535872, 70093392000, 67830196352, 65561948928, 63288649728, 61010298752,
  58726896000, 56438441472, 54144935168, 51846377088, 49542767232, 47234105600, 44920392192, 42601627008, 40277810048, 37948941312,
  35615020800, 33276048512, 30932024448, 28582948608, 26228820992, 23869641600, 21505410432, 19136127488, 16761792768, 14382406272,
  11997968000, 9608477952, 7213936128, 4814342528, 2409697152, 0]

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
[0, 343801371, 686883237, 1029245598, 1370888454, 1711811805, 2052015651, 2391499992, 2730264828, 3068310159,
  3405635985, 3742242306, 4078129122, 4413296433, 4747744239, 5081472539, 5414481334, 5746770624, 6078340409, 6409190689,
  6739321464, 7068732733, 7397424497, 7725396756, 8052649510, 8379182758, 8704996501, 9030090739, 9354465472, 9678120699,
  10001056421, 10323272637, 10644769348, 10965546554, 11285604254, 11604942449, 11923561138, 12241460322, 12558640000, 12875100173,
  13190840840, 13505862002, 13820163658, 14133745809, 14446608454, 14758751594, 15070175228, 15380879357, 15690863980, 16000129098,
  16308674710, 16616500817, 16923607418, 17229994514, 17535662105, 17840610190, 18144838770, 18448347844, 18751137413, 19053207477,
  19354558035, 19655189088, 19955100636, 20254292679, 20552765216, 20850518248, 21147551775, 21443865797, 21739460314, 22034335326,
  22328490833, 22621926835, 22914643332, 23206640324, 23497917812, 23788475795, 24078314273, 24367433247, 24655832716, 24943512680,
  25230473140, 25516714095, 25802235546, 26087037492, 26371119934, 26654482872, 26937126305, 27219050234, 27500254659, 27780739580,
  28060504997, 28339550909, 28617877317, 28895484221, 29172371621, 29448539517, 29723987909, 29998716797, 30272726181, 30546016061,
  30818586437, 31090437309, 31361568676, 31631980539, 31901672898, 32170645753, 32438899104, 32706432951, 32973247293, 33239342131,
  33504717465, 33769373294, 34033309619, 34296526440, 34559023756, 34820801567, 35081859874, 35342198676, 35601817973, 35860717765,
  36118898052, 36376358834, 36633100111, 36889121883, 37144424150, 37399006911, 37652870167, 37906013917, 38158438162, 38410142901,
  38661128134, 38911393861, 39160940082, 39409766797, 39657874006, 39905261708, 40151929904, 40397878593, 40643107776, 40887617452,
  41131407621, 41374478283, 41616829438, 41858461086, 42099373227, 42339565861, 42579038988, 42817792607, 43055826719, 43293141324,
  43529736421, 43765612011, 44000768093, 44235204668, 44468921735, 44701919295, 44934197347, 45165755892, 45396594929, 45626714459,
  45856114481, 46084794996, 46312756004, 46539997504, 46766519497, 46992321983, 47217404962, 47441768435, 47665412401, 47888336861,
  48110541814, 48332027261, 48552793202, 48772839637, 48992166567, 49210773991, 49428661910, 49645830324, 49862279233, 50078008638,
  50293018538, 50507308934, 50720879827, 50933731216, 51145863102, 51357275485, 51567968365, 51777941743, 51987195619, 52195729993,
  52403544865, 52610640236, 52817016105, 53022672473, 53227609341, 53431826708, 53635324575, 53838102942, 54040161809, 54241501176,
  54442121044, 54642021412, 54841202281, 55039663651, 55237405521, 55434427892, 55630730764, 55826314137, 56021178011, 56215322386,
  56408747262, 56601452638, 56793438515, 56984704893, 57175251771, 57365079149, 57554187027, 57742575405, 57930244283, 58117193660,
  58303423536, 58488933911, 58673724784, 58857796155, 59041148024, 59223780390, 59405693253, 59586886612, 59767360467, 59947114817,
  60126149662, 60304465002, 60482060836, 60658937163, 60835093983, 61010531295, 61185249099, 61359247394, 61532526180, 61705085456,
  61876925222, 62048045477, 62218446221, 62388127453, 62557089172, 62725331378, 62892854070, 63059657248, 63225740911, 63391105059,
  63555749692, 63719674809, 63882880409, 64045366493, 64207133060, 64368180109, 64528507640, 64688115653, 64847004148, 65005173125,
  65162622583, 65319352522, 65475362943, 65630653845, 65785225228, 65939077092, 66092209437, 66244622264, 66396315573, 66547289364,
  66697543637, 66847078393, 66995893632, 67143989354, 67291365560, 67438022251, 67583959427, 67729177089, 67873675238, 68017453875,
  68160513000, 68302852614, 68444472719, 68585373315, 68725554404, 68865015986, 69003758063, 69141780636, 69279083706, 69415667275,
  69551531344, 69686675914, 69821100987, 69954806564, 70087792647, 70220059237, 70351606336, 70482433945, 70612542066, 70741930701,
  70870599851, 70998549517, 71125779701, 71252290405, 71378081630, 71503153377, 71627505648, 71751138444, 71874051766, 71996245615,
  72117719993, 72238474900, 72358510337, 72477826305, 72596422804, 72714299834, 72831457396, 72947895490, 73063614116, 73178613273,
  73292892961, 73406453179, 73519293927, 73631415204, 73742817008, 73853499338, 73963462193, 74072705571, 74181229471, 74289033891,
  74396118828, 74502484281, 74608130247, 74713056723, 74817263708, 74920751198, 75023519191, 75125567684, 75226896673, 75327506156,
  75427396130, 75526566592, 75625017538, 75722748966, 75819760871, 75916053251, 76011626103, 76106479423, 76200613207, 76294027453,
  76386722157, 76478697317, 76569952929, 76660488990, 76750305497, 76839402447, 76927779837, 77015437665, 77102375928, 77188594624,
  77274093750, 77358873304, 77442933285, 77526273690, 77608894518, 77690795768, 77771977438, 77852439527, 77932182035, 78011204961,
  78089508304, 78167092065, 78243956244, 78320100841, 78395525856, 78470231291, 78544217147, 78617483425, 78690030127, 78761857255,
  78832964811, 78903352798, 78973021218, 79041970075, 79110199372, 79177709113, 79244499302, 79310569943, 79375921040, 79440552598,
  79504464623, 79567657119, 79630130092, 79691883548, 79752917493, 79813231933, 79872826875, 79931702325, 79989858291, 80047294779,
  80104011797, 80160009352, 80215287452, 80269846104, 80323685316, 80376805096, 80429205453, 80480886394, 80531847927, 80582090060,
  80631612802, 80680416160, 80728500143, 80775864758, 80822510013, 80868435916, 80913642474, 80958129694, 81001897583, 81044946148,
  81087275395, 81128885329, 81169775956, 81209947281, 81249399309, 81288132043, 81326145486, 81363439641, 81400014509, 81435870091,
  81471006387, 81505423396, 81539121116, 81572099544, 81604358676, 81635898505, 81666719025, 81696820227, 81726202100, 81754864633,
  81782807812, 81810031621, 81836536045, 81862321066, 81887386665, 81911732823, 81935359519, 81958266733, 81980454443, 82001922627,
  82022671263, 82042700329, 82062009802, 82080599660, 82098469880, 82115620441, 82132051320, 82147762496, 82162753947, 82177025653,
  82190577594, 82203409751, 82215522105, 82226914639, 82237587335, 82247540177, 82256773151, 82265286242, 82273079437, 82280152725,
  82286506095, 82292139537, 82297053043, 82301246606, 82304720220, 82307473881, 82309507585, 82310821332, 82311415120, 82311288951,
  82310442828, 82308876754, 82306590735, 82303584778, 82299858892, 82295413087, 82290247375, 82284361769, 82277756283, 82270430934,
  82262385739, 82253620718, 82244135891, 82233931280, 82223006908, 82211362799, 82198998980, 82185915477, 82172112319, 82157589535,
  82142347156, 82126385213, 82109703739, 82092302768, 82074182334, 82055342472, 82035783219, 82015504611, 81994506686, 81972789481,
  81950353036, 81927197389, 81903322580, 81878728649, 81853415635, 81827383578, 81800632518, 81773162495, 81744973549, 81716065719,
  81686439043, 81656093561, 81625029310, 81593246327, 81560744648, 81527524309, 81493585344, 81458927785, 81423551664, 81387457011,
  81350643855, 81313112222, 81274862136, 81235893620, 81196206694, 81155801376, 81114677681, 81072835621, 81030275205, 80986996439,
  80942999326, 80898283865, 80852850051, 80806697875, 80759827323, 80712238378, 80663931017, 80614905213, 80565160932, 80514698135,
  80463516778, 80411616810, 80358998172, 80305660800, 80251604622, 80196829558, 80141335520, 80085122410, 80028190123, 79970538542,
  79912167541, 79853076983, 79793266718, 79732736586, 79671486412, 79609516007, 79546825167, 79483413672, 79419281284, 79354427782,
  79288852965, 79222556647, 79155538661, 79087798853, 79019337088, 78950153249, 78880247231, 78809618943, 78738268309, 78666195266,
  78593399767, 78519881776, 78445641270, 78370678240, 78294992688, 78218584628, 78141454084, 78063601093, 77985025701, 77905727965,
  77825707952, 77744965737, 77663501405, 77581315050, 77498406774, 77414776687, 77330424907, 77245351558, 77159556772, 77073040687,
  76985803448, 76897845205, 76809166115, 76719766338, 76629646040, 76538805391, 76447244565, 76354963741, 76261963099, 76168242830,
  76073803135, 75978644218, 75882766284, 75786169538, 75688854186, 75590820434, 75492068488, 75392598554, 75292410841, 75191505557,
  75089882907, 74987543096, 74884486324, 74780712789, 74676222685, 74571016204, 74465093534, 74358454857, 74251100351, 74143030190,
  74034244542, 73924743568, 73814527426, 73703596265, 73591950231, 73479589463, 73366514093, 73252724242, 73138220024, 73023001544,
  72907068896, 72790422166, 72673061428, 72554986745, 72436198168, 72316695737, 72196479480, 72075549411, 71953905531, 71831547828,
  71708476276, 71584690833, 71460191440, 71334978024, 71209050493, 71082408738, 70955052632, 70826982029, 70698196764, 70568696650,
  70438481480, 70307551025, 70175905033, 70043543229, 69910465313, 69776670960, 69642159817, 69506931504, 69370985613, 69234321707,
  69096939317, 68958837944, 68820017053, 68680476075, 68540214404, 68399231395, 68257526364, 68115098583, 67971947282, 67828071643,
  67683470802, 67538143841, 67392089789, 67245307618, 67097796238, 66949554496, 66800581169, 66650874962, 66500434500, 66349258323,
  66197344881, 66044692522, 65891299485, 65737163889, 65582283716, 65426656798, 65270280790, 65113153137, 64955275963, 64796651435,
  64637281601, 64477168347, 64316313606, 64154719275, 63992387932, 63829320795, 63665519691, 63500986409, 63335722701, 63169730282,
  63003010829, 62835565982, 62667397344, 62498506435, 62328894783, 62158563878, 61987515172, 61815750080, 61643269979, 61470076160,
  61296169923, 61121552532, 60946225210, 60770189143, 60593445428, 60415995173, 60237839447, 60058979280, 59879415663, 59699149545,
  59518181838, 59336513412, 59154145043, 58971077521, 58787311595, 58602847972, 58417687318, 58231830256, 58045278044, 57858032455,
  57670093853, 57481462675, 57292139196, 57102123649, 56911416339, 56720017407, 56527926948, 56335145742, 56141673785, 55947511025,
  55752657363, 55557112649, 55360876686, 55163949227, 54966330105, 54768018968, 54569015414, 54369318986, 54168929312, 53967845827,
  53766067908, 53563595020, 53360426426, 53156561772, 52952000346, 52746741225, 52540783424, 52334125893, 52126767518, 51918707278,
  51709943924, 51500476136, 51290302523, 51079421621, 50867832065, 50655532239, 50442520447, 50228794914, 50014354044, 49799196030,
  49583318577, 49366719718, 49149397297, 48931348891, 48712572294, 48493064853, 48272824209, 48051847449, 47830131845, 47607674468,
  47384472253, 47160522034, 46935820485, 46710364107, 46484149285, 46257172249, 46029429069, 45800915663, 45571627733, 45341560982,
  45110710720, 44879072049, 44646639850, 44413408769, 44179373199, 43944527271, 43708864825, 43472379399, 43235064202, 42996912176,
  42757915765, 42518066995, 42277357437, 42035778163, 41793319692, 41549971937, 41305724128, 41060564768, 40814481439, 40567460735,
  40319488105, 40070547652, 39820621890, 39569691378, 39317734272, 39064725661, 38810635849, 38556070388, 38301037202, 38045522910,
  37789508529, 37533002000, 37276000442, 37018594551, 36760610027, 36502127155, 36243142924, 35983654280, 35723658129, 35463151332,
  35202130708, 34940593030, 34678529123, 34415941575, 34152827018, 33889182034, 33625003156, 33360286865, 33095023398, 32829215328,
  32562858974, 32295950610, 32028486428, 31760456106, 31491862203, 31222700755, 30952967706, 30682658948, 30411770306, 30140297536,
  29868236323, 29595575352, 29322317096, 29048457017, 28773990496, 28498912834, 28223219248, 27946992645, 27670301404, 27392964185,
  27114990601, 26836360373, 26557068001, 26277123272, 25996505098, 25715207685, 25433320150, 25150741301, 24867464957, 24583484842,
  24298794519, 24013387432, 23727256903, 23440413230, 23152832251, 22864506844, 22575429692, 22285611351, 21995026141, 21703666271,
  21411542450, 21118627740, 20824971334, 20530526373, 20235264601, 19939177013, 19642254332, 19344487061, 19045886309, 18746421166,
  18446081351, 18144856322, 17842735200, 17539729295, 17235804594, 16930949241, 16625151047, 16318431754, 16010762211, 15702077036,
  15392416778, 15081754963, 14770054477, 14457341179, 14143554909, 13828731092, 13512795331, 13195768828, 12877622791, 12558336397,
  12237893737, 11916270537, 11593441319, 11269387187, 10944084506, 10617508776, 10289636273, 9960434687, 9629899980, 9297976822,
  8964633384, 8629836108, 8293549260, 7955734645, 7616352483, 7275359220, 6932709429, 6588353773, 6242250804, 5894328660,
  5544525541, 5192774419, 4839001773, 4483126913, 4125061413, 3764706712, 3401957250, 3036681932, 2668739794, 2297968732,
  1924179162, 1547148562, 1166605272, 782217513, 393564819, 0]

private def eVec130 : List Nat :=
[0, 4075194, 8146497, 12213867, 16277263, 20336644, 24391969, 28443198, 32490289, 36533201,
  40571895, 44606329, 48636463, 52662257, 56683671, 60700664, 64713195, 68721226, 72724717, 76723626,
  80717915, 84707544, 88692473, 92672664, 96648075, 100618669, 104584406, 108545246, 112501151, 116452082,
  120398000, 124338866, 128274641, 132205288, 136130767, 140051039, 143966068, 147875814, 151780240, 155679306,
  159572977, 163461213, 167343976, 171221231, 175092937, 178959059, 182819559, 186674400, 190523544, 194366955,
  198204595, 202036428, 205862417, 209682525, 213496716, 217304953, 221107199, 224903420, 228693578, 232477637,
  236255562, 240027316, 243792864, 247552170, 251305199, 255051915, 258792283, 262526268, 266253834, 269974946,
  273689570, 277397670, 281099213, 284794163, 288482485, 292164146, 295839112, 299507347, 303168818, 306823491,
  310471332, 314112307, 317746383, 321373526, 324993702, 328606879, 332213023, 335812101, 339404079, 342988926,
  346566608, 350137092, 353700347, 357256339, 360805037, 364346407, 367880418, 371407038, 374926235, 378437977,
  381942233, 385438971, 388928159, 392409766, 395883761, 399350113, 402808791, 406259763, 409703000, 413138470,
  416566143, 419985989, 423397977, 426802077, 430198259, 433586493, 436966749, 440338998, 443703209, 447059354,
  450407402, 453747325, 457079094, 460402679, 463718052, 467025183, 470324044, 473614607, 476896843, 480170724,
  483436221, 486693307, 489941953, 493182132, 496413816, 499636977, 502851588, 506057622, 509255050, 512443847,
  515623985, 518795437, 521958177, 525112177, 528257411, 531393854, 534521478, 537640258, 540750167, 543851179,
  546943269, 550026412, 553100580, 556165750, 559221896, 562268993, 565307015, 568335937, 571355736, 574366386,
  577367862, 580360141, 583343197, 586317007, 589281547, 592236793, 595182721, 598119307, 601046527, 603964359,
  606872779, 609771764, 612661291, 615541336, 618411878, 621272893, 624124358, 626966252, 629798553, 632621237,
  635434283, 638237669, 641031373, 643815374, 646589650, 649354180, 652108942, 654853915, 657589078, 660314411,
  663029892, 665735502, 668431218, 671117022, 673792892, 676458809, 679114753, 681760704, 684396641, 687022547,
  689638400, 692244181, 694839873, 697425454, 700000907, 702566213, 705121352, 707666306, 710201058, 712725588,
  715239878, 717743911, 720237668, 722721131, 725194283, 727657107, 730109585, 732551699, 734983433, 737404770,
  739815692, 742216184, 744606227, 746985806, 749354905, 751713507, 754061596, 756399157, 758726172, 761042628,
  763348507, 765643795, 767928476, 770202536, 772465959, 774718729, 776960834, 779192257, 781412984, 783623001,
  785822294, 788010848, 790188649, 792355685, 794511940, 796657401, 798792056, 800915889, 803028889, 805131043,
  807222336, 809302758, 811372294, 813430932, 815478660, 817515466, 819541337, 821556262, 823560228, 825553224,
  827535238, 829506259, 831466275, 833415276, 835353250, 837280185, 839196072, 841100900, 842994658, 844877335,
  846748922, 848609408, 850458783, 852297037, 854124161, 855940145, 857744979, 859538654, 861321161, 863092491,
  864852634, 866601582, 868339327, 870065859, 871781170, 873485252, 875178097, 876859696, 878530042, 880189127,
  881836943, 883473483, 885098739, 886712704, 888315372, 889906734, 891486784, 893055516, 894612923, 896158998,
  897693735, 899217127, 900729170, 902229856, 903719179, 905197136, 906663718, 908118923, 909562743, 910995173,
  912416210, 913825847, 915224080, 916610905, 917986317, 919350311, 920702883, 922044029, 923373746, 924692028,
  925998874, 927294277, 928578237, 929850748, 931111808, 932361413, 933599562, 934826250, 936041475, 937245235,
  938437526, 939618348, 940787697, 941945571, 943091969, 944226889, 945350328, 946462286, 947562761, 948651751,
  949729256, 950795275, 951849806, 952892848, 953924402, 954944466, 955953040, 956950124, 957935717, 958909821,
  959872433, 960823556, 961763189, 962691333, 963607988, 964513155, 965406835, 966289029, 967159738, 968018963,
  968866706, 969702968, 970527751, 971341056, 972142885, 972933241, 973712125, 974479540, 975235489, 975979972,
  976712994, 977434557, 978144664, 978843317, 979530520, 980206277, 980870590, 981523463, 982164900, 982794905,
  983413480, 984020631, 984616362, 985200676, 985773578, 986335072, 986885164, 987423857, 987951157, 988467069,
  988971598, 989464748, 989946526, 990416936, 990875985, 991323678, 991760021, 992185020, 992598680, 993001008,
  993392011, 993771695, 994140066, 994497130, 994842896, 995177369, 995500557, 995812466, 996113105, 996402479,
  996680598, 996947468, 997203096, 997447492, 997680663, 997902616, 998113361, 998312905, 998501256, 998678424,
  998844416, 998999242, 999142911, 999275430, 999396810, 999507060, 999606188, 999694205, 999771119, 999836940,
  999891679, 999935344, 999967946, 999989494, 1000000000, 999999473, 999987923, 999965361, 999931798, 999887244,
  999831710, 999765207, 999687745, 999599337, 999499993, 999389724, 999268542, 999136458, 998993484, 998839632,
  998674914, 998499341, 998312926, 998115681, 997907617, 997688749, 997459087, 997218645, 996967436, 996705472,
  996432766, 996149331, 995855181, 995550329, 995234788, 994908572, 994571695, 994224169, 993866010, 993497231,
  993117845, 992727869, 992327314, 991916197, 991494532, 991062332, 990619614, 990166392, 989702680, 989228494,
  988743850, 988248761, 987743245, 987227316, 986700990, 986164282, 985617209, 985059786, 984492030, 983913956,
  983325581, 982726922, 982117994, 981498814, 980869399, 980229765, 979579930, 978919911, 978249724, 977569386,
  976878915, 976178329, 975467644, 974746879, 974016050, 973275176, 972524274, 971763362, 970992459, 970211582,
  969420750, 968619980, 967809292, 966988703, 966158233, 965317900, 964467722, 963607718, 962737908, 961858309,
  960968942, 960069826, 959160979, 958242421, 957314171, 956376249, 955428674, 954471466, 953504644, 952528229,
  951542240, 950546697, 949541619, 948527028, 947502943, 946469385, 945426372, 944373927, 943312069, 942240819,
  941160198, 940070225, 938970921, 937862308, 936744406, 935617236, 934480819, 933335176, 932180327, 931016294,
  929843098, 928660760, 927469302, 926268745, 925059109, 923840418, 922612691, 921375950, 920130218, 918875515,
  917611864, 916339285, 915057802, 913767435, 912468206, 911160138, 909843252, 908517571, 907183115, 905839908,
  904487972, 903127329, 901758002, 900380014, 898993388, 897598148, 896194316, 894781916, 893360972, 891931507,
  890493546, 889047113, 887592231, 886128925, 884657220, 883177140, 881688710, 880191955, 878686899, 877173568,
  875651986, 874122180, 872584174, 871037994, 869483665, 867921213, 866350664, 864772043, 863185377, 861590691,
  859988012, 858377365, 856758776, 855132273, 853497881, 851855626, 850205536, 848547636, 846881954, 845208515,
  843527346, 841838475, 840141928, 838437731, 836725912, 835006497, 833279514, 831544989, 829802949, 828053421,
  826296433, 824532012, 822760183, 820980976, 819194416, 817400532, 815599349, 813790896, 811975199, 810152286,
  808322185, 806484921, 804640523, 802789018, 800930432, 799064794, 797192131, 795312469, 793425836, 791532260,
  789631767, 787724385, 785810140, 783889061, 781961174, 780026507, 778085086, 776136939, 774182094, 772220576,
  770252413, 768277633, 766296262, 764308327, 762313856, 760312875, 758305411, 756291491, 754271143, 752244392,
  750211266, 748171791, 746125994, 744073903, 742015543, 739950941, 737880124, 735803118, 733719951, 731630647,
  729535235, 727433740, 725326188, 723212606, 721093021, 718967457, 716835942, 714698502, 712555162, 710405949,
  708250889, 706090007, 703923329, 701750882, 699572690, 697388781, 695199178, 693003908, 690802997, 688596469,
  686384351, 684166667, 681943444, 679714705, 677480476, 675240783, 672995651, 670745103, 668489183, 666227932,
  663961389, 661689597, 659412595, 657130424, 654843124, 652550733, 650253291, 647950836, 645643408, 643331045,
  641013785, 638691664, 636364721, 634032993, 631696517, 629355328, 627009464, 624658961, 622303853, 619944176,
  617579966, 615211258, 612838085, 610460483, 608078486, 605692126, 603301438, 600906456, 598507211, 596103738,
  593696067, 591284233, 588868266, 586448199, 584024063, 581595889, 579163709, 576727553, 574287452, 571843436,
  569395535, 566943779, 564488199, 562028822, 559565679, 557098799, 554628209, 552153940, 549676018, 547194473,
  544709331, 542220621, 539728370, 537232606, 534733355, 532230644, 529724500, 527214949, 524702017, 522185731,
  519666116, 517143198, 514617002, 512087554, 509554878, 507019000, 504479943, 501937733, 499392393, 496843948,
  494292422, 491737838, 489180219, 486619590, 484055974, 481489392, 478919869, 476347426, 473772087, 471193873,
  468612807, 466028910, 463442205, 460852712, 458260454, 455665451, 453067725, 450467297, 447864187, 445258417,
  442650006, 440038975, 437425343, 434809132, 432190361, 429569049, 426945217, 424318883, 421690067, 419058787,
  416425063, 413788914, 411150358, 408509414, 405866100, 403220435, 400572436, 397922121, 395269508, 392614616,
  389957460, 387298060, 384636432, 381972593, 379306560, 376638350, 373967980, 371295467, 368620827, 365944076,
  363265230, 360584306, 357901320, 355216288, 352529224, 349840146, 347149068, 344457990, 341766912, 339075834,
  336384756, 333693678, 331002600, 328311522, 325620444, 322929366, 320238288, 317547210, 314856132, 312165054,
  309473976, 306782898, 304091820, 301400742, 298709664, 296018586, 293327508, 290636430, 287945352, 285254274,
  282563196, 279872118, 277181040, 274489962, 271798884, 269107806, 266416728, 263725650, 261034572, 258343494,
  255652416, 252961338, 250270260, 247579182, 244888104, 242197026, 239505948, 236814870, 234123792, 231432714,
  228741636, 226050558, 223359480, 220668402, 217977324, 215286246, 212595168, 209904090, 207213012, 204521934,
  201830856, 199139778, 196448700, 193757622, 191066544, 188375466, 185684388, 182993310, 180302232, 177611154,
  174920076, 172228998, 169537920, 166846842, 164155764, 161464686, 158773608, 156082530, 153391452, 150700374,
  148009296, 145318218, 142627140, 139936062, 137244984, 134553906, 131862828, 129171750, 126480672, 123789594,
  121098516, 118407438, 115716360, 113025282, 110334204, 107643126, 104952048, 102260970, 99569892, 96878814,
  94187736, 91496658, 88805580, 86114502, 83423424, 80732346, 78041268, 75350190, 72659112, 69968034,
  67276956, 64585878, 61894800, 59203722, 56512644, 53821566, 51130488, 48439410, 45748332, 43057254,
  40366176, 37675098, 34984020, 32292942, 29601864, 26910786, 24219708, 21528630, 18837552, 16146474,
  13455395, 10764316, 8073237, 5382158, 2691079, 0]

private def u130 : List Nat :=
[0, 343801372, 686883238, 1029245599, 1370888455, 1711811806, 2052015652, 2391499993, 2730264829, 3068310160,
  3405635986, 3742242307, 4078129123, 4413296434, 4747744240, 5081472540, 5414481335, 5746770625, 6078340410, 6409190690,
  6739321465, 7068732734, 7397424498, 7725396757, 8052649511, 8379182759, 8704996502, 9030090740, 9354465473, 9678120700,
  10001056422, 10323272638, 10644769349, 10965546555, 11285604255, 11604942450, 11923561139, 12241460323, 12558640001, 12875100174,
  13190840841, 13505862003, 13820163659, 14133745810, 14446608455, 14758751595, 15070175229, 15380879358, 15690863981, 16000129099,
  16308674711, 16616500818, 16923607419, 17229994515, 17535662106, 17840610191, 18144838771, 18448347845, 18751137414, 19053207478,
  19354558036, 19655189089, 19955100637, 20254292680, 20552765217, 20850518249, 21147551776, 21443865798, 21739460315, 22034335327,
  22328490834, 22621926836, 22914643333, 23206640325, 23497917813, 23788475796, 24078314274, 24367433248, 24655832717, 24943512681,
  25230473141, 25516714096, 25802235547, 26087037493, 26371119935, 26654482873, 26937126306, 27219050235, 27500254660, 27780739581,
  28060504998, 28339550910, 28617877318, 28895484222, 29172371622, 29448539518, 29723987910, 29998716798, 30272726182, 30546016062,
  30818586438, 31090437310, 31361568677, 31631980540, 31901672899, 32170645754, 32438899105, 32706432952, 32973247294, 33239342132,
  33504717466, 33769373295, 34033309620, 34296526441, 34559023757, 34820801568, 35081859875, 35342198677, 35601817974, 35860717766,
  36118898053, 36376358835, 36633100112, 36889121884, 37144424151, 37399006912, 37652870168, 37906013918, 38158438163, 38410142902,
  38661128135, 38911393862, 39160940083, 39409766798, 39657874007, 39905261709, 40151929905, 40397878594, 40643107777, 40887617453,
  41131407622, 41374478284, 41616829439, 41858461087, 42099373228, 42339565862, 42579038989, 42817792608, 43055826720, 43293141325,
  43529736422, 43765612012, 44000768094, 44235204669, 44468921736, 44701919296, 44934197348, 45165755893, 45396594930, 45626714460,
  45856114482, 46084794997, 46312756005, 46539997505, 46766519498, 46992321984, 47217404963, 47441768436, 47665412402, 47888336862,
  48110541815, 48332027262, 48552793203, 48772839638, 48992166568, 49210773992, 49428661911, 49645830325, 49862279234, 50078008639,
  50293018539, 50507308935, 50720879828, 50933731217, 51145863103, 51357275486, 51567968366, 51777941744, 51987195620, 52195729994,
  52403544866, 52610640237, 52817016106, 53022672474, 53227609342, 53431826709, 53635324576, 53838102943, 54040161810, 54241501177,
  54442121045, 54642021413, 54841202282, 55039663652, 55237405522, 55434427893, 55630730765, 55826314138, 56021178012, 56215322387,
  56408747263, 56601452639, 56793438516, 56984704894, 57175251772, 57365079150, 57554187028, 57742575406, 57930244284, 58117193661,
  58303423537, 58488933912, 58673724785, 58857796156, 59041148025, 59223780391, 59405693254, 59586886613, 59767360468, 59947114818,
  60126149663, 60304465003, 60482060837, 60658937164, 60835093984, 61010531296, 61185249100, 61359247395, 61532526181, 61705085457,
  61876925223, 62048045478, 62218446222, 62388127454, 62557089173, 62725331379, 62892854071, 63059657249, 63225740912, 63391105060,
  63555749693, 63719674810, 63882880410, 64045366494, 64207133061, 64368180110, 64528507641, 64688115654, 64847004149, 65005173126,
  65162622584, 65319352523, 65475362944, 65630653846, 65785225229, 65939077093, 66092209438, 66244622265, 66396315574, 66547289365,
  66697543638, 66847078394, 66995893633, 67143989355, 67291365561, 67438022252, 67583959428, 67729177090, 67873675239, 68017453876,
  68160513001, 68302852615, 68444472720, 68585373316, 68725554405, 68865015987, 69003758064, 69141780637, 69279083707, 69415667276,
  69551531345, 69686675915, 69821100988, 69954806565, 70087792648, 70220059238, 70351606337, 70482433946, 70612542067, 70741930702,
  70870599852, 70998549518, 71125779702, 71252290406, 71378081631, 71503153378, 71627505649, 71751138445, 71874051767, 71996245616,
  72117719994, 72238474901, 72358510338, 72477826306, 72596422805, 72714299835, 72831457397, 72947895491, 73063614117, 73178613274,
  73292892962, 73406453180, 73519293928, 73631415205, 73742817009, 73853499339, 73963462194, 74072705572, 74181229472, 74289033892,
  74396118829, 74502484282, 74608130248, 74713056724, 74817263709, 74920751199, 75023519192, 75125567685, 75226896674, 75327506157,
  75427396131, 75526566593, 75625017539, 75722748967, 75819760872, 75916053252, 76011626104, 76106479424, 76200613208, 76294027454,
  76386722158, 76478697318, 76569952930, 76660488991, 76750305498, 76839402448, 76927779838, 77015437666, 77102375929, 77188594625,
  77274093751, 77358873305, 77442933286, 77526273691, 77608894519, 77690795769, 77771977439, 77852439528, 77932182036, 78011204962,
  78089508305, 78167092066, 78243956245, 78320100842, 78395525857, 78470231292, 78544217148, 78617483426, 78690030128, 78761857256,
  78832964812, 78903352799, 78973021219, 79041970076, 79110199373, 79177709114, 79244499303, 79310569944, 79375921041, 79440552599,
  79504464624, 79567657120, 79630130093, 79691883549, 79752917494, 79813231934, 79872826876, 79931702326, 79989858292, 80047294780,
  80104011798, 80160009353, 80215287453, 80269846105, 80323685317, 80376805097, 80429205454, 80480886395, 80531847928, 80582090061,
  80631612803, 80680416161, 80728500144, 80775864759, 80822510014, 80868435917, 80913642475, 80958129695, 81001897584, 81044946149,
  81087275396, 81128885330, 81169775957, 81209947282, 81249399310, 81288132044, 81326145487, 81363439642, 81400014510, 81435870092,
  81471006388, 81505423397, 81539121117, 81572099545, 81604358677, 81635898506, 81666719026, 81696820228, 81726202101, 81754864634,
  81782807813, 81810031622, 81836536046, 81862321067, 81887386666, 81911732824, 81935359520, 81958266734, 81980454444, 82001922628,
  82022671264, 82042700330, 82062009803, 82080599661, 82098469881, 82115620442, 82132051321, 82147762497, 82162753948, 82177025654,
  82190577595, 82203409752, 82215522106, 82226914640, 82237587336, 82247540178, 82256773152, 82265286243, 82273079438, 82280152726,
  82286506096, 82292139538, 82297053044, 82301246607, 82304720221, 82307473882, 82309507586, 82310821333, 82311415121, 82311288952,
  82310442829, 82308876755, 82306590736, 82303584779, 82299858893, 82295413088, 82290247376, 82284361770, 82277756284, 82270430935,
  82262385740, 82253620719, 82244135892, 82233931281, 82223006909, 82211362800, 82198998981, 82185915478, 82172112320, 82157589536,
  82142347157, 82126385214, 82109703740, 82092302769, 82074182335, 82055342473, 82035783220, 82015504612, 81994506687, 81972789482,
  81950353037, 81927197390, 81903322581, 81878728650, 81853415636, 81827383579, 81800632519, 81773162496, 81744973550, 81716065720,
  81686439044, 81656093562, 81625029311, 81593246328, 81560744649, 81527524310, 81493585345, 81458927786, 81423551665, 81387457012,
  81350643856, 81313112223, 81274862137, 81235893621, 81196206695, 81155801377, 81114677682, 81072835622, 81030275206, 80986996440,
  80942999327, 80898283866, 80852850052, 80806697876, 80759827324, 80712238379, 80663931018, 80614905214, 80565160933, 80514698136,
  80463516779, 80411616811, 80358998173, 80305660801, 80251604623, 80196829559, 80141335521, 80085122411, 80028190124, 79970538543,
  79912167542, 79853076984, 79793266719, 79732736587, 79671486413, 79609516008, 79546825168, 79483413673, 79419281285, 79354427783,
  79288852966, 79222556648, 79155538662, 79087798854, 79019337089, 78950153250, 78880247232, 78809618944, 78738268310, 78666195267,
  78593399768, 78519881777, 78445641271, 78370678241, 78294992689, 78218584629, 78141454085, 78063601094, 77985025702, 77905727966,
  77825707953, 77744965738, 77663501406, 77581315051, 77498406775, 77414776688, 77330424908, 77245351559, 77159556773, 77073040688,
  76985803449, 76897845206, 76809166116, 76719766339, 76629646041, 76538805392, 76447244566, 76354963742, 76261963100, 76168242831,
  76073803136, 75978644219, 75882766285, 75786169539, 75688854187, 75590820435, 75492068489, 75392598555, 75292410842, 75191505558,
  75089882908, 74987543097, 74884486325, 74780712790, 74676222686, 74571016205, 74465093535, 74358454858, 74251100352, 74143030191,
  74034244543, 73924743569, 73814527427, 73703596266, 73591950232, 73479589464, 73366514094, 73252724243, 73138220025, 73023001545,
  72907068897, 72790422167, 72673061429, 72554986746, 72436198169, 72316695738, 72196479481, 72075549412, 71953905532, 71831547829,
  71708476277, 71584690834, 71460191441, 71334978025, 71209050494, 71082408739, 70955052633, 70826982030, 70698196765, 70568696651,
  70438481481, 70307551026, 70175905034, 70043543230, 69910465314, 69776670961, 69642159818, 69506931505, 69370985614, 69234321708,
  69096939318, 68958837945, 68820017054, 68680476076, 68540214405, 68399231396, 68257526365, 68115098584, 67971947283, 67828071644,
  67683470803, 67538143842, 67392089790, 67245307619, 67097796239, 66949554497, 66800581170, 66650874963, 66500434501, 66349258324,
  66197344882, 66044692523, 65891299486, 65737163890, 65582283717, 65426656799, 65270280791, 65113153138, 64955275964, 64796651436,
  64637281602, 64477168348, 64316313607, 64154719276, 63992387933, 63829320796, 63665519692, 63500986410, 63335722702, 63169730283,
  63003010830, 62835565983, 62667397345, 62498506436, 62328894784, 62158563879, 61987515173, 61815750081, 61643269980, 61470076161,
  61296169924, 61121552533, 60946225211, 60770189144, 60593445429, 60415995174, 60237839448, 60058979281, 59879415664, 59699149546,
  59518181839, 59336513413, 59154145044, 58971077522, 58787311596, 58602847973, 58417687319, 58231830257, 58045278045, 57858032456,
  57670093854, 57481462676, 57292139197, 57102123650, 56911416340, 56720017408, 56527926949, 56335145743, 56141673786, 55947511026,
  55752657364, 55557112650, 55360876687, 55163949228, 54966330106, 54768018969, 54569015415, 54369318987, 54168929313, 53967845828,
  53766067909, 53563595021, 53360426427, 53156561773, 52952000347, 52746741226, 52540783425, 52334125894, 52126767519, 51918707279,
  51709943925, 51500476137, 51290302524, 51079421622, 50867832066, 50655532240, 50442520448, 50228794915, 50014354045, 49799196031,
  49583318578, 49366719719, 49149397298, 48931348892, 48712572295, 48493064854, 48272824210, 48051847450, 47830131846, 47607674469,
  47384472254, 47160522035, 46935820486, 46710364108, 46484149286, 46257172250, 46029429070, 45800915664, 45571627734, 45341560983,
  45110710721, 44879072050, 44646639851, 44413408770, 44179373200, 43944527272, 43708864826, 43472379400, 43235064203, 42996912177,
  42757915766, 42518066996, 42277357438, 42035778164, 41793319693, 41549971938, 41305724129, 41060564769, 40814481440, 40567460736,
  40319488106, 40070547653, 39820621891, 39569691379, 39317734273, 39064725662, 38810635850, 38556070389, 38301037203, 38045522911,
  37789508530, 37533002001, 37276000443, 37018594552, 36760610028, 36502127156, 36243142925, 35983654281, 35723658130, 35463151333,
  35202130709, 34940593031, 34678529124, 34415941576, 34152827019, 33889182035, 33625003157, 33360286866, 33095023399, 32829215329,
  32562858975, 32295950611, 32028486429, 31760456107, 31491862204, 31222700756, 30952967707, 30682658949, 30411770307, 30140297537,
  29868236324, 29595575353, 29322317097, 29048457018, 28773990497, 28498912835, 28223219249, 27946992646, 27670301405, 27392964186,
  27114990602, 26836360374, 26557068002, 26277123273, 25996505099, 25715207686, 25433320151, 25150741302, 24867464958, 24583484843,
  24298794520, 24013387433, 23727256904, 23440413231, 23152832252, 22864506845, 22575429693, 22285611352, 21995026142, 21703666272,
  21411542451, 21118627741, 20824971335, 20530526374, 20235264602, 19939177014, 19642254333, 19344487062, 19045886310, 18746421167,
  18446081352, 18144856323, 17842735201, 17539729296, 17235804595, 16930949242, 16625151048, 16318431755, 16010762212, 15702077037,
  15392416779, 15081754964, 14770054478, 14457341180, 14143554910, 13828731093, 13512795332, 13195768829, 12877622792, 12558336398,
  12237893738, 11916270538, 11593441320, 11269387188, 10944084507, 10617508777, 10289636274, 9960434688, 9629899981, 9297976823,
  8964633385, 8629836109, 8293549261, 7955734646, 7616352484, 7275359221, 6932709430, 6588353774, 6242250805, 5894328661,
  5544525542, 5192774420, 4839001774, 4483126914, 4125061414, 3764706713, 3401957251, 3036681933, 2668739795, 2297968733,
  1924179163, 1547148563, 1166605273, 782217514, 393564820, 0]

private def c169_out : List Nat :=
[0, 333689529, 666719385, 999089215, 1330798667, 1661847391, 1992235040, 2321961267, 2651025729, 2979428084,
  3307167993, 3634245118, 3960659123, 4286409675, 4611496442, 4935919094, 5259677304, 5582770746, 5905199096, 6226962032,
  6548059233, 6868490382, 7188255163, 7507353261, 7825784363, 8143548159, 8460644340, 8777072599, 9092832631, 9407924133,
  9722346802, 10036100339, 10349184446, 10661598827, 10973343187, 11284417234, 11594820676, 11904553224, 12213614591, 12522004490,
  12829722638, 13136768752, 13443142551, 13748843755, 14053872088, 14358227273, 14661909036, 14964917104, 15267251207, 15568911075,
  15869896440, 16170207036, 16469842598, 16768802863, 17067087569, 17364696457, 17661629268, 17957885745, 18253465632, 18548368676,
  18842594624, 19136143225, 19429014230, 19721207391, 20012722461, 20303559196, 20593717351, 20883196685, 21171996956, 21460117926,
  21747559356, 22034321010, 22320402653, 22605804051, 22890524972, 23174565185, 23457924460, 23740602569, 24022599285, 24303914382,
  24584547636, 24864498825, 25143767726, 25422354120, 25700257787, 25977478510, 26254016072, 26529870258, 26805040855, 27079527649,
  27353330430, 27626448987, 27898883112, 28170632596, 28441697234, 28712076820, 28981771151, 29250780023, 29519103235, 29786740587,
  30053691880, 30319956915, 30585535496, 30850427427, 31114632514, 31378150563, 31640981382, 31903124780, 32164580568, 32425348556,
  32685428557, 32944820384, 33203523852, 33461538776, 33718864974, 33975502263, 34231450462, 34486709391, 34741278871, 34995158724,
  35248348774, 35500848845, 35752658762, 36003778351, 36254207440, 36503945858, 36752993433, 37001349997, 37249015380, 37495989416,
  37742271937, 37987862779, 38232761776, 38476968765, 38720483584, 38963306071, 39205436065, 39446873407, 39687617938, 39927669500,
  40167027936, 40405693091, 40643664809, 40880942937, 41117527321, 41353417809, 41588614250, 41823116493, 42056924389, 42290037789,
  42522456545, 42754180511, 42985209540, 43215543487, 43445182208, 43674125560, 43902373400, 44129925586, 44356781977, 44582942433,
  44808406815, 45033174984, 45257246802, 45480622133, 45703300841, 45925282790, 46146567845, 46367155873, 46587046741, 46806240317,
  47024736470, 47242535068, 47459635982, 47676039083, 47891744242, 48106751332, 48321060225, 48534670796, 48747582919, 48959796469,
  49171311322, 49382127355, 49592244445, 49801662471, 50010381311, 50218400844, 50425720951, 50632341513, 50838262411, 51043483528,
  51248004746, 51451825949, 51654947022, 51857367849, 52059088316, 52260108309, 52460427715, 52660046422, 52858964318, 53057181292,
  53254697234, 53451512034, 53647625583, 53843037772, 54037748493, 54231757640, 54425065106, 54617670784, 54809574570, 55000776359,
  55191276047, 55381073530, 55570168706, 55758561473, 55946251729, 56133239373, 56319524305, 56505106425, 56689985634, 56874161834,
  57057634927, 57240404815, 57422471402, 57603834592, 57784494290, 57964450401, 58143702830, 58322251484, 58500096270, 58677237096,
  58853673869, 59029406498, 59204434893, 59378758964, 59552378620, 59725293773, 59897504335, 60069010218, 60239811335, 60409907598,
  60579298922, 60747985221, 60915966411, 61083242406, 61249813123, 61415678479, 61580838390, 61745292775, 61909041551, 62072084637,
  62234421953, 62396053418, 62556978953, 62717198479, 62876711916, 63035519187, 63193620214, 63351014920, 63507703228, 63663685062,
  63818960345, 63973529003, 64127390961, 64280546144, 64432994478, 64584735889, 64735770305, 64886097652, 65035717858, 65184630851,
  65332836559, 65480334911, 65627125836, 65773209263, 65918585122, 66063253343, 66207213856, 66350466592, 66493011482, 66634848457,
  66775977448, 66916398387, 67056111206, 67195115837, 67333412212, 67471000265, 67607879928, 67744051135, 67879513819, 68014267914,
  68148313355, 68281650075, 68414278010, 68546197094, 68677407262, 68807908450, 68937700594, 69066783630, 69195157494, 69322822122,
  69449777452, 69576023421, 69701559966, 69826387025, 69950504537, 70073912440, 70196610672, 70318599173, 70439877882, 70560446739,
  70680305685, 70799454660, 70917893605, 71035622461, 71152641169, 71268949672, 71384547913, 71499435834, 71613613378, 71727080490,
  71839837113, 71951883192, 72063218671, 72173843496, 72283757613, 72392960969, 72501453510, 72609235183, 72716305936, 72822665717,
  72928314475, 73033252159, 73137478718, 73240994102, 73343798262, 73445891149, 73547272715, 73647942912, 73747901692, 73847149008,
  73945684814, 74043509063, 74140621711, 74237022712, 74332712022, 74427689596, 74521955392, 74615509366, 74708351476, 74800481680,
  74891899936, 74982606204, 75072600442, 75161882611, 75250452671, 75338310583, 75425456308, 75511889808, 75597611045, 75682619981,
  75766916579, 75850500803, 75933372617, 76015531984, 76096978869, 76177713237, 76257735053, 76337044282, 76415640891, 76493524845,
  76570696110, 76647154653, 76722900441, 76797933440, 76872253618, 76945860942, 77018755379, 77090936896, 77162405462, 77233161043,
  77303203607, 77372533122, 77441149555, 77509052873, 77576243043, 77642720032, 77708483807, 77773534335, 77837871581, 77901495512,
  77964406092, 78026603287, 78088087060, 78148857376, 78208914197, 78268257486, 78326887204, 78384803312, 78442005769, 78498494534,
  78554269565, 78609330818, 78663678248, 78717311809, 78770231456, 78822437142, 78873928819, 78924706440, 78974769956, 79024119320,
  79072754482, 79120675395, 79167882009, 79214374277, 79260152149, 79305215578, 79349564516, 79393198916, 79436118730, 79478323912,
  79519814416, 79560590197, 79600651210, 79639997411, 79678628757, 79716545205, 79753746714, 79790233243, 79826004753, 79861061204,
  79895402559, 79929028781, 79961939835, 79994135686, 80025616301, 80056381647, 80086431693, 80115766410, 80144385769, 80172289742,
  80199478303, 80225951427, 80251709091, 80276751272, 80301077949, 80324689103, 80347584716, 80369764770, 80391229250, 80411978142,
  80432011433, 80451329111, 80469931166, 80487817588, 80504988370, 80521443505, 80537182988, 80552206814, 80566514981, 80580107486,
  80592984328, 80605145507, 80616591025, 80627320883, 80637335084, 80646633632, 80655216532, 80663083789, 80670235409, 80676671399,
  80682391766, 80687396519, 80691685666, 80695259216, 80698117179, 80700259564, 80701686381, 80702397640, 80702393352, 80701673527,
  80700238175, 80698087306, 80695220930, 80691639056, 80687341694, 80682328853, 80676600540, 80670156763, 80662997528, 80655122841,
  80646532707, 80637227129, 80627206110, 80616469651, 80605017751, 80592850407, 80579967616, 80566369372, 80552055667, 80537026491,
  80521281832, 80504821674, 80487646000, 80469754789, 80451148018, 80431825660, 80411787685, 80391034059, 80369564744, 80347379698,
  80324478876, 80300862226, 80276529694, 80251481218, 80225716733, 80199236167, 80172039442, 80144126475, 80115497174, 80086151442,
  80056089173, 80025310254, 79993814562, 79961601967, 79928672328, 79895025494, 79860661303, 79825579581, 79789780141, 79753262783,
  79716027319, 79678073577, 79639401396, 79600010629, 79559901140, 79519072806, 79477525520, 79435259181, 79392273702, 79348569005,
  79304145024, 79259001703, 79213138996, 79166556868, 79119255294, 79071234256, 79022493747, 78973033768, 78922854329, 78871955449,
  78820337153, 78767999475, 78714942457, 78661166147, 78606670600, 78551455878, 78495522050, 78438869190, 78381497378, 78323406700,
  78264597247, 78205069115, 78144822406, 78083857225, 78022173682, 77959771891, 77896651969, 77832814037, 77768258219, 77702984642,
  77636993440, 77570284756, 77502858736, 77434715525, 77365855271, 77296278122, 77225984227, 77154973734, 77083246791, 77010803551,
  76937644165, 76863768782, 76789177551, 76713870619, 76637848131, 76561110229, 76483657053, 76405488742, 76326605429, 76247007246,
  76166694320, 76085666775, 76003924731, 75921468303, 75838297602, 75754412736, 75669813807, 75584500913, 75498474144, 75411733583,
  75324279307, 75236111386, 75147229883, 75057634852, 74967326338, 74876304378, 74784569000, 74692120223, 74598958055, 74505082495,
  74410493531, 74315191140, 74219175287, 74122445925, 74025002995, 73926846423, 73827976123, 73728391994, 73628093921, 73527081773,
  73425355403, 73322914649, 73219759330, 73115889248, 73011304187, 72906003911, 72799988164, 72693256670, 72585809131, 72477645226,
  72368764610, 72259166917, 72148851753, 72037818698, 71926067305, 71813597097, 71700407568, 71586498178, 71471868356, 71356517495,
  71240444952, 71123650045, 71006132052, 70887890208, 70768923703, 70649231679, 70528813226, 70407667381, 70285793122, 70163189365,
  70039854960, 69915788683, 69790989233, 69665455220, 69539185162, 69412177468, 69284430428, 69155942195, 69026710758, 68896737699,
  68766024640, 68634573112, 68502384525, 68369460329, 68235801948, 68101411333, 67966289393, 67830437507, 67693857027, 67556549280,
  67418515566, 67279757159, 67140275307, 67000071231, 66859146091, 66717501055, 66575137265, 66432055834, 66288257850, 66143744374,
  65998516401, 65852574936, 65705920957, 65558555413, 65410479226, 65261693252, 65112198355, 64961995372, 64811085110, 64659468348,
  64507145836, 64354118293, 64200386408, 64045950801, 63890812101, 63734970908, 63578427790, 63421183284, 63263237896, 63104592619,
  62945248845, 62785206885, 62624467105, 62463029748, 62300895024, 62138063200, 61974534415, 61810308774, 61645386909, 61479768849,
  61313454586, 61146444075, 60978737234, 60810333942, 60641234039, 60471437427, 60300943867, 60129753077, 59957864734, 59785278581,
  59611994208, 59438011164, 59263329062, 59087947359, 58911865805, 58735083876, 58557600883, 58379416088, 58200528702, 58020937884,
  57840642866, 57659642699, 57477936380, 57295522850, 57112400991, 56928569759, 56744027915, 56558774156, 56372807117, 56186125567,
  55998728112, 55810612978, 55621778642, 55432223434, 55241945472, 55050943041, 54859214078, 54666756744, 54473568768, 54279648020,
  54084992211, 53889598943, 53693465737, 53496589987, 53298968950, 53100599788, 52901479541, 52701605119, 52500973312, 52299580737,
  52097424007, 51894499429, 51690803141, 51486331108, 51281079106, 51075042710, 50868217285, 50660597968, 50452179654, 50242956977,
  50032924357, 49822075823, 49610405073, 49397905445, 49184569882, 48970390891, 48755360500, 48539470202, 48322710915, 48105072835,
  47886545382, 47667117079, 47446775396, 47225506559, 47003295270, 46780124357, 46555974262, 46330821713, 46105279623, 45879407831,
  45653233583, 45426662457, 45199692651, 44972318077, 44744541159, 44516360038, 44287772833, 44058777645, 43829368165, 43599546845,
  43369311725, 43138660822, 42907592135, 42676099119, 42444175144, 42211827252, 41979062570, 41745860487, 41512214144, 41278140088,
  41043631428, 40808690702, 40573339601, 40337542349, 40101291802, 39864590452, 39627445726, 39389845419, 39151787101, 38913268304,
  38674286550, 38434839319, 38194929165, 37954553540, 37713704690, 37472379959, 37230581935, 36988307929, 36745565862, 36502342351,
  36258618410, 36014401977, 35769690169, 35524573678, 35278878201, 35032684022, 34785988125, 34538787455, 34291078913, 34042859358,
  33794125605, 33544874425, 33295096639, 33044794832, 32793965631, 32542605617, 32290711318, 32038279212, 31785299532, 31531774847,
  31277701472, 31023075678, 30767893653, 30512145070, 30255832485, 29998951930, 29741499344, 29483470615, 29224861564, 28965667942,
  28705885429, 28445502705, 28184522240, 27922939490, 27660749831, 27397948558, 27134530884, 26870579710, 26606163409, 26341100636,
  26075400999, 25809044212, 25542024769, 25274352451, 25006006164, 24736980108, 24467363393, 24197054820, 23926048201, 23654337253,
  23381915531, 23108776472, 22834913390, 22560336576, 22285021858, 22008962107, 21732149998, 21454596077, 21176274655, 20897177932,
  20617316606, 20336663730, 20055268487, 19773084006, 19490082022, 19206253517, 18921589202, 18636079569, 18349735715, 18062526716,
  17774442277, 17485471843, 17195604519, 16904851602, 16613179062, 16320575027, 16027027292, 15732557581, 15437136725, 15140699323,
  14843285903, 14544869972, 14245414393, 13944945003, 13643401617, 13340819635, 13037124636, 12732337792, 12426430284, 12119381257,
  11811174770, 11501786515, 11191190979, 10879369226, 10566297581, 10251951501, 9936307216, 9619332365, 9301022859, 8981323310,
  8660201829, 8337624790, 8013556389, 7687958352, 7360790815, 7032010130, 6701570769, 6369423280, 6035526092, 5699807200,
  5362204647, 5022651227, 4681073213, 4337389679, 3991511924, 3643341061, 3292771139, 2939670587, 2583897842, 2225290034,
  1863656555, 1498773451, 1130366914, 758101583, 381549830, 0]

private def c170_m0 : List Nat :=
[0, 291672301, 582740213, 873203676, 1163062631, 1452317018, 1740966779, 2029011854, 2316452185, 2603287713,
  2889518379, 3175144125, 3460164893, 3744580625, 4028391263, 4311596750, 4594197028, 4876192039, 5157581727, 5438366034,
  5718544903, 5998118278, 6277086102, 6555448319, 6833204873, 7110355708, 7386900768, 7662839997, 7938173340, 8212900741,
  8487022145, 8760537498, 9033446745, 9305749831, 9577446701, 9848537302, 10119021579, 10388899479, 10658170948, 10926835933,
  11194894380, 11462346236, 11729191448, 11995429964, 12261061731, 12526086697, 12790504810, 13054316018, 13317520269, 13580117512,
  13842107695, 14103490768, 14364266679, 14624435378, 14883996814, 15142950937, 15401297697, 15659037044, 15916168929, 16172693302,
  16428610114, 16683919315, 16938620857, 17192714692, 17446200771, 17699079045, 17951349467, 18203011989, 18454066564, 18704513144,
  18954351682, 19203582131, 19452204445, 19700218577, 19947624481, 20194422110, 20440611419, 20686192363, 20931164896, 21175528972,
  21419284547, 21662431576, 21904970015, 22146899819, 22388220944, 22628933346, 22869036981, 23108531806, 23347417778, 23585694854,
  23823362990, 24060422144, 24296872274, 24532713337, 24767945291, 25002568094, 25236581705, 25469986082, 25702781183, 25934966968,
  26166543395, 26397510424, 26627868014, 26857616125, 27086754717, 27315283749, 27543203182, 27770512976, 27997213091, 28223303487,
  28448784126, 28673654968, 28897915974, 29121567106, 29344608324, 29567039590, 29788860865, 30010072111, 30230673290, 30450664364,
  30670045294, 30888816043, 31106976572, 31324526845, 31541466823, 31757796469, 31973515746, 32188624616, 32403123042, 32617010988,
  32830288416, 33042955290, 33255011573, 33466457228, 33677292219, 33887516510, 34097130065, 34306132847, 34514524821, 34722305951,
  34929476201, 35136035536, 35341983921, 35547321320, 35752047699, 35956163022, 36159667255, 36362560363, 36564842312, 36766513068,
  36967572596, 37168020863, 37367857835, 37567083478, 37765697759, 37963700645, 38161092104, 38357872102, 38554040607, 38749597586,
  38944543007, 39138876839, 39332599049, 39525709607, 39718208481, 39910095640, 40101371053, 40292034690, 40482086520, 40671526513,
  40860354640, 41048570871, 41236175177, 41423167529, 41609547898, 41795316255, 41980472573, 42165016823, 42348948978, 42532269011,
  42714976894, 42897072601, 43078556105, 43259427380, 43439686401, 43619333141, 43798367576, 43976789680, 44154599429, 44331796799,
  44508381766, 44684354306, 44859714395, 45034462011, 45208597131, 45382119733, 45555029795, 45727327295, 45899012211, 46070084523,
  46240544210, 46410391252, 46579625629, 46748247321, 46916256309, 47083652574, 47250436097, 47416606860, 47582164845, 47747110035,
  47911442413, 48075161961, 48238268663, 48400762503, 48562643465, 48723911534, 48884566694, 49044608931, 49204038230, 49362854577,
  49521057958, 49678648360, 49835625769, 49991990173, 50147741559, 50302879915, 50457405229, 50611317489, 50764616684, 50917302802,
  51069375833, 51220835767, 51371682593, 51521916302, 51671536883, 51820544327, 51968938625, 52116719768, 52263887747, 52410442554,
  52556384181, 52701712619, 52846427860, 52990529897, 53134018722, 53276894327, 53419156705, 53560805849, 53701841752, 53842264407,
  53982073808, 54121269947, 54259852818, 54397822414, 54535178728, 54671921754, 54808051486, 54943567916, 55078471038, 55212760845,
  55346437330, 55479500487, 55611950308, 55743786786, 55875009914, 56005619684, 56135616089, 56264999120, 56393768769, 56521925028,
  56649467887, 56776397337, 56902713369, 57028415972, 57153505136, 57277980849, 57401843100, 57525091876, 57647727165, 57769748952,
  57891157224, 58011951965, 58132133160, 58251700793, 58370654848, 58488995308, 58606722156, 58723835376, 58840334949, 58956220859,
  59071493087, 59186151617, 59300196430, 59413627509, 59526444836, 59638648394, 59750238166, 59861214135, 59971576283, 60081324595,
  60190459054, 60298979644, 60406886349, 60514179154, 60620858045, 60726923007, 60832374026, 60937211090, 61041434185, 61145043299,
  61248038421, 61350419539, 61452186644, 61553339725, 61653878774, 61753803782, 61853114742, 61951811646, 62049894489, 62147363265,
  62244217970, 62340458600, 62436085152, 62531097624, 62625496014, 62719280322, 62812450549, 62905006695, 62996948763, 63088276756,
  63178990677, 63269090532, 63358576325, 63447448064, 63535705756, 63623349409, 63710379032, 63796794636, 63882596231, 63967783830,
  64052357445, 64136317090, 64219662780, 64302394530, 64384512357, 64466016277, 64546906309, 64627182472, 64706844786, 64785893272,
  64864327951, 64942148846, 65019355979, 65095949375, 65171929059, 65247295056, 65322047392, 65396186095, 65469711192, 65542622712,
  65614920685, 65686605140, 65757676108, 65828133620, 65897977709, 65967208407, 66035825747, 66103829764, 66171220491, 66237997964,
  66304162219, 66369713292, 66434651219, 66498976037, 66562687783, 66625786495, 66688272212, 66750144971, 66811404812, 66872051773,
  66932085893, 66991507211, 67050315767, 67108511600, 67166094750, 67223065256, 67279423157, 67335168493, 67390301303, 67444821626,
  67498729501, 67552024967, 67604708061, 67656778822, 67708237287, 67759083493, 67809317476, 67858939272, 67907948916, 67956346443,
  68004131887, 68051305280, 68097866655, 68143816043, 68189153473, 68233878975, 68277992576, 68321494304, 68364384183, 68406662237,
  68448328489, 68489382960, 68529825669, 68569656633, 68608875868, 68647483389, 68685479207, 68722863332, 68759635772, 68795796532,
  68831345615, 68866283022, 68900608750, 68934322795, 68967425149, 68999915802, 69031794740, 69063061946, 69093717399, 69123761076,
  69153192949, 69182012987, 69210221154, 69237817410, 69264801711, 69291174009, 69316934250, 69342082375, 69366618320, 69390542015,
  69413853385, 69436552349, 69458638818, 69480112697, 69500973884, 69521222269, 69540857733, 69559880149, 69578289381, 69596085301,
  69613267791, 69629836744, 69645792065, 69661133668, 69675861475, 69689975417, 69703475431, 69716361465, 69728633472, 69740291415,
  69751335263, 69761764992, 69771580586, 69780782036, 69789369340, 69797342503, 69804701535, 69811446453, 69817577281, 69823094048,
  69827996790, 69832285548, 69835960368, 69839021304, 69841468414, 69843301763, 69844521419, 69845127456, 69845119954, 69844498995,
  69843264667, 69841417062, 69838956277, 69835882411, 69832195569, 69827895859, 69822983392, 69817458283, 69811320651, 69804570618,
  69797208309, 69789233852, 69780647378, 69771449021, 69761638917, 69751217206, 69740184030, 69728539532, 69716283858, 69703417154,
  69689939570, 69675851257, 69661152366, 69645843052, 69629923470, 69613393775, 69596254125, 69578504678, 69560145592, 69541177027,
  69521599143, 69501412100, 69480616057, 69459211175, 69437197615, 69414575536, 69391345098, 69367506459, 69343059778, 69318005213,
  69292342921, 69266073057, 69239195775, 69211711229, 69183619570, 69154920948, 69125615512, 69095703407, 69065184778, 69034059769,
  69002328529, 68969991203, 68937047933, 68903498859, 68869344115, 68834583833, 68799218142, 68763247165, 68726671026, 68689489844,
  68651703732, 68613312800, 68574317152, 68534716887, 68494512099, 68453702877, 68412289305, 68370271460, 68327649413, 68284423231,
  68240592973, 68196158692, 68151120434, 68105478239, 68059232142, 68012382170, 67964928342, 67916870671, 67868209161, 67818943806,
  67769074595, 67718601505, 67667524506, 67615843559, 67563558613, 67510669610, 67457176480, 67403079144, 67348377511, 67293071482,
  67237160945, 67180645775, 67123525838, 67065800986, 67007471057, 66948535879, 66888995264, 66828849012, 66768096907, 66706738720,
  66644774205, 66582203103, 66519025137, 66455240013, 66390847422, 66325847035, 66260238505, 66194021467, 66127195536, 66059760306,
  65991715351, 65923060223, 65853794451, 65783917541, 65713428974, 65642328205, 65570614662, 65498287746, 65425346828, 65351791249,
  65277620319, 65202833313, 65127429471, 65051407997, 64974768054, 64897508765, 64819629207, 64741128411, 64662005358, 64582258975,
  64501888129, 64420891626, 64339268202, 64257016518, 64174135148, 64090622574, 64006477167, 63921697168, 63836284028, 63750239181,
  63663564402, 63576261618, 63488332189, 63399777456, 63310598716, 63220797272, 63130374410, 63039331397, 62947669481, 62855389865,
  62762493761, 62668982360, 62574856837, 62480118346, 62384767997, 62288806853, 62192236015, 62095056617, 61997269665, 61898876121,
  61799877036, 61700273416, 61600066276, 61499256751, 61397845761, 61295834178, 61193222882, 61090012793, 60986204754, 60881799587,
  60776798097, 60671201068, 60565009265, 60458223463, 60350844419, 60242872839, 60134309409, 60025154826, 59915409768, 59805074954,
  59694151022, 59582638494, 59470537935, 59357849890, 59244575434, 59130714611, 59016267937, 58901235907, 58785618994, 58669417652,
  58552632312, 58435263385, 58317311261, 58198776272, 58079658764, 57959959062, 57839677467, 57718814260, 57597369699, 57475343982,
  57352737322, 57229549908, 57105781907, 56981433463, 56856504657, 56730995586, 56604906321, 56478236911, 56350987379, 56223157725,
  56094747921, 55965757917, 55836187595, 55706036852, 55575305560, 55443993564, 55312100681, 55179626703, 55046571910, 54912936983,
  54778721531, 54643925223, 54508547610, 54372588213, 54236046615, 54098922275, 53961214623, 53822923615, 53684048614, 53544588948,
  53404543913, 53263912772, 53122694753, 52980889049, 52838494919, 52695511483, 52551937826, 52407772993, 52263016099, 52117666111,
  51971721958, 51825182637, 51678046993, 51530314167, 51381983029, 51233052289, 51083520613, 50933386620, 50782648880, 50631306037,
  50479356561, 50326798872, 50173631335, 50019852262, 49865460040, 49710452867, 49554828881, 49398586159, 49241722917, 49084237211,
  48926126722, 48767389384, 48608022988, 48448025118, 48287393525, 48126125619, 47964219034, 47801670980, 47638478807, 47474639712,
  47310150786, 47145009043, 46979211371, 46812754527, 46645635176, 46477849862, 46309395006, 46140266910, 45970461708, 45799975531,
  45628804208, 45456943406, 45284388618, 45111135154, 44937178125, 44762512438, 44587132773, 44411033572, 44234209020, 44056653091,
  43878359372, 43699321123, 43519531247, 43338982256, 43157666230, 42975574774, 42792698961, 42609029292, 42424555551, 42239266749,
  42053151004, 41866195382, 41678385708, 41489706279, 41300139513, 41109665416, 40918259924, 40726466631, 40534283797, 40341771261,
  40148956269, 39955744400, 39762133851, 39568118533, 39373700871, 39178879006, 38983651058, 38788015126, 38591964903, 38395502840,
  38198626976, 38001335330, 37803625900, 37605492140, 37406927421, 37207938785, 37008533359, 36808690532, 36608403445, 36407688645,
  36206539241, 36004957772, 35802965928, 35600527932, 35397636641, 35194294547, 34990509077, 34786268026, 34581568965, 34376409424,
  34170786926, 33964698951, 33758148054, 33551131685, 33343642091, 33135676616, 32927237848, 32718323099, 32508940288, 32299076034,
  32088711349, 31877854173, 31666501621, 31454744387, 31242408167, 31029573244, 30816236603, 30602395189, 30388045903, 30173185604,
  29957811107, 29741919183, 29525500654, 29308558103, 29091088159, 28873087401, 28654552359, 28435479509, 28215859086, 27995693658,
  27774979540, 27553713003, 27331890234, 27109500908, 26886547580, 26663026281, 26438932952, 26214263480, 25989013685, 25763179319,
  25536756062, 25309732595, 25082111386, 24853887892, 24625057489, 24395615472, 24165557054, 23934965137, 23703908092, 23472204576,
  23239864195, 23006866664, 22773206478, 22538893417, 22303906387, 22068239588, 21831982130, 21595032813, 21357385450, 21119033758,
  20879971292, 20640191489, 20399687664, 20158470106, 19916514645, 19673814151, 19430361299, 19186166634, 18941204468, 18695467001,
  18448964932, 18201671313, 17953635326, 17704810102, 17455167374, 17204698126, 16953393068, 16701242691, 16448258093, 16194408350,
  15939683167, 15684071989, 15427563922, 15170170262, 14911856979, 14652612201, 14392423722, 14131313267, 13869251668, 13606173522,
  13342119359, 13077062684, 12810966361, 12543856227, 12275672098, 12006449373, 11736113630, 11464686043, 11192137791, 10918448021,
  10643600791, 10367571793, 10090335513, 9811873017, 9532160629, 9251173806, 8968888777, 8685273183, 8400322934, 8113982642,
  7826220417, 7537002635, 7246293490, 6954054710, 6660246430, 6364825002, 6067744897, 5768956665, 5468418733, 5166059097,
  4861815801, 4555621637, 4247402879, 3937078601, 3624560102, 3309748496, 2992537831, 2672796535, 2350383047, 2025134496,
  1696860273, 1365336426, 1030289145, 691383070, 348190573, 0]

private def c170_out : List Nat :=
[0, 288780516, 576960261, 864539203, 1151517311, 1437894552, 1723670895, 2008846309, 2293420762, 2577394223,
  2860766660, 3143538043, 3425708340, 3707277520, 3988245552, 4268612405, 4548378048, 4827542451, 5106105583, 5384067413,
  5661427911, 5938187047, 6214344790, 6489901110, 6764855977, 7039209361, 7312961233, 7586111562, 7858660319, 8130607474,
  8401952998, 8672696861, 8942839034, 9212379488, 9481318193, 9749655121, 10017390243, 10284523530, 10551054953, 10816984484,
  11082312095, 11347037757, 11611161441, 11874683120, 12137602766, 12399920351, 12661635847, 12922749226, 13183260461, 13443169525,
  13702476390, 13961181029, 14219283415, 14476783520, 14733681319, 14989976784, 15245669889, 15500760607, 15755248912, 16009134778,
  16262418179, 16515099088, 16767177480, 17018653330, 17269526611, 17519797298, 17769465366, 18018530790, 18266993544, 18514853604,
  18762110945, 19008765542, 19254817370, 19500266405, 19745112623, 19989356000, 20232996511, 20476034133, 20718468842, 20960300614,
  21201529425, 21442155252, 21682178072, 21921597862, 22160414598, 22398628258, 22636238818, 22873246257, 23109650551, 23345451678,
  23580649616, 23815244342, 24049235834, 24282624070, 24515409029, 24747590688, 24979169026, 25210144021, 25440515652, 25670283897,
  25899448735, 26128010145, 26355968105, 26583322595, 26810073593, 27036221079, 27261765032, 27486705431, 27711042255, 27934775484,
  28157905097, 28380431073, 28602353392, 28823672034, 29044386978, 29264498204, 29484005692, 29702909421, 29921209371, 30138905521,
  30355997852, 30572486343, 30788370974, 31003651725, 31218328576, 31432401506, 31645870496, 31858735525, 32070996574, 32282653622,
  32493706649, 32704155636, 32914000562, 33123241408, 33331878154, 33539910780, 33747339266, 33954163592, 34160383739, 34365999686,
  34571011415, 34775418905, 34979222137, 35182421092, 35385015750, 35587006092, 35788392098, 35989173749, 36189351026, 36388923910,
  36587892382, 36786256423, 36984016014, 37181171136, 37377721770, 37573667898, 37769009502, 37963746563, 38157879063, 38351406983,
  38544330306, 38736649014, 38928363088, 39119472512, 39309977267, 39499877336, 39689172702, 39877863348, 40065949257, 40253430412,
  40440306796, 40626578393, 40812245187, 40997307161, 41181764299, 41365616586, 41548864005, 41731506542, 41913544181, 42094976907,
  42275804705, 42456027560, 42635645458, 42814658385, 42993066326, 43170869268, 43348067197, 43524660100, 43700647963, 43876030773,
  44050808518, 44224981185, 44398548761, 44571511235, 44743868595, 44915620829, 45086767925, 45257309873, 45427246661, 45596578279,
  45765304717, 45933425964, 46100942011, 46267852847, 46434158464, 46599858852, 46764954002, 46929443905, 47093328553, 47256607938,
  47419282052, 47581350887, 47742814436, 47903672692, 48063925647, 48223573295, 48382615629, 48541052644, 48698884333, 48856110690,
  49012731710, 49168747387, 49324157717, 49478962695, 49633162316, 49786756575, 49939745468, 50092128992, 50243907142, 50395079915,
  50545647308, 50695609317, 50844965939, 50993717171, 51141863011, 51289403455, 51436338502, 51582668149, 51728392394, 51873511235,
  52018024670, 52161932697, 52305235315, 52447932522, 52590024316, 52731510696, 52872391660, 53012667207, 53152337336, 53291402045,
  53429861333, 53567715198, 53704963639, 53841606655, 53977644244, 54113076404, 54247903134, 54382124431, 54515740294, 54648750721,
  54781155710, 54912955258, 55044149362, 55174738019, 55304721226, 55434098980, 55562871277, 55691038113, 55818599483, 55945555383,
  56071905807, 56197650749, 56322790203, 56447324162, 56571252619, 56694575566, 56817292994, 56939404894, 57060911256, 57181812069,
  57302107322, 57421797002, 57540881096, 57659359591, 57777232473, 57894499728, 58011161341, 58127217297, 58242667581, 58357512177,
  58471751069, 58585384242, 58698411679, 58810833365, 58922649283, 59033859418, 59144463753, 59254462273, 59363854962, 59472641805,
  59580822786, 59688397890, 59795367102, 59901730407, 60007487792, 60112639242, 60217184744, 60321124285, 60424457853, 60527185435,
  60629307020, 60730822597, 60831732155, 60932035685, 61031733176, 61130824621, 61229310011, 61327189338, 61424462595, 61521129777,
  61617190878, 61712645893, 61807494817, 61901737648, 61995374383, 62088405020, 62180829558, 62272647996, 62363860335, 62454466576,
  62544466721, 62633860773, 62722648736, 62810830614, 62898406412, 62985376136, 63071739793, 63157497390, 63242648936, 63327194441,
  63411133914, 63494467366, 63577194809, 63659316256, 63740831719, 63821741213, 63902044753, 63981742354, 64060834032, 64139319805,
  64217199691, 64294473708, 64371141876, 64447204215, 64522660745, 64597511488, 64671756467, 64745395704, 64818429223, 64890857048,
  64962679203, 65033895714, 65104506607, 65174511909, 65243911647, 65312705849, 65380894543, 65448477758, 65515455523, 65581827868,
  65647594824, 65712756421, 65777312690, 65841263663, 65904609371, 65967349846, 66029485121, 66091015228, 66151940200, 66212260069,
  66271974869, 66331084632, 66389589392, 66447489182, 66504784035, 66561473984, 66617559061, 66673039300, 66727914733, 66782185392,
  66835851309, 66888912516, 66941369044, 66993220924, 67044468186, 67095110860, 67145148975, 67194582559, 67243411641, 67291636247,
  67339256404, 67386272136, 67432683469, 67478490425, 67523693027, 67568291296, 67612285252, 67655674913, 67698460297, 67740641419,
  67782218294, 67823190934, 67863559350, 67903323552, 67942483546, 67981039339, 68018990933, 68056338330, 68093081528, 68129220525,
  68164755314, 68199685888, 68234012235, 68267734341, 68300852190, 68333365762, 68365275034, 68396579980, 68427280571, 68457376773,
  68486868549, 68515755858, 68544038655, 68571716891, 68598790512, 68625259460, 68651123671, 68676383077, 68701037604, 68725087173,
  68748531698, 68771371087, 68793605243, 68815234060, 68836257426, 68856675220, 68876487314, 68895693571, 68914293843, 68932287993,
  68949675892, 68966457422, 68982632478, 68998200963, 69013162787, 69027517870, 69041266139, 69054407529, 69066941982, 69078869449,
  69090189888, 69100903263, 69111009546, 69120508717, 69129400760, 69137685668, 69145363439, 69152434078, 69158897596, 69164754010,
  69170003343, 69174645623, 69178680884, 69182109165, 69184930512, 69187144977, 69188752615, 69189753486, 69190147656, 69189935195,
  69189116177, 69187690681, 69185658788, 69183020586, 69179776164, 69175925617, 69171469042, 69166406540, 69160738215, 69154464175,
  69147584531, 69140099397, 69132008890, 69123313128, 69114012233, 69104106332, 69093595551, 69082480019, 69070759866, 69058435224,
  69045506228, 69031973014, 69017835719, 69003094482, 68987749442, 68971800741, 68955248521, 68938092924, 68920334094, 68901972175,
  68883007311, 68863439648, 68843269329, 68822496500, 68801121306, 68779143890, 68756564397, 68733382970, 68709599752, 68685214885,
  68660228510, 68634640767, 68608451795, 68581661731, 68554270711, 68526278868, 68497686335, 68468493243, 68438699719, 68408305893,
  68377311897, 68345717860, 68313523908, 68280730164, 68247336748, 68213343775, 68178751358, 68143559604, 68107768620, 68071378509,
  68034389369, 67996801293, 67958614369, 67919828680, 67880444304, 67840461314, 67799879777, 67758699754, 67716921300, 67674544465,
  67631569292, 67587995818, 67543824073, 67499054080, 67453685858, 67407719417, 67361154762, 67313991888, 67266230782, 67217871423,
  67168913783, 67119357823, 67069203497, 67018450749, 66967099512, 66915149711, 66862601261, 66809454066, 66755708019, 66701363004,
  66646418893, 66590875546, 66534732811, 66477990524, 66420648507, 66362706572, 66304164514, 66245022117, 66185279149, 66124935364,
  66063990502, 66002444285, 65940296421, 65877546600, 65814194496, 65750239765, 65685682043, 65620520949, 65554756082, 65488387019,
  65421413319, 65353834518, 65285650128, 65216859639, 65147462516, 65077458198, 65006846098, 64935625599, 64863796057, 64791356798,
  64718307114, 64644646265, 64570373476, 64495487933, 64419988785, 64343875138, 64267146054, 64189800548, 64111837584, 64033256074,
  63954054870, 63874232761, 63793788468, 63712720635, 63631027822, 63548708494, 63465761007, 63382183586, 63297977655, 63213144620,
  63127686230, 63041604385, 62954900417, 62867575641, 62779631328, 62691068755, 62601889181, 62512093847, 62421683976, 62330660745,
  62239025339, 62146778926, 62053922654, 61960457652, 61866385006, 61771705755, 61676420973, 61580531771, 61484039131, 61386943989,
  61289247374, 61190950267, 61092053659, 60992558663, 60892466174, 60791777040, 60690492119, 60588612307, 60486138425, 60383071272,
  60279411630, 60175160260, 60070317905, 59964885319, 59858863235, 59752252337, 59645053290, 59537266769, 59428893430, 59319933972,
  59210389011, 59100259046, 58989544622, 58878246263, 58766365024, 58653900927, 58540854468, 58427226120, 58313016338, 58198225554,
  58082854180, 57966902606, 57850371202, 57733260281, 57615570169, 57497301171, 57378453569, 57259027624, 57139023575, 57018441602,
  56897281898, 56775544633, 56653229956, 56530337991, 56406868802, 56282822466, 56158199037, 56032998545, 55907220996, 55780866370,
  55653934623, 55526425686, 55398339423, 55269675715, 55140434415, 55010615351, 54880218323, 54749243106, 54617689962, 54485559555,
  54352851478, 54219565383, 54085700804, 53951257246, 53816234274, 53680631332, 53544447834, 53407683719, 53270338334, 53132410991,
  52993900970, 52854807519, 52715129849, 52574867138, 52434018629, 52292583427, 52150560601, 52007949182, 51864748268, 51720956813,
  51576573729, 51431598000, 51286028455, 51139864220, 50993104151, 50845746944, 50697791249, 50549235671, 50400078766, 50250319164,
  50099955321, 49948985641, 49797408477, 49645222127, 49492424964, 49339015172, 49184990875, 49030350137, 48875091161, 48719211988,
  48562710287, 48405583979, 48247830840, 48089448442, 47930434523, 47770786481, 47610501936, 47449578085, 47288012266, 47125801663,
  46962943354, 46799434341, 46635271500, 46470451575, 46304971218, 46138826962, 45972015216, 45804532269, 45636374243, 45467537258,
  45298017131, 45127809516, 44956909895, 44785313566, 44613015630, 44440010981, 44266294288, 44091859982, 43916702236, 43740815013,
  43564191889, 43386826112, 43208710575, 43029837779, 42850199793, 42669788211, 42488594095, 42306607935, 42123819505, 41940217805,
  41755790943, 41570525974, 41384408712, 41197423445, 41009552581, 40820776114, 40631069971, 40440976027, 40250492542, 40059679355,
  39868563712, 39677051192, 39485139992, 39292824023, 39100105710, 38906983194, 38713454595, 38519518012, 38325167138, 38130404424,
  37935227909, 37739635612, 37543625531, 37347191120, 37150325750, 36953036463, 36755330386, 36557186908, 36358599170, 36159583719,
  35960133664, 35760251544, 35559959048, 35359220401, 35158028459, 34956385714, 34754299593, 34551757891, 34348758178, 34145297986,
  33941374837, 33736986211, 33532134663, 33326817643, 33121027398, 32914761272, 32708021853, 32500806452, 32293122990, 32084958085,
  31876292749, 31667134922, 31457481719, 31247423834, 31036786963, 30825651389, 30614014097, 30401872032, 30189222095, 29976061145,
  29762385997, 29548193422, 29333474241, 29118231039, 28902460444, 28686159035, 28469323342, 28251949841, 28034028766, 27815562687,
  27596547918, 27376980730, 27156857310, 26936167333, 26714913354, 26493091404, 26270697423, 26047727299, 25824176853, 25600041836,
  25375317928, 25149993810, 24924071950, 24697547805, 24470416751, 24242674083, 24014315014, 23785422445, 23556064749, 23326060582,
  23095419550, 22864121368, 22632160530, 22399546818, 22166259136, 21932291685, 21697733575, 21462483607, 21226535593, 20989883250,
  20752520133, 20514439679, 20275635203, 20036116994, 19795860882, 19554859736, 19313106232, 19070610916, 18827348099, 18583309981,
  18338507261, 18092912991, 17846576353, 17599450478, 17351507099, 17102737199, 16853131490, 16602680462, 16351395213, 16099244819,
  15846218985, 15592307156, 15337498438, 15081804127, 14825190193, 14567644764, 14309155634, 14049744528, 13789382277, 13528003480,
  13265648665, 13002291339, 12737894365, 12472483580, 12205998800, 11938475424, 11669839030, 11400110792, 11129261889, 10857271468,
  10584123586, 10309793936, 10034257005, 9757493857, 9479480817, 9200193343, 8919607663, 8637691417, 8354440516, 8069799573,
  7783736697, 7496218264, 7207208468, 6916669037, 6624560105, 6330838025, 6035457269, 5738368386, 5439529803, 5138869516,
  4836325569, 4531830754, 4225311345, 3916686416, 3605867266, 3292755008, 2977243692, 2659201745, 2338487605, 2014938403,
  1688363529, 1358539031, 1025191099, 687984373, 346491225, 0]

private def c171_out : List Nat :=
[0, 285601068, 570606363, 855015873, 1138829585, 1422047487, 1704669566, 1986695810, 2268126207, 2548960744,
  2829199409, 3108842189, 3387889072, 3666340046, 3944195099, 4221454219, 4498117393, 4774184610, 5049655857, 5324531122,
  5598810394, 5872493660, 6145580909, 6418072128, 6689967306, 6961266431, 7231969491, 7502076475, 7771587371, 8040502167,
  8308820852, 8576543414, 8843669842, 9110200124, 9376134249, 9641472206, 9906213983, 10170359569, 10433908953, 10696862124,
  10959219071, 11220979782, 11482144247, 11742712455, 12002684395, 12262060057, 12520839429, 12779022501, 13036609262, 13293599702,
  13549993810, 13805791576, 14060992990, 14315598041, 14569606719, 14823019014, 15075834915, 15328054413, 15579677498, 15830704159,
  16081134387, 16330968172, 16580205504, 16828846374, 17076890772, 17324338689, 17571190115, 17817445040, 18063103456, 18308165353,
  18552630721, 18796499552, 19039771837, 19282447566, 19524526731, 19766009322, 20006895331, 20247184749, 20486877568, 20725973778,
  20964473371, 21202376339, 21439682673, 21676392364, 21912505405, 22148021786, 22382941500, 22617264538, 22850990892, 23084120554,
  23316653516, 23548589770, 23779929308, 24010672121, 24240818202, 24470367543, 24699320136, 24927675973, 25155435046, 25382597347,
  25609162868, 25835131602, 26060503540, 26285278675, 26509456999, 26733038504, 26956023183, 27178411027, 27400202029, 27621396180,
  27841993473, 28061993899, 28281397451, 28500204121, 28718413900, 28936026780, 29153042754, 29369461812, 29585283947, 29800509151,
  30015137415, 30229168730, 30442603088, 30655440481, 30867680900, 31079324337, 31290370783, 31500820230, 31710672669, 31919928091,
  32128586487, 32336647849, 32544112168, 32750979435, 32957249641, 33162922778, 33367998836, 33572477807, 33776359682, 33979644452,
  34182332108, 34384422641, 34585916042, 34786812302, 34987111413, 35186813365, 35385918149, 35584425757, 35782336180, 35979649409,
  36176365435, 36372484250, 36568005844, 36762930209, 36957257337, 37150987218, 37344119845, 37536655208, 37728593300, 37919934112,
  38110677635, 38300823862, 38490372784, 38679324393, 38867678682, 39055435642, 39242595265, 39429157544, 39615122471, 39800490039,
  39985260240, 40169433067, 40353008513, 40535986571, 40718367234, 40900150495, 41081336347, 41261924783, 41441915798, 41621309385,
  41800105537, 41978304249, 42155905515, 42332909329, 42509315686, 42685124580, 42860336006, 43034949959, 43208966434, 43382385426,
  43555206930, 43727430942, 43899057458, 44070086474, 44240517985, 44410351988, 44579588480, 44748227457, 44916268915, 45083712852,
  45250559265, 45416808151, 45582459507, 45747513332, 45911969623, 46075828378, 46239089595, 46401753273, 46563819410, 46725288005,
  46886159057, 47046432565, 47206108528, 47365186945, 47523667817, 47681551143, 47838836922, 47995525155, 48151615843, 48307108985,
  48462004582, 48616302635, 48770003145, 48923106112, 49075611538, 49227519424, 49378829771, 49529542580, 49679657853, 49829175592,
  49978095799, 50126418475, 50274143622, 50421271243, 50567801339, 50713733912, 50859068965, 51003806500, 51147946519, 51291489024,
  51434434018, 51576781502, 51718531479, 51859683951, 52000238921, 52140196390, 52279556361, 52418318835, 52556483814, 52694051300,
  52831021295, 52967393800, 53103168816, 53238346345, 53372926388, 53506908945, 53640294017, 53773081604, 53905271706, 54036864323,
  54167859454, 54298257098, 54428057253, 54557259918, 54685865091, 54813872769, 54941282950, 55068095629, 55194310802, 55319928465,
  55444948612, 55569371237, 55693196333, 55816423893, 55939053909, 56061086371, 56182521270, 56303358595, 56423598335, 56543240477,
  56662285010, 56780731920, 56898581194, 57015832819, 57132486780, 57248543063, 57364001653, 57478862536, 57593125696, 57706791119,
  57819858789, 57932328691, 58044200810, 58155475130, 58266151637, 58376230315, 58485711149, 58594594125, 58702879228, 58810566444,
  58917655759, 59024147160, 59130040632, 59235336163, 59340033740, 59444133351, 59547634984, 59650538627, 59752844270, 59854551902,
  59955661513, 60056173093, 60156086634, 60255402127, 60354119565, 60452238941, 60549760248, 60646683480, 60743008632, 60838735699,
  60933864677, 61028395563, 61122328355, 61215663050, 61308399647, 61400538146, 61492078547, 61583020851, 61673365060, 61763111176,
  61852259202, 61940809142, 62028761001, 62116114784, 62202870497, 62289028147, 62374587742, 62459549289, 62543912798, 62627678279,
  62710845742, 62793415199, 62875386661, 62956760141, 63037535652, 63117713208, 63197292825, 63276274517, 63354658301, 63432444193,
  63509632211, 63586222372, 63662214696, 63737609201, 63812405908, 63886604836, 63960206007, 64033209443, 64105615165, 64177423196,
  64248633559, 64319246278, 64389261378, 64458678882, 64527498816, 64595721206, 64663346077, 64730373456, 64796803369, 64862635843,
  64927870905, 64992508583, 65056548905, 65119991898, 65182837591, 65245086012, 65306737189, 65367791150, 65428247923, 65488107537,
  65547370020, 65606035401, 65664103707, 65721574966, 65778449205, 65834726452, 65890406734, 65945490078, 65999976510, 66053866056,
  66107158741, 66159854590, 66211953628, 66263455877, 66314361361, 66364670102, 66414382121, 66463497438, 66512016073, 66559938044,
  66607263368, 66653992062, 66700124141, 66745659619, 66790598508, 66834940819, 66878686562, 66921835745, 66964388374, 67006344454,
  67047703988, 67088466976, 67128633418, 67168203311, 67207176649, 67245553425, 67283333629, 67320517249, 67357104270, 67393094674,
  67428488441, 67463285548, 67497485968, 67531089672, 67564096627, 67596506797, 67628320142, 67659536619, 67690156180, 67720178773,
  67749604343, 67778432829, 67806664167, 67834298286, 67861335111, 67887774563, 67913616555, 67938860995, 67963507786, 67987556823,
  68011007995, 68033861183, 68056116260, 68077773093, 68098831537, 68119291440, 68139152658, 68158415056, 68177078508, 68195142898,
  68212608122, 68229474084, 68245740697, 68261407880, 68276475560, 68290943672, 68304812159, 68318080970, 68330750062, 68342819398,
  68354288948, 68365158689, 68375428604, 68385098683, 68394168921, 68402639320, 68410509887, 68417780636, 68424451585, 68430522758,
  68435994184, 68440865898, 68445137941, 68448810359, 68451883201, 68454356523, 68456230383, 68457504845, 68458179977, 68458255850,
  68457732540, 68456610126, 68454888691, 68452568321, 68449649106, 68446131138, 68442014514, 68437299333, 68431985698, 68426073714,
  68419563488, 68412455130, 68404748752, 68396444471, 68387542404, 68378042670, 68367945389, 68357250683, 68345958676, 68334069494,
  68321583263, 68308500112, 68294820169, 68280543565, 68265670430, 68250200895, 68234135093, 68217473157, 68200215219, 68182361412,
  68163911869, 68144866722, 68125226105, 68104990149, 68084158986, 68062732748, 68040711564, 68018095564, 67994884877, 67971079629,
  67946679947, 67921685955, 67896097775, 67869915529, 67843139336, 67815769313, 67787805575, 67759248237, 67730097419, 67700353236,
  67670015801, 67639085224, 67607561609, 67575445060, 67542735674, 67509433546, 67475538769, 67441051432, 67405971619, 67370299409,
  67334034877, 67297178091, 67259729116, 67221688010, 67183054827, 67143829615, 67104012414, 67063603261, 67022602185, 66981009208,
  66938824348, 66896047613, 66852679009, 66808718532, 66764166173, 66719021913, 66673285726, 66626957578, 66580037426, 66532525219,
  66484420896, 66435724388, 66386435616, 66336554491, 66286080914, 66235014776, 66183355958, 66131104330, 66078259751, 66024822068,
  65970791117, 65916166721, 65860948690, 65805136822, 65748730901, 65691730699, 65634135971, 65575946460, 65517161893, 65457781981,
  65397806420, 65337234889, 65276067050, 65214302548, 65151941008, 65088982039, 65025425228, 64961270143, 64896516332, 64831163320,
  64765210611, 64698657684, 64631503995, 64563748974, 64495392025, 64426432523, 64356869815, 64286703218, 64215932018, 64144555467,
  64072572782, 63999983144, 63926785694, 63852979533, 63778563718, 63703537258, 63627899114, 63551648193, 63474783344, 63397303353,
  63319206940, 63240492747, 63161159334, 63081205167, 63000628605, 62919427875, 62837604369, 62755159462, 62672094509, 62588411209,
  62504111408, 62419196392, 62333667426, 62247525734, 62160772546, 62073409074, 61985436512, 61896856037, 61807668780, 61717875882,
  61627478465, 61536477632, 61444874469, 61352670017, 61259865272, 61166461265, 61072459063, 60977859607, 60882663792, 60786872603,
  60690486981, 60593507875, 60495936357, 60397773281, 60299019456, 60199675701, 60099742872, 59999221750, 59898113098, 59796417658,
  59694136154, 59591269291, 59487817786, 59383782335, 59279163586, 59173962167, 59068178717, 58961813857, 58854868250, 58747342476,
  58639237002, 58530552337, 58421288972, 58311447924, 58201029186, 58090033220, 57978460467, 57866311349, 57753586266, 57640285597,
  57526409702, 57411958919, 57296933530, 57181333831, 57065160097, 56948412580, 56831091511, 56713197099, 56594729495, 56475688863,
  56356075346, 56235889064, 56115130113, 55993798530, 55871894364, 55749417643, 55626368369, 55502746522, 55378552056, 55253784902,
  55128444964, 55002532082, 54876046112, 54748986882, 54621354196, 54493147830, 54364367535, 54235013547, 54105086501, 53974585968,
  53843511577, 53711862841, 53579639244, 53446840329, 53313465520, 53179514209, 53044986313, 52909881158, 52774198038, 52637936214,
  52501094913, 52363673329, 52225670622, 52087086016, 51947918599, 51808167422, 51667831499, 51526909912, 51385401597, 51243305452,
  51100620443, 50957345384, 50813479385, 50669021286, 50523969769, 50378323471, 50232080982, 50085240846, 49937801679, 49789761924,
  49641119975, 49491874171, 49342022800, 49191564223, 49040496614, 48888818086, 48736526694, 48583620630, 48430097926, 48275956244,
  48121193496, 47965807451, 47809795674, 47653155896, 47495885508, 47337982125, 47179442940, 47020265285, 46860446341, 46699983183,
  46538872809, 46377112093, 46214697778, 46051626515, 45887894837, 45723499154, 45558435756, 45392700767, 45226290310, 45059200205,
  44891426112, 44722963519, 44553807731, 44383953856, 44213396798, 44042131236, 43870151613, 43697452116, 43524026723, 43349869025,
  43174972289, 42999329429, 42822932968, 42645775000, 42467847147, 42289140501, 42109645587, 41929352215, 41748249428, 41566325380,
  41383567180, 41199960702, 41015490302, 40830138466, 40643885282, 40456706793, 40269142234, 40081189874, 39892847973, 39704176370,
  39515202311, 39325831375, 39136061759, 38945887374, 38755310645, 38564329713, 38372942698, 38181147699, 37988938409, 37796317279,
  37603282348, 37409831635, 37215963138, 37021670311, 36826946525, 36631798822, 36436234329, 36240232435, 36043786281, 35846912414,
  35649603943, 35451863407, 35253712496, 35055115433, 34856065075, 34656563914, 34456619377, 34256219259, 34055361131, 33854042523,
  33652260958, 33450013916, 33247303952, 33044128517, 32840479857, 32636355316, 32431757481, 32226683665, 32021141787, 31815118466,
  31608594714, 31401578471, 31194066852, 30986150551, 30777655264, 30568661274, 30359165567, 30149165086, 29938656733, 29727637368,
  29516103805, 29304052814, 29091475218, 28878373600, 28664744589, 28450584764, 28235890655, 28020658738, 27804879248, 27588554753,
  27371681568, 27154255964, 26936274128, 26717725735, 26498613340, 26278932974, 26058680578, 25837852039, 25616443177, 25394449744,
  25171867420, 24948684886, 24724904610, 24500522049, 24275532579, 24049931495, 23823714010, 23596963026, 23369746914, 23141884331,
  22913384883, 22684228286, 22454409033, 22223936905, 21992790808, 21760964942, 21528548417, 21295440033, 21061633604, 20827122845,
  20591901312, 20355962442, 20119299550, 19881922925, 19643808397, 19404948836, 19165336917, 18924983185, 18683861952, 18441965418,
  18199304282, 17955851596, 17711656542, 17466672251, 17220870456, 16974242141, 16726778016, 16478468572, 16229324907, 15979316097,
  15728431847, 15476661602, 15223994468, 14970441741, 14715969391, 14460565546, 14204218001, 13946948479, 13688727813, 13429490601,
  13169277371, 12908061629, 12645806239, 12382537038, 12118193842, 11852812050, 11586317240, 11318730586, 11050023267, 10780174430,
  10509168133, 10236980068, 9963584721, 9688963158, 9413091703, 9135945813, 8857501717, 8577727056, 8296617740, 8014118381,
  7730197089, 7444820240, 7157952028, 6869554181, 6579586834, 6288006339, 5994767168, 5699819869, 5403122870, 5104604167,
  4804201804, 4501848573, 4197470748, 3890987403, 3582309837, 3271339164, 2957969432, 2642069069, 2323496514, 2002088896,
  1677655607, 1349972693, 1018766345, 683701204, 344349640, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 955 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 825 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117719724 118632280 1000000 tailC_130_1024 825 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 749191061653 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    749191061653 * 912556 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 955, (runPrimalTours 955 130 1024 300 (gsInitList180 955)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 955) (b := 130) (epsP := 1024) (s_sub_b := 825) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117719724) (bp := 118632280) (p := 912556) (q := 1000000)
    (D := 1000000000) (A := 749191061653) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 955 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 786) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 955 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 785) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 955 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 785) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 955 170 44000 18 c169_out = c170_out := by
  have ha0 : runPrimalTours 955 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 955 170 44000 18 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 955 170 44000 t c169_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 955 170 44000 14 4 c169_out).trans
        ((congrArg (runPrimalTours 955 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 955 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 784) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 955 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 955 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 284283941 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 955 W14_D_FIN W14_EPS_172 (runCone 955 w14OuterCone c171_out) = 284283941 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 284283941 D24 (47807090 * 47807090) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 955 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 955 955 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 955 955 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 955, (gsSchedUQ24_180 955 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 955 w14OuterStages = (runPrimalTours 955 171 W14_EPS_172 8 (runPrimalTours 955 170 W14_EPS_172 18 (runPrimalTours 955 169 W14_EPS_172 1 (runPrimalTours 955 130 W14_EPS_PRE 300 (gsInitList180 955))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 955 w14OuterStages = (runPrimalTours 955 171 44000 8 (runPrimalTours 955 170 44000 18 (runPrimalTours 955 169 44000 1 (runPrimalTours 955 130 1024 300 (gsInitList180 955))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 955, (runPrimalTours 955 169 44000 1 (runPrimalTours 955 130 1024 300 (gsInitList180 955))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 955, (runPrimalTours 955 170 44000 18 (runPrimalTours 955 169 44000 1 (runPrimalTours 955 130 1024 300 (gsInitList180 955)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 955 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 955) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 955) (le_refl 955)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 955) (le_refl 955)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 284283941 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 955 W14_D_FIN W14_EPS_172
            (runCone 955 w14OuterCone (gsSchedUQ24_180 955 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 955 W14_D_FIN W14_EPS_172 (runCone 955 w14OuterCone c171_out) := hmono_n
      _ = 284283941 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((284283941 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((47807090 * 47807090 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
