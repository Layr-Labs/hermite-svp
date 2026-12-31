import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 550` Hermite Multiplier (`gamma = 1327122 / 10000 = 132.712200`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x3 -> 171x2 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `164019963` (`gamma_exact = 132.711263 <= 132.712200`).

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
def W14_GAMMA_NUM : Nat := 1327122
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1386712512, 2768373248, 4144982208, 5516539392, 6883044800, 8244498432, 9600900288, 10952250368, 12298548672,
  13639795200, 14975989952, 16307132928, 17633224128, 18954263552, 20270251200, 21581187072, 22887071168, 24187903488, 25483684032,
  26774412800, 28060089792, 29340715008, 30616288448, 31886810112, 33152280000, 34412698112, 35668064448, 36918379008, 38163641792,
  39403852800, 40639012032, 41869119488, 43094175168, 44314179072, 45529131200, 46739031552, 47943880128, 49143676928, 50338421952,
  51528115200, 52712756672, 53892346368, 55066884288, 56236370432, 57400804800, 58560187392, 59714518208, 60863797248, 62008024512,
  63147200000, 64281323712, 65410395648, 66534415808, 67653384192, 68767300800, 69876165632, 70979978688, 72078739968, 73172449472,
  74261107200, 75344713152, 76423267328, 77496769728, 78565220352, 79628619200, 80686966272, 81740261568, 82788505088, 83831696832,
  84869836800, 85902924992, 86930961408, 87953946048, 88971878912, 89984760000, 90992589312, 91995366848, 92993092608, 93985766592,
  94973388800, 95955959232, 96933477888, 97905944768, 98873359872, 99835723200, 100793034752, 101745294528, 102692502528, 103634658752,
  104571763200, 105503815872, 106430816768, 107352765888, 108269663232, 109181508800, 110088302592, 110990044608, 111886734848, 112778373312,
  113664960000, 114546494912, 115422978048, 116294409408, 117160788992, 118022116800, 118878392832, 119729617088, 120575789568, 121416910272,
  122252979200, 123083996352, 123909961728, 124730875328, 125546737152, 126357547200, 127163305472, 127964011968, 128759666688, 129550269632,
  130335820800, 131116320192, 131891767808, 132662163648, 133427507712, 134187800000, 134943040512, 135693229248, 136438366208, 137178451392,
  137913484800, 138643466432, 139368396288, 140088274368, 140803100672, 141512875200, 142217597952, 142917268928, 143611888128, 144301455552,
  144985971200, 145665435072, 146339847168, 147009207488, 147673516032, 148332772800, 148986977792, 149636131008, 150280232448, 150919282112,
  151553280000, 152182226112, 152806120448, 153424963008, 154038753792, 154647492800, 155251180032, 155849815488, 156443399168, 157031931072,
  157615411200, 158193839552, 158767216128, 159335540928, 159898813952, 160457035200, 161010204672, 161558322368, 162101388288, 162639402432,
  163172364800, 163700275392, 164223134208, 164740941248, 165253696512, 165761400000, 166264051712, 166761651648, 167254199808, 167741696192,
  168224140800, 168701533632, 169173874688, 169641163968, 170103401472, 170560587200, 171012721152, 171459803328, 171901833728, 172338812352,
  172770739200, 173197614272, 173619437568, 174036209088, 174447928832, 174854596800, 175256212992, 175652777408, 176044290048, 176430750912,
  176812160000, 177188517312, 177559822848, 177926076608, 178287278592, 178643428800, 178994527232, 179340573888, 179681568768, 180017511872,
  180348403200, 180674242752, 180995030528, 181310766528, 181621450752, 181927083200, 182227663872, 182523192768, 182813669888, 183099095232,
  183379468800, 183654790592, 183925060608, 184190278848, 184450445312, 184705560000, 184955622912, 185200634048, 185440593408, 185675500992,
  185905356800, 186130160832, 186349913088, 186564613568, 186774262272, 186978859200, 187178404352, 187372897728, 187562339328, 187746729152,
  187926067200, 188100353472, 188269587968, 188433770688, 188592901632, 188746980800, 188896008192, 189039983808, 189178907648, 189312779712,
  189441600000, 189565368512, 189684085248, 189797750208, 189906363392, 190009924800, 190108434432, 190201892288, 190290298368, 190373652672,
  190451955200, 190525205952, 190593404928, 190656552128, 190714647552, 190767691200, 190815683072, 190858623168, 190896511488, 190929348032,
  190957132800, 190979865792, 190997547008, 191010176448, 191017754112, 191020280000, 191017754112, 191010176448, 190997547008, 190979865792,
  190957132800, 190929348032, 190896511488, 190858623168, 190815683072, 190767691200, 190714647552, 190656552128, 190593404928, 190525205952,
  190451955200, 190373652672, 190290298368, 190201892288, 190108434432, 190009924800, 189906363392, 189797750208, 189684085248, 189565368512,
  189441600000, 189312779712, 189178907648, 189039983808, 188896008192, 188746980800, 188592901632, 188433770688, 188269587968, 188100353472,
  187926067200, 187746729152, 187562339328, 187372897728, 187178404352, 186978859200, 186774262272, 186564613568, 186349913088, 186130160832,
  185905356800, 185675500992, 185440593408, 185200634048, 184955622912, 184705560000, 184450445312, 184190278848, 183925060608, 183654790592,
  183379468800, 183099095232, 182813669888, 182523192768, 182227663872, 181927083200, 181621450752, 181310766528, 180995030528, 180674242752,
  180348403200, 180017511872, 179681568768, 179340573888, 178994527232, 178643428800, 178287278592, 177926076608, 177559822848, 177188517312,
  176812160000, 176430750912, 176044290048, 175652777408, 175256212992, 174854596800, 174447928832, 174036209088, 173619437568, 173197614272,
  172770739200, 172338812352, 171901833728, 171459803328, 171012721152, 170560587200, 170103401472, 169641163968, 169173874688, 168701533632,
  168224140800, 167741696192, 167254199808, 166761651648, 166264051712, 165761400000, 165253696512, 164740941248, 164223134208, 163700275392,
  163172364800, 162639402432, 162101388288, 161558322368, 161010204672, 160457035200, 159898813952, 159335540928, 158767216128, 158193839552,
  157615411200, 157031931072, 156443399168, 155849815488, 155251180032, 154647492800, 154038753792, 153424963008, 152806120448, 152182226112,
  151553280000, 150919282112, 150280232448, 149636131008, 148986977792, 148332772800, 147673516032, 147009207488, 146339847168, 145665435072,
  144985971200, 144301455552, 143611888128, 142917268928, 142217597952, 141512875200, 140803100672, 140088274368, 139368396288, 138643466432,
  137913484800, 137178451392, 136438366208, 135693229248, 134943040512, 134187800000, 133427507712, 132662163648, 131891767808, 131116320192,
  130335820800, 129550269632, 128759666688, 127964011968, 127163305472, 126357547200, 125546737152, 124730875328, 123909961728, 123083996352,
  122252979200, 121416910272, 120575789568, 119729617088, 118878392832, 118022116800, 117160788992, 116294409408, 115422978048, 114546494912,
  113664960000, 112778373312, 111886734848, 110990044608, 110088302592, 109181508800, 108269663232, 107352765888, 106430816768, 105503815872,
  104571763200, 103634658752, 102692502528, 101745294528, 100793034752, 99835723200, 98873359872, 97905944768, 96933477888, 95955959232,
  94973388800, 93985766592, 92993092608, 91995366848, 90992589312, 89984760000, 88971878912, 87953946048, 86930961408, 85902924992,
  84869836800, 83831696832, 82788505088, 81740261568, 80686966272, 79628619200, 78565220352, 77496769728, 76423267328, 75344713152,
  74261107200, 73172449472, 72078739968, 70979978688, 69876165632, 68767300800, 67653384192, 66534415808, 65410395648, 64281323712,
  63147200000, 62008024512, 60863797248, 59714518208, 58560187392, 57400804800, 56236370432, 55066884288, 53892346368, 52712756672,
  51528115200, 50338421952, 49143676928, 47943880128, 46739031552, 45529131200, 44314179072, 43094175168, 41869119488, 40639012032,
  39403852800, 38163641792, 36918379008, 35668064448, 34412698112, 33152280000, 31886810112, 30616288448, 29340715008, 28060089792,
  26774412800, 25483684032, 24187903488, 22887071168, 21581187072, 20270251200, 18954263552, 17633224128, 16307132928, 14975989952,
  13639795200, 12298548672, 10952250368, 9600900288, 8244498432, 6883044800, 5516539392, 4144982208, 2768373248, 1386712512,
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
[0, 198540002, 396360588, 593461767, 789843546, 985505934, 1180448938, 1374672567, 1568176828, 1760961729,
  1953027278, 2144373482, 2335000348, 2524907883, 2714096093, 2902564985, 3090314565, 3277344838, 3463655809, 3649247482,
  3834119861, 4018272950, 4201706750, 4384421264, 4566416492, 4747692434, 4928249089, 5108086455, 5287204529, 5465603306,
  5643282781, 5820242946, 5996483793, 6172005312, 6346807490, 6520890314, 6694253769, 6866897838, 7038822504, 7210027749,
  7380513552, 7550279894, 7719326753, 7887654109, 8055261939, 8222150221, 8388318933, 8553768052, 8718497556, 8882507422,
  9045797628, 9208368153, 9370218974, 9531350071, 9691761423, 9851453010, 10010424813, 10168676813, 10326208992, 10483021334,
  10639113822, 10794486441, 10949139178, 11103072019, 11256284952, 11408777967, 11560551054, 11711604205, 11861937413, 12011550673,
  12160443979, 12308617329, 12456070721, 12602804155, 12748817632, 12894111154, 13038684726, 13182538353, 13325672042, 13468085802,
  13609779643, 13750753576, 13891007615, 14030541775, 14169356072, 14307450523, 14444825147, 14581479965, 14717414999, 14852630272,
  14987125809, 15120901635, 15253957778, 15386294266, 15517911128, 15648808395, 15778986098, 15908444270, 16037182945, 16165202157,
  16292501941, 16419082333, 16544943370, 16670085090, 16794507531, 16918210731, 17041194730, 17163459567, 17285005281, 17405831913,
  17525939502, 17645328088, 17763997711, 17881948410, 17999180225, 18115693195, 18231487358, 18346562752, 18460919415, 18574557382,
  18687476688, 18799677368, 18911159455, 19021922980, 19131967973, 19241294463, 19349902475, 19457792035, 19564963165, 19671415885,
  19777150213, 19882166164, 19986463750, 20090042980, 20192903860, 20295046393, 20396470578, 20497176409, 20597163878, 20696432972,
  20794983673, 20892815958, 20989929799, 21086325163, 21182002012, 21276960301, 21371199978, 21464720986, 21557523260, 21649606728,
  21740971310, 21831616917, 21921543453, 22010750811, 22099238875, 22187007519, 22274056606, 22360385987, 22445995501, 22530884973,
  22615054214, 22698503020, 22781231171, 22863238428, 22944524572, 23025089400, 23104932728, 23184054387, 23262454225, 23340132105,
  23417087911, 23493321538, 23568832895, 23643621906, 23717688509, 23791032655, 23863654309, 23935553449, 24006730065, 24077184159,
  24146915744, 24215924846, 24284211500, 24351775754, 24418617664, 24484737296, 24550134727, 24614810041, 24678763332, 24741994702,
  24804504261, 24866292126, 24927358422, 24987703281, 25047326842, 25106229249, 25164410652, 25221871207, 25278611076, 25334630424,
  25389929421, 25444508241, 25498367062, 25551506066, 25603925442, 25655625393, 25706606122, 25756867833, 25806410732, 25855235025,
  25903340918, 25950728618, 25997398329, 26043350261, 26088584622, 26133101618, 26176901452, 26219984326, 26262350436, 26303999978,
  26344933143, 26385150118, 26424651086, 26463436225, 26501505709, 26538859706, 26575498378, 26611421882, 26646630367, 26681123979,
  26714902857, 26747967132, 26780316927, 26811952355, 26842873520, 26873080518, 26902573434, 26931352342, 26959417304, 26986768372,
  27013405587, 27039328976, 27064538553, 27089034318, 27112816260, 27135884354, 27158238556, 27179878809, 27200805039, 27221017153,
  27240515044, 27259298583, 27277367626, 27294722006, 27311361537, 27327286013, 27342495204, 27356988858, 27370766700, 27383828430,
  27396173722, 27407802224, 27418713557, 27428907312, 27438383051, 27447140307, 27455178579, 27462497334, 27469096002, 27474973977,
  27480130614, 27484565228, 27488277093, 27491265438, 27493529445, 27495068249, 27495880933, 27495966527, 27495324001, 27493952267,
  27491850171, 27489016490, 27485449928, 27481149111, 27476112580, 27470338783, 27463826069, 27456572678, 27448576727, 27439836200,
  27430348927, 27420112565, 27409124558, 27397387029, 27384902146, 27371671957, 27357698349, 27342983254, 27327528568, 27311336870,
  27294409379, 27276747920, 27258354283, 27239230221, 27219377447, 27198797640, 27177492439, 27155463447, 27132712184, 27109240177,
  27085048917, 27060139857, 27034514411, 27008173956, 26981119782, 26953353191, 26924875445, 26895687769, 26865791348, 26835187279,
  26803876670, 26771860590, 26739140069, 26705716097, 26671589625, 26636761563, 26601232782, 26565004059, 26528076183, 26490449902,
  26452125924, 26413104915, 26373387499, 26332974933, 26291868990, 26250070034, 26207578501, 26164394668, 26120518767, 26075951103,
  26030691817, 25984741004, 25938099444, 25890767133, 25842744019, 25794030002, 25744624934, 25694528617, 25643740803, 25592261326,
  25540089835, 25487225926, 25433669144, 25379419116, 25324475276, 25268837003, 25212503761, 25155474813, 25097749805, 25039328025,
  24980208550, 24920390395, 24859872510, 24798653781, 24736733187, 24674109479, 24610781336, 24546747368, 24482006112, 24416556202,
  24350396022, 24283523876, 24215937988, 24147636764, 24078618396, 24008880588, 23938421374, 23867238599, 23795329839, 23722692887,
  23649325092, 23575224094, 23500386980, 23424811021, 23348493290, 23271430720, 23193620147, 23115058243, 23035741511, 22955666335,
  22874828944, 22793225410, 22710851650, 22627703366, 22543776260, 22459065643, 22373566617, 22287274064, 22200182629, 22112286705,
  22023580423, 21934057623, 21843711843, 21752536292, 21660523912, 21567667147, 21473958022, 21379388110, 21283948482, 21187629657,
  21090421547, 20992313384, 20893293670, 20793349987, 20692468928, 20590635943, 20487835136, 20384049020, 20279258154, 20173440694,
  20066571729, 19958621562, 19850195747, 19741302206, 19631927560, 19522052825, 19411685942, 19300824030, 19189557785, 19077712906,
  18965369680, 18852525094, 18739176096, 18625319590, 18510952439, 18396071460, 18280673428, 18164749167, 18048301265, 17931326353,
  17813821015, 17695781783, 17577205138, 17458081317, 17338412893, 17218196185, 17097427467, 16976102930, 16854212253, 16731757995,
  16608736192, 16485142789, 16360973677, 16236224680, 16110891556, 15984969988, 15858448663, 15731330053, 15603609620, 15475282745,
  15346344728, 15216790788, 15086703831, 14956152235, 14824954662, 14693120724, 14560630142, 14427477415, 14293672331, 14159193802,
  14024036035, 13888288146, 13751848943, 13614712245, 13476871776, 13338321098, 13199053656, 13059062773, 12918358746, 12776917412,
  12634731650, 12491794144, 12348115449, 12203669884, 12058449660, 11912465485, 11765690421, 11618173661, 11469868346, 11320746220,
  11170798278, 11020015242, 10868387616, 10715926510, 10562601013, 10408400843, 10253315460, 10097333983, 9940467724, 9782682669,
  9623966961, 9464308412, 9303728764, 9142198867, 8979653338, 8816132725, 8651610556, 8486049716, 8319476064, 8151829440,
  7983145268, 7813349153, 7642462295, 7470455904, 7297309156, 7123006141, 6947522586, 6770833014, 6592918527, 6413755491,
  6233319407, 6051586550, 5868524609, 5684129548, 5498346036, 5311142244, 5122484614, 4932337412, 4740662443, 4547419927,
  4352566309, 4156056164, 3957840153, 3757876830, 3556094331, 3352430858, 3146819382, 2939186381, 2729451166, 2517525312,
  2303310257, 2086700441, 1867564769, 1645762276, 1421130860, 1193480935, 962589980, 728186335, 489938222, 247425174,
  0]

private def eVec130 : List Nat :=
[0, 8212279, 16400487, 24564411, 32703841, 40818569, 48908386, 56973087, 65012467, 73026323,
  81014453, 88976657, 96912736, 104822493, 112705732, 120562258, 128391879, 136194402, 143969639, 151717399,
  159437496, 167129745, 174793960, 182429960, 190037562, 197616588, 205166857, 212688195, 220180424, 227643371,
  235076864, 242480730, 249854802, 257198909, 264512885, 271796566, 279049787, 286272385, 293464201, 300625074,
  307754847, 314853362, 321920467, 328956006, 335959828, 342931784, 349871724, 356779500, 363654969, 370497985,
  377308405, 384086090, 390830900, 397542697, 404221344, 410866708, 417478654, 424057053, 430601774, 437112688,
  443589669, 450032593, 456441335, 462815773, 469155789, 475461262, 481732075, 487968114, 494169265, 500335414,
  506466452, 512562270, 518622759, 524647814, 530637331, 536591207, 542509341, 548391633, 554237986, 560048302,
  565822488, 571560450, 577262096, 582927336, 588556082, 594148246, 599703744, 605222491, 610704406, 616149407,
  621557415, 626928352, 632262143, 637558712, 642817987, 648039896, 653224369, 658371338, 663480734, 668552493,
  673586551, 678582845, 683541314, 688461898, 693344540, 698189181, 702995768, 707764246, 712494563, 717186668,
  721840511, 726456045, 731033223, 735571999, 740072330, 744534172, 748957486, 753342232, 757688370, 761995865,
  766264680, 770494782, 774686137, 778838714, 782952482, 787027414, 791063480, 795060656, 799018916, 802938236,
  806818594, 810659968, 814462340, 818225690, 821950001, 825635257, 829281444, 832888546, 836456553, 839985453,
  843475236, 846925894, 850337418, 853709802, 857043041, 860337132, 863592070, 866807855, 869984485, 873121962,
  876220287, 879279463, 882299493, 885280382, 888222138, 891124766, 893988275, 896812674, 899597974, 902344186,
  905051323, 907719398, 910348425, 912938420, 915489401, 918001387, 920474400, 922908463, 925303603, 927659846,
  929977222, 932255762, 934495499, 936696468, 938858706, 940982251, 943067142, 945113422, 947121133, 949090322,
  951021033, 952913316, 954767220, 956582796, 958360097, 960099177, 961800092, 963462897, 965087652, 966674417,
  968223252, 969734219, 971207383, 972642808, 974040560, 975400706, 976723316, 978008458, 979256203, 980466624,
  981639794, 982775786, 983874676, 984936540, 985961456, 986949501, 987900755, 988815299, 989693212, 990534578,
  991339480, 992108001, 992840225, 993536240, 994196130, 994819984, 995407888, 995959934, 996476208, 996956803,
  997401809, 997811317, 998185421, 998524213, 998827787, 999096238, 999329661, 999528151, 999691804, 999820718,
  999914990, 999974718, 1000000000, 999990936, 999947625, 999870167, 999758662, 999613213, 999433920, 999220885,
  998974211, 998694000, 998380356, 998033382, 997653182, 997239861, 996793523, 996314273, 995802218, 995257462,
  994680111, 994070272, 993428052, 992753558, 992046896, 991308175, 990537501, 989734983, 988900729, 988034848,
  987137448, 986208637, 985248526, 984257222, 983234836, 982181476, 981097254, 979982277, 978836657, 977660504,
  976453927, 975217037, 973949944, 972652760, 971325593, 969968556, 968581759, 967165313, 965719328, 964243916,
  962739187, 961205253, 959642224, 958050212, 956429327, 954779681, 953101384, 951394549, 949659285, 947895704,
  946103917, 944284035, 942436168, 940560532, 938657341, 936726807, 934769139, 932784547, 930773238, 928735416,
  926671287, 924581053, 922464914, 920323069, 918155717, 915963054, 913745273, 911502569, 909235134, 906943156,
  904626826, 902286331, 899921856, 897533586, 895121703, 892686391, 890227828, 887746193, 885241665, 882714419,
  880164630, 877592472, 874998115, 872381732, 869743492, 867083562, 864402111, 861699302, 858975300, 856230270,
  853464371, 850677765, 847870611, 845043067, 842195291, 839327437, 836439659, 833532113, 830604948, 827658317,
  824692369, 821707252, 818703114, 815680102, 812638360, 809578033, 806499264, 803402194, 800286964, 797153714,
  794002583, 790833708, 787647225, 784443271, 781221978, 777983482, 774727914, 771455405, 768166086, 764860086,
  761537533, 758198555, 754843278, 751471828, 748084328, 744680903, 741261675, 737826765, 734376294, 730910381,
  727429146, 723932707, 720421180, 716894681, 713353325, 709797228, 706226501, 702641259, 699041612, 695427671,
  691799546, 688157346, 684501180, 680831155, 677147378, 673449954, 669738988, 666014585, 662276847, 658525878,
  654761779, 650984652, 647194596, 643391711, 639576095, 635747847, 631907064, 628053841, 624188276, 620310462,
  616420494, 612518466, 608604469, 604678598, 600740941, 596791591, 592830638, 588858169, 584874275, 580879043,
  576872560, 572854912, 568826187, 564786468, 560735840, 556674388, 552602194, 548519341, 544425912, 540321987,
  536207647, 532082973, 527958299, 523833625, 519708951, 515584277, 511459603, 507334929, 503210255, 499085581,
  494960907, 490836233, 486711559, 482586885, 478462211, 474337537, 470212863, 466088189, 461963515, 457838841,
  453714167, 449589493, 445464819, 441340145, 437215471, 433090797, 428966123, 424841449, 420716775, 416592101,
  412467427, 408342753, 404218079, 400093405, 395968731, 391844057, 387719383, 383594709, 379470035, 375345361,
  371220687, 367096013, 362971339, 358846665, 354721991, 350597317, 346472643, 342347969, 338223295, 334098621,
  329973947, 325849273, 321724599, 317599925, 313475251, 309350577, 305225903, 301101229, 296976555, 292851881,
  288727207, 284602533, 280477859, 276353185, 272228511, 268103837, 263979163, 259854489, 255729815, 251605141,
  247480467, 243355793, 239231119, 235106445, 230981771, 226857097, 222732423, 218607749, 214483075, 210358401,
  206233727, 202109053, 197984379, 193859705, 189735031, 185610357, 181485683, 177361009, 173236335, 169111661,
  164986987, 160862313, 156737639, 152612965, 148488291, 144363617, 140238943, 136114269, 131989595, 127864921,
  123740247, 119615573, 115490899, 111366225, 107241550, 103116875, 98992200, 94867525, 90742850, 86618175,
  82493500, 78368825, 74244150, 70119475, 65994800, 61870125, 57745450, 53620775, 49496100, 45371425,
  41246750, 37122075, 32997400, 28872725, 24748050, 20623375, 16498700, 12374025, 8249350, 4124675,
  0]

private def u130 : List Nat :=
[0, 198540003, 396360589, 593461768, 789843547, 985505935, 1180448939, 1374672568, 1568176829, 1760961730,
  1953027279, 2144373483, 2335000349, 2524907884, 2714096094, 2902564986, 3090314566, 3277344839, 3463655810, 3649247483,
  3834119862, 4018272951, 4201706751, 4384421265, 4566416493, 4747692435, 4928249090, 5108086456, 5287204530, 5465603307,
  5643282782, 5820242947, 5996483794, 6172005313, 6346807491, 6520890315, 6694253770, 6866897839, 7038822505, 7210027750,
  7380513553, 7550279895, 7719326754, 7887654110, 8055261940, 8222150222, 8388318934, 8553768053, 8718497557, 8882507423,
  9045797629, 9208368154, 9370218975, 9531350072, 9691761424, 9851453011, 10010424814, 10168676814, 10326208993, 10483021335,
  10639113823, 10794486442, 10949139179, 11103072020, 11256284953, 11408777968, 11560551055, 11711604206, 11861937414, 12011550674,
  12160443980, 12308617330, 12456070722, 12602804156, 12748817633, 12894111155, 13038684727, 13182538354, 13325672043, 13468085803,
  13609779644, 13750753577, 13891007616, 14030541776, 14169356073, 14307450524, 14444825148, 14581479966, 14717415000, 14852630273,
  14987125810, 15120901636, 15253957779, 15386294267, 15517911129, 15648808396, 15778986099, 15908444271, 16037182946, 16165202158,
  16292501942, 16419082334, 16544943371, 16670085091, 16794507532, 16918210732, 17041194731, 17163459568, 17285005282, 17405831914,
  17525939503, 17645328089, 17763997712, 17881948411, 17999180226, 18115693196, 18231487359, 18346562753, 18460919416, 18574557383,
  18687476689, 18799677369, 18911159456, 19021922981, 19131967974, 19241294464, 19349902476, 19457792036, 19564963166, 19671415886,
  19777150214, 19882166165, 19986463751, 20090042981, 20192903861, 20295046394, 20396470579, 20497176410, 20597163879, 20696432973,
  20794983674, 20892815959, 20989929800, 21086325164, 21182002013, 21276960302, 21371199979, 21464720987, 21557523261, 21649606729,
  21740971311, 21831616918, 21921543454, 22010750812, 22099238876, 22187007520, 22274056607, 22360385988, 22445995502, 22530884974,
  22615054215, 22698503021, 22781231172, 22863238429, 22944524573, 23025089401, 23104932729, 23184054388, 23262454226, 23340132106,
  23417087912, 23493321539, 23568832896, 23643621907, 23717688510, 23791032656, 23863654310, 23935553450, 24006730066, 24077184160,
  24146915745, 24215924847, 24284211501, 24351775755, 24418617665, 24484737297, 24550134728, 24614810042, 24678763333, 24741994703,
  24804504262, 24866292127, 24927358423, 24987703282, 25047326843, 25106229250, 25164410653, 25221871208, 25278611077, 25334630425,
  25389929422, 25444508242, 25498367063, 25551506067, 25603925443, 25655625394, 25706606123, 25756867834, 25806410733, 25855235026,
  25903340919, 25950728619, 25997398330, 26043350262, 26088584623, 26133101619, 26176901453, 26219984327, 26262350437, 26303999979,
  26344933144, 26385150119, 26424651087, 26463436226, 26501505710, 26538859707, 26575498379, 26611421883, 26646630368, 26681123980,
  26714902858, 26747967133, 26780316928, 26811952356, 26842873521, 26873080519, 26902573435, 26931352343, 26959417305, 26986768373,
  27013405588, 27039328977, 27064538554, 27089034319, 27112816261, 27135884355, 27158238557, 27179878810, 27200805040, 27221017154,
  27240515045, 27259298584, 27277367627, 27294722007, 27311361538, 27327286014, 27342495205, 27356988859, 27370766701, 27383828431,
  27396173723, 27407802225, 27418713558, 27428907313, 27438383052, 27447140308, 27455178580, 27462497335, 27469096003, 27474973978,
  27480130615, 27484565229, 27488277094, 27491265439, 27493529446, 27495068250, 27495880934, 27495966528, 27495324002, 27493952268,
  27491850172, 27489016491, 27485449929, 27481149112, 27476112581, 27470338784, 27463826070, 27456572679, 27448576728, 27439836201,
  27430348928, 27420112566, 27409124559, 27397387030, 27384902147, 27371671958, 27357698350, 27342983255, 27327528569, 27311336871,
  27294409380, 27276747921, 27258354284, 27239230222, 27219377448, 27198797641, 27177492440, 27155463448, 27132712185, 27109240178,
  27085048918, 27060139858, 27034514412, 27008173957, 26981119783, 26953353192, 26924875446, 26895687770, 26865791349, 26835187280,
  26803876671, 26771860591, 26739140070, 26705716098, 26671589626, 26636761564, 26601232783, 26565004060, 26528076184, 26490449903,
  26452125925, 26413104916, 26373387500, 26332974934, 26291868991, 26250070035, 26207578502, 26164394669, 26120518768, 26075951104,
  26030691818, 25984741005, 25938099445, 25890767134, 25842744020, 25794030003, 25744624935, 25694528618, 25643740804, 25592261327,
  25540089836, 25487225927, 25433669145, 25379419117, 25324475277, 25268837004, 25212503762, 25155474814, 25097749806, 25039328026,
  24980208551, 24920390396, 24859872511, 24798653782, 24736733188, 24674109480, 24610781337, 24546747369, 24482006113, 24416556203,
  24350396023, 24283523877, 24215937989, 24147636765, 24078618397, 24008880589, 23938421375, 23867238600, 23795329840, 23722692888,
  23649325093, 23575224095, 23500386981, 23424811022, 23348493291, 23271430721, 23193620148, 23115058244, 23035741512, 22955666336,
  22874828945, 22793225411, 22710851651, 22627703367, 22543776261, 22459065644, 22373566618, 22287274065, 22200182630, 22112286706,
  22023580424, 21934057624, 21843711844, 21752536293, 21660523913, 21567667148, 21473958023, 21379388111, 21283948483, 21187629658,
  21090421548, 20992313385, 20893293671, 20793349988, 20692468929, 20590635944, 20487835137, 20384049021, 20279258155, 20173440695,
  20066571730, 19958621563, 19850195748, 19741302207, 19631927561, 19522052826, 19411685943, 19300824031, 19189557786, 19077712907,
  18965369681, 18852525095, 18739176097, 18625319591, 18510952440, 18396071461, 18280673429, 18164749168, 18048301266, 17931326354,
  17813821016, 17695781784, 17577205139, 17458081318, 17338412894, 17218196186, 17097427468, 16976102931, 16854212254, 16731757996,
  16608736193, 16485142790, 16360973678, 16236224681, 16110891557, 15984969989, 15858448664, 15731330054, 15603609621, 15475282746,
  15346344729, 15216790789, 15086703832, 14956152236, 14824954663, 14693120725, 14560630143, 14427477416, 14293672332, 14159193803,
  14024036036, 13888288147, 13751848944, 13614712246, 13476871777, 13338321099, 13199053657, 13059062774, 12918358747, 12776917413,
  12634731651, 12491794145, 12348115450, 12203669885, 12058449661, 11912465486, 11765690422, 11618173662, 11469868347, 11320746221,
  11170798279, 11020015243, 10868387617, 10715926511, 10562601014, 10408400844, 10253315461, 10097333984, 9940467725, 9782682670,
  9623966962, 9464308413, 9303728765, 9142198868, 8979653339, 8816132726, 8651610557, 8486049717, 8319476065, 8151829441,
  7983145269, 7813349154, 7642462296, 7470455905, 7297309157, 7123006142, 6947522587, 6770833015, 6592918528, 6413755492,
  6233319408, 6051586551, 5868524610, 5684129549, 5498346037, 5311142245, 5122484615, 4932337413, 4740662444, 4547419928,
  4352566310, 4156056165, 3957840154, 3757876831, 3556094332, 3352430859, 3146819383, 2939186382, 2729451167, 2517525313,
  2303310258, 2086700442, 1867564770, 1645762277, 1421130861, 1193480936, 962589981, 728186336, 489938223, 247425175,
  0]

private def c169_out : List Nat :=
[0, 176989634, 353343703, 529061943, 704144089, 878589879, 1052399048, 1225571333, 1398106471, 1570004198,
  1741264251, 1911886365, 2081870277, 2251215721, 2419922433, 2587990147, 2755418597, 2922207516, 3088356636, 3253865688,
  3418734402, 3582962506, 3746549729, 3909495797, 4071800434, 4233463363, 4394484305, 4554862979, 4714599103, 4873692391,
  5032142555, 5189949304, 5347112345, 5503631382, 5659506115, 5814736242, 5969321455, 6123261443, 6276555891, 6429204479,
  6581206882, 6732562771, 6883271809, 7033333655, 7182747960, 7331514367, 7479632513, 7627102047, 7773922634, 7920093954,
  8065615701, 8210487581, 8354709311, 8498280621, 8641201253, 8783470960, 8925089507, 9066056669, 9206372233, 9346035997,
  9485047769, 9623407367, 9761114621, 9898169369, 10034571459, 10170320750, 10305417110, 10439860415, 10573650552, 10706787415,
  10839270908, 10971100945, 11102277448, 11232800346, 11362669577, 11491885088, 11620446831, 11748354767, 11875608865, 12002209099,
  12128155451, 12253447911, 12378086474, 12502071141, 12625401922, 12748078830, 12870101886, 12991471117, 13112186555, 13232248238,
  13351656208, 13470410513, 13588511209, 13705958354, 13822752010, 13938892244, 14054379128, 14169212738, 14283393153, 14396920458,
  14509794740, 14622016090, 14733584602, 14844500374, 14954763507, 15064374104, 15173332272, 15281638120, 15389291759, 15496293303,
  15602642868, 15708340572, 15813386535, 15917780877, 16021523721, 16124615191, 16227055412, 16328844511, 16429982614, 16530469849,
  16630306343, 16729492226, 16828027625, 16925912669, 17023147486, 17119732205, 17215666955, 17310951873, 17405587092, 17499572745,
  17592908963, 17685595875, 17777633609, 17869022290, 17959762040, 18049852982, 18139295236, 18228088919, 18316234144, 18403731022,
  18490579659, 18576780158, 18662332617, 18747237132, 18831493792, 18915102683, 18998063885, 19080377475, 19162043524, 19243062097,
  19323433253, 19403157049, 19482233535, 19560662754, 19638444744, 19715579534, 19792067146, 19867907597, 19943100894, 20017647037,
  20091546017, 20164797817, 20237402412, 20309359767, 20380669838, 20451332572, 20521347905, 20590715764, 20659436064, 20727508710,
  20794933595, 20861710600, 20927839595, 20993320435, 21058152965, 21122337014, 21185872398, 21248758919, 21310996364, 21372584504,
  21433523096, 21493811878, 21553450571, 21612438880, 21670776491, 21728463071, 21785498267, 21841881706, 21897612993, 21952691712,
  22007117424, 22060889664, 22114007943, 22166471746, 22218280530, 22269433724, 22319930725, 22369770901, 22418953586, 22467478078,
  22515343639, 22562549492, 22609094818, 22654978754, 22700200390, 22744758766, 22788652868, 22831881624, 22874443899, 22916338487,
  22957564108, 22998119396, 23038002889, 23077213017, 23115748076, 23153609756, 23190800090, 23227321261, 23263174880, 23298362539,
  23332885782, 23366746161, 23399945206, 23432484427, 23464365315, 23495589313, 23526157872, 23556072421, 23585334370, 23613945109,
  23641905980, 23669218278, 23695883333, 23721902508, 23747277037, 23772008105, 23796096989, 23819544918, 23842353127, 23864522974,
  23886055596, 23906952081, 23927213526, 23946841065, 23965835753, 23984198625, 24001930694, 24019032954, 24035506377, 24051351945,
  24066570619, 24081163308, 24095130900, 24108474293, 24121194365, 24133292034, 24144768134, 24155623382, 24165858537, 24175474338,
  24184472055, 24192851919, 24200614635, 24207760886, 24214291333, 24220206615, 24225507348, 24230194126, 24234267520, 24237728043,
  24240576221, 24242812557, 24244437530, 24245451597, 24245855190, 24245648681, 24244832455, 24243406874, 24241372274, 24238728968,
  24235477205, 24231617248, 24227149335, 24222073679, 24216390466, 24210099858, 24203201990, 24195696970, 24187584840, 24178865655,
  24169539444, 24159606207, 24149065916, 24137918517, 24126164445, 24113804538, 24100838555, 24087266314, 24073087514, 24058301823,
  24042908969, 24026908556, 24010300157, 23993083875, 23975259213, 23956825640, 23937782592, 23918129469, 23897865637, 23876990425,
  23855503228, 23833403300, 23810689859, 23787362083, 23763419218, 23738860361, 23713684571, 23687890973, 23661478539, 23634446539,
  23606793968, 23578519661, 23549622407, 23520100946, 23489953969, 23459180242, 23427778354, 23395746841, 23363084187, 23329788819,
  23295859241, 23261293765, 23226090641, 23190248058, 23153764344, 23116637665, 23078865811, 23040446823, 23001378599, 22961658829,
  22921285369, 22880255733, 22838567657, 22796218452, 22753205569, 22709526304, 22665177845, 22620157303, 22574461663, 22528087775,
  22481032397, 22433292166, 22384863593, 22335743069, 22285926816, 22235411053, 22184191694, 22132264488, 22079625011, 22026268653,
  21972190605, 21917385851, 21861849145, 21805575003, 21748557682, 21690791226, 21632269288, 21572985193, 21512931907, 21452102002,
  21390487614, 21328080402, 21264871488, 21200851421, 21136010026, 21070336351, 21003818545, 20936443700, 20868197659, 20799064727,
  20729027320, 20658065426, 20586154941, 20513854915, 20441225187, 20368293003, 20294963941, 20221236199, 20147103689, 20072568835,
  19997629778, 19922284637, 19846531513, 19770364098, 19693784843, 19616791787, 19539382948, 19461556325, 19383305373, 19304623462,
  19225517634, 19145995016, 19066034997, 18985630718, 18904798726, 18823532130, 18741833469, 18659724432, 18577169244, 18494160761,
  18410701475, 18326798813, 18242440570, 18157624316, 18072347583, 17986607893, 17900402726, 17813734637, 17726601076, 17638994290,
  17550911623, 17462355663, 17373323721, 17283823718, 17193842271, 17103360394, 17012386025, 16920916281, 16829041854, 16736588441,
  16643636326, 16550182493, 16456223887, 16361757409, 16266779918, 16171288229, 16075279113, 15978743391, 15881683648, 15784096512,
  15685978562, 15587326327, 15488136285, 15388398669, 15288116049, 15187284739, 15085901009, 14983961048, 14881454530, 14778384009,
  14674745518, 14570534996, 14465748331, 14360381344, 14254429786, 14147889337, 14040748678, 13933010277, 13824669591, 13715721996,
  13606162787, 13495987177, 13385278067, 13274103830, 13162283121, 13049825548, 12936710825, 12822933446, 12708503192, 12593398969,
  12477614977, 12361240326, 12244173817, 12126409262, 12007940378, 11888760720, 11768863725, 11648242708, 11526907958, 11404835305,
  11282017618, 11158447573, 11034135716, 10909056358, 10783201699, 10656582438, 10529171626, 10401018447, 10272076031, 10142316111,
  10011729670, 9880307419, 9748039850, 9614938060, 9480971125, 9346128750, 9210400380, 9073775120, 8936264267, 8797833792,
  8658471822, 8518166151, 8376938504, 8234759712, 8091564374, 7947393018, 7802219151, 7656005636, 7508778310, 7360476989,
  7211137071, 7060684136, 6909139357, 6756473913, 6602666950, 6447702527, 6291556336, 6134202864, 5975623175, 5815793594,
  5654689579, 5492287358, 5328554571, 5163487129, 4997029644, 4829150227, 4659815252, 4488988915, 4316632942, 4142707469,
  3967168848, 3789971551, 3611066127, 3430411003, 3247934175, 3063573687, 2877262331, 2688926381, 2498484911, 2305849220,
  2110920421, 1913592563, 1713734075, 1511203394, 1305837650, 1097446235, 885805195, 670640722, 451617455, 228307766,
  0]

private def c170_out : List Nat :=
[0, 168200690, 335794663, 502781867, 669162249, 834935755, 1000102329, 1164661915, 1328614455, 1491959889,
  1654698157, 1816829197, 1978352945, 2139269336, 2299578301, 2459279772, 2618373677, 2776859942, 2934738491, 3092009246,
  3248672125, 3404727045, 3560173920, 3715012660, 3869243172, 4022865361, 4175879127, 4328284367, 4480080974, 4631268837,
  4781847841, 4931817867, 5081178791, 5229930483, 5378072809, 5525605629, 5672528798, 5818842165, 5964545571, 6109638851,
  6254121832, 6397994335, 6541256171, 6683907142, 6825947060, 6967375747, 7108193037, 7248398777, 7387992822, 7526975037,
  7665345296, 7803103481, 7940249483, 8076783201, 8212704543, 8348013424, 8482709767, 8616793504, 8750264574, 8883122923,
  9015368504, 9147001277, 9278021210, 9408428277, 9538222459, 9667403743, 9795972122, 9923927596, 10051270171, 10177999859,
  10304116679, 10429620655, 10554511816, 10678790197, 10802455837, 10925508781, 11047949078, 11169776782, 11290991952, 11411594650,
  11531584943, 11650962903, 11769728605, 11887882128, 12005423554, 12122352971, 12238670469, 12354376141, 12469470083, 12583952394,
  12697823179, 12811082543, 12923730594, 13035767442, 13147193200, 13258007982, 13368211905, 13477805089, 13586787653, 13695159721,
  13802921415, 13910072862, 14016614187, 14122545518, 14227866984, 14332578714, 14436680838, 14540173487, 14643056791, 14745330882,
  14846995891, 14948051950, 15048499189, 15148337739, 15247567731, 15346189295, 15444202560, 15541607655, 15638404706, 15734593840,
  15830175181, 15925148853, 16019514977, 16113273673, 16206425062, 16298969269, 16390906416, 16482236622, 16572960004, 16663076674,
  16752586742, 16841490315, 16929787495, 17017478384, 17104563080, 17191041677, 17276914263, 17362180922, 17446841734, 17530896774,
  17614346111, 17697189810, 17779427929, 17861060522, 17942087636, 18022509313, 18102325588, 18181536490, 18260142042, 18338142262,
  18415537160, 18492326739, 18568510996, 18644089918, 18719063485, 18793431669, 18867194433, 18940351732, 19012903511, 19084849705,
  19156190242, 19226925038, 19297054000, 19366577024, 19435493997, 19503804793, 19571509276, 19638607298, 19705098698, 19770983303,
  19836260927, 19900931371, 19964994423, 20028449856, 20091297429, 20153536887, 20215167957, 20276190353, 20336603770, 20396407888,
  20455602368, 20514186854, 20572160970, 20629524322, 20686276494, 20742417051, 20797945536, 20852861469, 20907164347, 20960853642,
  21013928801, 21066389244, 21118234363, 21169463522, 21220076054, 21270071260, 21319448409, 21368206734, 21416345431, 21463863656,
  21510760525, 21557035109, 21602686432, 21647713468, 21692115138, 21735890304, 21779037765, 21821556251, 21863444417, 21904700833,
  21945323974, 21985312207, 22024663766, 22063380116, 22101462702, 22138913312, 22175733885, 22211925792, 22247490386, 22282428976,
  22316742878, 22350433389, 22383501787, 22415949331, 22447777237, 22478986727, 22509579005, 22539555255, 22568916644, 22597664293,
  22625799276, 22653322704, 22680235723, 22706539350, 22732234557, 22757322406, 22781803914, 22805680106, 22828952129, 22851620912,
  22873687337, 22895152296, 22916016719, 22936281458, 22955947347, 22975015200, 22993485811, 23011359955, 23028638418, 23045321966,
  23061411315, 23076907160, 23091810209, 23106121149, 23119840710, 23132969538, 23145508165, 23157457165, 23168817092, 23179589032,
  23189773037, 23199369632, 23208379321, 23216802588, 23224639894, 23231891681, 23238558367, 23244640351, 23250137975, 23255051594,
  23259381540, 23263128125, 23266291637, 23268872343, 23270870449, 23272286177, 23273119725, 23273371268, 23273040958, 23272128885,
  23270635153, 23268559843, 23265903011, 23262664688, 23258844881, 23254443573, 23249460719, 23243896210, 23237749952, 23231021823,
  23223711677, 23215819339, 23207344608, 23198287771, 23188649517, 23178429463, 23167627285, 23156242542, 23144274762, 23131723535,
  23118588328, 23104868578, 23090564249, 23075674710, 23060199297, 23044137313, 23027488028, 23010250677, 22992424460, 22974008642,
  22955002351, 22935404678, 22915214676, 22894431466, 22873054022, 22851081280, 22828512243, 22805345763, 22781580988, 22757216794,
  22732251898, 22706684972, 22680514641, 22653739482, 22626358145, 22598369108, 22569770795, 22540561578, 22510739775, 22480303781,
  22449251798, 22417581971, 22385292383, 22352381256, 22318846651, 22284686256, 22249898011, 22214479712, 22178428950, 22141743481,
  22104420722, 22066458311, 22027853465, 21988603539, 21948705736, 21908157153, 21866954809, 21825095598, 21782576282, 21739393531,
  21695543895, 21651023801, 21605829556, 21559957299, 21513403167, 21466162994, 21418232452, 21369607039, 21320282071, 21270252664,
  21219513730, 21168059953, 21115885782, 21062985406, 21009352805, 20954981570, 20899864965, 20843995900, 20787366891, 20729970023,
  20671796906, 20612838617, 20553085662, 20492527830, 20431154137, 20368952705, 20305910606, 20242013668, 20177246195, 20111590608,
  20045026917, 19977531063, 19909647409, 19841374213, 19772771315, 19703865961, 19634563730, 19564862819, 19494757139, 19424249115,
  19353336888, 19282018578, 19210292284, 19138151699, 19065599274, 18992633049, 18919251041, 18845451249, 18771227128, 18696572047,
  18621493050, 18545997262, 18470064073, 18393686624, 18316881463, 18239641697, 18161969866, 18083887660, 18005359303, 17926377651,
  17846945195, 17767069364, 17686737952, 17605948529, 17524698626, 17442985766, 17360807430, 17278166171, 17195059441, 17111479486,
  17027423650, 16942894521, 16857889410, 16772416237, 16686461621, 16600006574, 16513059036, 16425616123, 16337768527, 16249341945,
  16160416660, 16070989658, 15981057882, 15890618235, 15799667575, 15708202717, 15616220431, 15523711540, 15430678627, 15337118321,
  15243027201, 15148401797, 15053238585, 14957527800, 14861272010, 14764467530, 14667110631, 14569197501, 14470717813, 14371674123,
  14272062462, 14171878771, 14071118937, 13969778780, 13867854053, 13765340434, 13662226605, 13558515034, 13454201178, 13349280413,
  13243748034, 13137599255, 13030916976, 12923769569, 12815975691, 12707544948, 12598457056, 12488706508, 12378303085, 12267225693,
  12155468532, 12043120712, 11930081034, 11816343310, 11701901256, 11586748429, 11470878264, 11354284077, 11236976157, 11118930334,
  11000139478, 10880596264, 10760311238, 10639258710, 10517430881, 10394838450, 10271454469, 10147328120, 10022412534, 9896679444,
  9770119834, 9642724414, 9514483675, 9385408716, 9255468611, 9124653066, 8992951526, 8860353097, 8726869075, 8592465430,
  8457130290, 8320851450, 8183650634, 8045498673, 7906330166, 7766185641, 7625038604, 7482851920, 7339651424, 7195376933,
  7050063846, 6903637741, 6756119792, 6607481178, 6457701046, 6306763454, 6154644094, 6001317453, 5846764595, 5690961845,
  5533884660, 5375509269, 5215803313, 5054762702, 4892332048, 4728479461, 4563171317, 4396371810, 4228042668, 4058144026,
  3886632236, 3713461770, 3538583176, 3361954882, 3183504885, 3003171227, 2820886701, 2636577581, 2450162941, 2261554080,
  2070652112, 1877351085, 1681519427, 1483015577, 1281676664, 1077312080, 869697871, 658560229, 443563793, 224280935,
  0]

private def c171_out : List Nat :=
[0, 166070700, 331543076, 496417104, 660692759, 824370014, 987448841, 1149929210, 1311811090, 1473094447,
  1633779245, 1793865447, 1953353014, 2112241903, 2270532070, 2428223469, 2585316050, 2741809761, 2897704548, 3053000352,
  3207697113, 3361794766, 3515293244, 3668192476, 3820492386, 3972192896, 4123293924, 4273795382, 4423697179, 4572999218,
  4721701398, 4869803613, 5017305751, 5164207695, 5310509321, 5456210500, 5601311095, 5745810962, 5889709951, 6033007902,
  6175704647, 6317800009, 6459293821, 6600185923, 6740476169, 6880164422, 7019250556, 7157734452, 7295616000, 7432895098,
  7569571652, 7705645575, 7841116788, 7975985220, 8110250807, 8243913492, 8376973225, 8509429964, 8641283672, 8772534319,
  8903181882, 9033226344, 9162667694, 9291505927, 9419741043, 9547373049, 9674401957, 9800827785, 9926650558, 10051870304,
  10176487056, 10300500853, 10423911739, 10546719761, 10668924971, 10790527425, 10911527183, 11031924309, 11151718872, 11270910943,
  11389500598, 11507487915, 11624872977, 11741655870, 11857836682, 11973415505, 12088392433, 12202767563, 12316540997, 12429712837,
  12542283187, 12654252154, 12765619846, 12876386373, 12986551847, 13096116383, 13205080095, 13313443100, 13421205516, 13528367462,
  13634929058, 13740890425, 13846251684, 13951012958, 14055174368, 14158736037, 14261698088, 14364060644, 14465823828, 14566987762,
  14667552568, 14767518368, 14866885282, 14965653431, 15063822934, 15161393909, 15258366473, 15354740741, 15450516827, 15545694843,
  15640274900, 15734257107, 15827641573, 15920428410, 16012617729, 16104209637, 16195204237, 16285601630, 16375401914, 16464605182,
  16553211523, 16641221027, 16728633778, 16815449856, 16901669336, 16987292290, 17072318783, 17156748876, 17240582624, 17323820078,
  17406461283, 17488506277, 17569955094, 17650807762, 17731064301, 17810724725, 17889789043, 17968257257, 18046129364, 18123405352,
  18200085202, 18276168887, 18351656372, 18426547613, 18500842559, 18574541149, 18647643314, 18720148974, 18792058041, 18863370416,
  18934085991, 19004204647, 19073726254, 19142650674, 19210977753, 19278707329, 19345839226, 19412373256, 19478309218, 19543646898,
  19608386069, 19672526489, 19736067902, 19799010037, 19861352608, 19923095313, 19984237834, 20044779836, 20104720965, 20164060851,
  20222799104, 20280935315, 20338469055, 20395399875, 20451727304, 20507450849, 20562569993, 20617084196, 20670992891, 20724295485,
  20776991358, 20829079862, 20880560317, 20931432014, 20981694209, 21031346123, 21080386942, 21128815812, 21176631838, 21223834082,
  21270421558, 21316393232, 21361748016, 21406484764, 21450602268, 21494099251, 21536974363, 21579226169, 21620853140, 21661853640,
  21702225902, 21741971342, 21781091359, 21819587332, 21857460982, 21894714179, 21931348231, 21967364428, 22002764015, 22037548246,
  22071718355, 22105275559, 22138221056, 22170556001, 22202281556, 22233398864, 22263909051, 22293813225, 22323112448, 22351807737,
  22379900145, 22407390760, 22434280544, 22460570412, 22486261372, 22511354384, 22535850418, 22559750566, 22583055703, 22605766658,
  22627884269, 22649409413, 22670342891, 22690685485, 22710437957, 22729601050, 22748175490, 22766162011, 22783561330, 22800374113,
  22816601007, 22832242671, 22847299744, 22861772907, 22875662759, 22888969785, 22901694513, 22913837452, 22925399637, 22936381079,
  22946782257, 22956603631, 22965845639, 22974508700, 22982593211, 22990099548, 22997028066, 23003379065, 23009152858, 23014349736,
  23018969969, 23023013804, 23026481467, 23029373126, 23031688961, 23033429132, 23034593774, 23035183000, 23035196862, 23034635426,
  23033498735, 23031786808, 23029499640, 23026637201, 23023199437, 23019186268, 23014597549, 23009433151, 23003692917, 22997376667,
  22990484192, 22983015257, 22974970113, 22966349410, 22957152733, 22947379726, 22937029916, 22926102802, 22914597941, 22902514771,
  22889852698, 22876611654, 22862790978, 22848389978, 22833407929, 22817844073, 22801697616, 22784967732, 22767653658, 22749754496,
  22731269310, 22712197128, 22692537044, 22672288008, 22651448931, 22630018791, 22607996416, 22585380928, 22562171180, 22538365866,
  22513963636, 22488963093, 22463362793, 22437161364, 22410357262, 22382948892, 22354934607, 22326312705, 22297081561, 22267239359,
  22236784226, 22205714227, 22174027566, 22141722287, 22108796063, 22075246818, 22041072332, 22006270182, 21970838110, 21934773519,
  21898074034, 21860736859, 21822759338, 21784138663, 21744871919, 21704956115, 21664388136, 21623164736, 21581282577, 21538738202,
  21495528030, 21451648364, 21407095337, 21361865083, 21315953432, 21269356055, 21222068449, 21174085929, 21125403614, 21076016418,
  21025919029, 20975105901, 20923571230, 20871309004, 20818312824, 20764575966, 20710091354, 20654851520, 20598848568, 20542074130,
  20484519306, 20426174631, 20367029925, 20307074239, 20246295737, 20184681537, 20122217522, 20058888056, 19994675635, 19929560356,
  19863518270, 19797090114, 19730274157, 19663068659, 19595533459, 19527695803, 19459461270, 19390828057, 19321790075, 19252349749,
  19182505220, 19112254608, 19041596012, 18970523125, 18899038398, 18827139870, 18754825560, 18682093466, 18608937042, 18535349659,
  18461338360, 18386910270, 18312044779, 18236735028, 18160997565, 18084825497, 18008221364, 17931206856, 17853746197, 17775832242,
  17697467484, 17618659350, 17539395636, 17459673911, 17379491706, 17298846544, 17217735905, 17136162344, 17054123312, 16971611055,
  16888622917, 16805161486, 16721224073, 16636818598, 16551931680, 16466544331, 16380664491, 16294289276, 16207509378, 16120150494,
  16032292907, 15943933603, 15855069525, 15765697576, 15675814614, 15585417454, 15494502866, 15403061673, 15311096458, 15218603850,
  15125580428, 15032022722, 14937927208, 14843284121, 14748096029, 14652359247, 14556070046, 14459224614, 14361812624, 14263836632,
  14165292669, 14066176676, 13966484540, 13866212081, 13765355051, 13663909130, 13561862999, 13459219126, 13355972968, 13252119901,
  13147655220, 13042574138, 12936959557, 12830879848, 12724153668, 12616790623, 12508770429, 12400087579, 12290751854, 12180742160,
  12070052697, 11958772575, 11846800594, 11734130568, 11620756212, 11506671082, 11391868615, 11276342126, 11160101904, 11043123779,
  10925400621, 10806925105, 10687707777, 10567722947, 10446962816, 10325438083, 10203121800, 10080063149, 9956215261, 9831549869,
  9706057957, 9579730235, 9452557194, 9324549932, 9195677525, 9065929678, 8935295836, 8803765105, 8671348781, 8538012834,
  8403745392, 8268534250, 8132401132, 7995316869, 7857216060, 7718139233, 7578059894, 7436940908, 7294808110, 7151601317,
  7007355928, 6861997521, 6715547270, 6567976354, 6419263920, 6269394026, 6118342364, 5966083420, 5812598260, 5657863208,
  5501853721, 5344546028, 5185907770, 5025934857, 4864571901, 4701787012, 4537546566, 4371814757, 4204553313, 4035722369,
  3865278277, 3693175509, 3519364613, 3343804017, 3166421718, 2987155758, 2805938930, 2622697508, 2437350566, 2249809403,
  2059975133, 1867741804, 1672977844, 1475541692, 1275270477, 1071973591, 865427080, 655357135, 441428397, 223213237,
  0]

private def c172_m0 : List Nat :=
[0, 164022217, 327453670, 490294357, 652544273, 814203411, 975271761, 1135749312, 1295636050, 1454931959,
  1613637019, 1771751209, 1929274505, 2086206879, 2242548301, 2398298738, 2553458152, 2708026504, 2862003749, 3015389840,
  3168184725, 3320388349, 3472000652, 3623021570, 3773451034, 3923288970, 4072535299, 4221189937, 4369252795, 4516723777,
  4663602781, 4809889700, 4955584418, 5100686814, 5245196758, 5389114111, 5532438728, 5675170452, 5817309136, 5958854642,
  6099806840, 6240165608, 6379930836, 6519102423, 6657680277, 6795664313, 6933054454, 7069850631, 7206052781, 7341660848,
  7476674784, 7611094547, 7744920101, 7878151418, 8010788475, 8142831256, 8274279751, 8405133955, 8535393870, 8665059502,
  8794130864, 8922607974, 9050490854, 9177779532, 9304474041, 9430574419, 9556080711, 9680992964, 9805311230, 9929035565,
  10052166030, 10174702689, 10296645611, 10417994867, 10538750532, 10658912685, 10778481409, 10897456788, 11015838911, 11133627870,
  11250823759, 11367426675, 11483436718, 11598853990, 11713678595, 11827910639, 11941550234, 12054597491, 12167052521, 12278915440,
  12390186362, 12500865406, 12610952690, 12720448333, 12829352457, 12937665184, 13045386636, 13152516937, 13259056211, 13365004583,
  13470362177, 13575129119, 13679305533, 13782891544, 13885887277, 13988292857, 14090108407, 14191334051, 14291969911, 14392016109,
  14491472766, 14590340002, 14688617935, 14786306682, 14883406359, 14979917080, 15075838956, 15171172098, 15265916614, 15360072609,
  15453640191, 15546619468, 15639010547, 15730813531, 15822028520, 15912655610, 16002694894, 16092146461, 16181010395, 16269286780,
  16356975695, 16444077215, 16530591409, 16616518341, 16701858072, 16786610655, 16870776140, 16954354570, 17037345983, 17119750411,
  17201567880, 17282798410, 17363442014, 17443498698, 17522968463, 17601851304, 17680147208, 17757856156, 17834978120, 17911513065,
  17987460946, 18062821712, 18137595302, 18211781646, 18285380666, 18358392273, 18430816369, 18502652847, 18573901588, 18644562464,
  18714635337, 18784120057, 18853016463, 18921324381, 18989043626, 19056174000, 19122715293, 19188667280, 19254029725, 19318802375,
  19382984965, 19446577214, 19509578827, 19571989491, 19633808878, 19695036643, 19755672424, 19815715840, 19875166491, 19934023959,
  19992287805, 20049957571, 20107032777, 20163512920, 20219397475, 20274685891, 20329377593, 20383471980, 20436968424, 20489866267,
  20542164821, 20593863369, 20644961159, 20695457406, 20745351288, 20794641944, 20843328472, 20891409927, 20938885319, 20985753607,
  21032013698, 21077664443, 21122704629, 21167132976, 21210948131, 21254148657, 21296733024, 21338699596, 21380046609, 21420775429,
  21460887407, 21500383874, 21539266143, 21577535869, 21615194855, 21652244344, 21688685561, 21724519690, 21759747921, 21794371427,
  21828391363, 21861808866, 21894625029, 21926840955, 21958457727, 21989476411, 22019898056, 22049723666, 22078954201, 22107590655,
  22135634060, 22163085320, 22189945296, 22216214938, 22241895151, 22266986851, 22291491073, 22315408639, 22338740324, 22361486914,
  22383649232, 22405228027, 22426224028, 22446637947, 22466470476, 22485722289, 22504394071, 22522486488, 22540000157, 22556935676,
  22573293655, 22589074684, 22604279396, 22618908343, 22632961963, 22646440738, 22659345129, 22671676123, 22683433688, 22694618258,
  22705230247, 22715270050, 22724738041, 22733634573, 22741959979, 22749714571, 22756898606, 22763512355, 22769556067, 22775029971,
  22779934272, 22784269156, 22788034750, 22791231194, 22793858608, 22795917089, 22797406710, 22798327484, 22798679440, 22798462583,
  22797676894, 22796322330, 22794398825, 22791906288, 22788844604, 22785213592, 22781013086, 22776242897, 22770902807, 22764992575,
  22758511931, 22751461090, 22743840662, 22735650201, 22726889318, 22717557509, 22707654241, 22697179040, 22686131313, 22674510437,
  22662316309, 22649548240, 22636205509, 22622287362, 22607793012, 22592721638, 22577072385, 22560844464, 22544036949, 22526648878,
  22508679252, 22490127140, 22470991466, 22451271115, 22430965041, 22410072047, 22388591230, 22366521418, 22343861283, 22320609452,
  22296764506, 22272324978, 22247289475, 22221656432, 22195424233, 22168591211, 22141155644, 22113115887, 22084470106, 22055216408,
  22025352841, 21994877591, 21963788684, 21932083778, 21899760779, 21866817453, 21833251362, 21799060232, 21764241453, 21728792636,
  21692710972, 21655993793, 21618638279, 21580641504, 21542000467, 21502712043, 21462772976, 21422179920, 21380929411, 21339017862,
  21296441568, 21253196658, 21209279260, 21164685202, 21119410151, 21073449603, 21026798874, 20979453082, 20931407144, 20882655752,
  20833193364, 20783014182, 20732112202, 20680481034, 20628113966, 20575003935, 20521143489, 20466524749, 20411139367, 20354978469,
  20298032615, 20240291656, 20181744678, 20122379885, 20062184441, 20001144281, 19939243832, 19876465661, 19812789949, 19748192856,
  19683211399, 19617843872, 19552088544, 19485943675, 19419469104, 19352692077, 19285518173, 19217945588, 19149968235, 19081588538,
  19012804638, 18943614655, 18874016688, 18804004430, 18733580332, 18662742433, 18591488752, 18519817287, 18447721492, 18375194738,
  18302244067, 18228876606, 18155071744, 18080822622, 18006145787, 17931034348, 17855490844, 17779536964, 17703136933, 17626283607,
  17548979478, 17471231973, 17393028887, 17314367790, 17235246214, 17155661681, 17075611671, 16995098739, 16914120335, 16832668706,
  16750741196, 16668340393, 16585463608, 16502118762, 16418292472, 16333965752, 16249146540, 16163831953, 16078112684, 15991814429,
  15905017471, 15817718795, 15729915346, 15641604025, 15552781691, 15463445159, 15373591200, 15283210635, 15192306049, 15100874070,
  15008911277, 14916414200, 14823379315, 14729796856, 14635669393, 14540993240, 14445764668, 14349979864, 14253628503, 14156713140,
  14059229806, 13961174441, 13862542933, 13763331103, 13663534702, 13563149410, 13462163908, 13360580664, 13258395135, 13155602697,
  13052198645, 12948178192, 12843624239, 12738605159, 12632939608, 12526637192, 12419677626, 12312055404, 12203780308, 12094831242,
  11985202407, 11874982913, 11764071561, 11652462163, 11540148436, 11427123935, 11313382097, 11198916237, 11083736644, 10967819148,
  10851156618, 10733741730, 10615585030, 10496660829, 10376961327, 10256497223, 10135241569, 10013243547, 9890456288, 9766851525,
  9642420241, 9517153147, 9391040735, 9264094102, 9136282324, 9007595106, 8878021893, 8747551791, 8616196095, 8483920777,
  8350713964, 8216563450, 8081490960, 7945467325, 7808427144, 7670410945, 7531392235, 7391333877, 7250261708, 7108115544,
  6964930784, 6820633006, 6675243384, 6528733097, 6381081292, 6232272026, 6082280992, 5931082677, 5778658145, 5624983721,
  5470034863, 5313787799, 5156210169, 4997297884, 4836995557, 4675271297, 4512091480, 4347420300, 4181219485, 4013449169,
  3844065705, 3673023565, 3500273298, 3325773331, 3149451660, 2971246329, 2791090130, 2608909337, 2424623024, 2238142490,
  2049368848, 1858196148, 1664492817, 1468117293, 1268906707, 1066670449, 861184567, 652175251, 439307141, 222152609,
  0]

private def c172_out : List Nat :=
[0, 164019983, 327449212, 490287684, 652535393, 814192333, 975258494, 1135733865, 1295618432, 1454912179,
  1613615087, 1771727134, 1929248296, 2086178545, 2242517852, 2398266183, 2553423500, 2707989764, 2861964931, 3015348953,
  3168141779, 3320343354, 3471953617, 3622972505, 3773399948, 3923235873, 4072480201, 4221132848, 4369193725, 4516662736,
  4663539779, 4809824746, 4955517523, 5100617987, 5245126009, 5389041451, 5532364166, 5675093999, 5817230802, 5958774437,
  6099724774, 6240081692, 6379845080, 6519014837, 6657590871, 6795573098, 6932961441, 7069755830, 7205956202, 7341562502,
  7476574681, 7610992697, 7744816515, 7878046106, 8010681448, 8142722525, 8274169326, 8405021847, 8535280089, 8664944060,
  8794013771, 8922489240, 9050370490, 9177657549, 9304350449, 9430449230, 9555953935, 9680864612, 9805181313, 9928904094,
  10052033016, 10174568143, 10296509543, 10417857288, 10538611453, 10658772117, 10778339362, 10897313274, 11015693941, 11133481454,
  11250675908, 11367277400, 11483286030, 11598701900, 11713525114, 11827755778, 11941394004, 12054439902, 12166893585, 12278755167,
  12390024764, 12500702493, 12610788473, 12720282824, 12829185667, 12937497124, 13045217317, 13152346370, 13258884407, 13364831552,
  13470187931, 13574953668, 13679128888, 13782713716, 13885708277, 13988112696, 14089927096, 14191151601, 14291786333, 14391831414,
  14491286965, 14590153105, 14688429953, 14786117627, 14883216241, 14979725910, 15075646745, 15170978857, 15265722354, 15359877341,
  15453443925, 15546422216, 15638812319, 15730614338, 15821828373, 15912454520, 16002492872, 16091943517, 16180806540, 16269082025,
  16356770051, 16443870692, 16530384018, 16616310094, 16701648979, 16786400727, 16870565387, 16954143003, 17037133613, 17119537248,
  17201353935, 17282583693, 17363226536, 17443282470, 17522751496, 17601633608, 17679928794, 17757637034, 17834758301, 17911292559,
  17987239764, 18062599864, 18137372799, 18211558499, 18285156884, 18358167867, 18430591350, 18502427225, 18573675374, 18644335668,
  18714407969, 18783892128, 18852787983, 18921095360, 18988814075, 19055943929, 19122484712, 19188436199, 19253798154, 19318570325,
  19382752446, 19446344236, 19509345400, 19571755625, 19633574584, 19694801931, 19755437303, 19815480320, 19874930583, 19933787673,
  19992051151, 20049720559, 20106795417, 20163275222, 20219159448, 20274447546, 20329138940, 20383233029, 20436729184, 20489626748,
  20541925033, 20593623321, 20644720862, 20695216869, 20745110521, 20794400956, 20843087273, 20891168527, 20938643727, 20985511833,
  21031771752, 21077422334, 21122462367, 21166890571, 21210705592, 21253905993, 21296490245, 21338456712, 21379803629, 21420532363,
  21460644263, 21500140661, 21539022871, 21577292547, 21614951492, 21652000949, 21688442144, 21724276259, 21759504485, 21794127995,
  21828147944, 21861565468, 21894381662, 21926597627, 21958214447, 21989233188, 22019654898, 22049480581, 22078711197, 22107347741,
  22135391244, 22162842611, 22189702701, 22215972465, 22241652809, 22266744648, 22291249017, 22315166738, 22338498586, 22361245346,
  22383407843, 22404986824, 22425983019, 22446397140, 22466229878, 22485481908, 22504153914, 22522246563, 22539760471, 22556696237,
  22573054470, 22588835761, 22604040742, 22618669965, 22632723868, 22646202933, 22659107622, 22671438921, 22683196798, 22694381687,
  22704994002, 22715034138, 22724502468, 22733399346, 22741725105, 22749480057, 22756664459, 22763278582, 22769322674, 22774796964,
  22779701659, 22784036943, 22787802943, 22790999800, 22793627633, 22795686539, 22797176592, 22798097805, 22798450206, 22798233800,
  22797448568, 22796094467, 22794171431, 22791679369, 22788618166, 22784987641, 22780787629, 22776017939, 22770678355, 22764768634,
  22758288507, 22751238188, 22743618289, 22735428362, 22726668019, 22717336756, 22707434039, 22696959395, 22685912231, 22674291923,
  22662098369, 22649330880, 22635988734, 22622071177, 22607577422, 22592506648, 22576858001, 22560630691, 22543823793, 22526436344,
  22508467345, 22489915865, 22470780828, 22451061119, 22430755692, 22409863351, 22388383191, 22366314042, 22343654575, 22320403417,
  22296559148, 22272120302, 22247085486, 22221453135, 22195221633, 22168389312, 22140954451, 22112915405, 22084270339, 22055017361,
  22025154519, 21994679999, 21963591826, 21931887659, 21899565404, 21866622826, 21833057487, 21798867114, 21764049096, 21728601044,
  21692520150, 21655803746, 21618449010, 21580453018, 21541812768, 21502525135, 21462586864, 21421994608, 21380744903, 21338834162,
  21296258680, 21253014586, 21209098008, 21164504774, 21119230551, 21073270836, 21026620943, 20979275992, 20931230899, 20882480355,
  20833018819, 20782840493, 20731939373, 20680309069, 20627942869, 20574833709, 20520974138, 20466356277, 20410971778, 20354811766,
  20297866802, 20240126736, 20181580655, 20122216763, 20062022223, 20000982971, 19939083433, 19876306176, 19812631382, 19748035211,
  19683054675, 19617688070, 19551933664, 19485789717, 19419316068, 19352539963, 19285366981, 19217795318, 19149818887, 19081440112,
  19012657134, 18943468072, 18873871027, 18803859691, 18733436515, 18662599538, 18591346779, 18519676235, 18447581362, 18375055530,
  18302105781, 18228739242, 18154935302, 18080687102, 18006011189, 17930900672, 17855358090, 17779405132, 17703006023, 17626153619,
  17548850412, 17471103829, 17392901665, 17314241490, 17235120836, 17155537225, 17075488137, 16994976127, 16913998645, 16832547938,
  16750621350, 16668221469, 16585345606, 16502001682, 16418176314, 16333850516, 16249032226, 16163718561, 16078000213, 15991702880,
  15904906844, 15817609090, 15729806563, 15641496164, 15552674752, 15463339142, 15373486105, 15283106462, 15192202798, 15100771741,
  15008809870, 14916313714, 14823279751, 14729698214, 14635571673, 14540896442, 14445668791, 14349884909, 14253534470, 14156620028,
  14059137616, 13961083173, 13862452587, 13763241679, 13663446200, 13563061830, 13462077250, 13360494928, 13258310321, 13155518805,
  13052115675, 12948096144, 12843543113, 12738524955, 12632860325, 12526558831, 12419600187, 12311978887, 12203704712, 12094756568,
  11985128655, 11874910083, 11763999653, 11652391177, 11540078372, 11427054793, 11313313877, 11198848939, 11083670268, 10967753694,
  10851092086, 10733678120, 10615522342, 10496599063, 10376900483, 10256437301, 10135182568, 10013185468, 9890399131, 9766795290,
  9642364928, 9517098756, 9390987266, 9264041555, 9136230699, 9007544403, 8877972112, 8747502932, 8616148158, 8483873762,
  8350667871, 8216518279, 8081446711, 7945423998, 7808384739, 7670369462, 7531351674, 7391294238, 7250222991, 7108077749,
  6964893911, 6820597055, 6675208355, 6528698990, 6381048106, 6232239762, 6082249650, 5931052257, 5778628647, 5624955145,
  5470007209, 5313761067, 5156184359, 4997272996, 4836971590, 4675248252, 4512069356, 4347399098, 4181199204, 4013429810,
  3844047268, 3673006050, 3500256705, 3325757660, 3149436911, 2971232502, 2791077225, 2608897354, 2424611963, 2238132351,
  2049359631, 1858187852, 1664485443, 1468110841, 1268901176, 1066665840, 861180879, 652172485, 439305297, 222151687,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 550 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 420 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 97492911 98248670 1000000 tailC_130_1024 420 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 276212632026 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    276212632026 * 755759 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 550, (runPrimalTours 550 130 1024 100 (gsInitList180 550)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 550) (b := 130) (epsP := 1024) (s_sub_b := 420) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 97492911) (bp := 98248670) (p := 755759) (q := 1000000)
    (D := 1000000000) (A := 276212632026) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 550 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 381) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 550 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 380) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 550 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 379) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 550 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 378) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 550 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 378) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 550 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 550 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 550 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 550 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 550 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 550 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 550 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 550 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 164019963 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 550 W14_D_FIN W14_EPS_172 (runCone 550 w14OuterCone c172_out) = 164019963 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 164019963 D24 (1327122 * 1327122) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 550 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 550 550 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 550 550 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 550, (gsSchedUQ24_180 550 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 550 w14OuterStages = (runPrimalTours 550 172 W14_EPS_172 23 (runPrimalTours 550 171 W14_EPS_172 2 (runPrimalTours 550 170 W14_EPS_172 3 (runPrimalTours 550 169 W14_EPS_172 3 (runPrimalTours 550 130 W14_EPS_PRE 100 (gsInitList180 550)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 550 w14OuterStages = (runPrimalTours 550 172 44000 23 (runPrimalTours 550 171 44000 2 (runPrimalTours 550 170 44000 3 (runPrimalTours 550 169 44000 3 (runPrimalTours 550 130 1024 100 (gsInitList180 550)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 550, (runPrimalTours 550 169 44000 3 (runPrimalTours 550 130 1024 100 (gsInitList180 550))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 550, (runPrimalTours 550 170 44000 3 (runPrimalTours 550 169 44000 3 (runPrimalTours 550 130 1024 100 (gsInitList180 550)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 550, (runPrimalTours 550 171 44000 2 (runPrimalTours 550 170 44000 3 (runPrimalTours 550 169 44000 3 (runPrimalTours 550 130 1024 100 (gsInitList180 550))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 550 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 550) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 550) (le_refl 550)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 550) (le_refl 550)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 164019963 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 550 W14_D_FIN W14_EPS_172
            (runCone 550 w14OuterCone (gsSchedUQ24_180 550 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 550 W14_D_FIN W14_EPS_172 (runCone 550 w14OuterCone c172_out) := hmono_n
      _ = 164019963 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((164019963 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1327122 * 1327122 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
