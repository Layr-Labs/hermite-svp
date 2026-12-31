import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 588` Hermite Multiplier (`gamma = 1848250 / 10000 = 184.825000`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x4 -> 170x3 -> 171x3 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `175134306` (`gamma_exact = 184.824929 <= 184.825000`).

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
def W14_GAMMA_NUM : Nat := 1848250
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 4 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 20 W14_EPS_172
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
[0, 1482696256, 2960340736, 4432933440, 5900474368, 7362963520, 8820400896, 10272786496, 11720120320, 13162402368,
  14599632640, 16031811136, 17458937856, 18881012800, 20298035968, 21710007360, 23116926976, 24518794816, 25915610880, 27307375168,
  28694087680, 30075748416, 31452357376, 32823914560, 34190419968, 35551873600, 36908275456, 38259625536, 39605923840, 40947170368,
  42283365120, 43614508096, 44940599296, 46261638720, 47577626368, 48888562240, 50194446336, 51495278656, 52791059200, 54081787968,
  55367464960, 56648090176, 57923663616, 59194185280, 60459655168, 61720073280, 62975439616, 64225754176, 65471016960, 66711227968,
  67946387200, 69176494656, 70401550336, 71621554240, 72836506368, 74046406720, 75251255296, 76451052096, 77645797120, 78835490368,
  80020131840, 81199721536, 82374259456, 83543745600, 84708179968, 85867562560, 87021893376, 88171172416, 89315399680, 90454575168,
  91588698880, 92717770816, 93841790976, 94960759360, 96074675968, 97183540800, 98287353856, 99386115136, 100479824640, 101568482368,
  102652088320, 103730642496, 104804144896, 105872595520, 106935994368, 107994341440, 109047636736, 110095880256, 111139072000, 112177211968,
  113210300160, 114238336576, 115261321216, 116279254080, 117292135168, 118299964480, 119302742016, 120300467776, 121293141760, 122280763968,
  123263334400, 124240853056, 125213319936, 126180735040, 127143098368, 128100409920, 129052669696, 129999877696, 130942033920, 131879138368,
  132811191040, 133738191936, 134660141056, 135577038400, 136488883968, 137395677760, 138297419776, 139194110016, 140085748480, 140972335168,
  141853870080, 142730353216, 143601784576, 144468164160, 145329491968, 146185768000, 147036992256, 147883164736, 148724285440, 149560354368,
  150391371520, 151217336896, 152038250496, 152854112320, 153664922368, 154470680640, 155271387136, 156067041856, 156857644800, 157643195968,
  158423695360, 159199142976, 159969538816, 160734882880, 161495175168, 162250415680, 163000604416, 163745741376, 164485826560, 165220859968,
  165950841600, 166675771456, 167395649536, 168110475840, 168820250368, 169524973120, 170224644096, 170919263296, 171608830720, 172293346368,
  172972810240, 173647222336, 174316582656, 174980891200, 175640147968, 176294352960, 176943506176, 177587607616, 178226657280, 178860655168,
  179489601280, 180113495616, 180732338176, 181346128960, 181954867968, 182558555200, 183157190656, 183750774336, 184339306240, 184922786368,
  185501214720, 186074591296, 186642916096, 187206189120, 187764410368, 188317579840, 188865697536, 189408763456, 189946777600, 190479739968,
  191007650560, 191530509376, 192048316416, 192561071680, 193068775168, 193571426880, 194069026816, 194561574976, 195049071360, 195531515968,
  196008908800, 196481249856, 196948539136, 197410776640, 197867962368, 198320096320, 198767178496, 199209208896, 199646187520, 200078114368,
  200504989440, 200926812736, 201343584256, 201755304000, 202161971968, 202563588160, 202960152576, 203351665216, 203738126080, 204119535168,
  204495892480, 204867198016, 205233451776, 205594653760, 205950803968, 206301902400, 206647949056, 206988943936, 207324887040, 207655778368,
  207981617920, 208302405696, 208618141696, 208928825920, 209234458368, 209535039040, 209830567936, 210121045056, 210406470400, 210686843968,
  210962165760, 211232435776, 211497654016, 211757820480, 212012935168, 212262998080, 212508009216, 212747968576, 212982876160, 213212731968,
  213437536000, 213657288256, 213871988736, 214081637440, 214286234368, 214485779520, 214680272896, 214869714496, 215054104320, 215233442368,
  215407728640, 215576963136, 215741145856, 215900276800, 216054355968, 216203383360, 216347358976, 216486282816, 216620154880, 216748975168,
  216872743680, 216991460416, 217105125376, 217213738560, 217317299968, 217415809600, 217509267456, 217597673536, 217681027840, 217759330368,
  217832581120, 217900780096, 217963927296, 218022022720, 218075066368, 218123058240, 218165998336, 218203886656, 218236723200, 218264507968,
  218287240960, 218304922176, 218317551616, 218325129280, 218327655168, 218325129280, 218317551616, 218304922176, 218287240960, 218264507968,
  218236723200, 218203886656, 218165998336, 218123058240, 218075066368, 218022022720, 217963927296, 217900780096, 217832581120, 217759330368,
  217681027840, 217597673536, 217509267456, 217415809600, 217317299968, 217213738560, 217105125376, 216991460416, 216872743680, 216748975168,
  216620154880, 216486282816, 216347358976, 216203383360, 216054355968, 215900276800, 215741145856, 215576963136, 215407728640, 215233442368,
  215054104320, 214869714496, 214680272896, 214485779520, 214286234368, 214081637440, 213871988736, 213657288256, 213437536000, 213212731968,
  212982876160, 212747968576, 212508009216, 212262998080, 212012935168, 211757820480, 211497654016, 211232435776, 210962165760, 210686843968,
  210406470400, 210121045056, 209830567936, 209535039040, 209234458368, 208928825920, 208618141696, 208302405696, 207981617920, 207655778368,
  207324887040, 206988943936, 206647949056, 206301902400, 205950803968, 205594653760, 205233451776, 204867198016, 204495892480, 204119535168,
  203738126080, 203351665216, 202960152576, 202563588160, 202161971968, 201755304000, 201343584256, 200926812736, 200504989440, 200078114368,
  199646187520, 199209208896, 198767178496, 198320096320, 197867962368, 197410776640, 196948539136, 196481249856, 196008908800, 195531515968,
  195049071360, 194561574976, 194069026816, 193571426880, 193068775168, 192561071680, 192048316416, 191530509376, 191007650560, 190479739968,
  189946777600, 189408763456, 188865697536, 188317579840, 187764410368, 187206189120, 186642916096, 186074591296, 185501214720, 184922786368,
  184339306240, 183750774336, 183157190656, 182558555200, 181954867968, 181346128960, 180732338176, 180113495616, 179489601280, 178860655168,
  178226657280, 177587607616, 176943506176, 176294352960, 175640147968, 174980891200, 174316582656, 173647222336, 172972810240, 172293346368,
  171608830720, 170919263296, 170224644096, 169524973120, 168820250368, 168110475840, 167395649536, 166675771456, 165950841600, 165220859968,
  164485826560, 163745741376, 163000604416, 162250415680, 161495175168, 160734882880, 159969538816, 159199142976, 158423695360, 157643195968,
  156857644800, 156067041856, 155271387136, 154470680640, 153664922368, 152854112320, 152038250496, 151217336896, 150391371520, 149560354368,
  148724285440, 147883164736, 147036992256, 146185768000, 145329491968, 144468164160, 143601784576, 142730353216, 141853870080, 140972335168,
  140085748480, 139194110016, 138297419776, 137395677760, 136488883968, 135577038400, 134660141056, 133738191936, 132811191040, 131879138368,
  130942033920, 129999877696, 129052669696, 128100409920, 127143098368, 126180735040, 125213319936, 124240853056, 123263334400, 122280763968,
  121293141760, 120300467776, 119302742016, 118299964480, 117292135168, 116279254080, 115261321216, 114238336576, 113210300160, 112177211968,
  111139072000, 110095880256, 109047636736, 107994341440, 106935994368, 105872595520, 104804144896, 103730642496, 102652088320, 101568482368,
  100479824640, 99386115136, 98287353856, 97183540800, 96074675968, 94960759360, 93841790976, 92717770816, 91588698880, 90454575168,
  89315399680, 88171172416, 87021893376, 85867562560, 84708179968, 83543745600, 82374259456, 81199721536, 80020131840, 78835490368,
  77645797120, 76451052096, 75251255296, 74046406720, 72836506368, 71621554240, 70401550336, 69176494656, 67946387200, 66711227968,
  65471016960, 64225754176, 62975439616, 61720073280, 60459655168, 59194185280, 57923663616, 56648090176, 55367464960, 54081787968,
  52791059200, 51495278656, 50194446336, 48888562240, 47577626368, 46261638720, 44940599296, 43614508096, 42283365120, 40947170368,
  39605923840, 38259625536, 36908275456, 35551873600, 34190419968, 32823914560, 31452357376, 30075748416, 28694087680, 27307375168,
  25915610880, 24518794816, 23116926976, 21710007360, 20298035968, 18881012800, 17458937856, 16031811136, 14599632640, 13162402368,
  11720120320, 10272786496, 8820400896, 7362963520, 5900474368, 4432933440, 2960340736, 1482696256, 0]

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
[0, 212144616, 423569650, 634275101, 844260970, 1053527257, 1262073962, 1469901085, 1677008628, 1883396592,
  2089064978, 2294013788, 2498243024, 2701752688, 2904542783, 3106613312, 3307964277, 3508595682, 3708507531, 3907699828,
  4106172577, 4303925782, 4500959448, 4697273581, 4892868185, 5087743266, 5281898830, 5475334883, 5668051431, 5860048481,
  6051326039, 6241884113, 6431722709, 6620841835, 6809241498, 6996921706, 7183882466, 7370123786, 7555645674, 7740448139,
  7924531188, 8107894829, 8290539071, 8472463921, 8653669387, 8834155478, 9013922201, 9192969564, 9371297575, 9548906241,
  9725795569, 9901965566, 10077416239, 10252147594, 10426159636, 10599452371, 10772025804, 10943879940, 11115014782, 11285430333,
  11455126596, 11624103572, 11792361262, 11959899666, 12126718783, 12292818612, 12458199148, 12622860388, 12786802325, 12950024953,
  13112528263, 13274312244, 13435376885, 13595722172, 13755348089, 13914254621, 14072441750, 14229909457, 14386657723, 14542686527,
  14697995849, 14852585667, 15006455959, 15159606703, 15312037877, 15463749458, 15614741424, 15765013752, 15914566421, 16063399408,
  16211512692, 16358906251, 16505580065, 16651534114, 16796768379, 16941282841, 17085077483, 17228152287, 17370507237, 17512142319,
  17653057518, 17793252821, 17932728217, 18071483695, 18209519245, 18346834859, 18483430530, 18619306252, 18754462021, 18888897834,
  19022613689, 19155609585, 19287885524, 19419441509, 19550277543, 19680393632, 19809789783, 19938466005, 20066422308, 20193658704,
  20320175206, 20445971828, 20571048587, 20695405500, 20819042587, 20941959868, 21064157365, 21185635101, 21306393100, 21426431389,
  21545749994, 21664348944, 21782228268, 21899387997, 22015828162, 22131548796, 22246549933, 22360831607, 22474393853, 22587236708,
  22699360208, 22810764391, 22921449295, 23031414958, 23140661419, 23249188718, 23356996895, 23464085989, 23570456040, 23676107088,
  23781039173, 23885252335, 23988746613, 24091522046, 24193578672, 24294916529, 24395535654, 24495436083, 24594617852, 24693080995,
  24790825544, 24887851531, 24984158987, 25079747939, 25174618414, 25268770436, 25362204028, 25454919211, 25546916001, 25638194414,
  25728754462, 25818596154, 25907719497, 25996124492, 26083811139, 26170779433, 26257029365, 26342560921, 26427374084, 26511468831,
  26594845135, 26677502962, 26759442273, 26840663024, 26921165164, 27000948634, 27080013370, 27158359300, 27235986344, 27312894414,
  27389083412, 27464553233, 27539303760, 27613334867, 27686646417, 27759238261, 27831110237, 27902262171, 27972693874, 28042405143,
  28111395756, 28179665476, 28247214082, 28314041373, 28380147163, 28445531285, 28510193585, 28574133928, 28637352197, 28699848287,
  28761622107, 28822673581, 28883002646, 28942609255, 29001493372, 29059654975, 29117094053, 29173810609, 29229804657, 29285076221,
  29339625338, 29393452054, 29446556426, 29498938521, 29550598414, 29601536190, 29651751943, 29701245775, 29750017796, 29798068124,
  29845396883, 29892004205, 29937890228, 29983055097, 30027498962, 30071221980, 30114224311, 30156506121, 30198067580, 30238908862,
  30279030146, 30318431612, 30357113451, 30395075864, 30432319055, 30468843229, 30504648591, 30539735347, 30574103703, 30607753865,
  30640686039, 30672900434, 30704397258, 30735176716, 30765239013, 30794584349, 30823212922, 30851124926, 30878320553, 30904799991,
  30930563422, 30955611024, 30979942971, 31003559431, 31026460566, 31048646532, 31070117479, 31090873553, 31110914893, 31130241631,
  31148853888, 31166751779, 31183935407, 31200404867, 31216160245, 31231201615, 31245529040, 31259142571, 31272042248, 31284228099,
  31295700138, 31306458366, 31316502771, 31325833327, 31334449992, 31342352707, 31349541399, 31356015976, 31361776329, 31366822331,
  31371153836, 31374770679, 31377672673, 31379859611, 31381331264, 31382087380, 31382127684, 31381451876, 31380059631, 31377950596,
  31375124391, 31371580609, 31367318811, 31362338529, 31356639264, 31350220481, 31343081611, 31335222048, 31326641147, 31317338224,
  31307312552, 31296563359, 31285089829, 31272891096, 31259966243, 31246314299, 31231934236, 31216824964, 31200985330, 31184414111,
  31167110012, 31149071658, 31130297589, 31110786255, 31090536004, 31069545075, 31047811587, 31025333522, 31002108712, 30978134812,
  30953409267, 30927934201, 30901711781, 30874744055, 30847032909, 30818580276, 30789388053, 30759458818, 30728793789, 30697394793,
  30665263619, 30632402019, 30598811708, 30564494363, 30529451625, 30493685096, 30457196295, 30419986751, 30382057954, 30343411356,
  30304048372, 30263970379, 30223178668, 30181674539, 30139459256, 30096534042, 30052900083, 30008558476, 29963510329, 29917756711,
  29871298652, 29824137143, 29776273133, 29727707534, 29678441216, 29628474955, 29577809541, 29526445723, 29474384208, 29421625662,
  29368170709, 29314020605, 29259177124, 29203640631, 29147411561, 29090490190, 29032876751, 28974571549, 28915574725, 28855886374,
  28795507276, 28734437427, 28672676775, 28610225221, 28547082615, 28483248760, 28418723409, 28353506395, 28287597366, 28220995920,
  28153701600, 28085714034, 28017032657, 27947656846, 27877586066, 27806819580, 27735357034, 27663197716, 27590340703, 27516785010,
  27442529587, 27367573320, 27291915189, 27215553943, 27138488263, 27060716758, 26982237964, 26903050516, 26823152798, 26742543114,
  26661219689, 26579180927, 26496425021, 26412949676, 26328752925, 26243832612, 26158186314, 26071811825, 25984706492, 25896867956,
  25808293304, 25718979808, 25628924539, 25538124432, 25446576321, 25354276880, 25261222610, 25167409896, 25072834968, 24977493896,
  24881382598, 24784496776, 24686832133, 24588383979, 24489147416, 24389117325, 24288288352, 24186654890, 24084211070, 23980950732,
  23876867414, 23771954325, 23666204407, 23559610104, 23452163442, 23343855992, 23234678826, 23124622463, 23013676816, 22901831115,
  22789073863, 22675392642, 22560774046, 22445203524, 22328665179, 22211141525, 22092613121, 21973058123, 21852451620, 21730763916,
  21608600563, 21485969485, 21362857301, 21239245028, 21115140607, 20990541157, 20865537374, 20739954958, 20613874194, 20487292071,
  20360205535, 20232611492, 20104506803, 19975888287, 19846752717, 19717090918, 19586905478, 19456193029, 19324950153, 19193173383,
  19060859200, 18927997841, 18794591879, 18660637633, 18526131377, 18391069303, 18255441089, 18119249294, 17982489954, 17845159013,
  17707252363, 17568765829, 17429695167, 17290036062, 17149777199, 17008921051, 16867463080, 16725398667, 16582723113, 16439431635,
  16295607140, 16151318007, 16006382896, 15860811420, 15714583300, 15567693036, 15420150415, 15271934349, 15123039044, 14973553617,
  14823376876, 14672502640, 14520924633, 14368636418, 14215631439, 14061903018, 13907461453, 13752282582, 13596359283, 13439684239,
  13282268006, 13124084904, 12965127142, 12805405429, 12644892827, 12483638529, 12321595676, 12158736012, 11995050532, 11830529959,
  11665164796, 11498966153, 11331903118, 11163965411, 10995142490, 10825423476, 10654819679, 10483297086, 10310843841, 10137447755,
  9963130570, 9787863135, 9611580068, 9434321918, 9256062211, 9076763833, 8896452643, 8715068481, 8532646772, 8349113119,
  8164488724, 7978744795, 7791860509, 7603819957, 7414598865, 7224171755, 7032519731, 6839619158, 6645445536, 6449975141,
  6253175663, 6055043064, 5855522014, 5654580684, 5452185516, 5248300776, 5042888269, 4835908215, 4627317060, 4417069377,
  4205115829, 3991414968, 3775894932, 3558493921, 3339144907, 3117774369, 2894301617, 2668638225, 2440685632, 2210338278,
  1977465068, 1741925038, 1503556084, 1262168622, 1017540130, 769398948, 517413297, 261162711, 0]

private def eVec130 : List Nat :=
[0, 7512128, 15005045, 22478576, 29932545, 37366778, 44781105, 52175352, 59549349, 66902928,
  74235919, 81548156, 88839472, 96109702, 103358682, 110586248, 117792239, 124976494, 132138852, 139279156,
  146397247, 153492968, 160566165, 167616682, 174644366, 181649064, 188630626, 195588901, 202523740, 209434994,
  216322518, 223186164, 230025789, 236841248, 243632399, 250399100, 257141211, 263858593, 270551106, 277218614,
  283860982, 290478072, 297069753, 303635891, 310176354, 316691012, 323179734, 329642393, 336078862, 342489013,
  348872722, 355229864, 361560318, 367863959, 374140669, 380390326, 386612813, 392808012, 398975805, 405116079,
  411228719, 417313610, 423370642, 429399703, 435400684, 441373474, 447317967, 453234056, 459121635, 464980599,
  470810845, 476612271, 482384774, 488128256, 493842616, 499527757, 505183582, 510809994, 516406899, 521974203,
  527511814, 533019640, 538497591, 543945578, 549363512, 554751306, 560108876, 565436136, 570733003, 575999394,
  581235228, 586440425, 591614906, 596758594, 601871412, 606953284, 612004137, 617023896, 622012491, 626969850,
  631895903, 636790583, 641653822, 646485553, 651285712, 656054234, 660791058, 665496121, 670169364, 674810726,
  679420151, 683997580, 688542959, 693056232, 697537346, 701986249, 706402889, 710787217, 715139183, 719458740,
  723745841, 728000441, 732222494, 736411959, 740568792, 744692952, 748784400, 752843097, 756869005, 760862088,
  764822309, 768749634, 772644031, 776505466, 780333909, 784129329, 787891697, 791620986, 795317168, 798980218,
  802610111, 806206823, 809770331, 813300614, 816797651, 820261422, 823691909, 827089094, 830452961, 833783494,
  837080679, 840344502, 843574951, 846772014, 849935680, 853065940, 856162785, 859226208, 862256202, 865252761,
  868215881, 871145557, 874041787, 876904568, 879733901, 882529783, 885292218, 888021205, 890716748, 893378850,
  896007515, 898602750, 901164560, 903692951, 906187933, 908649514, 911077702, 913472510, 915833948, 918162028,
  920456763, 922718168, 924946256, 927141044, 929302547, 931430782, 933525768, 935587523, 937616066, 939611417,
  941573598, 943502630, 945398536, 947261339, 949091063, 950887733, 952651373, 954382011, 956079672, 957744386,
  959376179, 960975082, 962541124, 964074337, 965574755, 967042413, 968477348, 969879595, 971249196, 972586190,
  973890618, 975162524, 976401952, 977608947, 978783557, 979925828, 981035810, 982113553, 983159108, 984172529,
  985153868, 986103180, 987020521, 987905948, 988759518, 989581290, 990371324, 991129680, 991856421, 992551609,
  993215306, 993847579, 994448491, 995018109, 995556500, 996063732, 996539873, 996984993, 997399161, 997782449,
  998134928, 998456671, 998747750, 999008240, 999238215, 999437749, 999606919, 999745802, 999854473, 999933011,
  999981494, 1000000000, 999988609, 999947402, 999876458, 999775858, 999645684, 999486018, 999296942, 999078539,
  998830893, 998554088, 998248207, 997913336, 997549560, 997156964, 996735634, 996285657, 995807119, 995300107,
  994764710, 994201013, 993609107, 992989078, 992341017, 991665011, 990961150, 990229524, 989470222, 988683335,
  987868953, 987027167, 986158067, 985261744, 984338291, 983387797, 982410356, 981406058, 980374997, 979317263,
  978232951, 977122151, 975984957, 974821461, 973631758, 972415939, 971174097, 969906328, 968612722, 967293375,
  965948380, 964577831, 963181820, 961760443, 960313793, 958841964, 957345050, 955823145, 954276344, 952704740,
  951108427, 949487500, 947842053, 946172180, 944477975, 942759532, 941016946, 939250311, 937459721, 935645270,
  933807053, 931945162, 930059693, 928150738, 926218393, 924262751, 922283906, 920281951, 918256981, 916209088,
  914138366, 912044992, 909929138, 907790979, 905630686, 903448428, 901244375, 899018695, 896771553, 894503116,
  892213546, 889903007, 887571660, 885219664, 882847179, 880454362, 878041369, 875608356, 873155477, 870682885,
  868190731, 865679166, 863148338, 860598397, 858029489, 855441760, 852835355, 850210418, 847567090, 844905515,
  842225831, 839528178, 836812695, 834079519, 831328785, 828560629, 825775185, 822972586, 820152963, 817316448,
  814463171, 811593260, 808706844, 805804049, 802885002, 799949827, 796998649, 794031590, 791048774, 788050320,
  785036350, 782006982, 778962335, 775902528, 772827675, 769737893, 766633297, 763514001, 760380118, 757231760,
  754069039, 750892064, 747700946, 744495793, 741276713, 738043814, 734797202, 731536982, 728263259, 724976136,
  721675718, 718362106, 715035401, 711695704, 708343116, 704977735, 701599660, 698208989, 694805818, 691390243,
  687962360, 684522264, 681070049, 677605807, 674129632, 670641615, 667141847, 663630418, 660107419, 656572938,
  653027064, 649469884, 645901485, 642321953, 638731375, 635129835, 631517417, 627894206, 624260284, 620615733,
  616960635, 613295072, 609619124, 605932870, 602236391, 598529765, 594813069, 591086381, 587349779, 583603338,
  579847134, 576081242, 572305737, 568520693, 564726182, 560922279, 557109054, 553286580, 549454929, 545614169,
  541764373, 537905608, 534037945, 530161451, 526276194, 522382243, 518479663, 514568521, 510648884, 506720816,
  502792748, 498864680, 494936612, 491008544, 487080476, 483152408, 479224340, 475296272, 471368204, 467440136,
  463512068, 459584000, 455655932, 451727864, 447799796, 443871728, 439943660, 436015592, 432087524, 428159456,
  424231388, 420303320, 416375252, 412447184, 408519116, 404591048, 400662980, 396734912, 392806844, 388878776,
  384950708, 381022640, 377094572, 373166504, 369238436, 365310368, 361382300, 357454232, 353526164, 349598096,
  345670028, 341741960, 337813892, 333885824, 329957756, 326029688, 322101620, 318173552, 314245484, 310317416,
  306389348, 302461280, 298533212, 294605144, 290677076, 286749008, 282820940, 278892872, 274964804, 271036736,
  267108668, 263180600, 259252532, 255324464, 251396396, 247468328, 243540260, 239612192, 235684124, 231756056,
  227827988, 223899920, 219971852, 216043784, 212115716, 208187648, 204259580, 200331512, 196403444, 192475376,
  188547308, 184619240, 180691172, 176763104, 172835036, 168906967, 164978898, 161050829, 157122760, 153194691,
  149266622, 145338553, 141410484, 137482415, 133554346, 129626277, 125698208, 121770139, 117842070, 113914001,
  109985932, 106057863, 102129794, 98201725, 94273656, 90345587, 86417518, 82489449, 78561380, 74633311,
  70705242, 66777173, 62849104, 58921035, 54992966, 51064897, 47136828, 43208759, 39280690, 35352621,
  31424552, 27496483, 23568414, 19640345, 15712276, 11784207, 7856138, 3928069, 0]

private def u130 : List Nat :=
[0, 212144617, 423569651, 634275102, 844260971, 1053527258, 1262073963, 1469901086, 1677008629, 1883396593,
  2089064979, 2294013789, 2498243025, 2701752689, 2904542784, 3106613313, 3307964278, 3508595683, 3708507533, 3907699830,
  4106172579, 4303925784, 4500959450, 4697273583, 4892868187, 5087743268, 5281898832, 5475334885, 5668051433, 5860048483,
  6051326041, 6241884115, 6431722711, 6620841837, 6809241500, 6996921709, 7183882469, 7370123789, 7555645677, 7740448142,
  7924531191, 8107894832, 8290539074, 8472463924, 8653669390, 8834155481, 9013922204, 9192969567, 9371297578, 9548906244,
  9725795572, 9901965569, 10077416242, 10252147597, 10426159639, 10599452375, 10772025808, 10943879944, 11115014786, 11285430337,
  11455126600, 11624103576, 11792361266, 11959899670, 12126718787, 12292818616, 12458199152, 12622860392, 12786802329, 12950024957,
  13112528267, 13274312248, 13435376889, 13595722176, 13755348093, 13914254625, 14072441755, 14229909462, 14386657728, 14542686532,
  14697995854, 14852585672, 15006455964, 15159606708, 15312037882, 15463749463, 15614741429, 15765013757, 15914566426, 16063399413,
  16211512697, 16358906256, 16505580070, 16651534119, 16796768384, 16941282846, 17085077488, 17228152292, 17370507242, 17512142325,
  17653057524, 17793252827, 17932728223, 18071483701, 18209519251, 18346834865, 18483430536, 18619306258, 18754462027, 18888897840,
  19022613695, 19155609591, 19287885530, 19419441515, 19550277549, 19680393638, 19809789789, 19938466011, 20066422314, 20193658710,
  20320175212, 20445971834, 20571048593, 20695405506, 20819042593, 20941959874, 21064157371, 21185635108, 21306393107, 21426431396,
  21545750001, 21664348951, 21782228275, 21899388004, 22015828169, 22131548803, 22246549940, 22360831614, 22474393860, 22587236715,
  22699360215, 22810764398, 22921449302, 23031414965, 23140661426, 23249188725, 23356996902, 23464085996, 23570456047, 23676107095,
  23781039180, 23885252342, 23988746620, 24091522053, 24193578679, 24294916536, 24395535661, 24495436090, 24594617859, 24693081002,
  24790825551, 24887851538, 24984158994, 25079747947, 25174618422, 25268770444, 25362204036, 25454919219, 25546916009, 25638194422,
  25728754470, 25818596162, 25907719505, 25996124500, 26083811147, 26170779441, 26257029373, 26342560929, 26427374092, 26511468839,
  26594845143, 26677502970, 26759442281, 26840663032, 26921165172, 27000948642, 27080013378, 27158359308, 27235986352, 27312894422,
  27389083420, 27464553241, 27539303768, 27613334875, 27686646425, 27759238269, 27831110245, 27902262179, 27972693882, 28042405151,
  28111395764, 28179665484, 28247214090, 28314041381, 28380147171, 28445531293, 28510193593, 28574133936, 28637352205, 28699848295,
  28761622115, 28822673589, 28883002654, 28942609263, 29001493380, 29059654983, 29117094061, 29173810617, 29229804665, 29285076229,
  29339625346, 29393452062, 29446556434, 29498938529, 29550598422, 29601536198, 29651751951, 29701245783, 29750017804, 29798068132,
  29845396891, 29892004213, 29937890236, 29983055105, 30027498970, 30071221988, 30114224319, 30156506129, 30198067588, 30238908870,
  30279030154, 30318431620, 30357113459, 30395075872, 30432319063, 30468843237, 30504648599, 30539735355, 30574103711, 30607753873,
  30640686047, 30672900442, 30704397266, 30735176724, 30765239021, 30794584357, 30823212930, 30851124934, 30878320561, 30904799999,
  30930563430, 30955611032, 30979942979, 31003559439, 31026460574, 31048646540, 31070117487, 31090873561, 31110914901, 31130241639,
  31148853896, 31166751787, 31183935415, 31200404875, 31216160253, 31231201623, 31245529048, 31259142579, 31272042256, 31284228107,
  31295700146, 31306458374, 31316502779, 31325833335, 31334450000, 31342352715, 31349541407, 31356015984, 31361776337, 31366822339,
  31371153844, 31374770687, 31377672681, 31379859619, 31381331272, 31382087388, 31382127692, 31381451884, 31380059639, 31377950604,
  31375124399, 31371580617, 31367318819, 31362338537, 31356639272, 31350220489, 31343081619, 31335222056, 31326641155, 31317338232,
  31307312560, 31296563367, 31285089837, 31272891104, 31259966251, 31246314307, 31231934244, 31216824972, 31200985338, 31184414119,
  31167110020, 31149071666, 31130297597, 31110786263, 31090536012, 31069545083, 31047811595, 31025333530, 31002108720, 30978134820,
  30953409275, 30927934209, 30901711789, 30874744063, 30847032917, 30818580284, 30789388061, 30759458826, 30728793797, 30697394801,
  30665263627, 30632402027, 30598811716, 30564494371, 30529451633, 30493685104, 30457196303, 30419986759, 30382057961, 30343411363,
  30304048379, 30263970386, 30223178675, 30181674546, 30139459263, 30096534049, 30052900090, 30008558483, 29963510336, 29917756718,
  29871298659, 29824137150, 29776273140, 29727707541, 29678441223, 29628474962, 29577809548, 29526445730, 29474384215, 29421625669,
  29368170716, 29314020612, 29259177131, 29203640638, 29147411568, 29090490197, 29032876758, 28974571556, 28915574732, 28855886381,
  28795507283, 28734437434, 28672676782, 28610225228, 28547082622, 28483248767, 28418723416, 28353506402, 28287597373, 28220995927,
  28153701607, 28085714041, 28017032663, 27947656852, 27877586072, 27806819586, 27735357040, 27663197722, 27590340709, 27516785016,
  27442529593, 27367573326, 27291915195, 27215553949, 27138488269, 27060716764, 26982237970, 26903050522, 26823152804, 26742543120,
  26661219695, 26579180933, 26496425027, 26412949682, 26328752931, 26243832618, 26158186320, 26071811831, 25984706498, 25896867962,
  25808293310, 25718979814, 25628924545, 25538124438, 25446576327, 25354276886, 25261222616, 25167409902, 25072834973, 24977493901,
  24881382603, 24784496781, 24686832138, 24588383984, 24489147421, 24389117330, 24288288357, 24186654895, 24084211075, 23980950737,
  23876867419, 23771954330, 23666204412, 23559610109, 23452163447, 23343855997, 23234678831, 23124622468, 23013676821, 22901831120,
  22789073868, 22675392647, 22560774051, 22445203529, 22328665184, 22211141530, 22092613126, 21973058128, 21852451625, 21730763921,
  21608600568, 21485969489, 21362857305, 21239245032, 21115140611, 20990541161, 20865537378, 20739954962, 20613874198, 20487292075,
  20360205539, 20232611496, 20104506807, 19975888291, 19846752721, 19717090922, 19586905482, 19456193033, 19324950157, 19193173387,
  19060859204, 18927997845, 18794591883, 18660637637, 18526131381, 18391069307, 18255441093, 18119249298, 17982489958, 17845159017,
  17707252367, 17568765833, 17429695171, 17290036065, 17149777202, 17008921054, 16867463083, 16725398670, 16582723116, 16439431638,
  16295607143, 16151318010, 16006382899, 15860811423, 15714583303, 15567693039, 15420150418, 15271934352, 15123039047, 14973553620,
  14823376879, 14672502643, 14520924636, 14368636421, 14215631442, 14061903021, 13907461456, 13752282585, 13596359286, 13439684242,
  13282268009, 13124084907, 12965127145, 12805405432, 12644892830, 12483638531, 12321595678, 12158736014, 11995050534, 11830529961,
  11665164798, 11498966155, 11331903120, 11163965413, 10995142492, 10825423478, 10654819681, 10483297088, 10310843843, 10137447757,
  9963130572, 9787863137, 9611580070, 9434321920, 9256062213, 9076763835, 8896452645, 8715068483, 8532646774, 8349113121,
  8164488726, 7978744797, 7791860511, 7603819959, 7414598867, 7224171757, 7032519733, 6839619159, 6645445537, 6449975142,
  6253175664, 6055043065, 5855522015, 5654580685, 5452185517, 5248300777, 5042888270, 4835908216, 4627317061, 4417069378,
  4205115830, 3991414969, 3775894933, 3558493922, 3339144908, 3117774370, 2894301618, 2668638226, 2440685633, 2210338279,
  1977465069, 1741925039, 1503556085, 1262168623, 1017540131, 769398949, 517413298, 261162712, 0]

private def c169_out : List Nat :=
[0, 186375535, 372122589, 557240999, 741730604, 925591245, 1108822766, 1291425011, 1473397826, 1654741059,
  1835454560, 2015538180, 2194991773, 2373815193, 2552008295, 2729570938, 2906502980, 3082804282, 3258474706, 3433514115,
  3607922373, 3781699346, 3954844901, 4127358907, 4299241232, 4470491747, 4641110323, 4811096833, 4980451150, 5149173148,
  5317262702, 5484719688, 5651543983, 5817735464, 5983294008, 6148219494, 6312511801, 6476170808, 6639196394, 6801588440,
  6963346825, 7124471430, 7284962135, 7444818820, 7604041365, 7762629650, 7920583555, 8077902960, 8234587744, 8390637785,
  8546052960, 8700833148, 8854978224, 9008488064, 9161362543, 9313601534, 9465204909, 9616172539, 9766504294, 9916200041,
  10065259647, 10213682976, 10361469890, 10508620250, 10655133914, 10801010737, 10946250572, 11090853270, 11234818678, 11378146640,
  11520836997, 11662889587, 11804304243, 11945080794, 12085219066, 12224718880, 12363580052, 12501802392, 12639385706, 12776329794,
  12912634448, 13048299456, 13183324596, 13317709640, 13451454351, 13584558502, 13717021882, 13848844293, 13980025549, 14110565473,
  14240463899, 14369720671, 14498335645, 14626308685, 14753639665, 14880328469, 15006374991, 15131779133, 15256540807, 15380659933,
  15504136440, 15626970266, 15749161357, 15870709666, 15991615156, 16111877797, 16231497566, 16350474447, 16468808433, 16586499525,
  16703547730, 16819953063, 16935715544, 17050835201, 17165312067, 17279146182, 17392337592, 17504886348, 17616792507, 17728056131,
  17838677289, 17948656054, 18057992504, 18166686722, 18274738797, 18382148821, 18488916892, 18595043111, 18700527584, 18805370420,
  18909571735, 19013131646, 19116050274, 19218327744, 19319964183, 19420959721, 19521314492, 19621028633, 19720102283, 19818535583,
  19916328678, 20013481713, 20109994837, 20205868201, 20301101956, 20395696256, 20489651256, 20582967112, 20675643982, 20767682024,
  20859081398, 20949842263, 21039964780, 21129449110, 21218295414, 21306503854, 21394074591, 21481007786, 21567303600, 21652962192,
  21737983722, 21822368349, 21906116230, 21989227522, 22071702382, 22153540973, 22234743455, 22315309987, 22395240723, 22474535817,
  22553195418, 22631219674, 22708608729, 22785362727, 22861481807, 22936966106, 23011815757, 23086030887, 23159611619, 23232558073,
  23304870363, 23376548599, 23447592886, 23518003323, 23587780004, 23656923018, 23725432447, 23793308369, 23860550853, 23927159966,
  23993135767, 24058478308, 24123187635, 24187263785, 24250706787, 24313516664, 24375693429, 24437237088, 24498147637, 24558425062,
  24618069343, 24677080447, 24735458334, 24793202951, 24850314237, 24906792120, 24962636516, 25017847330, 25072424454, 25126367769,
  25179677142, 25232352427, 25284393467, 25335800088, 25386572103, 25436709310, 25486211491, 25535078414, 25583309829, 25630905470,
  25677865052, 25724188274, 25769874815, 25814924334, 25859336470, 25903110843, 25946247051, 25988744668, 26030603245, 26071822309,
  26112401361, 26152339875, 26191637297, 26230293045, 26268306506, 26305677036, 26342403956, 26378486552, 26413924074, 26448715731,
  26482860690, 26516358076, 26549206964, 26581406380, 26612955295, 26643852623, 26674097212, 26703687842, 26732623216, 26760901952,
  26788522572, 26815483488, 26841782981, 26867422659, 26892404475, 26916730532, 26940402362, 26963421478, 26985789346, 27007507439,
  27028577210, 27049000093, 27068777501, 27087910803, 27106401372, 27124250563, 27141459711, 27158030132, 27173963094, 27189259818,
  27203921561, 27217949614, 27231345139, 27244109250, 27256243152, 27267748002, 27278624966, 27288875331, 27298500165, 27307500487,
  27315877325, 27323631744, 27330764732, 27337277256, 27343170262, 27348444677, 27353101407, 27357141367, 27360565453, 27363374509,
  27365569358, 27367150834, 27368119750, 27368476961, 27368223238, 27367359234, 27365885647, 27363803153, 27361112959, 27357815236,
  27353910628, 27349399757, 27344283223, 27338561606, 27332235461, 27325305324, 27317771706, 27309635063, 27300895861, 27291554546,
  27281611540, 27271067241, 27259922025, 27248176208, 27235830118, 27222884061, 27209338319, 27195193148, 27180448743, 27165105312,
  27149163039, 27132622083, 27115482577, 27097744629, 27079408321, 27060473709, 27040940782, 27020809543, 27000079969, 26978752009,
  26956825584, 26934300589, 26911177409, 26887456830, 26863138563, 26838222376, 26812707918, 26786594808, 26759882726, 26732571227,
  26704659836, 26676148608, 26647036999, 26617324430, 26587010290, 26556093932, 26524574676, 26492451805, 26459724667, 26426392471,
  26392454389, 26357909555, 26322757169, 26286996285, 26250625915, 26213645142, 26176052894, 26137848397, 26099030603, 26059598304,
  26019550246, 25978885126, 25937601594, 25895698373, 25853174010, 25810027001, 25766255787, 25721858755, 25676834368, 25631180896,
  25584896550, 25537979479, 25490427971, 25442240152, 25393413773, 25343946836, 25293837200, 25243082516, 25191680602, 25139628933,
  25086925208, 25033566699, 24979550821, 24924874831, 24869535882, 24813531047, 24756857274, 24699511377, 24641490077, 24582789976,
  24523407548, 24463339150, 24402580967, 24341129184, 24278979679, 24216128168, 24152570191, 24088301104, 24023316064, 23957610020,
  23891177693, 23824013566, 23756111862, 23687466592, 23618071377, 23547919508, 23477003919, 23405317149, 23332851302, 23259598005,
  23185548349, 23110692850, 23035021302, 22958522723, 22881185230, 22802995884, 22723940497, 22644003345, 22563166813, 22481410858,
  22398711347, 22315622295, 22232203541, 22148482331, 22064364243, 21979847475, 21894925938, 21809602058, 21723873975, 21637739808,
  21551197658, 21464241216, 21376872934, 21289090852, 21200892987, 21112277338, 21023237360, 20933766422, 20843871568, 20753559924,
  20662810878, 20571617572, 20479996554, 20387940931, 20295453243, 20202555180, 20109210966, 20015413457, 19921165145, 19826473457,
  19731326188, 19635720908, 19539655149, 19443126433, 19346132240, 19248675124, 19150752537, 19052356725, 18953485032, 18854140046,
  18754319078, 18654030049, 18553259576, 18451988673, 18350225278, 18247966508, 18145303055, 18042060616, 17938319475, 17834076616,
  17729328983, 17624073479, 17518306962, 17412026247, 17305228105, 17197903357, 17090054587, 16981678424, 16872771448, 16763330187,
  16653351118, 16542824476, 16431752829, 16320132492, 16207959736, 16095230749, 15981935204, 15868075657, 15753648140, 15638648592,
  15523072901, 15406916887, 15290176303, 15172846828, 15054917142, 14936389714, 14817260001, 14697523380, 14577175145, 14456210509,
  14334712373, 14212749110, 14090139375, 13966892776, 13842989027, 13718422622, 13593203342, 13467310093, 13340737075, 13213573398,
  13085717863, 12957164282, 12827906372, 12697937688, 12567251667, 12435841623, 12303717847, 12170856167, 12037249454, 11902890383,
  11767789500, 11631921116, 11495277431, 11357869143, 11219669305, 11080727100, 10940995657, 10800446711, 10659071244, 10516859967,
  10373803372, 10229912556, 10085156594, 9939525192, 9793007796, 9645593510, 9497293631, 9348074129, 9197923132, 9046828435,
  8894811762, 8741843944, 8587859580, 8432899198, 8276936305, 8119933764, 7961917412, 7802827064, 7642698120, 7481456158,
  7319122352, 7155667882, 6991071893, 6825318444, 6658383227, 6490240729, 6320872014, 6150253407, 5978360365, 5805169118,
  5630647305, 5454790837, 5277544326, 5098875882, 4918751881, 4737136517, 4553991518, 4369277019, 4182949372, 3994963049,
  3805268598, 3613824447, 3420558593, 3225409078, 3028308696, 2829183719, 2627953223, 2424528506, 2218810681, 2010693797,
  1800046283, 1586726576, 1370571806, 1151391365, 928961299, 703007800, 473195507, 239096792, 0]

private def c170_out : List Nat :=
[0, 179410160, 358214267, 536412289, 714004195, 890989954, 1067369537, 1243142915, 1418310060, 1592870944,
  1766825540, 1940173822, 2112915764, 2285051341, 2456580527, 2627503299, 2797819631, 2967529501, 3136632884, 3305129758,
  3473020099, 3640303884, 3806981091, 3973051697, 4138515679, 4303373015, 4467623682, 4631267657, 4794304917, 4956735439,
  5118559199, 5279776173, 5440386337, 5600389666, 5759786135, 5918575718, 6076758388, 6234334118, 6391302880, 6547664645,
  6703419383, 6858567064, 7013107655, 7167041123, 7320367434, 7473086553, 7625198442, 7776703062, 7927600373, 8077890334,
  8227572900, 8376648026, 8525115665, 8672975767, 8820228280, 8966873150, 9112910320, 9258339732, 9403161323, 9547375029,
  9690980782, 9833978511, 9976368142, 10118149598, 10259322798, 10399887658, 10539844088, 10679191996, 10817931284, 10956061851,
  11093583590, 11230496390, 11366800134, 11502494699, 11637579957, 11772055774, 11905922008, 12039178511, 12171825127, 12303861692,
  12435288035, 12566103973, 12696309336, 12825903960, 12954887696, 13083260406, 13211021960, 13338172239, 13464711130, 13590638531,
  13715954348, 13840658493, 13964750889, 14088231465, 14211100158, 14333356913, 14455001682, 14576034424, 14696455106, 14816263701,
  14935460189, 15054044557, 15172016798, 15289376911, 15406124901, 15522260780, 15637784566, 15752696283, 15866995960, 15980683633,
  16093759341, 16206223130, 16318075051, 16429315158, 16539943511, 16649960175, 16759365217, 16868158711, 16976340734, 17083911366,
  17190870692, 17297218800, 17402955782, 17508081735, 17612596757, 17716500951, 17819794421, 17922477275, 18024549626, 18126011587,
  18226863274, 18327104806, 18426736302, 18525757885, 18624169680, 18721971813, 18819164412, 18915747607, 19011721528, 19107086308,
  19201842079, 19295988977, 19389527136, 19482456692, 19574777782, 19666490542, 19757595109, 19848091621, 19937980215, 20027261028,
  20115934197, 20203999859, 20291458149, 20378309203, 20464553155, 20550190139, 20635220287, 20719643730, 20803460597, 20886671017,
  20969275116, 21051273019, 21132664851, 21213450741, 21293630815, 21373205197, 21452174008, 21530537364, 21608295379, 21685448163,
  21761995823, 21837938464, 21913276187, 21988009090, 22062137265, 22135660799, 22208579775, 22280894271, 22352604359, 22423710107,
  22494211577, 22564108824, 22633401900, 22702090848, 22770175706, 22837656506, 22904533273, 22970806026, 23036474779, 23101539538,
  23166000300, 23229857056, 23293109787, 23355758467, 23417803061, 23479243526, 23540079808, 23600311845, 23659939565, 23718962887,
  23777381719, 23835195958, 23892405492, 23949010198, 24005009940, 24060404570, 24115193930, 24169377847, 24222956137, 24275928602,
  24328295030, 24380055195, 24431208857, 24481755761, 24531695635, 24581028193, 24629753132, 24677870132, 24725378854, 24772278943,
  24818570023, 24864251699, 24909323557, 24953785162, 24997636056, 25040875760, 25083503771, 25125519561, 25166922577, 25207712238,
  25247887937, 25287449037, 25326394871, 25364724740, 25402437912, 25439533620, 25476011059, 25511869386, 25547107715, 25581725117,
  25615720616, 25649093185, 25681841744, 25713965154, 25745462214, 25776331654, 25806572126, 25836182201, 25865160352, 25893504945,
  25921214214, 25948289616, 25974732587, 26000544908, 26025728510, 26050284756, 26074214992, 26097520519, 26120202645, 26142262660,
  26163701834, 26184521419, 26204722623, 26224306661, 26243274730, 26261628006, 26279367649, 26296494772, 26313010443, 26328915766,
  26344211879, 26358899792, 26372980470, 26386454969, 26399324298, 26411589476, 26423251642, 26434311719, 26444770582, 26454629116,
  26463888245, 26472548814, 26480611650, 26488077560, 26494947333, 26501221737, 26506901551, 26511987535, 26516480398, 26520380830,
  26523689532, 26526407184, 26528534510, 26530072151, 26531020631, 26531380519, 26531152364, 26530337244, 26528935206, 26526946768,
  26524372429, 26521212667, 26517467937, 26513138675, 26508225294, 26502728186, 26496647688, 26489984148, 26482737895, 26474909233,
  26466498445, 26457505792, 26447931476, 26437775713, 26427038695, 26415720592, 26403821550, 26391341653, 26378281001, 26364639669,
  26350417708, 26335615144, 26320231979, 26304268189, 26287723726, 26270598475, 26252892336, 26234605184, 26215736866, 26196287203,
  26176255988, 26155643505, 26134450436, 26112676394, 26090321051, 26067383960, 26043864645, 26019762690, 25995077559, 25969808683,
  25943956021, 25917518938, 25890496765, 25862888801, 25834694311, 25805912525, 25776542639, 25746583914, 25716035473, 25684896403,
  25653165752, 25620842636, 25587926026, 25554414852, 25520308114, 25485604660, 25450303632, 25414403903, 25377904186, 25340803149,
  25303099412, 25264791548, 25225878203, 25186357850, 25146228910, 25105489751, 25064138687, 25022174108, 24979594213, 24936397143,
  24892580976, 24848143931, 24803084066, 24757399064, 24711086861, 24664145250, 24616571817, 24568364315, 24519520157, 24470036978,
  24419911990, 24369142546, 24317725845, 24265658979, 24212938964, 24159562690, 24105526916, 24050828309, 23995463415, 23939428657,
  23882720339, 23825334596, 23767267562, 23708515068, 23649072781, 23588936198, 23528100629, 23466561189, 23404312785, 23341350099,
  23277667575, 23213259400, 23148119550, 23082241613, 23015618851, 22948244169, 22880110081, 22811208669, 22741531539, 22671069765,
  22599813851, 22527753582, 22454877970, 22381175135, 22306632145, 22231234827, 22154967480, 22077812523, 21999749963, 21920755739,
  21841373714, 21761602148, 21681500880, 21601097155, 21520296553, 21439097271, 21357493220, 21275486826, 21193076229, 21110259548,
  21027034884, 20943395928, 20859345132, 20774880536, 20690000157, 20604701994, 20518979502, 20432826050, 20346248682, 20259254524,
  20171822964, 20083947144, 19995643612, 19906905475, 19817735273, 19728154696, 19638127968, 19547647945, 19456717118, 19365342916,
  19273513133, 19181225339, 19088477065, 18995265834, 18901589127, 18807449497, 18712844396, 18617766070, 18522211863, 18426184363,
  18329680881, 18232709338, 18135256351, 18037302934, 17938857025, 17839915741, 17740569774, 17640644821, 17540221165, 17439295792,
  17337865645, 17235927627, 17133478596, 17030515367, 16927034711, 16823027449, 16718496165, 16613437488, 16507847997, 16401724222,
  16295062639, 16187853483, 16080099322, 15971796471, 15862941201, 15753529700, 15643551641, 15533009580, 15421899548, 15310217486,
  15197959281, 15085120753, 14971697655, 14857685666, 14743073466, 14627863524, 14512051297, 14395632161, 14278601411, 14160954261,
  14042773611, 13924127834, 13804835585, 13684906471, 13564320208, 13443071289, 13321169495, 13198593732, 13075338200, 12951492009,
  12826953960, 12701717865, 12575777441, 12449126243, 12321757708, 12193665150, 12064858860, 11935314666, 11805025439, 11673983854,
  11542200457, 11409649558, 11276323359, 11142232557, 11007350205, 10871725486, 10735311529, 10598080069, 10460022088, 10321128297,
  10181389188, 10040815858, 9899377382, 9757063466, 9613863556, 9469766756, 9324784363, 9178882347, 9032048836, 8884271625,
  8735572438, 8585922106, 8435255228, 8283612332, 8130966924, 7977281869, 7822583002, 7666810140, 7509998682, 7352074206,
  7193057886, 7032920901, 6871642398, 6709206435, 6545588704, 6380763692, 6214712463, 6047411342, 5878835786, 5708962025,
  5537757698, 5365218716, 5191289691, 5015938733, 4839132218, 4660834340, 4481006827, 4299609814, 4116599653, 3931930816,
  3745553851, 3557427186, 3367478818, 3175646789, 2981863893, 2786056402, 2588143392, 2388036160, 2185635821, 1980836423,
  1773506395, 1563504174, 1350666890, 1134803935, 915691355, 693055342, 466560535, 235779306, 0]

private def c171_out : List Nat :=
[0, 176898690, 353199939, 528903751, 704010130, 878519080, 1052430607, 1225744715, 1398461409, 1570580695,
  1742102579, 1913027066, 2083354162, 2253083874, 2422216207, 2590751167, 2758688760, 2926028993, 3092771870, 3258917398,
  3424465581, 3589416425, 3753769935, 3917526115, 4080684968, 4243246499, 4405210710, 4566577604, 4727347182, 4887519446,
  5047094395, 5206072030, 5364452349, 5522235349, 5679421027, 5836009379, 5992000400, 6147394082, 6302190418, 6456389398,
  6609991012, 6762995247, 6915402089, 7067211523, 7218423531, 7369038095, 7519055193, 7668474802, 7817296897, 7965521450,
  8113148431, 8260177809, 8406609548, 8552443611, 8697679957, 8842318543, 8986359323, 9129802248, 9272647265, 9414894317,
  9556543345, 9697594285, 9838047070, 9977901627, 10117157881, 10255815750, 10393875150, 10531335990, 10668198174, 10804461602,
  10940126166, 11075191754, 11209658246, 11343525516, 11476793431, 11609461850, 11741530624, 11872999596, 12003868598, 12134137473,
  12263806072, 12392874255, 12521341894, 12649208871, 12776475077, 12903140412, 13029204784, 13154668107, 13279530304, 13403791306,
  13527451050, 13650509481, 13772966552, 13894822221, 14016076455, 14136729226, 14256780512, 14376230299, 14495078579, 14613325348,
  14730970610, 14848014374, 14964456655, 15080297472, 15195536851, 15310174824, 15424211427, 15537646702, 15650480695, 15762713457,
  15874345043, 15985375513, 16095804931, 16205633364, 16314860884, 16423487566, 16531513489, 16638938736, 16745763393, 16851987549,
  16957611296, 17062634730, 17167057950, 17270881058, 17374104157, 17476727353, 17578750757, 17680174480, 17780998635, 17881223337,
  17980848704, 18079874853, 18178301906, 18276129983, 18373359209, 18469989707, 18566021603, 18661455023, 18756290094, 18850526944,
  18944165701, 19037206494, 19129649452, 19221494704, 19312742380, 19403392608, 19493445517, 19582901236, 19671759892, 19760021612,
  19847686523, 19934754750, 20021226418, 20107101650, 20192380567, 20277063290, 20361149937, 20444640625, 20527535469, 20609834582,
  20691538078, 20772646073, 20853158682, 20933076015, 21012398180, 21091125281, 21169257418, 21246794689, 21323737187, 21400085003,
  21475838225, 21550996936, 21625561215, 21699531135, 21772906764, 21845688165, 21917875397, 21989468512, 22060467557, 22130872573,
  22200683596, 22269900654, 22338523771, 22406552962, 22473988237, 22540829601, 22607077051, 22672730577, 22737790161, 22802255777,
  22866127391, 22929404960, 22992088434, 23054177753, 23115672848, 23176573640, 23236880042, 23296591956, 23355709273, 23414231875,
  23472159632, 23529492406, 23586230044, 23642372383, 23697919247, 23752870448, 23807225785, 23860985044, 23914147997, 23966714401,
  24018684001, 24070056524, 24120831684, 24171009179, 24220588689, 24269569878, 24317952392, 24365735860, 24412919890, 24459504073,
  24505487978, 24550871156, 24595653134, 24639833417, 24683411487, 24726386802, 24768758794, 24810526869, 24851690405, 24892248752,
  24932201229, 24971547124, 25010285691, 25048416151, 25085937687, 25122849442, 25159150520, 25194839980, 25229916835, 25264380048,
  25298228529, 25331461130, 25364076640, 25396073781, 25427451199, 25458207456, 25488341022, 25517850258, 25546733394, 25574991835,
  25602626965, 25629640152, 25656033105, 25681807682, 25706965178, 25731506871, 25755433994, 25778747789, 25801449479, 25823540268,
  25845021344, 25865893849, 25886158933, 25905817729, 25924871351, 25943320895, 25961167411, 25978411906, 25995055422, 26011099036,
  26026543698, 26041390313, 26055639877, 26069293339, 26082351659, 26094815918, 26106686981, 26117965665, 26128652799, 26138749249,
  26148255805, 26157173239, 26165502302, 26173243728, 26180398232, 26186966539, 26192949354, 26198347335, 26203161118, 26207391352,
  26211038666, 26214103732, 26216587139, 26218489362, 26219810920, 26220552312, 26220714563, 26220297675, 26219302118, 26217728342,
  26215576777, 26212847832, 26209541894, 26205659331, 26201200489, 26196165659, 26190555144, 26184369227, 26177608169, 26170272208,
  26162361562, 26153876389, 26144816861, 26135183129, 26124975320, 26114193539, 26102837829, 26090908247, 26078404829, 26065327585,
  26051676501, 26037451540, 26022652639, 26007279710, 25991332601, 25974811173, 25957715264, 25940044683, 25921799214, 25902978615,
  25883583129, 25863613398, 25843069000, 25821949571, 25800254630, 25777983668, 25755136236, 25731711763, 25707709649, 25683129818,
  25657971602, 25632234301, 25605917183, 25579019482, 25551540398, 25523479097, 25494834810, 25465606632, 25435793619, 25405394792,
  25374409239, 25342835903, 25310673687, 25277921563, 25244578353, 25210643171, 25176114864, 25140992120, 25105273582, 25068957846,
  25032043461, 24994529049, 24956413060, 24917693892, 24878369892, 24838439352, 24797900639, 24756751933, 24714991353, 24672616959,
  24629626948, 24586019359, 24541791858, 24496942363, 24451468649, 24405368286, 24358639010, 24311278218, 24263283530, 24214652144,
  24165381398, 24115468477, 24064910462, 24013704356, 23961847038, 23909335256, 23856165667, 23802334808, 23747839093, 23692674819,
  23636838114, 23580325106, 23523131620, 23465253321, 23406685702, 23347424072, 23287463544, 23226799027, 23165425205, 23103336525,
  23040527179, 22976991149, 22912722032, 22847713099, 22781957268, 22715447067, 22648174595, 22580131477, 22511308811, 22441697125,
  22371286235, 22300065187, 22228022140, 22155144207, 22081417267, 22006825679, 21931351935, 21854976126, 21777674299, 21699986402,
  21621910704, 21543445465, 21464650524, 21385553127, 21306058853, 21226165898, 21145868175, 21065168108, 20984063838, 20902553485,
  20820635148, 20738302520, 20655558052, 20572399783, 20488825732, 20404833897, 20320417732, 20235570608, 20150299567, 20064611736,
  19978486504, 19891917012, 19804919807, 19717487998, 19629624124, 19541349874, 19452629473, 19363455777, 19273831278, 19183763403,
  19093239947, 19002258480, 18910816534, 18818911631, 18726541251, 18633707949, 18540409175, 18446637176, 18352389296, 18257668123,
  18162470968, 18066805752, 17970659092, 17874012002, 17776872420, 17679237463, 17581197824, 17482579199, 17383461871, 17283842825,
  17183719006, 17083087315, 16981944611, 16880287709, 16778113380, 16675412445, 16572187489, 16468435140, 16364151977, 16259334530,
  16153979275, 16048076446, 15941628613, 15834632090, 15727083148, 15618977974, 15510306243, 15401070510, 15291266806, 15180891071,
  15069939193, 14958406993, 14846290222, 14733584560, 14620278688, 14506375074, 14391869175, 14276756367, 14161031945, 14044691122,
  13927816799, 13810477349, 13692491428, 13573868642, 13454588706, 13334646114, 13214050648, 13092781212, 12970832007, 12848292143,
  12725060421, 12601130653, 12476496556, 12351151685, 12225089477, 12098303247, 11970803284, 11842565418, 11713582518, 11583847260,
  11453370190, 11322125619, 11190105747, 11057321273, 10923745249, 10789426857, 10654319228, 10518394095, 10381642441, 10244054977,
  10105622195, 9966355192, 9826223044, 9685215456, 9543321873, 9400531401, 9256855335, 9112259647, 8966732464, 8820261580,
  8672868720, 8524524715, 8375164164, 8224827595, 8073488515, 7921109787, 7767717248, 7613250714, 7457745584, 7301127436,
  7143417444, 6984586787, 6824614612, 6663484976, 6501173572, 6337654887, 6172909985, 6006915191, 5839645963, 5671078529,
  5501180529, 5329947874, 5157325177, 4983280547, 4807780360, 4630788810, 4452267625, 4272176939, 4090473105, 3907110595,
  3722039958, 3535219621, 3346577580, 3156051879, 2963575310, 2769074147, 2572467464, 2373666560, 2172572548, 1969079478,
  1763055777, 1554359883, 1342828927, 1128272299, 910466047, 689136361, 463947881, 234472979, 0]

private def c172_m0 : List Nat :=
[0, 175138955, 349686458, 523642533, 697007206, 869780502, 1041962447, 1213553066, 1384552385, 1554960428,
  1724777221, 1894002789, 2062637157, 2230680350, 2398132392, 2564993307, 2731263118, 2896941850, 3062029525, 3226526165,
  3390431793, 3553746430, 3716470096, 3878602812, 4040144596, 4201095468, 4361455444, 4521224542, 4680402777, 4838990164,
  4996986717, 5154392448, 5311207368, 5467431487, 5623064814, 5778107356, 5932559118, 6086420105, 6239690319, 6392369761,
  6544458429, 6695956321, 6846863431, 6997179753, 7146905277, 7296039991, 7444583882, 7592536933, 7739899126, 7886670438,
  8032850845, 8178440320, 8323438833, 8467846350, 8611662834, 8754888245, 8897522539, 9039565668, 9181017581, 9321878222,
  9462147532, 9601825446, 9740911895, 9879406806, 10017310100, 10154621692, 10291341493, 10427469408, 10563005335, 10697949166,
  10832300786, 10966060073, 11099226897, 11231801120, 11363782596, 11495171168, 11625966690, 11756169023, 11885778037, 12014793611,
  12143215634, 12271044005, 12398278632, 12524919431, 12650966325, 12776419244, 12901278125, 13025542912, 13149213557, 13272290019,
  13394772261, 13516660255, 13637953979, 13758653416, 13878758557, 13998269396, 14117185935, 14235508181, 14353236146, 14470369848,
  14586909309, 14702854558, 14818205627, 14932962555, 15047125386, 15160694167, 15273668950, 15386049792, 15497836753, 15609029898,
  15719629295, 15829635015, 15939047134, 16047865731, 16156090888, 16263722690, 16370761225, 16477206585, 16583058864, 16688318160,
  16792984572, 16897058203, 17000539157, 17103427539, 17205723462, 17307427036, 17408538373, 17509057588, 17608984796, 17708320115,
  17807063663, 17905215561, 18002775929, 18099744890, 18196122566, 18291909080, 18387104557, 18481709121, 18575722897, 18669146010,
  18761978585, 18854220747, 18945872621, 19036934331, 19127406001, 19217287755, 19306579715, 19395282003, 19483394739, 19570918044,
  19657852036, 19744196832, 19829952548, 19915119297, 19999697192, 20083686342, 20167086856, 20249898840, 20332122400, 20413757646,
  20494804683, 20575263616, 20655134544, 20734417563, 20813112766, 20891220241, 20968740074, 21045672348, 21122017142, 21197774531,
  21272944584, 21347527366, 21421522936, 21494931349, 21567752654, 21639986895, 21711634109, 21782694328, 21853167579, 21923053881,
  21992353247, 22061065684, 22129191192, 22196729766, 22263681394, 22330046056, 22395823725, 22461014365, 22525617932, 22589634374,
  22653063631, 22715905633, 22778160301, 22839827546, 22900907271, 22961399369, 23021303721, 23080620199, 23139348664, 23197488967,
  23255040946, 23312004428, 23368379228, 23424165148, 23479361977, 23533969492, 23587987455, 23641415615, 23694253706, 23746501447,
  23798158542, 23849224679, 23899699531, 23949582752, 23998873979, 24047572832, 24095678912, 24143191800, 24190111057, 24236436226,
  24282166825, 24327302353, 24371842284, 24415786067, 24459133128, 24501882865, 24544034650, 24585587825, 24626541703, 24666895566,
  24706648663, 24745800208, 24784349379, 24822295316, 24859637116, 24896373835, 24932504482, 24968028017, 25002943347, 25037249322,
  25070944730, 25104028291, 25136498651, 25168354374, 25199593930, 25230215683, 25260217868, 25289601853, 25318368987, 25346520602,
  25374058011, 25400982869, 25427296979, 25453001584, 25478097910, 25502587140, 25526470464, 25549749055, 25572424068, 25594496640,
  25615967866, 25636838846, 25657110665, 25676784389, 25695861067, 25714341702, 25732227254, 25749518719, 25766217127, 25782323383,
  25797838347, 25812762971, 25827098159, 25840844827, 25854004010, 25866576530, 25878563162, 25889964692, 25900781944, 25911015665,
  25920666586, 25929735418, 25938222853, 25946129566, 25953456241, 25960203545, 25966372094, 25971962487, 25976975333, 25981411223,
  25985270790, 25988554585, 25991263047, 25993396657, 25994955878, 25995941695, 25996354077, 25996193458, 25995460252, 25994154854,
  25992277638, 25989828957, 25986809144, 25983218511, 25979057316, 25974325829, 25969024299, 25963152955, 25956712003, 25949701628,
  25942121957, 25933973131, 25925255269, 25915968468, 25906112801, 25895688282, 25884694940, 25873132779, 25861001781, 25848301903,
  25835033078, 25821195216, 25806788201, 25791811853, 25776266007, 25760150471, 25743465030, 25726209441, 25708383435, 25689987227,
  25671021428, 25651485590, 25631379326, 25610702131, 25589453471, 25567632874, 25545239746, 25522273464, 25498733925, 25474620441,
  25449932290, 25424668718, 25398828938, 25372412129, 25345417437, 25317844072, 25289691109, 25260957585, 25231642502, 25201744928,
  25171263787, 25140197965, 25108546416, 25076307942, 25043481641, 25010066341, 24976060714, 24941463386, 24906272938, 24870487904,
  24834106891, 24797128334, 24759550617, 24721372072, 24682590979, 24643205691, 24603214375, 24562615138, 24521406029, 24479585232,
  24437150774, 24394100313, 24350431756, 24306142868, 24261231210, 24215694510, 24169530157, 24122735762, 24075308517, 24027245753,
  23978544650, 23929202282, 23879215648, 23828581623, 23777296952, 23725358289, 23672762169, 23619505005, 23565583092, 23510992560,
  23455729536, 23399789848, 23343169164, 23285862980, 23227866611, 23169175176, 23109783592, 23049686550, 22988878509, 22927353671,
  22865106031, 22802129199, 22738416464, 22673960763, 22608754643, 22542790227, 22476059166, 22408552585, 22340261045, 22271174396,
  22201281726, 22130571238, 22059030095, 21986644233, 21913398079, 21839274200, 21764252777, 21688309970, 21611982798, 21535269557,
  21458168515, 21380677932, 21302857647, 21224734906, 21146215287, 21067296988, 20987973921, 20908248510, 20828118896, 20747583198,
  20666639517, 20585281545, 20503511733, 20421328120, 20338728724, 20255711544, 20172270035, 20088397567, 20004101182, 19919388007,
  19834237431, 19748642595, 19662620046, 19576162893, 19489273675, 19401974081, 19314228336, 19226029296, 19137379453, 19048286234,
  18958737434, 18868730623, 18778263333, 18687333086, 18595937362, 18504078716, 18411754598, 18318957255, 18225684031, 18131937514,
  18037715015, 17943024455, 17847852451, 17752180017, 17656015091, 17559354790, 17462289806, 17364645836, 17266503164, 17167858774,
  17068709611, 16969052576, 16868884528, 16768202282, 16667002609, 16565276330, 16463026030, 16360248337, 16256939830, 16153097038,
  16048716439, 15943788266, 15838315089, 15732293222, 15625718935, 15518588417, 15410891342, 15302630264, 15193801216, 15084400137,
  14974422915, 14863865371, 14752723256, 14640992250, 14528661034, 14415732076, 14302200833, 14188062681, 14073312915, 13957946748,
  13842047081, 13725682287, 13608671021, 13491022891, 13372717611, 13253749675, 13134128864, 13013834084, 12892859535, 12771294327,
  12649037261, 12526082149, 12402422708, 12278052493, 12152964941, 12027153367, 11900628060, 11773364850, 11645356606, 11516596004,
  11387093590, 11256823675, 11125778459, 10993968641, 10861367272, 10728023536, 10593890563, 10458940086, 10323163088, 10186550280,
  10049092154, 9910799807, 9771642315, 9631609383, 9490690456, 9348874640, 9206173230, 9062552198, 8917999671, 8772503443,
  8626085239, 8478715890, 8330329995, 8180968082, 8030603658, 7879199586, 7726781703, 7573289825, 7418759351, 7263115859,
  7106380523, 6948524522, 6789527002, 6629372022, 6468035274, 6305491245, 6141720999, 5976700861, 5810406289, 5642813511,
  5473890167, 5303632168, 5131984126, 4958914152, 4784388620, 4608371726, 4430825196, 4251709166, 4070979988, 3888592134,
  3704496153, 3518650472, 3330983087, 3141432042, 2949930129, 2756403622, 2560771595, 2362945347, 2162825991, 1960307576,
  1755258531, 1547537293, 1336980992, 1123399020, 906567423, 686212393, 461998569, 233498323, 0]

private def c172_out : List Nat :=
[0, 175134562, 349677686, 523629398, 696989723, 869758686, 1041936313, 1213522630, 1384517662, 1554921434,
  1724733972, 1893955301, 2062585445, 2230624430, 2398072280, 2564929019, 2731194671, 2896869259, 3061952807, 3226445337,
  3390346871, 3553657430, 3716377035, 3878505706, 4040043463, 4200990324, 4361346307, 4521111428, 4680285703, 4838869147,
  4996861774, 5154263596, 5311074625, 5467294870, 5622924340, 5777963043, 5932410984, 6086268167, 6239534594, 6392210267,
  6544295184, 6695789342, 6846692737, 6997005361, 7146727205, 7295858258, 7444398505, 7592347931, 7739706516, 7886474239,
  8032651076, 8178236999, 8323231978, 8467635979, 8611448966, 8754670898, 8897301732, 9039341420, 9180789910, 9321647147,
  9461913071, 9601587618, 9740670720, 9879162302, 10017062286, 10154370587, 10291087116, 10427211778, 10562744471, 10697685087,
  10832033511, 10965789621, 11098953287, 11231524372, 11363502729, 11494888202, 11625680644, 11755879916, 11885485889, 12014498441,
  12142917461, 12270742849, 12397974513, 12524612369, 12650656339, 12776106353, 12900962349, 13025224271, 13148892071, 13271965707,
  13394445143, 13516330351, 13637621309, 13758318000, 13878420414, 13997928546, 14116842398, 14235161977, 14352887295, 14470018369,
  14586555223, 14702497884, 14817846385, 14932600765, 15046761068, 15160327341, 15273299637, 15385678011, 15497462525, 15608653242,
  15719250231, 15829253563, 15938663314, 16047479563, 16155702392, 16263331886, 16370368133, 16476811225, 16582661256, 16687918324,
  16792582528, 16896653971, 17000132756, 17103018990, 17205312785, 17307014250, 17408123499, 17508640645, 17608565805, 17707899095,
  17806640635, 17904790544, 18002348944, 18099315956, 18195691703, 18291476308, 18386669896, 18481272591, 18575284517, 18668705800,
  18761536565, 18853776937, 18945427040, 19036486999, 19126956938, 19216836980, 19306127248, 19394827864, 19482938948, 19570460620,
  19657392999, 19743736202, 19829490344, 19914655539, 19999231899, 20083219534, 20166618553, 20249429061, 20331651164, 20413284972,
  20494330592, 20574788126, 20654657675, 20733939334, 20812633196, 20890739350, 20968257881, 21045188872, 21121532403, 21197288548,
  21272457376, 21347038952, 21421033336, 21494440582, 21567260739, 21639493850, 21711139954, 21782199082, 21852671260, 21922556508,
  21991854839, 22060566260, 22128690771, 22196228367, 22263179035, 22329542756, 22395319503, 22460509239, 22525111921, 22589127497,
  22652555906, 22715397079, 22777650936, 22839317389, 22900396341, 22960887683, 23020791298, 23080107057, 23138834822, 23196974443,
  23254525758, 23311488595, 23367862768, 23423648079, 23478844317, 23533451259, 23587468667, 23640896290, 23693733861, 23745981100,
  23797637712, 23848703384, 23899177788, 23949060579, 23998351394, 24047049852, 24095155555, 24142668083, 24189586999, 24235911843,
  24281642136, 24326777374, 24371317033, 24415260562, 24458607386, 24501356903, 24543508485, 24585061474, 24626015184, 24666368896,
  24706121859, 24745273287, 24783822358, 24821768212, 24859109946, 24895846616, 24931977231, 24967500751, 25002416082, 25036722075,
  25070417517, 25103501129, 25135971557, 25167827364, 25199067021, 25229688892, 25259691211, 25289075346, 25317842646, 25345994443,
  25373532051, 25400457124, 25426771464, 25452476315, 25477572903, 25502062410, 25525946027, 25549224927, 25571900264, 25593973176,
  25615444756, 25636316106, 25656588310, 25676262434, 25695339526, 25713820590, 25731706586, 25748998509, 25765697390, 25781804133,
  25797319599, 25812244738, 25826580456, 25840327667, 25853487407, 25866060498, 25878047715, 25889449844, 25900267708, 25910502056,
  25920153617, 25929223102, 25937711204, 25945618597, 25952945965, 25959693975, 25965863243, 25971454368, 25976467959, 25980904606,
  25984764943, 25988049521, 25990758778, 25992893196, 25994453237, 25995439887, 25995853114, 25995693352, 25994961016, 25993656500,
  25991780177, 25989332401, 25986313505, 25982723801, 25978563547, 25973833012, 25968532446, 25962662077, 25956222112, 25949212735,
  25941634073, 25933486268, 25924769438, 25915483680, 25905629068, 25895205615, 25884213349, 25872652275, 25860522375, 25847823605,
  25834555900, 25820719168, 25806313294, 25791338097, 25775793412, 25759679048, 25742994789, 25725740393, 25707915590, 25689520595,
  25670556019, 25651021414, 25630916392, 25610240449, 25588993052, 25567173727, 25544781881, 25521816890, 25498278653, 25474166480,
  25449479649, 25424217407, 25398378966, 25371963506, 25344970172, 25317398175, 25289246588, 25260514450, 25231200762, 25201304592,
  25170824864, 25139760463, 25108110344, 25075873310, 25043048457, 25009634613, 24975630451, 24941034597, 24905845632, 24870062089,
  24833682575, 24796705526, 24759129325, 24720952305, 24682172744, 24642788997, 24602799230, 24562201551, 24520994007, 24479174784,
  24436741908, 24393693037, 24350026077, 24305738794, 24260828749, 24215293669, 24169130944, 24122338185, 24074912583, 24026851470,
  23978152025, 23928811323, 23878826363, 23828194019, 23776911036, 23724974068, 23672379651, 23619124197, 23565204001, 23510615193,
  23455353900, 23399415951, 23342797012, 23285492581, 23227497971, 23168808303, 23109418492, 23049323230, 22988516975, 22926993930,
  22864748090, 22801773065, 22738062144, 22673608263, 22608403970, 22542441387, 22475712165, 22408207430, 22339917742, 22270832952,
  22200942147, 22130233530, 22058694265, 21986310287, 21913066023, 21838944040, 21763924519, 21687983621, 21611658358, 21534947025,
  21457847891, 21380359216, 21302540839, 21224420006, 21145902296, 21066985906, 20987664747, 20907941244, 20827813538, 20747279749,
  20666337976, 20584981912, 20503214008, 20421032303, 20338434816, 20255419545, 20171979944, 20088109384, 20003814908, 19919103641,
  19833954973, 19748362045, 19662341405, 19575886160, 19488998850, 19401701165, 19313957329, 19225760197, 19137112262, 19048020951,
  18958474060, 18868469158, 18778003776, 18687075437, 18595681621, 18503824883, 18411502674, 18318707240, 18225435925, 18131691317,
  18037470727, 17942782075, 17847611980, 17751941454, 17655778437, 17559120045, 17462056970, 17364414909, 17266274145, 17167631664,
  17068484409, 16968829283, 16868663144, 16767982807, 16666785042, 16565060672, 16462812280, 16360036495, 16256729896, 16152889013,
  16048510322, 15943584058, 15838112789, 15732092830, 15625520452, 15518391843, 15410696676, 15302437507, 15193610367, 15084211197,
  14974235884, 14863680248, 14752540042, 14640810944, 14528481636, 14415554586, 14302025251, 14187889007, 14073141149, 13957776891,
  13841879133, 13725516247, 13608506890, 13490860668, 13372557297, 13253591270, 13133972368, 13013679497, 12892706857, 12771143558,
  12648888400, 12525935197, 12402277664, 12277909357, 12152823713, 12027014047, 11900490648, 11773229346, 11645223011, 11516464318,
  11386963813, 11256695806, 11125652498, 10993844588, 10861245128, 10727903300, 10593772235, 10458823666, 10323048577, 10186437678,
  10048981460, 9910691021, 9771535437, 9631504413, 9490587394, 9348773486, 9206073985, 9062454861, 8917904242, 8772409923,
  8625993628, 8478626188, 8330242202, 8180882198, 8030519682, 7879117519, 7726701544, 7573211574, 7418683008, 7263041424,
  7106307996, 6948453903, 6789458292, 6629305221, 6467970382, 6305428261, 6141659924, 5976641695, 5810349031, 5642758161,
  5473836726, 5303580636, 5131934503, 4958866437, 4784342814, 4608327828, 4430783207, 4251669086, 4070941817, 3888555872,
  3704461799, 3518618026, 3330952550, 3141403413, 2949903408, 2756378809, 2560748690, 2362924350, 2162806903, 1960290397,
  1755243260, 1547523931, 1336969539, 1123389476, 906559788, 686206666, 461994751, 233496414, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 588 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 458 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101031768 101814960 1000000 tailC_130_1024 458 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 310975582405 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    310975582405 * 783192 ^ 100 ≤ 8 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 8 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 588, (runPrimalTours 588 130 1024 100 (gsInitList180 588)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 588) (b := 130) (epsP := 1024) (s_sub_b := 458) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101031768) (bp := 101814960) (p := 783192) (q := 1000000)
    (D := 1000000000) (A := 310975582405) (B := 8) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 588 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 419) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 588 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 418) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 588 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 417) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 588 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 416) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 588 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 416) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 588 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 588 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 588 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 588 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 588 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 588 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 588 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 588 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 175134306 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 588 W14_D_FIN W14_EPS_172 (runCone 588 w14OuterCone c172_out) = 175134306 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 175134306 D24 (1848250 * 1848250) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 588 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 588 588 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 588 588 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 588, (gsSchedUQ24_180 588 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 588 w14OuterStages = (runPrimalTours 588 172 W14_EPS_172 20 (runPrimalTours 588 171 W14_EPS_172 3 (runPrimalTours 588 170 W14_EPS_172 3 (runPrimalTours 588 169 W14_EPS_172 4 (runPrimalTours 588 130 W14_EPS_PRE 100 (gsInitList180 588)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 588 w14OuterStages = (runPrimalTours 588 172 44000 20 (runPrimalTours 588 171 44000 3 (runPrimalTours 588 170 44000 3 (runPrimalTours 588 169 44000 4 (runPrimalTours 588 130 1024 100 (gsInitList180 588)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 588, (runPrimalTours 588 169 44000 4 (runPrimalTours 588 130 1024 100 (gsInitList180 588))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 588, (runPrimalTours 588 170 44000 3 (runPrimalTours 588 169 44000 4 (runPrimalTours 588 130 1024 100 (gsInitList180 588)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 588, (runPrimalTours 588 171 44000 3 (runPrimalTours 588 170 44000 3 (runPrimalTours 588 169 44000 4 (runPrimalTours 588 130 1024 100 (gsInitList180 588))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 588 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 588) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 588) (le_refl 588)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 588) (le_refl 588)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 175134306 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 588 W14_D_FIN W14_EPS_172
            (runCone 588 w14OuterCone (gsSchedUQ24_180 588 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 588 W14_D_FIN W14_EPS_172 (runCone 588 w14OuterCone c172_out) := hmono_n
      _ = 175134306 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((175134306 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1848250 * 1848250 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
