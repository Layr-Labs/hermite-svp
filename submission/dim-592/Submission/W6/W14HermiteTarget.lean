import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 592` Hermite Multiplier (`gamma = 1913987 / 10000 = 191.398700`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x9 -> 171x1 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `176307004` (`gamma_exact = 191.398602 <= 191.398700`).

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
def W14_GAMMA_NUM : Nat := 1913987
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 171 1 W14_EPS_172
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
[0, 1492799808, 2980547840, 4463244096, 5940888576, 7413481280, 8881022208, 10343511360, 11800948736, 13253334336,
  14700668160, 16142950208, 17580180480, 19012358976, 20439485696, 21861560640, 23278583808, 24690555200, 26097474816, 27499342656,
  28896158720, 30287923008, 31674635520, 33056296256, 34432905216, 35804462400, 37170967808, 38532421440, 39888823296, 41240173376,
  42586471680, 43927718208, 45263912960, 46595055936, 47921147136, 49242186560, 50558174208, 51869110080, 53174994176, 54475826496,
  55771607040, 57062335808, 58348012800, 59628638016, 60904211456, 62174733120, 63440203008, 64700621120, 65955987456, 67206302016,
  68451564800, 69691775808, 70926935040, 72157042496, 73382098176, 74602102080, 75817054208, 77026954560, 78231803136, 79431599936,
  80626344960, 81816038208, 83000679680, 84180269376, 85354807296, 86524293440, 87688727808, 88848110400, 90002441216, 91151720256,
  92295947520, 93435123008, 94569246720, 95698318656, 96822338816, 97941307200, 99055223808, 100164088640, 101267901696, 102366662976,
  103460372480, 104549030208, 105632636160, 106711190336, 107784692736, 108853143360, 109916542208, 110974889280, 112028184576, 113076428096,
  114119619840, 115157759808, 116190848000, 117218884416, 118241869056, 119259801920, 120272683008, 121280512320, 122283289856, 123281015616,
  124273689600, 125261311808, 126243882240, 127221400896, 128193867776, 129161282880, 130123646208, 131080957760, 132033217536, 132980425536,
  133922581760, 134859686208, 135791738880, 136718739776, 137640688896, 138557586240, 139469431808, 140376225600, 141277967616, 142174657856,
  143066296320, 143952883008, 144834417920, 145710901056, 146582332416, 147448712000, 148310039808, 149166315840, 150017540096, 150863712576,
  151704833280, 152540902208, 153371919360, 154197884736, 155018798336, 155834660160, 156645470208, 157451228480, 158251934976, 159047589696,
  159838192640, 160623743808, 161404243200, 162179690816, 162950086656, 163715430720, 164475723008, 165230963520, 165981152256, 166726289216,
  167466374400, 168201407808, 168931389440, 169656319296, 170376197376, 171091023680, 171800798208, 172505520960, 173205191936, 173899811136,
  174589378560, 175273894208, 175953358080, 176627770176, 177297130496, 177961439040, 178620695808, 179274900800, 179924054016, 180568155456,
  181207205120, 181841203008, 182470149120, 183094043456, 183712886016, 184326676800, 184935415808, 185539103040, 186137738496, 186731322176,
  187319854080, 187903334208, 188481762560, 189055139136, 189623463936, 190186736960, 190744958208, 191298127680, 191846245376, 192389311296,
  192927325440, 193460287808, 193988198400, 194511057216, 195028864256, 195541619520, 196049323008, 196551974720, 197049574656, 197542122816,
  198029619200, 198512063808, 198989456640, 199461797696, 199929086976, 200391324480, 200848510208, 201300644160, 201747726336, 202189756736,
  202626735360, 203058662208, 203485537280, 203907360576, 204324132096, 204735851840, 205142519808, 205544136000, 205940700416, 206332213056,
  206718673920, 207100083008, 207476440320, 207847745856, 208213999616, 208575201600, 208931351808, 209282450240, 209628496896, 209969491776,
  210305434880, 210636326208, 210962165760, 211282953536, 211598689536, 211909373760, 212215006208, 212515586880, 212811115776, 213101592896,
  213387018240, 213667391808, 213942713600, 214212983616, 214478201856, 214738368320, 214993483008, 215243545920, 215488557056, 215728516416,
  215963424000, 216193279808, 216418083840, 216637836096, 216852536576, 217062185280, 217266782208, 217466327360, 217660820736, 217850262336,
  218034652160, 218213990208, 218388276480, 218557510976, 218721693696, 218880824640, 219034903808, 219183931200, 219327906816, 219466830656,
  219600702720, 219729523008, 219853291520, 219972008256, 220085673216, 220194286400, 220297847808, 220396357440, 220489815296, 220578221376,
  220661575680, 220739878208, 220813128960, 220881327936, 220944475136, 221002570560, 221055614208, 221103606080, 221146546176, 221184434496,
  221217271040, 221245055808, 221267788800, 221285470016, 221298099456, 221305677120, 221308203008, 221305677120, 221298099456, 221285470016,
  221267788800, 221245055808, 221217271040, 221184434496, 221146546176, 221103606080, 221055614208, 221002570560, 220944475136, 220881327936,
  220813128960, 220739878208, 220661575680, 220578221376, 220489815296, 220396357440, 220297847808, 220194286400, 220085673216, 219972008256,
  219853291520, 219729523008, 219600702720, 219466830656, 219327906816, 219183931200, 219034903808, 218880824640, 218721693696, 218557510976,
  218388276480, 218213990208, 218034652160, 217850262336, 217660820736, 217466327360, 217266782208, 217062185280, 216852536576, 216637836096,
  216418083840, 216193279808, 215963424000, 215728516416, 215488557056, 215243545920, 214993483008, 214738368320, 214478201856, 214212983616,
  213942713600, 213667391808, 213387018240, 213101592896, 212811115776, 212515586880, 212215006208, 211909373760, 211598689536, 211282953536,
  210962165760, 210636326208, 210305434880, 209969491776, 209628496896, 209282450240, 208931351808, 208575201600, 208213999616, 207847745856,
  207476440320, 207100083008, 206718673920, 206332213056, 205940700416, 205544136000, 205142519808, 204735851840, 204324132096, 203907360576,
  203485537280, 203058662208, 202626735360, 202189756736, 201747726336, 201300644160, 200848510208, 200391324480, 199929086976, 199461797696,
  198989456640, 198512063808, 198029619200, 197542122816, 197049574656, 196551974720, 196049323008, 195541619520, 195028864256, 194511057216,
  193988198400, 193460287808, 192927325440, 192389311296, 191846245376, 191298127680, 190744958208, 190186736960, 189623463936, 189055139136,
  188481762560, 187903334208, 187319854080, 186731322176, 186137738496, 185539103040, 184935415808, 184326676800, 183712886016, 183094043456,
  182470149120, 181841203008, 181207205120, 180568155456, 179924054016, 179274900800, 178620695808, 177961439040, 177297130496, 176627770176,
  175953358080, 175273894208, 174589378560, 173899811136, 173205191936, 172505520960, 171800798208, 171091023680, 170376197376, 169656319296,
  168931389440, 168201407808, 167466374400, 166726289216, 165981152256, 165230963520, 164475723008, 163715430720, 162950086656, 162179690816,
  161404243200, 160623743808, 159838192640, 159047589696, 158251934976, 157451228480, 156645470208, 155834660160, 155018798336, 154197884736,
  153371919360, 152540902208, 151704833280, 150863712576, 150017540096, 149166315840, 148310039808, 147448712000, 146582332416, 145710901056,
  144834417920, 143952883008, 143066296320, 142174657856, 141277967616, 140376225600, 139469431808, 138557586240, 137640688896, 136718739776,
  135791738880, 134859686208, 133922581760, 132980425536, 132033217536, 131080957760, 130123646208, 129161282880, 128193867776, 127221400896,
  126243882240, 125261311808, 124273689600, 123281015616, 122283289856, 121280512320, 120272683008, 119259801920, 118241869056, 117218884416,
  116190848000, 115157759808, 114119619840, 113076428096, 112028184576, 110974889280, 109916542208, 108853143360, 107784692736, 106711190336,
  105632636160, 104549030208, 103460372480, 102366662976, 101267901696, 100164088640, 99055223808, 97941307200, 96822338816, 95698318656,
  94569246720, 93435123008, 92295947520, 91151720256, 90002441216, 88848110400, 87688727808, 86524293440, 85354807296, 84180269376,
  83000679680, 81816038208, 80626344960, 79431599936, 78231803136, 77026954560, 75817054208, 74602102080, 73382098176, 72157042496,
  70926935040, 69691775808, 68451564800, 67206302016, 65955987456, 64700621120, 63440203008, 62174733120, 60904211456, 59628638016,
  58348012800, 57062335808, 55771607040, 54475826496, 53174994176, 51869110080, 50558174208, 49242186560, 47921147136, 46595055936,
  45263912960, 43927718208, 42586471680, 41240173376, 39888823296, 38532421440, 37170967808, 35804462400, 34432905216, 33056296256,
  31674635520, 30287923008, 28896158720, 27499342656, 26097474816, 24690555200, 23278583808, 21861560640, 20439485696, 19012358976,
  17580180480, 16142950208, 14700668160, 13253334336, 11800948736, 10343511360, 8881022208, 7413481280, 5940888576, 4463244096,
  2980547840, 1492799808, 0]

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
[0, 213577372, 426435165, 638573378, 849992011, 1060691062, 1270670531, 1479930418, 1688470722, 1896291444,
  2103392584, 2309774143, 2515436121, 2720378520, 2924601341, 3128104586, 3330888257, 3532952357, 3734296887, 3934921851,
  4134827252, 4334013093, 4532479377, 4730226109, 4927253293, 5123560934, 5319149036, 5514017604, 5708166644, 5901596161,
  6094306161, 6286296649, 6477567633, 6668119118, 6857951112, 7047063621, 7235456652, 7423130213, 7610084311, 7796318954,
  7981834149, 8166629905, 8350706229, 8534063129, 8716700613, 8898618690, 9079817367, 9260296652, 9440056554, 9619097080,
  9797418239, 9975020038, 10151902484, 10328065585, 10503509349, 10678233782, 10852238890, 11025524680, 11198091158, 11369938329,
  11541066198, 11711474769, 11881164046, 12050134032, 12218384730, 12385916141, 12552728267, 12718821107, 12884194660, 13048848924,
  13212783896, 13375999571, 13538495944, 13700273007, 13861330752, 14021669169, 14181288245, 14340187967, 14498368320, 14655829287,
  14812570851, 14968592993, 15123895694, 15278478934, 15432342691, 15585486944, 15737911672, 15889616852, 16040602461, 16190868478,
  16340414879, 16489241643, 16637348747, 16784736169, 16931403888, 17077351883, 17222580133, 17367088618, 17510877319, 17653946217,
  17796295294, 17937924533, 18078833919, 18219023436, 18358493070, 18497242809, 18635272640, 18772582553, 18909172538, 19045042587,
  19180192693, 19314622850, 19448333054, 19581323302, 19713593592, 19845143924, 19975974299, 20106084719, 20235475188, 20364145712,
  20492096299, 20619326957, 20745837696, 20871628527, 20996699464, 21121050522, 21244681716, 21367593065, 21489784587, 21611256303,
  21732008235, 21852040406, 21971352841, 22089945565, 22207818606, 22324971991, 22441405751, 22557119915, 22672114516, 22786389586,
  22899945158, 23012781267, 23124897949, 23236295239, 23346973174, 23456931792, 23566171131, 23674691229, 23782492126, 23889573861,
  23995936473, 24101580002, 24206504489, 24310709973, 24414196494, 24516964091, 24619012804, 24720342672, 24820953733, 24920846025,
  25020019585, 25118474450, 25216210654, 25313228232, 25409527217, 25505107640, 25599969531, 25694112918, 25787537828, 25880244286,
  25972232314, 26063501932, 26154053158, 26243886006, 26333000489, 26421396617, 26509074395, 26596033826, 26682274908, 26767797637,
  26852602004, 26936687996, 27020055594, 27102704777, 27184635516, 27265847778, 27346341525, 27426116711, 27505173286, 27583511192,
  27661130364, 27738030730, 27814212209, 27889674714, 27964418148, 28038442404, 28111747366, 28184332908, 28256198893, 28327345172,
  28397771583, 28467477952, 28536464091, 28604729795, 28672274844, 28739098999, 28805202040, 28870583766, 28935243992, 28999182549,
  29062399285, 29124894063, 29186666767, 29247717292, 29308045547, 29367651456, 29426534957, 29484696001, 29542134553, 29598850591,
  29654844105, 29710115097, 29764663580, 29818489580, 29871593132, 29923974283, 29975633091, 30026569621, 30076783949, 30126276161,
  30175046350, 30223094618, 30270421075, 30317025838, 30362909032, 30408070789, 30452511247, 30496230551, 30539228852, 30581506305,
  30623063071, 30663899316, 30704015210, 30743410928, 30782086647, 30820042549, 30857278823, 30893795672, 30929593298, 30964671907,
  30999031704, 31032672895, 31065595686, 31097800284, 31129286893, 31160055723, 31190106982, 31219440876, 31248057608, 31275957379,
  31303140387, 31329606827, 31355356890, 31380390763, 31404708629, 31428310666, 31451197048, 31473367943, 31494823513, 31515563914,
  31535589296, 31554899805, 31573495581, 31591376754, 31608543447, 31624995773, 31640733836, 31655757732, 31670067545, 31683663350,
  31696545210, 31708713176, 31720167288, 31730907574, 31740934048, 31750246711, 31758845551, 31766730543, 31773901643, 31780358794,
  31786101921, 31791130933, 31795445722, 31799046159, 31801932100, 31804103378, 31805559807, 31806301180, 31806327268, 31805637820,
  31804232560, 31802111188, 31799273378, 31795718778, 31791447009, 31786457662, 31780750299, 31774324453, 31767179623, 31759315275,
  31750730840, 31741425712, 31731399247, 31720650759, 31709179522, 31696984765, 31684065670, 31670421372, 31656050954, 31640953445,
  31625127817, 31608572981, 31591287782, 31573270999, 31554521335, 31535037416, 31514817783, 31493860884, 31472165068, 31449728574,
  31426549521, 31402625892, 31377955517, 31352536052, 31326364943, 31299444312, 31271776327, 31243363036, 31214206326, 31184308129,
  31153670341, 31122295541, 31090184947, 31057340386, 31023763647, 30989456482, 30954420606, 30918657697, 30882169394, 30844957300,
  30807022935, 30768367826, 30728993464, 30688901301, 30648092753, 30606569195, 30564331919, 30521382226, 30477721378, 30433350600,
  30388271076, 30342483904, 30295990192, 30248791010, 30200887387, 30152280313, 30102970739, 30052959575, 30002247692, 29950835866,
  29898724887, 29845915504, 29792408424, 29738204313, 29683303795, 29627708127, 29571419081, 29514437023, 29456762388, 29398395453,
  29339336449, 29279585682, 29219143293, 29158009378, 29096184716, 29033669303, 28970463087, 28906565968, 28841977798, 28776698379,
  28710727463, 28644064884, 28576710291, 28508663280, 28439923395, 28370490265, 28300363323, 28229541947, 28158025603, 28085813552,
  28012905441, 27939300559, 27864997982, 27789996724, 27714295736, 27637893904, 27560790208, 27482983397, 27404472152, 27325255082,
  27245330723, 27164697711, 27083354428, 27001299180, 26918530190, 26835045863, 26750844393, 26665923483, 26580281167, 26493915290,
  26406823428, 26319003374, 26230452477, 26141168377, 26051148160, 25960389099, 25868888266, 25776642594, 25683648919, 25589903913,
  25495404079, 25400145800, 25304125307, 25207338670, 25109781808, 25011450421, 24912340213, 24812446494, 24711764366, 24610288710,
  24508014173, 24404935147, 24301045762, 24196339859, 24090810977, 23984452324, 23877256842, 23769216974, 23660324747, 23550571733,
  23439949003, 23328447076, 23216055864, 23102764599, 22988561782, 22873434996, 22757370835, 22640354748, 22522370839, 22403401621,
  22283427652, 22162427089, 22040375022, 21917241753, 21793632836, 21669556193, 21544998445, 21419940607, 21294390622, 21168345608,
  21041896261, 20914868280, 20787341951, 20659314263, 20530782163, 20401742555, 20272192301, 20142128220, 20011547085, 19880439722,
  19748808718, 19616650704, 19483962264, 19350739930, 19216980182, 19082673259, 18947821733, 18812421922, 18676470101, 18539962462,
  18402888683, 18265251323, 18127046418, 17988269912, 17848917697, 17708985598, 17568469372, 17427364702, 17285660274, 17143358562,
  17000455027, 16856945050, 16712823931, 16568086889, 16422816830, 16277082132, 16130701456, 15983684415, 15836010730, 15687674901,
  15538686715, 15389025084, 15238684214, 15087753223, 14936130917, 14783811117, 14630787546, 14477053766, 14322603222, 14167429236,
  14011542106, 13854917670, 13697548806, 13539428198, 13380566400, 13220937733, 13060534407, 12899367130, 12737408963, 12574709100,
  12411220682, 12246915454, 12081784410, 11915818272, 11749007544, 11581363336, 11412854737, 11243471465, 11073202980, 10902038401,
  10729989040, 10557020882, 10383122072, 10208280421, 10032517671, 9855804672, 9678076041, 9499372326, 9319667055, 9138923113,
  8957166359, 8774336633, 8590469359, 8405490141, 8219420181, 8032230687, 7843900837, 7654414720, 7463748063, 7271875389,
  7078777800, 6884431662, 6688812476, 6491896517, 6293651474, 6094073311, 5893106697, 5690719803, 5486879070, 5281548765,
  5074690693, 4866265075, 4656228355, 4444535108, 4231135995, 4015989570, 3799023969, 3580177393, 3359382815, 3136566712,
  2911648395, 2684539438, 2455141281, 2223348362, 1989029587, 1752043992, 1512229473, 1269396446, 1023322389, 773735642,
  520304426, 262608276, 0]

private def eVec130 : List Nat :=
[0, 7445058, 14871338, 22278669, 29666878, 37035796, 44385253, 51715081, 59025113, 66315182,
  73585122, 80834771, 88063964, 95272539, 102460336, 109627193, 116772952, 123897454, 131000543, 138082063,
  145141858, 152179774, 159195659, 166189361, 173160728, 180109611, 187035861, 193939331, 200819873, 207677342,
  214511594, 221322484, 228109871, 234873613, 241613569, 248329600, 255021568, 261689336, 268332767, 274951727,
  281546081, 288115696, 294660441, 301180184, 307674795, 314144147, 320588110, 327006559, 333399368, 339766413,
  346107569, 352422715, 358711729, 364974490, 371210880, 377420781, 383604075, 389760646, 395890380, 401993161,
  408068879, 414117419, 420138673, 426132529, 432098880, 438037618, 443948636, 449831828, 455687091, 461514321,
  467313415, 473084272, 478826792, 484540876, 490226425, 495883342, 501511532, 507110898, 512681348, 518222788,
  523735126, 529218271, 534672134, 540096626, 545491660, 550857148, 556193006, 561499149, 566775494, 572021959,
  577238462, 582424925, 587581267, 592707412, 597803283, 602868804, 607903901, 612908500, 617882531, 622825921,
  627738600, 632620501, 637471555, 642291696, 647080859, 651838979, 656565992, 661261838, 665926455, 670559783,
  675161764, 679732340, 684271455, 688779053, 693255081, 697699484, 702112212, 706493213, 710842437, 715159837,
  719445363, 723698971, 727920614, 732110248, 736267831, 740393319, 744486673, 748547852, 752576817, 756573530,
  760537956, 764470058, 768369802, 772237154, 776072082, 779874554, 783644541, 787382013, 791086942, 794759301,
  798399063, 802006203, 805580698, 809122524, 812631660, 816108083, 819551776, 822962717, 826340890, 829686277,
  832998862, 836278631, 839525569, 842739663, 845920901, 849069272, 852184765, 855267372, 858317085, 861333895,
  864317797, 867268785, 870186855, 873072002, 875924225, 878743521, 881529890, 884283331, 887003846, 889691437,
  892346105, 894967855, 897556692, 900112619, 902635644, 905125774, 907583017, 910007380, 912398874, 914757510,
  917083298, 919376250, 921636379, 923863700, 926058225, 928219972, 930348955, 932445191, 934508698, 936539495,
  938537601, 940503035, 942435818, 944335971, 946203517, 948038479, 949840880, 951610744, 953348096, 955052963,
  956725371, 958365346, 959972917, 961548113, 963090961, 964601493, 966079740, 967525734, 968939510, 970321103,
  971670551, 972987890, 974273162, 975526406, 976747665, 977936983, 979094404, 980219973, 981313738, 982375747,
  983406049, 984404695, 985371736, 986307224, 987211214, 988083760, 988924918, 989734744, 990513297, 991260635,
  991976817, 992661904, 993315957, 993939040, 994531214, 995092545, 995623097, 996122936, 996592129, 997030742,
  997438845, 997816505, 998163793, 998480779, 998767534, 999024129, 999250638, 999447134, 999613690, 999750380,
  999857281, 999934466, 999982014, 1000000000, 999988502, 999947598, 999877367, 999777888, 999649239, 999491502,
  999304757, 999089085, 998844568, 998571287, 998269325, 997938765, 997579690, 997192183, 996776330, 996332215,
  995859921, 995359535, 994831143, 994274829, 993690681, 993078785, 992439228, 991772096, 991077479, 990355463,
  989606136, 988829588, 988025906, 987195179, 986337496, 985452948, 984541622, 983603610, 982639000, 981647884,
  980630351, 979586491, 978516397, 977420158, 976297866, 975149611, 973975485, 972775579, 971549986, 970298795,
  969022101, 967719993, 966392564, 965039907, 963662113, 962259275, 960831484, 959378834, 957901416, 956399324,
  954872649, 953321483, 951745921, 950146054, 948521975, 946873776, 945201550, 943505390, 941785388, 940041637,
  938274230, 936483259, 934668817, 932830996, 930969888, 929085587, 927178185, 925247773, 923294445, 921318292,
  919319407, 917297882, 915253808, 913187279, 911098385, 908987299, 906854191, 904699231, 902522588, 900324427,
  898104914, 895864214, 893602489, 891319902, 889016612, 886692779, 884348561, 881984115, 879599597, 877195160,
  874770958, 872327144, 869863867, 867381278, 864879525, 862358755, 859819116, 857260752, 854683806, 852088423,
  849474743, 846842908, 844193058, 841525330, 838839862, 836136792, 833416253, 830678381, 827923309, 825151169,
  822362093, 819556210, 816733651, 813894543, 811039013, 808167189, 805279194, 802375155, 799455193, 796519433,
  793567994, 790600998, 787618564, 784620812, 781607858, 778579821, 775536815, 772478957, 769406360, 766319137,
  763217402, 760101266, 756970839, 753826232, 750667553, 747494911, 744308414, 741108168, 737894278, 734666849,
  731425987, 728171793, 724904371, 721623823, 718330249, 715023749, 711704423, 708372370, 705027688, 701670473,
  698300822, 694918831, 691524595, 688118207, 684699762, 681269352, 677827069, 674373004, 670907249, 667429892,
  663941024, 660440733, 656929106, 653406231, 649872195, 646327083, 642770980, 639203971, 635626140, 632037570,
  628438344, 624828544, 621208251, 617577545, 613936507, 610285217, 606623753, 602952193, 599270616, 595579097,
  591877714, 588166543, 584445659, 580715136, 576975049, 573225471, 569466475, 565698134, 561920520, 558133703,
  554337756, 550532747, 546718747, 542895824, 539064048, 535223487, 531374208, 527516278, 523649764, 519774731,
  515891246, 511999373, 508099177, 504190722, 500282267, 496373812, 492465357, 488556902, 484648447, 480739992,
  476831537, 472923082, 469014627, 465106172, 461197717, 457289262, 453380807, 449472352, 445563897, 441655442,
  437746987, 433838532, 429930077, 426021622, 422113167, 418204712, 414296257, 410387802, 406479347, 402570892,
  398662437, 394753982, 390845527, 386937072, 383028617, 379120162, 375211707, 371303252, 367394797, 363486342,
  359577887, 355669432, 351760977, 347852522, 343944067, 340035612, 336127157, 332218702, 328310247, 324401792,
  320493337, 316584882, 312676427, 308767972, 304859517, 300951062, 297042607, 293134152, 289225697, 285317242,
  281408787, 277500332, 273591877, 269683422, 265774967, 261866512, 257958057, 254049602, 250141147, 246232692,
  242324237, 238415782, 234507327, 230598872, 226690417, 222781962, 218873507, 214965052, 211056597, 207148142,
  203239687, 199331232, 195422777, 191514322, 187605867, 183697412, 179788957, 175880502, 171972047, 168063592,
  164155137, 160246682, 156338227, 152429772, 148521317, 144612862, 140704407, 136795952, 132887497, 128979042,
  125070587, 121162132, 117253677, 113345222, 109436767, 105528312, 101619856, 97711400, 93802944, 89894488,
  85986032, 82077576, 78169120, 74260664, 70352208, 66443752, 62535296, 58626840, 54718384, 50809928,
  46901472, 42993016, 39084560, 35176104, 31267648, 27359192, 23450736, 19542280, 15633824, 11725368,
  7816912, 3908456, 0]

private def u130 : List Nat :=
[0, 213577373, 426435166, 638573379, 849992012, 1060691063, 1270670532, 1479930419, 1688470723, 1896291445,
  2103392585, 2309774144, 2515436122, 2720378522, 2924601343, 3128104588, 3330888259, 3532952359, 3734296889, 3934921853,
  4134827254, 4334013095, 4532479379, 4730226111, 4927253295, 5123560936, 5319149039, 5514017607, 5708166647, 5901596164,
  6094306164, 6286296652, 6477567636, 6668119121, 6857951115, 7047063624, 7235456655, 7423130216, 7610084314, 7796318958,
  7981834153, 8166629909, 8350706233, 8534063133, 8716700617, 8898618694, 9079817371, 9260296656, 9440056558, 9619097084,
  9797418243, 9975020042, 10151902488, 10328065590, 10503509354, 10678233787, 10852238895, 11025524685, 11198091163, 11369938334,
  11541066203, 11711474774, 11881164051, 12050134037, 12218384735, 12385916146, 12552728272, 12718821112, 12884194666, 13048848930,
  13212783902, 13375999577, 13538495950, 13700273013, 13861330758, 14021669175, 14181288251, 14340187973, 14498368326, 14655829293,
  14812570857, 14968592999, 15123895700, 15278478940, 15432342698, 15585486951, 15737911679, 15889616859, 16040602468, 16190868485,
  16340414886, 16489241650, 16637348754, 16784736176, 16931403895, 17077351890, 17222580140, 17367088625, 17510877326, 17653946224,
  17796295301, 17937924540, 18078833927, 18219023444, 18358493078, 18497242817, 18635272648, 18772582561, 18909172546, 19045042595,
  19180192701, 19314622858, 19448333062, 19581323310, 19713593600, 19845143932, 19975974307, 20106084727, 20235475196, 20364145720,
  20492096307, 20619326965, 20745837705, 20871628536, 20996699473, 21121050531, 21244681725, 21367593074, 21489784596, 21611256312,
  21732008244, 21852040415, 21971352850, 22089945574, 22207818615, 22324972000, 22441405760, 22557119924, 22672114525, 22786389595,
  22899945167, 23012781276, 23124897958, 23236295248, 23346973183, 23456931801, 23566171141, 23674691239, 23782492136, 23889573871,
  23995936483, 24101580012, 24206504499, 24310709983, 24414196504, 24516964101, 24619012814, 24720342682, 24820953743, 24920846035,
  25020019595, 25118474460, 25216210664, 25313228242, 25409527227, 25505107650, 25599969541, 25694112928, 25787537838, 25880244296,
  25972232324, 26063501942, 26154053168, 26243886016, 26333000499, 26421396627, 26509074405, 26596033837, 26682274919, 26767797648,
  26852602015, 26936688007, 27020055605, 27102704788, 27184635527, 27265847789, 27346341536, 27426116722, 27505173297, 27583511203,
  27661130375, 27738030741, 27814212220, 27889674725, 27964418159, 28038442415, 28111747377, 28184332919, 28256198904, 28327345183,
  28397771594, 28467477963, 28536464102, 28604729806, 28672274855, 28739099010, 28805202051, 28870583777, 28935244003, 28999182560,
  29062399296, 29124894074, 29186666778, 29247717303, 29308045558, 29367651467, 29426534968, 29484696012, 29542134564, 29598850602,
  29654844116, 29710115108, 29764663591, 29818489591, 29871593143, 29923974294, 29975633102, 30026569632, 30076783960, 30126276172,
  30175046361, 30223094629, 30270421086, 30317025849, 30362909043, 30408070800, 30452511258, 30496230562, 30539228863, 30581506316,
  30623063082, 30663899327, 30704015221, 30743410939, 30782086658, 30820042560, 30857278834, 30893795683, 30929593309, 30964671918,
  30999031715, 31032672906, 31065595697, 31097800295, 31129286904, 31160055734, 31190106993, 31219440887, 31248057619, 31275957390,
  31303140398, 31329606838, 31355356901, 31380390774, 31404708640, 31428310677, 31451197059, 31473367954, 31494823524, 31515563925,
  31535589307, 31554899816, 31573495592, 31591376765, 31608543458, 31624995784, 31640733847, 31655757743, 31670067556, 31683663361,
  31696545221, 31708713187, 31720167299, 31730907585, 31740934059, 31750246722, 31758845562, 31766730554, 31773901654, 31780358805,
  31786101932, 31791130944, 31795445733, 31799046170, 31801932111, 31804103389, 31805559818, 31806301191, 31806327279, 31805637831,
  31804232571, 31802111199, 31799273389, 31795718789, 31791447020, 31786457673, 31780750310, 31774324464, 31767179634, 31759315286,
  31750730851, 31741425723, 31731399258, 31720650770, 31709179533, 31696984776, 31684065681, 31670421383, 31656050965, 31640953456,
  31625127828, 31608572992, 31591287793, 31573271010, 31554521346, 31535037427, 31514817794, 31493860895, 31472165079, 31449728585,
  31426549532, 31402625903, 31377955528, 31352536063, 31326364954, 31299444322, 31271776337, 31243363046, 31214206336, 31184308139,
  31153670351, 31122295551, 31090184957, 31057340396, 31023763657, 30989456492, 30954420616, 30918657707, 30882169404, 30844957310,
  30807022945, 30768367836, 30728993474, 30688901311, 30648092763, 30606569205, 30564331929, 30521382236, 30477721388, 30433350610,
  30388271086, 30342483914, 30295990202, 30248791020, 30200887397, 30152280323, 30102970749, 30052959585, 30002247702, 29950835876,
  29898724897, 29845915514, 29792408433, 29738204322, 29683303804, 29627708136, 29571419090, 29514437032, 29456762397, 29398395462,
  29339336458, 29279585691, 29219143302, 29158009387, 29096184725, 29033669312, 28970463096, 28906565977, 28841977807, 28776698388,
  28710727472, 28644064893, 28576710300, 28508663289, 28439923404, 28370490274, 28300363332, 28229541956, 28158025612, 28085813561,
  28012905450, 27939300568, 27864997990, 27789996732, 27714295744, 27637893912, 27560790216, 27482983405, 27404472160, 27325255090,
  27245330731, 27164697719, 27083354436, 27001299188, 26918530198, 26835045871, 26750844401, 26665923491, 26580281175, 26493915298,
  26406823436, 26319003382, 26230452485, 26141168385, 26051148168, 25960389107, 25868888274, 25776642602, 25683648926, 25589903920,
  25495404086, 25400145807, 25304125314, 25207338677, 25109781815, 25011450428, 24912340220, 24812446501, 24711764373, 24610288717,
  24508014180, 24404935154, 24301045769, 24196339866, 24090810984, 23984452331, 23877256849, 23769216981, 23660324754, 23550571740,
  23439949010, 23328447083, 23216055871, 23102764605, 22988561788, 22873435002, 22757370841, 22640354754, 22522370845, 22403401627,
  22283427658, 22162427095, 22040375028, 21917241759, 21793632842, 21669556199, 21544998451, 21419940613, 21294390628, 21168345614,
  21041896267, 20914868286, 20787341957, 20659314269, 20530782169, 20401742561, 20272192306, 20142128225, 20011547090, 19880439727,
  19748808723, 19616650709, 19483962269, 19350739935, 19216980187, 19082673264, 18947821738, 18812421927, 18676470106, 18539962467,
  18402888688, 18265251328, 18127046423, 17988269917, 17848917702, 17708985603, 17568469377, 17427364707, 17285660279, 17143358566,
  17000455031, 16856945054, 16712823935, 16568086893, 16422816834, 16277082136, 16130701460, 15983684419, 15836010734, 15687674905,
  15538686719, 15389025088, 15238684218, 15087753227, 14936130921, 14783811121, 14630787550, 14477053770, 14322603226, 14167429240,
  14011542110, 13854917674, 13697548810, 13539428201, 13380566403, 13220937736, 13060534410, 12899367133, 12737408966, 12574709103,
  12411220685, 12246915457, 12081784413, 11915818275, 11749007547, 11581363339, 11412854740, 11243471468, 11073202983, 10902038404,
  10729989043, 10557020885, 10383122075, 10208280424, 10032517674, 9855804675, 9678076043, 9499372328, 9319667057, 9138923115,
  8957166361, 8774336635, 8590469361, 8405490143, 8219420183, 8032230689, 7843900839, 7654414722, 7463748065, 7271875391,
  7078777802, 6884431664, 6688812478, 6491896519, 6293651476, 6094073313, 5893106699, 5690719805, 5486879072, 5281548766,
  5074690694, 4866265076, 4656228356, 4444535109, 4231135996, 4015989571, 3799023970, 3580177394, 3359382816, 3136566713,
  2911648396, 2684539439, 2455141282, 2223348363, 1989029588, 1752043993, 1512229474, 1269396447, 1023322390, 773735643,
  520304427, 262608277, 0]

private def c170_out : List Nat :=
[0, 178905954, 357211382, 534916284, 712020660, 888524513, 1064427844, 1239730655, 1414432950, 1588534732,
  1762036005, 1934936773, 2107237042, 2278936816, 2450036101, 2620534903, 2790433227, 2959731080, 3128428469, 3296525400,
  3464021879, 3630917914, 3797213511, 3962908677, 4128003419, 4292497743, 4456391656, 4619685164, 4782378273, 4944470989,
  5105963318, 5266855264, 5427146832, 5586838027, 5745928851, 5904419308, 6062309400, 6219599129, 6376288495, 6532377498,
  6687866137, 6842754410, 6997042315, 7150729847, 7303817000, 7456303768, 7608190143, 7759476116, 7910161676, 8060246810,
  8209731505, 8358615744, 8506899510, 8654582783, 8801665541, 8948147761, 9094029416, 9239310478, 9383990917, 9528070698,
  9671549786, 9814428142, 9956705724, 10098382487, 10239458383, 10379933360, 10519807364, 10659080336, 10797752214, 10935822931,
  11073292416, 11210160595, 11346427388, 11482092710, 11617156472, 11751618580, 11885478933, 12018737425, 12151393945, 12283448373,
  12414900584, 12545750445, 12675997816, 12805642548, 12934684484, 13063123457, 13190959309, 13318191892, 13444821069, 13570846715,
  13696268714, 13821086957, 13945301345, 14068911785, 14191918195, 14314320498, 14436118626, 14557312518, 14677902121, 14797887389,
  14917268282, 15036044768, 15154216821, 15271784422, 15388747559, 15505106225, 15620860419, 15736010147, 15850555420, 15964496255,
  16077832675, 16190564708, 16302692390, 16414215759, 16525134859, 16635449740, 16745160455, 16854267062, 16962769623, 17070668205,
  17177962878, 17284653717, 17390740800, 17496224210, 17601104032, 17705380355, 17809053271, 17912122876, 18014589270, 18116452553,
  18217712830, 18318370208, 18418424799, 18517876714, 18616726068, 18714972976, 18812617557, 18909659931, 19006100220, 19101938547,
  19197175037, 19291809817, 19385843013, 19479274754, 19572105169, 19664334388, 19755962541, 19846989760, 19937416177, 20027241923,
  20116467129, 20205091928, 20293116451, 20380540829, 20467365193, 20553589674, 20639214400, 20724239500, 20808665102, 20892491333,
  20975718317, 21058346178, 21140375038, 21221805017, 21302636234, 21382868805, 21462502848, 21541538483, 21619975828, 21697814997,
  21775056102, 21851699251, 21927744548, 22003192094, 22078041986, 22152294320, 22225949188, 22299006676, 22371466867, 22443329838,
  22514595662, 22585264405, 22655336130, 22724810893, 22793688746, 22861969733, 22929653893, 22996741260, 23063231860, 23129125713,
  23194422832, 23259123226, 23323226896, 23386733835, 23449644030, 23511957458, 23573674088, 23634793882, 23695316793, 23755242764,
  23814571730, 23873303615, 23931438335, 23988975795, 24045915891, 24102258506, 24158003515, 24213150781, 24267700155, 24321651476,
  24375004571, 24427759255, 24479915329, 24531472581, 24582430786, 24632789703, 24682549079, 24731708643, 24780268111, 24828227181,
  24875585536, 24922342842, 24968498745, 25014052875, 25059004842, 25103354237, 25147100630, 25190243570, 25232782587, 25274717185,
  25316046846, 25356771027, 25396889160, 25436400649, 25475304872, 25513601176, 25551288879, 25588367266, 25624835591, 25660693070,
  25695938883, 25730572171, 25764592033, 25797997524, 25830787652, 25862961374, 25894517595, 25925455160, 25955772852, 25985469384,
  26014543393, 26042993433, 26070817963, 26098015332, 26124583757, 26150524658, 26175839434, 26200529829, 26224597736, 26248044483,
  26270871378, 26293079687, 26314670681, 26335645614, 26356005721, 26375752219, 26394886281, 26413409086, 26431321796, 26448625554,
  26465321485, 26481410668, 26496894137, 26511772961, 26526048245, 26539720967, 26552792058, 26565262541, 26577133392, 26588405597,
  26599080263, 26609158282, 26618640496, 26627527758, 26635820960, 26643520916, 26650628422, 26657144255, 26663069171, 26668403908,
  26673149215, 26677305821, 26680874405, 26683855627, 26686250158, 26688058650, 26689281796, 26689920207, 26689974379, 26689444852,
  26688332146, 26686637310, 26684360363, 26681501796, 26678062078, 26674041659, 26669440968, 26664260411, 26658500375, 26652161225,
  26645243270, 26637746832, 26629672212, 26621019688, 26611789517, 26601981933, 26591597112, 26580635244, 26569096495, 26556981009,
  26544288907, 26531020247, 26517175104, 26502753528, 26487755545, 26472181156, 26456030338, 26439303043, 26421999199, 26404118666,
  26385661320, 26366627011, 26347015564, 26326826775, 26306060415, 26284716743, 26262796419, 26240299032, 26217224230, 26193571544,
  26169340476, 26144530588, 26119141320, 26093172081, 26066622808, 26039492844, 26011781498, 25983488047, 25954611734, 25925151769,
  25895107325, 25864477642, 25833261822, 25801458931, 25769067996, 25736088113, 25702518231, 25668357260, 25633604180, 25598257817,
  25562317295, 25525781466, 25488649023, 25450918613, 25412588838, 25373658251, 25334125478, 25293988973, 25253247138, 25211898321,
  25169940818, 25127372999, 25084193045, 25040399077, 24995989156, 24950961482, 24905314094, 24859044658, 24812151091, 24764631167,
  24716482456, 24667702692, 24618289270, 24568239809, 24517551502, 24466221684, 24414247537, 24361626137, 24308354482, 24254429446,
  24199847770, 24144606104, 24088700978, 24032128798, 23974885851, 23916968256, 23858372131, 23799093290, 23739127385, 23678469896,
  23617116118, 23555061149, 23492299881, 23428826980, 23364636874, 23299723735, 23234081524, 23167703814, 23100583850, 23032714523,
  22964088332, 22894697344, 22824533150, 22753586809, 22681848810, 22609308924, 22535956150, 22461778592, 22386763303, 22310896097,
  22234161258, 22156541191, 22078015889, 21998561277, 21918718864, 21838486910, 21757925254, 21677061142, 21595800152, 21514140482,
  21432076044, 21349609262, 21266738277, 21183461208, 21099776156, 21015676812, 20931165628, 20846240644, 20760899877, 20675141326,
  20588958446, 20502344607, 20415306851, 20327852305, 20239960358, 20151624151, 20062860231, 19973661707, 19884031117, 19793990152,
  19703503036, 19612562625, 19521171411, 19429336821, 19337046650, 19244298468, 19151089807, 19057418189, 18963281094, 18868681076,
  18773615587, 18678076873, 18582062278, 18485574390, 18388610520, 18291178589, 18193265214, 18094851409, 17995945112, 17896543440,
  17796737085, 17696351744, 17595467701, 17494081940, 17392191406, 17289793000, 17186883581, 17083459964, 16979518920, 16875051270,
  16770059599, 16664540535, 16558490657, 16451906494, 16344784524, 16237114980, 16128900431, 16020137192, 15910821534, 15800949645,
  15690511198, 15579508749, 15467938330, 15355795880, 15243077287, 15129778372, 15015894886, 14901422509, 14786349921, 14670679592,
  14554406978, 14437527455, 14320036318, 14201928780, 14083287742, 13964181577, 13844428940, 13724039439, 13602992788, 13481283481,
  13358921299, 13235885148, 13112169228, 12987862649, 12862864212, 12737167729, 12610766917, 12483655331, 12355826408, 12227273462,
  12098006784, 11968002202, 11837252587, 11705750614, 11573506829, 11440495543, 11306708956, 11172157766, 11036815026, 10900729919,
  10763855574, 10626163726, 10487645357, 10348291178, 10208091681, 10067057963, 9925159100, 9782384797, 9638724499, 9494167311,
  9348724530, 9202362126, 9055068227, 8906830628, 8757671053, 8607560333, 8456433067, 8304329783, 8151223988, 7997078545,
  7841919291, 7685686041, 7528414195, 7370029332, 7210552624, 7049955252, 6888216361, 6725320010, 6561241891, 6395956491,
  6229444874, 6061683365, 5892647421, 5722313272, 5550648557, 5377649187, 5203259774, 5027448429, 4850181526, 4671423261,
  4491135360, 4309277959, 4125807410, 3940678185, 3753840832, 3565253780, 3374845024, 3182552607, 2988309323, 2792041445,
  2593668047, 2393100428, 2190239701, 1984979915, 1777189499, 1566726890, 1353429218, 1137105875, 917532907, 694436506,
  467481311, 236239694, 0]

private def c171_out : List Nat :=
[0, 178292765, 355987592, 533084482, 709583436, 885484457, 1060787547, 1235492709, 1409599948, 1583109267,
  1756020671, 1928334164, 2100049752, 2271167441, 2441687236, 2611609143, 2780933169, 2949659319, 3117787601, 3285318021,
  3452250585, 3618585300, 3784322173, 3949461210, 4114002417, 4277945801, 4441291368, 4604039123, 4766189072, 4927741220,
  5088695572, 5249052132, 5408810903, 5567971889, 5726535092, 5884500513, 6041868154, 6198638015, 6354810096, 6510384394,
  6665360908, 6819739633, 6973520565, 7126703697, 7279289023, 7431276534, 7582666219, 7733458067, 7883652065, 8033248198,
  8182246449, 8330646800, 8478449230, 8625653717, 8772260236, 8918268760, 9063679260, 9208491704, 9352706058, 9496322285,
  9639340345, 9781760195, 9923581789, 10064805078, 10205430010, 10345456529, 10484884576, 10623714087, 10761944994, 10899577226,
  11036610707, 11173045357, 11308881090, 11444117816, 11578755439, 11712793858, 11846232965, 11979072648, 12111312787, 12242953256,
  12373993921, 12504434641, 12634275266, 12763515639, 12892155591, 13020194964, 13147633608, 13274471385, 13400708169, 13526343841,
  13651378292, 13775811421, 13899643134, 14022873345, 14145501977, 14267528959, 14388954228, 14509777728, 14629999410, 14749619233,
  14868637162, 14987053169, 15104867231, 15222079333, 15338689465, 15454697624, 15570103812, 15684908036, 15799110311, 15912710656,
  16025709096, 16138105662, 16249900390, 16361093320, 16471684497, 16581673971, 16691061796, 16799848030, 16908032736, 17015615980,
  17122597833, 17228978369, 17334757665, 17439935803, 17544512867, 17648488945, 17751864129, 17854638513, 17956812194, 18058385272,
  18159357848, 18259730030, 18359501925, 18458673641, 18557245291, 18655216987, 18752588844, 18849360980, 18945533512, 19041106561,
  19136080247, 19230454693, 19324230021, 19417406356, 19509983823, 19601962547, 19693342653, 19784124268, 19874307519, 19963892531,
  20052879432, 20141268347, 20229059402, 20316252722, 20402848432, 20488846656, 20574247518, 20659051139, 20743257640, 20826867141,
  20909879760, 20992295613, 21074114815, 21155337479, 21235963716, 21315993638, 21395427360, 21474264993, 21552506647, 21630152428,
  21707202438, 21783656776, 21859515537, 21934778813, 22009446694, 22083519266, 22156996610, 22229878803, 22302165917, 22373858019,
  22444955171, 22515457429, 22585364844, 22654677462, 22723395323, 22791518460, 22859046901, 22925980667, 22992319773, 23058064227,
  23123214032, 23187769184, 23251729672, 23315095477, 23377866571, 23440042918, 23501624475, 23562611189, 23623002999, 23682799835,
  23742001616, 23800608254, 23858619648, 23916035689, 23972856257, 24029081221, 24084710440, 24139743761, 24194181018, 24248022034,
  24301266619, 24353914571, 24405965672, 24457419694, 24508276392, 24558535509, 24608196770, 24657259887, 24705724555, 24753590453,
  24800857242, 24847524567, 24893592053, 24939059307, 24983925916, 25028191448, 25071855450, 25114917447, 25157376942, 25199233413,
  25240486316, 25281135079, 25321179105, 25360617769, 25399450417, 25437676364, 25475294895, 25512305261, 25548706678, 25584498324,
  25619679339, 25654248822, 25688205828, 25721549364, 25754278388, 25786391804, 25817888459, 25848767136, 25879026550, 25908665341,
  25937682064, 25966075180, 25993843042, 26020983872, 26047499069, 26073390013, 26098658427, 26123306183, 26147334590, 26170744938,
  26193538474, 26215716453, 26237280111, 26258230665, 26278569315, 26298297216, 26317415532, 26335925408, 26353827970, 26371124327,
  26387815542, 26403902634, 26419386657, 26434268700, 26448549725, 26462230649, 26475312481, 26487796182, 26499682723, 26510973197,
  26521668480, 26531769403, 26541276804, 26550191562, 26558514479, 26566246336, 26573387898, 26579939909, 26585903095, 26591278192,
  26596065917, 26600266938, 26603881903, 26606911471, 26609356282, 26611217019, 26612494281, 26613188554, 26613300368, 26612830232,
  26611779182, 26610147230, 26607934856, 26605142521, 26601770664, 26597819705, 26593290041, 26588182050, 26582496088, 26576232455,
  26569391465, 26561973411, 26553978562, 26545407168, 26536259454, 26526535589, 26516235756, 26505360113, 26493908798, 26481881924,
  26469279543, 26456101723, 26442348508, 26428019917, 26413115946, 26397636566, 26381581724, 26364951340, 26347745271, 26329963388,
  26311605536, 26292671533, 26273161173, 26253074221, 26232410930, 26211171949, 26189356865, 26166965322, 26143996849, 26120450944,
  26096327166, 26071624953, 26046343713, 26020483377, 25994043286, 25967022748, 25939421039, 25911237401, 25882471042, 25853121136,
  25823186921, 25792667499, 25761561936, 25729869259, 25697588564, 25664718802, 25631258883, 25597207787, 25562564342, 25527327671,
  25491496627, 25455069906, 25418046158, 25380423986, 25342201947, 25303378670, 25263952612, 25223922178, 25183285722, 25142041542,
  25100188013, 25057723321, 25014645593, 24970952895, 24926643432, 24881715248, 24836166017, 24789993663, 24743195967, 24695770506,
  24647715023, 24599026922, 24549703828, 24499742946, 24449141620, 24397897043, 24346006300, 24293466401, 24240274232, 24186426547,
  24131920009, 24076751161, 24020916424, 23964412099, 23907234322, 23849379226, 23790842642, 23731620241, 23671707521, 23611099798,
  23549792191, 23487779614, 23425056757, 23361618073, 23297457760, 23232569805, 23166947810, 23100585052, 23033474455, 22965608552,
  22896979447, 22827578772, 22757397629, 22686426553, 22614655363, 22542073112, 22468667964, 22394427037, 22319336215, 22243379864,
  22166540479, 22088798156, 22010128948, 21931073671, 21851630593, 21771797974, 21691635653, 21611170876, 21530309221, 21449048886,
  21367383783, 21285316336, 21202844686, 21119966952, 21036681235, 20952981226, 20868869377, 20784343728, 20699402296, 20614043080,
  20528259535, 20442045030, 20355406609, 20268351398, 20180858785, 20092921913, 20004557328, 19915758139, 19826526884, 19736885254,
  19646797473, 19556256397, 19465264518, 19373829263, 19281938427, 19189589580, 19096780254, 19003507971, 18909770211, 18815569528,
  18720903374, 18625763995, 18530148735, 18434060182, 18337495647, 18240463051, 18142949011, 18044934541, 17946427579, 17847425242,
  17748018222, 17648032216, 17547547508, 17446561082, 17345069883, 17243070812, 17140560728, 17037536446, 16933994737, 16829926422,
  16725334086, 16620214356, 16514563813, 16408378985, 16301656349, 16194386140, 16086570926, 15978207022, 15869290699, 15759818145,
  15649779033, 15539175919, 15428004835, 15316261720, 15203942462, 15091042881, 14977558730, 14863485688, 14748812435, 14633541441,
  14517668162, 14401187974, 14284096172, 14166387969, 14048146266, 13929439436, 13810086134, 13690095968, 13569448652, 13448138680,
  13326175833, 13203539017, 13080222432, 12956315188, 12831716086, 12706418938, 12580417461, 12453705210, 12326275622, 12198122011,
  12069254668, 11939649421, 11809299141, 11678196503, 11546352053, 11413740102, 11280352850, 11146200995, 11011257590, 10875571818,
  10739096808, 10601804295, 10463685261, 10324730417, 10184930255, 10044295872, 9902796343, 9760421375, 9617160412, 9473002559,
  9327959113, 9181996044, 9035101480, 8887263216, 8738502976, 8588791591, 8438063660, 8286359711, 8133653251, 7979907143,
  7825147224, 7669313309, 7512440798, 7354455270, 7195377897, 7035179860, 6873840304, 6711343288, 6547664504, 6382778439,
  6216666157, 6049303983, 5880667374, 5710732560, 5539467180, 5366867145, 5192877067, 5017465056, 4840597488, 4662238557,
  4482349991, 4300891925, 4117820711, 3933090821, 3746652803, 3558465086, 3368455665, 3176562583, 2982718634, 2786850090,
  2588876027, 2388707743, 2186246351, 1981385900, 1773994819, 1563931545, 1351033208, 1135109200, 915935567, 693238501,
  466682641, 235840359, 0]

private def c172_m0 : List Nat :=
[0, 176312935, 352034314, 527164161, 701702501, 875649359, 1049004759, 1221768727, 1393941288, 1565522468,
  1736512292, 1906910785, 2076717972, 2245933879, 2414558531, 2582591954, 2750034172, 2916885209, 3083145090, 3248813840,
  3413891481, 3578378038, 3742273533, 3905577988, 4068291426, 4230413868, 4391945334, 4552885845, 4713235419, 4872994075,
  5032161831, 5190738703, 5348724708, 5506119859, 5662924171, 5819137656, 5974760325, 6129792187, 6284233252, 6438083527,
  6591343017, 6744011726, 6896089657, 7047576810, 7198473185, 7348778778, 7498493584, 7647617596, 7796150805, 7944093199,
  8091444764, 8238205484, 8384375340, 8529954310, 8674942370, 8819339493, 8963145648, 9106360801, 9248984916, 9391017952,
  9532459866, 9673310610, 9813570132, 9953238377, 10092315285, 10230800791, 10368694827, 10505997319, 10642708188, 10778827350,
  10914354716, 11049290190, 11183633670, 11317385048, 11450544209, 11583111032, 11715085386, 11846467134, 11977256129, 12107452215,
  12237055245, 12366065080, 12494481591, 12622304656, 12749534164, 12876170014, 13002212115, 13127660382, 13252514738, 13376775113,
  13500441444, 13623513676, 13745991761, 13867875656, 13989165326, 14109860742, 14229961882, 14349468730, 14468381275, 14586699513,
  14704423445, 14821553078, 14938088425, 15054029503, 15169376334, 15284128947, 15398287374, 15511851655, 15624821833, 15737197955,
  15848980074, 15960168246, 16070762531, 16180762994, 16290169703, 16398982730, 16507202150, 16614828042, 16721860488, 16828299573,
  16934145386, 17039398018, 17144057563, 17248124119, 17351597786, 17454478665, 17556766861, 17658462481, 17759565635, 17860076434,
  17959994991, 18059321420, 18158055837, 18256198359, 18353749104, 18450708193, 18547075747, 18642851888, 18738036738, 18832630421,
  18926633061, 19020044782, 19112865709, 19205095968, 19296735683, 19387784979, 19478243981, 19568112814, 19657391601, 19746080466,
  19834179532, 19921688920, 20008608751, 20094939145, 20180680220, 20265832094, 20350394882, 20434368698, 20517753654, 20600549860,
  20682757424, 20764376452, 20845407051, 20925849330, 21005703395, 21084969349, 21163647293, 21241737322, 21319239530, 21396154005,
  21472480832, 21548220095, 21623371872, 21697936239, 21771913264, 21845303013, 21918105545, 21990320914, 22061949170, 22132990356,
  22203444510, 22273311664, 22342591843, 22411285068, 22479391352, 22546910702, 22613843118, 22680188594, 22745947119, 22811118673,
  22875703228, 22939700749, 23003111191, 23065934503, 23128170625, 23189819486, 23250881008, 23311355102, 23371241671, 23430540607,
  23489251792, 23547375098, 23604910386, 23661857507, 23718216299, 23773986589, 23829168192, 23883760909, 23937764530, 23991178832,
  24044003577, 24096238513, 24147883375, 24198937882, 24249401738, 24299274632, 24348556235, 24397246202, 24445344170, 24492849759,
  24539762570, 24586082184, 24631808163, 24676940048, 24721477359, 24765419593, 24808766225, 24851516705, 24893670457, 24935226881,
  24976185347, 25016545199, 25056305749, 25095466279, 25134026038, 25171984241, 25209340065, 25246092650, 25282241094, 25317784452,
  25352721733, 25387051897, 25420773851, 25453886445, 25486388467, 25518278638, 25549555604, 25580217927, 25610264079, 25639692423,
  25668501195, 25696691762, 25724265473, 25751223661, 25777567639, 25803299061, 25828419730, 25852930890, 25876833766, 25900129542,
  25922819408, 25944904536, 25966386082, 25987265183, 26007542933, 26027220433, 26046298768, 26064779004, 26082662189, 26099949327,
  26116641379, 26132739339, 26148244238, 26163156981, 26177478428, 26191209530, 26204351193, 26216904331, 26228869981, 26240248964,
  26251042055, 26261250040, 26270873743, 26279913912, 26288371277, 26296246549, 26303540420, 26310253565, 26316386669, 26321940398,
  26326915368, 26331312178, 26335131438, 26338373738, 26341039712, 26343129911, 26344644773, 26345584779, 26345950392, 26345742598,
  26344961365, 26343607128, 26341680301, 26339181278, 26336110433, 26332468120, 26328254672, 26323470401, 26318115564, 26312190432,
  26305695254, 26298630258, 26290995651, 26282791618, 26274018285, 26264675795, 26254764266, 26244283794, 26233234454, 26221616259,
  26209429237, 26196673393, 26183348709, 26169455142, 26154992625, 26139961068, 26124360355, 26108190306, 26091450756, 26074141514,
  26056262363, 26037813061, 26018793340, 25999203414, 25979043893, 25958314331, 25937014340, 25915143415, 25892701023, 25869686690,
  25846099824, 25821939801, 25797206519, 25771899289, 25746017389, 25719560065, 25692526531, 25664915965, 25636727514, 25607960387,
  25578613659, 25548686368, 25518177515, 25487086169, 25455411253, 25423151654, 25390306325, 25356874069, 25322853983, 25288244896,
  25253045479, 25217254359, 25180870117, 25143891286, 25106316473, 25068144114, 25029372593, 24990000242, 24950025340, 24909446241,
  24868261111, 24826468059, 24784065132, 24741050515, 24697422235, 24653177949, 24608315565, 24562832847, 24516727358, 24469996824,
  24422638635, 24374650402, 24326029316, 24276772710, 24226877762, 24176341547, 24125161064, 24073333188, 24020854664, 23967722146,
  23913932169, 23859481146, 23804365372, 23748580977, 23692124088, 23634990533, 23577175980, 23518675925, 23459485683, 23399600373,
  23339014912, 23277723991, 23215722069, 23153003348, 23089561823, 23025391105, 22960484482, 22894834890, 22828434878, 22761276568,
  22693351611, 22624651132, 22555165692, 22484885142, 22413798569, 22341894176, 22269159126, 22195579356, 22121139292, 22045821501,
  21969606165, 21892469443, 21814948356, 21737041200, 21658746243, 21580061745, 21501047545, 21421730889, 21342017355, 21261905141,
  21181388159, 21100468833, 21019145304, 20937415691, 20855278095, 20772726208, 20689762480, 20606384952, 20522591641, 20438380546,
  20353745122, 20268678739, 20183188439, 20097281349, 20010936858, 19924148107, 19836931643, 19749280575, 19661197441, 19572703932,
  19483764272, 19394371317, 19304527559, 19214240425, 19123497710, 19032296984, 18940635779, 18848511617, 18755921978, 18662869416,
  18569351383, 18475360125, 18380892986, 18285952554, 18190536140, 18094651665, 17998285746, 17901419397, 17804060556, 17706206340,
  17607947441, 17509109556, 17409772969, 17309934664, 17209591586, 17108740636, 17007378673, 16905502512, 16803108924, 16700188730,
  16596744515, 16492772907, 16388270485, 16283233778, 16177659264, 16071537176, 15964870083, 15857654301, 15749886099, 15641561666,
  15532670675, 15423215682, 15313192719, 15202597725, 15091426588, 14979675129, 14867339099, 14754414178, 14640889047, 14526766174,
  14412041016, 14296708949, 14180765268, 14064205186, 13947111604, 13829552895, 13711347714, 13592505669, 13473006474, 13352844623,
  13232029897, 13110541202, 12988372738, 12865613615, 12742162634, 12618013607, 12493160251, 12367596121, 12241314654, 12114309164,
  11986589942, 11858132817, 11728930658, 11598976141, 11468279812, 11336815982, 11204576851, 11071573118, 10937777834, 10803240183,
  10667913295, 10531768903, 10394797990, 10256991267, 10118339226, 9978852964, 9838501557, 9697274710, 9555161868, 9412152136,
  9268256811, 9123441864, 8977695422, 8831005279, 8683393160, 8534829896, 8385250086, 8234694258, 8083135919, 7930537932,
  7776926134, 7622240341, 7466515951, 7309678544, 7151749293, 6992699377, 6832507942, 6671159047, 6508628384, 6344890440,
  6179926279, 6013712226, 5846223739, 5677437046, 5507319787, 5335867873, 5163025916, 4988762027, 4813042580, 4635831771,
  4457091326, 4276781381, 4094858288, 3911276519, 3725986623, 3538947027, 3350085727, 3159340767, 2966644939, 2771924517,
  2575098575, 2376078412, 2174765141, 1971052811, 1764809851, 1555894698, 1344144482, 1129368595, 911343083, 689794138,
  464386399, 234692238, 0]

private def c172_out : List Nat :=
[0, 176307340, 352023142, 527147431, 701680232, 875621570, 1048971470, 1221729958, 1393897058, 1565472796,
  1736457198, 1906850289, 2076652095, 2245862641, 2414481952, 2582510053, 2749946970, 2916792727, 3083047348, 3248710858,
  3413783280, 3578264638, 3742154956, 3905454255, 4068162558, 4230279885, 4391806258, 4552741697, 4713086221, 4872839848,
  5032002597, 5190574484, 5348555525, 5505945734, 5662745125, 5818953711, 5974571503, 6129598511, 6284034744, 6437880209,
  6591134911, 6743798855, 6895872043, 7047354476, 7198246153, 7348547071, 7498257225, 7647376607, 7795905209, 7943843019,
  8091190023, 8237946205, 8384111546, 8529686025, 8674669617, 8819062295, 8962864028, 9106074783, 9248694523, 9390723208,
  9532160794, 9673007234, 9813262476, 9952926464, 10091999139, 10230480436, 10368370287, 10505668618, 10642375350, 10778490399,
  10914013676, 11048945085, 11183284524, 11317031886, 11450187056, 11582749911, 11714720322, 11846098151, 11976883252, 12107075468,
  12236674652, 12365680667, 12494093382, 12621912675, 12749138436, 12875770565, 13001808969, 13127253564, 13252104273, 13376361025,
  13500023759, 13623092419, 13745566956, 13867447328, 13988733500, 14109425444, 14229523136, 14349026561, 14467935709, 14586250575,
  14703971160, 14821097471, 14937629521, 15053567327, 15168910912, 15283660303, 15397815534, 15511376644, 15624343676, 15736716678,
  15848495701, 15959680803, 16070272043, 16180269486, 16289673201, 16398483259, 16506699735, 16614322708, 16721352260, 16827788477,
  16933631447, 17038881261, 17143538014, 17247601803, 17351072728, 17453950891, 17556236396, 17657929349, 17759029862, 17859538046,
  17959454013, 18058777877, 18157509753, 18255649760, 18353198016, 18450154640, 18546519754, 18642293480, 18737475940, 18832067258,
  18926067558, 19019476965, 19112295603, 19204523598, 19296161074, 19387208156, 19477664969, 19567531638, 19656808286, 19745495037,
  19833592013, 19921099336, 20008017127, 20094345506, 20180084591, 20265234499, 20349795346, 20433767246, 20517150310, 20599944649,
  20682150371, 20763767581, 20844796386, 20925236896, 21005089217, 21084353452, 21163029701, 21241118060, 21318618621, 21395531474,
  21471856703, 21547594392, 21622744620, 21697307461, 21771282985, 21844671257, 21917472336, 21989686276, 22061313127, 22132352932,
  22202805729, 22272671550, 22341950420, 22410642360, 22478747382, 22546265494, 22613196696, 22679540982, 22745298340, 22810468751,
  22875052186, 22939048611, 23002457981, 23065280244, 23127515340, 23189163199, 23250223742, 23310696881, 23370582518, 23429880545,
  23488590844, 23546713287, 23604247735, 23661194039, 23717552037, 23773321556, 23828502410, 23883094402, 23937097321, 23990510943,
  24043335031, 24095569333, 24147213583, 24198267501, 24248730790, 24298603139, 24347884220, 24396573687, 24444671178, 24492176312,
  24539088690, 24585407893, 24631133483, 24676265001, 24720801967, 24764743879, 24808090210, 24850840411, 24892993906, 24934550094,
  24975508347, 25015868007, 25055628387, 25094788768, 25133348400, 25171306497, 25208662237, 25245414759, 25281563161, 25317106498,
  25352043780, 25386373966, 25420095963, 25453208621, 25485710729, 25517601006, 25548878098, 25579540569, 25609586889, 25639015423,
  25667824405, 25696015202, 25723589164, 25750547623, 25776891892, 25802623626, 25827744627, 25852256138, 25876159385, 25899455551,
  25922145827, 25944231385, 25965713380, 25986592949, 26006871186, 26026549193, 26045628053, 26064108833, 26081992581, 26099280300,
  26115972951, 26132071529, 26147577064, 26162490461, 26176812580, 26190544372, 26203686743, 26216240607, 26228207000, 26239586743,
  26250380612, 26260589392, 26270213907, 26279254905, 26287713116, 26295589251, 26302884002, 26309598044, 26315732061, 26321286719,
  26326262635, 26330660408, 26334480647, 26337723942, 26340390926, 26342482151, 26343998055, 26344939119, 26345305806, 26345099102,
  26344318974, 26342965857, 26341040165, 26338542293, 26335472614, 26331831482, 26327619230, 26322836169, 26317482557, 26311558665,
  26305064741, 26298001014, 26290367690, 26282164954, 26273392933, 26264051769, 26254141580, 26243662462, 26232614490, 26220997677,
  26208812051, 26196057616, 26182734354, 26168842223, 26154381156, 26139351062, 26123751826, 26107583267, 26090845219, 26073537493,
  26055659871, 26037212111, 26018193944, 25998605585, 25978447644, 25957719675, 25936421289, 25914551981, 25892111219, 25869098529,
  25845513317, 25821354960, 25796623357, 25771317817, 25745437620, 25718982011, 25691950203, 25664341376, 25636154675, 25607389310,
  25578044355, 25548118849, 25517611792, 25486522253, 25454849156, 25422591386, 25389747898, 25356317494, 25322299271, 25287692058,
  25252494526, 25216705302, 25180322966, 25143346052, 25105773167, 25067602746, 25028833174, 24989462782, 24949489850, 24908912731,
  24867729592, 24825938540, 24783537623, 24740525027, 24696898778, 24652656533, 24607796200, 24562315543, 24516212124, 24469483670,
  24422127571, 24374141437, 24325522461, 24276267973, 24226375153, 24175841076, 24124662740, 24072837021, 24020360663, 23967230320,
  23913442527, 23858993697, 23803880125, 23748097941, 23691643272, 23634511946, 23576699630, 23518201821, 23459013834, 23399130788,
  23338547599, 23277258959, 23215259326, 23152542903, 23089103685, 23024935282, 22960030982, 22894383722, 22827986050, 22760830088,
  22692907487, 22624209373, 22554726306, 22484448137, 22413363952, 22341461955, 22268729309, 22195151951, 22120714307, 22045398943,
  21969186042, 21892051763, 21814533119, 21736628405, 21658335891, 21579653835, 21500642077, 21421327863, 21341616772, 21261507001,
  21180992461, 21100075577, 21018754490, 20937027320, 20854892166, 20772342721, 20689381436, 20606006351, 20522215483, 20438006831,
  20353373850, 20268309909, 20182822052, 20096917404, 20010575355, 19923789046, 19836575025, 19748926399, 19660845708, 19572354642,
  19483417425, 19394026913, 19304185597, 19213900906, 19123160634, 19031962351, 18940303588, 18848181868, 18755594672, 18662544553,
  18569028963, 18475040148, 18380575452, 18285637463, 18190223492, 18094341459, 17997977983, 17901114076, 17803757678, 17705905905,
  17607649449, 17508814007, 17409479862, 17309644000, 17209303364, 17108454857, 17007095337, 16905221619, 16802830473, 16699912722,
  16596470949, 16492501783, 16388001803, 16282967539, 16177395467, 16071275822, 15964611172, 15857397832, 15749632073, 15641310083,
  15532421535, 15422968985, 15312948464, 15202355913, 15091187219, 14979438202, 14867104615, 14754182136, 14640659447, 14526539016,
  14411816300, 14296486675, 14180545436, 14063987797, 13946896658, 13829340391, 13711137653, 13592298050, 13472801298, 13352641890,
  13231829607, 13110343355, 12988177334, 12865420654, 12741972115, 12617825531, 12492974617, 12367412930, 12241133905, 12114130858,
  11986414078, 11857959395, 11728759679, 11598807605, 11468113719, 11336652331, 11204415642, 11071414351, 10937621510, 10803086301,
  10667761855, 10531619905, 10394651435, 10256847155, 10118197556, 9978713736, 9838364771, 9697140366, 9555029966, 9412022677,
  9268129795, 9123317290, 8977573290, 8830885590, 8683275914, 8534715093, 8385137726, 8234584341, 8083028444, 7930432900,
  7776823544, 7622140193, 7466418246, 7309583281, 7151656472, 6992608998, 6832420006, 6671073554, 6508545334, 6344809833,
  6179848115, 6013636505, 5846150460, 5677366209, 5507251393, 5335801922, 5162962408, 4988700961, 4812983957, 4635775590,
  4457037588, 4276730086, 4094809436, 3911230110, 3725942656, 3538905502, 3350046645, 3159304127, 2966610741, 2771892761,
  2575069261, 2376051540, 2174740712, 1971030825, 1764790307, 1555877597, 1344129824, 1129356380, 911333311, 689786809,
  464381513, 234689795, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 592 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 462 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101370909 102156730 1000000 tailC_130_1024 462 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 314751280813 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    314751280813 * 785821 ^ 100 ≤ 11 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 11 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 592, (runPrimalTours 592 130 1024 100 (gsInitList180 592)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 592) (b := 130) (epsP := 1024) (s_sub_b := 462) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101370909) (bp := 102156730) (p := 785821) (q := 1000000)
    (D := 1000000000) (A := 314751280813) (B := 11) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 592 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 422) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 592 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 421) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 592 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 420) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 592 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 420) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 592 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 592 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 592 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 592 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 592 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 592 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 592 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 592 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 176307004 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 592 W14_D_FIN W14_EPS_172 (runCone 592 w14OuterCone c172_out) = 176307004 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 176307004 D24 (1913987 * 1913987) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 592 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 592 592 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 592 592 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 592, (gsSchedUQ24_180 592 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 592 w14OuterStages = (runPrimalTours 592 172 W14_EPS_172 20 (runPrimalTours 592 171 W14_EPS_172 1 (runPrimalTours 592 170 W14_EPS_172 9 (runPrimalTours 592 130 W14_EPS_PRE 100 (gsInitList180 592))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 592 w14OuterStages = (runPrimalTours 592 172 44000 20 (runPrimalTours 592 171 44000 1 (runPrimalTours 592 170 44000 9 (runPrimalTours 592 130 1024 100 (gsInitList180 592))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 592, (runPrimalTours 592 170 44000 9 (runPrimalTours 592 130 1024 100 (gsInitList180 592))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 592, (runPrimalTours 592 171 44000 1 (runPrimalTours 592 170 44000 9 (runPrimalTours 592 130 1024 100 (gsInitList180 592)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 592 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 592) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 592) (le_refl 592)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 592) (le_refl 592)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 176307004 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 592 W14_D_FIN W14_EPS_172
            (runCone 592 w14OuterCone (gsSchedUQ24_180 592 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 592 W14_D_FIN W14_EPS_172 (runCone 592 w14OuterCone c172_out) := hmono_n
      _ = 176307004 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((176307004 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1913987 * 1913987 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
