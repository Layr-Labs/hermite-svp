import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 558` Hermite Multiplier (`gamma = 1422844 / 10000 = 142.284400`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x6 -> 171x3 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `166356452` (`gamma_exact = 142.281660 <= 142.284400`).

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
def W14_GAMMA_NUM : Nat := 1422844
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1406919616, 2808787456, 4205603520, 5597367808, 6984080320, 8365741056, 9742350016, 11113907200, 12480412608,
  13841866240, 15198268096, 16549618176, 17895916480, 19237163008, 20573357760, 21904500736, 23230591936, 24551631360, 25867619008,
  27178554880, 28484438976, 29785271296, 31081051840, 32371780608, 33657457600, 34938082816, 36213656256, 37484177920, 38749647808,
  40010065920, 41265432256, 42515746816, 43761009600, 45001220608, 46236379840, 47466487296, 48691542976, 49911546880, 51126499008,
  52336399360, 53541247936, 54741044736, 55935789760, 57125483008, 58310124480, 59489714176, 60664252096, 61833738240, 62998172608,
  64157555200, 65311886016, 66461165056, 67605392320, 68744567808, 69878691520, 71007763456, 72131783616, 73250752000, 74364668608,
  75473533440, 76577346496, 77676107776, 78769817280, 79858475008, 80942080960, 82020635136, 83094137536, 84162588160, 85225987008,
  86284334080, 87337629376, 88385872896, 89429064640, 90467204608, 91500292800, 92528329216, 93551313856, 94569246720, 95582127808,
  96589957120, 97592734656, 98590460416, 99583134400, 100570756608, 101553327040, 102530845696, 103503312576, 104470727680, 105433091008,
  106390402560, 107342662336, 108289870336, 109232026560, 110169131008, 111101183680, 112028184576, 112950133696, 113867031040, 114778876608,
  115685670400, 116587412416, 117484102656, 118375741120, 119262327808, 120143862720, 121020345856, 121891777216, 122758156800, 123619484608,
  124475760640, 125326984896, 126173157376, 127014278080, 127850347008, 128681364160, 129507329536, 130328243136, 131144104960, 131954915008,
  132760673280, 133561379776, 134357034496, 135147637440, 135933188608, 136713688000, 137489135616, 138259531456, 139024875520, 139785167808,
  140540408320, 141290597056, 142035734016, 142775819200, 143510852608, 144240834240, 144965764096, 145685642176, 146400468480, 147110243008,
  147814965760, 148514636736, 149209255936, 149898823360, 150583339008, 151262802880, 151937214976, 152606575296, 153270883840, 153930140608,
  154584345600, 155233498816, 155877600256, 156516649920, 157150647808, 157779593920, 158403488256, 159022330816, 159636121600, 160244860608,
  160848547840, 161447183296, 162040766976, 162629298880, 163212779008, 163791207360, 164364583936, 164932908736, 165496181760, 166054403008,
  166607572480, 167155690176, 167698756096, 168236770240, 168769732608, 169297643200, 169820502016, 170338309056, 170851064320, 171358767808,
  171861419520, 172359019456, 172851567616, 173339064000, 173821508608, 174298901440, 174771242496, 175238531776, 175700769280, 176157955008,
  176610088960, 177057171136, 177499201536, 177936180160, 178368107008, 178794982080, 179216805376, 179633576896, 180045296640, 180451964608,
  180853580800, 181250145216, 181641657856, 182028118720, 182409527808, 182785885120, 183157190656, 183523444416, 183884646400, 184240796608,
  184591895040, 184937941696, 185278936576, 185614879680, 185945771008, 186271610560, 186592398336, 186908134336, 187218818560, 187524451008,
  187825031680, 188120560576, 188411037696, 188696463040, 188976836608, 189252158400, 189522428416, 189787646656, 190047813120, 190302927808,
  190552990720, 190798001856, 191037961216, 191272868800, 191502724608, 191727528640, 191947280896, 192161981376, 192371630080, 192576227008,
  192775772160, 192970265536, 193159707136, 193344096960, 193523435008, 193697721280, 193866955776, 194031138496, 194190269440, 194344348608,
  194493376000, 194637351616, 194776275456, 194910147520, 195038967808, 195162736320, 195281453056, 195395118016, 195503731200, 195607292608,
  195705802240, 195799260096, 195887666176, 195971020480, 196049323008, 196122573760, 196190772736, 196253919936, 196312015360, 196365059008,
  196413050880, 196455990976, 196493879296, 196526715840, 196554500608, 196577233600, 196594914816, 196607544256, 196615121920, 196617647808,
  196615121920, 196607544256, 196594914816, 196577233600, 196554500608, 196526715840, 196493879296, 196455990976, 196413050880, 196365059008,
  196312015360, 196253919936, 196190772736, 196122573760, 196049323008, 195971020480, 195887666176, 195799260096, 195705802240, 195607292608,
  195503731200, 195395118016, 195281453056, 195162736320, 195038967808, 194910147520, 194776275456, 194637351616, 194493376000, 194344348608,
  194190269440, 194031138496, 193866955776, 193697721280, 193523435008, 193344096960, 193159707136, 192970265536, 192775772160, 192576227008,
  192371630080, 192161981376, 191947280896, 191727528640, 191502724608, 191272868800, 191037961216, 190798001856, 190552990720, 190302927808,
  190047813120, 189787646656, 189522428416, 189252158400, 188976836608, 188696463040, 188411037696, 188120560576, 187825031680, 187524451008,
  187218818560, 186908134336, 186592398336, 186271610560, 185945771008, 185614879680, 185278936576, 184937941696, 184591895040, 184240796608,
  183884646400, 183523444416, 183157190656, 182785885120, 182409527808, 182028118720, 181641657856, 181250145216, 180853580800, 180451964608,
  180045296640, 179633576896, 179216805376, 178794982080, 178368107008, 177936180160, 177499201536, 177057171136, 176610088960, 176157955008,
  175700769280, 175238531776, 174771242496, 174298901440, 173821508608, 173339064000, 172851567616, 172359019456, 171861419520, 171358767808,
  170851064320, 170338309056, 169820502016, 169297643200, 168769732608, 168236770240, 167698756096, 167155690176, 166607572480, 166054403008,
  165496181760, 164932908736, 164364583936, 163791207360, 163212779008, 162629298880, 162040766976, 161447183296, 160848547840, 160244860608,
  159636121600, 159022330816, 158403488256, 157779593920, 157150647808, 156516649920, 155877600256, 155233498816, 154584345600, 153930140608,
  153270883840, 152606575296, 151937214976, 151262802880, 150583339008, 149898823360, 149209255936, 148514636736, 147814965760, 147110243008,
  146400468480, 145685642176, 144965764096, 144240834240, 143510852608, 142775819200, 142035734016, 141290597056, 140540408320, 139785167808,
  139024875520, 138259531456, 137489135616, 136713688000, 135933188608, 135147637440, 134357034496, 133561379776, 132760673280, 131954915008,
  131144104960, 130328243136, 129507329536, 128681364160, 127850347008, 127014278080, 126173157376, 125326984896, 124475760640, 123619484608,
  122758156800, 121891777216, 121020345856, 120143862720, 119262327808, 118375741120, 117484102656, 116587412416, 115685670400, 114778876608,
  113867031040, 112950133696, 112028184576, 111101183680, 110169131008, 109232026560, 108289870336, 107342662336, 106390402560, 105433091008,
  104470727680, 103503312576, 102530845696, 101553327040, 100570756608, 99583134400, 98590460416, 97592734656, 96589957120, 95582127808,
  94569246720, 93551313856, 92528329216, 91500292800, 90467204608, 89429064640, 88385872896, 87337629376, 86284334080, 85225987008,
  84162588160, 83094137536, 82020635136, 80942080960, 79858475008, 78769817280, 77676107776, 76577346496, 75473533440, 74364668608,
  73250752000, 72131783616, 71007763456, 69878691520, 68744567808, 67605392320, 66461165056, 65311886016, 64157555200, 62998172608,
  61833738240, 60664252096, 59489714176, 58310124480, 57125483008, 55935789760, 54741044736, 53541247936, 52336399360, 51126499008,
  49911546880, 48691542976, 47466487296, 46236379840, 45001220608, 43761009600, 42515746816, 41265432256, 40010065920, 38749647808,
  37484177920, 36213656256, 34938082816, 33657457600, 32371780608, 31081051840, 29785271296, 28484438976, 27178554880, 25867619008,
  24551631360, 23230591936, 21904500736, 20573357760, 19237163008, 17895916480, 16549618176, 15198268096, 13841866240, 12480412608,
  11113907200, 9742350016, 8365741056, 6984080320, 5597367808, 4205603520, 2808787456, 1406919616, 0]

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
[0, 201402744, 402086010, 602049806, 801294139, 999819017, 1197624447, 1394710438, 1591076997, 1786724132,
  1981651851, 2175860163, 2369349075, 2562118595, 2754168732, 2945499493, 3136110887, 3326002921, 3515175602, 3703628938,
  3891362937, 4078377605, 4264672948, 4450248973, 4635105686, 4819243092, 5002661196, 5185360002, 5367339514, 5548599735,
  5729140668, 5908962314, 6088064675, 6266447750, 6444111538, 6621056037, 6797281244, 6972787154, 7147573762, 7321641060,
  7494989040, 7667617692, 7839527003, 8010716960, 8181187548, 8350938750, 8519970549, 8688282926, 8855875862, 9022749337,
  9188903329, 9354337817, 9519052780, 9683048195, 9846324039, 10008880291, 10170716927, 10331833926, 10492231265, 10651908922,
  10810866876, 10969105106, 11126623591, 11283422311, 11439501247, 11594860380, 11749499692, 11903419166, 12056618787, 12209098539,
  12360858408, 12511898382, 12662218448, 12811818596, 12960698816, 13108859100, 13256299441, 13403019833, 13549020272, 13694300755,
  13838861280, 13982701847, 14125822457, 14268223112, 14409903816, 14550864575, 14691105397, 14830626290, 14969427264, 15107508330,
  15244869502, 15381510795, 15517432224, 15652633808, 15787115565, 15920877516, 16053919683, 16186242089, 16317844759, 16448727718,
  16578890994, 16708334614, 16837058609, 16965063008, 17092347844, 17218913149, 17344758956, 17469885300, 17594292217, 17717979742,
  17840947912, 17963196765, 18084726339, 18205536672, 18325627804, 18444999774, 18563652621, 18681586385, 18798801107, 18915296826,
  19031073582, 19146131414, 19260470362, 19374090465, 19486991761, 19599174288, 19710638083, 19821383183, 19931409622, 20040717435,
  20149306655, 20257177313, 20364329439, 20470763061, 20576478206, 20681474899, 20785753162, 20889313015, 20992154476, 21094277559,
  21195682277, 21296368640, 21396336653, 21495586319, 21594117636, 21691930600, 21789025202, 21885401429, 21981059262, 22075998679,
  22170219653, 22263722150, 22356506132, 22448571553, 22539918363, 22630546504, 22720455911, 22809646512, 22898118226, 22985870966,
  23072904634, 23159219125, 23244814322, 23329690099, 23413846319, 23497282833, 23579999479, 23661996083, 23743272457, 23823828396,
  23903663680, 23982778070, 24061171346, 24138843307, 24215793768, 24292022560, 24367529531, 24442314544, 24516377483, 24589718243,
  24662336733, 24734232877, 24805406613, 24875857892, 24945586679, 25014592952, 25082876701, 25150437928, 25217276646, 25283392881,
  25348786668, 25413458054, 25477407097, 25540633862, 25603138425, 25664920872, 25725981296, 25786319799, 25845936491, 25904831489,
  25963004918, 26020456910, 26077187603, 26133197142, 26188485678, 26243053366, 26296900367, 26350026847, 26402432976, 26454118929,
  26505084883, 26555331020, 26604857529, 26653664613, 26701752474, 26749121318, 26795771350, 26841702776, 26886915802, 26931410635,
  26975187479, 27018246544, 27060588038, 27102212167, 27143119134, 27183309140, 27222782383, 27261539058, 27299579356, 27336903464,
  27373511565, 27409403837, 27444580454, 27479041584, 27512787389, 27545818025, 27578133642, 27609734386, 27640620397, 27670791805,
  27700248733, 27728991294, 27757019592, 27784333723, 27810933771, 27836819811, 27861991906, 27886450107, 27910194454, 27933224975,
  27955541684, 27977144582, 27998033657, 28018208884, 28037670219, 28056417605, 28074450967, 28091770214, 28108375238, 28124265910,
  28139442086, 28153903599, 28167650263, 28180681871, 28192998194, 28204598981, 28215483956, 28225652819, 28235105244, 28243840879,
  28251859344, 28259160232, 28265743104, 28271607493, 28276752898, 28281178785, 28284884585, 28287869692, 28290133462, 28291675209,
  28292494207, 28292589684, 28291960824, 28290606761, 28288526578, 28285719304, 28282183911, 28277919309, 28272924345, 28267197797,
  28260738368, 28253544684, 28245615286, 28236948622, 28227543041, 28217396782, 28206507964, 28194874570, 28182494430, 28169365200,
  28155484326, 28140853930, 28125476180, 28109353124, 28092486649, 28074878687, 28056531134, 28037446569, 28017626210, 27997071884,
  27975785380, 27953768450, 27931022809, 27907550134, 27883352066, 27858430207, 27832786077, 27806421203, 27779337076, 27751535148,
  27723016835, 27693783512, 27663836471, 27633177013, 27601806400, 27569725856, 27536936567, 27503439630, 27469236153, 27434327206,
  27398713818, 27362396979, 27325377640, 27287656711, 27249235063, 27210113472, 27170292728, 27129773580, 27088556735, 27046642859,
  27004032576, 26960727143, 26916728332, 26872036509, 26826652109, 26780575409, 26733806640, 26686346108, 26638193954, 26589350274,
  26539815847, 26489590669, 26438674688, 26387067804, 26334769869, 26281780685, 26228100004, 26173727660, 26118663302, 26062906526,
  26006456876, 25949313981, 25891477274, 25832946133, 25773720024, 25713798208, 25653180332, 25591865685, 25529853343, 25467142320,
  25403731567, 25339619970, 25274806509, 25209289933, 25143068923, 25076142088, 25008507964, 24940165187, 24871112139, 24801347126,
  24730868371, 24659674279, 24587763044, 24515132369, 24441780288, 24367704646, 24292903019, 24217373200, 24141112537, 24064118672,
  23986388690, 23907919864, 23828709266, 23748753829, 23668050389, 23586595618, 23504386019, 23421417975, 23337687717, 23253191315,
  23167924688, 23081883536, 22995063563, 22907460079, 22819068186, 22729882765, 22639898462, 22549109671, 22457510521, 22365094853,
  22271856206, 22177787788, 22082882541, 21987132908, 21890530916, 21793068137, 21694735642, 21595523950, 21495422973, 21394421942,
  21292509360, 21189672809, 21085898883, 20981173031, 20875479356, 20768800373, 20661116639, 20552406311, 20442644479, 20331801445,
  20220482763, 20108696355, 19996428842, 19883661239, 19770401489, 19656646710, 19542487598, 19427749852, 19312513758, 19196776305,
  19080534440, 18963785067, 18846525048, 18728751202, 18610460302, 18491643174, 18372302405, 18252434626, 18132036421, 18011104322,
  17889634809, 17767618121, 17645056830, 17521947254, 17398285668, 17274068264, 17149284720, 17023937595, 16898022925, 16771536654,
  16644474674, 16516832810, 16388606819, 16259792384, 16130378191, 16000366713, 15869753413, 15738533671, 15606702787, 15474255980,
  15341276156, 15207831693, 15073741252, 14939014446, 14803630996, 14667585402, 14530887451, 14393516055, 14255465420, 14116824664,
  13977492593, 13837463027, 13696729690, 13555286145, 13413125836, 13270242085, 13126645190, 12982310989, 12837232360, 12691401987,
  12544830424, 12397491992, 12249378901, 12100501858, 11950833926, 11800424298, 11649226115, 11497211122, 11344370313, 11190694410,
  11036173917, 10880819944, 10724601580, 10567508543, 10409530293, 10250655949, 10090896823, 9930218900, 9768610325, 9606058909,
  9442586394, 9278163630, 9112725234, 8946311754, 8778896718, 8610443011, 8440976492, 8270437001, 8098859962, 7926170979,
  7752391254, 7577491995, 7401452380, 7224256498, 7045880076, 6866297637, 6685490283, 6503434380, 6320105429, 6135479704,
  5949524896, 5762236967, 5573560587, 5383463928, 5191913430, 4998873360, 4804305523, 4608170140, 4410423655, 4211020643,
  4009911765, 3807055575, 3602380209, 3395823868, 3187319525, 2976793657, 2764165575, 2549346853, 2332238931, 2112736247,
  1890707707, 1666012347, 1438488063, 1207945271, 974161449, 736864937, 495723956, 250318041, 0]

private def eVec130 : List Nat :=
[0, 8054678, 16086432, 24095059, 32080357, 40042125, 47980163, 55894274, 63784262, 71649929,
  79491084, 87307532, 95099083, 102865547, 110606735, 118322461, 126012537, 133676781, 141315008, 148927037,
  156512688, 164071781, 171604140, 179109587, 186587948, 194039049, 201462719, 208858785, 216227080, 223567435,
  230879683, 238163659, 245419198, 252646140, 259844321, 267013583, 274153766, 281264714, 288346272, 295398284,
  302420597, 309413060, 316375523, 323307837, 330209854, 337081428, 343922414, 350732669, 357512051, 364260419,
  370977634, 377663559, 384318058, 390940995, 397532237, 404091652, 410619110, 417114482, 423577641, 430008459,
  436406813, 442772580, 449105637, 455405865, 461673145, 467907360, 474108394, 480276132, 486410463, 492511275,
  498578458, 504611903, 510611505, 516577157, 522508757, 528406201, 534269388, 540098221, 545892600, 551652429,
  557377613, 563068060, 568723677, 574344373, 579930061, 585480651, 590996059, 596476200, 601920990, 607330349,
  612704196, 618042452, 623345040, 628611885, 633842911, 639038047, 644197221, 649320363, 654407404, 659458277,
  664472917, 669451259, 674393241, 679298800, 684167877, 689000414, 693796352, 698555637, 703278213, 707964028,
  712613030, 717225169, 721800395, 726338661, 730839921, 735304130, 739731243, 744121220, 748474019, 752789600,
  757067925, 761308958, 765512662, 769679003, 773807948, 777899465, 781953524, 785970095, 789949150, 793890664,
  797794609, 801660962, 805489700, 809280801, 813034245, 816750011, 820428083, 824068442, 827671074, 831235963,
  834763097, 838252462, 841704048, 845117846, 848493845, 851832039, 855132421, 858394985, 861619728, 864806646,
  867955737, 871067001, 874140436, 877176046, 880173830, 883133794, 886055942, 888940278, 891786810, 894595545,
  897366491, 900099658, 902795056, 905452698, 908072595, 910654761, 913199211, 915705961, 918175026, 920606423,
  923000173, 925356292, 927674804, 929955731, 932199097, 934404930, 936573259, 938704114, 940797526, 942853531,
  944872162, 946853459, 948797459, 950704203, 952573734, 954406094, 956201329, 957959486, 959680612, 961364759,
  963011975, 964622314, 966195830, 967732578, 969232615, 970695997, 972122785, 973513038, 974866819, 976184189,
  977465214, 978709957, 979918486, 981090868, 982227172, 983327466, 984391823, 985420312, 986413008, 987369984,
  988291315, 989177076, 990027345, 990842198, 991621714, 992365972, 993075054, 993749039, 994388010, 994992050,
  995561242, 996095670, 996595419, 997060576, 997491227, 997887459, 998249360, 998577019, 998870525, 999129969,
  999355440, 999547030, 999704831, 999828935, 999919435, 999976426, 1000000000, 999990253, 999947280, 999871176,
  999762039, 999619963, 999445047, 999237389, 998997085, 998724235, 998418937, 998081292, 997711397, 997309355,
  996875264, 996409226, 995911341, 995381712, 994820440, 994227628, 993603376, 992947789, 992260970, 991543020,
  990794045, 990014148, 989203432, 988362002, 987489962, 986587418, 985654473, 984691233, 983697803, 982674289,
  981620796, 980537430, 979424297, 978281502, 977109152, 975907353, 974676211, 973415834, 972126327, 970807797,
  969460351, 968084096, 966679138, 965245586, 963783544, 962293122, 960774425, 959227561, 957652637, 956049760,
  954419038, 952760577, 951074485, 949360869, 947619836, 945851493, 944055948, 942233306, 940383677, 938507165,
  936603880, 934674025, 932717806, 930735426, 928727086, 926692985, 924633321, 922548292, 920438092, 918302916,
  916142954, 913958398, 911749438, 909516259, 907259050, 904977995, 902673277, 900345078, 897993580, 895618960,
  893221397, 890801068, 888358148, 885892809, 883405226, 880895569, 878364007, 875810710, 873235844, 870639575,
  868022069, 865383488, 862723994, 860043749, 857342911, 854621640, 851880093, 849118425, 846336791, 843535345,
  840714240, 837873626, 835013653, 832134471, 829236228, 826319069, 823383141, 820428587, 817455551, 814464176,
  811454602, 808426969, 805381416, 802318081, 799237102, 796138612, 793022748, 789889643, 786739429, 783572239,
  780388202, 777187448, 773970107, 770736304, 767486168, 764219824, 760937396, 757639008, 754324783, 750994843,
  747649308, 744288299, 740911935, 737520333, 734113612, 730691886, 727255272, 723803885, 720337837, 716857242,
  713362211, 709852856, 706329287, 702791613, 699239942, 695674382, 692095041, 688502024, 684895436, 681275381,
  677641964, 673995287, 670335452, 666662561, 662976713, 659278008, 655566546, 651842424, 648105740, 644356590,
  640595071, 636821277, 633035303, 629237242, 625427188, 621605233, 617771469, 613925985, 610068873, 606200221,
  602320119, 598428655, 594525916, 590611989, 586686959, 582750913, 578803934, 574846108, 570877517, 566898245,
  562908373, 558907983, 554897156, 550875972, 546844511, 542802852, 538751073, 534689253, 530617468, 526535796,
  522454124, 518372452, 514290780, 510209108, 506127436, 502045764, 497964092, 493882420, 489800748, 485719076,
  481637404, 477555732, 473474060, 469392388, 465310716, 461229044, 457147372, 453065700, 448984028, 444902356,
  440820684, 436739011, 432657338, 428575665, 424493992, 420412319, 416330646, 412248973, 408167300, 404085627,
  400003954, 395922281, 391840608, 387758935, 383677262, 379595589, 375513916, 371432243, 367350570, 363268897,
  359187224, 355105551, 351023878, 346942205, 342860532, 338778859, 334697186, 330615513, 326533840, 322452167,
  318370494, 314288821, 310207148, 306125475, 302043802, 297962129, 293880456, 289798783, 285717110, 281635437,
  277553764, 273472091, 269390418, 265308745, 261227072, 257145399, 253063726, 248982053, 244900380, 240818707,
  236737034, 232655361, 228573688, 224492015, 220410342, 216328669, 212246996, 208165323, 204083650, 200001977,
  195920304, 191838631, 187756958, 183675285, 179593612, 175511939, 171430266, 167348593, 163266920, 159185247,
  155103574, 151021901, 146940228, 142858555, 138776882, 134695209, 130613536, 126531863, 122450190, 118368517,
  114286844, 110205171, 106123498, 102041825, 97960152, 93878479, 89796806, 85715133, 81633460, 77551787,
  73470114, 69388441, 65306768, 61225095, 57143422, 53061749, 48980076, 44898403, 40816730, 36735057,
  32653384, 28571711, 24490038, 20408365, 16326692, 12245019, 8163346, 4081673, 0]

private def u130 : List Nat :=
[0, 201402745, 402086011, 602049807, 801294140, 999819018, 1197624448, 1394710439, 1591076998, 1786724133,
  1981651852, 2175860164, 2369349076, 2562118596, 2754168733, 2945499494, 3136110888, 3326002922, 3515175603, 3703628939,
  3891362938, 4078377606, 4264672949, 4450248974, 4635105687, 4819243093, 5002661197, 5185360003, 5367339515, 5548599736,
  5729140669, 5908962315, 6088064676, 6266447751, 6444111539, 6621056038, 6797281245, 6972787155, 7147573763, 7321641061,
  7494989041, 7667617693, 7839527004, 8010716961, 8181187549, 8350938751, 8519970550, 8688282927, 8855875863, 9022749338,
  9188903330, 9354337818, 9519052781, 9683048196, 9846324040, 10008880292, 10170716928, 10331833927, 10492231266, 10651908923,
  10810866877, 10969105107, 11126623592, 11283422312, 11439501248, 11594860381, 11749499693, 11903419167, 12056618788, 12209098540,
  12360858409, 12511898383, 12662218449, 12811818597, 12960698817, 13108859101, 13256299442, 13403019834, 13549020273, 13694300756,
  13838861281, 13982701848, 14125822458, 14268223113, 14409903817, 14550864576, 14691105398, 14830626291, 14969427265, 15107508331,
  15244869503, 15381510796, 15517432225, 15652633809, 15787115566, 15920877517, 16053919684, 16186242090, 16317844760, 16448727719,
  16578890995, 16708334615, 16837058610, 16965063009, 17092347845, 17218913150, 17344758957, 17469885301, 17594292218, 17717979743,
  17840947913, 17963196766, 18084726340, 18205536673, 18325627805, 18444999775, 18563652622, 18681586386, 18798801108, 18915296827,
  19031073583, 19146131415, 19260470363, 19374090466, 19486991762, 19599174289, 19710638084, 19821383184, 19931409623, 20040717436,
  20149306656, 20257177314, 20364329440, 20470763062, 20576478207, 20681474900, 20785753163, 20889313016, 20992154477, 21094277560,
  21195682278, 21296368641, 21396336654, 21495586320, 21594117637, 21691930601, 21789025203, 21885401430, 21981059263, 22075998680,
  22170219654, 22263722151, 22356506133, 22448571554, 22539918364, 22630546505, 22720455912, 22809646513, 22898118227, 22985870967,
  23072904635, 23159219126, 23244814323, 23329690100, 23413846320, 23497282834, 23579999480, 23661996084, 23743272458, 23823828397,
  23903663681, 23982778071, 24061171347, 24138843308, 24215793769, 24292022561, 24367529532, 24442314545, 24516377484, 24589718244,
  24662336734, 24734232878, 24805406614, 24875857893, 24945586680, 25014592953, 25082876702, 25150437929, 25217276647, 25283392882,
  25348786669, 25413458055, 25477407098, 25540633863, 25603138426, 25664920873, 25725981297, 25786319800, 25845936492, 25904831490,
  25963004919, 26020456911, 26077187604, 26133197143, 26188485679, 26243053367, 26296900368, 26350026848, 26402432977, 26454118930,
  26505084884, 26555331021, 26604857530, 26653664614, 26701752475, 26749121319, 26795771351, 26841702777, 26886915803, 26931410636,
  26975187480, 27018246545, 27060588039, 27102212168, 27143119135, 27183309141, 27222782384, 27261539059, 27299579357, 27336903465,
  27373511566, 27409403838, 27444580455, 27479041585, 27512787390, 27545818026, 27578133643, 27609734387, 27640620398, 27670791806,
  27700248734, 27728991295, 27757019593, 27784333724, 27810933772, 27836819812, 27861991907, 27886450108, 27910194455, 27933224976,
  27955541685, 27977144583, 27998033658, 28018208885, 28037670220, 28056417606, 28074450968, 28091770215, 28108375239, 28124265911,
  28139442087, 28153903600, 28167650264, 28180681872, 28192998195, 28204598982, 28215483957, 28225652820, 28235105245, 28243840880,
  28251859345, 28259160233, 28265743105, 28271607494, 28276752899, 28281178786, 28284884586, 28287869693, 28290133463, 28291675210,
  28292494208, 28292589685, 28291960825, 28290606762, 28288526579, 28285719305, 28282183912, 28277919310, 28272924346, 28267197798,
  28260738369, 28253544685, 28245615287, 28236948623, 28227543042, 28217396783, 28206507965, 28194874571, 28182494431, 28169365201,
  28155484327, 28140853931, 28125476181, 28109353125, 28092486650, 28074878688, 28056531135, 28037446570, 28017626211, 27997071885,
  27975785381, 27953768451, 27931022810, 27907550135, 27883352067, 27858430208, 27832786078, 27806421204, 27779337077, 27751535149,
  27723016836, 27693783513, 27663836472, 27633177014, 27601806401, 27569725857, 27536936568, 27503439631, 27469236154, 27434327207,
  27398713819, 27362396980, 27325377641, 27287656712, 27249235064, 27210113473, 27170292729, 27129773581, 27088556736, 27046642860,
  27004032577, 26960727144, 26916728333, 26872036510, 26826652110, 26780575410, 26733806641, 26686346109, 26638193955, 26589350275,
  26539815848, 26489590670, 26438674689, 26387067805, 26334769870, 26281780686, 26228100005, 26173727661, 26118663303, 26062906527,
  26006456877, 25949313982, 25891477275, 25832946134, 25773720025, 25713798209, 25653180333, 25591865686, 25529853344, 25467142321,
  25403731568, 25339619971, 25274806510, 25209289934, 25143068924, 25076142089, 25008507965, 24940165188, 24871112140, 24801347127,
  24730868372, 24659674280, 24587763045, 24515132370, 24441780289, 24367704647, 24292903020, 24217373201, 24141112538, 24064118673,
  23986388691, 23907919865, 23828709267, 23748753830, 23668050390, 23586595619, 23504386020, 23421417976, 23337687718, 23253191316,
  23167924689, 23081883537, 22995063564, 22907460080, 22819068187, 22729882766, 22639898463, 22549109672, 22457510522, 22365094854,
  22271856207, 22177787789, 22082882542, 21987132909, 21890530917, 21793068138, 21694735643, 21595523951, 21495422974, 21394421943,
  21292509361, 21189672810, 21085898884, 20981173032, 20875479357, 20768800374, 20661116640, 20552406312, 20442644480, 20331801446,
  20220482764, 20108696356, 19996428843, 19883661240, 19770401490, 19656646711, 19542487599, 19427749853, 19312513759, 19196776306,
  19080534441, 18963785068, 18846525049, 18728751203, 18610460303, 18491643175, 18372302406, 18252434627, 18132036422, 18011104323,
  17889634810, 17767618122, 17645056831, 17521947255, 17398285669, 17274068265, 17149284721, 17023937596, 16898022926, 16771536655,
  16644474675, 16516832811, 16388606820, 16259792385, 16130378192, 16000366714, 15869753414, 15738533672, 15606702788, 15474255981,
  15341276157, 15207831694, 15073741253, 14939014447, 14803630997, 14667585403, 14530887452, 14393516056, 14255465421, 14116824665,
  13977492594, 13837463028, 13696729691, 13555286146, 13413125837, 13270242086, 13126645191, 12982310990, 12837232361, 12691401988,
  12544830425, 12397491993, 12249378902, 12100501859, 11950833927, 11800424299, 11649226116, 11497211123, 11344370314, 11190694411,
  11036173918, 10880819945, 10724601581, 10567508544, 10409530294, 10250655950, 10090896824, 9930218901, 9768610326, 9606058910,
  9442586395, 9278163631, 9112725235, 8946311755, 8778896719, 8610443012, 8440976493, 8270437002, 8098859963, 7926170980,
  7752391255, 7577491996, 7401452381, 7224256499, 7045880077, 6866297638, 6685490284, 6503434381, 6320105430, 6135479705,
  5949524897, 5762236968, 5573560588, 5383463929, 5191913431, 4998873361, 4804305524, 4608170141, 4410423656, 4211020644,
  4009911766, 3807055576, 3602380210, 3395823869, 3187319526, 2976793658, 2764165576, 2549346854, 2332238932, 2112736248,
  1890707708, 1666012348, 1438488064, 1207945272, 974161450, 736864938, 495723957, 250318042, 0]

private def c170_out : List Nat :=
[0, 170597101, 340587467, 509971057, 678747828, 846917739, 1014480746, 1181436805, 1347785873, 1513527904,
  1678662853, 1843190673, 2007111316, 2170424733, 2333130875, 2495229691, 2656721128, 2817605133, 2977881650, 3137550623,
  3296611993, 3455065700, 3612911682, 3770149874, 3926780211, 4082802624, 4238217043, 4393023394, 4547221601, 4700811587,
  4853793269, 5006166564, 5157931384, 5309087638, 5459635233, 5609574070, 5758904047, 5907625059, 6055736996, 6203239743,
  6350133181, 6496417187, 6642091630, 6787156377, 6931611286, 7075456211, 7218690999, 7361315489, 7503329514, 7644732899,
  7785525459, 7925707002, 8065277345, 8204236314, 8342583748, 8480319499, 8617443426, 8753955399, 8889855296, 9025143003,
  9159818416, 9293881438, 9427331981, 9560169965, 9692395318, 9824007975, 9955007878, 10085394978, 10215169233, 10344330606,
  10472879069, 10600814600, 10728137184, 10854846811, 10980943479, 11106427190, 11231297955, 11355555790, 11479200717, 11602232763,
  11724651961, 11846458349, 11967651970, 12088232871, 12208201106, 12327556732, 12446299810, 12564430407, 12681948592, 12798854441,
  12915148031, 13030829445, 13145898768, 13260356090, 13374201505, 13487435108, 13600056999, 13712067280, 13823466058, 13934253442,
  14044429541, 14153994469, 14262948341, 14371291274, 14479023388, 14586144804, 14692655646, 14798556038, 14903846106, 15008525979,
  15112595785, 15216055654, 15318905717, 15421146106, 15522776953, 15623798391, 15724210553, 15824013573, 15923207584, 16021792720,
  16119769114, 16217136899, 16313896207, 16410047171, 16505589922, 16600524590, 16694851304, 16788570192, 16881681381, 16974184996,
  17066081161, 17157369997, 17248051628, 17338126180, 17427593776, 17516454538, 17604708583, 17692356026, 17779396979, 17865831550,
  17951659843, 18036881962, 18121498006, 18205508070, 18288912244, 18371710614, 18453903261, 18535490262, 18616471687, 18696847602,
  18776618068, 18855783138, 18934342862, 19012297283, 19089646438, 19166390357, 19242529064, 19318062577, 19392990909, 19467314064,
  19541032040, 19614144825, 19686652400, 19758554739, 19829851806, 19900543556, 19970629936, 20040110882, 20108986323, 20177256176,
  20244920349, 20311978739, 20378431234, 20444277710, 20509518030, 20574152048, 20638179604, 20701600525, 20764414628, 20826621713,
  20888221570, 20949213972, 21009598679, 21069375436, 21128543972, 21187104001, 21245055220, 21302397309, 21359129930, 21415252727,
  21470765326, 21525667332, 21579958331, 21633637888, 21686705547, 21739160829, 21791003231, 21842232226, 21892847261, 21942847757,
  21992233107, 22041002674, 22089155793, 22136691766, 22183609861, 22229909312, 22275589316, 22320649029, 22365087568, 22408904004,
  22452097361, 22494666615, 22536610686, 22577928437, 22618618667, 22658680107, 22698111412, 22736911152, 22775077803, 22812609732,
  22849505174, 22885765592, 22921392430, 22956387476, 22990752666, 23024489372, 23057598945, 23090082693, 23121941931, 23153177954,
  23183792040, 23213785447, 23243159390, 23271915090, 23300053749, 23327576551, 23354484662, 23380779201, 23406461242, 23431531895,
  23455992304, 23479843486, 23503086412, 23525722143, 23547751695, 23569176092, 23589996479, 23610213786, 23629828893, 23648842691,
  23667256109, 23685069999, 23702285193, 23718902504, 23734922726, 23750346633, 23765175009, 23779408620, 23793048181, 23806094387,
  23818547944, 23830409538, 23841679898, 23852359670, 23862449385, 23871949616, 23880860917, 23889184372, 23896920032, 23904068422,
  23910630045, 23916605384, 23921994899, 23926799031, 23931018198, 23934652798, 23937703172, 23940169674, 23942052636, 23943352368,
  23944069158, 23944203272, 23943754916, 23942724310, 23941111652, 23938917116, 23936140854, 23932782954, 23928843520, 23924322632,
  23919220345, 23913536690, 23907271673, 23900425276, 23892997454, 23884988097, 23876397109, 23867224369, 23857469729, 23847133014,
  23836214023, 23824713042, 23812630758, 23799966789, 23786720809, 23772892377, 23758481021, 23743486329, 23727907769, 23711744776,
  23694997313, 23677664749, 23659746420, 23641241628, 23622149641, 23602469695, 23582200989, 23561342787, 23539894217, 23517854369,
  23495222295, 23471997116, 23448177806, 23423763298, 23398752597, 23373144553, 23346938313, 23320132754, 23292726592, 23264718498,
  23236107096, 23206890963, 23177068749, 23146638930, 23115599930, 23083950121, 23051687820, 23018811421, 22985319126, 22951209080,
  22916479364, 22881128201, 22845153651, 22808553401, 22771325391, 22733467416, 22694977066, 22655852098, 22616089927, 22575688192,
  22534644108, 22492955031, 22450618162, 22407630598, 22363989357, 22319691333, 22274733288, 22229111891, 22182823692, 22135865117,
  22088232473, 22039921897, 21990929527, 21941251197, 21890882577, 21839819166, 21788056278, 21735589030, 21682412333, 21628520870,
  21573909090, 21518571182, 21462501124, 21405692508, 21348138598, 21289832302, 21230766137, 21170932186, 21110322060, 21048926835,
  20986737017, 20923742394, 20859931982, 20795293902, 20729815225, 20663481780, 20596277869, 20528185914, 20459185925, 20389253842,
  20318933958, 20248224533, 20177185406, 20105843823, 20034105363, 19961968222, 19889426313, 19816482060, 19743133604, 19669379064,
  19595216541, 19520639727, 19445651073, 19370248618, 19294430381, 19218194360, 19141534009, 19064442699, 18986927472, 18908995455,
  18830626037, 18751812359, 18672570968, 18592894973, 18512786913, 18432268477, 18351303890, 18269886008, 18188017323, 18105705262,
  18022937620, 17939711967, 17856025835, 17771876746, 17687262180, 17602184692, 17516641732, 17430625547, 17344133481, 17257168122,
  17169726781, 17081817379, 16993426533, 16904535257, 16815151489, 16725272346, 16634988521, 16544125710, 16452764196, 16360900964,
  16268532959, 16175657082, 16082270192, 15988369104, 15893950589, 15799005468, 15703536326, 15607539791, 15511012442, 15413950808,
  15316351367, 15218204352, 15119512333, 15020271624, 14920478496, 14820129136, 14719213219, 14617733300, 14515685410, 14413065489,
  14309869425, 14206093039, 14101732082, 13996782234, 13891232176, 13785084376, 13678334291, 13570977297, 13463008689, 13354423680,
  13245305171, 13135721535, 13025491427, 12914624455, 12803100333, 12690913555, 12578073903, 12464560281, 12350366890, 12235582840,
  12120106932, 12003932978, 11887054695, 11769465638, 11651159244, 11532128828, 11412384679, 11291902627, 11170675541, 11048696097,
  10925974841, 10802486084, 10678222026, 10553193366, 10427373155, 10300810577, 10173458762, 10045289443, 9916293603, 9786461953,
  9655784985, 9524273796, 9391897462, 9258645688, 9124507919, 8989473261, 8853553009, 8716713135, 8578941766, 8440226696,
  8300589650, 8160001459, 8018396722, 7875815967, 7732232701, 7587609787, 7441973062, 7295262342, 7147513026, 6998650692,
  6848696514, 6697621671, 6545405310, 6392031488, 6237475898, 6081713027, 5924723939, 5766484959, 5606971545, 5446159925,
  5284017739, 5120540898, 4955674015, 4789385199, 4621640826, 4452405090, 4281639718, 4109304846, 3935356826, 3759750130,
  3582435307, 3403370784, 3222484557, 3039714670, 2854993915, 2668248566, 2479397697, 2288352607, 2095014409, 1899277153,
  1701009266, 1500069186, 1296294043, 1089493229, 879442791, 665868919, 448436253, 226717165, 0]

private def c171_out : List Nat :=
[0, 167942922, 335289165, 502038724, 668191592, 833747762, 998707225, 1163069971, 1326835989, 1490005267,
  1652577790, 1814553544, 1975932511, 2136714673, 2296900009, 2456488498, 2615480115, 2773874834, 2931672626, 3088873461,
  3245477307, 3401484128, 3556893886, 3711706540, 3865922048, 4019540363, 4172561436, 4324985215, 4476811644, 4628040664,
  4778672212, 4928706222, 5078142623, 5226981340, 5375222295, 5522865404, 5669910578, 5816357725, 5962206746, 6107457537,
  6252109988, 6396163984, 6539619403, 6682476116, 6824733986, 6966392871, 7107452618, 7247913068, 7387774050, 7527035404,
  7665696979, 7803758632, 7941220232, 8078081659, 8214342801, 8350003556, 8485063828, 8619523529, 8753382580, 8886640909,
  9019298451, 9151355148, 9282810950, 9413665814, 9543919702, 9673572585, 9802624440, 9931075249, 10058925001, 10186173691,
  10312821320, 10438867894, 10564313425, 10689157931, 10813401435, 10937043967, 11060085561, 11182526256, 11304366096, 11425605130,
  11546243411, 11666280996, 11785717946, 11904554327, 12022790208, 12140425662, 12257460766, 12373895601, 12489730250, 12604964800,
  12719599342, 12833633969, 12947068778, 13059903868, 13172139341, 13283775300, 13394811855, 13505249115, 13615087190, 13724326193,
  13832966240, 13941007446, 14048449931, 14155293814, 14261539216, 14367186259, 14472235067, 14576685764, 14680538475, 14783793326,
  14886450444, 14988509955, 15089971986, 15190836665, 15291104119, 15390774475, 15489847859, 15588324399, 15686204220, 15783487447,
  15880174205, 15976264618, 16071758808, 16166656897, 16260959004, 16354665248, 16447775746, 16540290612, 16632209960, 16723533901,
  16814262547, 16904396013, 16993934412, 17082877852, 17171226439, 17258980276, 17346139462, 17432704092, 17518674257, 17604050047,
  17688831549, 17773018844, 17856612008, 17939611113, 18022016226, 18103827409, 18185044718, 18265668204, 18345697913, 18425133884,
  18503976151, 18582224741, 18659879675, 18736940968, 18813408629, 18889282659, 18964563055, 19039249806, 19113342892, 19186842285,
  19259747950, 19332059844, 19403777914, 19474902098, 19545432326, 19615368518, 19684710585, 19753458427, 19821611935, 19889170989,
  19956135458, 20022505202, 20088280067, 20153459888, 20218044488, 20282033678, 20345427255, 20408225003, 20470426694, 20532032084,
  20593040915, 20653452914, 20713267793, 20772485249, 20831104960, 20889126590, 20946549783, 21003374166, 21059599347, 21115224915,
  21170250438, 21224675465, 21278499522, 21331722114, 21384342721, 21436360800, 21487775781, 21538587069, 21588794041, 21638396046,
  21687392401, 21735782393, 21783565276, 21830740269, 21877306553, 21923263272, 21968609527, 22013344376, 22057466832, 22100975856,
  22143870356, 22186149184, 22227811128, 22268854908, 22309279170, 22349082475, 22388263290, 22426819976, 22464750763, 22502057053,
  22538740230, 22574801661, 22610243053, 22645066263, 22679272586, 22712863297, 22745839630, 22778202824, 22809954102, 22841094667,
  22871625705, 22901548357, 22930863773, 22959573084, 22987677403, 23015177824, 23042075398, 23068371130, 23094066061, 23119161267,
  23143657697, 23167556254, 23190857934, 23213563685, 23235674466, 23257191356, 23278115220, 23298446874, 23318187145, 23337336899,
  23355896925, 23373867994, 23391250856, 23408046244, 23424254872, 23439877464, 23454914724, 23469367309, 23483235854, 23496521008,
  23509223398, 23521343695, 23532882488, 23543840251, 23554217501, 23564014737, 23573232984, 23581872241, 23589932979, 23597415646,
  23604320671, 23610648463, 23616399408, 23621573873, 23626172203, 23630194688, 23633641630, 23636513312, 23638809993, 23640531911,
  23641679283, 23642252266, 23642251032, 23641675731, 23640526489, 23638803409, 23636506534, 23633635922, 23630191606, 23626173596,
  23621581877, 23616416411, 23610677135, 23604363960, 23597476733, 23590015315, 23581979541, 23573369222, 23564184140, 23554424052,
  23544089201, 23533180228, 23521696710, 23509638282, 23497004464, 23483794745, 23470008675, 23455645683, 23440705168, 23425187053,
  23409090669, 23392415317, 23375160263, 23357324740, 23338907949, 23319909054, 23300327286, 23280161738, 23259411467, 23238075492,
  23216152901, 23193642636, 23170543600, 23146854764, 23122574949, 23097703270, 23072238572, 23046179542, 23019524823, 22992273010,
  22964422652, 22935972370, 22906920614, 22877265781, 22847006217, 22816140213, 22784666137, 22752582167, 22719886422, 22686576961,
  22652651982, 22618109522, 22582947247, 22547163073, 22510754776, 22473719925, 22436056255, 22397761163, 22358832268, 22319266768,
  22279062000, 22238215150, 22196723296, 22154583442, 22111792466, 22068347116, 22024244047, 21979479797, 21934050780, 21887953291,
  21841183458, 21793737408, 21745610967, 21696799798, 21647299393, 21597105062, 21546211917, 21494614867, 21442308594, 21389287546,
  21335545914, 21281077680, 21225876440, 21169935464, 21113247671, 21055805587, 20997601311, 20938626468, 20878872155, 20818328900,
  20756986518, 20694834056, 20631859671, 20568050476, 20503392349, 20437869650, 20371464869, 20304158097, 20235925381, 20167306595,
  20098300008, 20028903880, 19959178050, 19889149764, 19818724601, 19747900758, 19676672146, 19605041190, 19533006031, 19460564789,
  19387715563, 19314452046, 19240776689, 19166687531, 19092182591, 19017259867, 18941912813, 18866134800, 18789932870, 18713314150,
  18636258029, 18558757648, 18480829554, 18402466856, 18323672093, 18244466955, 18164815665, 18084711080, 18004155692, 17923156928,
  17841702583, 17759790228, 17677417393, 17594581601, 17511280332, 17427516141, 17343286479, 17258583592, 17173404824, 17087752762,
  17001624719, 16915028614, 16827951066, 16740373087, 16652302617, 16563736771, 16474766243, 16385216729, 16295168512, 16204618578,
  16113563870, 16022001290, 15929927698, 15837339908, 15744234690, 15650602867, 15556447022, 15461763784, 15366549732, 15270801396,
  15174515252, 15077681535, 14980302813, 14882375401, 14783895570, 14684859507, 14585256887, 14485090265, 14384355672, 14283049049,
  14181166283, 14078703194, 13975655534, 13872018983, 13767782222, 13662947719, 13557510931, 13451467234, 13344811923, 13237540211,
  13129735000, 13021464661, 12912547851, 12802994176, 12692783352, 12581909872, 12470383517, 12358183193, 12245303100, 12131832348,
  12017669737, 11902809081, 11787244095, 11670968335, 11553975238, 11436258119, 11317827267, 11198658512, 11078744724, 10958078578,
  10836670619, 10714495159, 10591544398, 10467829035, 10343322122, 10218072841, 10092034323, 9965178301, 9837495759, 9708977407,
  9579613736, 9449415844, 9318352807, 9186414330, 9053589858, 8919868497, 8785261543, 8649734966, 8513276894, 8375875122,
  8237551374, 8098276481, 7957985042, 7816717585, 7674447616, 7531137999, 7386814571, 7241417148, 7094981129, 6947432092,
  6798791211, 6649029665, 6498126601, 6346066077, 6192823785, 6038374211, 5882698421, 5725772739, 5567572622, 5408074299,
  5247245411, 5085081868, 4921528282, 4756552763, 4590121687, 4422199248, 4252747174, 4081725600, 3909090878, 3734797480,
  3558795954, 3381044728, 3201471798, 3020015208, 2836607750, 2651175698, 2463638126, 2273906333, 2081881433, 1887457474,
  1690502884, 1490876102, 1288414257, 1082926741, 874189600, 661929025, 445809657, 225403867, 0]

private def c172_m0 : List Nat :=
[0, 166358629, 332126457, 497303495, 661889751, 825885232, 989289944, 1152103891, 1314327075, 1475959498,
  1637001158, 1797452052, 1957312175, 2116581520, 2275260077, 2433347835, 2590844781, 2747750897, 2904066165, 3059790564,
  3214924069, 3369466652, 3523418283, 3676778929, 3829548553, 3981727115, 4133314570, 4284310871, 4434715967, 4584529802,
  4733752316, 4882383445, 5030423121, 5177871269, 5324727811, 5470992662, 5616665733, 5761746928, 5906236146, 6050133279,
  6193438212, 6336150823, 6478270982, 6619798551, 6760733384, 6901075325, 7040824226, 7179979949, 7318542364, 7456511350,
  7593886796, 7730668602, 7866856675, 8002450931, 8137451292, 8271857689, 8405670059, 8538888347, 8671512504, 8803542489,
  8934978265, 9065819805, 9196067085, 9325720090, 9454778809, 9583243238, 9711113378, 9838389236, 9965070824, 10091158160,
  10216651267, 10341550172, 10465854908, 10589565515, 10712682035, 10835204517, 10957133012, 11078467577, 11199208273, 11319355163,
  11438908316, 11557867804, 11676233702, 11794006088, 11911185045, 12027770659, 12143763017, 12259162211, 12373968335, 12488181487,
  12601801766, 12714829275, 12827264117, 12939106400, 13050356234, 13161013730, 13271079000, 13380552159, 13489433322, 13597722607,
  13705420132, 13812526018, 13919040385, 14024963355, 14130295051, 14235035597, 14339185116, 14442743733, 14545711573, 14648088761,
  14749875422, 14851071681, 14951677662, 15051693490, 15151119289, 15249955183, 15348201293, 15445857742, 15542924651, 15639402139,
  15735290325, 15830589325, 15925299256, 16019420231, 16112952362, 16205895759, 16298250531, 16390016783, 16481194622, 16571784157,
  16661785494, 16751198737, 16840023985, 16928261335, 17015910880, 17102972708, 17189446904, 17275333551, 17360632729, 17445344512,
  17529468970, 17613006167, 17695956163, 17778319012, 17860094763, 17941283460, 18021885141, 18101899837, 18181327574, 18260168373,
  18338422246, 18416089201, 18493169237, 18569662349, 18645568525, 18720887745, 18795619982, 18869765200, 18943323355, 19016294395,
  19088678260, 19160474880, 19231684176, 19302306060, 19372340434, 19441787190, 19510646210, 19578917366, 19646600519, 19713695520,
  19780202207, 19846120406, 19911449933, 19976190590, 20040342166, 20103904437, 20166877166, 20229260101, 20291052977, 20352255512,
  20412867411, 20472888362, 20532318037, 20591156090, 20649402159, 20707055864, 20764116805, 20820584563, 20876458700, 20931738758,
  20986424256, 21040514692, 21094009540, 21146908250, 21199210247, 21250914929, 21302021668, 21352529807, 21402438658, 21451747503,
  21500455591, 21548562137, 21596066318, 21642967273, 21689264101, 21734955857, 21780041550, 21824520140, 21868390534, 21911651581,
  21954302070, 21996340721, 22037766180, 22078577011, 22118771684, 22158348562, 22197305881, 22235645009, 22273367294, 22310474069,
  22346966647, 22382846682, 22418115977, 22452775776, 22486827304, 22520271744, 22553110287, 22585344105, 22616974353, 22648002169,
  22678428646, 22708254886, 22737481973, 22766110973, 22794142934, 22821578860, 22848419711, 22874666483, 22900320206, 22925381784,
  22949852078, 22973732039, 22997022572, 23019724592, 23041839135, 23063367022, 23084309029, 23104665941, 23124438582, 23143627700,
  23162234025, 23180258268, 23197701121, 23214563259, 23230845366, 23246548108, 23261672103, 23276217948, 23290186254, 23303577610,
  23316392650, 23328631925, 23340295873, 23351384976, 23361899696, 23371841020, 23381208915, 23390003815, 23398226135, 23405876269,
  23412954591, 23419461455, 23425397193, 23430762118, 23435556487, 23439780570, 23443434616, 23446518854, 23449033490, 23450978709,
  23452354638, 23453161418, 23453399168, 23453067985, 23452167943, 23450699055, 23448661349, 23446054830, 23442879479, 23439135254,
  23434822088, 23429939891, 23424488547, 23418467875, 23411877710, 23404717861, 23396988112, 23388688221, 23379817919, 23370377420,
  23360367335, 23349787217, 23338636677, 23326915212, 23314622288, 23301757431, 23288320048, 23274309516, 23259725733, 23244568010,
  23228835625, 23212527824, 23195643820, 23178182792, 23160143886, 23141526312, 23122329145, 23102551422, 23082192145, 23061250381,
  23039725055, 23017615053, 22994919328, 22971636684, 22947766217, 22923306755, 22898256971, 22872615491, 22846380896, 22819551719,
  22792126567, 22764103876, 22735482029, 22706259359, 22676434145, 22646004741, 22614969313, 22583325969, 22551072756, 22518207860,
  22484729308, 22450634757, 22415922113, 22380589142, 22344633406, 22308052632, 22270844209, 22233005748, 22194534441, 22155427619,
  22115682462, 22075296044, 22034265364, 21992587297, 21950258588, 21907275891, 21863635740, 21819334549, 21774368614, 21728734063,
  21682427024, 21635443325, 21587778633, 21539428445, 21490388076, 21440652645, 21390217068, 21339076037, 21287224010, 21234655190,
  21181363571, 21127342765, 21072586059, 21017086390, 20960836306, 20903827929, 20846052910, 20787502375, 20728166884, 20668036288,
  20607099674, 20545345245, 20482760165, 20419330370, 20355040286, 20289872479, 20223807132, 20156820404, 20089449312, 20021692150,
  19953547187, 19885012683, 19816148477, 19746981815, 19677418276, 19607456057, 19537089069, 19466319737, 19395146202, 19323566584,
  19251578982, 19179177089, 19106363356, 19033135822, 18959492506, 18885431406, 18810945976, 18736029587, 18660689281, 18584932185,
  18508737688, 18432098931, 18355032461, 18277531387, 18199598248, 18121254734, 18042465068, 17963222107, 17883528343, 17803391203,
  17722798482, 17641747751, 17560236540, 17478262372, 17395822727, 17312920160, 17229552121, 17145710857, 17061393713, 16976603275,
  16891336856, 16805602375, 16719386451, 16632670096, 16545461250, 16457757028, 16369648124, 16280960234, 16191773641, 16102085330,
  16011892246, 15921191290, 15829979321, 15738253155, 15646009561, 15553239362, 15459945141, 15366123527, 15271771099, 15176884387,
  15081459867, 14985487774, 14888970676, 14791904888, 14694286681, 14596112242, 14497371246, 14398066248, 14298193279, 14197748280,
  14096727138, 13995125673, 13892939637, 13790164710, 13686789573, 13582816694, 13478241530, 13373059457, 13267265770, 13160855682,
  13053912095, 12946503380, 12838448194, 12729756143, 12620406943, 12510395087, 12399730356, 12288391656, 12176373187, 12063764059,
  11950463072, 11836464039, 11721760677, 11606346541, 11490215068, 11373359573, 11255790345, 11137483214, 11018431050, 10898626528,
  10778080193, 10656766357, 10534677220, 10411823481, 10288178192, 10163790535, 10038613641, 9912619243, 9785798325, 9658141597,
  9529639550, 9400303282, 9270101869, 9139025016, 9007062168, 8874202431, 8740457101, 8605792148, 8470195700, 8333655551,
  8196193426, 8057780157, 7918350341, 7777944508, 7636536163, 7494088170, 7350626366, 7206090567, 7060516172, 6913828759,
  6766049502, 6617149580, 6467108140, 6315909240, 6163528572, 6009940622, 5855126456, 5699062398, 5541723905, 5383087206,
  5223119942, 5061818023, 4899126061, 4735012166, 4569442714, 4402381899, 4233791449, 4063631499, 3891858401, 3718426626,
  3543286724, 3366397122, 3187685816, 3007090850, 2824545016, 2639974588, 2453298640, 2264428471, 2073265195, 1879702860,
  1683609894, 1484844736, 1283244515, 1078618623, 870743106, 659344155, 444086410, 224542243, 0]

private def c172_out : List Nat :=
[0, 166356487, 332122182, 497297095, 661881234, 825874607, 989277219, 1152089074, 1314310175, 1475940523,
  1636980116, 1797428952, 1957287025, 2116554329, 2275230854, 2433316589, 2590811520, 2747715631, 2904028903, 3059751314,
  3214882839, 3369423452, 3523373122, 3676731816, 3829499497, 3981676124, 4133261654, 4284256040, 4434659229, 4584471167,
  4733691793, 4882321043, 5030358849, 5177805137, 5324659828, 5470922837, 5616594076, 5761673449, 5906160854, 6050056183,
  6193359322, 6336070148, 6478188532, 6619714336, 6760647413, 6900987607, 7040734772, 7179888768, 7318449466, 7456416745,
  7593790493, 7730570611, 7866757006, 8002349594, 8137348297, 8271753046, 8405563778, 8538780438, 8671402977, 8803431353,
  8934865531, 9065705482, 9195951184, 9325602621, 9454659782, 9583122663, 9710991265, 9838265595, 9964945666, 10091031494,
  10216523103, 10341420521, 10465723780, 10589432920, 10712547984, 10835069020, 10956996079, 11078329218, 11199068498, 11319213983,
  11438765741, 11557723844, 11676088367, 11793859389, 11911036992, 12027621262, 12143612287, 12259010158, 12373814969, 12488026818,
  12601645805, 12714672032, 12827105603, 12938946624, 13050195207, 13160851462, 13270915502, 13380387441, 13489267395, 13597555481,
  13705251817, 13812356524, 13918869723, 14024791535, 14130122084, 14234861493, 14339009885, 14442567386, 14545534120, 14647910212,
  14749695787, 14850890970, 14951495886, 15051510660, 15150935415, 15249770274, 15348015361, 15445670797, 15542736702, 15639213197,
  15735100400, 15830398428, 15925107397, 16019227420, 16112758609, 16205701075, 16298054925, 16389820266, 16480997204, 16571585848,
  16661586305, 16750998678, 16839823066, 16928059566, 17015708271, 17102769269, 17189242645, 17275128483, 17360426862, 17445137856,
  17529261535, 17612797963, 17695747200, 17778109300, 17859884312, 17941072280, 18021673242, 18101687229, 18181114268, 18259954378,
  18338207572, 18415873858, 18492953235, 18569445698, 18645351235, 18720669826, 18795401444, 18869546053, 18943103609, 19016074060,
  19088457345, 19160253395, 19231462131, 19302083464, 19372117297, 19441563522, 19510422021, 19578692665, 19646375316, 19713469825,
  19779976029, 19845893756, 19911222820, 19975963023, 20040114155, 20103675992, 20166648296, 20229030816, 20290823286, 20352025425,
  20412636938, 20472657512, 20532086819, 20590924514, 20649170235, 20706823601, 20763884212, 20820351650, 20876225476, 20931505232,
  20986190438, 21040280591, 21093775165, 21146673611, 21198975353, 21250679789, 21301786291, 21352294202, 21402202834, 21451511470,
  21500219358, 21548325713, 21595829712, 21642730494, 21689027158, 21734718759, 21779804306, 21824282759, 21868153025, 21911413954,
  21954064333, 21996102883, 22037528250, 22078338997, 22118533595, 22158110408, 22197067671, 22235406751, 22273128997, 22310235741,
  22346728297, 22382608319, 22417877609, 22452537411, 22486588951, 22520033412, 22552871984, 22585105839, 22616736133, 22647764002,
  22678190540, 22708016849, 22737244013, 22765873098, 22793905152, 22821341180, 22848182141, 22874429030, 22900082877, 22925144588,
  22949615022, 22973495130, 22996785818, 23019488001, 23041602714, 23063130779, 23084072971, 23104430075, 23124202915, 23143392240,
  23161998779, 23180023243, 23197466325, 23214328698, 23230611048, 23246314040, 23261438292, 23275984401, 23289952977, 23303344611,
  23316159935, 23328399501, 23340063747, 23351153155, 23361668186, 23371609827, 23380978046, 23389773277, 23397995934, 23405646412,
  23412725085, 23419232305, 23425168406, 23430533700, 23435328444, 23439552909, 23443207343, 23446291975, 23448807011, 23450752637,
  23452128979, 23452936178, 23453174353, 23452843601, 23451943995, 23450475549, 23448438291, 23445832226, 23442657335, 23438913575,
  23434600880, 23429719160, 23424268298, 23418248114, 23411658443, 23404499094, 23396769850, 23388470469, 23379600682, 23370160704,
  23360151145, 23349571559, 23338421557, 23326700634, 23314408257, 23301543953, 23288107129, 23274097161, 23259513947, 23244356798,
  23228624992, 23212317775, 23195434360, 23177973926, 23159935619, 23141318649, 23122122090, 23102344981, 23081986322, 23061045182,
  23039520485, 23017411116, 22994716029, 22971434027, 22947564207, 22923105397, 22898056269, 22872415450, 22846181520, 22819353013,
  22791928536, 22763906524, 22735285361, 22706063379, 22676238857, 22645810150, 22614775423, 22583132784, 22550880281, 22518016100,
  22484538266, 22450444438, 22415732522, 22380400283, 22344445283, 22307865248, 22270657569, 22232819856, 22194349301, 22155243235,
  22115498838, 22075113184, 22034083272, 21992405977, 21950078044, 21907096126, 21863456759, 21819156356, 21774191212, 21728557456,
  21682251216, 21635268320, 21587604435, 21539255058, 21490215503, 21440480890, 21390046135, 21338905929, 21287054731, 21234486743,
  21181195960, 21127175993, 21072420130, 21016921308, 20960672074, 20903664551, 20845890389, 20787340714, 20728006087, 20667876359,
  20606940616, 20545187061, 20482602858, 20419173944, 20354884744, 20289717825, 20223653369, 20156667535, 20089297337, 20021541069,
  19953397000, 19884863390, 19816000078, 19746834310, 19677271665, 19607310340, 19536944246, 19466175808, 19395003167, 19323424443,
  19251437735, 19179036736, 19106223897, 19032997257, 18959354835, 18885294629, 18810810093, 18735894598, 18660555186, 18584798984,
  18508605381, 18431967518, 18354901942, 18277401762, 18199469517, 18121126897, 18042338125, 17963096058, 17883403188, 17803266942,
  17722675115, 17641625278, 17560114961, 17478141687, 17395702936, 17312801263, 17229434118, 17145593748, 17061277497, 16976487953,
  16891222428, 16805488841, 16719273811, 16632558350, 16545350398, 16457647070, 16369539060, 16280852064, 16191666365, 16101978948,
  16011786758, 15921086696, 15829875621, 15738150348, 15645907648, 15553138343, 15459845016, 15366024296, 15271672762, 15176786944,
  15081363318, 14985392119, 14888875915, 14791811021, 14694193708, 14596020163, 14497280061, 14397975957, 14298103882, 14197659777,
  14096639529, 13995038958, 13892853816, 13790079783, 13686705540, 13582733555, 13478159285, 13372978106, 13267185313, 13160776119,
  13053833426, 12946425605, 12838371313, 12729680156, 12620331849, 12510320887, 12399657050, 12288319244, 12176301669, 12063693435,
  11950393342, 11836395203, 11721692735, 11606279493, 11490148914, 11373294313, 11255725979, 11137419742, 11018368472, 10898564844,
  10778019403, 10656706461, 10534618218, 10411765373, 10288120978, 10163734215, 10038558215, 9912564711, 9785744687, 9658088853,
  9529587700, 9400252326, 9270051807, 9138975848, 9007013894, 8874155051, 8740410615, 8605746556, 8470151002, 8333611747,
  8196150516, 8057738141, 7918309219, 7777904280, 7636496829, 7494049730, 7350588820, 7206053915, 7060480414, 6913793895,
  6766015532, 6617116504, 6467075958, 6315877952, 6163498178, 6009911122, 5855097850, 5699034686, 5541697087, 5383061282,
  5223094912, 5061793886, 4899102818, 4734989817, 4569421259, 4402361338, 4233771782, 4063612726, 3891840522, 3718409641,
  3543270633, 3366381925, 3187671513, 3007077441, 2824532501, 2639962967, 2453287913, 2264418638, 2073256256, 1879694815,
  1683602743, 1484838479, 1283239152, 1078614153, 870739530, 659341473, 444084622, 224541349, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 558 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 428 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 98288712 99050640 1000000 tailC_130_1024 428 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 283364584817 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    283364584817 * 761928 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 558, (runPrimalTours 558 130 1024 100 (gsInitList180 558)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 558) (b := 130) (epsP := 1024) (s_sub_b := 428) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 98288712) (bp := 99050640) (p := 761928) (q := 1000000)
    (D := 1000000000) (A := 283364584817) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 558 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 388) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 558 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 387) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 558 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 386) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 558 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 386) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 558 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 558 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 558 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 558 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 558 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 558 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 558 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 558 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 166356452 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 558 W14_D_FIN W14_EPS_172 (runCone 558 w14OuterCone c172_out) = 166356452 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 166356452 D24 (1422844 * 1422844) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 558 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 558 558 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 558 558 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 558, (gsSchedUQ24_180 558 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 558 w14OuterStages = (runPrimalTours 558 172 W14_EPS_172 22 (runPrimalTours 558 171 W14_EPS_172 3 (runPrimalTours 558 170 W14_EPS_172 6 (runPrimalTours 558 130 W14_EPS_PRE 100 (gsInitList180 558))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 558 w14OuterStages = (runPrimalTours 558 172 44000 22 (runPrimalTours 558 171 44000 3 (runPrimalTours 558 170 44000 6 (runPrimalTours 558 130 1024 100 (gsInitList180 558))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 558, (runPrimalTours 558 170 44000 6 (runPrimalTours 558 130 1024 100 (gsInitList180 558))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 558, (runPrimalTours 558 171 44000 3 (runPrimalTours 558 170 44000 6 (runPrimalTours 558 130 1024 100 (gsInitList180 558)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 558 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 558) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 558) (le_refl 558)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 558) (le_refl 558)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 166356452 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 558 W14_D_FIN W14_EPS_172
            (runCone 558 w14OuterCone (gsSchedUQ24_180 558 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 558 W14_D_FIN W14_EPS_172 (runCone 558 w14OuterCone c172_out) := hmono_n
      _ = 166356452 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((166356452 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1422844 * 1422844 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
