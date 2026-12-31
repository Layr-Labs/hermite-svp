import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 586` Hermite Multiplier (`gamma = 1816245 / 10000 = 181.624500`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x7 -> 171x3 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `174548166` (`gamma_exact = 181.624381 <= 181.624500`).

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
def W14_GAMMA_NUM : Nat := 1816245
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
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
[0, 1477644480, 2950237184, 4417778112, 5880267264, 7337704640, 8790090240, 10237424064, 11679706112, 13116936384,
  14549114880, 15976241600, 17398316544, 18815339712, 20227311104, 21634230720, 23036098560, 24432914624, 25824678912, 27211391424,
  28593052160, 29969661120, 31341218304, 32707723712, 34069177344, 35425579200, 36776929280, 38123227584, 39464474112, 40800668864,
  42131811840, 43457903040, 44778942464, 46094930112, 47405865984, 48711750080, 50012582400, 51308362944, 52599091712, 53884768704,
  55165393920, 56440967360, 57711489024, 58976958912, 60237377024, 61492743360, 62743057920, 63988320704, 65228531712, 66463690944,
  67693798400, 68918854080, 70138857984, 71353810112, 72563710464, 73768559040, 74968355840, 76163100864, 77352794112, 78537435584,
  79717025280, 80891563200, 82061049344, 83225483712, 84384866304, 85539197120, 86688476160, 87832703424, 88971878912, 90106002624,
  91235074560, 92359094720, 93478063104, 94591979712, 95700844544, 96804657600, 97903418880, 98997128384, 100085786112, 101169392064,
  102247946240, 103321448640, 104389899264, 105453298112, 106511645184, 107564940480, 108613184000, 109656375744, 110694515712, 111727603904,
  112755640320, 113778624960, 114796557824, 115809438912, 116817268224, 117820045760, 118817771520, 119810445504, 120798067712, 121780638144,
  122758156800, 123730623680, 124698038784, 125660402112, 126617713664, 127569973440, 128517181440, 129459337664, 130396442112, 131328494784,
  132255495680, 133177444800, 134094342144, 135006187712, 135912981504, 136814723520, 137711413760, 138603052224, 139489638912, 140371173824,
  141247656960, 142119088320, 142985467904, 143846795712, 144703071744, 145554296000, 146400468480, 147241589184, 148077658112, 148908675264,
  149734640640, 150555554240, 151371416064, 152182226112, 152987984384, 153788690880, 154584345600, 155374948544, 156160499712, 156940999104,
  157716446720, 158486842560, 159252186624, 160012478912, 160767719424, 161517908160, 162263045120, 163003130304, 163738163712, 164468145344,
  165193075200, 165912953280, 166627779584, 167337554112, 168042276864, 168741947840, 169436567040, 170126134464, 170810650112, 171490113984,
  172164526080, 172833886400, 173498194944, 174157451712, 174811656704, 175460809920, 176104911360, 176743961024, 177377958912, 178006905024,
  178630799360, 179249641920, 179863432704, 180472171712, 181075858944, 181674494400, 182268078080, 182856609984, 183440090112, 184018518464,
  184591895040, 185160219840, 185723492864, 186281714112, 186834883584, 187383001280, 187926067200, 188464081344, 188997043712, 189524954304,
  190047813120, 190565620160, 191078375424, 191586078912, 192088730624, 192586330560, 193078878720, 193566375104, 194048819712, 194526212544,
  194998553600, 195465842880, 195928080384, 196385266112, 196837400064, 197284482240, 197726512640, 198163491264, 198595418112, 199022293184,
  199444116480, 199860888000, 200272607744, 200679275712, 201080891904, 201477456320, 201868968960, 202255429824, 202636838912, 203013196224,
  203384501760, 203750755520, 204111957504, 204468107712, 204819206144, 205165252800, 205506247680, 205842190784, 206173082112, 206498921664,
  206819709440, 207135445440, 207446129664, 207751762112, 208052342784, 208347871680, 208638348800, 208923774144, 209204147712, 209479469504,
  209749739520, 210014957760, 210275124224, 210530238912, 210780301824, 211025312960, 211265272320, 211500179904, 211730035712, 211954839744,
  212174592000, 212389292480, 212598941184, 212803538112, 213003083264, 213197576640, 213387018240, 213571408064, 213750746112, 213925032384,
  214094266880, 214258449600, 214417580544, 214571659712, 214720687104, 214864662720, 215003586560, 215137458624, 215266278912, 215390047424,
  215508764160, 215622429120, 215731042304, 215834603712, 215933113344, 216026571200, 216114977280, 216198331584, 216276634112, 216349884864,
  216418083840, 216481231040, 216539326464, 216592370112, 216640361984, 216683302080, 216721190400, 216754026944, 216781811712, 216804544704,
  216822225920, 216834855360, 216842433024, 216844958912, 216842433024, 216834855360, 216822225920, 216804544704, 216781811712, 216754026944,
  216721190400, 216683302080, 216640361984, 216592370112, 216539326464, 216481231040, 216418083840, 216349884864, 216276634112, 216198331584,
  216114977280, 216026571200, 215933113344, 215834603712, 215731042304, 215622429120, 215508764160, 215390047424, 215266278912, 215137458624,
  215003586560, 214864662720, 214720687104, 214571659712, 214417580544, 214258449600, 214094266880, 213925032384, 213750746112, 213571408064,
  213387018240, 213197576640, 213003083264, 212803538112, 212598941184, 212389292480, 212174592000, 211954839744, 211730035712, 211500179904,
  211265272320, 211025312960, 210780301824, 210530238912, 210275124224, 210014957760, 209749739520, 209479469504, 209204147712, 208923774144,
  208638348800, 208347871680, 208052342784, 207751762112, 207446129664, 207135445440, 206819709440, 206498921664, 206173082112, 205842190784,
  205506247680, 205165252800, 204819206144, 204468107712, 204111957504, 203750755520, 203384501760, 203013196224, 202636838912, 202255429824,
  201868968960, 201477456320, 201080891904, 200679275712, 200272607744, 199860888000, 199444116480, 199022293184, 198595418112, 198163491264,
  197726512640, 197284482240, 196837400064, 196385266112, 195928080384, 195465842880, 194998553600, 194526212544, 194048819712, 193566375104,
  193078878720, 192586330560, 192088730624, 191586078912, 191078375424, 190565620160, 190047813120, 189524954304, 188997043712, 188464081344,
  187926067200, 187383001280, 186834883584, 186281714112, 185723492864, 185160219840, 184591895040, 184018518464, 183440090112, 182856609984,
  182268078080, 181674494400, 181075858944, 180472171712, 179863432704, 179249641920, 178630799360, 178006905024, 177377958912, 176743961024,
  176104911360, 175460809920, 174811656704, 174157451712, 173498194944, 172833886400, 172164526080, 171490113984, 170810650112, 170126134464,
  169436567040, 168741947840, 168042276864, 167337554112, 166627779584, 165912953280, 165193075200, 164468145344, 163738163712, 163003130304,
  162263045120, 161517908160, 160767719424, 160012478912, 159252186624, 158486842560, 157716446720, 156940999104, 156160499712, 155374948544,
  154584345600, 153788690880, 152987984384, 152182226112, 151371416064, 150555554240, 149734640640, 148908675264, 148077658112, 147241589184,
  146400468480, 145554296000, 144703071744, 143846795712, 142985467904, 142119088320, 141247656960, 140371173824, 139489638912, 138603052224,
  137711413760, 136814723520, 135912981504, 135006187712, 134094342144, 133177444800, 132255495680, 131328494784, 130396442112, 129459337664,
  128517181440, 127569973440, 126617713664, 125660402112, 124698038784, 123730623680, 122758156800, 121780638144, 120798067712, 119810445504,
  118817771520, 117820045760, 116817268224, 115809438912, 114796557824, 113778624960, 112755640320, 111727603904, 110694515712, 109656375744,
  108613184000, 107564940480, 106511645184, 105453298112, 104389899264, 103321448640, 102247946240, 101169392064, 100085786112, 98997128384,
  97903418880, 96804657600, 95700844544, 94591979712, 93478063104, 92359094720, 91235074560, 90106002624, 88971878912, 87832703424,
  86688476160, 85539197120, 84384866304, 83225483712, 82061049344, 80891563200, 79717025280, 78537435584, 77352794112, 76163100864,
  74968355840, 73768559040, 72563710464, 71353810112, 70138857984, 68918854080, 67693798400, 66463690944, 65228531712, 63988320704,
  62743057920, 61492743360, 60237377024, 58976958912, 57711489024, 56440967360, 55165393920, 53884768704, 52599091712, 51308362944,
  50012582400, 48711750080, 47405865984, 46094930112, 44778942464, 43457903040, 42131811840, 40800668864, 39464474112, 38123227584,
  36776929280, 35425579200, 34069177344, 32707723712, 31341218304, 29969661120, 28593052160, 27211391424, 25824678912, 24432914624,
  23036098560, 21634230720, 20227311104, 18815339712, 17398316544, 15976241600, 14549114880, 13116936384, 11679706112, 10237424064,
  8790090240, 7337704640, 5880267264, 4417778112, 2950237184, 1477644480, 0]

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
[0, 211428267, 422136951, 632126053, 841395573, 1049945512, 1257775870, 1464886649, 1671277850, 1876949475,
  2081901526, 2286134005, 2489646915, 2692440259, 2894514039, 3095868259, 3296502923, 3496418035, 3695613599, 3894089619,
  4091846100, 4288883048, 4485200467, 4680798363, 4875676742, 5069835610, 5263274973, 5455994838, 5647995211, 5839276100,
  6029837511, 6219679452, 6408801930, 6597204953, 6784888528, 6971852663, 7158097367, 7343622647, 7528428511, 7712514967,
  7895882024, 8078529689, 8260457971, 8441666877, 8622156415, 8801926593, 8980977419, 9159308900, 9336921043, 9513813855,
  9689987343, 9865441513, 10040176370, 10214191920, 10387488168, 10560065119, 10731922776, 10903061142, 11073480220, 11243180011,
  11412160516, 11580421736, 11747963669, 11914786313, 12080889664, 12246273719, 12410938471, 12574883914, 12738110039, 12900616835,
  13062404291, 13223472393, 13383821126, 13543450473, 13702360417, 13860550939, 14018022020, 14174773639, 14330805776, 14486118409,
  14640711516, 14794585075, 14947739064, 15100173460, 15251888241, 15402883385, 15553158869, 15702714671, 15851550770, 15999667144,
  16147063774, 16293740639, 16439697719, 16584934996, 16729452453, 16873250072, 17016327838, 17158685735, 17300323749, 17441241867,
  17581440078, 17720918371, 17859676736, 17997715165, 18135033651, 18271632188, 18407510772, 18542669400, 18677108070, 18810826781,
  18943825535, 19076104335, 19207663184, 19338502088, 19468621054, 19598020091, 19726699209, 19854658420, 19981897737, 20108417174,
  20234216748, 20359296477, 20483656379, 20607296475, 20730216787, 20852417338, 20973898152, 21094659256, 21214700676, 21334022441,
  21452624580, 21570507124, 21687670105, 21804113555, 21919837507, 22034841996, 22149127057, 22262692727, 22375539042, 22487666040,
  22599073759, 22709762237, 22819731513, 22928981627, 23037512619, 23145324528, 23252417394, 23358791257, 23464446157, 23569382134,
  23673599227, 23777097475, 23879876916, 23981937588, 24083279528, 24183902772, 24283807356, 24382993314, 24481460678, 24579209481,
  24676239752, 24772551519, 24868144809, 24963019647, 25057176055, 25150614053, 25243333658, 25335334886, 25426617749, 25517182256,
  25607028414, 25696156224, 25784565686, 25872256795, 25959229542, 26045483913, 26131019891, 26215837453, 26299936572, 26383317214,
  26465979340, 26547922906, 26629147861, 26709654147, 26789441699, 26868510444, 26946860303, 27024491188, 27101403001, 27177595637,
  27253068979, 27327822901, 27401857266, 27475171925, 27547766716, 27619641465, 27690795983, 27761230067, 27830943495, 27899936030,
  27968207451, 28035757557, 28102586163, 28168693100, 28234078216, 28298741374, 28362682458, 28425901363, 28488397998, 28550172287,
  28611224168, 28671553592, 28731160524, 28790044942, 28848206835, 28905646206, 28962363069, 29018357448, 29073629380, 29128178911,
  29182006098, 29235111008, 29287493716, 29339154307, 29390092875, 29440309522, 29489804358, 29538577501, 29586629075, 29633959212,
  29680568050, 29726455734, 29771622415, 29816068248, 29859793394, 29902798019, 29945082293, 29986646390, 30027490489, 30067614771,
  30107019425, 30145704654, 30183670660, 30220917649, 30257445826, 30293255397, 30328346568, 30362719545, 30396374534, 30429311744,
  30461531383, 30493033656, 30523818768, 30553886919, 30583238307, 30611873126, 30639791568, 30666993821, 30693480067, 30719250484,
  30744305246, 30768644521, 30792268471, 30815177252, 30837371014, 30858849903, 30879614058, 30899663611, 30918998683, 30937619389,
  30955525832, 30972718108, 30989196301, 31004960486, 31020010726, 31034347072, 31047969564, 31060878230, 31073073084, 31084554127,
  31095321347, 31105374718, 31114714198, 31123339729, 31131251236, 31138448628, 31144931796, 31150700613, 31155754933, 31160094591,
  31163719400, 31166629153, 31168823621, 31170302553, 31171065673, 31171112680, 31170443250, 31169057030, 31166953640, 31164132673,
  31160593690, 31156336224, 31151359774, 31145663806, 31139247751, 31132111003, 31124252917, 31115672809, 31106369952, 31096343574,
  31085592859, 31074116941, 31061914903, 31048985774, 31035328526, 31020942069, 31005825250, 30989976846, 30973395562, 30956080023,
  30938028769, 30919240250, 30899712814, 30879444700, 30858434027, 30836678778, 30814176783, 30790925698, 30766922968, 30742170717,
  30716671112, 30690426201, 30663437870, 30635708053, 30607238645, 30578032225, 30548090011, 30517413830, 30486005471, 30453866686,
  30420999190, 30387404660, 30353084737, 30318041023, 30282275037, 30245788308, 30208582326, 30170658543, 30132018374, 30092663196,
  30052594300, 30011812987, 29970320519, 29928118120, 29885206976, 29841588184, 29797262852, 29752232049, 29706496805, 29660058111,
  29612916917, 29565074133, 29516530630, 29467287184, 29417344585, 29366703582, 29315364882, 29263329151, 29210597013, 29157169724,
  29103049058, 29048235380, 28992729125, 28936530569, 28879639945, 28822057558, 28763783549, 28704818013, 28645161731, 28584814697,
  28523776861, 28462048122, 28399628332, 28336517293, 28272714757, 28208220558, 28143034344, 28077155713, 28010584208, 27943319458,
  27875360896, 27806707900, 27737359936, 27667316265, 27596576534, 27525140032, 27453005835, 27380172957, 27306640349, 27232406897,
  27157471581, 27081833150, 27005490285, 26928441595, 26850685616, 26772220983, 26693046080, 26613159211, 26532558601, 26451242654,
  26369209564, 26286457034, 26202983098, 26118785600, 26033862117, 25948210443, 25861827925, 25774712204, 25686860367, 25598269686,
  25508937232, 25418859940, 25328034644, 25236458018, 25144126563, 25051036664, 24957184551, 24862566294, 24767177812, 24671014805,
  24574072977, 24476347638, 24377833890, 24278526614, 24178420456, 24077509809, 23975788804, 23873251281, 23769890779, 23665700506,
  23560673404, 23454801916, 23348078069, 23240493434, 23132039083, 23022705536, 22912482704, 22801359818, 22689325381, 22576366975,
  22462471194, 22347623487, 22231807957, 22115007118, 21997201529, 21878369346, 21758485658, 21637520769, 21516080231, 21394171968,
  21271782599, 21148893141, 21025511535, 20901634901, 20777353933, 20652494332, 20527136383, 20401277075, 20274913354, 20148042126,
  20020660252, 19892764551, 19764351796, 19635412813, 19505950188, 19375960554, 19245440493, 19114386539, 18982795171, 18850656628,
  18717973481, 18584742050, 18450958609, 18316619350, 18181713951, 18046244971, 17910208446, 17773600320, 17636416485, 17498652766,
  17360304919, 17221368629, 17081832581, 16941699248, 16800964092, 16659622495, 16517669756, 16375101094, 16231999415, 16088433097,
  15944220801, 15799372140, 15653866835, 15507699386, 15360879580, 15213386329, 15065213839, 14916451227, 14766997301, 14616845880,
  14465990688, 14314425288, 14162143124, 14009137518, 13855418768, 13700962712, 13545762228, 13389810000, 13233116582, 13075656295,
  12917421348, 12758422450, 12598632663, 12438101180, 12276781142, 12114644293, 11951681628, 11787883870, 11623241522, 11457765694,
  11291425474, 11124210582, 10956110476, 10787114277, 10617233295, 10446433517, 10274703087, 10102029816, 9928435446, 9753890826,
  9578330574, 9401795239, 9224258347, 9045682784, 8866094410, 8685433064, 8503734170, 8320923332, 8137021752, 7952000638,
  7765839167, 7578521430, 7390023153, 7200318858, 7009389649, 6817211891, 6623761084, 6429013504, 6232936841, 6035527057,
  5836728822, 5636510307, 5434837954, 5231676029, 5026986337, 4820729098, 4612860758, 4403335891, 4192105158, 3979127112,
  3764329891, 3547651695, 3329025496, 3108377773, 2885627836, 2660687259, 2433457481, 2203832942, 1971682547, 1736865332,
  1499219193, 1258554546, 1014648869, 767230502, 515967666, 260439896, 0]

private def eVec130 : List Nat :=
[0, 7546101, 15072768, 22579826, 30067097, 37534406, 44981579, 52408442, 59814825, 67200555,
  74565464, 81909381, 89232140, 96533573, 103813515, 111071801, 118308269, 125522754, 132715097, 139885137,
  147032715, 154157672, 161259852, 168339099, 175395258, 182428176, 189437699, 196423677, 203385959, 210324396,
  217238839, 224129142, 230995158, 237836742, 244653751, 251446043, 258213475, 264955907, 271673199, 278365214,
  285031815, 291672864, 298288228, 304877772, 311441365, 317978873, 324490167, 330975117, 337433595, 343865473,
  350270627, 356648930, 363000259, 369324490, 375621504, 381891178, 388133394, 394348032, 400534977, 406694111,
  412825320, 418928489, 425003507, 431050260, 437068639, 443058534, 449019837, 454952439, 460856236, 466731121,
  472576991, 478393742, 484181273, 489939483, 495668272, 501367542, 507037196, 512677136, 518287269, 523867499,
  529417734, 534937882, 540427853, 545887558, 551316907, 556715815, 562084194, 567421961, 572729031, 578005322,
  583250753, 588465244, 593648716, 598801092, 603922293, 609012246, 614070876, 619098110, 624093876, 629058103,
  633990723, 638891666, 643760865, 648598255, 653403771, 658177348, 662918926, 667628442, 672305836, 676951049,
  681564024, 686144704, 690693034, 695208959, 699692426, 704143384, 708561780, 712947567, 717300695, 721621117,
  725908787, 730163659, 734385691, 738574838, 742731059, 746854314, 750944564, 755001770, 759025894, 763016902,
  766974757, 770899426, 774790876, 778649076, 782473995, 786265604, 790023873, 793748776, 797440287, 801098380,
  804723032, 808314218, 811871917, 815396109, 818886773, 822343890, 825767443, 829157414, 832513788, 835836551,
  839125687, 842381185, 845603033, 848791220, 851945736, 855066572, 858153722, 861207176, 864226931, 867212981,
  870165321, 873083950, 875968864, 878820063, 881637547, 884421316, 887171372, 889887718, 892570356, 895219292,
  897834530, 900416078, 902963941, 905478127, 907958646, 910405508, 912818722, 915198300, 917544254, 919856597,
  922135344, 924380508, 926592106, 928770154, 930914669, 933025668, 935103171, 937147197, 939157767, 941134902,
  943078622, 944988952, 946865915, 948709534, 950519835, 952296843, 954040584, 955751086, 957428377, 959072485,
  960683440, 962261273, 963806018, 965317710, 966796383, 968242076, 969654827, 971034676, 972381665, 973695836,
  974977233, 976225902, 977441888, 978625241, 979776008, 980894239, 981979987, 983033303, 984054241, 985042855,
  985999201, 986923336, 987815318, 988675205, 989503057, 990298936, 991062902, 991795018, 992495348, 993163957,
  993800909, 994406271, 994980111, 995522496, 996033494, 996513176, 996961612, 997378873, 997765030, 998120157,
  998444327, 998737614, 999000092, 999231837, 999432925, 999603433, 999743439, 999853019, 999932253, 999981220,
  1000000000, 999988673, 999947319, 999876021, 999774860, 999643919, 999483281, 999293028, 999073246, 998824017,
  998545428, 998237564, 997900509, 997534351, 997139175, 996715068, 996262119, 995780414, 995270041, 994731089,
  994163647, 993567803, 992943647, 992291268, 991610757, 990902203, 990165697, 989401331, 988609193, 987789377,
  986941974, 986067075, 985164772, 984235157, 983278324, 982294363, 981283369, 980245434, 979180651, 978089113,
  976970915, 975826148, 974654908, 973457287, 972233381, 970983282, 969707085, 968404885, 967076775, 965722851,
  964343207, 962937936, 961507135, 960050898, 958569319, 957062493, 955530516, 953973482, 952391486, 950784623,
  949152988, 947496676, 945815782, 944110401, 942380628, 940626559, 938848287, 937045908, 935219516, 933369208,
  931495076, 929597217, 927675725, 925730695, 923762221, 921770398, 919755320, 917717082, 915655778, 913571586,
  911464681, 909335238, 907183431, 905009432, 902813412, 900595539, 898355982, 896094908, 893812482, 891508868,
  889184231, 886838730, 884472527, 882085780, 879678649, 877251290, 874803858, 872336507, 869849392, 867342664,
  864816473, 862270970, 859706304, 857122620, 854520067, 851898789, 849258930, 846600632, 843924039, 841229290,
  838516525, 835785883, 833037502, 830271517, 827488064, 824687278, 821869292, 819034237, 816182247, 813313450,
  810427976, 807525953, 804607510, 801672771, 798721862, 795754908, 792772032, 789773356, 786759003, 783729092,
  780683744, 777623077, 774547209, 771456256, 768350336, 765229563, 762094051, 758943913, 755779263, 752600212,
  749406870, 746199348, 742977755, 739742198, 736492785, 733229624, 729952819, 726662475, 723358698, 720041589,
  716711252, 713367788, 710011298, 706641884, 703259643, 699864674, 696457076, 693036946, 689604380, 686159473,
  682702321, 679233018, 675751658, 672258332, 668753133, 665236153, 661707482, 658167210, 654615426, 651052219,
  647477677, 643891886, 640294934, 636686906, 633067888, 629437963, 625797216, 622145731, 618483589, 614810873,
  611127663, 607434042, 603730088, 600015882, 596291502, 592557026, 588812533, 585058098, 581293799, 577519712,
  573735912, 569942473, 566139469, 562326975, 558505063, 554673806, 550833276, 546983543, 543124679, 539256754,
  535379838, 531493999, 527599307, 523695829, 519783634, 515862787, 511933356, 507995408, 504057460, 500119512,
  496181564, 492243616, 488305668, 484367720, 480429772, 476491824, 472553876, 468615928, 464677980, 460740032,
  456802084, 452864135, 448926186, 444988237, 441050288, 437112339, 433174390, 429236441, 425298492, 421360543,
  417422594, 413484645, 409546696, 405608747, 401670798, 397732849, 393794900, 389856951, 385919002, 381981053,
  378043104, 374105155, 370167206, 366229257, 362291308, 358353359, 354415410, 350477461, 346539512, 342601563,
  338663614, 334725665, 330787716, 326849767, 322911818, 318973869, 315035920, 311097971, 307160022, 303222073,
  299284124, 295346175, 291408226, 287470277, 283532328, 279594379, 275656430, 271718481, 267780532, 263842583,
  259904634, 255966685, 252028736, 248090787, 244152838, 240214889, 236276940, 232338991, 228401042, 224463093,
  220525144, 216587195, 212649246, 208711297, 204773348, 200835399, 196897450, 192959501, 189021552, 185083603,
  181145654, 177207705, 173269756, 169331807, 165393858, 161455909, 157517960, 153580011, 149642062, 145704113,
  141766164, 137828215, 133890266, 129952317, 126014368, 122076419, 118138470, 114200521, 110262572, 106324623,
  102386674, 98448725, 94510776, 90572827, 86634878, 82696929, 78758980, 74821031, 70883082, 66945133,
  63007184, 59069235, 55131286, 51193337, 47255388, 43317439, 39379490, 35441541, 31503592, 27565643,
  23627694, 19689745, 15751796, 11813847, 7875898, 3937949, 0]

private def u130 : List Nat :=
[0, 211428268, 422136952, 632126054, 841395574, 1049945513, 1257775871, 1464886650, 1671277851, 1876949476,
  2081901527, 2286134006, 2489646916, 2692440260, 2894514040, 3095868260, 3296502924, 3496418036, 3695613600, 3894089620,
  4091846102, 4288883050, 4485200469, 4680798365, 4875676744, 5069835612, 5263274975, 5455994840, 5647995213, 5839276102,
  6029837513, 6219679454, 6408801932, 6597204955, 6784888530, 6971852665, 7158097369, 7343622649, 7528428513, 7712514969,
  7895882026, 8078529692, 8260457974, 8441666880, 8622156418, 8801926596, 8980977422, 9159308903, 9336921046, 9513813858,
  9689987346, 9865441516, 10040176373, 10214191923, 10387488171, 10560065122, 10731922779, 10903061145, 11073480223, 11243180014,
  11412160519, 11580421739, 11747963672, 11914786317, 12080889668, 12246273723, 12410938475, 12574883918, 12738110043, 12900616839,
  13062404295, 13223472397, 13383821130, 13543450477, 13702360421, 13860550943, 14018022024, 14174773643, 14330805780, 14486118413,
  14640711520, 14794585079, 14947739068, 15100173464, 15251888245, 15402883389, 15553158873, 15702714675, 15851550775, 15999667149,
  16147063779, 16293740644, 16439697724, 16584935001, 16729452458, 16873250077, 17016327843, 17158685740, 17300323754, 17441241872,
  17581440083, 17720918376, 17859676741, 17997715170, 18135033656, 18271632193, 18407510777, 18542669405, 18677108075, 18810826786,
  18943825540, 19076104340, 19207663189, 19338502093, 19468621059, 19598020096, 19726699214, 19854658425, 19981897743, 20108417180,
  20234216754, 20359296483, 20483656385, 20607296481, 20730216793, 20852417344, 20973898158, 21094659262, 21214700682, 21334022447,
  21452624586, 21570507130, 21687670111, 21804113561, 21919837513, 22034842002, 22149127063, 22262692733, 22375539048, 22487666046,
  22599073765, 22709762243, 22819731519, 22928981633, 23037512625, 23145324534, 23252417400, 23358791263, 23464446163, 23569382140,
  23673599233, 23777097481, 23879876922, 23981937594, 24083279534, 24183902778, 24283807363, 24382993321, 24481460685, 24579209488,
  24676239759, 24772551526, 24868144816, 24963019654, 25057176062, 25150614060, 25243333665, 25335334893, 25426617756, 25517182263,
  25607028421, 25696156231, 25784565693, 25872256802, 25959229549, 26045483920, 26131019898, 26215837460, 26299936579, 26383317221,
  26465979347, 26547922913, 26629147868, 26709654154, 26789441706, 26868510451, 26946860310, 27024491195, 27101403008, 27177595644,
  27253068986, 27327822908, 27401857273, 27475171932, 27547766723, 27619641472, 27690795990, 27761230074, 27830943502, 27899936037,
  27968207458, 28035757564, 28102586170, 28168693107, 28234078223, 28298741381, 28362682465, 28425901370, 28488398005, 28550172294,
  28611224175, 28671553599, 28731160531, 28790044949, 28848206842, 28905646213, 28962363076, 29018357455, 29073629387, 29128178918,
  29182006105, 29235111015, 29287493723, 29339154314, 29390092882, 29440309529, 29489804365, 29538577508, 29586629082, 29633959219,
  29680568057, 29726455741, 29771622422, 29816068255, 29859793401, 29902798026, 29945082300, 29986646397, 30027490496, 30067614778,
  30107019432, 30145704661, 30183670667, 30220917656, 30257445833, 30293255404, 30328346575, 30362719552, 30396374541, 30429311751,
  30461531390, 30493033663, 30523818775, 30553886926, 30583238314, 30611873133, 30639791575, 30666993828, 30693480074, 30719250491,
  30744305253, 30768644528, 30792268478, 30815177259, 30837371021, 30858849910, 30879614065, 30899663618, 30918998690, 30937619396,
  30955525839, 30972718115, 30989196308, 31004960493, 31020010733, 31034347079, 31047969571, 31060878237, 31073073091, 31084554134,
  31095321354, 31105374725, 31114714205, 31123339736, 31131251243, 31138448635, 31144931803, 31150700620, 31155754940, 31160094598,
  31163719407, 31166629160, 31168823628, 31170302560, 31171065680, 31171112687, 31170443257, 31169057037, 31166953647, 31164132680,
  31160593697, 31156336231, 31151359781, 31145663813, 31139247758, 31132111010, 31124252924, 31115672816, 31106369959, 31096343581,
  31085592866, 31074116948, 31061914910, 31048985781, 31035328533, 31020942076, 31005825257, 30989976853, 30973395569, 30956080030,
  30938028776, 30919240257, 30899712821, 30879444707, 30858434034, 30836678785, 30814176790, 30790925705, 30766922975, 30742170724,
  30716671119, 30690426208, 30663437877, 30635708060, 30607238652, 30578032232, 30548090018, 30517413837, 30486005478, 30453866693,
  30420999197, 30387404667, 30353084744, 30318041030, 30282275044, 30245788315, 30208582333, 30170658550, 30132018381, 30092663203,
  30052594307, 30011812994, 29970320526, 29928118126, 29885206982, 29841588190, 29797262858, 29752232055, 29706496811, 29660058117,
  29612916923, 29565074139, 29516530636, 29467287190, 29417344591, 29366703588, 29315364888, 29263329157, 29210597019, 29157169730,
  29103049064, 29048235386, 28992729131, 28936530575, 28879639951, 28822057564, 28763783555, 28704818019, 28645161737, 28584814703,
  28523776867, 28462048128, 28399628338, 28336517299, 28272714763, 28208220564, 28143034350, 28077155719, 28010584214, 27943319464,
  27875360902, 27806707906, 27737359942, 27667316271, 27596576540, 27525140038, 27453005841, 27380172963, 27306640355, 27232406903,
  27157471587, 27081833155, 27005490290, 26928441600, 26850685621, 26772220988, 26693046085, 26613159216, 26532558606, 26451242659,
  26369209569, 26286457039, 26202983103, 26118785605, 26033862122, 25948210448, 25861827930, 25774712209, 25686860372, 25598269691,
  25508937237, 25418859945, 25328034649, 25236458023, 25144126568, 25051036669, 24957184556, 24862566299, 24767177817, 24671014810,
  24574072982, 24476347643, 24377833895, 24278526619, 24178420461, 24077509814, 23975788809, 23873251286, 23769890784, 23665700511,
  23560673409, 23454801920, 23348078073, 23240493438, 23132039087, 23022705540, 22912482708, 22801359822, 22689325385, 22576366979,
  22462471198, 22347623491, 22231807961, 22115007122, 21997201533, 21878369350, 21758485662, 21637520773, 21516080235, 21394171972,
  21271782603, 21148893145, 21025511539, 20901634905, 20777353937, 20652494336, 20527136387, 20401277079, 20274913358, 20148042130,
  20020660256, 19892764555, 19764351800, 19635412817, 19505950192, 19375960558, 19245440497, 19114386543, 18982795174, 18850656631,
  18717973484, 18584742053, 18450958612, 18316619353, 18181713954, 18046244974, 17910208449, 17773600323, 17636416488, 17498652769,
  17360304922, 17221368632, 17081832584, 16941699251, 16800964095, 16659622498, 16517669759, 16375101097, 16231999418, 16088433100,
  15944220804, 15799372143, 15653866838, 15507699389, 15360879583, 15213386332, 15065213842, 14916451230, 14766997304, 14616845883,
  14465990691, 14314425291, 14162143127, 14009137521, 13855418770, 13700962714, 13545762230, 13389810002, 13233116584, 13075656297,
  12917421350, 12758422452, 12598632665, 12438101182, 12276781144, 12114644295, 11951681630, 11787883872, 11623241524, 11457765696,
  11291425476, 11124210584, 10956110478, 10787114279, 10617233297, 10446433519, 10274703089, 10102029818, 9928435448, 9753890828,
  9578330576, 9401795241, 9224258349, 9045682786, 8866094412, 8685433066, 8503734172, 8320923334, 8137021754, 7952000640,
  7765839168, 7578521431, 7390023154, 7200318859, 7009389650, 6817211892, 6623761085, 6429013505, 6232936842, 6035527058,
  5836728823, 5636510308, 5434837955, 5231676030, 5026986338, 4820729099, 4612860759, 4403335892, 4192105159, 3979127113,
  3764329892, 3547651696, 3329025497, 3108377774, 2885627837, 2660687260, 2433457482, 2203832943, 1971682548, 1736865333,
  1499219194, 1258554547, 1014648870, 767230503, 515967667, 260439897, 0]

private def c170_out : List Nat :=
[0, 178492966, 356380823, 533663546, 710341112, 886413498, 1061880682, 1236742642, 1410999358, 1584650809,
  1757696975, 1930137836, 2101973374, 2273203569, 2443828404, 2613847860, 2783261919, 2952070564, 3120273777, 3287871542,
  3454863841, 3621250657, 3787031972, 3952207770, 4116778033, 4280742744, 4444101885, 4606855438, 4769003385, 4930545708,
  5091482387, 5251813402, 5411538734, 5570658361, 5729172263, 5887080416, 6044382798, 6201079385, 6357170152, 6512655073,
  6667534121, 6821807267, 6975474482, 7128535735, 7280990994, 7432840224, 7584083390, 7734720455, 7884751379, 8034176122,
  8182994640, 8331206888, 8478812819, 8625812383, 8772205528, 8917992199, 9063172338, 9207745885, 9351712776, 9495072944,
  9637826320, 9779972831, 9921512399, 10062444944, 10202770380, 10342488619, 10481599568, 10620103129, 10757999199, 10895287670,
  11031968428, 11168041356, 11303506328, 11438363213, 11572611874, 11706252166, 11839283936, 11971707025, 12103521263, 12234726472,
  12365322484, 12495309140, 12624686293, 12753453807, 12881611557, 13009159425, 13136097303, 13262425090, 13388142694, 13513250031,
  13637747026, 13761633610, 13884909723, 14007575311, 14129630329, 14251074738, 14371908507, 14492131611, 14611744032, 14730745758,
  14849136784, 14966917111, 15084086745, 15200645700, 15316593995, 15431931655, 15546658712, 15660775201, 15774281164, 15887176648,
  15999461704, 16111136388, 16222200760, 16332654886, 16442498834, 16551732679, 16660356498, 16768370372, 16875774387, 16982568631,
  17088753197, 17194328181, 17299293683, 17403649805, 17507396652, 17610534332, 17713062958, 17814982644, 17916293506, 18016995661,
  18117089230, 18216574335, 18315451101, 18413719653, 18511380120, 18608432630, 18704877314, 18800714304, 18895943733, 18990565735,
  19084580444, 19177987995, 19270788524, 19362982168, 19454569062, 19545549344, 19635923149, 19725690614, 19814851875, 19903407068,
  19991356327, 20078699787, 20165437581, 20251569842, 20337096701, 20422018288, 20506334731, 20590046157, 20673152691, 20755654457,
  20837551578, 20918844183, 20999532396, 21079616339, 21159096131, 21237971888, 21316243722, 21393911741, 21470976051, 21547436755,
  21623293953, 21698547741, 21773198209, 21847245442, 21920689522, 21993530525, 22065768521, 22137403577, 22208435752, 22278865100,
  22348691670, 22417915504, 22486536637, 22554555100, 22621970916, 22688784102, 22754994669, 22820602621, 22885607954, 22950010656,
  23013810706, 23077008076, 23139602729, 23201594619, 23262983691, 23323769880, 23383953112, 23443533303, 23502510359, 23560884175,
  23618654636, 23675821616, 23732384978, 23788344572, 23843700236, 23898451796, 23952599064, 24006141840, 24059079910, 24111413045,
  24163141003, 24214263526, 24264780340, 24314691156, 24363995668, 24412693554, 24460784472, 24508268064, 24555143952, 24601411739,
  24647071007, 24692121318, 24736562213, 24780393209, 24823613801, 24866223457, 24908221622, 24949607713, 24990381119, 25030541201,
  25070087288, 25109018680, 25147334641, 25185034401, 25222117153, 25258582050, 25294428204, 25329654683, 25364260508, 25398244649,
  25431606023, 25464343489, 25496455842, 25527941809, 25558800040, 25589029102, 25618627465, 25647593493, 25675925417, 25703624686,
  25730692729, 25757131321, 25782942384, 25808127276, 25832687335, 25856623855, 25879938137, 25902631464, 25924705100, 25946160291,
  25966998237, 25987220146, 26006827208, 26025820594, 26044201457, 26061970903, 26079129994, 26095679827, 26111621533, 26126956117,
  26141684537, 26155807843, 26169327038, 26182243133, 26194557263, 26206270344, 26217383245, 26227896845, 26237812061, 26247129733,
  26255850682, 26263975709, 26271505596, 26278441107, 26284783014, 26290532071, 26295688982, 26300254431, 26304229112, 26307613701,
  26310408916, 26312615392, 26314233648, 26315264247, 26315707733, 26315565178, 26314836624, 26313522584, 26311623551, 26309139997,
  26306072373, 26302421108, 26298186611, 26293369269, 26287969413, 26281987387, 26275423513, 26268278092, 26260551401, 26252243696,
  26243355174, 26233886045, 26223836498, 26213206697, 26201996783, 26190206836, 26177836950, 26164887196, 26151357619, 26137248242,
  26122559061, 26107290048, 26091441150, 26075012248, 26058003237, 26040413987, 26022244340, 26003494114, 25984163097, 25964251568,
  25943760205, 25922688616, 25901036468, 25878803311, 25855988665, 25832592109, 25808613102, 25784051071, 25758905972, 25733177165,
  25706863977, 25679965702, 25652481601, 25624410901, 25595752793, 25566506534, 25536671243, 25506246003, 25475229858, 25443621920,
  25411421156, 25378626493, 25345236926, 25311251299, 25276668751, 25241488151, 25205708208, 25169327585, 25132344899, 25094758720,
  25056567690, 25017770278, 24978364902, 24938349926, 24897723660, 24856484490, 24814630612, 24772160163, 24729071219, 24685361994,
  24641030542, 24596074544, 24550491932, 24504280495, 24457437816, 24409961645, 24361849390, 24313098684, 24263706736, 24213670895,
  24162988356, 24111656208, 24059671465, 24007031013, 23953731608, 23899769913, 23845142471, 23789845702, 23733875907, 23677229218,
  23619901766, 23561889378, 23503187719, 23443792282, 23383698375, 23322901108, 23261395387, 23199175890, 23136237059, 23072573077,
  23008177918, 22943045167, 22877168082, 22810539566, 22743152130, 22674997852, 22606068336, 22536354654, 22465847306, 22394536075,
  22322409970, 22249457109, 22175664556, 22101018135, 22025502143, 21949098997, 21871788701, 21793547190, 21714917878, 21635899025,
  21556550470, 21476899459, 21396851570, 21316405001, 21235553664, 21154299983, 21072642099, 20990578131, 20908106180, 20825219938,
  20741921856, 20658209973, 20574082307, 20489536857, 20404567078, 20319166340, 20233341685, 20147100240, 20060421394, 19973298288,
  19885747469, 19797762046, 19709344558, 19620516694, 19531242679, 19441515369, 19351337256, 19260715767, 19169638697, 19078103616,
  18986108056, 18893649539, 18800725545, 18707338629, 18613486241, 18519160628, 18424359134, 18329084347, 18233333578, 18137114748,
  18040414474, 17943213770, 17845520574, 17747332003, 17648738749, 17549566509, 17449895567, 17349722907, 17249045474, 17147860169,
  17046163851, 16943953335, 16841225392, 16737970843, 16634192273, 16529886310, 16425049533, 16319678471, 16213769602, 16107313159,
  16000311711, 15892761574, 15784659017, 15676000229, 15566774884, 15456985536, 15346628218, 15235698869, 15124193377, 15012107563,
  14899437178, 14786177902, 14672318416, 14557861188, 14442801675, 14327135253, 14210857217, 14093962780, 13976534843, 13858641779,
  13740102243, 13620925843, 13501092293, 13380596087, 13259447006, 13137623956, 13015121137, 12892027659, 12768242323, 12643758941,
  12518571230, 12392672745, 12266056923, 12138717079, 12010663502, 11881872022, 11752335508, 11622046636, 11491015952, 11359217767,
  11226644281, 11093306193, 10959176554, 10824304548, 10688643305, 10552164558, 10414859290, 10276718212, 10137731816, 9997911199,
  9857225437, 9715664235, 9573217038, 9429872951, 9285643271, 9140493969, 8994413172, 8847388674, 8699442200, 8550544581,
  8400630416, 8249740233, 8097847539, 7944915197, 7790969044, 7635948896, 7479890151, 7322718389, 7164454783, 7005070512,
  6844544722, 6682861472, 6519996454, 6355924155, 6190625639, 6024077231, 5856254389, 5687133341, 5516681727, 5344895458,
  5171719146, 4997120902, 4821067100, 4643521936, 4464447136, 4283802836, 4101545388, 3917629264, 3732005013, 3544631062,
  3355435407, 3164356092, 2971325909, 2776271132, 2579110835, 2379756317, 2178108691, 1974062006, 1767484691, 1558235183,
  1346150612, 1131040370, 912680503, 690797203, 465055109, 235026593, 0]

private def c171_out : List Nat :=
[0, 176207415, 351817762, 526831047, 701247277, 875066458, 1048288597, 1220913701, 1392941777, 1564372832,
  1735206874, 1905443910, 2075083947, 2244126993, 2412573055, 2580422141, 2747674258, 2914329412, 3080387611, 3245848860,
  3410713166, 3574980534, 3738650970, 3901724478, 4064201063, 4226080728, 4387363477, 4548049311, 4708138232, 4867630241,
  5026525337, 5184823520, 5342524787, 5499629135, 5656136559, 5812047054, 5967360613, 6122077228, 6276196889, 6429719585,
  6582645303, 6734974028, 6886705744, 7037840433, 7188378075, 7338318647, 7487662126, 7636408485, 7784557694, 7932109723,
  8079064537, 8225422100, 8371182373, 8516345313, 8660910875, 8804879010, 8948249666, 9091022788, 9233198316, 9374776188,
  9515756337, 9656138692, 9795923177, 9935109713, 10073698215, 10211688593, 10349080752, 10485874592, 10622070007, 10757666884,
  10892665105, 11027064544, 11160865069, 11294066539, 11426668806, 11558671714, 11690075095, 11820878793, 11951082659, 12080686554,
  12209690350, 12338093930, 12465897186, 12593100017, 12719702331, 12845704044, 12971105079, 13095905367, 13220104846, 13343703461,
  13466701164, 13589097915, 13710893680, 13832088432, 13952682150, 14072674819, 14192066431, 14310856983, 14429046479, 14546634928,
  14663622344, 14780008747, 14895794163, 15010978624, 15125562167, 15239544833, 15352926669, 15465707725, 15577888057, 15689467724,
  15800446789, 15910825321, 16020603391, 16129781074, 16238358449, 16346335599, 16453712609, 16560489568, 16666666569, 16772243708,
  16877221083, 16981598795, 17085376947, 17188555646, 17291135002, 17393115126, 17494496131, 17595278131, 17695461244, 17795045587,
  17894031281, 17992418447, 18090207208, 18187397687, 18283990010, 18379984303, 18475380692, 18570179305, 18664380270, 18757983715,
  18850989769, 18943398560, 19035210217, 19126424869, 19217042644, 19307063670, 19396488074, 19485315983, 19573547523, 19661182818,
  19748221993, 19834665170, 19920512470, 20005764013, 20090419917, 20174480299, 20257945272, 20340814949, 20423089443, 20504768871,
  20585853345, 20666342976, 20746237871, 20825538133, 20904243863, 20982355157, 21059872107, 21136794804, 21213123335, 21288857783,
  21363998225, 21438544734, 21512497378, 21585856219, 21658621314, 21730792716, 21802370471, 21873354619, 21943745194, 22013542226,
  22082745735, 22151355738, 22219372243, 22286795254, 22353624768, 22419860774, 22485503253, 22550552178, 22615007515, 22678869220,
  22742137242, 22804811521, 22866891986, 22928378558, 22989271148, 23049569658, 23109273978, 23168383989, 23226899561, 23284820555,
  23342146817, 23398878182, 23455014475, 23510555506, 23565501074, 23619850963, 23673604944, 23726762775, 23779324198, 23831288941,
  23882656717, 23933427221, 23983600134, 24033175119, 24082151821, 24130529867, 24178308865, 24225488405, 24272068056, 24318047366,
  24363425862, 24408203049, 24452378408, 24495951396, 24538921444, 24581287956, 24623050310, 24664207855, 24704759909, 24744705758,
  24784044657, 24822775825, 24860898444, 24898411657, 24935314567, 24971606231, 25007285662, 25042351821, 25076803618, 25110639903,
  25143859465, 25176461025, 25208443228, 25239804635, 25270543715, 25300658828, 25330148203, 25359013243, 25387255330, 25414875829,
  25441876448, 25468259043, 25494024907, 25519175315, 25543711499, 25567634698, 25590946133, 25613647007, 25635738505, 25657221767,
  25678097942, 25698368161, 25718033535, 25737095159, 25755554081, 25773411306, 25790667874, 25807324860, 25823383212, 25838843833,
  25853707718, 25867975814, 25881649079, 25894728592, 25907215215, 25919109766, 25930413070, 25941125992, 25951249320, 25960783824,
  25969730254, 25978089342, 25985861801, 25993048354, 25999649706, 26005666511, 26011099405, 26015949034, 26020216026, 26023901051,
  26027004697, 26029527438, 26031469790, 26032832250, 26033615843, 26033820569, 26033446896, 26032495273, 26030966127, 26028859866,
  26026176877, 26022917525, 26019082154, 26014671054, 26009684527, 26004122854, 25997986295, 25991275086, 25983989443, 25976129524,
  25967695499, 25958687517, 25949105704, 25938950163, 25928220936, 25916918079, 25905041626, 25892591586, 25879567943, 25865970659,
  25851799669, 25837054885, 25821736153, 25805843333, 25789376260, 25772334743, 25754718565, 25736527482, 25717761736, 25698421967,
  25678507752, 25658018726, 25636954407, 25615314285, 25593097908, 25570304706, 25546934076, 25522985941, 25498459632, 25473354448,
  25447669656, 25421404488, 25394558144, 25367129788, 25339118650, 25310523822, 25281344361, 25251579287, 25221227686, 25190288499,
  25158760629, 25126643047, 25093934573, 25060634321, 25026741136, 24992253705, 24957170669, 24921490624, 24885212118, 24848333772,
  24810854034, 24772771302, 24734083921, 24694790182, 24654888452, 24614376908, 24573253670, 24531516796, 24489164482, 24446194766,
  24402605313, 24358394040, 24313558720, 24268096923, 24222006384, 24175284500, 24127928888, 24079936746, 24031305411, 23982032067,
  23932113794, 23881547594, 23830330345, 23778458794, 23725929597, 23672739291, 23618884288, 23564360884, 23509165207, 23453293383,
  23396741237, 23339504433, 23281578462, 23222958633, 23163640058, 23103617646, 23042886078, 22981439802, 22919273009, 22856379679,
  22792753409, 22728387469, 22663274776, 22597407857, 22530778810, 22463379260, 22395200303, 22326232467, 22256465567, 22185888649,
  22114489870, 22042256342, 21969173944, 21895227034, 21820398103, 21744667241, 21668010495, 21590967679, 21513537062, 21435716904,
  21357567044, 21279114728, 21200265535, 21121017662, 21041365020, 20961310034, 20880850845, 20799985573, 20718712317, 20637024770,
  20554925383, 20472412195, 20389483225, 20306136471, 20222365387, 20138163344, 20053537384, 19968494634, 19883014483, 19797090072,
  19710737948, 19623951220, 19536732427, 19449103259, 19361027939, 19272499324, 19183519906, 19094097112, 19004218737, 18913882352,
  18823085487, 18731825665, 18640100366, 18547912145, 18455258452, 18362131534, 18268528735, 18174452643, 18079900570, 17984880435,
  17889378857, 17793376848, 17696882348, 17599892472, 17502497914, 17404524370, 17306052123, 17207078158, 17107599420, 17007612810,
  16907115187, 16806103367, 16704574119, 16602518266, 16499938391, 16396831123, 16293193041, 16189020675, 16084310501, 15979052754,
  15873250002, 15766898560, 15659994699, 15552534606, 15444507956, 15335917304, 15226758681, 15117028028, 15006721232, 14895834113,
  14784362423, 14672301842, 14559641051, 14446382518, 14332521700, 14218053973, 14102974632, 13987278890, 13871049649, 13754355280,
  13637014440, 13519036735, 13400401880, 13281104370, 13161153985, 13040529631, 12919225508, 12797330726, 12674744085, 12551459398,
  12427470382, 12302770592, 12177353465, 12051212316, 11924357434, 11796764649, 11668426831, 11539336655, 11409504666, 11278905176,
  11147530385, 11015390992, 10882460049, 10748786738, 10614324190, 10479044138, 10342937566, 10205995184, 10068207483, 9929585561,
  9790098494, 9649735987, 9508487485, 9366342094, 9223311110, 9079360503, 8934478401, 8788652598, 8641904819, 8494205896,
  8345490426, 8195798939, 8045104940, 7893371293, 7740623835, 7586802382, 7431942333, 7275969266, 7118904355, 6960718779,
  6801391685, 6640907131, 6479240809, 6316367205, 6152267385, 5986917673, 5820293526, 5652371173, 5483118255, 5312530682,
  5140553066, 4967153517, 4792298411, 4615951942, 4438075838, 4258630234, 4077571482, 3894854053, 3710428497, 3524253241,
  3336256281, 3146375661, 2954544173, 2760688091, 2564726489, 2366570666, 2166121736, 1963273747, 1757895127, 1549844315,
  1338958440, 1125046893, 907885722, 687201117, 462657718, 233827897, 0]

private def c172_m0 : List Nat :=
[0, 174552398, 348513395, 521883017, 694661289, 866848237, 1038443886, 1209448261, 1379861388, 1549683291,
  1718913996, 1887553527, 2055601909, 2223059165, 2389925320, 2556200397, 2721884418, 2886977406, 3051479384, 3215390372,
  3378710391, 3541439461, 3703577602, 3865124832, 4026081168, 4186446627, 4346221225, 4505404977, 4663997896, 4821999995,
  4979411285, 5136231776, 5292461476, 5448100393, 5603148532, 5757605897, 5911472491, 6064748314, 6217433366, 6369527643,
  6521031140, 6671943850, 6822265764, 6971996870, 7121137155, 7269686602, 7417645192, 7565012903, 7711789712, 7857975590,
  8003570508, 8148574431, 8292987323, 8436809144, 8580039850, 8722679393, 8864727721, 9006184780, 9147050509, 9287324844,
  9427007716, 9566099051, 9704598771, 9842506791, 9979823022, 10116547369, 10252679729, 10388219995, 10523168052, 10657523777,
  10791287041, 10924457707, 11057035627, 11189020646, 11320412616, 11451211399, 11581416865, 11711028893, 11840047371, 11968472200,
  12096303287, 12223540547, 12350183904, 12476233287, 12601688634, 12726549890, 12850817006, 12974489940, 13097568657, 13220053127,
  13341943329, 13463239246, 13583940868, 13704048191, 13823561215, 13942479948, 14060804402, 14178534595, 14295670549, 14412212292,
  14528159858, 14643513285, 14758272616, 14872437900, 14986009188, 15098986536, 15211370005, 15323159660, 15434355569, 15544957803,
  15654966438, 15764381552, 15873203228, 15981431551, 16089066609, 16196108494, 16302557300, 16408413124, 16513676067, 16618346230,
  16722423718, 16825908637, 16928801098, 17031101212, 17132809091, 17233924849, 17334448603, 17434380469, 17533720567, 17632469016,
  17730625937, 17828191452, 17925165684, 18021548757, 18117340794, 18212541920, 18307152260, 18401171939, 18494601082, 18587439814,
  18679688259, 18771346542, 18862414787, 18952893118, 19042781656, 19132080524, 19220789843, 19308909732, 19396440310, 19483381694,
  19569733999, 19655497340, 19740671828, 19825257573, 19909254684, 19992663266, 20075483426, 20157715274, 20239358915, 20320414453,
  20400881988, 20480761616, 20560053430, 20638757518, 20716873966, 20794402856, 20871344268, 20947698277, 21023464952, 21098644358,
  21173236554, 21247241594, 21320659528, 21393490399, 21465734246, 21537391099, 21608460985, 21678943924, 21748839929, 21818149007,
  21886871158, 21955006377, 22022554651, 22089515961, 22155890280, 22221677571, 22286877791, 22351490888, 22415516801, 22478955461,
  22541806789, 22604070696, 22665747085, 22726835848, 22787336867, 22847250013, 22906575148, 22965312123, 23023460776, 23081020934,
  23137992411, 23194375010, 23250168520, 23305372717, 23359987364, 23414012209, 23467446987, 23520291416, 23572545201, 23624208030,
  23675279575, 23725759491, 23775647415, 23824942967, 23873645747, 23921755337, 23969271298, 24016193171, 24062520477, 24108252713,
  24153389353, 24197929848, 24241873622, 24285220074, 24327968575, 24370118468, 24411669065, 24452619649, 24492969468, 24532717737,
  24571863634, 24610406298, 24648344827, 24685678277, 24722405656, 24758525925, 24794037990, 24828940701, 24863232847, 24896913147,
  24929980248, 24962432713, 24994269013, 25025487511, 25056086443, 25086067176, 25115431060, 25144179426, 25172313588, 25199835200,
  25226746065, 25253047427, 25278740511, 25303826501, 25328306586, 25352181940, 25375453717, 25398123055, 25420191048, 25441658797,
  25462527386, 25482797881, 25502471331, 25521548740, 25540031068, 25557919309, 25575214495, 25591917531, 25608029276, 25623550681,
  25638482652, 25652826104, 25666582072, 25679751379, 25692334799, 25704333118, 25715747160, 25726577673, 25736825387, 25746491013,
  25755575244, 25764078754, 25772002227, 25779346330, 25786111680, 25792298874, 25797908523, 25802941217, 25807397589, 25811278191,
  25814583460, 25817313879, 25819469909, 25821052537, 25822061731, 25822497925, 25822361534, 25821652951, 25820372551, 25818520687,
  25816097693, 25813103880, 25809539505, 25805404839, 25800700132, 25795425611, 25789581484, 25783167935, 25776185091, 25768633093,
  25760512060, 25751822089, 25742563253, 25732735567, 25722339058, 25711373731, 25699839568, 25687736526, 25675064538, 25661823514,
  25648013338, 25633633830, 25618684824, 25603166130, 25587077532, 25570418787, 25553189626, 25535390264, 25517021311, 25498082321,
  25478572905, 25458492559, 25437840749, 25416617003, 25394820727, 25372451297, 25349508612, 25325991982, 25301900686, 25277233970,
  25251991047, 25226171096, 25199773263, 25172796758, 25145240655, 25117103993, 25088385772, 25059085061, 25029200784, 24998731827,
  24967677143, 24936035536, 24903806102, 24870987670, 24837578911, 24803578453, 24768984876, 24733796713, 24698012572, 24661630887,
  24624650043, 24587068373, 24548884155, 24510095743, 24470701303, 24430698944, 24390086713, 24348862795, 24307025217, 24264571636,
  24221499960, 24177807953, 24133493178, 24088553361, 24042985891, 23996788380, 23949958020, 23902492142, 23854387925, 23805642444,
  23756252698, 23706215561, 23655527779, 23604186005, 23552186775, 23499526502, 23446201481, 23392207841, 23337541710, 23282198916,
  23226175126, 23169465837, 23112066363, 23053971825, 22995177138, 22935676994, 22875465851, 22814537911, 22752887170, 22690507238,
  22627391404, 22563532604, 22498923386, 22433555872, 22367421714, 22300512036, 22232817400, 22164327656, 22095031891, 22024918308,
  21953974071, 21882185116, 21809535870, 21736008899, 21661584385, 21586238487, 21510508225, 21434391893, 21357887760, 21280994086,
  21203770710, 21126244878, 21048322169, 20970000780, 20891274622, 20812146120, 20732613415, 20652674627, 20572327855, 20491566792,
  20410393889, 20328807185, 20246804699, 20164384429, 20081539829, 19998264270, 19914564794, 19830448528, 19745894861, 19660896934,
  19575471294, 19489611050, 19403318741, 19316616056, 19229467220, 19141865089, 19053812155, 18965315845, 18876363954, 18786954052,
  18697083671, 18606750333, 18515951518, 18424689781, 18332962572, 18240762138, 18148085823, 18054936215, 17961310626, 17867216975,
  17772641881, 17677566356, 17581998340, 17485934948, 17389466874, 17292419814, 17194874051, 17096826570, 16998274316, 16899214190,
  16799643051, 16699557714, 16598954950, 16497825581, 16396172190, 16293991406, 16191279808, 16088033926, 15984250236, 15879918972,
  15775042704, 15669617746, 15563640369, 15457106760, 15350006594, 15242342426, 15134110287, 15025306118, 14915925806, 14805965171,
  14695419965, 14584285868, 14472551561, 14360219512, 14247285178, 14133743935, 14019591078, 13904821820, 13789519062, 13673751177,
  13557336821, 13440285600, 13322577229, 13204206203, 13085182302, 12965484432, 12845106792, 12724138494, 12602478337, 12480120134,
  12357057602, 12233284296, 12108793653, 11983578988, 11857650590, 11730984289, 11603572955, 11475409263, 11346503758, 11216830752,
  11086382445, 10955169536, 10823165077, 10690418250, 10556882186, 10422528618, 10287348530, 10151332632, 10014471415, 9876775977,
  9738215394, 9598779371, 9458457353, 9317238446, 9175133946, 9032109823, 8888154205, 8743254886, 8597433591, 8450661152,
  8302872166, 8154107162, 8004339647, 7853532484, 7701711510, 7548816541, 7394882976, 7239836393, 7083697966, 6926438874,
  6768038264, 6608480194, 6447740356, 6285793236, 6122619900, 5958196672, 5792499009, 5625503140, 5457176706, 5287515616,
  5116464484, 4943991419, 4770062797, 4594642812, 4417693192, 4239174071, 4059041803, 3877250858, 3693751786, 3508503014,
  3321432538, 3132478402, 2941573398, 2748643800, 2553608682, 2356379343, 2156856897, 1954935392, 1750483256, 1543358927,
  1333399536, 1120414473, 904179786, 684421665, 460804750, 232901413, 0]

private def c172_out : List Nat :=
[0, 174548395, 348505403, 521871050, 694645361, 866828362, 1038420078, 1209420534, 1379829756, 1549647769,
  1718874598, 1887510268, 2055554803, 2223008227, 2389870564, 2556141838, 2721822071, 2886911286, 3051409505, 3215316750,
  3378633041, 3541358399, 3703492842, 3865036389, 4025989058, 4186350866, 4346121828, 4505301959, 4663891273, 4821889782,
  4979297498, 5136114431, 5292340589, 5447975979, 5603020608, 5757474479, 5911337595, 6064609956, 6217291562, 6369382409,
  6520882493, 6671791806, 6822110339, 6971838081, 7120975018, 7269521134, 7417476409, 7564840822, 7711614349, 7857796962,
  8003388631, 8148389323, 8292799001, 8436617624, 8579845149, 8722481528, 8864526710, 9005980639, 9146843255, 9287114494,
  9426794288, 9565882562, 9704379238, 9842284232, 9979597454, 10116318809, 10252448195, 10387985504, 10522930621, 10657283425,
  10791043785, 10924211564, 11056786615, 11188768782, 11320157918, 11450953885, 11581156553, 11710765800, 11839781515, 11968203599,
  12096031959, 12223266510, 12349907175, 12475953885, 12601406577, 12726265195, 12850529691, 12974200023, 13097276156, 13219758061,
  13341645716, 13462939104, 13583638215, 13703743045, 13823253595, 13942169871, 14060491887, 14178219660, 14295353212, 14411892571,
  14527837771, 14643188850, 14757945852, 14872108824, 14985677819, 15098652893, 15211034106, 15322821523, 15434015212, 15544615244,
  15654621695, 15764034644, 15872854173, 15981080367, 16088713315, 16195753108, 16302199840, 16408053609, 16513314515, 16617982659,
  16722058146, 16825541082, 16928431579, 17030729747, 17132435698, 17233549547, 17334071410, 17434001403, 17533339646, 17632086259,
  17730241362, 17827805077, 17924777528, 18021158837, 18116949129, 18212148528, 18306757159, 18400775147, 18494202617, 18587039694,
  18679286502, 18770943167, 18862009812, 18952486560, 19042373534, 19131670856, 19220378646, 19308497025, 19396026111, 19482966020,
  19569316869, 19655078771, 19740251838, 19824836181, 19908831907, 19992239122, 20075057933, 20157288449, 20238930777, 20319985019,
  20400451276, 20480329644, 20559620215, 20638323078, 20716438318, 20793966019, 20870906259, 20947259113, 21023024651, 21098202937,
  21172794031, 21246797987, 21320214854, 21393044676, 21465287490, 21536943328, 21608012217, 21678494176, 21748389218, 21817697350,
  21886418573, 21954552880, 22022100260, 22089060693, 22155434152, 22221220601, 22286419995, 22351032283, 22415057405, 22478495290,
  22541345860, 22603609026, 22665284691, 22726372747, 22786873076, 22846785549, 22906110028, 22964846363, 23022994393, 23080553944,
  23137524831, 23193906856, 23249699809, 23304903465, 23359517588, 23413541926, 23466976213, 23519820168, 23572073495, 23623735883,
  23674807003, 23725286510, 23775174041, 23824469216, 23873171635, 23921280880, 23968796512, 24015718073, 24062045083, 24107777039,
  24152913415, 24197453661, 24241397202, 24284743437, 24327491737, 24369641444, 24411191872, 24452142302, 24492491983, 24532240130,
  24571385920, 24609928493, 24647866946, 24685200335, 24721927669, 24758047908, 24793559959, 24828462672, 24862754834, 24896435166,
  24929502314, 24961954842, 24993791219, 25025009810, 25055608850, 25085589706, 25114953727, 25143702245, 25171836574, 25199358368,
  25226269430, 25252571003, 25278264312, 25303350541, 25327830880, 25351706502, 25374978561, 25397648195, 25419716497, 25441184569,
  25462053495, 25482324341, 25501998156, 25521075943, 25539558662, 25557447308, 25574742912, 25591446379, 25607558568, 25623080431,
  25638012873, 25652356808, 25666113272, 25679283087, 25691867029, 25703865882, 25715280471, 25726111543, 25736359829, 25746026039,
  25755110866, 25763614984, 25771539077, 25778883812, 25785649806, 25791837656, 25797447973, 25802481346, 25806938409, 25810819713,
  25814125697, 25816856841, 25819013608, 25820596985, 25821606938, 25822043903, 25821908293, 25821200503, 25819920907, 25818069858,
  25815647689, 25812654712, 25809091185, 25804957377, 25800253539, 25794979898, 25789136660, 25782724011, 25775742077, 25768191000,
  25760070898, 25751381868, 25742123984, 25732297259, 25721901721, 25710937376, 25699404204, 25687302163, 25674631186, 25661391183,
  25647582038, 25633203570, 25618255614, 25602737979, 25586650449, 25569992782, 25552764708, 25534966442, 25516598595, 25497660720,
  25478152428, 25458073215, 25437422548, 25416199953, 25394404837, 25372036576, 25349095069, 25325579626, 25301489525, 25276824013,
  25251582303, 25225763573, 25199366970, 25172391703, 25144836847, 25116701440, 25087984482, 25058685043, 25028802046, 24998334377,
  24967280989, 24935640686, 24903412564, 24870595452, 24837188021, 24803188898, 24768596664, 24733409853, 24697627071, 24661246753,
  24624267284, 24586686996, 24548504167, 24509717152, 24470324117, 24430323170, 24389712358, 24348489867, 24306653723, 24264201584,
  24221131357, 24177440806, 24133127494, 24088189147, 24042623155, 23996427128, 23949598259, 23902133879, 23854031167, 23805287198,
  23755898971, 23705863360, 23655177111, 23603836877, 23551839193, 23499180472, 23445857010, 23391864936, 23337200377, 23281859162,
  23225836957, 23169129259, 23111731383, 23053638449, 22994845372, 22935346844, 22875137324, 22814211013, 22752561907, 22690183617,
  22627069430, 22563212283, 22498604724, 22433238875, 22367106388, 22300198387, 22232505434, 22164017379, 22094723309, 22024611427,
  21953668896, 21881881653, 21809234124, 21735708876, 21661286090, 21585941927, 21510213399, 21434098801, 21357596403, 21280704463,
  21203482821, 21125958723, 21048037748, 20969718093, 20890993669, 20811866901, 20732335930, 20652398876, 20572053838, 20491294509,
  20410123340, 20328538371, 20246537619, 20164119083, 20081276218, 19998002393, 19914304652, 19830190120, 19745638187, 19660641994,
  19575218089, 19489359579, 19403069004, 19316368054, 19229220953, 19141620557, 19053569357, 18965074782, 18876124626, 18786716459,
  18696847812, 18606516208, 18515719128, 18424459125, 18332733651, 18240534952, 18147860372, 18054712499, 17961088644, 17866996727,
  17772423367, 17677349576, 17581783294, 17485721637, 17389255297, 17292209971, 17194665942, 17096620196, 16998069676, 16899011285,
  16799441881, 16699358279, 16598757249, 16497629614, 16395977957, 16293798907, 16191089043, 16087844895, 15984062939, 15879733410,
  15774858876, 15669435652, 15563460009, 15456928135, 15349829703, 15242167269, 15133936864, 15025134429, 14915755851, 14805796950,
  14695253479, 14584121116, 14472388543, 14360058228, 14247125628, 14133586119, 14019434996, 13904667473, 13789366450, 13673600299,
  13557187677, 13440138190, 13322431554, 13204062262, 13085040095, 12965343959, 12844968054, 12724001490, 12602343067, 12479986599,
  12356925801, 12233154230, 12108665321, 11983452390, 11857525726, 11730861159, 11603451559, 11475289601, 11346385831, 11216714559,
  11086267986, 10955056811, 10823054086, 10690308993, 10556774663, 10422422829, 10287244475, 10151230311, 10014370828, 9876677124,
  9738118275, 9598683986, 9458363702, 9317146529, 9175043763, 9032021374, 8888067490, 8743169906, 8597350346, 8450579641,
  8302792390, 8154029121, 8004263340, 7853457912, 7701638672, 7548745437, 7394813606, 7239768757, 7083632064, 6926374706,
  6767975830, 6608419494, 6447681390, 6285736005, 6122564403, 5958142909, 5792446980, 5625452845, 5457128145, 5287468790,
  5116419392, 4943948061, 4770021173, 4594602922, 4417655036, 4239137650, 4059007116, 3877217906, 3693720568, 3508473530,
  3321404789, 3132452387, 2941549117, 2748621253, 2553587869, 2356360264, 2156839552, 1954919781, 1750469379, 1543346785,
  1333389128, 1120405800, 904172847, 684416461, 460801281, 232899679, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 586 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 456 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100860069 101641930 1000000 tailC_130_1024 456 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 309096076156 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    309096076156 * 781861 ^ 100 ≤ 7 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 586, (runPrimalTours 586 130 1024 100 (gsInitList180 586)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 586) (b := 130) (epsP := 1024) (s_sub_b := 456) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100860069) (bp := 101641930) (p := 781861) (q := 1000000)
    (D := 1000000000) (A := 309096076156) (B := 7) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 586 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 416) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 586 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 415) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 586 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 414) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 586 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 414) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 586 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 586 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 586 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 586 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 586 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 586 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 586 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 586 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 174548166 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 586 W14_D_FIN W14_EPS_172 (runCone 586 w14OuterCone c172_out) = 174548166 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 174548166 D24 (1816245 * 1816245) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 586 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 586 586 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 586 586 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 586, (gsSchedUQ24_180 586 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 586 w14OuterStages = (runPrimalTours 586 172 W14_EPS_172 20 (runPrimalTours 586 171 W14_EPS_172 3 (runPrimalTours 586 170 W14_EPS_172 7 (runPrimalTours 586 130 W14_EPS_PRE 100 (gsInitList180 586))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 586 w14OuterStages = (runPrimalTours 586 172 44000 20 (runPrimalTours 586 171 44000 3 (runPrimalTours 586 170 44000 7 (runPrimalTours 586 130 1024 100 (gsInitList180 586))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 586, (runPrimalTours 586 170 44000 7 (runPrimalTours 586 130 1024 100 (gsInitList180 586))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 586, (runPrimalTours 586 171 44000 3 (runPrimalTours 586 170 44000 7 (runPrimalTours 586 130 1024 100 (gsInitList180 586)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 586 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 586) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 586) (le_refl 586)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 586) (le_refl 586)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 174548166 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 586 W14_D_FIN W14_EPS_172
            (runCone 586 w14OuterCone (gsSchedUQ24_180 586 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 586 W14_D_FIN W14_EPS_172 (runCone 586 w14OuterCone c172_out) := hmono_n
      _ = 174548166 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((174548166 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1816245 * 1816245 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
