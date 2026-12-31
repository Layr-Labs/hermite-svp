import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 594` Hermite Multiplier (`gamma = 1947739 / 10000 = 194.773900`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x3 -> 171x3 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `176893551` (`gamma_exact = 194.773751 <= 194.773900`).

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
def W14_GAMMA_NUM : Nat := 1947739
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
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
[0, 1497851584, 2990651392, 4478399424, 5961095680, 7438740160, 8911332864, 10378873792, 11841362944, 13298800320,
  14751185920, 16198519744, 17640801792, 19078032064, 20510210560, 21937337280, 23359412224, 24776435392, 26188406784, 27595326400,
  28997194240, 30394010304, 31785774592, 33172487104, 34554147840, 35930756800, 37302313984, 38668819392, 40030273024, 41386674880,
  42738024960, 44084323264, 45425569792, 46761764544, 48092907520, 49418998720, 50740038144, 52056025792, 53366961664, 54672845760,
  55973678080, 57269458624, 58560187392, 59845864384, 61126489600, 62402063040, 63672584704, 64938054592, 66198472704, 67453839040,
  68704153600, 69949416384, 71189627392, 72424786624, 73654894080, 74879949760, 76099953664, 77314905792, 78524806144, 79729654720,
  80929451520, 82124196544, 83313889792, 84498531264, 85678120960, 86852658880, 88022145024, 89186579392, 90345961984, 91500292800,
  92649571840, 93793799104, 94932974592, 96067098304, 97196170240, 98320190400, 99439158784, 100553075392, 101661940224, 102765753280,
  103864514560, 104958224064, 106046881792, 107130487744, 108209041920, 109282544320, 110350994944, 111414393792, 112472740864, 113526036160,
  114574279680, 115617471424, 116655611392, 117688699584, 118716736000, 119739720640, 120757653504, 121770534592, 122778363904, 123781141440,
  124778867200, 125771541184, 126759163392, 127741733824, 128719252480, 129691719360, 130659134464, 131621497792, 132578809344, 133531069120,
  134478277120, 135420433344, 136357537792, 137289590464, 138216591360, 139138540480, 140055437824, 140967283392, 141874077184, 142775819200,
  143672509440, 144564147904, 145450734592, 146332269504, 147208752640, 148080184000, 148946563584, 149807891392, 150664167424, 151515391680,
  152361564160, 153202684864, 154038753792, 154869770944, 155695736320, 156516649920, 157332511744, 158143321792, 158949080064, 159749786560,
  160545441280, 161336044224, 162121595392, 162902094784, 163677542400, 164447938240, 165213282304, 165973574592, 166728815104, 167479003840,
  168224140800, 168964225984, 169699259392, 170429241024, 171154170880, 171874048960, 172588875264, 173298649792, 174003372544, 174703043520,
  175397662720, 176087230144, 176771745792, 177451209664, 178125621760, 178794982080, 179459290624, 180118547392, 180772752384, 181421905600,
  182066007040, 182705056704, 183339054592, 183968000704, 184591895040, 185210737600, 185824528384, 186433267392, 187036954624, 187635590080,
  188229173760, 188817705664, 189401185792, 189979614144, 190552990720, 191121315520, 191684588544, 192242809792, 192795979264, 193344096960,
  193887162880, 194425177024, 194958139392, 195486049984, 196008908800, 196526715840, 197039471104, 197547174592, 198049826304, 198547426240,
  199039974400, 199527470784, 200009915392, 200487308224, 200959649280, 201426938560, 201889176064, 202346361792, 202798495744, 203245577920,
  203687608320, 204124586944, 204556513792, 204983388864, 205405212160, 205821983680, 206233703424, 206640371392, 207041987584, 207438552000,
  207830064640, 208216525504, 208597934592, 208974291904, 209345597440, 209711851200, 210073053184, 210429203392, 210780301824, 211126348480,
  211467343360, 211803286464, 212134177792, 212460017344, 212780805120, 213096541120, 213407225344, 213712857792, 214013438464, 214308967360,
  214599444480, 214884869824, 215165243392, 215440565184, 215710835200, 215976053440, 216236219904, 216491334592, 216741397504, 216986408640,
  217226368000, 217461275584, 217691131392, 217915935424, 218135687680, 218350388160, 218560036864, 218764633792, 218964178944, 219158672320,
  219348113920, 219532503744, 219711841792, 219886128064, 220055362560, 220219545280, 220378676224, 220532755392, 220681782784, 220825758400,
  220964682240, 221098554304, 221227374592, 221351143104, 221469859840, 221583524800, 221692137984, 221795699392, 221894209024, 221987666880,
  222076072960, 222159427264, 222237729792, 222310980544, 222379179520, 222442326720, 222500422144, 222553465792, 222601457664, 222644397760,
  222682286080, 222715122624, 222742907392, 222765640384, 222783321600, 222795951040, 222803528704, 222806054592, 222803528704, 222795951040,
  222783321600, 222765640384, 222742907392, 222715122624, 222682286080, 222644397760, 222601457664, 222553465792, 222500422144, 222442326720,
  222379179520, 222310980544, 222237729792, 222159427264, 222076072960, 221987666880, 221894209024, 221795699392, 221692137984, 221583524800,
  221469859840, 221351143104, 221227374592, 221098554304, 220964682240, 220825758400, 220681782784, 220532755392, 220378676224, 220219545280,
  220055362560, 219886128064, 219711841792, 219532503744, 219348113920, 219158672320, 218964178944, 218764633792, 218560036864, 218350388160,
  218135687680, 217915935424, 217691131392, 217461275584, 217226368000, 216986408640, 216741397504, 216491334592, 216236219904, 215976053440,
  215710835200, 215440565184, 215165243392, 214884869824, 214599444480, 214308967360, 214013438464, 213712857792, 213407225344, 213096541120,
  212780805120, 212460017344, 212134177792, 211803286464, 211467343360, 211126348480, 210780301824, 210429203392, 210073053184, 209711851200,
  209345597440, 208974291904, 208597934592, 208216525504, 207830064640, 207438552000, 207041987584, 206640371392, 206233703424, 205821983680,
  205405212160, 204983388864, 204556513792, 204124586944, 203687608320, 203245577920, 202798495744, 202346361792, 201889176064, 201426938560,
  200959649280, 200487308224, 200009915392, 199527470784, 199039974400, 198547426240, 198049826304, 197547174592, 197039471104, 196526715840,
  196008908800, 195486049984, 194958139392, 194425177024, 193887162880, 193344096960, 192795979264, 192242809792, 191684588544, 191121315520,
  190552990720, 189979614144, 189401185792, 188817705664, 188229173760, 187635590080, 187036954624, 186433267392, 185824528384, 185210737600,
  184591895040, 183968000704, 183339054592, 182705056704, 182066007040, 181421905600, 180772752384, 180118547392, 179459290624, 178794982080,
  178125621760, 177451209664, 176771745792, 176087230144, 175397662720, 174703043520, 174003372544, 173298649792, 172588875264, 171874048960,
  171154170880, 170429241024, 169699259392, 168964225984, 168224140800, 167479003840, 166728815104, 165973574592, 165213282304, 164447938240,
  163677542400, 162902094784, 162121595392, 161336044224, 160545441280, 159749786560, 158949080064, 158143321792, 157332511744, 156516649920,
  155695736320, 154869770944, 154038753792, 153202684864, 152361564160, 151515391680, 150664167424, 149807891392, 148946563584, 148080184000,
  147208752640, 146332269504, 145450734592, 144564147904, 143672509440, 142775819200, 141874077184, 140967283392, 140055437824, 139138540480,
  138216591360, 137289590464, 136357537792, 135420433344, 134478277120, 133531069120, 132578809344, 131621497792, 130659134464, 129691719360,
  128719252480, 127741733824, 126759163392, 125771541184, 124778867200, 123781141440, 122778363904, 121770534592, 120757653504, 119739720640,
  118716736000, 117688699584, 116655611392, 115617471424, 114574279680, 113526036160, 112472740864, 111414393792, 110350994944, 109282544320,
  108209041920, 107130487744, 106046881792, 104958224064, 103864514560, 102765753280, 101661940224, 100553075392, 99439158784, 98320190400,
  97196170240, 96067098304, 94932974592, 93793799104, 92649571840, 91500292800, 90345961984, 89186579392, 88022145024, 86852658880,
  85678120960, 84498531264, 83313889792, 82124196544, 80929451520, 79729654720, 78524806144, 77314905792, 76099953664, 74879949760,
  73654894080, 72424786624, 71189627392, 69949416384, 68704153600, 67453839040, 66198472704, 64938054592, 63672584704, 62402063040,
  61126489600, 59845864384, 58560187392, 57269458624, 55973678080, 54672845760, 53366961664, 52056025792, 50740038144, 49418998720,
  48092907520, 46761764544, 45425569792, 44084323264, 42738024960, 41386674880, 40030273024, 38668819392, 37302313984, 35930756800,
  34554147840, 33172487104, 31785774592, 30394010304, 28997194240, 27595326400, 26188406784, 24776435392, 23359412224, 21937337280,
  20510210560, 19078032064, 17640801792, 16198519744, 14751185920, 13298800320, 11841362944, 10378873792, 8911332864, 7438740160,
  5961095680, 4478399424, 2990651392, 1497851584, 0]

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
[0, 214293774, 427867973, 640722595, 852857638, 1064273101, 1274968984, 1484945285, 1694202004, 1902739141,
  2110556695, 2317654667, 2524033057, 2729691866, 2934631094, 3138850743, 3342350814, 3545131309, 3747192230, 3948533580,
  4149155360, 4349057574, 4548240225, 4746703316, 4944446850, 5141470832, 5337775266, 5533360157, 5728225509, 5922371327,
  6115797617, 6308504384, 6500491634, 6691759372, 6882307606, 7072136341, 7261245585, 7449635344, 7637305625, 7824256436,
  8010487784, 8195999677, 8380792122, 8564865128, 8748218702, 8930852852, 9112767586, 9293962913, 9474438840, 9654195375,
  9833232527, 10011550303, 10189148712, 10366027761, 10542187457, 10717627808, 10892348822, 11066350505, 11239632863, 11412195903,
  11584039631, 11755164052, 11925569171, 12095254992, 12264221519, 12432468755, 12599996703, 12766805364, 12932894740, 13098264830,
  13262915633, 13426847147, 13590059369, 13752552294, 13914325917, 14075380230, 14235715225, 14395330892, 14554227218, 14712404190,
  14869861793, 15026600010, 15182618824, 15337918216, 15492498167, 15646358657, 15799499664, 15951921167, 16103623145, 16254605575,
  16404868434, 16554411701, 16703235352, 16851339366, 16998723720, 17145388392, 17291333361, 17436558606, 17581064106, 17724849841,
  17867915792, 18010261940, 18151888267, 18292794756, 18432981392, 18572448159, 18711195043, 18849222032, 18986529113, 19123116276,
  19258983511, 19394130810, 19528558166, 19662265573, 19795253027, 19927520525, 20059068065, 20189895647, 20320003272, 20449390942,
  20578058661, 20706006436, 20833234273, 20959742181, 21085530170, 21210598251, 21334946438, 21458574746, 21581483190, 21703671789,
  21825140561, 21945889527, 22065918709, 22185228130, 22303817815, 22421687789, 22538838080, 22655268715, 22770979725, 22885971139,
  23000242990, 23113795310, 23226628132, 23338741491, 23450135423, 23560809963, 23670765148, 23780001016, 23888517605, 23996314953,
  24103393100, 24209752085, 24315391947, 24420312726, 24524514463, 24627997197, 24730760968, 24832805815, 24934131778, 25034738896,
  25134627207, 25233796749, 25332247559, 25429979674, 25526993128, 25623287956, 25718864191, 25813721864, 25907861005, 26001281642,
  26093983802, 26185967510, 26277232788, 26367779656, 26457608132, 26546718230, 26635109963, 26722783341, 26809738369, 26895975050,
  26981493382, 27066293361, 27150374978, 27233738220, 27316383068, 27398309501, 27479517490, 27560007002, 27639777999, 27718830435,
  27797164260, 27874779416, 27951675838, 28027853454, 28103312183, 28178051938, 28252072622, 28325374128, 28397956340, 28469819132,
  28540962367, 28611385896, 28681089557, 28750073176, 28818336565, 28885879519, 28952701818, 29018803223, 29084183514, 29148842490,
  29212779966, 29275995773, 29338489759, 29400261787, 29461311741, 29521639516, 29581245021, 29640128180, 29698288931, 29755727225,
  29812443027, 29868436315, 29923707079, 29978255321, 30032081054, 30085184304, 30137565106, 30189223508, 30240159566, 30290373346,
  30339864924, 30388634386, 30436681825, 30484007343, 30530611050, 30576493063, 30621653507, 30666092514, 30709810222, 30752806776,
  30795082327, 30836637030, 30877471046, 30917584541, 30956977685, 30995650653, 31033603622, 31070836774, 31107350298, 31143144397,
  31178219273, 31212575132, 31246212179, 31279130620, 31311330661, 31342812509, 31373576368, 31403622448, 31432950957, 31461562101,
  31489456083, 31516633104, 31543093362, 31568837052, 31593864365, 31618175488, 31641770604, 31664649891, 31686813523, 31708261668,
  31728994488, 31749012139, 31768314771, 31786902530, 31804775556, 31821933979, 31838377922, 31854107498, 31869122811, 31883423957,
  31897011020, 31909884075, 31922043185, 31933488401, 31944219763, 31954237299, 31963541024, 31972130937, 31980007027, 31987169269,
  31993617619, 31999352020, 32004372398, 32008678660, 32012270699, 32015148386, 32017311577, 32018760105, 32019493784, 32019512407,
  32018815745, 32017403547, 32015275537, 32012431415, 32008870855, 32004593505, 31999598986, 31993886889, 31987456776, 31980308180,
  31972440600, 31963853503, 31954546319, 31944518441, 31933769226, 31922297988, 31910104001, 31897186494, 31883544649, 31869177601,
  31854084433, 31838264174, 31821715796, 31804438210, 31786430261, 31767690728, 31748218314, 31728011645, 31707069262, 31685389613,
  31662971047, 31639811804, 31615910001, 31591263622, 31565870497, 31539728282, 31512834423, 31485191042, 31456800307, 31427664266,
  31397784806, 31367163859, 31335803321, 31303705771, 31270872427, 31237305116, 31203005627, 31167975712, 31132217086, 31095731427,
  31058520374, 31020585530, 30981928415, 30942550556, 30902453444, 30861638532, 30820107234, 30777860926, 30734900900, 30691228457,
  30646844859, 30601751331, 30555949058, 30509439136, 30462222674, 30414300742, 30365674369, 30316344545, 30266312221, 30215578307,
  30164143674, 30112009098, 30059175369, 30005643236, 29951413406, 29896486545, 29840863277, 29784544859, 29727533064, 29669828256,
  29611430871, 29552341186, 29492559432, 29432085915, 29370920776, 29309064111, 29246516699, 29183278536, 29119349570, 29054729701,
  28989418781, 28923416612, 28856722946, 28789337617, 28721260274, 28652490513, 28583027878, 28512871998, 28442022306, 28370478180,
  28298239086, 28225304286, 28151673426, 28077345794, 28002320467, 27926596459, 27850172722, 27773048140, 27695221694, 27616692133,
  27537458138, 27457518318, 27376871210, 27295515448, 27213449415, 27130671417, 27047179677, 26962972601, 26878048381, 26792404721,
  26706039655, 26618951028, 26531136416, 26442593612, 26353319965, 26263313115, 26172570148, 26081088337, 25988864754, 25895896332,
  25802179907, 25707712151, 25612489567, 25516508539, 25419765296, 25322255909, 25223976297, 25124922160, 25025089202, 24924472733,
  24823067855, 24720869450, 24617872163, 24514070387, 24409458252, 24304029600, 24197777968, 24090696565, 23982778333, 23874015715,
  23764400738, 23653924974, 23542579494, 23430354817, 23317240855, 23203226840, 23088301273, 22972451738, 22855664827, 22737925990,
  22619219331, 22499527363, 22378830645, 22257107332, 22134332515, 22010476496, 21886144829, 21761345436, 21636064938, 21510284350,
  21384011615, 21257243851, 21130071754, 21002321023, 20874071944, 20745321506, 20616066656, 20486304298, 20356031295, 20225244464,
  20093940579, 19962110466, 19829756712, 19696875948, 19563464758, 19429519674, 19295037176, 19160007503, 19024433227, 18888310666,
  18751636095, 18614405706, 18476609177, 18338249067, 18199321412, 18059822156, 17919747191, 17779092342, 17637853366, 17496025946,
  17353598768, 17210574306, 17066948021, 16922715294, 16777871425, 16632411633, 16486418824, 16339961376, 16192857950, 16045118160,
  15896721725, 15747663146, 15597952210, 15447567829, 15296504210, 15144850469, 14992505414, 14839462864, 14685716543, 14531260013,
  14376086719, 14220189983, 14063580103, 13906232917, 13748141303, 13589297945, 13429713397, 13269361980, 13108235904, 12946345877,
  12783664961, 12620242348, 12456031180, 12291003202, 12125149408, 11958460520, 11790927042, 11622560084, 11453328735, 11283222713,
  11112231478, 10940344149, 10767572038, 10593881130, 10419259570, 10243695169, 10067209669, 9889773920, 9711322539, 9531896074,
  9351468053, 9170001361, 8987521857, 8803969381, 8619379357, 8433677390, 8246884680, 8058972436, 7869919836, 7679710969,
  7488321562, 7295726138, 7101905799, 6906836911, 6710494975, 6512856266, 6313888473, 6113587560, 5911898196, 5708788552,
  5504225069, 5298172014, 5090591192, 4881442824, 4670683354, 4458267357, 4244145494, 4028276319, 3810587968, 3591018642,
  3369501314, 3145962461, 2920321394, 2692489687, 2462368780, 2229853111, 1994811587, 1757103242, 1516565973, 1273010196,
  1026213389, 775903892, 521749926, 263331026, 0]

private def eVec130 : List Nat :=
[0, 7411953, 14805340, 22179991, 29535735, 36872406, 44189834, 51487853, 58766296, 66025001,
  73263802, 80482537, 87681043, 94859162, 102016731, 109153594, 116269592, 123364568, 130438366, 137490833,
  144521814, 151531156, 158518709, 165484320, 172427842, 179349124, 186248020, 193124383, 199978068, 206808930,
  213616826, 220401613, 227163149, 233901296, 240615913, 247306861, 253974005, 260617207, 267236333, 273831249,
  280401821, 286947917, 293469406, 299966159, 306438047, 312884942, 319306716, 325703245, 332074403, 338420067,
  344740114, 351034423, 357302873, 363545345, 369761720, 375951881, 382115711, 388253095, 394363920, 400448070,
  406505436, 412535904, 418539366, 424515712, 430464834, 436386625, 442280979, 448147791, 453986958, 459798377,
  465581945, 471337562, 477065128, 482764545, 488435715, 494078541, 499692927, 505278779, 510836004, 516364508,
  521864201, 527334992, 532776791, 538189509, 543573061, 548927359, 554252318, 559547855, 564813885, 570050328,
  575257102, 580434127, 585581325, 590698618, 595785929, 600843184, 605870307, 610867226, 615833867, 620770161,
  625676038, 630551427, 635396263, 640210477, 644994005, 649746781, 654468743, 659159829, 663819977, 668449127,
  673047220, 677614199, 682150007, 686654587, 691127886, 695569851, 699980428, 704359567, 708707217, 713023330,
  717307857, 721560751, 725781967, 729971461, 734129187, 738255105, 742349172, 746411348, 750441593, 754439870,
  758406141, 762340370, 766242522, 770112563, 773950460, 777756180, 781529694, 785270971, 788979982, 792656700,
  796301097, 799913149, 803492830, 807040117, 810554986, 814037417, 817487388, 820904880, 824289874, 827642353,
  830962299, 834249697, 837504532, 840726790, 843916459, 847073527, 850197982, 853289814, 856349016, 859375577,
  862369492, 865330754, 868259358, 871155299, 874018574, 876849180, 879647116, 882412380, 885144973, 887844896,
  890512151, 893146740, 895748667, 898317936, 900854554, 903358525, 905829857, 908268559, 910674637, 913048103,
  915388966, 917697238, 919972930, 922216055, 924426627, 926604661, 928750171, 930863173, 932943684, 934991721,
  937007304, 938990450, 940941179, 942859512, 944745471, 946599077, 948420352, 950209321, 951966007, 953690435,
  955382631, 957042621, 958670432, 960266092, 961829629, 963361071, 964860449, 966327792, 967763133, 969166505,
  970537942, 971877480, 973185156, 974461009, 975705079, 976917407, 978098034, 979247006, 980364365, 981450160,
  982504436, 983527241, 984518626, 985478641, 986407337, 987304767, 988170985, 989006045, 989810003, 990582916,
  991324841, 992035837, 992715964, 993365282, 993983853, 994571738, 995129001, 995655706, 996151917, 996617700,
  997053122, 997458250, 997833151, 998177894, 998492549, 998777185, 999031875, 999256688, 999451698, 999616976,
  999752598, 999858636, 999935165, 999982261, 1000000000, 999988458, 999947712, 999877840, 999778920, 999651031,
  999494251, 999308660, 999094340, 998851369, 998579829, 998279802, 997951370, 997594615, 997209620, 996796468,
  996355243, 995886028, 995388908, 994863967, 994311292, 993730966, 993123076, 992487708, 991824948, 991134883,
  990417600, 989673185, 988901727, 988103313, 987278031, 986425969, 985547216, 984641860, 983709991, 982751697,
  981767067, 980756192, 979719161, 978656063, 977566989, 976452029, 975311273, 974144811, 972952735, 971735135,
  970492101, 969223725, 967930098, 966611311, 965267455, 963898621, 962504901, 961086387, 959643169, 958175341,
  956682992, 955166215, 953625102, 952059744, 950470234, 948856662, 947219122, 945557704, 943872500, 942163604,
  940431105, 938675097, 936895671, 935092918, 933266931, 931417802, 929545621, 927650481, 925732474, 923791690,
  921828222, 919842160, 917833597, 915802624, 913749331, 911673810, 909576152, 907456528, 905315106, 903152054,
  900967539, 898761725, 896534776, 894286855, 892018124, 889728741, 887418867, 885088659, 882738273, 880367864,
  877977587, 875567594, 873138037, 870689067, 868220832, 865733481, 863227161, 860702018, 858158197, 855595842,
  853015094, 850416095, 847798987, 845163907, 842510995, 839840388, 837152221, 834446630, 831723749, 828983710,
  826226647, 823452689, 820661966, 817854609, 815030743, 812190498, 809333998, 806461369, 803572734, 800668217,
  797747940, 794812025, 791860590, 788893757, 785911643, 782914366, 779902042, 776874788, 773832718, 770775946,
  767704585, 764618747, 761518544, 758404087, 755275484, 752132845, 748976278, 745805889, 742621786, 739424073,
  736212856, 732988238, 729750322, 726499211, 723235006, 719957807, 716667716, 713364830, 710049248, 706721069,
  703380389, 700027303, 696661909, 693284299, 689894568, 686492810, 683079117, 679653581, 676216292, 672767341,
  669306819, 665834813, 662351413, 658856706, 655350778, 651833717, 648305607, 644766535, 641216583, 637655837,
  634084378, 630502290, 626909653, 623306550, 619693061, 616069265, 612435242, 608791071, 605136829, 601472594,
  597798444, 594114453, 590420699, 586717255, 583004197, 579281599, 575549534, 571808074, 568057292, 564297260,
  560528049, 556749729, 552962371, 549166044, 545360817, 541546758, 537723936, 533892418, 530052270, 526203560,
  522346352, 518480713, 514606708, 510724399, 506833853, 502935132, 499036411, 495137690, 491238969, 487340248,
  483441527, 479542806, 475644084, 471745362, 467846640, 463947918, 460049196, 456150474, 452251752, 448353030,
  444454308, 440555586, 436656864, 432758142, 428859420, 424960698, 421061976, 417163254, 413264532, 409365810,
  405467088, 401568366, 397669644, 393770922, 389872200, 385973478, 382074756, 378176034, 374277312, 370378590,
  366479868, 362581146, 358682424, 354783702, 350884980, 346986258, 343087536, 339188814, 335290092, 331391370,
  327492648, 323593926, 319695204, 315796482, 311897760, 307999038, 304100316, 300201594, 296302872, 292404150,
  288505428, 284606706, 280707984, 276809262, 272910540, 269011818, 265113096, 261214374, 257315652, 253416930,
  249518208, 245619486, 241720764, 237822042, 233923320, 230024598, 226125876, 222227154, 218328432, 214429710,
  210530988, 206632266, 202733544, 198834822, 194936100, 191037378, 187138656, 183239934, 179341212, 175442490,
  171543768, 167645046, 163746324, 159847602, 155948880, 152050158, 148151436, 144252714, 140353992, 136455270,
  132556548, 128657826, 124759104, 120860382, 116961660, 113062938, 109164216, 105265494, 101366772, 97468050,
  93569328, 89670606, 85771884, 81873162, 77974440, 74075718, 70176996, 66278274, 62379552, 58480830,
  54582108, 50683386, 46784664, 42885942, 38987220, 35088498, 31189776, 27291054, 23392332, 19493610,
  15594888, 11696166, 7797444, 3898722, 0]

private def u130 : List Nat :=
[0, 214293775, 427867974, 640722596, 852857639, 1064273102, 1274968985, 1484945286, 1694202005, 1902739142,
  2110556696, 2317654669, 2524033059, 2729691868, 2934631096, 3138850745, 3342350816, 3545131311, 3747192232, 3948533582,
  4149155362, 4349057576, 4548240228, 4746703319, 4944446853, 5141470835, 5337775269, 5533360160, 5728225512, 5922371330,
  6115797620, 6308504387, 6500491637, 6691759376, 6882307610, 7072136345, 7261245589, 7449635348, 7637305629, 7824256440,
  8010487788, 8195999681, 8380792126, 8564865132, 8748218706, 8930852857, 9112767591, 9293962918, 9474438845, 9654195380,
  9833232532, 10011550308, 10189148717, 10366027766, 10542187462, 10717627813, 10892348827, 11066350511, 11239632869, 11412195909,
  11584039637, 11755164058, 11925569177, 12095254998, 12264221525, 12432468761, 12599996709, 12766805370, 12932894746, 13098264836,
  13262915640, 13426847154, 13590059376, 13752552301, 13914325924, 14075380237, 14235715232, 14395330899, 14554227225, 14712404197,
  14869861800, 15026600017, 15182618831, 15337918223, 15492498175, 15646358665, 15799499672, 15951921175, 16103623153, 16254605583,
  16404868442, 16554411709, 16703235360, 16851339374, 16998723728, 17145388400, 17291333369, 17436558614, 17581064115, 17724849850,
  17867915801, 18010261949, 18151888276, 18292794765, 18432981401, 18572448168, 18711195052, 18849222041, 18986529122, 19123116285,
  19258983520, 19394130819, 19528558175, 19662265582, 19795253036, 19927520535, 20059068075, 20189895657, 20320003282, 20449390952,
  20578058671, 20706006446, 20833234283, 20959742191, 21085530180, 21210598261, 21334946448, 21458574756, 21581483200, 21703671799,
  21825140571, 21945889537, 22065918719, 22185228141, 22303817826, 22421687800, 22538838091, 22655268726, 22770979736, 22885971150,
  23000243001, 23113795321, 23226628143, 23338741502, 23450135434, 23560809974, 23670765159, 23780001027, 23888517616, 23996314964,
  24103393111, 24209752096, 24315391958, 24420312737, 24524514474, 24627997209, 24730760980, 24832805827, 24934131790, 25034738908,
  25134627219, 25233796761, 25332247571, 25429979686, 25526993140, 25623287968, 25718864203, 25813721876, 25907861017, 26001281654,
  26093983814, 26185967522, 26277232800, 26367779668, 26457608144, 26546718242, 26635109975, 26722783353, 26809738381, 26895975062,
  26981493394, 27066293373, 27150374990, 27233738232, 27316383081, 27398309514, 27479517503, 27560007015, 27639778012, 27718830448,
  27797164273, 27874779429, 27951675851, 28027853467, 28103312196, 28178051951, 28252072635, 28325374141, 28397956353, 28469819145,
  28540962380, 28611385909, 28681089570, 28750073189, 28818336578, 28885879532, 28952701831, 29018803236, 29084183527, 29148842503,
  29212779979, 29275995786, 29338489772, 29400261800, 29461311754, 29521639529, 29581245034, 29640128193, 29698288944, 29755727238,
  29812443040, 29868436328, 29923707092, 29978255334, 30032081067, 30085184317, 30137565119, 30189223521, 30240159579, 30290373359,
  30339864937, 30388634399, 30436681838, 30484007356, 30530611063, 30576493076, 30621653520, 30666092527, 30709810235, 30752806789,
  30795082340, 30836637043, 30877471059, 30917584554, 30956977698, 30995650666, 31033603635, 31070836787, 31107350311, 31143144410,
  31178219286, 31212575145, 31246212192, 31279130633, 31311330674, 31342812522, 31373576381, 31403622461, 31432950970, 31461562114,
  31489456096, 31516633117, 31543093375, 31568837065, 31593864378, 31618175501, 31641770617, 31664649904, 31686813536, 31708261681,
  31728994501, 31749012152, 31768314784, 31786902543, 31804775569, 31821933992, 31838377935, 31854107511, 31869122824, 31883423970,
  31897011033, 31909884088, 31922043198, 31933488414, 31944219776, 31954237312, 31963541037, 31972130950, 31980007040, 31987169282,
  31993617632, 31999352033, 32004372411, 32008678673, 32012270712, 32015148399, 32017311590, 32018760118, 32019493797, 32019512420,
  32018815758, 32017403560, 32015275550, 32012431428, 32008870868, 32004593518, 31999598999, 31993886902, 31987456789, 31980308193,
  31972440613, 31963853516, 31954546332, 31944518454, 31933769239, 31922298001, 31910104014, 31897186507, 31883544662, 31869177614,
  31854084446, 31838264187, 31821715809, 31804438223, 31786430274, 31767690741, 31748218327, 31728011658, 31707069275, 31685389626,
  31662971059, 31639811816, 31615910013, 31591263634, 31565870509, 31539728294, 31512834435, 31485191054, 31456800319, 31427664278,
  31397784818, 31367163871, 31335803333, 31303705783, 31270872439, 31237305128, 31203005639, 31167975724, 31132217098, 31095731439,
  31058520386, 31020585542, 30981928427, 30942550568, 30902453456, 30861638544, 30820107246, 30777860938, 30734900912, 30691228469,
  30646844871, 30601751343, 30555949070, 30509439147, 30462222685, 30414300753, 30365674380, 30316344556, 30266312232, 30215578318,
  30164143685, 30112009109, 30059175380, 30005643247, 29951413417, 29896486556, 29840863288, 29784544870, 29727533075, 29669828267,
  29611430882, 29552341197, 29492559443, 29432085926, 29370920787, 29309064122, 29246516710, 29183278547, 29119349581, 29054729712,
  28989418791, 28923416622, 28856722956, 28789337627, 28721260284, 28652490523, 28583027888, 28512872008, 28442022316, 28370478190,
  28298239096, 28225304296, 28151673436, 28077345804, 28002320477, 27926596469, 27850172732, 27773048150, 27695221704, 27616692143,
  27537458148, 27457518328, 27376871220, 27295515458, 27213449424, 27130671426, 27047179686, 26962972610, 26878048390, 26792404730,
  26706039664, 26618951037, 26531136425, 26442593621, 26353319974, 26263313124, 26172570157, 26081088346, 25988864763, 25895896341,
  25802179916, 25707712160, 25612489576, 25516508548, 25419765305, 25322255918, 25223976305, 25124922168, 25025089210, 24924472741,
  24823067863, 24720869458, 24617872171, 24514070395, 24409458260, 24304029608, 24197777976, 24090696573, 23982778341, 23874015723,
  23764400746, 23653924982, 23542579502, 23430354825, 23317240863, 23203226848, 23088301280, 22972451745, 22855664834, 22737925997,
  22619219338, 22499527370, 22378830652, 22257107339, 22134332522, 22010476503, 21886144836, 21761345443, 21636064945, 21510284357,
  21384011622, 21257243858, 21130071761, 21002321030, 20874071951, 20745321513, 20616066662, 20486304304, 20356031301, 20225244470,
  20093940585, 19962110472, 19829756718, 19696875954, 19563464764, 19429519680, 19295037182, 19160007509, 19024433233, 18888310672,
  18751636101, 18614405712, 18476609183, 18338249073, 18199321418, 18059822162, 17919747196, 17779092347, 17637853371, 17496025951,
  17353598773, 17210574311, 17066948026, 16922715299, 16777871430, 16632411638, 16486418829, 16339961381, 16192857955, 16045118165,
  15896721730, 15747663151, 15597952215, 15447567834, 15296504215, 15144850474, 14992505418, 14839462868, 14685716547, 14531260017,
  14376086723, 14220189987, 14063580107, 13906232921, 13748141307, 13589297949, 13429713401, 13269361984, 13108235908, 12946345881,
  12783664965, 12620242352, 12456031184, 12291003206, 12125149412, 11958460523, 11790927045, 11622560087, 11453328738, 11283222716,
  11112231481, 10940344152, 10767572041, 10593881133, 10419259573, 10243695172, 10067209672, 9889773923, 9711322542, 9531896077,
  9351468056, 9170001364, 8987521860, 8803969384, 8619379360, 8433677392, 8246884682, 8058972438, 7869919838, 7679710971,
  7488321564, 7295726140, 7101905801, 6906836913, 6710494977, 6512856268, 6313888475, 6113587562, 5911898198, 5708788554,
  5504225071, 5298172016, 5090591194, 4881442826, 4670683356, 4458267358, 4244145495, 4028276320, 3810587969, 3591018643,
  3369501315, 3145962462, 2920321395, 2692489688, 2462368781, 2229853112, 1994811588, 1757103243, 1516565974, 1273010197,
  1026213390, 775903893, 521749927, 263331027, 0]

private def c169_out : List Nat :=
[0, 192743210, 384850267, 576320891, 767154801, 957351719, 1146911368, 1335833472, 1524117757, 1711763950,
  1898771779, 2085140975, 2270871269, 2455962393, 2640414082, 2824226071, 3007398098, 3189929900, 3371821217, 3553071790,
  3733681362, 3913649675, 4092976475, 4271661507, 4449704519, 4627105260, 4803863478, 4979978925, 5155451353, 5330280515,
  5504466164, 5678008056, 5850905948, 6023159596, 6194768758, 6365733194, 6536052663, 6705726926, 6874755745, 7043138881,
  7210876098, 7377967159, 7544411828, 7710209870, 7875361050, 8039865134, 8203721887, 8366931076, 8529492467, 8691405827,
  8852670923, 9013287522, 9173255391, 9332574297, 9491244006, 9649264284, 9806634898, 9963355613, 10119426195, 10274846408,
  10429616016, 10583734782, 10737202469, 10890018838, 11042183649, 11193696661, 11344557631, 11494766316, 11644322471, 11793225848,
  11941476199, 12089073272, 12236016815, 12382306572, 12527942285, 12672923693, 12817250533, 12960922539, 13103939440, 13246300964,
  13388006833, 13529056766, 13669450477, 13809187676, 13948268068, 14086691353, 14224457224, 14361565369, 14498015468, 14633807195,
  14768940216, 14903414209, 15037228869, 15170383905, 15302879041, 15434714012, 15565888565, 15696402459, 15826255466, 15955447368,
  16083977960, 16211847047, 16339054445, 16465599981, 16591483494, 16716704831, 16841263851, 16965160422, 17088394422, 17210965740,
  17332874272, 17454119925, 17574702615, 17694622266, 17813878811, 17932472194, 18050402366, 18167669286, 18284272922, 18400213249,
  18515490250, 18630103915, 18744054242, 18857341235, 18969964905, 19081925271, 19193222359, 19303856199, 19413826829, 19523134293,
  19631778640, 19739759927, 19847078215, 19953733571, 20059726067, 20165055780, 20269722795, 20373727199, 20477069084, 20579748546,
  20681765685, 20783120607, 20883813420, 20983844237, 21083213174, 21181920352, 21279965893, 21377349925, 21474072577, 21570133981,
  21665534273, 21760273590, 21854352073, 21947769863, 22040527106, 22132623948, 22224060536, 22314837021, 22404953553, 22494410285,
  22583207371, 22671344965, 22758823222, 22845642298, 22931802349, 23017303532, 23102146003, 23186329919, 23269855436, 23352722710,
  23434931900, 23516483168, 23597376677, 23677612588, 23757191059, 23836112247, 23914376307, 23991983392, 24068933652, 24145227237,
  24220864295, 24295844970, 24370169403, 24443837732, 24516850090, 24589206607, 24660907409, 24731952618, 24802342351, 24872076720,
  24941155834, 25009579795, 25077348701, 25144462644, 25210921711, 25276725984, 25341875541, 25406370451, 25470210778, 25533396578,
  25595927900, 25657804786, 25719027270, 25779595378, 25839509128, 25898768529, 25957373581, 26015324276, 26072620596, 26129262513,
  26185249989, 26240582978, 26295261420, 26349285245, 26402654373, 26455368710, 26507428150, 26558832575, 26609581855, 26659675844,
  26709114384, 26757897302, 26806024410, 26853495504, 26900310365, 26946468757, 26991970427, 27036815104, 27081002498, 27124532301,
  27167404184, 27209617800, 27251172778, 27292068727, 27332305231, 27371881850, 27410798120, 27449053549, 27486647619, 27523579782,
  27559849461, 27595456046, 27630398895, 27664677331, 27698290639, 27731238066, 27763518816, 27795132050, 27826076882, 27856352375,
  27885957539, 27914891325, 27943152620, 27970740243, 27997652936, 28023889356, 28049448065, 28074327515, 28098526025, 28122045320,
  28144887468, 28167054686, 28188548619, 28209370892, 28229523084, 28249006780, 28267823543, 28285974917, 28303462425, 28320287544,
  28336451756, 28351956524, 28366803289, 28380993473, 28394528450, 28407409547, 28419638124, 28431215577, 28442143170, 28452422119,
  28462053732, 28471039268, 28479379993, 28487077294, 28494132339, 28500546246, 28506320140, 28511455186, 28515952468, 28519813049,
  28523037972, 28525628260, 28527584913, 28528908941, 28529601333, 28529663027, 28529094938, 28527897993, 28526073096, 28523621193,
  28520543146, 28516839699, 28512511638, 28507559727, 28501985264, 28495788506, 28488970185, 28481531009, 28473471666, 28464792820,
  28455495113, 28445579165, 28435045572, 28423894872, 28412127617, 28399744333, 28386745526, 28373131676, 28358903240, 28344060614,
  28328604208, 28312534407, 28295851572, 28278556039, 28260648080, 28242127983, 28222996009, 28203252393, 28182897346, 28161931052,
  28140353668, 28118165326, 28095366090, 28071956037, 28047935218, 28023303655, 27998061344, 27972208251, 27945744833, 27918671950,
  27890989382, 27862696969, 27833794431, 27804281456, 27774157794, 27743423071, 27712076880, 27680119343, 27647549985, 27614368295,
  27580573729, 27546165708, 27511143617, 27475506805, 27439254687, 27402386537, 27364901592, 27326799050, 27288078175, 27248738085,
  27208777857, 27168196635, 27126993411, 27085167472, 27042717833, 26999643347, 26955942820, 26911615012, 26866658632, 26821072464,
  26774855114, 26728005138, 26680521036, 26632401254, 26583644312, 26534248540, 26484212205, 26433533514, 26382210812, 26330242282,
  26277625731, 26224359217, 26170440655, 26115867750, 26060638376, 26004750063, 25948200564, 25890987205, 25833107454, 25774558623,
  25715337916, 25655442460, 25594869255, 25533615168, 25471676971, 25409051317, 25345734733, 25281723625, 25217014230, 25151602783,
  25085485212, 25018657282, 24951114583, 24882852520, 24813866299, 24744150918, 24673701146, 24602511513, 24530576291, 24457889538,
  24384444921, 24310235779, 24235255092, 24159495446, 24082948991, 24005607400, 23927461808, 23848502778, 23768720148, 23688102980,
  23606639437, 23524316624, 23441120396, 23357035073, 23272043082, 23186124425, 23099255011, 23011996056, 22924407399, 22836516286,
  22748228295, 22659541624, 22570450185, 22480956402, 22391058416, 22300754346, 22210042293, 22118915949, 22027377765, 21935425780,
  21843058012, 21750272460, 21657062579, 21563421739, 21469356982, 21374875435, 21279956487, 21184593279, 21088802358, 20992576833,
  20895919243, 20798851277, 20701337160, 20603369748, 20504951533, 20406089942, 20306772770, 20206997587, 20106761925, 20006063306,
  19904899210, 19803272192, 19701179702, 19598613987, 19495572391, 19392057502, 19288066631, 19183607699, 19078667323, 18973226517,
  18867293219, 18760864546, 18654031190, 18546618848, 18438707804, 18330295042, 18221377507, 18111952100, 18002015680, 17891565062,
  17780597017, 17669102366, 17557083694, 17444537629, 17331460750, 17217849586, 17103700615, 16989004070, 16873762521, 16757972282,
  16641629623, 16524730733, 16407265286, 16289235836, 16170638416, 16051468965, 15931723371, 15811397455, 15690486968, 15568987590,
  15446888002, 15324190672, 15200891057, 15076984533, 14952466395, 14827331856, 14701663817, 14575530651, 14448751013, 14321334511,
  14193260859, 14064524551, 13935135368, 13805072216, 13674329295, 13542995715, 13410970277, 13278246793, 13144818980, 13010680393,
  12875824469, 12740244523, 12603950844, 12466919262, 12329142646, 12190613672, 12051342886, 11911304599, 11770491011, 11628912821,
  11486543080, 11343430972, 11199529627, 11054810778, 10909265408, 10762884228, 10615657730, 10467597011, 10318671147, 10168869843,
  10018182544, 9866598356, 9714128574, 9560739170, 9406418271, 9251153671, 9094967095, 8937829374, 8779675107, 8620544822,
  8460412026, 8299239582, 8137053327, 7973793077, 7809494231, 7644082367, 7477578659, 7309954286, 7141188394, 6971265042,
  6800159922, 6627847521, 6454308903, 6279520393, 6103457449, 5926096299, 5747404583, 5567378212, 5385961798, 5203123452,
  5018829548, 4833044282, 4645729380, 4456844978, 4266347428, 4074191202, 3880326849, 3684712796, 3487277039, 3287957622,
  3086687337, 2883392458, 2677992059, 2470397439, 2260509711, 2048222924, 1833405507, 1615915897, 1395591224, 1172240880,
  945640911, 715517509, 481535313, 243266695, 0]

private def c170_out : List Nat :=
[0, 182767068, 364922937, 546467543, 727400823, 907722715, 1087433159, 1266532095, 1445019464, 1622895210,
  1800159276, 1976811606, 2152852146, 2328280843, 2503097644, 2677302498, 2850895353, 3023876160, 3196244869, 3368001432,
  3539145800, 3709677927, 3879597766, 4048905270, 4217600395, 4385683095, 4553153325, 4720011042, 4886256201, 5051888759,
  5216908672, 5381315898, 5545110393, 5708292115, 5870861021, 6032817068, 6194160213, 6354890414, 6515007627, 6674511808,
  6833402914, 6991680901, 7149345724, 7306397339, 7462835699, 7618660759, 7773872471, 7928470788, 8082455661, 8235827040,
  8388584875, 8540729114, 8692259704, 8843176591, 8993479719, 9143169031, 9292244468, 9440705971, 9588553477, 9735786922,
  9882406240, 10028411363, 10173802220, 10318578739, 10462740845, 10606288459, 10749221502, 10891539890, 11033243536, 11174332350,
  11314806240, 11454665108, 11593908855, 11732537375, 11870550561, 12007948299, 12144730472, 12280896957, 12416447627, 12551382350,
  12685700986, 12819403391, 12952489414, 13084958897, 13216811674, 13348047573, 13478666412, 13608668001, 13738052160, 13866818718,
  13994967517, 14122498411, 14249411265, 14375705951, 14501382350, 14626440354, 14750879862, 14874700782, 14997903030, 15120486531,
  15242451216, 15363797027, 15484523911, 15604631824, 15724120728, 15842990593, 15961241397, 16078873123, 16195885762, 16312279311,
  16428053773, 16543209158, 16657745482, 16771662768, 16884961045, 16997640348, 17109700716, 17221142194, 17331964833, 17442168688,
  17551753820, 17660720293, 17769068177, 17876797546, 17983908478, 18090401056, 18196275366, 18301531499, 18406169549, 18510189615,
  18613591798, 18716376204, 18818542941, 18920092119, 19021023856, 19121338268, 19221035475, 19320115600, 19418578767, 19516425104,
  19613654739, 19710267804, 19806264432, 19901644758, 19996408918, 20090557050, 20184089293, 20277005787, 20369306674, 20460992095,
  20552062194, 20642517114, 20732356999, 20821581993, 20910192241, 20998187887, 21085569075, 21172335949, 21258488653, 21344027330,
  21428952123, 21513263173, 21596960621, 21680044606, 21762515266, 21844372738, 21925617158, 22006248658, 22086267374, 22165673443,
  22244467001, 22322648181, 22400217113, 22477173924, 22553518737, 22629251672, 22704372846, 22778882375, 22852780370, 22926066938,
  22998742182, 23070806201, 23142259087, 23213100929, 23283331811, 23352951811, 23421961002, 23490359451, 23558147220, 23625324365,
  23691890934, 23757846971, 23823192513, 23887927591, 23952052230, 24015566448, 24078470254, 24140763651, 24202446632, 24263519184,
  24323981284, 24383832900, 24443073992, 24501704510, 24559724395, 24617133578, 24673931980, 24730119511, 24785696072, 24840661552,
  24895015828, 24948758767, 25001890222, 25054410035, 25106318034, 25157614033, 25208297836, 25258369229, 25307827986, 25356673864,
  25404906607, 25452525941, 25499531578, 25545923210, 25591700513, 25636863145, 25681410744, 25725342930, 25768659302, 25811359439,
  25853442898, 25894909213, 25935757895, 25975988430, 26015600280, 26054592878, 26092965631, 26130717917, 26167849083, 26204358445,
  26240245285, 26275508850, 26310148350, 26344162956, 26377551797, 26410313958, 26442448478, 26473954345, 26504830493, 26535075798,
  26564689074, 26593669064, 26622014437, 26649723778, 26676795575, 26703228209, 26729019928, 26754172222, 26778686560, 26802564756,
  26825808772, 26848420004, 26870399830, 26891749582, 26912470601, 26932564207, 26952031702, 26970874369, 26989093446, 27006690179,
  27023665795, 27040021502, 27055758488, 27070877897, 27085380827, 27099268411, 27112541816, 27125202083, 27137250204, 27148687265,
  27159514304, 27169732367, 27179342623, 27188346023, 27196743470, 27204535876, 27211724193, 27218309294, 27224292033, 27229673245,
  27234453745, 27238634329, 27242215802, 27245198950, 27247584510, 27249373197, 27250565738, 27251162840, 27251165253, 27250573642,
  27249388558, 27247610595, 27245240327, 27242278857, 27238726257, 27234583071, 27229849821, 27224527010, 27218615118, 27212114604,
  27205025905, 27197349438, 27189085563, 27180234653, 27170797058, 27160773108, 27150163108, 27138967342, 27127186035, 27114819426,
  27101867729, 27088331137, 27074209819, 27059503881, 27044213445, 27028338607, 27011879441, 26994835995, 26977208292, 26958996330,
  26940200082, 26920819454, 26900854368, 26880304719, 26859170375, 26837451178, 26815146943, 26792257973, 26768784971, 26744727570,
  26720085461, 26694858218, 26669045385, 26642646567, 26615661245, 26588088872, 26559929426, 26531182290, 26501846816, 26471922321,
  26441408089, 26410303369, 26378607376, 26346319389, 26313438551, 26279963966, 26245894701, 26211229890, 26175968522, 26140109546,
  26103651979, 26066594686, 26028936829, 25990677297, 25951814821, 25912348085, 25872275728, 25831596339, 25790308582, 25748410947,
  25705901872, 25662779741, 25619042885, 25574689711, 25529718434, 25484127211, 25437914137, 25391077447, 25343615215, 25295525140,
  25246805175, 25197453127, 25147466599, 25096843360, 25045580837, 24993676681, 24941128120, 24887932522, 24834087100, 24779588962,
  24724435140, 24668622538, 24612147930, 24555007997, 24497199301, 24438718279, 24379561249, 24319724361, 24259203763, 24197995300,
  24136094654, 24073497335, 24010198668, 23946193780, 23881477594, 23816044805, 23749889871, 23683006992, 23615390158, 23547032970,
  23477928703, 23408070276, 23337450215, 23266060616, 23193893098, 23120938748, 23047188082, 22972630899, 22897256224, 22821052189,
  22744005875, 22666103120, 22587328237, 22507663656, 22427089398, 22345581412, 22263685625, 22181400297, 22098785267, 22015867781,
  21932553418, 21848840375, 21764722563, 21680202407, 21595278048, 21509947606, 21424209180, 21338056463, 21251491906, 21164513548,
  21077119408, 20989307484, 20901071230, 20812404017, 20723312887, 20633804967, 20543859646, 20453470065, 20362652771, 20271400873,
  20179716910, 20087622572, 19995082082, 19902088297, 19808643709, 19714755745, 19620412200, 19525610644, 19430348609, 19334623617,
  19238433148, 19141779757, 19044660894, 18947068806, 18849000837, 18750459575, 18651442332, 18551957027, 18451990279, 18351523100,
  18250563430, 18149108384, 18047248656, 17944809942, 17841872525, 17738433390, 17634489482, 17530037702, 17425074909, 17319597918,
  17213603500, 17107082477, 17000037432, 16892464994, 16784361742, 16675724206, 16566548862, 16456825945, 16346558023, 16235741411,
  16124372380, 16012447117, 15899955297, 15786899475, 15673275682, 15559079859, 15444307893, 15328955604, 15213018744, 15096492993,
  14979367032, 14861643329, 14743317341, 14624384444, 14504839933, 14384679021, 14263984610, 14142825071, 14021019061, 13898576186,
  13775476161, 13651713481, 13527297926, 13402208402, 13276439109, 13150079157, 13023027346, 12895277489, 12766823303, 12637658343,
  12507776046, 12377169727, 12245849675, 12113791720, 11980988732, 11847433386, 11713136227, 11578071567, 11442231606, 11305627043,
  11168230930, 11030092449, 10891164731, 10751419509, 10610847767, 10469440215, 10327187344, 10184100252, 10040148015, 9895320338,
  9749606666, 9602996105, 9455499951, 9307084174, 9157736902, 9007445929, 8856232980, 8704068887, 8550888247, 8396731590,
  8241572421, 8085373604, 7928160976, 7769874353, 7610549134, 7450110897, 7288580816, 7125930070, 6962137806, 6797188082,
  6631056590, 6463717816, 6295152826, 6125337944, 5954248627, 5781861104, 5608143016, 5433090272, 5256647486, 5078782767,
  4899462491, 4718650852, 4536309578, 4352398804, 4166874882, 3979692283, 3790801557, 3600161131, 3407699001, 3213353211,
  3017056553, 2818735301, 2618308529, 2415687536, 2210773436, 2003460277, 1793616487, 1581100505, 1365749460, 1147372743,
  925746402, 700596627, 471588058, 238293067, 0]

private def c171_out : List Nat :=
[0, 179145909, 357692716, 535640413, 712988993, 889738451, 1065888781, 1241439979, 1416392040, 1590744961,
  1764498738, 1937653369, 2110208851, 2282165181, 2453522358, 2624280380, 2794439246, 2963998955, 3132959506, 3301320899,
  3469083132, 3636246205, 3802810117, 3968774868, 4134140457, 4298906883, 4463074146, 4626642244, 4789611176, 4951980940,
  5113751534, 5274922956, 5435495202, 5595468270, 5754842155, 5913616853, 6071792358, 6229368664, 6386345765, 6542723653,
  6698502319, 6853681754, 7008261947, 7162242886, 7315624558, 7468406948, 7620590041, 7772173820, 7923158266, 8073543359,
  8223329076, 8372515394, 8521102288, 8669089729, 8816477688, 8963266133, 9109455030, 9255044343, 9400034032, 9544424056,
  9688214370, 9831404928, 9973995679, 10115986569, 10257377543, 10398168540, 10538359496, 10677950344, 10816941014, 10955331429,
  11093121510, 11230311173, 11366900330, 11502888887, 11638276744, 11773063798, 11907249938, 12040835049, 12173819008, 12306201687,
  12437982949, 12569162650, 12699740639, 12829716756, 12959090830, 13087862702, 13216032220, 13343599242, 13470563637, 13596925286,
  13722684078, 13847839910, 13972392688, 14096342325, 14219688742, 14342431868, 14464571639, 14586107999, 14707040899, 14827370296,
  14947096155, 15066218448, 15184737152, 15302652252, 15419963738, 15536671607, 15652775862, 15768276511, 15883173567, 15997467051,
  16111156987, 16224243407, 16336726348, 16448605851, 16559881962, 16670554732, 16780624216, 16890090475, 16998953572, 17107213575,
  17214870556, 17321924590, 17428375758, 17534224142, 17639469829, 17744112909, 17848153476, 17951591626, 18054427458, 18156661075,
  18258292582, 18359322085, 18459749697, 18559575530, 18658799699, 18757422319, 18855443509, 18952863390, 19049682082, 19145899710,
  19241516398, 19336532272, 19430947458, 19524762085, 19617976282, 19710590179, 19802603906, 19894017593, 19984831372, 20075045373,
  20164659728, 20253674568, 20342090024, 20429906227, 20517123306, 20603741391, 20689760611, 20775181093, 20860002965, 20944226352,
  21027851378, 21110878166, 21193306837, 21275137511, 21356370305, 21437005335, 21517042718, 21596482573, 21675325017, 21753570163,
  21831218122, 21908269001, 21984722904, 22060579931, 22135840177, 22210503738, 22284570704, 22358041162, 22430915193, 22503192874,
  22574874276, 22645959465, 22716448504, 22786341448, 22855638347, 22924339246, 22992444184, 23059953193, 23126866299, 23193183522,
  23258904875, 23324030366, 23388559996, 23452493758, 23515831639, 23578573616, 23640719658, 23702269727, 23763223776, 23823581749,
  23883343580, 23942509195, 24001078509, 24059051429, 24116427850, 24173207657, 24229390725, 24284976919, 24339966090, 24394358079,
  24448152715, 24501349813, 24553949176, 24605950593, 24657353841, 24708158682, 24758364864, 24807972119, 24856980164, 24905388701,
  24953197415, 25000405974, 25047014028, 25093021209, 25138427131, 25183231388, 25227433554, 25271033183, 25314029808, 25356422937,
  25398212057, 25439396630, 25479976092, 25519949854, 25559317298, 25598077777, 25636230615, 25673775105, 25710710506, 25747036042,
  25782750900, 25817854229, 25852345136, 25886222685, 25919485893, 25952133728, 25984165104, 26015578877, 26046373842, 26076548724,
  26106102174, 26135032759, 26163338952, 26191019119, 26218071495, 26244497494, 26270298511, 26295475923, 26320031448, 26343966955,
  26367283748, 26389983115, 26412066299, 26433534550, 26454389101, 26474631166, 26494261941, 26513282577, 26531694235, 26549498056,
  26566695163, 26583286661, 26599273610, 26614657025, 26629437956, 26643617490, 26657196585, 26670176155, 26682557205, 26694340693,
  26705527587, 26716118976, 26726115733, 26735518685, 26744328668, 26752546557, 26760173150, 26767209227, 26773655548, 26779512855,
  26784781870, 26789463326, 26793557938, 26797066369, 26799989265, 26802327282, 26804081057, 26805251269, 26805838516, 26805843280,
  26805266088, 26804107445, 26802368386, 26800048919, 26797149522, 26793670652, 26789612746, 26784976220, 26779761469, 26773968868,
  26767598770, 26760651473, 26753127288, 26745026504, 26736349389, 26727096189, 26717267128, 26706862371, 26695882098, 26684326465,
  26672195607, 26659489635, 26646208598, 26632352562, 26617921567, 26602915631, 26587334747, 26571178883, 26554447983, 26537141966,
  26519260686, 26500804011, 26481771783, 26462163820, 26441979911, 26421219820, 26399883797, 26377972489, 26355485480, 26332422413,
  26308782813, 26284566177, 26259772061, 26234399901, 26208449102, 26181919594, 26154810715, 26127121771, 26098852035, 26070000747,
  26040567114, 26010550306, 25979949560, 25948763976, 25916992617, 25884634509, 25851688745, 25818154273, 25784030002, 25749314910,
  25714007823, 25678107861, 25641613877, 25604524563, 25566838567, 25528554491, 25489670889, 25450186389, 25410099445, 25369408461,
  25328111788, 25286207723, 25243694639, 25200570720, 25156834091, 25112482816, 25067515097, 25021928978, 24975722130, 24928892475,
  24881437793, 24833355659, 24784643814, 24735299659, 24685320819, 24634704496, 24583448034, 24531548622, 24479003345, 24425809210,
  24371963102, 24317461773, 24262301884, 24206479976, 24149992469, 24092835663, 24035005690, 23976498683, 23917310472, 23857436725,
  23796872939, 23735614428, 23673656309, 23610993496, 23547620675, 23483532299, 23418722564, 23353185455, 23286914574, 23219903195,
  23152144241, 23083630243, 23014353304, 22944305054, 22873476594, 22801858457, 22729440461, 22656211657, 22582160208, 22507273230,
  22431536606, 22354934700, 22277450006, 22199062619, 22119748590, 22040048491, 21959960591, 21879483150, 21798676007, 21717566408,
  21636059932, 21554154776, 21471844851, 21389132582, 21306016110, 21222493555, 21138563016, 21054218186, 20969461516, 20884291045,
  20798704792, 20712700755, 20626272388, 20539413062, 20452129819, 20364429786, 20276292352, 20187710658, 20098701251, 20009257240,
  19919381164, 19829094713, 19738362111, 19647176213, 19555539512, 19463459435, 19370923777, 19277930109, 19184475961, 19090558856,
  18996176274, 18901330770, 18806019795, 18710235595, 18613975514, 18517242139, 18420032783, 18322355365, 18224196504, 18125537212,
  18026385429, 17926738270, 17826686429, 17726055602, 17624926072, 17523294825, 17421158804, 17318514911, 17215360006, 17111690903,
  17007504372, 16902791236, 16797554078, 16691789527, 16585494162, 16478664513, 16371297056, 16263382026, 16154921991, 16045913266,
  15936352122, 15826234746, 15715550813, 15604302878, 15492486972, 15380099036, 15267134957, 15153590555, 15039461582, 14924743718,
  14809425644, 14693509828, 14576991727, 14459866717, 14342130093, 14223777068, 14104890544, 13985538892, 13865540769, 13744905781,
  13623613644, 13501658851, 13379051183, 13255769546, 13131808140, 13007256075, 12882012151, 12756070182, 12629423883, 12502066810,
  12373992400, 12245193968, 12115681803, 11985431735, 11854436634, 11722689175, 11590199903, 11456943130, 11322911056, 11188114380,
  11052526154, 10916195560, 10779075729, 10641138394, 10502374539, 10362774874, 10222329890, 10081050685, 9938906335, 9795886545,
  9651980760, 9507178086, 9361489819, 9214881929, 9067342544, 8918859459, 8769454398, 8619098192, 8467725440, 8315376670,
  8162025388, 8007634458, 7852229717, 7695750981, 7538233649, 7379603299, 7219881105, 7059038246, 6897053869, 6733912032,
  6569588427, 6404057540, 6237300437, 6069293442, 5900012012, 5729432376, 5557522175, 5384277319, 5209642420, 5033585588,
  4856073199, 4677069447, 4496536060, 4314433173, 4130717138, 3945342427, 3758259588, 3569427049, 3378772806, 3186234903,
  2991746132, 2795232767, 2596613882, 2395800776, 2192694563, 1987189291, 1779153388, 1568445293, 1354902135, 1138333306,
  918514852, 695172964, 467972283, 236485180, 0]

private def c172_m0 : List Nat :=
[0, 176900052, 353208497, 528925360, 704050664, 878584435, 1052526696, 1225877473, 1398636790, 1570804673,
  1742381147, 1913366237, 2083759969, 2253562368, 2422773460, 2591393269, 2759421821, 2926859141, 3093705254, 3259960185,
  3425623957, 3590696595, 3755178123, 3919068564, 4082367941, 4245076276, 4407193592, 4568719909, 4729655248, 4889999630,
  5049753073, 5208915596, 5367487216, 5525467950, 5682857814, 5839656823, 5995864990, 6151482327, 6306508846, 6460944556,
  6614789467, 6768043585, 6920706916, 7072779464, 7224261231, 7375152218, 7525452424, 7675161846, 7824280479, 7972808316,
  8120745347, 8268091561, 8414846944, 8561011479, 8706585148, 8851567928, 8995959796, 9139760724, 9282970682, 9425589636,
  9567617549, 9709054381, 9849900088, 9990154622, 10129817932, 10268889962, 10407370653, 10545259940, 10682557754, 10819264022,
  10955378665, 11090901598, 11225832732, 11360171972, 11493919215, 11627074354, 11759637274, 11891607853, 12022985961, 12153771460,
  12283964203, 12413564035, 12542570808, 12670984384, 12798804633, 12926031434, 13052664675, 13178704257, 13304150087, 13429002080,
  13553260159, 13676924255, 13799994305, 13922470253, 14044352051, 14165639657, 14286333035, 14406432157, 14525937001, 14644847550,
  14763163794, 14880885728, 14998013353, 15114546677, 15230485712, 15345830475, 15460580989, 15574737282, 15688299387, 15801267343,
  15913641194, 16025420987, 16136606774, 16247198611, 16357196559, 16466600682, 16575411049, 16683627731, 16791250803, 16898280345,
  17004716438, 17110559168, 17215808623, 17320464895, 17424528078, 17527998269, 17630875568, 17733160077, 17834851901, 17935951145,
  18036457922, 18136372341, 18235694515, 18334424559, 18432562588, 18530108719, 18627063072, 18723425766, 18819196922, 18914376662,
  19008965109, 19102962386, 19196368618, 19289183929, 19381408444, 19473042287, 19564085584, 19654538460, 19744401040, 19833673448,
  19922355808, 20010448243, 20097950876, 20184863829, 20271187222, 20356921176, 20442065809, 20526621238, 20610587579, 20693964945,
  20776753448, 20858953199, 20940564306, 21021586874, 21102021011, 21181866825, 21261124423, 21339793908, 21417875380, 21495368935,
  21572274666, 21648592662, 21724323008, 21799465787, 21874021078, 21947988956, 22021369491, 22094162747, 22166368783, 22237987654,
  22309019409, 22379464092, 22449321741, 22518592387, 22587276057, 22655372770, 22722882539, 22789805372, 22856141268, 22921890223,
  22987052224, 23051627251, 23115615277, 23179016267, 23241830176, 23304056953, 23365696537, 23426748858, 23487213838, 23547091388,
  23606381410, 23665083797, 23723198431, 23780725183, 23837663915, 23894014478, 23949776709, 24004950436, 24059535474, 24113531624,
  24166938676, 24219756406, 24271984577, 24323622937, 24374671221, 24425129148, 24474996422, 24524272731, 24572957747, 24621051125,
  24668552502, 24715461498, 24761777713, 24807500729, 24852630108, 24897165390, 24941106096, 24984451724, 25027201747, 25069355616,
  25110912755, 25151872564, 25192234413, 25231997645, 25271161574, 25309725481, 25347688615, 25385050190, 25421809384, 25457965337,
  25493517146, 25528463868, 25562804511, 25596538035, 25629663347, 25662179297, 25694084673, 25725378195, 25756058510, 25786124181,
  25815573678, 25844405366, 25872617479, 25900211385, 25927188434, 25953549957, 25979297268, 26004432021, 26028956019, 26052870506,
  26076176708, 26098875807, 26120968994, 26142457442, 26163342306, 26183624723, 26203305787, 26222386600, 26240868246, 26258751791,
  26276038283, 26292728726, 26308824081, 26324325342, 26339233541, 26353549582, 26367274325, 26380408722, 26392953678, 26404910107,
  26416279046, 26427061316, 26437257693, 26446868962, 26455895947, 26464339397, 26472200041, 26479478590, 26486175737, 26492292157,
  26497828534, 26502785534, 26507163774, 26510963852, 26514186378, 26516831943, 26518901180, 26520394640, 26521312762, 26521656027,
  26521424897, 26520620359, 26519242381, 26517291397, 26514767821, 26511672048, 26508004452, 26503765386, 26498955183, 26493574156,
  26487622561, 26481100670, 26474008731, 26466346973, 26458115603, 26449314805, 26439944706, 26430005448, 26419497150, 26408419908,
  26396773796, 26384558828, 26371775032, 26358422412, 26344500951, 26330010605, 26314951309, 26299322971, 26283125476, 26266358643,
  26249022308, 26231116280, 26212640342, 26193594252, 26173977741, 26153791023, 26133034710, 26111708355, 26089811569, 26067343848,
  26044304659, 26020693528, 25996509862, 25971753038, 25946422954, 25920518920, 25894040215, 25866986086, 25839355745, 25811148372,
  25782363112, 25752999175, 25723055636, 25692531533, 25661425867, 25629737706, 25597465975, 25564609559, 25531167412, 25497138337,
  25462521431, 25427315523, 25391519284, 25355131341, 25318150274, 25280574618, 25242402979, 25203633793, 25164265443, 25124296263,
  25083724530, 25042548600, 25000766638, 24958376752, 24915376990, 24871765538, 24827540422, 24782699299, 24737240077, 24691160520,
  24644458191, 24597130816, 24549175785, 24500590709, 24451372779, 24401519328, 24351027534, 24299894473, 24248117143, 24195692419,
  24142617046, 24088887677, 24034500848, 23979452972, 23923740345, 23867359096, 23810305352, 23752574942, 23694163532, 23635066620,
  23575279520, 23514797351, 23453615030, 23391727249, 23329128465, 23265812882, 23201774494, 23137006912, 23071503424, 23005256967,
  22938260089, 22870504912, 22801983087, 22732685739, 22662603430, 22591726010, 22520042566, 22447541301, 22374209379, 22300032736,
  22224995798, 22149081132, 22072268920, 21994535322, 21916417359, 21837913326, 21759021492, 21679740117, 21600129040, 21520215507,
  21439905097, 21359196007, 21278082148, 21196565945, 21114645539, 21032319050, 20949584577, 20866435813, 20782875209, 20698900804,
  20614510617, 20529702646, 20444470345, 20358807085, 20272719909, 20186215942, 20099274574, 20011888946, 19924075606, 19835827661,
  19747147651, 19658057266, 19568520730, 19478530898, 19388090263, 19297206252, 19205866661, 19114069059, 19021810977, 18929089938,
  18835903422, 18742253984, 18648139075, 18553550941, 18458486926, 18362949618, 18266936328, 18170454976, 18073492181, 17976028955,
  17878073238, 17779622146, 17680766371, 17581331610, 17481398146, 17380962965, 17280023010, 17178575184, 17076616345, 16974143308,
  16871152843, 16767635773, 16663594681, 16559026196, 16453926897, 16348293314, 16242121923, 16135402959, 16028138990, 15920326331,
  15811961253, 15703039944, 15593552077, 15483500208, 15372880368, 15261688498, 15149920485, 15037572149, 14924639242, 14811117444,
  14696995436, 14582275686, 14466953651, 14351024707, 14234484149, 14117327191, 13999636733, 13881481147, 13762679090, 13643240168,
  13523144097, 13402385370, 13280973768, 13158888197, 13036122857, 12912766858, 12788719000, 12663973097, 12538522864, 12412361857,
  12285483513, 12157881147, 12029565048, 11900511046, 11770712011, 11640160618, 11508867413, 11376806706, 11243970698, 11110370088,
  10975977928, 10840843400, 10704919635, 10568178366, 10430610577, 10292206978, 10152958060, 10012874921, 9871926637, 9730102913,
  9587393194, 9443786586, 9299294385, 9153882561, 9007539242, 8860252223, 8712043228, 8562883088, 8412706402, 8261553698,
  8109398482, 7956203619, 7801994944, 7646712274, 7490391008, 7332956724, 7174430596, 7014783803, 6853995492, 6692049721,
  6528922182, 6364587361, 6199026324, 6032215395, 5864130031, 5694746461, 5524032326, 5351983536, 5178544703, 5003683937,
  4827367614, 4649559928, 4470222607, 4289315786, 4106795817, 3922617172, 3736730399, 3549093926, 3359635750, 3168293913,
  2975001208, 2779683909, 2582261090, 2382644050, 2180733903, 1976424697, 1769584860, 1560072831, 1347725739, 1132352976,
  913730588, 691584766, 465580151, 235289114, 0]

private def c172_out : List Nat :=
[0, 176893924, 353196262, 528907039, 704026278, 878554004, 1052490242, 1225835016, 1398588352, 1570750275,
  1742320811, 1913299985, 2083687822, 2253484348, 2422689588, 2591303568, 2759326313, 2926757848, 3093598199, 3259847389,
  3425505444, 3590572387, 3755048243, 3918933034, 4082226784, 4244929516, 4407041251, 4568562011, 4729491816, 4889830687,
  5049578642, 5208735701, 5367301881, 5525277199, 5682661670, 5839455310, 5995658132, 6151270148, 6306291370, 6460721808,
  6614561470, 6767810364, 6920468495, 7072535868, 7224012485, 7374898346, 7525193451, 7674897797, 7824011378, 7972534188,
  8120466217, 8267807454, 8414557885, 8560717494, 8706286262, 8851264167, 8995651185, 9139447288, 9282652447, 9425266627,
  9567289792, 9708721902, 9849562913, 9989812777, 10129471443, 10268538855, 10407014954, 10544899675, 10682192949, 10818894703,
  10955004858, 11090523330, 11225450029, 11359784860, 11493527721, 11626678505, 11759237096, 11891203372, 12022577204, 12153358454,
  12283546975, 12413142611, 12542145215, 12670554649, 12798370783, 12925593496, 13052222676, 13178258223, 13303700046, 13428548059,
  13552802186, 13676462356, 13799528507, 13922000584, 14043878538, 14165162327, 14285851916, 14405947276, 14525448385, 14644355226,
  14762667789, 14880386070, 14997510070, 15114039796, 15229975261, 15345316481, 15460063480, 15574216285, 15687774930, 15800739453,
  15913109898, 16024886313, 16136068749, 16246657263, 16356651916, 16466052772, 16574859899, 16683073368, 16790693255, 16897719639,
  17004152602, 17109992230, 17215238611, 17319891836, 17423951999, 17527419198, 17630293533, 17732575105, 17834264019, 17935360381,
  18035864303, 18135775895, 18235095270, 18333822542, 18431957826, 18529501240, 18626452903, 18722812935, 18818581456, 18913758589,
  19008344456, 19102339181, 19195742887, 19288555700, 19380777744, 19472409144, 19563450025, 19653900512, 19743760730, 19833030803,
  19921710855, 20009801010, 20097301390, 20184212117, 20270533311, 20356265093, 20441407581, 20525960892, 20609925141, 20693300443,
  20776086909, 20858284649, 20939893772, 21020914383, 21101346589, 21181190500, 21260446221, 21339113856, 21417193505, 21494685263,
  21571589224, 21647905476, 21723634104, 21798775192, 21873328819, 21947295059, 22020673982, 22093465652, 22165670129, 22237287467,
  22308317715, 22378760917, 22448617111, 22517886328, 22586568595, 22654663931, 22722172350, 22789093858, 22855428455, 22921176136,
  22986336889, 23050910695, 23114897525, 23178297344, 23241110108, 23303335765, 23364974255, 23426025508, 23486489445, 23546365977,
  23605655007, 23664356427, 23722470119, 23779995954, 23836933794, 23893283490, 23949044880, 24004217790, 24058802036, 24112797419,
  24166203729, 24219020741, 24271248219, 24322885911, 24373933551, 24424390859, 24474257538, 24523533277, 24572217747, 24620310603,
  24667811483, 24714720006, 24761035772, 24806758363, 24851887341, 24896422247, 24940362601, 24983707900, 25026457618, 25068611206,
  25110168088, 25151127663, 25191489302, 25231252348, 25270416114, 25308979881, 25346942899, 25384304382, 25421063507, 25457219414,
  25492771201, 25527717923, 25562058589, 25595792159, 25628917541, 25661433583, 25693339074, 25724632735, 25755313211, 25785379065,
  25814828768, 25843660684, 25871873048, 25899467228, 25926444573, 25952806414, 25978554065, 26003689180, 26028213562, 26052128454,
  26075435082, 26098134629, 26120228286, 26141717225, 26162602601, 26182885550, 26202567167, 26221648554, 26240130794, 26258014953,
  26275302080, 26291993179, 26308089209, 26323591166, 26338500080, 26352816856, 26366542354, 26379677524, 26392223273, 26404180515,
  26415550285, 26426333406, 26436530652, 26446142809, 26455170701, 26463615076, 26471476664, 26478756176, 26485454304, 26491571722,
  26497109115, 26502067149, 26506446441, 26510247589, 26513471203, 26516117873, 26518188233, 26519682833, 26520602112, 26520946551,
  26520716612, 26519913282, 26518536529, 26516586786, 26514064469, 26510969971, 26507303666, 26503065908, 26498257029, 26492877342,
  26486927104, 26480406585, 26473316035, 26465655681, 26457425730, 26448626367, 26439257719, 26429319927, 26418813110, 26407737365,
  26396092765, 26383879324, 26371097069, 26357746006, 26343826116, 26329337357, 26314279661, 26298652938, 26282457073, 26265691885,
  26248357208, 26230452852, 26211978601, 26192934212, 26173319416, 26153134427, 26132379857, 26111055258, 26089160242, 26066694304,
  26043656911, 26020047590, 25995865748, 25971110761, 25945782527, 25919880357, 25893403529, 25866351289, 25838722850, 25810517391,
  25781734058, 25752372061, 25722430475, 25691908337, 25660804648, 25629118477, 25596848748, 25563994346, 25530554225, 25496527189,
  25461912334, 25426708488, 25390914323, 25354528466, 25317549497, 25279975951, 25241806433, 25203039379, 25163673174, 25123706149,
  25083136583, 25041962831, 25000183058, 24957795373, 24914797823, 24871188593, 24826965710, 24782126831, 24736669864, 24690592573,
  24643892520, 24596567432, 24548614698, 24500031930, 24450816319, 24400965197, 24350475743, 24299345031, 24247570060, 24195147706,
  24142074713, 24088347734, 24033963305, 23978917839, 23923207632, 23866828812, 23809777507, 23752049545, 23693640594, 23634546150,
  23574761527, 23514281845, 23453102020, 23391216744, 23328620475, 23265307416, 23201271561, 23136506522, 23071005586, 23004761689,
  22937767380, 22870014781, 22801495543, 22732200792, 22662121088, 22591246281, 22519565459, 22447066825, 22373737542, 22299563547,
  22224529265, 22148617264, 22071807725, 21994076808, 21915961526, 21837460175, 21758571023, 21679292330, 21599683935, 21519773084,
  21439465355, 21358758946, 21277647769, 21196134248, 21114216524, 21031892716, 20949160925, 20866014842, 20782456919, 20698485196,
  20614097690, 20529292400, 20444062781, 20358402202, 20272317707, 20185816422, 20098877735, 20011494789, 19923684130, 19835438867,
  19746761538, 19657673834, 19568139979, 19478152829, 19387714876, 19296833547, 19205496637, 19113701716, 19021446316, 18928727959,
  18835544125, 18741897368, 18647785140, 18553199687, 18458138353, 18362603726, 18266593117, 18170114447, 18073154333, 17975693789,
  17877740753, 17779292342, 17680439248, 17581007168, 17481076386, 17380643886, 17279706613, 17178261468, 17076305310, 16973834954,
  16870847171, 16767332782, 16663294372, 16558728568, 16453631951, 16348001049, 16241832339, 16135116056, 16027854768, 15920044790,
  15811682393, 15702763765, 15593278579, 15483229391, 15372612233, 15261423044, 15149657712, 15037312057, 14924381832, 14810862716,
  14696743389, 14582026321, 14466706968, 14350780706, 14234242830, 14117088553, 13999400776, 13881247872, 13762448496, 13643012256,
  13522918866, 13402162820, 13280753899, 13158671009, 13035908350, 12912555032, 12788509856, 12663766634, 12538319083, 12412160758,
  12285285096, 12157685411, 12029371994, 11900320673, 11770524319, 11639975607, 11508685083, 11376627058, 11243793732, 11110195803,
  10975806324, 10840674478, 10704753394, 10568014807, 10430449699, 10292048781, 10152802545, 10012722088, 9871776485, 9729955443,
  9587248406, 9443644479, 9299154959, 9153745816, 9007405178, 8860120840, 8711914526, 8562757067, 8412583062, 8261433039,
  8109280505, 7956088323, 7801882330, 7646602341, 7490283756, 7332852154, 7174328707, 7014684596, 6853898966, 6691955876,
  6528831018, 6364498879, 6198940523, 6032132275, 5864049592, 5694668704, 5523957250, 5351911141, 5178474989, 5003616905,
  4827303263, 4649498259, 4470163619, 4289259479, 4106742191, 3922566227, 3736682135, 3549048344, 3359592849, 3168253693,
  2974963670, 2779649052, 2582228915, 2382614557, 2180707091, 1976400566, 1769563411, 1560054063, 1347709652, 1132339570,
  913719863, 691576723, 465574789, 235286433, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 594 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 464 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101538222 102325340 1000000 tailC_130_1024 464 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 316647495770 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    316647495770 * 787118 ^ 100 ≤ 13 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 13 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 594, (runPrimalTours 594 130 1024 100 (gsInitList180 594)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 594) (b := 130) (epsP := 1024) (s_sub_b := 464) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101538222) (bp := 102325340) (p := 787118) (q := 1000000)
    (D := 1000000000) (A := 316647495770) (B := 13) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 594 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 425) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 594 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 424) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 594 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 423) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 594 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 422) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 594 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 422) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 594 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 594 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 594 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 594 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 594 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 594 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 594 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 594 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 176893551 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 594 W14_D_FIN W14_EPS_172 (runCone 594 w14OuterCone c172_out) = 176893551 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 176893551 D24 (1947739 * 1947739) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 594 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 594 594 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 594 594 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 594, (gsSchedUQ24_180 594 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 594 w14OuterStages = (runPrimalTours 594 172 W14_EPS_172 20 (runPrimalTours 594 171 W14_EPS_172 3 (runPrimalTours 594 170 W14_EPS_172 3 (runPrimalTours 594 169 W14_EPS_172 3 (runPrimalTours 594 130 W14_EPS_PRE 100 (gsInitList180 594)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 594 w14OuterStages = (runPrimalTours 594 172 44000 20 (runPrimalTours 594 171 44000 3 (runPrimalTours 594 170 44000 3 (runPrimalTours 594 169 44000 3 (runPrimalTours 594 130 1024 100 (gsInitList180 594)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 594, (runPrimalTours 594 169 44000 3 (runPrimalTours 594 130 1024 100 (gsInitList180 594))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 594, (runPrimalTours 594 170 44000 3 (runPrimalTours 594 169 44000 3 (runPrimalTours 594 130 1024 100 (gsInitList180 594)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 594, (runPrimalTours 594 171 44000 3 (runPrimalTours 594 170 44000 3 (runPrimalTours 594 169 44000 3 (runPrimalTours 594 130 1024 100 (gsInitList180 594))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 594 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 594) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 594) (le_refl 594)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 594) (le_refl 594)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 176893551 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 594 W14_D_FIN W14_EPS_172
            (runCone 594 w14OuterCone (gsSchedUQ24_180 594 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 594 W14_D_FIN W14_EPS_172 (runCone 594 w14OuterCone c172_out) := hmono_n
      _ = 176893551 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((176893551 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1947739 * 1947739 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
