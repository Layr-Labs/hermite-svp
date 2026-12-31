import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 587` Hermite Multiplier (`gamma = 1832176 / 10000 = 183.217600`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x1 -> 170x6 -> 171x3 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `174841218` (`gamma_exact = 183.217568 <= 183.217600`).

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
def W14_GAMMA_NUM : Nat := 1832176
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 6 W14_EPS_172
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
[0, 1480170368, 2955288960, 4425355776, 5890370816, 7350334080, 8805245568, 10255105280, 11699913216, 13139669376,
  14574373760, 16004026368, 17428627200, 18848176256, 20262673536, 21672119040, 23076512768, 24475854720, 25870144896, 27259383296,
  28643569920, 30022704768, 31396787840, 32765819136, 34129798656, 35488726400, 36842602368, 38191426560, 39535198976, 40873919616,
  42207588480, 43536205568, 44859770880, 46178284416, 47491746176, 48800156160, 50103514368, 51401820800, 52695075456, 53983278336,
  55266429440, 56544528768, 57817576320, 59085572096, 60348516096, 61606408320, 62859248768, 64107037440, 65349774336, 66587459456,
  67820092800, 69047674368, 70270204160, 71487682176, 72700108416, 73907482880, 75109805568, 76307076480, 77499295616, 78686462976,
  79868578560, 81045642368, 82217654400, 83384614656, 84546523136, 85703379840, 86855184768, 88001937920, 89143639296, 90280288896,
  91411886720, 92538432768, 93659927040, 94776369536, 95887760256, 96994099200, 98095386368, 99191621760, 100282805376, 101368937216,
  102450017280, 103526045568, 104597022080, 105662946816, 106723819776, 107779640960, 108830410368, 109876128000, 110916793856, 111952407936,
  112982970240, 114008480768, 115028939520, 116044346496, 117054701696, 118060005120, 119060256768, 120055456640, 121045604736, 122030701056,
  123010745600, 123985738368, 124955679360, 125920568576, 126880406016, 127835191680, 128784925568, 129729607680, 130669238016, 131603816576,
  132533343360, 133457818368, 134377241600, 135291613056, 136200932736, 137105200640, 138004416768, 138898581120, 139787693696, 140671754496,
  141550763520, 142424720768, 143293626240, 144157479936, 145016281856, 145870032000, 146718730368, 147562376960, 148400971776, 149234514816,
  150063006080, 150886445568, 151704833280, 152518169216, 153326453376, 154129685760, 154927866368, 155720995200, 156509072256, 157292097536,
  158070071040, 158842992768, 159610862720, 160373680896, 161131447296, 161884161920, 162631824768, 163374435840, 164111995136, 164844502656,
  165571958400, 166294362368, 167011714560, 167724014976, 168431263616, 169133460480, 169830605568, 170522698880, 171209740416, 171891730176,
  172568668160, 173240554368, 173907388800, 174569171456, 175225902336, 175877581440, 176524208768, 177165784320, 177802308096, 178433780096,
  179060200320, 179681568768, 180297885440, 180909150336, 181515363456, 182116524800, 182712634368, 183303692160, 183889698176, 184470652416,
  185046554880, 185617405568, 186183204480, 186743951616, 187299646976, 187850290560, 188395882368, 188936422400, 189471910656, 190002347136,
  190527731840, 191048064768, 191563345920, 192073575296, 192578752896, 193078878720, 193573952768, 194063975040, 194548945536, 195028864256,
  195503731200, 195973546368, 196438309760, 196898021376, 197352681216, 197802289280, 198246845568, 198686350080, 199120802816, 199550203776,
  199974552960, 200393850368, 200808096000, 201217289856, 201621431936, 202020522240, 202414560768, 202803547520, 203187482496, 203566365696,
  203940197120, 204308976768, 204672704640, 205031380736, 205385005056, 205733577600, 206077098368, 206415567360, 206748984576, 207077350016,
  207400663680, 207718925568, 208032135680, 208340294016, 208643400576, 208941455360, 209234458368, 209522409600, 209805309056, 210083156736,
  210355952640, 210623696768, 210886389120, 211144029696, 211396618496, 211644155520, 211886640768, 212124074240, 212356455936, 212583785856,
  212806064000, 213023290368, 213235464960, 213442587776, 213644658816, 213841678080, 214033645568, 214220561280, 214402425216, 214579237376,
  214750997760, 214917706368, 215079363200, 215235968256, 215387521536, 215534023040, 215675472768, 215811870720, 215943216896, 216069511296,
  216190753920, 216306944768, 216418083840, 216524171136, 216625206656, 216721190400, 216812122368, 216898002560, 216978830976, 217054607616,
  217125332480, 217191005568, 217251626880, 217307196416, 217357714176, 217403180160, 217443594368, 217478956800, 217509267456, 217534526336,
  217554733440, 217569888768, 217579992320, 217585044096, 217585044096, 217579992320, 217569888768, 217554733440, 217534526336, 217509267456,
  217478956800, 217443594368, 217403180160, 217357714176, 217307196416, 217251626880, 217191005568, 217125332480, 217054607616, 216978830976,
  216898002560, 216812122368, 216721190400, 216625206656, 216524171136, 216418083840, 216306944768, 216190753920, 216069511296, 215943216896,
  215811870720, 215675472768, 215534023040, 215387521536, 215235968256, 215079363200, 214917706368, 214750997760, 214579237376, 214402425216,
  214220561280, 214033645568, 213841678080, 213644658816, 213442587776, 213235464960, 213023290368, 212806064000, 212583785856, 212356455936,
  212124074240, 211886640768, 211644155520, 211396618496, 211144029696, 210886389120, 210623696768, 210355952640, 210083156736, 209805309056,
  209522409600, 209234458368, 208941455360, 208643400576, 208340294016, 208032135680, 207718925568, 207400663680, 207077350016, 206748984576,
  206415567360, 206077098368, 205733577600, 205385005056, 205031380736, 204672704640, 204308976768, 203940197120, 203566365696, 203187482496,
  202803547520, 202414560768, 202020522240, 201621431936, 201217289856, 200808096000, 200393850368, 199974552960, 199550203776, 199120802816,
  198686350080, 198246845568, 197802289280, 197352681216, 196898021376, 196438309760, 195973546368, 195503731200, 195028864256, 194548945536,
  194063975040, 193573952768, 193078878720, 192578752896, 192073575296, 191563345920, 191048064768, 190527731840, 190002347136, 189471910656,
  188936422400, 188395882368, 187850290560, 187299646976, 186743951616, 186183204480, 185617405568, 185046554880, 184470652416, 183889698176,
  183303692160, 182712634368, 182116524800, 181515363456, 180909150336, 180297885440, 179681568768, 179060200320, 178433780096, 177802308096,
  177165784320, 176524208768, 175877581440, 175225902336, 174569171456, 173907388800, 173240554368, 172568668160, 171891730176, 171209740416,
  170522698880, 169830605568, 169133460480, 168431263616, 167724014976, 167011714560, 166294362368, 165571958400, 164844502656, 164111995136,
  163374435840, 162631824768, 161884161920, 161131447296, 160373680896, 159610862720, 158842992768, 158070071040, 157292097536, 156509072256,
  155720995200, 154927866368, 154129685760, 153326453376, 152518169216, 151704833280, 150886445568, 150063006080, 149234514816, 148400971776,
  147562376960, 146718730368, 145870032000, 145016281856, 144157479936, 143293626240, 142424720768, 141550763520, 140671754496, 139787693696,
  138898581120, 138004416768, 137105200640, 136200932736, 135291613056, 134377241600, 133457818368, 132533343360, 131603816576, 130669238016,
  129729607680, 128784925568, 127835191680, 126880406016, 125920568576, 124955679360, 123985738368, 123010745600, 122030701056, 121045604736,
  120055456640, 119060256768, 118060005120, 117054701696, 116044346496, 115028939520, 114008480768, 112982970240, 111952407936, 110916793856,
  109876128000, 108830410368, 107779640960, 106723819776, 105662946816, 104597022080, 103526045568, 102450017280, 101368937216, 100282805376,
  99191621760, 98095386368, 96994099200, 95887760256, 94776369536, 93659927040, 92538432768, 91411886720, 90280288896, 89143639296,
  88001937920, 86855184768, 85703379840, 84546523136, 83384614656, 82217654400, 81045642368, 79868578560, 78686462976, 77499295616,
  76307076480, 75109805568, 73907482880, 72700108416, 71487682176, 70270204160, 69047674368, 67820092800, 66587459456, 65349774336,
  64107037440, 62859248768, 61606408320, 60348516096, 59085572096, 57817576320, 56544528768, 55266429440, 53983278336, 52695075456,
  51401820800, 50103514368, 48800156160, 47491746176, 46178284416, 44859770880, 43536205568, 42207588480, 40873919616, 39535198976,
  38191426560, 36842602368, 35488726400, 34129798656, 32765819136, 31396787840, 30022704768, 28643569920, 27259383296, 25870144896,
  24475854720, 23076512768, 21672119040, 20262673536, 18848176256, 17428627200, 16004026368, 14574373760, 13139669376, 11699913216,
  10255105280, 8805245568, 7350334080, 5890370816, 4425355776, 2955288960, 1480170368, 0]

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
[0, 211786439, 422853295, 633200569, 842828260, 1051736370, 1259924898, 1467393846, 1674143215, 1880173006,
  2085483221, 2290073862, 2493944931, 2697096431, 2899528364, 3101240734, 3302233544, 3502506798, 3702060500, 3900894654,
  4099009264, 4296404335, 4493079872, 4689035881, 4884272367, 5078789336, 5272586794, 5465664747, 5658023202, 5849662165,
  6040581643, 6230781644, 6420262175, 6609023243, 6797064855, 6984387020, 7170989745, 7356873038, 7542036907, 7726481361,
  7910206407, 8093212053, 8275498308, 8457065179, 8637912675, 8818040803, 8997449571, 9176138987, 9354109058, 9531359791,
  9707891193, 9883703271, 10058796030, 10233169477, 10406823617, 10579758455, 10751973995, 10923470242, 11094247198, 11264304866,
  11433643247, 11602262342, 11770162151, 11937342673, 12103803906, 12269545847, 12434568491, 12598871833, 12762455866, 12925320580,
  13087465966, 13248892012, 13409598703, 13569586025, 13728853962, 13887402496, 14045231608, 14202341278, 14358731487, 14514402214,
  14669353437, 14823585134, 14977097283, 15129889862, 15281962848, 15433316219, 15583949952, 15733864025, 15883058417, 16031533106,
  16179288070, 16326323289, 16472638743, 16618234413, 16763110280, 16907266326, 17050702535, 17193418890, 17335415377, 17476691981,
  17617248689, 17757085490, 17896202372, 18034599327, 18172276346, 18309233422, 18445470549, 18580987723, 18715784940, 18849862199,
  18983219500, 19115856844, 19247774233, 19378971672, 19509449166, 19639206722, 19768244349, 19896562057, 20024159858, 20151037765,
  20277195792, 20402633956, 20527352274, 20651350766, 20774629452, 20897188353, 21019027493, 21140146897, 21260546590, 21380226600,
  21499186955, 21617427684, 21734948818, 21851750388, 21967832427, 22083194969, 22197838048, 22311761699, 22424965958, 22537450863,
  22649216450, 22760262758, 22870589826, 22980197692, 23089086396, 23197255977, 23304706476, 23411437932, 23517450385, 23622743875,
  23727318442, 23831174125, 23934310962, 24036728993, 24138428255, 24239408785, 24339670619, 24439213793, 24538038340, 24636144294,
  24733531686, 24830200546, 24926150903, 25021382783, 25115896210, 25209691207, 25302767794, 25395125989, 25486765807, 25577687260,
  25667890357, 25757375104, 25846141504, 25934189556, 26021519255, 26108130591, 26194023552, 26279198120, 26363654272, 26447391980,
  26530411212, 26612711928, 26694294084, 26775157628, 26855302503, 26934728644, 27013435979, 27091424428, 27168693902, 27245244305,
  27321075530, 27396187462, 27470579974, 27544252928, 27617206176, 27689439557, 27760952896, 27831746004, 27901818677, 27971170695,
  28039801820, 28107711831, 28174900526, 28241367721, 28307113247, 28372136952, 28436438699, 28500018373, 28562875868, 28625011093,
  28686423972, 28747114442, 28807082456, 28866327978, 28924850985, 28982651468, 29039729429, 29096084882, 29151717851, 29206628373,
  29260816494, 29314282271, 29367025771, 29419047069, 29470346250, 29520923408, 29570778645, 29619912071, 29668323804, 29716013968,
  29762982695, 29809230123, 29854756397, 29899561667, 29943646090, 29987009826, 30029653041, 30071575905, 30112778592, 30153261280,
  30193024151, 30232067395, 30270391213, 30307995809, 30344881387, 30381048154, 30416496314, 30451226075, 30485237642, 30518531220,
  30551107019, 30582965247, 30614106110, 30644529812, 30674236553, 30703226531, 30731499940, 30759056972, 30785897814, 30812022650,
  30837431657, 30862125009, 30886102873, 30909365412, 30931912783, 30953745135, 30974862614, 30995265359, 31014953501, 31033927163,
  31052186458, 31069731491, 31086562356, 31102679139, 31118081914, 31132770744, 31146745680, 31160006762, 31172554018, 31184387462,
  31195507095, 31205912905, 31215604866, 31224582936, 31232847056, 31240397153, 31247233135, 31253354893, 31258762300, 31263455210,
  31267433457, 31270696856, 31273245199, 31275078257, 31276195778, 31276597487, 31276283084, 31275252243, 31273504612, 31271039812,
  31267857434, 31263957041, 31259338164, 31254000304, 31247942926, 31241165461, 31233667303, 31225447807, 31216506289, 31206842021,
  31196454233, 31185342107, 31173504778, 31160941330, 31147650791, 31133632132, 31118884265, 31103406036, 31087196222, 31070253527,
  31052576577, 31034163913, 31015013983, 30995125137, 30974495613, 30953123530, 30931006870, 30908143465, 30884530970, 30860166830,
  30835053168, 30809192152, 30782585831, 30755236090, 30727144862, 30698314043, 30668746212, 30638442588, 30607404996, 30575635227,
  30543135032, 30509906126, 30475950186, 30441268852, 30405863727, 30369736331, 30332888192, 30295320800, 30257035607, 30218034028,
  30178317440, 30137887134, 30096744410, 30054890531, 30012326722, 29969054168, 29925073966, 29880387224, 29834995011, 29788898357,
  29742098252, 29694595647, 29646391453, 29597486539, 29547881683, 29497577674, 29446575260, 29394875150, 29342478009, 29289384460,
  29235595761, 29181113685, 29125938596, 29070070931, 29013510965, 28956258931, 28898315134, 28839679715, 28780352769, 28720335076,
  28659626632, 28598227385, 28536137235, 28473356034, 28409883584, 28345719638, 28280864028, 28215316404, 28149076363, 28082143448,
  28014517287, 27946197314, 27877182908, 27807473533, 27737068452, 27665967311, 27594169398, 27521673790, 27448479502, 27374585484,
  27299990622, 27224693895, 27148694054, 27071989778, 26994579677, 26916462288, 26837636245, 26758099932, 26677851653, 26596889633,
  26515212276, 26432817775, 26349703835, 26265868488, 26181309580, 26096024687, 26010011603, 25923267675, 25835790544, 25747577297,
  25658625206, 25568931342, 25478492639, 25387305933, 25295367896, 25202675031, 25109223722, 25015010199, 24920030532, 24824280639,
  24727756222, 24630452983, 24532366234, 24433491076, 24333822390, 24233354822, 24132082765, 24030000350, 23927101417, 23823379504,
  23718827820, 23613439307, 23507206409, 23400121151, 23292175106, 23183359345, 23073664387, 22963080144, 22851595848, 22739200001,
  22625880185, 22511622993, 22396413876, 22280236936, 22163074687, 22044907688, 21925714095, 21805468997, 21684142698, 21562340750,
  21440071076, 21317320297, 21194069429, 21070326413, 20946088368, 20821445990, 20696224978, 20570505619, 20444284900, 20317559769,
  20190327131, 20062583847, 19934326735, 19805552570, 19676252176, 19546428141, 19416077097, 19285195626, 19153780261, 19021827483,
  18889327529, 18756282972, 18622690131, 18488545280, 18353844611, 18218577801, 18082747411, 17946349475, 17809379939, 17671834694,
  17533709565, 17395000308, 17255702608, 17115805150, 16975310407, 16834213841, 16692510833, 16550196684, 16407266611, 16263803521,
  16119875792, 15975302086, 15830092015, 15684225300, 15537696441, 15390515225, 15242660563, 15094126663, 14945002641, 14795187305,
  14644674474, 14493457872, 14341531061, 14188887486, 14035520470, 13881440310, 13726622843, 13571060948, 13414747309, 13257692481,
  13099870784, 12941274427, 12781914119, 12621762922, 12460870029, 12299188581, 12136690322, 11973366247, 11809207078, 11644203319,
  11478366080, 11311664450, 11144088147, 10975626631, 10806269021, 10636026629, 10464865441, 10292773600, 10119738918, 9945783137,
  9770877107, 9594955445, 9418058700, 9240160398, 9061223425, 8881273640, 8700250883, 8518190578, 8335018330, 8150755340,
  7965372816, 7778849935, 7591170788, 7402311101, 7212245396, 7020954777, 6828415609, 6634603392, 6439494402, 6243056328,
  6045285134, 5846125489, 5645545564, 5443511801, 5239988466, 5034937364, 4828318715, 4620088965, 4410202687, 4198610544,
  3985271088, 3770112456, 3553072850, 3334085241, 3113076108, 2889964760, 2664662773, 2437071585, 2207085636, 1974573831,
  1739395205, 1501387656, 1260361598, 1016094511, 768314733, 516690487, 260801306, 0]

private def eVec130 : List Nat :=
[0, 7529092, 15038863, 22529135, 29999734, 37450485, 44881214, 52291749, 59681920, 67051555,
  74400486, 81728545, 89035564, 96321378, 103585822, 110828732, 118049945, 125249299, 132426634, 139581791,
  146714610, 153824935, 160912610, 167977478, 175019387, 182038182, 189033713, 196005828, 202954377, 209879211,
  216780184, 223657149, 230509959, 237338472, 244142544, 250922031, 257676795, 264406694, 271111590, 277791345,
  284445823, 291074888, 297678405, 304256241, 310808264, 317334343, 323834348, 330308149, 336755620, 343176633,
  349571062, 355938784, 362279674, 368593611, 374880472, 381140139, 387372491, 393577411, 399754782, 405904489,
  412026416, 418120450, 424186478, 430224390, 436234074, 442215422, 448168325, 454092677, 459988371, 465855303,
  471693368, 477502465, 483282490, 489033345, 494754929, 500447144, 506109894, 511743080, 517346610, 522920389,
  528464324, 533978323, 539462297, 544916156, 550339811, 555733176, 561096165, 566428693, 571730677, 577002033,
  582242682, 587452543, 592631536, 597779585, 602896612, 607982543, 613037302, 618060818, 623053017, 628013830,
  632943186, 637841018, 642707257, 647541839, 652344697, 657115769, 661854992, 666562304, 671237645, 675880956,
  680492179, 685071258, 689618136, 694132759, 698615075, 703065030, 707482574, 711867657, 716220231, 720540247,
  724827659, 729082422, 733304492, 737493825, 741650381, 745774117, 749864995, 753922975, 757948021, 761940095,
  765899163, 769825191, 773718145, 777577994, 781404706, 785198251, 788958602, 792685730, 796379609, 800040214,
  803667519, 807261501, 810822138, 814349409, 817843294, 821303773, 824730827, 828124440, 831484596, 834811280,
  838104476, 841364173, 844590358, 847783019, 850942147, 854067733, 857159767, 860218244, 863243156, 866234499,
  869192268, 872116459, 875007070, 877864100, 880687547, 883477413, 886233698, 888956405, 891645536, 894301096,
  896923089, 899511522, 902066400, 904587731, 907075523, 909529786, 911950530, 914337766, 916691505, 919011760,
  921298545, 923551874, 925771761, 927958223, 930111276, 932230938, 934317228, 936370163, 938389765, 940376054,
  942329051, 944248778, 946135259, 947988516, 949808576, 951595461, 953349200, 955069817, 956757341, 958411800,
  960033222, 961621637, 963177078, 964699578, 966189171, 967645894, 969069783, 970460878, 971819219, 973144848,
  974437807, 975698140, 976925893, 978121112, 979283846, 980414143, 981512053, 982577627, 983610919, 984611981,
  985580868, 986517636, 987422342, 988295043, 989135799, 989944668, 990721712, 991466992, 992180571, 992862513,
  993512881, 994131742, 994719161, 995275206, 995799944, 996293444, 996755775, 997187008, 997587213, 997956463,
  998294830, 998602387, 998879208, 999125368, 999340941, 999526005, 999680634, 999804907, 999898902, 999962696,
  999996369, 1000000000, 999973670, 999917458, 999831447, 999715718, 999570353, 999395434, 999191046, 998957272,
  998694195, 998401901, 998080474, 997730000, 997350565, 996942254, 996505155, 996039355, 995544940, 995021999,
  994470619, 993890890, 993282899, 992646735, 991982489, 991290249, 990570106, 989822150, 989046470, 988243159,
  987412306, 986554003, 985668342, 984755413, 983815310, 982848123, 981853945, 980832868, 979784986, 978710390,
  977609174, 976481430, 975327253, 974146735, 972939969, 971707050, 970448070, 969163125, 967852307, 966515711,
  965153431, 963765560, 962352194, 960913426, 959449351, 957960063, 956445657, 954906227, 953341868, 951752674,
  950138739, 948500159, 946837028, 945149441, 943437491, 941701274, 939940885, 938156417, 936347966, 934515625,
  932659490, 930779655, 928876213, 926949261, 924998890, 923025197, 921028275, 919008218, 916965120, 914899075,
  912810260, 910698850, 908565018, 906408937, 904230778, 902030712, 899808906, 897565527, 895300743, 893014716,
  890707612, 888379591, 886030816, 883661444, 881271636, 878861548, 876431336, 873981154, 871511158, 869021498,
  866512326, 863983793, 861436046, 858869235, 856283506, 853679003, 851055872, 848414257, 845754298, 843076137,
  840379915, 837665769, 834933839, 832184260, 829417169, 826632701, 823830988, 821012164, 818176360, 815323707,
  812454334, 809568370, 806665943, 803747180, 800812205, 797861144, 794894120, 791911257, 788912676, 785898497,
  782868842, 779823829, 776763575, 773688199, 770597817, 767492544, 764372495, 761237783, 758088521, 754924821,
  751746794, 748554550, 745348199, 742127850, 738893609, 735645584, 732383881, 729108604, 725819860, 722517750,
  719202377, 715873845, 712532254, 709177704, 705810296, 702430127, 699037297, 695631902, 692214040, 688783806,
  685341295, 681886602, 678419821, 674941044, 671450364, 667947872, 664433659, 660907816, 657370432, 653821595,
  650261394, 646689916, 643107248, 639513476, 635908685, 632292960, 628666386, 625029045, 621381020, 617722395,
  614053249, 610373665, 606683722, 602983501, 599273079, 595552536, 591821950, 588081397, 584330955, 580570700,
  576800706, 573021049, 569231804, 565433043, 561624841, 557807270, 553980401, 550144307, 546299058, 542444725,
  538581378, 534709085, 530827917, 526937940, 523039224, 519131834, 515215839, 511291303, 507358293, 503425283,
  499492273, 495559263, 491626253, 487693243, 483760233, 479827223, 475894213, 471961203, 468028193, 464095183,
  460162173, 456229163, 452296153, 448363143, 444430133, 440497123, 436564113, 432631103, 428698093, 424765083,
  420832073, 416899063, 412966053, 409033043, 405100033, 401167023, 397234013, 393301003, 389367993, 385434983,
  381501973, 377568963, 373635953, 369702943, 365769933, 361836923, 357903913, 353970903, 350037893, 346104883,
  342171873, 338238863, 334305853, 330372843, 326439833, 322506823, 318573813, 314640803, 310707793, 306774783,
  302841773, 298908763, 294975753, 291042743, 287109733, 283176723, 279243713, 275310703, 271377693, 267444683,
  263511673, 259578663, 255645653, 251712643, 247779633, 243846623, 239913613, 235980603, 232047593, 228114583,
  224181573, 220248563, 216315553, 212382543, 208449533, 204516523, 200583513, 196650503, 192717493, 188784483,
  184851473, 180918463, 176985453, 173052443, 169119433, 165186423, 161253413, 157320403, 153387393, 149454383,
  145521373, 141588363, 137655353, 133722343, 129789333, 125856323, 121923313, 117990303, 114057293, 110124283,
  106191273, 102258263, 98325253, 94392243, 90459233, 86526223, 82593213, 78660203, 74727193, 70794183,
  66861173, 62928163, 58995153, 55062143, 51129133, 47196123, 43263113, 39330103, 35397093, 31464083,
  27531073, 23598063, 19665053, 15732043, 11799033, 7866022, 3933011, 0]

private def u130 : List Nat :=
[0, 211786440, 422853296, 633200570, 842828261, 1051736371, 1259924899, 1467393847, 1674143216, 1880173007,
  2085483222, 2290073863, 2493944932, 2697096432, 2899528365, 3101240735, 3302233545, 3502506799, 3702060501, 3900894655,
  4099009266, 4296404337, 4493079874, 4689035883, 4884272369, 5078789338, 5272586796, 5465664749, 5658023204, 5849662167,
  6040581645, 6230781646, 6420262177, 6609023245, 6797064857, 6984387022, 7170989747, 7356873040, 7542036909, 7726481363,
  7910206409, 8093212056, 8275498311, 8457065182, 8637912678, 8818040806, 8997449574, 9176138990, 9354109061, 9531359794,
  9707891196, 9883703274, 10058796033, 10233169480, 10406823620, 10579758458, 10751973998, 10923470245, 11094247201, 11264304869,
  11433643250, 11602262345, 11770162154, 11937342677, 12103803910, 12269545851, 12434568495, 12598871837, 12762455870, 12925320584,
  13087465970, 13248892016, 13409598707, 13569586029, 13728853966, 13887402500, 14045231612, 14202341282, 14358731491, 14514402218,
  14669353441, 14823585138, 14977097287, 15129889866, 15281962852, 15433316223, 15583949956, 15733864029, 15883058422, 16031533111,
  16179288075, 16326323294, 16472638748, 16618234418, 16763110285, 16907266331, 17050702540, 17193418895, 17335415382, 17476691986,
  17617248694, 17757085495, 17896202377, 18034599332, 18172276351, 18309233427, 18445470554, 18580987728, 18715784945, 18849862204,
  18983219505, 19115856849, 19247774238, 19378971677, 19509449171, 19639206727, 19768244354, 19896562062, 20024159864, 20151037771,
  20277195798, 20402633962, 20527352280, 20651350772, 20774629458, 20897188359, 21019027499, 21140146903, 21260546596, 21380226606,
  21499186961, 21617427690, 21734948824, 21851750394, 21967832433, 22083194975, 22197838054, 22311761705, 22424965964, 22537450869,
  22649216456, 22760262764, 22870589832, 22980197698, 23089086402, 23197255983, 23304706482, 23411437938, 23517450391, 23622743881,
  23727318448, 23831174131, 23934310968, 24036728999, 24138428261, 24239408791, 24339670626, 24439213800, 24538038347, 24636144301,
  24733531693, 24830200553, 24926150910, 25021382790, 25115896217, 25209691214, 25302767801, 25395125996, 25486765814, 25577687267,
  25667890364, 25757375111, 25846141511, 25934189563, 26021519262, 26108130598, 26194023559, 26279198127, 26363654279, 26447391987,
  26530411219, 26612711935, 26694294091, 26775157635, 26855302510, 26934728651, 27013435986, 27091424435, 27168693909, 27245244312,
  27321075537, 27396187469, 27470579981, 27544252935, 27617206183, 27689439564, 27760952903, 27831746011, 27901818684, 27971170702,
  28039801827, 28107711838, 28174900533, 28241367728, 28307113254, 28372136959, 28436438706, 28500018380, 28562875875, 28625011100,
  28686423979, 28747114449, 28807082463, 28866327985, 28924850992, 28982651475, 29039729436, 29096084889, 29151717858, 29206628380,
  29260816501, 29314282278, 29367025778, 29419047076, 29470346257, 29520923415, 29570778652, 29619912078, 29668323811, 29716013975,
  29762982702, 29809230130, 29854756404, 29899561674, 29943646097, 29987009833, 30029653048, 30071575912, 30112778599, 30153261287,
  30193024158, 30232067402, 30270391220, 30307995816, 30344881394, 30381048161, 30416496321, 30451226082, 30485237649, 30518531227,
  30551107026, 30582965254, 30614106117, 30644529819, 30674236560, 30703226538, 30731499947, 30759056979, 30785897821, 30812022657,
  30837431664, 30862125016, 30886102880, 30909365419, 30931912790, 30953745142, 30974862621, 30995265366, 31014953508, 31033927170,
  31052186465, 31069731498, 31086562363, 31102679146, 31118081921, 31132770751, 31146745687, 31160006769, 31172554025, 31184387469,
  31195507102, 31205912912, 31215604873, 31224582943, 31232847063, 31240397160, 31247233142, 31253354900, 31258762307, 31263455217,
  31267433464, 31270696863, 31273245206, 31275078264, 31276195785, 31276597494, 31276283091, 31275252250, 31273504619, 31271039819,
  31267857441, 31263957048, 31259338171, 31254000311, 31247942933, 31241165468, 31233667310, 31225447814, 31216506296, 31206842028,
  31196454240, 31185342114, 31173504785, 31160941337, 31147650798, 31133632139, 31118884272, 31103406043, 31087196229, 31070253534,
  31052576584, 31034163920, 31015013990, 30995125144, 30974495620, 30953123537, 30931006877, 30908143472, 30884530977, 30860166837,
  30835053175, 30809192159, 30782585838, 30755236097, 30727144869, 30698314050, 30668746219, 30638442595, 30607405003, 30575635234,
  30543135039, 30509906133, 30475950193, 30441268859, 30405863734, 30369736338, 30332888199, 30295320807, 30257035614, 30218034035,
  30178317447, 30137887141, 30096744417, 30054890538, 30012326728, 29969054174, 29925073972, 29880387230, 29834995017, 29788898363,
  29742098258, 29694595653, 29646391459, 29597486545, 29547881689, 29497577680, 29446575266, 29394875156, 29342478015, 29289384466,
  29235595767, 29181113691, 29125938602, 29070070937, 29013510971, 28956258937, 28898315140, 28839679721, 28780352775, 28720335082,
  28659626638, 28598227391, 28536137241, 28473356040, 28409883590, 28345719644, 28280864034, 28215316410, 28149076369, 28082143454,
  28014517293, 27946197320, 27877182914, 27807473539, 27737068458, 27665967317, 27594169404, 27521673796, 27448479508, 27374585490,
  27299990628, 27224693901, 27148694059, 27071989783, 26994579682, 26916462293, 26837636250, 26758099937, 26677851658, 26596889638,
  26515212281, 26432817780, 26349703840, 26265868493, 26181309585, 26096024692, 26010011608, 25923267680, 25835790549, 25747577302,
  25658625211, 25568931347, 25478492644, 25387305938, 25295367901, 25202675036, 25109223727, 25015010204, 24920030537, 24824280644,
  24727756227, 24630452988, 24532366239, 24433491081, 24333822395, 24233354827, 24132082770, 24030000355, 23927101422, 23823379509,
  23718827825, 23613439312, 23507206413, 23400121155, 23292175110, 23183359349, 23073664391, 22963080148, 22851595852, 22739200005,
  22625880189, 22511622997, 22396413880, 22280236940, 22163074691, 22044907692, 21925714099, 21805469001, 21684142702, 21562340754,
  21440071080, 21317320301, 21194069433, 21070326417, 20946088372, 20821445994, 20696224982, 20570505623, 20444284904, 20317559773,
  20190327135, 20062583851, 19934326739, 19805552574, 19676252180, 19546428145, 19416077101, 19285195630, 19153780265, 19021827486,
  18889327532, 18756282975, 18622690134, 18488545283, 18353844614, 18218577804, 18082747414, 17946349478, 17809379942, 17671834697,
  17533709568, 17395000311, 17255702611, 17115805153, 16975310410, 16834213844, 16692510836, 16550196687, 16407266614, 16263803524,
  16119875795, 15975302089, 15830092018, 15684225303, 15537696444, 15390515228, 15242660566, 15094126666, 14945002644, 14795187308,
  14644674477, 14493457875, 14341531064, 14188887489, 14035520473, 13881440312, 13726622845, 13571060950, 13414747311, 13257692483,
  13099870786, 12941274429, 12781914121, 12621762924, 12460870031, 12299188583, 12136690324, 11973366249, 11809207080, 11644203321,
  11478366082, 11311664452, 11144088149, 10975626633, 10806269023, 10636026631, 10464865443, 10292773602, 10119738920, 9945783139,
  9770877109, 9594955447, 9418058702, 9240160400, 9061223427, 8881273642, 8700250885, 8518190580, 8335018332, 8150755342,
  7965372818, 7778849936, 7591170789, 7402311102, 7212245397, 7020954778, 6828415610, 6634603393, 6439494403, 6243056329,
  6045285135, 5846125490, 5645545565, 5443511802, 5239988467, 5034937365, 4828318716, 4620088966, 4410202688, 4198610545,
  3985271089, 3770112457, 3553072851, 3334085242, 3113076109, 2889964761, 2664662774, 2437071586, 2207085637, 1974573832,
  1739395206, 1501387657, 1260361599, 1016094512, 768314734, 516690488, 260801307, 0]

private def c169_out : List Nat :=
[0, 201673850, 402688110, 603042432, 802736471, 1001769883, 1200142326, 1397853460, 1594902948, 1791290455,
  1987015646, 2182078189, 2376477754, 2570214012, 2763286636, 2955695301, 3147439684, 3338519462, 3528934314, 3718683921,
  3907767965, 4096186130, 4283938100, 4471023561, 4657442199, 4843193703, 5028277762, 5212694065, 5396442303, 5579522168,
  5761933351, 5943675545, 6124748443, 6305151738, 6484885124, 6663948296, 6842340949, 7020062780, 7197113486, 7373492766,
  7549200320, 7724235848, 7898599053, 8072289638, 8245307308, 8417651770, 8589322733, 8760319906, 8930643001, 9100291731,
  9269265811, 9437564959, 9605188894, 9772137337, 9938410011, 10104006641, 10268926955, 10433170682, 10596737554, 10759627305,
  10921839672, 11083374392, 11244231207, 11404409860, 11563910097, 11722731665, 11880874315, 12038337800, 12195121875, 12351226298,
  12506650829, 12661395231, 12815459269, 12968842710, 13121545325, 13273566887, 13424907171, 13575565955, 13725543019, 13874838146,
  14023451122, 14171381735, 14318629775, 14465195035, 14611077310, 14756276399, 14900792101, 15044624219, 15187772557, 15330236923,
  15472017126, 15613112978, 15753524292, 15893250885, 16032292574, 16170649179, 16308320523, 16445306429, 16581606723, 16717221232,
  16852149787, 16986392218, 17119948358, 17252818042, 17385001106, 17516497387, 17647306724, 17777428958, 17906863930, 18035611482,
  18163671458, 18291043703, 18417728063, 18543724384, 18669032514, 18793652300, 18917583591, 19040826236, 19163380084, 19285244985,
  19406420788, 19526907344, 19646704501, 19765812109, 19884230018, 20001958075, 20118996129, 20235344027, 20351001616, 20465968741,
  20580245246, 20693830974, 20806725766, 20918929463, 21030441902, 21141262919, 21251392348, 21360830020, 21469575764, 21577629406,
  21684990769, 21791659673, 21897635933, 22002919363, 22107509771, 22211406960, 22314610731, 22417120878, 22518937191, 22620059453,
  22720487443, 22820220931, 22919259683, 23017603456, 23115252000, 23212205057, 23308462359, 23404023629, 23498888580, 23593056913,
  23686528318, 23779302472, 23871379065, 23962757802, 24053438403, 24143420599, 24232704136, 24321288771, 24409174279, 24496360443,
  24582847058, 24668633932, 24753720882, 24838107738, 24921794341, 25004780542, 25087066203, 25168651195, 25249535399, 25329718706,
  25409201016, 25487982238, 25566062289, 25643441096, 25720118592, 25796094719, 25871369426, 25945942670, 26019814414, 26092984629,
  26165453291, 26237220383, 26308285894, 26378649818, 26448312156, 26517272912, 26585532097, 26653089724, 26719945813, 26786100386,
  26851553469, 26916305093, 26980355295, 27043704123, 27106351626, 27168297855, 27229542864, 27290086707, 27349929440, 27409071119,
  27467511800, 27525251544, 27582290411, 27638628461, 27694265752, 27749202342, 27803438287, 27856973641, 27909808457, 27961942785,
  28013376673, 28064110166, 28114143306, 28163476131, 28212108677, 28260040975, 28307273052, 28353804932, 28399636636, 28444768178,
  28489199567, 28532930806, 28575961890, 28618292810, 28659923548, 28700854079, 28741084369, 28780614377, 28819444054, 28857573340,
  28895002167, 28931730457, 28967758121, 29003085063, 29037711171, 29071636324, 29104860387, 29137383214, 29169204645, 29200324506,
  29230742610, 29260458753, 29289472717, 29317784268, 29345393155, 29372299109, 29398501844, 29424001055, 29448796417, 29472887584,
  29496274190, 29518955846, 29540932141, 29562202640, 29582766883, 29602624384, 29621774629, 29640217077, 29657951155, 29674976259,
  29691291754, 29706896968, 29721791195, 29735973690, 29749443667, 29762200300, 29774242716, 29785569995, 29796181166, 29806075204,
  29815251027, 29823707491, 29831443385, 29838457427, 29844748255, 29850314422, 29855154385, 29859266496, 29862648987, 29865299954,
  29867217328, 29868402635, 29868857439, 29868583216, 29867581321, 29865853147, 29863400062, 29860223964, 29856325706, 29851706614,
  29846367985, 29840311093, 29833537185, 29826047482, 29817843179, 29808925444, 29799295386, 29788954121, 29777902739, 29766142303,
  29753673850, 29740498389, 29726616866, 29712030236, 29696739427, 29680745340, 29664048847, 29646650755, 29628551880, 29609753010,
  29590254906, 29570058298, 29549163888, 29527572349, 29505284324, 29482300385, 29458621116, 29434247070, 29409178770, 29383416707,
  29356961342, 29329813624, 29301974900, 29273445436, 29244225555, 29214315456, 29183715305, 29152425325, 29120445613, 29087776231,
  29054417769, 29020370213, 28985633513, 28950207583, 28914092299, 28877287498, 28839792980, 28801608606, 28762734095, 28723169126,
  28682913337, 28641966429, 28600327955, 28557997422, 28514974405, 28471258322, 28426848885, 28381745531, 28335947532, 28289454113,
  28242264447, 28194377656, 28145792933, 28096509294, 28046525698, 27995841049, 27944454194, 27892364051, 27839569346, 27786068741,
  27731860834, 27676944359, 27621317887, 27564979609, 27507927967, 27450161256, 27391677561, 27332475132, 27272551873, 27211905909,
  27150534938, 27088436795, 27025609159, 26962049598, 26897755602, 26832724531, 26766953610, 26700439969, 26633180615, 26565172427,
  26496412163, 26426896409, 26356621747, 26285584452, 26213780633, 26141206222, 26067856966, 25993728409, 25918815887, 25843114506,
  25766619131, 25689324367, 25611224605, 25532313844, 25452585752, 25372033639, 25290650420, 25208428573, 25125360098, 25041436459,
  24956648546, 24870986527, 24784439794, 24696996843, 24608645116, 24519370813, 24429158608, 24337991302, 24245849311, 24152709336,
  24059179819, 23965320600, 23871158925, 23776600373, 23681643141, 23586281140, 23490516795, 23394348247, 23297773616, 23200791001,
  23103394095, 23005585349, 22907362803, 22808724474, 22709668361, 22610187919, 22510276517, 22409941199, 22309189091, 22207999581,
  22106365811, 22004304329, 21901808242, 21798880090, 21695541563, 21591756885, 21487518912, 21382830135, 21277697983, 21172110250,
  21066064506, 20959558282, 20852589101, 20745154444, 20637256864, 20528893813, 20420057537, 20310745380, 20200959930, 20090698498,
  19979969004, 19868758067, 19757046699, 19644842840, 19532143606, 19419039689, 19305356786, 19191175180, 19076491857, 18961303760,
  18845607792, 18729400811, 18612679632, 18495441025, 18377675813, 18259386579, 18140569952, 18021222511, 17901340786, 17780921253,
  17659954147, 17538442036, 17416381235, 17293768015, 17170598564, 17046862555, 16922562544, 16797694562, 16672254550, 16546238395,
  16419641917, 16292460869, 16164690929, 16036320779, 15907352887, 15777782710, 15647605624, 15516816924, 15385411824, 15253473224,
  15121069496, 14988019297, 14854332233, 14719988020, 14584981151, 14449321407, 14312987694, 14175974212, 14038370071, 13900074072,
  13761080027, 13621381652, 13480972504, 13339846018, 13197995510, 13055431269, 12912129125, 12768081948, 12623282413, 12477741066,
  12331432217, 12184348067, 12036499315, 11887859013, 11738476343, 11588304436, 11437315025, 11285499094, 11132847353, 10979350293,
  10825019013, 10669822587, 10513750721, 10356792860, 10198938110, 10040197767, 9880537801, 9719946340, 9558411179, 9395954042,
  9232545760, 9068120932, 8902720086, 8736316728, 8568873723, 8400416906, 8230886094, 8060316686, 7888634260, 7715859990,
  7541965055, 7366928602, 7190734689, 7013359008, 6834776046, 6654966867, 6473907796, 6291574290, 6107942578, 5922980301,
  5736683369, 5548996394, 5359887486, 5169323021, 4977267193, 4783681730, 4588526767, 4391758656, 4193331869, 3993196954,
  3791312339, 3587606021, 3382016042, 3174475195, 2964909754, 2753238793, 2539373611, 2323215322, 2104657974, 1883569995,
  1659809824, 1433214590, 1203593685, 970723155, 734329192, 494076435, 249537256, 0]

private def c170_out : List Nat :=
[0, 178856185, 357107037, 534752531, 711792641, 888227343, 1064056614, 1239280431, 1413898771, 1587911613,
  1761318936, 1934120719, 2106316941, 2277907583, 2448892626, 2619272050, 2789045837, 2958213968, 3126776425, 3294733190,
  3462084245, 3628829572, 3794969154, 3960502973, 4125431011, 4289753250, 4453469672, 4616580258, 4779084991, 4940983851,
  5102276819, 5262963876, 5423045001, 5582520174, 5741389373, 5899652576, 6057309761, 6214360904, 6370805980, 6526644964,
  6681877830, 6836504550, 6990525095, 7143939435, 7296747539, 7448949374, 7600544905, 7751534097, 7901916912, 8051693310,
  8200863250, 8349426688, 8497383579, 8644733874, 8791477524, 8937614476, 9083144675, 9228068063, 9372384579, 9516094159,
  9659196736, 9801692240, 9943580597, 10084861731, 10225535559, 10365601997, 10505060956, 10643912342, 10782156057, 10919791998,
  11056820056, 11193240119, 11329052067, 11464255775, 11598851112, 11732837940, 11866216114, 11998985482, 12131145883, 12262697148,
  12393639098, 12523971565, 12653694390, 12782807426, 12911310537, 13039203597, 13166486489, 13293159104, 13419221341, 13544673108,
  13669514321, 13793744905, 13917364791, 14040373918, 14162772233, 14284559691, 14405736253, 14526301888, 14646256570, 14765600282,
  14884333012, 15002454754, 15119965510, 15236865286, 15353154096, 15468831959, 15583898900, 15698354951, 15812200148, 15925434532,
  16038058150, 16150071053, 16261473298, 16372264945, 16482446060, 16592016712, 16700976975, 16809326926, 16917066647, 17024196223,
  17130715744, 17236625302, 17341924994, 17446614919, 17550695180, 17654165882, 17757027133, 17859279047, 17960921738, 18061955321,
  18162379915, 18262195641, 18361402621, 18460000980, 18557990844, 18655372341, 18752145601, 18848310754, 18943867933, 19038817271,
  19133158902, 19226892960, 19320019582, 19412538903, 19504451060, 19595756190, 19686454430, 19776545917, 19866030787, 19954909176,
  20043181221, 20130847057, 20217906818, 20304360639, 20390208652, 20475450989, 20560087780, 20644119154, 20727545238, 20810366158,
  20892582037, 20974193001, 21055199177, 21135600690, 21215397663, 21294590216, 21373178464, 21451162520, 21528542494, 21605318490,
  21681490613, 21757058963, 21832023636, 21906384723, 21980142310, 22053296479, 22125847306, 22197794863, 22269139216, 22339880425,
  22410018544, 22479553623, 22548485704, 22616814824, 22684541013, 22751664295, 22818184688, 22884102204, 22949416846, 23014128611,
  23078237488, 23141743456, 23204646488, 23266946547, 23328643588, 23389737556, 23450228387, 23510116008, 23569400335, 23628081274,
  23686158721, 23743632562, 23800502672, 23856768914, 23912431138, 23967489183, 24021942875, 24075792028, 24129036442, 24181675903,
  24233710183, 24285139041, 24335962218, 24386179442, 24435790425, 24484794861, 24533192427, 24580982784, 24628165573, 24674740417,
  24720706920, 24766064665, 24810813214, 24854952108, 24898480866, 24941398982, 24983705926, 25025401142, 25066484049, 25106954036,
  25146810464, 25186052665, 25224679937, 25262691546, 25300086722, 25336864659, 25373024510, 25408565388, 25443486362, 25477786453,
  25511464632, 25544519817, 25576950866, 25608756576, 25639935674, 25670486812, 25700408556, 25729699378, 25758357642, 25786381579,
  25813772639, 25840532254, 25866662198, 25892164397, 25917040208, 25941290971, 25964917982, 25987922543, 26010305938, 26032069432,
  26053214272, 26073741660, 26093652805, 26112948898, 26131631112, 26149700599, 26167158469, 26184005783, 26200243640, 26215873173,
  26230895387, 26245311242, 26259121788, 26272328030, 26284930980, 26296931774, 26308331329, 26319130516, 26329330214, 26338931341,
  26347934739, 26356341230, 26364151616, 26371366680, 26377987186, 26384013909, 26389447603, 26394288973, 26398538704, 26402197492,
  26405266013, 26407744986, 26409635047, 26410936717, 26411650559, 26411777118, 26411317467, 26410271649, 26408640179, 26406423550,
  26403622235, 26400236686, 26396267334, 26391714588, 26386578837, 26380860412, 26374559658, 26367676898, 26360212433, 26352166542,
  26343539482, 26334331450, 26324542658, 26314173295, 26303223526, 26291693494, 26279583279, 26266892976, 26253622657, 26239772368,
  26225342132, 26210331947, 26194741785, 26178571595, 26161821257, 26144490668, 26126579698, 26108088192, 26089015966, 26069362811,
  26049129005, 26028315229, 26006921090, 25984946257, 25962390280, 25939252679, 25915533036, 25891230809, 25866345427, 25840876846,
  25814824426, 25788187496, 25760965351, 25733157252, 25704762427, 25675780067, 25646209431, 25616049638, 25585299772, 25553958878,
  25522026068, 25489500310, 25456380532, 25422665730, 25388354747, 25353446724, 25317940531, 25281834877, 25245128426, 25207819797,
  25169907558, 25131390354, 25092266654, 25052534875, 25012193383, 24971240489, 24929674580, 24887493852, 24844696443, 24801280429,
  24757244025, 24712585286, 24667301893, 24621391779, 24574852733, 24527682339, 24479878348, 24431438169, 24382359435, 24332639355,
  24282275279, 24231264403, 24179603817, 24127290535, 24074321444, 24020693300, 23966402767, 23911446388, 23855820584, 23799521657,
  23742545739, 23684888961, 23626547152, 23567515977, 23507790929, 23447367317, 23386240252, 23324404640, 23261855159, 23198586252,
  23134592103, 23069866686, 23004403587, 22938196064, 22871237021, 22803518969, 22735033987, 22665773680, 22595729119, 22524890806,
  22453248524, 22380791283, 22307507200, 22233383341, 22158405530, 22082558064, 22005823361, 21928181425, 21849608192, 21770647158,
  21691296583, 21611616306, 21531633573, 21451253963, 21370475672, 21289292613, 21207707210, 21125717604, 21043321914, 20960518241,
  20877300277, 20793670473, 20709626868, 20625167481, 20540290310, 20454988809, 20369256349, 20283099972, 20196526805, 20109516237,
  20022061409, 19934178868, 19845861723, 19757112513, 19667952927, 19578347190, 19488288158, 19397778323, 19306825112, 19215416320,
  19123549517, 19031222235, 18938431996, 18845176280, 18751457642, 18657273532, 18562616197, 18467482981, 18371876472, 18275793981,
  18179243429, 18082211433, 17984679007, 17886654089, 17788133796, 17689208821, 17589704860, 17489702196, 17389197814, 17288188659,
  17186671632, 17084643592, 16982101354, 16879041689, 16775455418, 16671345126, 16566707441, 16461538942, 16355836158, 16249595567,
  16142807402, 16035474233, 15927592374, 15819158096, 15710167586, 15600610519, 15490489450, 15379800410, 15268539339, 15156702125,
  15044284589, 14931282482, 14817691484, 14703500276, 14588711326, 14473320091, 14357321947, 14240712189, 14123486030, 14005726371,
  13887501585, 13768630327, 13649122205, 13528956933, 13408129005, 13286648203, 13164493431, 13041658890, 12918233690, 12794116632,
  12669301528, 12543782095, 12417551888, 12290604344, 12162932778, 12034547479, 11905424277, 11775556041, 11644935447, 11513573041,
  11381443134, 11248537926, 11114868116, 10980406755, 10845203027, 10709210062, 10572399593, 10434762603, 10296289803, 10156971685,
  10016819346, 9875801862, 9733908938, 9591130019, 9447454211, 9302892809, 9157411785, 9010999266, 8863643046, 8715364850,
  8566135509, 8415889622, 8264667717, 8112443301, 7959179237, 7804901362, 7649549492, 7493159026, 7335655542, 7177060214,
  7017344221, 6856486710, 6694471738, 6531274998, 6366870977, 6201240739, 6034360609, 5866206045, 5696753275, 5525969939,
  5353851948, 5180343915, 5005413949, 4829028426, 4651151540, 4471745018, 4290768996, 4108179826, 3923931980, 3737976007,
  3550270334, 3360742957, 3169331920, 2975970015, 2780583516, 2583091497, 2383405257, 2181425909, 1977047503, 1770138466,
  1560557236, 1348140943, 1132698979, 914007391, 691792369, 465718553, 235358315, 0]

private def c171_out : List Nat :=
[0, 176524844, 352452529, 527783061, 702516445, 876652687, 1050191794, 1223133772, 1395478628, 1567226369,
  1738377002, 1908930534, 2078886972, 2248246324, 2417008596, 2585173796, 2752741931, 2919713007, 3086087032, 3251864012,
  3417043953, 3581626861, 3745612741, 3909001598, 4071793437, 4233988262, 4395586077, 4556586884, 4716990685, 4876797482,
  5036007275, 5194620063, 5352635846, 5510054621, 5666876384, 5823101131, 5978728857, 6133759554, 6288193213, 6442029825,
  6595269379, 6747911861, 6899957257, 7051405550, 7202256722, 7352510753, 7502167620, 7651227299, 7799689763, 7947554983,
  8094822928, 8241493564, 8387566854, 8533042758, 8677921234, 8822202236, 8965885716, 9108971621, 9251459896, 9393350482,
  9534643316, 9675338330, 9815435454, 9954934612, 10093835724, 10232138706, 10369843467, 10506949913, 10643457943, 10779367451,
  10914678324, 11049390444, 11183503685, 11317017915, 11449932993, 11582248771, 11713965091, 11845081788, 11975598703, 12105515689,
  12234832607, 12363549328, 12491665735, 12619181720, 12746097182, 12872412030, 12998126179, 13123239552, 13247752079, 13371663699,
  13494974357, 13617684006, 13739792604, 13861300118, 13982206521, 14102511792, 14222215916, 14341318884, 14459820695, 14577721352,
  14695020863, 14811719244, 14927816514, 15043312699, 15158207831, 15272501947, 15386195088, 15499287301, 15611778636, 15723669149,
  15834958899, 15945647951, 16055736371, 16165224231, 16274111607, 16382398578, 16490085226, 16597171637, 16703657900, 16809544108,
  16914830356, 17019516743, 17123603370, 17227090341, 17329977761, 17432265742, 17533954394, 17635043831, 17735534167, 17835425518,
  17934718004, 18033411744, 18131506860, 18229003475, 18325901713, 18422201698, 18517903557, 18613007417, 18707513406, 18801421651,
  18894732281, 18987445425, 19079561211, 19171079769, 19262001227, 19352325713, 19442053355, 19531184281, 19619718618, 19707656491,
  19794998026, 19881743346, 19967892575, 20053445834, 20138403242, 20222764918, 20306530978, 20389701537, 20472276707, 20554256601,
  20635641336, 20716431025, 20796625779, 20876225705, 20955230906, 21033641483, 21111457532, 21188679145, 21265306414, 21341339427,
  21416778265, 21491623007, 21565873725, 21639530487, 21712593356, 21785062389, 21856937639, 21928219152, 21998906968, 22069001122,
  22138501643, 22207408553, 22275721867, 22343441595, 22410567740, 22477100299, 22543039262, 22608384610, 22673136317, 22737294347,
  22800858658, 22863829199, 22926205909, 22987988719, 23049177549, 23109772310, 23169772905, 23229179224, 23287991148, 23346208547,
  23403831282, 23460859199, 23517292135, 23573129913, 23628372345, 23683019228, 23737070348, 23790525476, 23843384370, 23895646772,
  23947312411, 23998380998, 24048852231, 24098725789, 24148001336, 24196678517, 24244756960, 24292236273, 24339116046, 24385395848,
  24431075227, 24476153711, 24520630805, 24564505990, 24607778722, 24650448433, 24692514529, 24733976386, 24774833354, 24815084751,
  24854729864, 24893767947, 24932198220, 24970019865, 25007232025, 25043833803, 25079824257, 25115202399, 25149967192, 25184117545,
  25217652309, 25250570272, 25282870156, 25314550606, 25345610184, 25376047357, 25405860487, 25435047803, 25463610708, 25491550585,
  25518868800, 25545567060, 25571647222, 25597110579, 25621958407, 25646191939, 25669812414, 25692821053, 25715219060, 25737007620,
  25758187874, 25778760971, 25798728041, 25818090197, 25836848534, 25855004101, 25872557903, 25889510980, 25905864408, 25921619135,
  25936776065, 25951336192, 25965300465, 25978669841, 25991445400, 26003628005, 26015218473, 26026217630, 26036626342, 26046445397,
  26055675565, 26064317597, 26072372225, 26079840163, 26086722133, 26093018841, 26098730942, 26103859071, 26108403876, 26112365984,
  26115746066, 26118544710, 26120762390, 26122399623, 26123456907, 26123935267, 26123834702, 26123155682, 26121898655, 26120064049,
  26117652272, 26114663711, 26111098732, 26106957680, 26102240845, 26096948528, 26091081012, 26084638555, 26077621396, 26070029750,
  26061863775, 26053123642, 26043809500, 26033921475, 26023459671, 26012424130, 26000814908, 25988632039, 25975875533, 25962545375,
  25948641526, 25934163922, 25919112475, 25903487030, 25887287449, 25870513567, 25853165193, 25835242111, 25816744076, 25797671331,
  25778024517, 25757803210, 25737007046, 25715635543, 25693688191, 25671164539, 25648064016, 25624386020, 25600130475, 25575296711,
  25549884029, 25523891694, 25497318940, 25470164966, 25442428937, 25414110083, 25385207497, 25355720236, 25325647319, 25294987833,
  25263740720, 25231904883, 25199479293, 25166462770, 25132854428, 25098653113, 25063857511, 25028466265, 24992477970, 24955891174,
  24918704499, 24880916394, 24842525256, 24803529430, 24763927208, 24723716957, 24682896854, 24641465019, 24599419510, 24556758525,
  24513480100, 24469581902, 24425061847, 24379917709, 24334147058, 24287747629, 24240716819, 24193052246, 24144751107, 24095810740,
  24046228330, 23996000955, 23945125619, 23893599200, 23841418445, 23788580010, 23735080432, 23680916124, 23626083382, 23570578333,
  23514397105, 23457535522, 23399989248, 23341753775, 23282824412, 23223196271, 23162864261, 23101823064, 23040067127, 22977590641,
  22914387588, 22850451564, 22785775839, 22720353331, 22654176566, 22587237643, 22519528187, 22451039295, 22381761494, 22311684599,
  22240797657, 22169088825, 22096545216, 22023152707, 21948895658, 21873756559, 21797715502, 21720748532, 21643395492, 21565654652,
  21487524271, 21409064187, 21330301647, 21251142230, 21171584133, 21091621267, 21011256057, 20930486644, 20849311148, 20767727668,
  20685729897, 20603320286, 20520496875, 20437257681, 20353600703, 20269519396, 20185007129, 20100070946, 20014717973, 19928927598,
  19842692963, 19756030616, 19668933664, 19581404647, 19493465255, 19405079712, 19316240874, 19226951232, 19137218215, 19047029617,
  18956383008, 18865275919, 18773705873, 18681670351, 18589171906, 18496207990, 18402770849, 18308857827, 18214471512, 18119609215,
  18024278857, 17928467055, 17832154822, 17735350098, 17638049999, 17540345217, 17442061449, 17343278978, 17243994790, 17144205828,
  17043908995, 16943101149, 16841779105, 16739939633, 16637573556, 16534683457, 16431265965, 16327317659, 16222835069, 16117814671,
  16012246700, 15906133724, 15799472058, 15692257973, 15584487657, 15476150783, 15367249907, 15257781060, 15147740183, 15037123163,
  14925925820, 14814143907, 14701773102, 14588802087, 14475233330, 14361062288, 14246284337, 14130894772, 14014888807, 13898349342,
  13781344750, 13663693686, 13545405757, 13426460679, 13306852945, 13186592336, 13065657758, 12944043411, 12821838405, 12698941541,
  12575346631, 12451047391, 12326037378, 12200310027, 12073858654, 11946693548, 11818790539, 11690142497, 11560742097, 11430599885,
  11299690171, 11168005156, 11035555539, 10902314372, 10768330837, 10633558065, 10497967789, 10361550993, 10224298387, 10086200462,
  9947268317, 9807471026, 9666798295, 9525239569, 9382783954, 9239442746, 9095181915, 8949989589, 8803853563, 8656795561,
  8508786414, 8359760721, 8209759010, 8058754787, 7906710917, 7753653235, 7599521558, 7444351285, 7288067994, 7130692859,
  6972197059, 6812559741, 6651764963, 6489788417, 6326604590, 6162194546, 5996534610, 5829600239, 5661367663, 5491804521,
  5320906724, 5148618884, 4974909111, 4799743781, 4623087088, 4444900760, 4265144932, 4083775956, 3900748304, 3716012524,
  3529527044, 3341219861, 3151029017, 2958887305, 2764720999, 2568449173, 2369983126, 2169223972, 1966065759, 1760376915,
  1552015879, 1340819780, 1126598010, 909126615, 688131787, 463278165, 234138121, 0]

private def c172_m0 : List Nat :=
[0, 174845593, 349099759, 522762524, 695833913, 868313952, 1040202666, 1211500080, 1382206220, 1552321111,
  1721844778, 1890777246, 2059118540, 2226868684, 2394027702, 2560595618, 2726572455, 2891958236, 3056752984, 3220956720,
  3384569466, 3547591243, 3710022071, 3871861968, 4033110954, 4193769046, 4353836260, 4513312612, 4672198118, 4830492790,
  4988196641, 5145309683, 5301831925, 5457763376, 5613104043, 5767853931, 5922013045, 6075581387, 6228558958, 6380945757,
  6532741781, 6683947024, 6834561480, 6984585139, 7134017990, 7282860019, 7431111209, 7578771541, 7725840994, 7872319544,
  8018207163, 8163503820, 8308209483, 8452324114, 8595847673, 8738780116, 8881121396, 9022871461, 9164030255, 9304597719,
  9444573788, 9583958394, 9722751462, 9860952914, 9998562666, 10135580629, 10272006706, 10407840796, 10543082791, 10677732577,
  10811790031, 10945255023, 11078127416, 11210407062, 11342093806, 11473187501, 11603688008, 11733595198, 11862908949, 11991629150,
  12119755700, 12247288508, 12374227489, 12500572566, 12626323669, 12751480735, 12876043709, 13000012542, 13123387193, 13246167626,
  13368353812, 13489945729, 13610943361, 13731346697, 13851155733, 13970370470, 14088990915, 14207017081, 14324448984, 14441286648,
  14557530101, 14673179375, 14788234510, 14902695549, 15016562539, 15129835533, 15242514587, 15354599761, 15466091120, 15576988732,
  15687292669, 15797003006, 15906119822, 16014643199, 16122573222, 16229909980, 16336653564, 16442804068, 16548361590, 16653326230,
  16757698090, 16861477274, 16964663888, 17067258043, 17169259851, 17270669423, 17371486874, 17471712320, 17571345878, 17670387666,
  17768837805, 17866696416, 17963963620, 18060639541, 18156724301, 18252218025, 18347120838, 18441432864, 18535154228, 18628285055,
  18720825470, 18812775598, 18904135564, 18994905491, 19085085503, 19174675722, 19263676270, 19352087268, 19439908836, 19527141092,
  19613784154, 19699838137, 19785303154, 19870179318, 19954466739, 20038165525, 20121275782, 20203797616, 20285731137, 20367076451,
  20447833661, 20528002867, 20607584166, 20686577650, 20764983408, 20842801524, 20920032083, 20996675163, 21072730839, 21148199180,
  21223080251, 21297374112, 21371080817, 21444200415, 21516732950, 21588678459, 21660036975, 21730808523, 21800993123, 21870590789,
  21939601527, 22008025337, 22075862214, 22143112146, 22209775114, 22275851090, 22341340038, 22406241914, 22470556666, 22534284234,
  22597424548, 22659977529, 22721943089, 22783321130, 22844111545, 22904314215, 22963929012, 23022955797, 23081394421, 23139244723,
  23196506529, 23253179654, 23309263900, 23364759056, 23419664899, 23473981191, 23527707681, 23580844103, 23633390176, 23685345605,
  23736710077, 23787483264, 23837664822, 23887254387, 23936251579, 23984655999, 24032467228, 24079684828, 24126308340, 24172337284,
  24217771157, 24262609434, 24306851565, 24350496974, 24393545061, 24435995196, 24477846723, 24519098954, 24559751171, 24599802623,
  24639252524, 24678100052, 24716344347, 24753984507, 24791019586, 24827448595, 24863270492, 24898484185, 24933088524, 24967082297,
  25000464224, 25033232951, 25065387042, 25096924967, 25127845090, 25158145646, 25187828003, 25216893510, 25245343499, 25273179284,
  25300402518, 25327015005, 25353017988, 25378412693, 25403200303, 25427382008, 25450958981, 25473932377, 25496303333, 25518072943,
  25539242309, 25559812515, 25579784627, 25599159693, 25617938717, 25636122660, 25653712516, 25670709316, 25687113965, 25702927323,
  25718150341, 25732783924, 25746828988, 25760286568, 25773157486, 25785442517, 25797142446, 25808258098, 25818790221, 25828739544,
  25838106779, 25846892618, 25855097735, 25862722815, 25869768525, 25876235481, 25882124281, 25887435536, 25892169835, 25896327812,
  25899910018, 25902916891, 25905348913, 25907206546, 25908490777, 25909201573, 25909339369, 25908904579, 25907897598, 25906318799,
  25904168536, 25901447142, 25898154929, 25894292154, 25889859088, 25884855980, 25879283058, 25873140529, 25866428577, 25859147330,
  25851296929, 25842877493, 25833889118, 25824331879, 25814205788, 25803510874, 25792247142, 25780414573, 25768013125, 25755042731,
  25741503301, 25727394719, 25712716804, 25697469391, 25681652290, 25665265284, 25648308131, 25630780562, 25612682791, 25594015429,
  25574778030, 25554970204, 25534591448, 25513641228, 25492119071, 25470024384, 25447356543, 25424115447, 25400300406, 25375910698,
  25350945570, 25325404234, 25299285870, 25272589624, 25245314706, 25217460190, 25189025114, 25160008479, 25130409353, 25100226661,
  25069459289, 25038106190, 25006166167, 24973638317, 24940521469, 24906814294, 24872515419, 24837623425, 24802136845, 24766054286,
  24729374184, 24692094922, 24654214833, 24615732196, 24576645365, 24536952506, 24496651727, 24455741076, 24414218738, 24372082740,
  24329330739, 24285960642, 24241970214, 24197357018, 24152118779, 24106252888, 24059756955, 24012628173, 23964863872, 23916461233,
  23867417329, 23817729160, 23767393600, 23716407395, 23664767198, 23612469544, 23559510847, 23505887402, 23451595338, 23396630782,
  23340989563, 23284667348, 23227659634, 23169961735, 23111568771, 23052475658, 22992677088, 22932167518, 22870941152, 22808991984,
  22746313626, 22682899365, 22618742137, 22553834492, 22488168550, 22421735964, 22354527858, 22286534794, 22217746622, 22148152428,
  22077740417, 22006497751, 21934410367, 21861462691, 21787637290, 21712914346, 21637270018, 21561241326, 21484826564, 21408024001,
  21330831897, 21253310091, 21175485829, 21097264690, 21018644871, 20939620283, 20860193351, 20780362216, 20700124998, 20619479796,
  20538420303, 20456948970, 20375063836, 20292762920, 20210044220, 20126901190, 20043327201, 19959329295, 19874914599, 19790062502,
  19704766145, 19619042075, 19532883401, 19446292662, 19359291547, 19271844281, 19183943720, 19095592356, 19006797616, 18917547295,
  18827838963, 18737670152, 18647038384, 18555941139, 18464380972, 18372355333, 18279856469, 18186881724, 18093433686, 17999509667,
  17905117586, 17810244062, 17714870107, 17619003661, 17522641839, 17425875335, 17328529845, 17230685652, 17132339741, 17033489057,
  16934130501, 16834260932, 16733877165, 16632975971, 16531548172, 16429596351, 16327117137, 16224107109, 16120562797, 16016480677,
  15911850983, 15806676285, 15700952897, 15594677090, 15487845051, 15380446455, 15272483857, 15163953288, 15054850689, 14945171947,
  14834912882, 14724069246, 14612636719, 14500603982, 14387973503, 14274740739, 14160901066, 14046449779, 13931382091, 13815780903,
  13699714588, 13583001802, 13465652151, 13347645350, 13228975894, 13109653563, 12989657263, 12868981193, 12747714465, 12625755878,
  12503099245, 12379738283, 12255666547, 12130877474, 12005364379, 11879137551, 11752172820, 11624463056, 11496000934, 11366796999,
  11236825563, 11106078826, 10974567487, 10842264598, 10709219341, 10575384847, 10440732849, 10305254331, 10168940003, 10031780356,
  9893786488, 9754927475, 9615193022, 9474572574, 9333055237, 9190652307, 9047329754, 8903075706, 8757877957, 8611758232,
  8464687363, 8316599947, 8167536513, 8017470568, 7866364975, 7714245571, 7561052172, 7406820177, 7251475164, 7095038307,
  6937480785, 6778781745, 6618925245, 6457886977, 6295641427, 6132169661, 5967448003, 5801451910, 5634157611, 5465532747,
  5295573227, 5124223665, 4951452170, 4777225118, 4601506703, 4424258653, 4245441102, 4065010403, 3882921028, 3699123526,
  3513576324, 3326207418, 3136954852, 2945751418, 2752523390, 2557189842, 2359662073, 2159841197, 1957621262, 1752870696,
  1545447937, 1335190116, 1121906623, 905373506, 685316955, 461401610, 233199843, 0]

private def c172_out : List Nat :=
[0, 174841456, 349091500, 522750157, 695817453, 868293413, 1040178062, 1211471426, 1382173531, 1552284402,
  1721804063, 1890732540, 2059069858, 2226816041, 2393971113, 2560535098, 2726508020, 2891889901, 3056680764, 3220880631,
  3384489524, 3547507463, 3709934468, 3871770559, 4033015754, 4193670071, 4353733526, 4513206136, 4672087915, 4830378877,
  4988079034, 5145188397, 5301706977, 5457634782, 5612971820, 5767718096, 5921873614, 6075438377, 6228412385, 6380795638,
  6532588132, 6683789862, 6834400822, 6984421002, 7133850391, 7282688975, 7430936737, 7578593659, 7725659719, 7872134892,
  8018019152, 8163312468, 8308014806, 8452126130, 8595646399, 8738575570, 8880913595, 9022660423, 9163815998, 9304380260,
  9444353145, 9583734584, 9722524504, 9860722826, 9998329465, 10135344332, 10271767332, 10407598363, 10542837317, 10677484079,
  10811538528, 10945000533, 11077869957, 11210146653, 11341830465, 11472921246, 11603418858, 11733323170, 11862634062, 11991351422,
  12119475150, 12247005154, 12373941350, 12500283660, 12626032014, 12751186350, 12875746613, 12999712754, 13123084730, 13245862507,
  13368046056, 13489635355, 13610630387, 13731031142, 13850837615, 13970049808, 14088667728, 14206691387, 14324120803, 14440955998,
  14557197001, 14672843844, 14787896566, 14902355211, 15016219827, 15129490465, 15242167182, 15354250038, 15465739098, 15576634430,
  15686936105, 15796644199, 15905758791, 16014279963, 16122207800, 16229542391, 16336283827, 16442432202, 16547987613, 16652950161,
  16757319947, 16861097076, 16964281654, 17066873793, 17168873603, 17270281196, 17371096687, 17471320191, 17570951826, 17669991711,
  17768439965, 17866296710, 17963562067, 18060236159, 18156319109, 18251811042, 18346712082, 18441022354, 18534741983, 18627871094,
  18720409812, 18812358261, 18903716567, 18994484853, 19084663242, 19174251857, 19263250819, 19351660250, 19439480269, 19526710995,
  19613352545, 19699405034, 19784868576, 19869743284, 19954029267, 20037726633, 20120835488, 20203355939, 20285288095, 20366632063,
  20447387945, 20527555842, 20607135849, 20686128060, 20764532563, 20842349443, 20919578783, 20996220663, 21072275156, 21147742333,
  21222622258, 21296914991, 21370620586, 21443739092, 21516270553, 21588215006, 21659572483, 21730343011, 21800526609, 21870123290,
  21939133061, 22007555922, 22075391868, 22142640887, 22209302959, 22275378056, 22340866143, 22405767176, 22470081103, 22533807863,
  22596947387, 22659499595, 22721464399, 22782841702, 22843631396, 22903833363, 22963447474, 23022473590, 23080911563, 23138761230,
  23196022419, 23252694944, 23308778607, 23364273197, 23419178491, 23473494251, 23527220226, 23580356150, 23632901742, 23684856706,
  23736220731, 23786993488, 23837174632, 23886763800, 23935760612, 23984164668, 24031975550, 24079192819, 24125816017, 24171844663,
  24217278255, 24262116267, 24306358150, 24350003328, 24393051199, 24435501135, 24477352479, 24518604543, 24559256609, 24599307927,
  24638757710, 24677605136, 24715849345, 24753489434, 24790524459, 24826953429, 24862775304, 24897988991, 24932593339, 24966587137,
  24999969105, 25032737889, 25064892052, 25096430065, 25127350291, 25157650966, 25187333457, 25216399114, 25244849268, 25272685232,
  25299908661, 25326521358, 25352524566, 25377919510, 25402707374, 25426889348, 25450466605, 25473440299, 25495811568, 25517581505,
  25538751212, 25559321773, 25579294254, 25598669703, 25617449125, 25635633479, 25653223760, 25670220998, 25686626099, 25702439923,
  25717663420, 25732297496, 25746343065, 25759801164, 25772672613, 25784958189, 25796658676, 25807774899, 25818307605, 25828257524,
  25837625368, 25846411829, 25854617580, 25862243307, 25869289675, 25875757302, 25881646786, 25886958736, 25891693743, 25895852439,
  25899435377, 25902442994, 25904875772, 25906734172, 25908019182, 25908730769, 25908869367, 25908435391, 25907429234, 25905851271,
  25903701855, 25900981319, 25897689975, 25893828081, 25889395906, 25884393700, 25878821691, 25872680086, 25865969069, 25858688768,
  25850839323, 25842420854, 25833433457, 25823877205, 25813752113, 25803058208, 25791795495, 25779963956, 25767563547, 25754594203,
  25741055832, 25726948319, 25712271483, 25697025159, 25681209157, 25664823260, 25647867225, 25630340783, 25612244149, 25593577934,
  25574341691, 25554535031, 25534157450, 25513208415, 25491687452, 25469593968, 25446927339, 25423687464, 25399873653, 25375485184,
  25350521304, 25324981225, 25298864127, 25272169156, 25244895521, 25217042297, 25188608521, 25159593195, 25129995387, 25099814022,
  25069047984, 25037696228, 25005757556, 24973231065, 24940115584, 24906409785, 24872112294, 24837221692, 24801736512, 24765655361,
  24728976675, 24691698837, 24653820180, 24615338983, 24576253599, 24536562195, 24496262879, 24455353698, 24413832838, 24371698325,
  24328947817, 24285579221, 24241590301, 24196978620, 24151741904, 24105877543, 24059383147, 24012255909, 23964493160, 23916092079,
  23867049741, 23817363145, 23767029165, 23716044546, 23664405942, 23612109889, 23559152799, 23505530968, 23451240524, 23396277596,
  23340638011, 23284317437, 23227311370, 23169615125, 23111223821, 23052132375, 22992335478, 22931827588, 22870602908, 22808655433,
  22745978773, 22682566217, 22618410700, 22553504772, 22487840554, 22421409697, 22354203327, 22286212004, 22217425579, 22147833139,
  22077422887, 22006181987, 21934096374, 21861150475, 21787326857, 21712605702, 21636963169, 21560936271, 21484523304, 21407722536,
  21330532227, 21253012216, 21175189748, 21096970403, 21018352378, 20939329584, 20859904447, 20780075107, 20699839683, 20619196276,
  20538138577, 20456669038, 20374785699, 20292486577, 20209769671, 20126628436, 20043056241, 19959060130, 19874647229, 19789796926,
  19704502363, 19618780088, 19532623208, 19446034263, 19359034943, 19271589472, 19183690706, 19095341136, 19006548191, 18917299665,
  18827593128, 18737426111, 18646796138, 18555700688, 18464142315, 18372118471, 18279621402, 18186648452, 18093202209, 17999279984,
  17904889698, 17810017968, 17714645808, 17618781156, 17522421129, 17425656419, 17328312723, 17230470324, 17132126208, 17033277318,
  16933920557, 16834052783, 16733670811, 16632771412, 16531345407, 16429395380, 16326917960, 16223909727, 16120367209, 16016286883,
  15911658984, 15806486080, 15700764486, 15594490473, 15487660229, 15380263427, 15272302623, 15163773848, 15054673043, 14944996095,
  14834738824, 14723896983, 14612466251, 14500435308, 14387806623, 14274575653, 14160737774, 14046288281, 13931222388, 13815622995,
  13699558475, 13582847483, 13465499626, 13347494620, 13228826958, 13109506421, 12989511915, 12868837640, 12747572706, 12625615914,
  12502961076, 12379601909, 12255531968, 12130744690, 12005233389, 11879008356, 11752045419, 11624337449, 11495877121, 11366674981,
  11236705339, 11105960397, 10974450852, 10842149757, 10709106295, 10575273595, 10440623392, 10305146668, 10168834134, 10031676282,
  9893684209, 9754826990, 9615094331, 9474475678, 9332960135, 9190558999, 9047238240, 8902985986, 8757790032, 8611672102,
  8464603027, 8316517406, 8167455767, 8017391616, 7866287818, 7714170208, 7560978603, 7406748402, 7251405183, 7094970120,
  6937414392, 6778717146, 6618862440, 6457825966, 6295582211, 6132112239, 5967392375, 5801398076, 5634105572, 5465482502,
  5295524777, 5124177009, 4951407308, 4777182050, 4601465429, 4424219173, 4245403417, 4064974513, 3882886933, 3699091225,
  3513545817, 3326178706, 3136927934, 2945726295, 2752500061, 2557168308, 2359642333, 2159823251, 1957605110, 1752856339,
  1545435375, 1335179348, 1121897650, 905366327, 685311571, 461398021, 233198049, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 587 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 457 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100946112 101728640 1000000 tailC_130_1024 457 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 310034490624 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    310034490624 * 782528 ^ 100 ≤ 7 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 587, (runPrimalTours 587 130 1024 100 (gsInitList180 587)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 587) (b := 130) (epsP := 1024) (s_sub_b := 457) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100946112) (bp := 101728640) (p := 782528) (q := 1000000)
    (D := 1000000000) (A := 310034490624) (B := 7) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 587 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 418) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 587 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 417) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 587 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 416) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 587 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 415) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 587 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 415) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 587 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 587 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 587 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 587 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 587 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 587 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 587 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 587 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 174841218 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 587 W14_D_FIN W14_EPS_172 (runCone 587 w14OuterCone c172_out) = 174841218 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 174841218 D24 (1832176 * 1832176) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 587 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 587 587 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 587 587 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 587, (gsSchedUQ24_180 587 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 587 w14OuterStages = (runPrimalTours 587 172 W14_EPS_172 20 (runPrimalTours 587 171 W14_EPS_172 3 (runPrimalTours 587 170 W14_EPS_172 6 (runPrimalTours 587 169 W14_EPS_172 1 (runPrimalTours 587 130 W14_EPS_PRE 100 (gsInitList180 587)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 587 w14OuterStages = (runPrimalTours 587 172 44000 20 (runPrimalTours 587 171 44000 3 (runPrimalTours 587 170 44000 6 (runPrimalTours 587 169 44000 1 (runPrimalTours 587 130 1024 100 (gsInitList180 587)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 587, (runPrimalTours 587 169 44000 1 (runPrimalTours 587 130 1024 100 (gsInitList180 587))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 587, (runPrimalTours 587 170 44000 6 (runPrimalTours 587 169 44000 1 (runPrimalTours 587 130 1024 100 (gsInitList180 587)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 587, (runPrimalTours 587 171 44000 3 (runPrimalTours 587 170 44000 6 (runPrimalTours 587 169 44000 1 (runPrimalTours 587 130 1024 100 (gsInitList180 587))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 587 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 587) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 587) (le_refl 587)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 587) (le_refl 587)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 174841218 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 587 W14_D_FIN W14_EPS_172
            (runCone 587 w14OuterCone (gsSchedUQ24_180 587 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 587 W14_D_FIN W14_EPS_172 (runCone 587 w14OuterCone c172_out) := hmono_n
      _ = 174841218 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((174841218 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1832176 * 1832176 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
