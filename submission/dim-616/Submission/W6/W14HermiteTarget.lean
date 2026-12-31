import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 616` Hermite Multiplier (`gamma = 2361283 / 10000 = 236.128300`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x8 -> 171x3 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `183353319` (`gamma_exact = 236.123441 <= 236.128300`).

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
def W14_GAMMA_NUM : Nat := 2361283
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1553421120, 3101790464, 4645108032, 6183373824, 7716587840, 9244750080, 10767860544, 12285919232, 13798926144,
  15306881280, 16809784640, 18307636224, 19800436032, 21288184064, 22770880320, 24248524800, 25721117504, 27188658432, 28651147584,
  30108584960, 31560970560, 33008304384, 34450586432, 35887816704, 37319995200, 38747121920, 40169196864, 41586220032, 42998191424,
  44405111040, 45806978880, 47203794944, 48595559232, 49982271744, 51363932480, 52740541440, 54112098624, 55478604032, 56840057664,
  58196459520, 59547809600, 60894107904, 62235354432, 63571549184, 64902692160, 66228783360, 67549822784, 68865810432, 70176746304,
  71482630400, 72783462720, 74079243264, 75369972032, 76655649024, 77936274240, 79211847680, 80482369344, 81747839232, 83008257344,
  84263623680, 85513938240, 86759201024, 87999412032, 89234571264, 90464678720, 91689734400, 92909738304, 94124690432, 95334590784,
  96539439360, 97739236160, 98933981184, 100123674432, 101308315904, 102487905600, 103662443520, 104831929664, 105996364032, 107155746624,
  108310077440, 109459356480, 110603583744, 111742759232, 112876882944, 114005954880, 115129975040, 116248943424, 117362860032, 118471724864,
  119575537920, 120674299200, 121768008704, 122856666432, 123940272384, 125018826560, 126092328960, 127160779584, 128224178432, 129282525504,
  130335820800, 131384064320, 132427256064, 133465396032, 134498484224, 135526520640, 136549505280, 137567438144, 138580319232, 139588148544,
  140590926080, 141588651840, 142581325824, 143568948032, 144551518464, 145529037120, 146501504000, 147468919104, 148431282432, 149388593984,
  150340853760, 151288061760, 152230217984, 153167322432, 154099375104, 155026376000, 155948325120, 156865222464, 157777068032, 158683861824,
  159585603840, 160482294080, 161373932544, 162260519232, 163142054144, 164018537280, 164889968640, 165756348224, 166617676032, 167473952064,
  168325176320, 169171348800, 170012469504, 170848538432, 171679555584, 172505520960, 173326434560, 174142296384, 174953106432, 175758864704,
  176559571200, 177355225920, 178145828864, 178931380032, 179711879424, 180487327040, 181257722880, 182023066944, 182783359232, 183538599744,
  184288788480, 185033925440, 185774010624, 186509044032, 187239025664, 187963955520, 188683833600, 189398659904, 190108434432, 190813157184,
  191512828160, 192207447360, 192897014784, 193581530432, 194260994304, 194935406400, 195604766720, 196269075264, 196928332032, 197582537024,
  198231690240, 198875791680, 199514841344, 200148839232, 200777785344, 201401679680, 202020522240, 202634313024, 203243052032, 203846739264,
  204445374720, 205038958400, 205627490304, 206210970432, 206789398784, 207362775360, 207931100160, 208494373184, 209052594432, 209605763904,
  210153881600, 210696947520, 211234961664, 211767924032, 212295834624, 212818693440, 213336500480, 213849255744, 214356959232, 214859610944,
  215357210880, 215849759040, 216337255424, 216819700032, 217297092864, 217769433920, 218236723200, 218698960704, 219156146432, 219608280384,
  220055362560, 220497392960, 220934371584, 221366298432, 221793173504, 222214996800, 222631768320, 223043488064, 223450156032, 223851772224,
  224248336640, 224639849280, 225026310144, 225407719232, 225784076544, 226155382080, 226521635840, 226882837824, 227238988032, 227590086464,
  227936133120, 228277128000, 228613071104, 228943962432, 229269801984, 229590589760, 229906325760, 230217009984, 230522642432, 230823223104,
  231118752000, 231409229120, 231694654464, 231975028032, 232250349824, 232520619840, 232785838080, 233046004544, 233301119232, 233551182144,
  233796193280, 234036152640, 234271060224, 234500916032, 234725720064, 234945472320, 235160172800, 235369821504, 235574418432, 235773963584,
  235968456960, 236157898560, 236342288384, 236521626432, 236695912704, 236865147200, 237029329920, 237188460864, 237342540032, 237491567424,
  237635543040, 237774466880, 237908338944, 238037159232, 238160927744, 238279644480, 238393309440, 238501922624, 238605484032, 238703993664,
  238797451520, 238885857600, 238969211904, 239047514432, 239120765184, 239188964160, 239252111360, 239310206784, 239363250432, 239411242304,
  239454182400, 239492070720, 239524907264, 239552692032, 239575425024, 239593106240, 239605735680, 239613313344, 239615839232, 239613313344,
  239605735680, 239593106240, 239575425024, 239552692032, 239524907264, 239492070720, 239454182400, 239411242304, 239363250432, 239310206784,
  239252111360, 239188964160, 239120765184, 239047514432, 238969211904, 238885857600, 238797451520, 238703993664, 238605484032, 238501922624,
  238393309440, 238279644480, 238160927744, 238037159232, 237908338944, 237774466880, 237635543040, 237491567424, 237342540032, 237188460864,
  237029329920, 236865147200, 236695912704, 236521626432, 236342288384, 236157898560, 235968456960, 235773963584, 235574418432, 235369821504,
  235160172800, 234945472320, 234725720064, 234500916032, 234271060224, 234036152640, 233796193280, 233551182144, 233301119232, 233046004544,
  232785838080, 232520619840, 232250349824, 231975028032, 231694654464, 231409229120, 231118752000, 230823223104, 230522642432, 230217009984,
  229906325760, 229590589760, 229269801984, 228943962432, 228613071104, 228277128000, 227936133120, 227590086464, 227238988032, 226882837824,
  226521635840, 226155382080, 225784076544, 225407719232, 225026310144, 224639849280, 224248336640, 223851772224, 223450156032, 223043488064,
  222631768320, 222214996800, 221793173504, 221366298432, 220934371584, 220497392960, 220055362560, 219608280384, 219156146432, 218698960704,
  218236723200, 217769433920, 217297092864, 216819700032, 216337255424, 215849759040, 215357210880, 214859610944, 214356959232, 213849255744,
  213336500480, 212818693440, 212295834624, 211767924032, 211234961664, 210696947520, 210153881600, 209605763904, 209052594432, 208494373184,
  207931100160, 207362775360, 206789398784, 206210970432, 205627490304, 205038958400, 204445374720, 203846739264, 203243052032, 202634313024,
  202020522240, 201401679680, 200777785344, 200148839232, 199514841344, 198875791680, 198231690240, 197582537024, 196928332032, 196269075264,
  195604766720, 194935406400, 194260994304, 193581530432, 192897014784, 192207447360, 191512828160, 190813157184, 190108434432, 189398659904,
  188683833600, 187963955520, 187239025664, 186509044032, 185774010624, 185033925440, 184288788480, 183538599744, 182783359232, 182023066944,
  181257722880, 180487327040, 179711879424, 178931380032, 178145828864, 177355225920, 176559571200, 175758864704, 174953106432, 174142296384,
  173326434560, 172505520960, 171679555584, 170848538432, 170012469504, 169171348800, 168325176320, 167473952064, 166617676032, 165756348224,
  164889968640, 164018537280, 163142054144, 162260519232, 161373932544, 160482294080, 159585603840, 158683861824, 157777068032, 156865222464,
  155948325120, 155026376000, 154099375104, 153167322432, 152230217984, 151288061760, 150340853760, 149388593984, 148431282432, 147468919104,
  146501504000, 145529037120, 144551518464, 143568948032, 142581325824, 141588651840, 140590926080, 139588148544, 138580319232, 137567438144,
  136549505280, 135526520640, 134498484224, 133465396032, 132427256064, 131384064320, 130335820800, 129282525504, 128224178432, 127160779584,
  126092328960, 125018826560, 123940272384, 122856666432, 121768008704, 120674299200, 119575537920, 118471724864, 117362860032, 116248943424,
  115129975040, 114005954880, 112876882944, 111742759232, 110603583744, 109459356480, 108310077440, 107155746624, 105996364032, 104831929664,
  103662443520, 102487905600, 101308315904, 100123674432, 98933981184, 97739236160, 96539439360, 95334590784, 94124690432, 92909738304,
  91689734400, 90464678720, 89234571264, 87999412032, 86759201024, 85513938240, 84263623680, 83008257344, 81747839232, 80482369344,
  79211847680, 77936274240, 76655649024, 75369972032, 74079243264, 72783462720, 71482630400, 70176746304, 68865810432, 67549822784,
  66228783360, 64902692160, 63571549184, 62235354432, 60894107904, 59547809600, 58196459520, 56840057664, 55478604032, 54112098624,
  52740541440, 51363932480, 49982271744, 48595559232, 47203794944, 45806978880, 44405111040, 42998191424, 41586220032, 40169196864,
  38747121920, 37319995200, 35887816704, 34450586432, 33008304384, 31560970560, 30108584960, 28651147584, 27188658432, 25721117504,
  24248524800, 22770880320, 21288184064, 19800436032, 18307636224, 16809784640, 15306881280, 13798926144, 12285919232, 10767860544,
  9244750080, 7716587840, 6183373824, 4645108032, 3101790464, 1553421120, 0]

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
[0, 222174887, 443630261, 664366120, 884382460, 1103679278, 1322256571, 1540114335, 1757252567, 1973671264,
  2189370423, 2404350040, 2618610112, 2832150636, 3044971609, 3257073028, 3468454890, 3679117193, 3889059933, 4098283108,
  4306786716, 4514570755, 4721635222, 4927980115, 5133605433, 5338511174, 5542697336, 5746163919, 5948910921, 6150938341,
  6352246179, 6552834435, 6752703109, 6951852200, 7150281709, 7347991637, 7544981985, 7741252753, 7936803944, 8131635559,
  8325747599, 8519140068, 8711812967, 8903766300, 9095000070, 9285514280, 9475308934, 9664384035, 9852739588, 10040375598,
  10227292069, 10413489006, 10598966415, 10783724301, 10967762670, 11151081528, 11333680881, 11515560735, 11696721098, 11877161976,
  12056883377, 12235885307, 12414167774, 12591730786, 12768574351, 12944698476, 13120103169, 13294788438, 13468754291, 13642000737,
  13814527783, 13986335437, 14157423708, 14327792603, 14497442131, 14666372299, 14834583114, 15002074585, 15168846718, 15334899520,
  15500232997, 15664847156, 15828742003, 15991917543, 16154373781, 16316110721, 16477128367, 16637426723, 16797005790, 16955865571,
  17114006066, 17271427275, 17428129197, 17584111830, 17739375171, 17893919215, 18047743957, 18200849389, 18353235503, 18504902289,
  18655849734, 18806077825, 18955586547, 19104375883, 19252445816, 19399796327, 19546427397, 19692339006, 19837531132, 19982003754,
  20125756851, 20268790400, 20411104379, 20552698765, 20693573536, 20833728669, 20973164142, 21111879933, 21249876021, 21387152385,
  21523709004, 21659545858, 21794662928, 21929060195, 22062737641, 22195695250, 22327933005, 22459450891, 22590248895, 22720327003,
  22849685203, 22978323485, 23106241839, 23233440257, 23359918732, 23485677258, 23610715831, 23735034448, 23858633107, 23981511808,
  24103670552, 24225109341, 24345828180, 24465827074, 24585106030, 24703665057, 24821504165, 24938623365, 25055022671, 25170702098,
  25285661662, 25399901380, 25513421271, 25626221356, 25738301657, 25849662197, 25960303001, 26070224094, 26179425504, 26287907258,
  26395669387, 26502711921, 26609034891, 26714638330, 26819522271, 26923686749, 27027131800, 27129857459, 27231863763, 27333150750,
  27433718458, 27533566925, 27632696191, 27731106295, 27828797276, 27925769174, 28022022030, 28117555883, 28212370773, 28306466739,
  28399843821, 28492502058, 28584441488, 28675662149, 28766164078, 28855947312, 28945011885, 29033357832, 29120985186, 29207893978,
  29294084238, 29379555994, 29464309273, 29548344100, 29631660497, 29714258484, 29796138079, 29877299297, 29957742150, 30037466647,
  30116472794, 30194760594, 30272330045, 30349181143, 30425313879, 30500728240, 30575424208, 30649401760, 30722660868, 30795201499,
  30867023615, 30938127170, 31008512114, 31078178389, 31147125930, 31215354665, 31282864514, 31349655388, 31415727191, 31481079816,
  31545713147, 31609627058, 31672821412, 31735296060, 31797050841, 31858085580, 31918400088, 31977994161, 32036867579, 32095020103,
  32152451514, 32209161609, 32265150204, 32320417130, 32374962235, 32428785382, 32481886455, 32534265349, 32585921973, 32636856251,
  32687068121, 32736557534, 32785324455, 32833368862, 32880690745, 32927290106, 32973166958, 33018321327, 33062753248, 33106462769,
  33149449946, 33191714845, 33233257542, 33274078123, 33314176681, 33353553318, 33392208144, 33430141276, 33467352839, 33503842965,
  33539611793, 33574659467, 33608986137, 33642591959, 33675477095, 33707641710, 33739085974, 33769810061, 33799814149, 33829098420,
  33857663063, 33885508281, 33912634277, 33939041255, 33964729421, 33989698981, 34013950141, 34037483108, 34060298086, 34082395285,
  34103774913, 34124437176, 34144382277, 34163610417, 34182121794, 34199916603, 34216995035, 34233357277, 34249003512, 34263933918,
  34278148669, 34291647933, 34304431872, 34316500642, 34327854394, 34338493273, 34348417418, 34357626960, 34366122022, 34373902717,
  34380969149, 34387321414, 34392959597, 34397883771, 34402094000, 34405590335, 34408372817, 34410441473, 34411796317, 34412437349,
  34412364558, 34411577919, 34410077388, 34407862908, 34404934405, 34401291786, 34396934944, 34391863750, 34386078060, 34379577707,
  34372362505, 34364432248, 34355786706, 34346425627, 34336348736, 34325555733, 34314046292, 34301820061, 34288876661, 34275215683,
  34260836689, 34245739212, 34229922751, 34213386773, 34196130708, 34178153950, 34159455854, 34140035735, 34119892867, 34099026479,
  34077435753, 34055119824, 34032077775, 34008308636, 33983811377, 33958584910, 33932628081, 33905939667, 33878518372, 33850362822,
  33821471558, 33791843028, 33761475581, 33730367457, 33698516773, 33665921513, 33632579507, 33598488412, 33563645672, 33528053410,
  33491713794, 33454628872, 33416800531, 33378230703, 33338921284, 33298874853, 33258092629, 33216576437, 33174328067, 33131349272,
  33087641765, 33043207225, 32998047291, 32952163566, 32905557570, 32858230830, 32810184837, 32761421044, 32711940865, 32661745677,
  32610836770, 32559215446, 32506882967, 32453840558, 32400089404, 32345630602, 32290465260, 32234594447, 32178019193, 32120740488,
  32062759283, 32004076488, 31944692974, 31884609518, 31823826909, 31762345895, 31700167184, 31637291442, 31573719293, 31509451994,
  31444491318, 31378837629, 31312491363, 31245452797, 31177722163, 31109299766, 31040185747, 30970380201, 30899883908, 30828696864,
  30756819017, 30684250267, 30610990466, 30537039416, 30462396869, 30387062659, 30311036435, 30234317793, 30156906278, 30078801517,
  30000002944, 29920509938, 29840321963, 29759438282, 29677858541, 29595582028, 29512607820, 29428934932, 29344562314, 29259488852,
  29173713525, 29087235084, 29000052208, 28912163507, 28823567518, 28734262875, 28644247962, 28553521083, 28462080462, 28369924505,
  28277051404, 28183458863, 28089144916, 27994107408, 27898343915, 27801852230, 27704629702, 27606673971, 27507982124, 27408551432,
  27308378968, 27207461665, 27105796359, 27003379722, 26900208257, 26796278348, 26691586224, 26586127957, 26479899464, 26372896447,
  26265114608, 26156549258, 26047195499, 25937048213, 25826102045, 25714351388, 25601790373, 25488412840, 25374212327, 25259182043,
  25143314930, 25026603432, 24909039574, 24790614929, 24671320568, 24551147010, 24430084167, 24308121271, 24185246824, 24061448408,
  23936712616, 23811024898, 23684369358, 23556728509, 23428082910, 23298410717, 23167687019, 23035882119, 22903601571, 22770853297,
  22637623918, 22503894450, 22369672834, 22234956189, 22099835211, 21964135599, 21827937640, 21691238321, 21554034590, 21416323351,
  21278101467, 21139365755, 21000112990, 20860333996, 20720031361, 20579201716, 20437841645, 20295947680, 20153516302, 20010537748,
  19867014591, 19722943150, 19578319699, 19433140429, 19287395019, 19141086028, 18994209492, 18846761356, 18698737511, 18550133781,
  18400945924, 18251169623, 18100793565, 17949820222, 17798245056, 17646063448, 17493270698, 17339862025, 17185920335, 17031514006,
  16876461700, 16720773029, 16564427714, 16407420254, 16249760437, 16091427175, 15932414675, 15772812053, 15612518117, 15451526686,
  15289831484, 15127426073, 14964303898, 14800458282, 14635899522, 14470603455, 14304562960, 14137770721, 13970237293, 13801936995,
  13632862038, 13463023130, 13292393333, 13121021840, 12948861792, 12775884933, 12602082258, 12427444489, 12251962130, 12075646291,
  11898466061, 11720411158, 11541471042, 11361634832, 11180913840, 10999274052, 10816703611, 10633190329, 10448755948, 10263371318,
  10076971056, 9889595710, 9701218808, 9511803235, 9321374850, 9129873493, 8937334588, 8743683740, 8548942149, 8353081025,
  8156079544, 7957921796, 7758583508, 7558039203, 7356269983, 7153252214, 6948961397, 6743373807, 6536457133, 6328207339,
  6118569094, 5907510569, 5694998206, 5480996271, 5265466569, 5048369320, 4829660969, 4609296091, 4387225347, 4163407291,
  3937770059, 3710251853, 3480785644, 3249297910, 3015707962, 2779927375, 2541857587, 2301393038, 2058402633, 1812745407,
  1564259258, 1312754600, 1058008912, 799750534, 537647688, 271279907, 0]

private def eVec130 : List Nat :=
[0, 7065647, 14114866, 21147502, 28163402, 35162414, 42144387, 49109170, 56056613, 62986568,
  69898887, 76793421, 83670025, 90528553, 97368860, 104190802, 110994236, 117779020, 124545012, 131292072,
  138020060, 144728837, 151418265, 158088206, 164738525, 171369085, 177979752, 184570393, 191140874, 197691063,
  204220829, 210730041, 217218571, 223686289, 230133068, 236558781, 242963301, 249346504, 255708265, 262048461,
  268366970, 274663670, 280938439, 287191158, 293421709, 299629973, 305815832, 311979171, 318119873, 324237825,
  330332913, 336405024, 342454045, 348479866, 354482377, 360461469, 366417032, 372348961, 378257147, 384141485,
  390001872, 395838202, 401650372, 407438281, 413201827, 418940911, 424655431, 430345291, 436010392, 441650638,
  447265932, 452856179, 458421287, 463961160, 469475708, 474964838, 480428460, 485866485, 491278823, 496665387,
  502026090, 507360845, 512669568, 517952174, 523208580, 528438702, 533642460, 538819773, 543970561, 549094744,
  554192245, 559262986, 564306890, 569323883, 574313890, 579276836, 584212650, 589121258, 594002590, 598856575,
  603683144, 608482228, 613253760, 617997673, 622713900, 627402378, 632063041, 636695826, 641300671, 645877515,
  650426297, 654946957, 659439437, 663903678, 668339624, 672747219, 677126407, 681477135, 685799349, 690092998,
  694358028, 698594391, 702802036, 706980915, 711130981, 715252185, 719344483, 723407830, 727442182, 731447494,
  735423727, 739370837, 743288786, 747177533, 751037040, 754867270, 758668186, 762439752, 766181933, 769894697,
  773578009, 777231837, 780856152, 784450922, 788016118, 791551712, 795057676, 798533984, 801980609, 805397529,
  808784717, 812142152, 815469811, 818767673, 822035718, 825273926, 828482279, 831660759, 834809348, 837928032,
  841016795, 844075622, 847104501, 850103418, 853072363, 856011323, 858920290, 861799254, 864648206, 867467140,
  870256048, 873014924, 875743764, 878442563, 881111318, 883750027, 886358686, 888937296, 891485856, 894004366,
  896492829, 898951245, 901379619, 903777953, 906146252, 908484521, 910792766, 913070995, 915319213, 917537429,
  919725653, 921883894, 924012162, 926110469, 928178825, 930217245, 932225740, 934204325, 936153014, 938071823,
  939960768, 941819865, 943649132, 945448587, 947218248, 948958135, 950668269, 952348668, 953999356, 955620353,
  957211683, 958773369, 960305434, 961807903, 963280801, 964724154, 966137989, 967522331, 968877209, 970202650,
  971498684, 972765340, 974002647, 975210636, 976389339, 977538785, 978659008, 979750040, 980811915, 981844666,
  982848328, 983822937, 984768531, 985685148, 986572827, 987431610, 988261538, 989062653, 989835000, 990578624,
  991293570, 991979886, 992637619, 993266818, 993867533, 994439815, 994983715, 995499285, 995986580, 996445653,
  996876560, 997279356, 997654098, 998000844, 998319651, 998610579, 998873687, 999109037, 999316689, 999496705,
  999649147, 999774080, 999871567, 999941672, 999984461, 1000000000, 999988355, 999949592, 999883781, 999790988,
  999671282, 999524733, 999351411, 999151385, 998924728, 998671509, 998391800, 998085675, 997753205, 997394463,
  997009524, 996598462, 996161350, 995698263, 995209277, 994694467, 994153910, 993587680, 992995856, 992378514,
  991735732, 991067587, 990374156, 989655519, 988911754, 988142939, 987349154, 986530479, 985686992, 984818774,
  983925904, 983008464, 982066533, 981100192, 980109524, 979094607, 978055525, 976992358, 975905189, 974794099,
  973659170, 972500484, 971318124, 970112173, 968882713, 967629826, 966353596, 965054105, 963731437, 962385675,
  961016902, 959625202, 958210657, 956773352, 955313371, 953830795, 952325710, 950798200, 949248347, 947676236,
  946081950, 944465574, 942827192, 941166886, 939484742, 937780844, 936055274, 934308118, 932539458, 930749380,
  928937966, 927105301, 925251469, 923376553, 921480637, 919563805, 917626141, 915667728, 913688650, 911688990,
  909668832, 907628259, 905567355, 903486203, 901384885, 899263486, 897122087, 894960773, 892779626, 890578798,
  888358440, 886118704, 883859738, 881581690, 879284706, 876968934, 874634516, 872281596, 869910317, 867520821,
  865113246, 862687732, 860244418, 857783440, 855304933, 852809034, 850295874, 847765589, 845218308, 842654163,
  840073284, 837475799, 834861836, 832231522, 829584982, 826922342, 824243725, 821549253, 818839050, 816113236,
  813371932, 810615255, 807843325, 805056259, 802254173, 799437183, 796605404, 793758949, 790897931, 788022462,
  785132654, 782228616, 779310458, 776378289, 773432217, 770472347, 767498788, 764511643, 761511018, 758497016,
  755469740, 752429292, 749375773, 746309284, 743229925, 740137795, 737032992, 733915613, 730785755, 727643515,
  724488987, 721322265, 718143445, 714952618, 711749878, 708535315, 705309022, 702071087, 698821600, 695560652,
  692288328, 689004718, 685709907, 682403983, 679087030, 675759134, 672420378, 669070846, 665710621, 662339786,
  658958421, 655566608, 652164427, 648751959, 645329281, 641896473, 638453613, 635000777, 631538043, 628065487,
  624583184, 621091210, 617589638, 614078542, 610557997, 607028074, 603488845, 599940383, 596382758, 592816041,
  589240301, 585655608, 582062031, 578459639, 574848498, 571228677, 567600242, 563963259, 560317795, 556663914,
  553001681, 549331160, 545652415, 541965510, 538270507, 534567469, 530856457, 527137532, 523410756, 519676188,
  515933890, 512183919, 508426336, 504661199, 500888566, 497108494, 493321041, 489526264, 485731487, 481936710,
  478141933, 474347156, 470552379, 466757602, 462962825, 459168048, 455373271, 451578494, 447783717, 443988940,
  440194163, 436399386, 432604609, 428809832, 425015055, 421220278, 417425501, 413630724, 409835947, 406041170,
  402246393, 398451616, 394656839, 390862062, 387067285, 383272508, 379477731, 375682954, 371888177, 368093400,
  364298623, 360503846, 356709069, 352914292, 349119515, 345324738, 341529961, 337735184, 333940407, 330145630,
  326350853, 322556076, 318761299, 314966522, 311171745, 307376968, 303582191, 299787414, 295992637, 292197860,
  288403083, 284608306, 280813529, 277018752, 273223975, 269429198, 265634421, 261839644, 258044867, 254250090,
  250455313, 246660536, 242865759, 239070982, 235276205, 231481428, 227686651, 223891874, 220097097, 216302320,
  212507543, 208712766, 204917989, 201123212, 197328435, 193533658, 189738881, 185944104, 182149327, 178354550,
  174559773, 170764996, 166970219, 163175442, 159380665, 155585888, 151791111, 147996334, 144201557, 140406780,
  136612003, 132817226, 129022449, 125227672, 121432895, 117638118, 113843340, 110048562, 106253784, 102459006,
  98664228, 94869450, 91074672, 87279894, 83485116, 79690338, 75895560, 72100782, 68306004, 64511226,
  60716448, 56921670, 53126892, 49332114, 45537336, 41742558, 37947780, 34153002, 30358224, 26563446,
  22768668, 18973890, 15179112, 11384334, 7589556, 3794778, 0]

private def u130 : List Nat :=
[0, 222174888, 443630262, 664366121, 884382461, 1103679279, 1322256572, 1540114336, 1757252568, 1973671265,
  2189370424, 2404350041, 2618610113, 2832150637, 3044971610, 3257073029, 3468454891, 3679117194, 3889059934, 4098283109,
  4306786717, 4514570756, 4721635223, 4927980116, 5133605434, 5338511175, 5542697337, 5746163920, 5948910922, 6150938342,
  6352246180, 6552834436, 6752703110, 6951852201, 7150281710, 7347991638, 7544981986, 7741252754, 7936803945, 8131635560,
  8325747600, 8519140069, 8711812968, 8903766301, 9095000071, 9285514281, 9475308935, 9664384036, 9852739589, 10040375599,
  10227292070, 10413489007, 10598966416, 10783724302, 10967762671, 11151081529, 11333680882, 11515560736, 11696721099, 11877161977,
  12056883378, 12235885308, 12414167775, 12591730787, 12768574352, 12944698477, 13120103170, 13294788439, 13468754292, 13642000738,
  13814527784, 13986335438, 14157423709, 14327792604, 14497442132, 14666372300, 14834583115, 15002074586, 15168846719, 15334899521,
  15500232998, 15664847157, 15828742004, 15991917544, 16154373782, 16316110722, 16477128368, 16637426724, 16797005791, 16955865572,
  17114006067, 17271427276, 17428129198, 17584111831, 17739375172, 17893919216, 18047743958, 18200849390, 18353235504, 18504902290,
  18655849735, 18806077826, 18955586548, 19104375884, 19252445817, 19399796328, 19546427398, 19692339007, 19837531133, 19982003755,
  20125756852, 20268790401, 20411104380, 20552698766, 20693573537, 20833728670, 20973164143, 21111879934, 21249876022, 21387152386,
  21523709005, 21659545859, 21794662929, 21929060196, 22062737642, 22195695251, 22327933006, 22459450892, 22590248896, 22720327004,
  22849685204, 22978323486, 23106241840, 23233440258, 23359918733, 23485677259, 23610715832, 23735034449, 23858633108, 23981511809,
  24103670553, 24225109342, 24345828181, 24465827075, 24585106031, 24703665058, 24821504166, 24938623366, 25055022672, 25170702099,
  25285661663, 25399901381, 25513421272, 25626221357, 25738301658, 25849662198, 25960303002, 26070224095, 26179425505, 26287907259,
  26395669388, 26502711922, 26609034892, 26714638331, 26819522272, 26923686750, 27027131801, 27129857460, 27231863764, 27333150751,
  27433718459, 27533566926, 27632696192, 27731106296, 27828797277, 27925769175, 28022022031, 28117555884, 28212370774, 28306466740,
  28399843822, 28492502059, 28584441489, 28675662150, 28766164079, 28855947313, 28945011886, 29033357833, 29120985187, 29207893979,
  29294084239, 29379555995, 29464309274, 29548344101, 29631660498, 29714258485, 29796138080, 29877299298, 29957742151, 30037466648,
  30116472795, 30194760595, 30272330046, 30349181144, 30425313880, 30500728241, 30575424209, 30649401761, 30722660869, 30795201500,
  30867023616, 30938127171, 31008512115, 31078178390, 31147125931, 31215354666, 31282864515, 31349655389, 31415727192, 31481079817,
  31545713148, 31609627059, 31672821413, 31735296061, 31797050842, 31858085581, 31918400089, 31977994162, 32036867580, 32095020104,
  32152451515, 32209161610, 32265150205, 32320417131, 32374962236, 32428785383, 32481886456, 32534265350, 32585921974, 32636856252,
  32687068122, 32736557535, 32785324456, 32833368863, 32880690746, 32927290107, 32973166959, 33018321328, 33062753249, 33106462770,
  33149449947, 33191714846, 33233257543, 33274078124, 33314176682, 33353553319, 33392208145, 33430141277, 33467352840, 33503842966,
  33539611794, 33574659468, 33608986138, 33642591960, 33675477096, 33707641711, 33739085975, 33769810062, 33799814150, 33829098421,
  33857663064, 33885508282, 33912634278, 33939041256, 33964729422, 33989698982, 34013950142, 34037483109, 34060298087, 34082395286,
  34103774914, 34124437177, 34144382278, 34163610418, 34182121795, 34199916604, 34216995036, 34233357278, 34249003513, 34263933919,
  34278148670, 34291647934, 34304431873, 34316500643, 34327854395, 34338493274, 34348417419, 34357626961, 34366122023, 34373902718,
  34380969150, 34387321415, 34392959598, 34397883772, 34402094001, 34405590336, 34408372818, 34410441474, 34411796318, 34412437350,
  34412364559, 34411577920, 34410077389, 34407862909, 34404934406, 34401291787, 34396934945, 34391863751, 34386078061, 34379577708,
  34372362506, 34364432249, 34355786707, 34346425628, 34336348737, 34325555734, 34314046293, 34301820062, 34288876662, 34275215684,
  34260836690, 34245739213, 34229922752, 34213386774, 34196130709, 34178153951, 34159455855, 34140035736, 34119892868, 34099026480,
  34077435754, 34055119825, 34032077776, 34008308637, 33983811378, 33958584911, 33932628082, 33905939668, 33878518373, 33850362823,
  33821471559, 33791843029, 33761475582, 33730367458, 33698516774, 33665921514, 33632579508, 33598488413, 33563645673, 33528053411,
  33491713795, 33454628873, 33416800532, 33378230704, 33338921285, 33298874854, 33258092630, 33216576438, 33174328068, 33131349273,
  33087641766, 33043207226, 32998047292, 32952163567, 32905557571, 32858230831, 32810184838, 32761421045, 32711940866, 32661745678,
  32610836771, 32559215447, 32506882968, 32453840559, 32400089405, 32345630603, 32290465261, 32234594448, 32178019194, 32120740489,
  32062759284, 32004076489, 31944692975, 31884609519, 31823826910, 31762345896, 31700167185, 31637291443, 31573719294, 31509451995,
  31444491319, 31378837630, 31312491364, 31245452798, 31177722164, 31109299767, 31040185748, 30970380202, 30899883909, 30828696865,
  30756819018, 30684250268, 30610990467, 30537039417, 30462396870, 30387062660, 30311036436, 30234317794, 30156906279, 30078801518,
  30000002945, 29920509939, 29840321964, 29759438283, 29677858542, 29595582029, 29512607821, 29428934933, 29344562315, 29259488853,
  29173713526, 29087235085, 29000052209, 28912163508, 28823567519, 28734262876, 28644247963, 28553521084, 28462080463, 28369924506,
  28277051405, 28183458864, 28089144917, 27994107409, 27898343916, 27801852231, 27704629703, 27606673972, 27507982125, 27408551433,
  27308378969, 27207461666, 27105796360, 27003379723, 26900208258, 26796278349, 26691586225, 26586127958, 26479899465, 26372896448,
  26265114609, 26156549259, 26047195500, 25937048214, 25826102046, 25714351389, 25601790374, 25488412841, 25374212328, 25259182044,
  25143314931, 25026603433, 24909039575, 24790614930, 24671320569, 24551147011, 24430084168, 24308121272, 24185246825, 24061448409,
  23936712617, 23811024899, 23684369359, 23556728510, 23428082911, 23298410718, 23167687020, 23035882120, 22903601572, 22770853298,
  22637623919, 22503894451, 22369672835, 22234956190, 22099835212, 21964135600, 21827937641, 21691238322, 21554034591, 21416323352,
  21278101468, 21139365756, 21000112991, 20860333997, 20720031362, 20579201717, 20437841646, 20295947681, 20153516303, 20010537749,
  19867014592, 19722943151, 19578319700, 19433140430, 19287395020, 19141086029, 18994209493, 18846761357, 18698737512, 18550133782,
  18400945925, 18251169624, 18100793566, 17949820223, 17798245057, 17646063449, 17493270699, 17339862026, 17185920336, 17031514007,
  16876461701, 16720773030, 16564427715, 16407420255, 16249760438, 16091427176, 15932414676, 15772812054, 15612518118, 15451526687,
  15289831485, 15127426074, 14964303899, 14800458283, 14635899523, 14470603456, 14304562961, 14137770722, 13970237294, 13801936996,
  13632862039, 13463023131, 13292393334, 13121021841, 12948861793, 12775884934, 12602082259, 12427444490, 12251962131, 12075646292,
  11898466062, 11720411159, 11541471043, 11361634833, 11180913841, 10999274053, 10816703612, 10633190330, 10448755949, 10263371319,
  10076971057, 9889595711, 9701218809, 9511803236, 9321374851, 9129873494, 8937334589, 8743683741, 8548942150, 8353081026,
  8156079545, 7957921797, 7758583509, 7558039204, 7356269984, 7153252215, 6948961398, 6743373808, 6536457134, 6328207340,
  6118569095, 5907510570, 5694998207, 5480996272, 5265466570, 5048369321, 4829660970, 4609296092, 4387225348, 4163407292,
  3937770060, 3710251854, 3480785645, 3249297911, 3015707963, 2779927376, 2541857588, 2301393039, 2058402634, 1812745408,
  1564259259, 1312754601, 1058008913, 799750535, 537647689, 271279908, 0]

private def c170_out : List Nat :=
[0, 187198048, 373791853, 559781381, 745166598, 929947471, 1114123967, 1297696056, 1480663708, 1663026894,
  1844785586, 2025939758, 2206489383, 2386434437, 2565774895, 2744510735, 2922641934, 3100168472, 3277090328, 3453407483,
  3629119919, 3804227618, 3978730563, 4152628739, 4325922131, 4498610725, 4670694507, 4842173465, 5013047587, 5183316863,
  5352981282, 5522040834, 5690495511, 5858345304, 6025590205, 6192230208, 6358265306, 6523695492, 6688520762, 6852741110,
  7016356531, 7179367020, 7341772574, 7503573189, 7664768861, 7825359587, 7985345363, 8144726187, 8303502055, 8461672965,
  8619238913, 8776199897, 8932555913, 9088306958, 9243453029, 9397994121, 9551930231, 9705261355, 9857987487, 10010108622,
  10161624754, 10312535877, 10462841984, 10612543067, 10761639117, 10910130125, 11058016080, 11205296971, 11351972785, 11498043509,
  11643509128, 11788369626, 11932624986, 12076275188, 12219320212, 12361760036, 12503594636, 12644823986, 12785448059, 12925466825,
  13064880252, 13203688307, 13341890953, 13479488151, 13616479861, 13752866038, 13888646635, 14023821603, 14158390889, 14292354437,
  14425712187, 14558464076, 14690610038, 14822150002, 14953083894, 15083411634, 15213133139, 15342248322, 15470757089, 15598659342,
  15725954977, 15852643885, 15978725951, 16104201053, 16229069062, 16353329843, 16476983253, 16600029141, 16722467346, 16844297700,
  16965520042, 17086134222, 17206140101, 17325537553, 17444326460, 17562506712, 17680078208, 17797040856, 17913394571, 18029139277,
  18144274905, 18258801395, 18372718692, 18486026751, 18598725533, 18710815006, 18822295145, 18933165931, 19043427353, 19153079405,
  19262122088, 19370555409, 19478379381, 19585594022, 19692199357, 19798195418, 19903582240, 20008359865, 20112528340, 20216087716,
  20319038050, 20421379403, 20523111839, 20624235429, 20724750246, 20824656368, 20923953878, 21022642861, 21120723406, 21218195606,
  21315059557, 21411315360, 21506963118, 21602002937, 21696434926, 21790259195, 21883475862, 21976085043, 22068086858, 22159481427,
  22250268874, 22340449324, 22430022904, 22518989743, 22607349972, 22695103723, 22782251128, 22868792322, 22954727440, 23040056618,
  23124779992, 23208897701, 23292409882, 23375316673, 23457618212, 23539314638, 23620406089, 23700892703, 23780774618, 23860051970,
  23938724896, 24016793532, 24094258013, 24171118472, 24247375042, 24323027854, 24398077037, 24472522719, 24546365026, 24619604082,
  24692240013, 24764272946, 24835703008, 24906530320, 24976755003, 25046377172, 25115396940, 25183814417, 25251629707, 25318842914,
  25385454139, 25451463477, 25516871019, 25581676850, 25645881052, 25709483700, 25772484865, 25834884613, 25896683003, 25957880089,
  26018475920, 26078470537, 26137863976, 26196656266, 26254847430, 26312437484, 26369426440, 26425814300, 26481601059, 26536786705,
  26591371216, 26645354563, 26698736709, 26751517606, 26803697198, 26855275420, 26906252196, 26956627442, 27006401062, 27055572950,
  27104142990, 27152111056, 27199477008, 27246240695, 27292401954, 27337960609, 27382916472, 27427269341, 27471019000, 27514165219,
  27556707754, 27598646345, 27639980718, 27680710581, 27720835627, 27760355531, 27799269951, 27837578527, 27875280878, 27912376606,
  27948865291, 27984746494, 28020019752, 28054684582, 28088740475, 28122186899, 28155023296, 28187249081, 28218863642, 28249866336,
  28280256492, 28310033406, 28339196341, 28367744524, 28395677146, 28422993358, 28449692270, 28475772947, 28501234407, 28526075619,
  28550295498, 28573892899, 28596866616, 28619215372, 28640937816, 28662032512, 28682497929, 28702332426, 28721534233, 28740104789,
  28758045517, 28775358182, 28792044699, 28808106417, 28823544666, 28838360733, 28852555911, 28866131474, 28879088679, 28891428762,
  28903152918, 28914262346, 28924758229, 28934641729, 28943913992, 28952576117, 28960629158, 28968074204, 28974912380, 28981144683,
  28986772063, 28991795563, 28996216179, 29000034915, 29003252898, 29005871037, 29007890195, 29009311243, 29010135091, 29010362572,
  29009994501, 29009031671, 29007474858, 29005324818, 29002582318, 28999248104, 28995322873, 28990807303, 28985702082, 28980007879,
  28973725405, 28966855289, 28959398043, 28951354224, 28942724369, 28933509545, 28923709786, 28913325600, 28902357473, 28890805872,
  28878671240, 28865954002, 28852654560, 28838773295, 28824310531, 28809266607, 28793641839, 28777436522, 28760650927, 28743285305,
  28725339846, 28706814755, 28687710214, 28668026382, 28647763395, 28626921327, 28605500267, 28583500279, 28560921404, 28537763659,
  28514027034, 28489711496, 28464816987, 28439343381, 28413290569, 28386658415, 28359446757, 28331655406, 28303284146, 28274333250,
  28244803392, 28214694175, 28184005260, 28152736192, 28120886485, 28088455715, 28055443335, 28021848767, 27987671962, 27952912275,
  27917569028, 27881641511, 27845128980, 27808030657, 27770345728, 27732073446, 27693212925, 27653763243, 27613723440, 27573092623,
  27531869754, 27490053756, 27447643619, 27404638183, 27361036582, 27316837681, 27272040184, 27226642751, 27180643994, 27134042477,
  27086836840, 27039025547, 26990607010, 26941579591, 26891941595, 26841691404, 26790827210, 26739347145, 26687249281, 26634531828,
  26581192837, 26527229983, 26472641195, 26417424258, 26361576752, 26305096422, 26247980673, 26190227133, 26131833007, 26072795640,
  26013112224, 25952779845, 25891795511, 25830156106, 25767858381, 25704898996, 25641274491, 25576981282, 25512015665, 25446373769,
  25380051722, 25313045347, 25245350306, 25176962087, 25107875995, 25038087138, 24967590417, 24896380507, 24824451846, 24751798614,
  24678414781, 24604293929, 24529429313, 24453813833, 24377439995, 24300299876, 24222385075, 24143686661, 24064195131, 23983900265,
  23902791069, 23820855657, 23738081090, 23654453190, 23569956249, 23484572681, 23398282488, 23311061602, 23223452915, 23135454687,
  23047126757, 22958496371, 22869469107, 22780043163, 22690212450, 22599979394, 22509342135, 22418298792, 22326847466, 22234981848,
  22142704390, 22050013132, 21956906091, 21863381266, 21769432112, 21675051998, 21580247968, 21485027148, 21389368926, 21293266444,
  21196736250, 21099771451, 21002374587, 20904567348, 20806313958, 20707607273, 20608449785, 20508848921, 20408792476, 20308278020,
  20207303085, 20105865193, 20003961824, 19901595532, 19798763769, 19695458781, 19591677912, 19487423750, 19382693606, 19277495401,
  19171815752, 19065635673, 18958963102, 18851795156, 18744222527, 18636070912, 18527420595, 18418268560, 18308611751, 18198447071,
  18087771378, 17976581487, 17864874169, 17752640245, 17639882299, 17526596960, 17412780808, 17298430371, 17183542126, 17068106308,
  16952125485, 16835595972, 16718514040, 16600875877, 16482671156, 16363902433, 16244565740, 16124657016, 16004172149, 15883106959,
  15761457199, 15639218548, 15516379686, 15392943082, 15268904193, 15144258396, 15019000985, 14893127173, 14766719861, 14639847422,
  14512328511, 14384172736, 14255359811, 14125884230, 13995755774, 13864953349, 13733471155, 13601398302, 13468633591, 13335170834,
  13201003748, 13066125888, 12930530691, 12794211471, 12657178519, 12519407663, 12380891774, 12241623527, 12101613468, 11960835908,
  11819283047, 11676965583, 11533856569, 11390005188, 11245364569, 11099906447, 10953621804, 10806501351, 10658535580, 10509735588,
  10360070450, 10209529872, 10058103300, 9905779838, 9752570783, 9598442105, 9443381932, 9287378059, 9130452210, 8972575216,
  8813681676, 8653812118, 8492940049, 8331028332, 8168102804, 8004103280, 7839065160, 7672914022, 7505671040, 7337307394,
  7167802229, 6997139604, 6825295211, 6652243537, 6477965646, 6302437863, 6125635645, 5947535222, 5768104233, 5587338589,
  5405182902, 5221605282, 5036572105, 4850047565, 4661993390, 4472369715, 4281132892, 4088237393, 3893633766, 3697280439,
  3499105409, 3299046718, 3097037160, 2893003007, 2686863335, 2478529442, 2267902441, 2054876381, 1839319691, 1621090808,
  1400026862, 1175937245, 948598003, 717735328, 483013859, 244005968, 0]

private def c171_out : List Nat :=
[0, 185127106, 369656703, 553588781, 736923332, 919660349, 1101799825, 1283341755, 1464286133, 1644632955,
  1824382217, 2003533917, 2182088053, 2360044623, 2537403626, 2714165062, 2890328932, 3065895238, 3240863981, 3415235164,
  3589008790, 3762184863, 3934763387, 4106744368, 4278127811, 4448913723, 4619102110, 4788692979, 4957686338, 5126082195,
  5293880558, 5461081437, 5627684840, 5793690777, 5959099258, 6123910293, 6288123893, 6451740067, 6614758827, 6777180183,
  6939004146, 7100230727, 7260859936, 7420891785, 7580326284, 7739163444, 7897403275, 8055045788, 8212090992, 8368538898,
  8524389514, 8679642850, 8834298914, 8988357714, 9141819257, 9294683551, 9446950601, 9598620413, 9749692992, 9900168342,
  10050046465, 10199327363, 10348011038, 10496097489, 10643586715, 10790478713, 10936773480, 11082471010, 11227571296, 11372074331,
  11515980104, 11659288604, 11801999817, 11944113729, 12085630322, 12226549576, 12366871471, 12506595982, 12645723084, 12784252748,
  12922184943, 13059519636, 13196256789, 13332396363, 13467938316, 13602882601, 13737229170, 13870977969, 14004128943, 14136682031,
  14268637169, 14399994289, 14530753317, 14660914177, 14790476787, 14919441059, 15047806901, 15175574216, 15302742900, 15429312843,
  15555283929, 15680656035, 15805429031, 15929602779, 16053177133, 16176151939, 16298527033, 16420302260, 16541477474, 16662052539,
  16782027328, 16901401728, 17020175632, 17138348942, 17255921568, 17372893428, 17489264448, 17605034560, 17720203705, 17834771831,
  17948738892, 18062104849, 18174869670, 18287033331, 18398595813, 18509557103, 18619917194, 18729676086, 18838833785, 18947390302,
  19055345653, 19162699860, 19269452951, 19375604960, 19481155925, 19586105890, 19690454903, 19794203016, 19897350287, 19999896777,
  20101842551, 20203187679, 20303932234, 20404076293, 20503619937, 20602563250, 20700906319, 20798649235, 20895792092, 20992334988,
  21088278023, 21183621299, 21278364921, 21372508997, 21466053639, 21558998960, 21651345074, 21743092097, 21834240147, 21924789344,
  22014739810, 22104091668, 22192845041, 22281000056, 22368556838, 22455515515, 22541876215, 22627639067, 22712804200, 22797371744,
  22881341829, 22964714585, 23047490142, 23129668630, 23211250178, 23292234915, 23372622970, 23452414471, 23531609545, 23610208318,
  23688210915, 23765617461, 23842428077, 23918642884, 23994262002, 24069285548, 24143713637, 24217546383, 24290783900, 24363426306,
  24435473715, 24506926238, 24577783983, 24648047055, 24717715555, 24786789580, 24855269223, 24923154577, 24990445730, 25057142765,
  25123245761, 25188754792, 25253669926, 25317991226, 25381718751, 25444852554, 25507392682, 25569339176, 25630692072, 25691451399,
  25751617180, 25811189431, 25870168162, 25928553377, 25986345074, 26043543243, 26100147866, 26156158917, 26211576362, 26266400159,
  26320630257, 26374266596, 26427309107, 26479757712, 26531612322, 26582872840, 26633539157, 26683611155, 26733088704, 26781971665,
  26830259886, 26877953203, 26925051441, 26971554411, 27017461911, 27062773727, 27107489632, 27151609383, 27195132723, 27238059381,
  27280389069, 27322121485, 27363256309, 27403793205, 27443731819, 27483071778, 27521812692, 27559954150, 27597495722, 27634436957,
  27670777383, 27706516504, 27741653802, 27776188735, 27810120734, 27843449205, 27876173525, 27908293044, 27939807080, 27970714921,
  28001015821, 28030709000, 28059793641, 28088268887, 28116133840, 28143387560, 28170029059, 28196057299, 28221471190, 28246269583,
  28270451267, 28294014964, 28316959318, 28339282892, 28360984155, 28382061467, 28402513058, 28422340330, 28441544666, 28460127431,
  28478090331, 28495435223, 28512163400, 28528276137, 28543774667, 28558660228, 28572934040, 28586597307, 28599651213, 28612096899,
  28623935514, 28635168187, 28645796031, 28655820139, 28665241561, 28674061301, 28682280398, 28689899928, 28696920839, 28703344034,
  28709170507, 28714401205, 28719037087, 28723079231, 28726528499, 28729385709, 28731651686, 28733327295, 28734413324, 28734910543,
  28734819702, 28734141532, 28732876746, 28731026068, 28728590202, 28725569802, 28721965504, 28717777955, 28713007782, 28707655655,
  28701722162, 28695207776, 28688113014, 28680438373, 28672184878, 28663352527, 28653941790, 28643953115, 28633386930, 28622243642,
  28610523638, 28598227283, 28585354922, 28571906843, 28557883349, 28543284721, 28528111218, 28512363077, 28496040514, 28479143686,
  28461672764, 28443627896, 28425009208, 28405816804, 28386050725, 28365711027, 28344797744, 28323310885, 28301250434, 28278616353,
  28255408577, 28231627018, 28207271521, 28182341946, 28156838129, 28130759879, 28104106978, 28076879182, 28049076734, 28020700273,
  27991749376, 27962223678, 27932122698, 27901445924, 27870192906, 27838363072, 27805955820, 27772971073, 27739408162, 27705266385,
  27670545009, 27635243267, 27599360358, 27562895447, 27525847763, 27488216399, 27450000412, 27411198820, 27371810710, 27331835024,
  27291270664, 27250116601, 27208371655, 27166034939, 27123105299, 27079581422, 27035461949, 26990745476, 26945430550, 26899515793,
  26852999653, 26805880527, 26758156761, 26709826645, 26660888546, 26611340642, 26561181052, 26510407834, 26459019184, 26407013140,
  26354387367, 26301139782, 26247268159, 26192770067, 26137643241, 26081885076, 26025493192, 25968464785, 25910797193, 25852487600,
  25793533085, 25733930651, 25673677175, 25612769405, 25551203997, 25488977486, 25426086286, 25362526693, 25298294834, 25233386835,
  25167798521, 25101525556, 25034563431, 24966907455, 24898552741, 24829494196, 24759726502, 24689244107, 24618041201, 24546111766,
  24473449397, 24400047365, 24325898586, 24250995588, 24175330469, 24098894853, 24021679837, 23943675949, 23864873003, 23785260045,
  23704825233, 23623555678, 23541437259, 23458454335, 23374589396, 23289822532, 23204129790, 23118050978, 23031584365, 22944728211,
  22857542355, 22770054043, 22682168854, 22593884985, 22505196347, 22416105365, 22326610180, 22236708912, 22146399660, 22055676117,
  21964540734, 21872991550, 21781026584, 21688643834, 21595836754, 21502598715, 21408936760, 21314858014, 21220341867, 21125381460,
  21029993341, 20934170617, 20837915828, 20741250664, 20644139349, 20546574738, 20448559324, 20350100534, 20251186164, 20151813783,
  20051980922, 19951685104, 19850923809, 19749699592, 19648009904, 19545846991, 19443208197, 19340096110, 19236508041, 19132451910,
  19027914336, 18922876331, 18817345835, 18711319964, 18604889410, 18497879870, 18390371627, 18282361667, 18173846933, 18064824328,
  17955290710, 17845242894, 17734677650, 17623585801, 17511969930, 17399826666, 17287152588, 17173944226, 17060198056, 16945904313,
  16831065565, 16715678127, 16599738270, 16483242182, 16366179536, 16248552888, 16130358269, 16011591620, 15892248828, 15772325713,
  15651818027, 15530721450, 15409024663, 15286730134, 15163833320, 15040329597, 14916214260, 14791482522, 14666217285, 14540486920,
  14414110084, 14287096383, 14159425533, 14031092027, 13902105646, 13772445296, 13642105177, 13511174399, 13379551762, 13247231080,
  13114206068, 12980470282, 12846017159, 12710840014, 12574949136, 12438320355, 12300946541, 12162820369, 12023952385, 11884316899,
  11743906112, 11602730723, 11460763784, 11318054477, 11174555933, 11030239885, 10885097317, 10739118939, 10592295242, 10444637324,
  10296114261, 10146715758, 9996431260, 9845249873, 9693182893, 9540196290, 9386278192, 9231416394, 9075632620, 8918897701,
  8761146236, 8602418753, 8442688758, 8281919116, 8120135662, 7957278213, 7793382168, 7628373105, 7462272198, 7295050626,
  7126687536, 6957166986, 6786464668, 6614555068, 6441419252, 6267033544, 6091373401, 5914415052, 5736126138, 5556502569,
  5375488957, 5193053412, 5009162310, 4823779845, 4636867745, 4448386145, 4258291397, 4066537973, 3873076421, 3677865169,
  3480832214, 3281915598, 3081048114, 2878156036, 2673158438, 2465966619, 2256481693, 2044597708, 1830183092, 1613096284,
  1393174413, 1170226871, 944029704, 714309103, 480729709, 242863893, 0]

private def c172_m0 : List Nat :=
[0, 183361052, 366130081, 548307100, 729892122, 910885162, 1091286234, 1271095353, 1450312535, 1628937797,
  1806971155, 1984412627, 2161262232, 2337519988, 2513185914, 2688260029, 2862742354, 3036632909, 3209931716, 3382638796,
  3554754171, 3726277864, 3897209897, 4067550294, 4237299078, 4406456273, 4575021903, 4742995993, 4910378567, 5077169650,
  5243369267, 5408977444, 5573994205, 5738419576, 5902253582, 6065496249, 6228147602, 6390207666, 6551676467, 6712554030,
  6872840379, 7032535539, 7191639534, 7350152389, 7508074127, 7665404772, 7822144346, 7978292872, 8133850372, 8288816867,
  8443192378, 8596976925, 8750170527, 8902773203, 9054784970, 9206205844, 9357035842, 9507274978, 9656923266, 9805980718,
  9954447345, 10102323158, 10249608164, 10396302371, 10542405785, 10687918410, 10832840248, 10977171300, 11120911564, 11264061038,
  11406619716, 11548587592, 11689964656, 11830750896, 11970946299, 12110550848, 12249564524, 12387987306, 12525819169, 12663060086,
  12799710026, 12935768956, 13071236839, 13206113635, 13340399300, 13474093786, 13607197042, 13739709012, 13871629636, 14002958850,
  14133696585, 14263842768, 14393397319, 14522360155, 14650731186, 14778510316, 14905697444, 15032292461, 15158295253, 15283705698,
  15408523666, 15532749019, 15656381610, 15779421284, 15901867893, 16023721299, 16144981372, 16265647990, 16385721043, 16505200430,
  16624086059, 16742377845, 16860075712, 16977179589, 17093689414, 17209605132, 17324926693, 17439654056, 17553787186, 17667326054,
  17780270637, 17892620919, 18004376890, 18115538546, 18226105887, 18336078921, 18445457660, 18554242122, 18662432329, 18770028309,
  18877030095, 18983437726, 19089251246, 19194470702, 19299096146, 19403127635, 19506565229, 19609408993, 19711658994, 19813315305,
  19914378001, 20014847160, 20114722865, 20214005201, 20312694257, 20410790123, 20508292895, 20605202669, 20701519546, 20797243627,
  20892375017, 20986913822, 21080860154, 21174214123, 21266975841, 21359145423, 21450722985, 21541708644, 21632102518, 21721904728,
  21811115395, 21899734641, 21987762588, 22075199360, 22162045081, 22248299875, 22333963868, 22419037184, 22503519949, 22587412287,
  22670714323, 22753426182, 22835547988, 22917079864, 22998021932, 23078374315, 23158137133, 23237310506, 23315894553, 23393889391,
  23471295135, 23548111899, 23624339795, 23699978934, 23775029423, 23849491369, 23923364878, 23996650059, 24069347019, 24141455861,
  24212976685, 24283909587, 24354254660, 24424011993, 24493181670, 24561763775, 24629758387, 24697165581, 24763985427, 24830217989,
  24895863326, 24960921493, 25025392539, 25089276508, 25152573438, 25215283360, 25277406301, 25338942281, 25399891312, 25460253402,
  25520028550, 25579216752, 25637817995, 25695832260, 25753259519, 25810099737, 25866352869, 25922018864, 25977097661, 26031589191,
  26085493375, 26138810124, 26191539341, 26243680918, 26295234737, 26346200670, 26396578578, 26446368312, 26495569710, 26544182599,
  26592206794, 26639642097, 26686488297, 26732745171, 26778412481, 26823489976, 26867977390, 26911874443, 26955180838, 26997896264,
  27040020392, 27081552878, 27122493358, 27162841453, 27202596763, 27241758869, 27280327333, 27318301697, 27355681480, 27392466180,
  27428655272, 27464248205, 27499244404, 27533643268, 27567444169, 27600646449, 27633249420, 27665252365, 27696654533, 27727455138,
  27757653358, 27787248332, 27816239159, 27844624894, 27872404546, 27899577075, 27926141388, 27952096335, 27977440704, 28002173215,
  28026292515, 28049797167, 28072685641, 28094956301, 28116607383, 28137640254, 28158056263, 28177856743, 28197043007, 28215616709,
  28233579653, 28250933081, 28267678220, 28283816253, 28299348370, 28314275744, 28328599530, 28342320866, 28355440845, 28367960569,
  28379881122, 28391203571, 28401928963, 28412058303, 28421592551, 28430532702, 28438879787, 28446634711, 28453798334, 28460371607,
  28466355435, 28471750733, 28476558537, 28480779669, 28484414905, 28487465030, 28489930867, 28491813166, 28493112655, 28493830047,
  28493966033, 28493521288, 28492496497, 28490892326, 28488709392, 28485948293, 28482609639, 28478694021, 28474202071, 28469134342,
  28463491271, 28457273340, 28450481011, 28443115271, 28435176088, 28426663896, 28417579110, 28407922123, 28397693310, 28386893025,
  28375521600, 28363579348, 28351066526, 28337983404, 28324330232, 28310107238, 28295314628, 28279952588, 28264021245, 28247520739,
  28230451190, 28212812695, 28194605327, 28175829100, 28156484043, 28136570160, 28116087432, 28095035817, 28073415249, 28051225637,
  28028466865, 28005138753, 27981241136, 27956773823, 27931736598, 27906129219, 27879951416, 27853203404, 27825885794, 27797998140,
  27769540052, 27740511027, 27710910531, 27680738091, 27649993114, 27618674977, 27586783577, 27554318225, 27521278200, 27487662748,
  27453471082, 27418702381, 27383355791, 27347430522, 27310925649, 27273840209, 27236173204, 27197923702, 27159090628, 27119672867,
  27079669373, 27039078949, 26997900691, 26956133429, 26913775834, 26870826533, 26827284107, 26783147089, 26738414086, 26693083534,
  26647153816, 26600623265, 26553490160, 26505752855, 26457409517, 26408458253, 26358897111, 26308724277, 26257937777, 26206535268,
  26154514658, 26101873711, 26048609990, 25994721221, 25940204794, 25885058320, 25829278991, 25772864139, 25715810942, 25658116476,
  25599777739, 25540791606, 25481154823, 25420864042, 25359915800, 25298306509, 25236032465, 25173089797, 25109474632, 25045182799,
  24980209965, 24914551627, 24848203099, 24781159501, 24713415749, 24644966535, 24575806317, 24505929298, 24435329472, 24364000451,
  24291935523, 24219127624, 24145569302, 24071252679, 23996169407, 23920310611, 23843666852, 23766227980, 23687983083, 23608920363,
  23529026985, 23448288884, 23366690487, 23284214360, 23200840686, 23116545624, 23031866197, 22946800701, 22861347404, 22775504566,
  22689332026, 22602857029, 22515985155, 22428714601, 22341039278, 22252961612, 22164479743, 22075591790, 21986295854, 21896585626,
  21806463558, 21715927690, 21624976039, 21533606604, 21441812840, 21349588116, 21256939476, 21163874046, 21070371214, 20976424122,
  20882049318, 20787239909, 20691998435, 20596346586, 20500248586, 20403697291, 20306695193, 20209249719, 20111348664, 20012989598,
  19914170052, 19814887550, 19715139571, 19614928669, 19514252296, 19413102698, 19311477219, 19209378447, 19106803693, 19003760878,
  18900236619, 18796211930, 18691694749, 18586682193, 18481264954, 18375268729, 18268773801, 18161777156, 18054275737, 17946266447,
  17837746144, 17728711643, 17619159715, 17509081181, 17398478625, 17287348676, 17175687914, 17063492867, 16950760012, 16837479584,
  16723654151, 16609280028, 16494353486, 16378870713, 16262821382, 16146208049, 16029026745, 15911273411, 15792943934, 15674034134,
  15554539764, 15434456503, 15313773031, 15192491817, 15070608318, 14948117911, 14825015890, 14701297468, 14577045546, 14452328497,
  14326964976, 14200964590, 14074307055, 13946986864, 13819013798, 13690366763, 13561039959, 13431122496, 13300513175, 13169205808,
  13037194112, 12904471642, 12771031835, 12636868005, 12501990443, 12366374977, 12230014478, 12092901621, 11955046952, 11816424781,
  11677027310, 11536865236, 11395911612, 11254215621, 11111730392, 10968427660, 10824298407, 10679333344, 10533522963, 10386878361,
  10239368613, 10090983425, 9941712243, 9791544171, 9640490506, 9488517218, 9335612435, 9181763952, 9026993493, 8871271889,
  8714533739, 8556819571, 8398102891, 8238346564, 8077576426, 7915732292, 7752849562, 7588853814, 7423766222, 7257557965,
  7090208190, 6921700955, 6752011952, 6581115668, 6408993167, 6235620774, 6060973946, 5885028913, 5707753314, 5529143060,
  5349142763, 5167720533, 4984842746, 4800473596, 4614574811, 4427106526, 4238025093, 4047284984, 3854836747, 3660638810,
  3464619170, 3266715869, 3066861701, 2864982938, 2660998656, 2454820152, 2246348541, 2035477871, 1822076571, 1606003078,
  1387094522, 1165160295, 939976443, 711269158, 478703079, 241850578, 0]

private def c172_out : List Nat :=
[0, 183354500, 366116998, 548287506, 729866038, 910852609, 1091247233, 1271049925, 1450260701, 1628879578,
  1806906573, 1984341704, 2161184989, 2337436446, 2513096095, 2688163955, 2862640047, 3036524392, 3209817011, 3382517925,
  3554627157, 3726144729, 3897070664, 4067404985, 4237147716, 4406298881, 4574858504, 4742826610, 4910203223, 5076988369,
  5243182072, 5408784358, 5573795252, 5738214780, 5902042967, 6065279839, 6227925421, 6389979738, 6551442816, 6712314679,
  6872595353, 7032284862, 7191383231, 7349890484, 7507806645, 7665131738, 7821865785, 7978008809, 8133560832, 8288521875,
  8442891959, 8596671104, 8749859329, 8902456653, 9054463093, 9205878666, 9356703388, 9506937274, 9656580337, 9805632590,
  9954094044, 10101964710, 10249244595, 10395933707, 10542032052, 10687539634, 10832456455, 10976782516, 11120517816, 11263662352,
  11406216119, 11548179109, 11689551314, 11830332722, 11970523319, 12110123089, 12249132013, 12387550070, 12525377235, 12662613480,
  12799258776, 12935313089, 13070776382, 13205648615, 13339929744, 13473619721, 13606718495, 13739226010, 13871142207, 14002467021,
  14133200384, 14263342222, 14392892456, 14521851002, 14650217770, 14777992665, 14905175585, 15031766422, 15157765062, 15283171382,
  15407985253, 15532206537, 15655835087, 15778870747, 15901313371, 16023162819, 16144418962, 16265081679, 16385150858, 16504626400,
  16623508212, 16741796209, 16859490315, 16976590459, 17093096580, 17209008621, 17324326534, 17439050277, 17553179815, 17666715119,
  17779656167, 17892002942, 18003755434, 18114913639, 18225477558, 18335447198, 18444822571, 18553603695, 18661790593, 18769383292,
  18876381826, 18982786233, 19088596557, 19193812845, 19298435150, 19402463528, 19505898039, 19608738748, 19710985723, 19812639036,
  19913698762, 20014164980, 20114037772, 20213317223, 20312003422, 20410096460, 20507596431, 20604503433, 20700817566, 20796538932,
  20891667635, 20986203781, 21080147481, 21173498847, 21266257990, 21358425025, 21450000068, 21540983236, 21631374647, 21721174422,
  21810382682, 21898999548, 21987025144, 22074459592, 22161303017, 22247555544, 22333217297, 22418288401, 22502768981, 22586659162,
  22669959069, 22752668827, 22834788559, 22916318388, 22997258438, 23077608830, 23157369685, 23236541122, 23315123260, 23393116216,
  23470520106, 23547335044, 23623561141, 23699198508, 23774247253, 23848707481, 23922579299, 23995862817, 24068558141, 24140665374,
  24212184616, 24283115963, 24353459507, 24423215338, 24492383540, 24560964197, 24628957388, 24696363188, 24763181666, 24829412886,
  24895056909, 24960113788, 25024583573, 25088466307, 25151762028, 25214470768, 25276592553, 25338127402, 25399075329, 25459436341,
  25519210438, 25578397614, 25636997857, 25695011148, 25752437459, 25809276755, 25865528991, 25921194116, 25976272069, 26030762780,
  26084666170, 26137982151, 26190710626, 26242851486, 26294404614, 26345369881, 26395747148, 26445536266, 26494737074, 26543349398,
  26591373053, 26638807841, 26685653551, 26731909959, 26777576829, 26822653909, 26867140932, 26911037618, 26954343671, 26997058780,
  27039182616, 27080714834, 27121655071, 27162002947, 27201758062, 27240919998, 27279488316, 27317462558, 27354842243, 27391626869,
  27427815911, 27463408818, 27498405015, 27532803901, 27566604847, 27599807195, 27632410259, 27664413320, 27695815628, 27726616396,
  27756814803, 27786409987, 27815401047, 27843787038, 27871566970, 27898739802, 27925304441, 27951259737, 27976604477, 28001337383,
  28025457100, 28048962192, 28071851129, 28094122275, 28115773865, 28136807266, 28157223828, 28177024882, 28196211743, 28214786064,
  28232749648, 28250103738, 28266849561, 28282988299, 28298521143, 28313449265, 28327773820, 28341495945, 28354616734, 28367137289,
  28379058694, 28390382015, 28401108300, 28411238553, 28420773734, 28429714838, 28438062895, 28445818811, 28452983445, 28459557749,
  28465542627, 28470938995, 28475747888, 28479970128, 28483606491, 28486657761, 28489124763, 28491008245, 28492308936, 28493027548,
  28493164773, 28492721285, 28491697769, 28490094891, 28487913268, 28485153498, 28481816190, 28477901935, 28473411366, 28468345035,
  28462703380, 28456486882, 28449696003, 28442331730, 28434394030, 28425883338, 28416800069, 28407144616, 28396917353, 28386118634,
  28374748792, 28362808139, 28350296932, 28337215441, 28323563916, 28309342585, 28294551654, 28279191308, 28263261674, 28246762894,
  28229695086, 28212058347, 28193852750, 28175078309, 28155735053, 28135822986, 28115342089, 28094292320, 28072673612, 28050485875,
  28027728992, 28004402784, 27980507085, 27956041704, 27931006425, 27905401006, 27879225177, 27852479154, 27825163546, 27797277907,
  27768821849, 27739794867, 27710196428, 27680026058, 27649283164, 27617967123, 27586077833, 27553614604, 27520576715, 27486963412,
  27452773908, 27418007382, 27382662980, 27346739911, 27310237250, 27273154036, 27235489269, 27197242017, 27158411205, 27118995718,
  27078994510, 27038406385, 26997230438, 26955465499, 26913110239, 26870163284, 26826623216, 26782488568, 26737757947, 26692429788,
  26646502475, 26599974340, 26552843662, 26505108796, 26456767908, 26407819105, 26358260435, 26308090084, 26257306077, 26205906073,
  26153887978, 26101249558, 26047988374, 25994102153, 25939588285, 25884444380, 25828667631, 25772255368, 25715204771, 25657512915,
  25599176799, 25540193297, 25480559154, 25420271024, 25359325443, 25297718823, 25235447459, 25172507481, 25108895017, 25044605894,
  24979635780, 24913980171, 24847634382, 24780593532, 24712852538, 24644406091, 24575248649, 24505374415, 24434777384, 24363451167,
  24291389051, 24218583973, 24145028482, 24070714699, 23995634275, 23919778336, 23843137443, 23765701446, 23687459432, 23608399604,
  23528509126, 23447773934, 23366178454, 23283705253, 23200334513, 23116042394, 23031365910, 22946303356, 22860853002, 22775013107,
  22688843510, 22602371456, 22515502525, 22428234914, 22340562534, 22252487810, 22164008883, 22075123873, 21985830879, 21896123594,
  21806004469, 21715471544, 21624522836, 21533156344, 21441365523, 21349143742, 21256498045, 21163435558, 21069935669, 20975991520,
  20881619659, 20786813193, 20691574662, 20595925756, 20499830699, 20403282347, 20306283191, 20208840660, 20110942548, 20012586425,
  19913769822, 19814490262, 19714745226, 19614537267, 19513863837, 19412717182, 19311094646, 19208998817, 19106427006, 19003387134,
  18899865818, 18795844071, 18691329833, 18586320220, 18480905924, 18374912642, 18268420657, 18161426955, 18053928479, 17945922132,
  17837404772, 17728373214, 17618824228, 17508748637, 17398149024, 17287022018, 17175364198, 17063172094, 16950442182, 16837164697,
  16723342207, 16608971027, 16494047428, 16378567598, 16262521210, 16145910820, 16028732459, 15910982068, 15792655534, 15673748677,
  15554257250, 15434176931, 15313496402, 15192218131, 15070337575, 14947850110, 14824751031, 14701035552, 14576786573, 14452072467,
  14326711889, 14200714446, 14074059854, 13946742606, 13818772483, 13690128391, 13560804530, 13430890010, 13300283632, 13168979208,
  13036970454, 12904250927, 12770814062, 12636653175, 12501778555, 12366166032, 12229808476, 12092698562, 11954846836, 11816227608,
  11676833079, 11536673948, 11395723267, 11254030218, 11111547932, 10968248142, 10824121832, 10679159712, 10533352274, 10386710615,
  10239203810, 10090821565, 9941553325, 9791388196, 9640337474, 9488367129, 9335465289, 9181619749, 9026852233, 8871133572,
  8714398365, 8556687140, 8397973403, 8238220019, 8077452823, 7915611632, 7752731845, 7588739040, 7423654391, 7257449077,
  7090102245, 6921597953, 6751911893, 6581018552, 6408898994, 6235529544, 6060885659, 5884943569, 5707670913, 5529063602,
  5349066248, 5167646961, 4984772117, 4800405910, 4614510068, 4427044726, 4237966236, 4047229070, 3854783776, 3660588782,
  3464572085, 3266671727, 3066820501, 2864944681, 2660963341, 2454787780, 2246319112, 2035451385, 1822053027, 1605982477,
  1387076864, 1165145580, 939964671, 711260329, 478697193, 241847635, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 616 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 486 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103287075 104087750 1000000 tailC_130_1024 486 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 337869886724 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    337869886724 * 800675 ^ 120 ≤ 1 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 616, (runPrimalTours 616 130 1024 120 (gsInitList180 616)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 616) (b := 130) (epsP := 1024) (s_sub_b := 486) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103287075) (bp := 104087750) (p := 800675) (q := 1000000)
    (D := 1000000000) (A := 337869886724) (B := 1) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 616 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 446) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 616 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 445) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 616 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 444) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 616 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 444) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 616 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 616 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 616 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 616 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 616 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 616 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 616 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 616 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 183353319 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 616 W14_D_FIN W14_EPS_172 (runCone 616 w14OuterCone c172_out) = 183353319 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 183353319 D24 (2361283 * 2361283) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 616 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 616 616 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 616 616 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 616, (gsSchedUQ24_180 616 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 616 w14OuterStages = (runPrimalTours 616 172 W14_EPS_172 18 (runPrimalTours 616 171 W14_EPS_172 3 (runPrimalTours 616 170 W14_EPS_172 8 (runPrimalTours 616 130 W14_EPS_PRE 120 (gsInitList180 616))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 616 w14OuterStages = (runPrimalTours 616 172 44000 18 (runPrimalTours 616 171 44000 3 (runPrimalTours 616 170 44000 8 (runPrimalTours 616 130 1024 120 (gsInitList180 616))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 616, (runPrimalTours 616 170 44000 8 (runPrimalTours 616 130 1024 120 (gsInitList180 616))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 616, (runPrimalTours 616 171 44000 3 (runPrimalTours 616 170 44000 8 (runPrimalTours 616 130 1024 120 (gsInitList180 616)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 616 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 616) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 616) (le_refl 616)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 616) (le_refl 616)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 183353319 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 616 W14_D_FIN W14_EPS_172
            (runCone 616 w14OuterCone (gsSchedUQ24_180 616 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 616 W14_D_FIN W14_EPS_172 (runCone 616 w14OuterCone c172_out) := hmono_n
      _ = 183353319 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((183353319 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2361283 * 2361283 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
