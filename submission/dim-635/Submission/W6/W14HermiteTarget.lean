import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 635` Hermite Multiplier (`gamma = 2789026 / 10000 = 278.902600`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x4 -> 171x4 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `188940387` (`gamma_exact = 278.902519 <= 278.902600`).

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
def W14_GAMMA_NUM : Nat := 2789026
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 1601412992, 3197774208, 4789083648, 6375341312, 7956547200, 9532701312, 11103803648, 12669854208, 14230852992,
  15786800000, 17337695232, 18883538688, 20424330368, 21960070272, 23490758400, 25016394752, 26536979328, 28052512128, 29562993152,
  31068422400, 32568799872, 34064125568, 35554399488, 37039621632, 38519792000, 39994910592, 41464977408, 42929992448, 44389955712,
  45844867200, 47294726912, 48739534848, 50179291008, 51613995392, 53043648000, 54468248832, 55887797888, 57302295168, 58711740672,
  60116134400, 61515476352, 62909766528, 64299004928, 65683191552, 67062326400, 68436409472, 69805440768, 71169420288, 72528348032,
  73882224000, 75231048192, 76574820608, 77913541248, 79247210112, 80575827200, 81899392512, 83217906048, 84531367808, 85839777792,
  87143136000, 88441442432, 89734697088, 91022899968, 92306051072, 93584150400, 94857197952, 96125193728, 97388137728, 98646029952,
  99898870400, 101146659072, 102389395968, 103627081088, 104859714432, 106087296000, 107309825792, 108527303808, 109739730048, 110947104512,
  112149427200, 113346698112, 114538917248, 115726084608, 116908200192, 118085264000, 119257276032, 120424236288, 121586144768, 122743001472,
  123894806400, 125041559552, 126183260928, 127319910528, 128451508352, 129578054400, 130699548672, 131815991168, 132927381888, 134033720832,
  135135008000, 136231243392, 137322427008, 138408558848, 139489638912, 140565667200, 141636643712, 142702568448, 143763441408, 144819262592,
  145870032000, 146915749632, 147956415488, 148992029568, 150022591872, 151048102400, 152068561152, 153083968128, 154094323328, 155099626752,
  156099878400, 157095078272, 158085226368, 159070322688, 160050367232, 161025360000, 161995300992, 162960190208, 163920027648, 164874813312,
  165824547200, 166769229312, 167708859648, 168643438208, 169572964992, 170497440000, 171416863232, 172331234688, 173240554368, 174144822272,
  175044038400, 175938202752, 176827315328, 177711376128, 178590385152, 179464342400, 180333247872, 181197101568, 182055903488, 182909653632,
  183758352000, 184601998592, 185440593408, 186274136448, 187102627712, 187926067200, 188744454912, 189557790848, 190366075008, 191169307392,
  191967488000, 192760616832, 193548693888, 194331719168, 195109692672, 195882614400, 196650484352, 197413302528, 198171068928, 198923783552,
  199671446400, 200414057472, 201151616768, 201884124288, 202611580032, 203333984000, 204051336192, 204763636608, 205470885248, 206173082112,
  206870227200, 207562320512, 208249362048, 208931351808, 209608289792, 210280176000, 210947010432, 211608793088, 212265523968, 212917203072,
  213563830400, 214205405952, 214841929728, 215473401728, 216099821952, 216721190400, 217337507072, 217948771968, 218554985088, 219156146432,
  219752256000, 220343313792, 220929319808, 221510274048, 222086176512, 222657027200, 223222826112, 223783573248, 224339268608, 224889912192,
  225435504000, 225976044032, 226511532288, 227041968768, 227567353472, 228087686400, 228602967552, 229113196928, 229618374528, 230118500352,
  230613574400, 231103596672, 231588567168, 232068485888, 232543352832, 233013168000, 233477931392, 233937643008, 234392302848, 234841910912,
  235286467200, 235725971712, 236160424448, 236589825408, 237014174592, 237433472000, 237847717632, 238256911488, 238661053568, 239060143872,
  239454182400, 239843169152, 240227104128, 240605987328, 240979818752, 241348598400, 241712326272, 242071002368, 242424626688, 242773199232,
  243116720000, 243455188992, 243788606208, 244116971648, 244440285312, 244758547200, 245071757312, 245379915648, 245683022208, 245981076992,
  246274080000, 246562031232, 246844930688, 247122778368, 247395574272, 247663318400, 247926010752, 248183651328, 248436240128, 248683777152,
  248926262400, 249163695872, 249396077568, 249623407488, 249845685632, 250062912000, 250275086592, 250482209408, 250684280448, 250881299712,
  251073267200, 251260182912, 251442046848, 251618859008, 251790619392, 251957328000, 252118984832, 252275589888, 252427143168, 252573644672,
  252715094400, 252851492352, 252982838528, 253109132928, 253230375552, 253346566400, 253457705472, 253563792768, 253664828288, 253760812032,
  253851744000, 253937624192, 254018452608, 254094229248, 254164954112, 254230627200, 254291248512, 254346818048, 254397335808, 254442801792,
  254483216000, 254518578432, 254548889088, 254574147968, 254594355072, 254609510400, 254619613952, 254624665728, 254624665728, 254619613952,
  254609510400, 254594355072, 254574147968, 254548889088, 254518578432, 254483216000, 254442801792, 254397335808, 254346818048, 254291248512,
  254230627200, 254164954112, 254094229248, 254018452608, 253937624192, 253851744000, 253760812032, 253664828288, 253563792768, 253457705472,
  253346566400, 253230375552, 253109132928, 252982838528, 252851492352, 252715094400, 252573644672, 252427143168, 252275589888, 252118984832,
  251957328000, 251790619392, 251618859008, 251442046848, 251260182912, 251073267200, 250881299712, 250684280448, 250482209408, 250275086592,
  250062912000, 249845685632, 249623407488, 249396077568, 249163695872, 248926262400, 248683777152, 248436240128, 248183651328, 247926010752,
  247663318400, 247395574272, 247122778368, 246844930688, 246562031232, 246274080000, 245981076992, 245683022208, 245379915648, 245071757312,
  244758547200, 244440285312, 244116971648, 243788606208, 243455188992, 243116720000, 242773199232, 242424626688, 242071002368, 241712326272,
  241348598400, 240979818752, 240605987328, 240227104128, 239843169152, 239454182400, 239060143872, 238661053568, 238256911488, 237847717632,
  237433472000, 237014174592, 236589825408, 236160424448, 235725971712, 235286467200, 234841910912, 234392302848, 233937643008, 233477931392,
  233013168000, 232543352832, 232068485888, 231588567168, 231103596672, 230613574400, 230118500352, 229618374528, 229113196928, 228602967552,
  228087686400, 227567353472, 227041968768, 226511532288, 225976044032, 225435504000, 224889912192, 224339268608, 223783573248, 223222826112,
  222657027200, 222086176512, 221510274048, 220929319808, 220343313792, 219752256000, 219156146432, 218554985088, 217948771968, 217337507072,
  216721190400, 216099821952, 215473401728, 214841929728, 214205405952, 213563830400, 212917203072, 212265523968, 211608793088, 210947010432,
  210280176000, 209608289792, 208931351808, 208249362048, 207562320512, 206870227200, 206173082112, 205470885248, 204763636608, 204051336192,
  203333984000, 202611580032, 201884124288, 201151616768, 200414057472, 199671446400, 198923783552, 198171068928, 197413302528, 196650484352,
  195882614400, 195109692672, 194331719168, 193548693888, 192760616832, 191967488000, 191169307392, 190366075008, 189557790848, 188744454912,
  187926067200, 187102627712, 186274136448, 185440593408, 184601998592, 183758352000, 182909653632, 182055903488, 181197101568, 180333247872,
  179464342400, 178590385152, 177711376128, 176827315328, 175938202752, 175044038400, 174144822272, 173240554368, 172331234688, 171416863232,
  170497440000, 169572964992, 168643438208, 167708859648, 166769229312, 165824547200, 164874813312, 163920027648, 162960190208, 161995300992,
  161025360000, 160050367232, 159070322688, 158085226368, 157095078272, 156099878400, 155099626752, 154094323328, 153083968128, 152068561152,
  151048102400, 150022591872, 148992029568, 147956415488, 146915749632, 145870032000, 144819262592, 143763441408, 142702568448, 141636643712,
  140565667200, 139489638912, 138408558848, 137322427008, 136231243392, 135135008000, 134033720832, 132927381888, 131815991168, 130699548672,
  129578054400, 128451508352, 127319910528, 126183260928, 125041559552, 123894806400, 122743001472, 121586144768, 120424236288, 119257276032,
  118085264000, 116908200192, 115726084608, 114538917248, 113346698112, 112149427200, 110947104512, 109739730048, 108527303808, 107309825792,
  106087296000, 104859714432, 103627081088, 102389395968, 101146659072, 99898870400, 98646029952, 97388137728, 96125193728, 94857197952,
  93584150400, 92306051072, 91022899968, 89734697088, 88441442432, 87143136000, 85839777792, 84531367808, 83217906048, 81899392512,
  80575827200, 79247210112, 77913541248, 76574820608, 75231048192, 73882224000, 72528348032, 71169420288, 69805440768, 68436409472,
  67062326400, 65683191552, 64299004928, 62909766528, 61515476352, 60116134400, 58711740672, 57302295168, 55887797888, 54468248832,
  53043648000, 51613995392, 50179291008, 48739534848, 47294726912, 45844867200, 44389955712, 42929992448, 41464977408, 39994910592,
  38519792000, 37039621632, 35554399488, 34064125568, 32568799872, 31068422400, 29562993152, 28052512128, 26536979328, 25016394752,
  23490758400, 21960070272, 20424330368, 18883538688, 17337695232, 15786800000, 14230852992, 12669854208, 11103803648, 9532701312,
  7956547200, 6375341312, 4789083648, 3197774208, 1601412992, 0]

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
[0, 228982097, 457244724, 684787879, 911611562, 1137715771, 1363100505, 1587765762, 1811711541, 2034937839,
  2257444655, 2479231986, 2700299830, 2920648185, 3140277048, 3359186417, 3577376288, 3794846659, 4011597527, 4227628889,
  4442940742, 4657533082, 4871405907, 5084559213, 5296992997, 5508707256, 5719701986, 5929977184, 6139532847, 6348368972,
  6556485555, 6763882593, 6970560083, 7176518022, 7381756407, 7586275235, 7790074504, 7993154210, 8195514352, 8397154926,
  8598075931, 8798277364, 8997759223, 9196521507, 9394564214, 9591887342, 9788490891, 9984374859, 10179539246, 10373984050,
  10567709272, 10760714912, 10953000969, 11144567444, 11335414338, 11525541652, 11714949386, 11903637543, 12091606124, 12278855131,
  12465384566, 12651194432, 12836284731, 13020655467, 13204306643, 13387238263, 13569450330, 13750942849, 13931715825, 14111769262,
  14291103165, 14469717540, 14647612392, 14824787727, 15001243551, 15176979870, 15351996691, 15526294020, 15699871864, 15872730231,
  16044869127, 16216288561, 16386988539, 16556969070, 16726230161, 16894771820, 17062594055, 17229696874, 17396080286, 17561744298,
  17726688919, 17890914156, 18054420018, 18217206512, 18379273646, 18540621428, 18701249865, 18861158964, 19020348732, 19178819175,
  19336570300, 19493602113, 19649914619, 19805507823, 19960381729, 20114536341, 20267971663, 20420687696, 20572684443, 20723961904,
  20874520079, 21024358967, 21173478566, 21321878873, 21469559883, 21616521591, 21762763989, 21908287069, 22053090821, 22197175232,
  22340540289, 22483185977, 22625112280, 22766319179, 22906806657, 23046574693, 23185623268, 23323952360, 23461561949, 23598452012,
  23734622527, 23870073472, 24004804824, 24138816561, 24272108660, 24404681099, 24536533857, 24667666911, 24798080241, 24927773826,
  25056747646, 25185001682, 25312535915, 25439350327, 25565444902, 25690819623, 25815474475, 25939409445, 26062624519, 26185119685,
  26306894933, 26427950253, 26548285637, 26667901078, 26786796571, 26904972110, 27022427693, 27139163318, 27255178985, 27370474695,
  27485050450, 27598906255, 27712042115, 27824458037, 27936154030, 28047130104, 28157386271, 28266922543, 28375738936, 28483835466,
  28591212150, 28697869007, 28803806058, 28909023325, 29013520831, 29117298601, 29220356660, 29322695036, 29424313757, 29525212852,
  29625392352, 29724852288, 29823592693, 29921613601, 30018915046, 30115497063, 30211359688, 30306502959, 30400926912, 30494631586,
  30587617020, 30679883252, 30771430322, 30862258269, 30952367134, 31041756956, 31130427775, 31218379631, 31305612563, 31392126611,
  31477921814, 31562998210, 31647355837, 31730994733, 31813914933, 31896116473, 31977599386, 32058363706, 32138409464, 32217736690,
  32296345413, 32374235659, 32451407452, 32527860815, 32603595768, 32678612329, 32752910513, 32826490332, 32899351795, 32971494908,
  33042919674, 33113626092, 33183614156, 33252883858, 33321435185, 33389268119, 33456382637, 33522778711, 33588456308, 33653415390,
  33717655912, 33781177822, 33843981063, 33906065570, 33967431271, 34028078086, 34088005926, 34147214695, 34205704286, 34263474583,
  34320525461, 34376856781, 34432468395, 34487360142, 34541531847, 34594983321, 34647714360, 34699724744, 34751014234, 34801582611,
  34851429672, 34900555233, 34948959125, 34996641196, 35043601309, 35089839349, 35135355209, 35180148799, 35224220043, 35267568879,
  35310195258, 35352099145, 35393280518, 35433739367, 35473475694, 35512489512, 35550780847, 35588349735, 35625196222, 35661320365,
  35696722230, 35731401894, 35765359441, 35798594965, 35831108568, 35862900360, 35893970458, 35924318988, 35953946080, 35982851874,
  36011036514, 36038500150, 36065242938, 36091265040, 36116566621, 36141147851, 36165008904, 36188149958, 36210571195, 36232272805,
  36253254989, 36273517951, 36293061895, 36311887027, 36329993553, 36347381680, 36364051613, 36380003557, 36395237722, 36409754316,
  36423553545, 36436635612, 36449000719, 36460649063, 36471580838, 36481796236, 36491295444, 36500078645, 36508146018, 36515497735,
  36522133965, 36528054870, 36533260607, 36537751325, 36541527170, 36544588281, 36546934789, 36548566817, 36549484478, 36549687876,
  36549177107, 36547952256, 36546013397, 36543360592, 36539993893, 36535913341, 36531118963, 36525610773, 36519388772, 36512452948,
  36504803275, 36496439710, 36487362196, 36477570659, 36467065006, 36455845130, 36443910902, 36431262178, 36417898791, 36403820555,
  36389027264, 36373518688, 36357294575, 36340354650, 36322698613, 36304326138, 36285236873, 36265430439, 36244906427, 36223664399,
  36201703888, 36179024393, 36155625381, 36131506282, 36106666490, 36081105360, 36054822208, 36027816306, 36000086884, 35971633124,
  35942454161, 35912549078, 35881916905, 35850556612, 35818467111, 35785647248, 35752095800, 35717811471, 35682792887, 35647038589,
  35610547025, 35573316544, 35535345386, 35496631668, 35457173374, 35416968334, 35376014205, 35334308431, 35291853135, 35248650485,
  35204702529, 35160011154, 35114578292, 35068405839, 35021496374, 34973851116, 34925471890, 34876360486, 34826518657, 34775948117,
  34724650543, 34672627575, 34619880816, 34566411786, 34512222013, 34457312986, 34401686159, 34345342946, 34288284724, 34230512783,
  34172028425, 34112832912, 34052927469, 33992313281, 33930991445, 33868963069, 33806229222, 33742790934, 33678649195, 33613804956,
  33548259128, 33482012580, 33415066090, 33347420447, 33279076399, 33210034654, 33140295878, 33069860695, 32998730362, 32926906652,
  32854389929, 32781180629, 32707279029, 32632685361, 32557399930, 32481422877, 32404754297, 32327394970, 32249344892, 32170604011,
  32091172227, 32011049392, 31930235308, 31848729727, 31766532483, 31683643225, 31600061550, 31515787001, 31430819206, 31345157599,
  31258801559, 31171750550, 31084003835, 30995561060, 30906421513, 30816584271, 30726048349, 30634812697, 30542876201, 30450237840,
  30356896365, 30262850455, 30168098720, 30072639697, 29976472020, 29879594073, 29782004160, 29683700505, 29584681514, 29484945379,
  29384489804, 29283312823, 29181412281, 29078785754, 28975431035, 28871345473, 28766526708, 28660971827, 28554678102, 28447642604,
  28339862267, 28231333927, 28122054256, 28012019757, 27901226814, 27789671657, 27677350356, 27564258829, 27450392778, 27335747905,
  27220319522, 27104102729, 26987092409, 26869283207, 26750669516, 26631245467, 26511004900, 26389941353, 26268048035, 26145317888,
  26021743356, 25897316464, 25772028785, 25645871390, 25518834798, 25390908921, 25262082991, 25132345510, 25001684060, 24870085234,
  24737534482, 24604015908, 24469512025, 24334003392, 24197468165, 24059881433, 23921213499, 23782069917, 23642458609, 23502366196,
  23361773694, 23220689044, 23079109365, 22937125353, 22794562707, 22651501714, 22507939361, 22363872596, 22219298323, 22074213405,
  21928614659, 21782498860, 21635856832, 21488691163, 21340998485, 21192775380, 21044018381, 20894723969, 20744882381, 20594496190,
  20443561715, 20292075230, 20140032927, 19987424483, 19834252458, 19680512888, 19526201718, 19371314839, 19215848076, 19059797185,
  18903157850, 18745918758, 18588082381, 18429644181, 18270599539, 18110943755, 17950672048, 17789867324, 17628597961, 17466682621,
  17304130916, 17140922567, 16977052073, 16812529222, 16647332926, 16481457392, 16314991736, 16147834766, 15979980301, 15811422065,
  15642153620, 15472168411, 15301459761, 15130037967, 14957878866, 14784975337, 14611320064, 14436923602, 14261760270, 14085822279,
  13909120337, 13731627506, 13553392979, 13374369897, 13194530004, 13013864295, 12832363492, 12650018099, 12466839226, 12282795962,
  12097878025, 11912074875, 11725375631, 11537791605, 11349288783, 11159855308, 10969478992, 10778181577, 10585933913, 10392670617,
  10198432237, 10003192301, 9806913694, 9609622275, 9411257884, 9211855945, 9011342063, 8809737439, 8607013281, 8403148766,
  8198127984, 7991926662, 7784519323, 7575887070, 7366006268, 7154852417, 6942401793, 6728622085, 6513509257, 6297007978,
  6079086419, 5859711022, 5638846053, 5416453317, 5192493034, 4966921649, 4739693737, 4510759959, 4280078869, 4047578603,
  3813197363, 3576868120, 3338517352, 3098064370, 2855420749, 2610487927, 2363160344, 2113306905, 1860786645, 1605437462,
  1347069770, 1085461048, 820339636, 551373756, 278142941, 0]

private def eVec130 : List Nat :=
[0, 6790759, 13566680, 20327621, 27073442, 33804004, 40519167, 47218795, 53902750, 60570895,
  67223094, 73859212, 80479114, 87082667, 93669738, 100240193, 106793902, 113330733, 119850556, 126353242,
  132838661, 139306685, 145757187, 152190041, 158605120, 165002299, 171381454, 177742460, 184085195, 190409536,
  196715362, 203002552, 209270986, 215520545, 221751109, 227962561, 234154784, 240327661, 246481077, 252614917,
  258729067, 264823414, 270897844, 276952246, 282986508, 289000522, 294994176, 300967362, 306919972, 312851899,
  318763037, 324653278, 330522519, 336370656, 342197584, 348003201, 353787406, 359550096, 365291172, 371010535,
  376708084, 382383723, 388037354, 393668880, 399278207, 404865238, 410429879, 415972039, 421491623, 426988540,
  432462699, 437914009, 443342382, 448747729, 454129961, 459488992, 464824735, 470137104, 475426016, 480691385,
  485933129, 491151166, 496345413, 501515789, 506662215, 511784612, 516882901, 521957003, 527006843, 532032344,
  537033430, 542010027, 546962061, 551889459, 556792149, 561670059, 566523119, 571351258, 576154407, 580932498,
  585685463, 590413236, 595115750, 599792940, 604444742, 609071090, 613671924, 618247180, 622796796, 627320713,
  631818869, 636291207, 640737667, 645158191, 649552724, 653921208, 658263588, 662579810, 666869819, 671133563,
  675370988, 679582045, 683766680, 687924845, 692056490, 696161566, 700240026, 704291823, 708316910, 712315241,
  716286773, 720231461, 724149263, 728040135, 731904036, 735740927, 739550765, 743333514, 747089133, 750817587,
  754518837, 758192848, 761839585, 765459014, 769051101, 772615812, 776153118, 779662985, 783145385, 786600286,
  790027661, 793427482, 796799722, 800144354, 803461352, 806750692, 810012350, 813246303, 816452529, 819631005,
  822781711, 825904627, 828999734, 832067013, 835106447, 838118019, 841101713, 844057512, 846985404, 849885373,
  852757408, 855601495, 858417623, 861205781, 863965960, 866698150, 869402343, 872078531, 874726706, 877346864,
  879938997, 882503102, 885039174, 887547210, 890027208, 892479165, 894903080, 897298954, 899666785, 902006576,
  904318327, 906602042, 908857723, 911085374, 913284999, 915456604, 917600195, 919715777, 921803359, 923862948,
  925894552, 927898181, 929873844, 931821553, 933741317, 935633150, 937497063, 939333069, 941141182, 942921417,
  944673787, 946398310, 948095001, 949763877, 951404955, 953018253, 954603791, 956161586, 957691659, 959194030,
  960668721, 962115752, 963535146, 964926925, 966291114, 967627734, 968936812, 970218371, 971472437, 972699037,
  973898196, 975069942, 976214302, 977331305, 978420979, 979483353, 980518456, 981526320, 982506974, 983460450,
  984386779, 985285994, 986158127, 987003211, 987821280, 988612368, 989376509, 990113739, 990824092, 991507605,
  992164316, 992794262, 993397485, 993974023, 994523919, 995047215, 995543954, 996014181, 996457940, 996875277,
  997266240, 997630875, 997969232, 998281360, 998567308, 998827128, 999060872, 999268592, 999450340, 999606171,
  999736139, 999840301, 999918710, 999971425, 999998502, 1000000000, 999975977, 999926491, 999851603, 999751374,
  999625863, 999475133, 999299246, 999098263, 998872249, 998621266, 998345379, 998044653, 997719152, 997368942,
  996994089, 996594660, 996170721, 995722340, 995249584, 994752521, 994231221, 993685752, 993116182, 992522583,
  991905024, 991263574, 990598306, 989909289, 989196596, 988460297, 987700466, 986917173, 986110491, 985280494,
  984427254, 983550845, 982651340, 981728813, 980783337, 979814988, 978823839, 977809966, 976773443, 975714344,
  974632747, 973528725, 972402354, 971253711, 970082870, 968889909, 967674903, 966437929, 965179063, 963898381,
  962595961, 961271879, 959926213, 958559038, 957170433, 955760474, 954329240, 952876806, 951403251, 949908651,
  948393086, 946856632, 945299366, 943721367, 942122712, 940503480, 938863747, 937203591, 935523091, 933822325,
  932101369, 930360302, 928599202, 926818146, 925017213, 923196480, 921356025, 919495926, 917616260, 915717105,
  913798539, 911860639, 909903483, 907927149, 905931713, 903917254, 901883849, 899831574, 897760508, 895670726,
  893562308, 891435328, 889289865, 887125995, 884943795, 882743341, 880524710, 878287979, 876033286, 873760770,
  871470568, 869162816, 866837649, 864495201, 862135605, 859758993, 857365495, 854955242, 852528363, 850084984,
  847625235, 845149239, 842657122, 840149009, 837625022, 835085283, 832529914, 829959034, 827372764, 824771221,
  822154523, 819522786, 816876127, 814214659, 811538498, 808847755, 806142544, 803422974, 800689158, 797941204,
  795179221, 792403318, 789613600, 786810175, 783993148, 781162623, 778318705, 775461496, 772591098, 769707614,
  766811143, 763901786, 760979641, 758044808, 755097383, 752137464, 749165147, 746180527, 743183698, 740174755,
  737153791, 734120897, 731076167, 728019691, 724951560, 721871862, 718780688, 715678125, 712564260, 709439182,
  706302976, 703155727, 699997521, 696828442, 693648574, 690457999, 687256800, 684045059, 680822857, 677590274,
  674347390, 671094284, 667831035, 664557721, 661274420, 657981207, 654678161, 651365355, 648042866, 644710767,
  641369133, 638018036, 634657551, 631287748, 627908700, 624520478, 621123152, 617716792, 614301468, 610877249,
  607444203, 604002399, 600551902, 597092782, 593625102, 590148931, 586664332, 583171371, 579670111, 576160618,
  572642954, 569117181, 565583364, 562041562, 558491838, 554934253, 551368867, 547795740, 544214931, 540626500,
  537030506, 533427006, 529816059, 526197721, 522572050, 518939101, 515298931, 511651596, 507997150, 504335648,
  500667145, 496991694, 493309348, 489620162, 485924187, 482221475, 478512080, 474802685, 471093290, 467383895,
  463674500, 459965104, 456255708, 452546312, 448836916, 445127520, 441418124, 437708728, 433999332, 430289936,
  426580540, 422871144, 419161748, 415452352, 411742956, 408033560, 404324164, 400614768, 396905372, 393195976,
  389486580, 385777184, 382067788, 378358392, 374648996, 370939600, 367230204, 363520808, 359811412, 356102016,
  352392620, 348683224, 344973828, 341264432, 337555036, 333845640, 330136244, 326426848, 322717452, 319008056,
  315298660, 311589264, 307879868, 304170472, 300461076, 296751680, 293042284, 289332888, 285623492, 281914096,
  278204700, 274495304, 270785908, 267076512, 263367116, 259657720, 255948324, 252238928, 248529532, 244820136,
  241110740, 237401344, 233691948, 229982552, 226273156, 222563760, 218854364, 215144968, 211435572, 207726176,
  204016780, 200307384, 196597988, 192888592, 189179196, 185469800, 181760404, 178051008, 174341612, 170632216,
  166922820, 163213424, 159504028, 155794632, 152085236, 148375840, 144666444, 140957048, 137247652, 133538256,
  129828860, 126119464, 122410068, 118700672, 114991276, 111281880, 107572484, 103863088, 100153692, 96444296,
  92734900, 89025504, 85316108, 81606712, 77897316, 74187920, 70478524, 66769128, 63059732, 59350336,
  55640940, 51931544, 48222148, 44512752, 40803356, 37093960, 33384564, 29675168, 25965772, 22256376,
  18546980, 14837584, 11128188, 7418792, 3709396, 0]

private def u130 : List Nat :=
[0, 228982098, 457244725, 684787880, 911611563, 1137715772, 1363100506, 1587765763, 1811711542, 2034937840,
  2257444656, 2479231987, 2700299831, 2920648186, 3140277049, 3359186418, 3577376289, 3794846660, 4011597528, 4227628890,
  4442940743, 4657533083, 4871405908, 5084559214, 5296992998, 5508707257, 5719701987, 5929977185, 6139532848, 6348368973,
  6556485556, 6763882595, 6970560085, 7176518024, 7381756409, 7586275237, 7790074506, 7993154212, 8195514354, 8397154928,
  8598075933, 8798277366, 8997759225, 9196521509, 9394564216, 9591887344, 9788490893, 9984374861, 10179539248, 10373984052,
  10567709274, 10760714914, 10953000971, 11144567446, 11335414340, 11525541654, 11714949388, 11903637545, 12091606126, 12278855133,
  12465384568, 12651194434, 12836284733, 13020655469, 13204306645, 13387238266, 13569450333, 13750942852, 13931715828, 14111769265,
  14291103168, 14469717543, 14647612395, 14824787730, 15001243554, 15176979873, 15351996694, 15526294023, 15699871867, 15872730234,
  16044869130, 16216288564, 16386988542, 16556969073, 16726230164, 16894771823, 17062594058, 17229696877, 17396080289, 17561744301,
  17726688922, 17890914159, 18054420021, 18217206515, 18379273649, 18540621431, 18701249868, 18861158967, 19020348735, 19178819178,
  19336570303, 19493602116, 19649914622, 19805507826, 19960381733, 20114536345, 20267971667, 20420687700, 20572684447, 20723961908,
  20874520083, 21024358971, 21173478570, 21321878877, 21469559887, 21616521595, 21762763993, 21908287073, 22053090825, 22197175236,
  22340540293, 22483185981, 22625112284, 22766319183, 22906806661, 23046574697, 23185623272, 23323952364, 23461561953, 23598452016,
  23734622531, 23870073476, 24004804828, 24138816565, 24272108664, 24404681103, 24536533861, 24667666915, 24798080245, 24927773830,
  25056747650, 25185001686, 25312535919, 25439350331, 25565444906, 25690819627, 25815474479, 25939409449, 26062624523, 26185119689,
  26306894937, 26427950257, 26548285641, 26667901083, 26786796576, 26904972115, 27022427698, 27139163323, 27255178990, 27370474700,
  27485050455, 27598906260, 27712042120, 27824458042, 27936154035, 28047130109, 28157386276, 28266922548, 28375738941, 28483835471,
  28591212155, 28697869012, 28803806063, 28909023330, 29013520836, 29117298606, 29220356665, 29322695041, 29424313762, 29525212857,
  29625392357, 29724852293, 29823592698, 29921613606, 30018915051, 30115497068, 30211359693, 30306502964, 30400926917, 30494631591,
  30587617025, 30679883257, 30771430327, 30862258274, 30952367139, 31041756961, 31130427780, 31218379636, 31305612568, 31392126616,
  31477921819, 31562998215, 31647355842, 31730994738, 31813914938, 31896116478, 31977599391, 32058363711, 32138409469, 32217736695,
  32296345418, 32374235664, 32451407457, 32527860820, 32603595773, 32678612334, 32752910518, 32826490337, 32899351800, 32971494913,
  33042919679, 33113626097, 33183614161, 33252883863, 33321435190, 33389268124, 33456382642, 33522778716, 33588456313, 33653415395,
  33717655917, 33781177827, 33843981068, 33906065575, 33967431276, 34028078091, 34088005931, 34147214700, 34205704291, 34263474588,
  34320525466, 34376856786, 34432468400, 34487360147, 34541531852, 34594983326, 34647714365, 34699724749, 34751014239, 34801582616,
  34851429677, 34900555238, 34948959130, 34996641201, 35043601314, 35089839354, 35135355214, 35180148804, 35224220048, 35267568884,
  35310195263, 35352099150, 35393280523, 35433739372, 35473475699, 35512489517, 35550780852, 35588349740, 35625196227, 35661320370,
  35696722235, 35731401899, 35765359446, 35798594970, 35831108573, 35862900365, 35893970463, 35924318993, 35953946085, 35982851879,
  36011036519, 36038500155, 36065242943, 36091265045, 36116566626, 36141147856, 36165008909, 36188149963, 36210571200, 36232272810,
  36253254994, 36273517956, 36293061900, 36311887032, 36329993558, 36347381685, 36364051618, 36380003562, 36395237727, 36409754321,
  36423553550, 36436635617, 36449000724, 36460649068, 36471580843, 36481796241, 36491295449, 36500078650, 36508146023, 36515497740,
  36522133970, 36528054875, 36533260612, 36537751330, 36541527175, 36544588286, 36546934794, 36548566822, 36549484483, 36549687881,
  36549177112, 36547952261, 36546013402, 36543360597, 36539993898, 36535913346, 36531118968, 36525610778, 36519388777, 36512452953,
  36504803280, 36496439715, 36487362201, 36477570664, 36467065011, 36455845135, 36443910907, 36431262183, 36417898796, 36403820560,
  36389027269, 36373518693, 36357294580, 36340354655, 36322698618, 36304326143, 36285236878, 36265430444, 36244906432, 36223664404,
  36201703893, 36179024398, 36155625386, 36131506287, 36106666495, 36081105365, 36054822213, 36027816311, 36000086889, 35971633129,
  35942454166, 35912549083, 35881916910, 35850556617, 35818467116, 35785647253, 35752095805, 35717811476, 35682792892, 35647038594,
  35610547030, 35573316549, 35535345391, 35496631673, 35457173379, 35416968339, 35376014210, 35334308436, 35291853140, 35248650490,
  35204702534, 35160011159, 35114578297, 35068405844, 35021496379, 34973851121, 34925471895, 34876360491, 34826518662, 34775948122,
  34724650548, 34672627580, 34619880821, 34566411791, 34512222018, 34457312991, 34401686164, 34345342951, 34288284729, 34230512788,
  34172028430, 34112832917, 34052927474, 33992313286, 33930991450, 33868963074, 33806229227, 33742790939, 33678649200, 33613804960,
  33548259132, 33482012584, 33415066094, 33347420451, 33279076403, 33210034658, 33140295882, 33069860699, 32998730366, 32926906656,
  32854389933, 32781180633, 32707279033, 32632685365, 32557399934, 32481422881, 32404754301, 32327394974, 32249344896, 32170604015,
  32091172231, 32011049396, 31930235312, 31848729731, 31766532487, 31683643229, 31600061554, 31515787005, 31430819210, 31345157603,
  31258801563, 31171750554, 31084003839, 30995561064, 30906421517, 30816584275, 30726048353, 30634812701, 30542876205, 30450237844,
  30356896369, 30262850459, 30168098724, 30072639701, 29976472024, 29879594077, 29782004164, 29683700509, 29584681518, 29484945383,
  29384489808, 29283312827, 29181412285, 29078785758, 28975431039, 28871345477, 28766526712, 28660971831, 28554678106, 28447642608,
  28339862271, 28231333931, 28122054260, 28012019760, 27901226817, 27789671660, 27677350359, 27564258832, 27450392781, 27335747908,
  27220319525, 27104102732, 26987092412, 26869283210, 26750669519, 26631245470, 26511004903, 26389941356, 26268048038, 26145317891,
  26021743359, 25897316467, 25772028788, 25645871393, 25518834801, 25390908924, 25262082994, 25132345513, 25001684063, 24870085237,
  24737534485, 24604015911, 24469512028, 24334003395, 24197468168, 24059881436, 23921213502, 23782069920, 23642458612, 23502366199,
  23361773697, 23220689047, 23079109368, 22937125356, 22794562710, 22651501717, 22507939364, 22363872599, 22219298326, 22074213408,
  21928614662, 21782498863, 21635856835, 21488691166, 21340998488, 21192775383, 21044018384, 20894723972, 20744882383, 20594496192,
  20443561717, 20292075232, 20140032929, 19987424485, 19834252460, 19680512890, 19526201720, 19371314841, 19215848078, 19059797187,
  18903157852, 18745918760, 18588082383, 18429644183, 18270599541, 18110943757, 17950672050, 17789867326, 17628597963, 17466682623,
  17304130918, 17140922569, 16977052075, 16812529224, 16647332928, 16481457394, 16314991738, 16147834768, 15979980303, 15811422067,
  15642153622, 15472168413, 15301459763, 15130037969, 14957878868, 14784975339, 14611320066, 14436923604, 14261760272, 14085822281,
  13909120339, 13731627508, 13553392981, 13374369899, 13194530006, 13013864297, 12832363494, 12650018101, 12466839228, 12282795964,
  12097878027, 11912074877, 11725375632, 11537791606, 11349288784, 11159855309, 10969478993, 10778181578, 10585933914, 10392670618,
  10198432238, 10003192302, 9806913695, 9609622276, 9411257885, 9211855946, 9011342064, 8809737440, 8607013282, 8403148767,
  8198127985, 7991926663, 7784519324, 7575887071, 7366006269, 7154852418, 6942401794, 6728622086, 6513509258, 6297007979,
  6079086420, 5859711023, 5638846054, 5416453318, 5192493035, 4966921650, 4739693738, 4510759960, 4280078870, 4047578604,
  3813197364, 3576868121, 3338517353, 3098064371, 2855420750, 2610487928, 2363160345, 2113306906, 1860786646, 1605437463,
  1347069771, 1085461049, 820339637, 551373757, 278142942, 0]

private def c169_out : List Nat :=
[0, 207434317, 414232784, 620395113, 825921016, 1030810205, 1235062392, 1438677290, 1641654611, 1843994068,
  2045695375, 2246758245, 2447182392, 2646967531, 2846113377, 3044619646, 3242486054, 3439712319, 3636298158, 3832243290,
  4027547434, 4222210310, 4416231640, 4609611145, 4802348549, 4994443575, 5185895949, 5376705396, 5566871644, 5756394421,
  5945273456, 6133508479, 6321099222, 6508045418, 6694346801, 6880003106, 7065014070, 7249379430, 7433098926, 7616172298,
  7798599287, 7980379636, 8161513090, 8341999394, 8521838295, 8701029542, 8879572884, 9057468073, 9234714861, 9411313003,
  9587262253, 9762562369, 9937213108, 10111214230, 10284565497, 10457266670, 10629317513, 10800717791, 10971467271, 11141565720,
  11311012907, 11479808603, 11647952579, 11815444608, 11982284464, 12148471922, 12314006759, 12478888752, 12643117680, 12806693323,
  12969615462, 13131883878, 13293498355, 13454458677, 13614764628, 13774415995, 13933412564, 14091754123, 14249440460, 14406471364,
  14562846626, 14718566035, 14873629383, 15028036462, 15181787063, 15334880980, 15487318005, 15639097932, 15790220554, 15940685665,
  16090493060, 16239642533, 16388133877, 16535966887, 16683141357, 16829657081, 16975513853, 17120711466, 17265249712, 17409128384,
  17552347273, 17694906170, 17836804866, 17978043149, 18118620808, 18258537630, 18397793401, 18536387905, 18674320925, 18811592243,
  18948201638, 19084148888, 19219433768, 19354056053, 19488015513, 19621311917, 19753945030, 19885914616, 20017220434, 20147862241,
  20277839790, 20407152830, 20535801107, 20663784360, 20791102326, 20917754736, 21043741315, 21169061784, 21293715855, 21417703236,
  21541023626, 21663676716, 21785662211, 21906979831, 22027629312, 22147610402, 22266922863, 22385566468, 22503541002, 22620846263,
  22737482058, 22853448208, 22968744544, 23083370908, 23197327153, 23310613143, 23423228751, 23535173862, 23646448370, 23757052178,
  23866985200, 23976247359, 24084838587, 24192758825, 24300008023, 24406586141, 24512493147, 24617729018, 24722293739, 24826187302,
  24929409708, 25031960966, 25133841091, 25235050106, 25335588041, 25435454933, 25534650826, 25633175769, 25731029820, 25828213041,
  25924725501, 26020567275, 26115738444, 26210239095, 26304069320, 26397229215, 26489718883, 26581538433, 26672687978, 26763167634,
  26852977522, 26942117767, 27030588499, 27118389852, 27205521963, 27291984973, 27377779027, 27462904273, 27547360862, 27631148947,
  27714268686, 27796720239, 27878503767, 27959619435, 28040067410, 28119847861, 28198960958, 28277406873, 28355185780, 28432297854,
  28508743272, 28584522211, 28659634849, 28734081366, 28807861942, 28880976756, 28953425989, 29025209821, 29096328432, 29166782002,
  29236570711, 29305694741, 29374154278, 29441949508, 29509080615, 29575547782, 29641351188, 29706491011, 29770967428, 29834780611,
  29897930734, 29960417968, 30022242480, 30083404435, 30143903992, 30203741308, 30262916536, 30321429824, 30379281317, 30436471155,
  30492999472, 30548866400, 30604072063, 30658616582, 30712500072, 30765722641, 30818284394, 30870185431, 30921425843, 30972005716,
  31021925129, 31071184153, 31119782851, 31167721280, 31214999487, 31261617513, 31307575387, 31352873133, 31397510763, 31441488281,
  31484805680, 31527462944, 31569460048, 31610796954, 31651473614, 31691489968, 31730845943, 31769541456, 31807576409, 31844950693,
  31881664183, 31917716742, 31953108218, 31987838443, 32021907235, 32055314396, 32088059710, 32120142944, 32151563848, 32182322153,
  32212417571, 32241849794, 32270618494, 32298723321, 32326163904, 32352939848, 32379050733, 32404496114, 32429275520, 32453388453,
  32476834384, 32499612756, 32521722980, 32543164433, 32563936457, 32584038358, 32603469401, 32622228811, 32640315767, 32657729403,
  32674468802, 32690532992, 32705920944, 32720631564, 32734663690, 32748016083, 32760687419, 32772676279, 32783981134, 32794600322,
  32804535596, 32813789051, 32822362932, 32830258912, 32837478643, 32844023731, 32849895788, 32855096404, 32859627150, 32863489575,
  32866685182, 32869215480, 32871081958, 32872286082, 32872829301, 32872713013, 32871938572, 32870507363, 32868420806, 32865680191,
  32862286760, 32858241844, 32853546726, 32848202698, 32842211171, 32835573336, 32828290335, 32820363319, 32811793474, 32802581909,
  32792729710, 32782237944, 32771107656, 32759339869, 32746935617, 32733895911, 32720221711, 32705913956, 32690973594, 32675401552,
  32659198798, 32642366216, 32624904571, 32606814671, 32588097302, 32568753783, 32548784393, 32528189884, 32506970986, 32485128407,
  32462662833, 32439574926, 32415865326, 32391534649, 32366583455, 32341012315, 32314821777, 32288012364, 32260584577, 32232538893,
  32203875728, 32174595511, 32144698647, 32114185515, 32083056471, 32051311806, 32018951826, 31985976812, 31952387018, 31918182672,
  31883363977, 31847931109, 31811884218, 31775223385, 31737948706, 31700060250, 31661558057, 31622442140, 31582712483, 31542369561,
  31501414251, 31459846350, 31417665716, 31374872085, 31331465163, 31287444717, 31242810388, 31197561787, 31151699053, 31105221727,
  31058129314, 31010421287, 30962097083, 30913156103, 30863597712, 30813421341, 30762626279, 30711211780, 30659177056, 30606521389,
  30553243911, 30499343714, 30444819958, 30389671649, 30333898090, 30277498311, 30220471180, 30162815519, 30104530100, 30045613649,
  29986064963, 29925882664, 29865065321, 29803611449, 29741519508, 29678788033, 29615415366, 29551399790, 29486739525, 29421432930,
  29355478202, 29288873160, 29221615878, 29153704282, 29085136093, 29015909197, 28946021137, 28875469679, 28804252163, 28732366069,
  28659808722, 28586577340, 28512669062, 28438080901, 28362809736, 28286852353, 28210205416, 28132865465, 28054828918, 27976092025,
  27896651032, 27816501880, 27735640345, 27654062031, 27571762353, 27488736530, 27404979570, 27320486255, 27235251128, 27149268470,
  27062532352, 26975036452, 26886774121, 26797738350, 26707921735, 26617316438, 26525914143, 26433705997, 26340682572, 26246833719,
  26152148510, 26056615118, 25960220658, 25862950998, 25764790467, 25665721503, 25565724119, 25464774233, 25363434806, 25261765677,
  25159794092, 25057425630, 24954658488, 24851486577, 24747912322, 24643933864, 24539549323, 24434756798, 24329549982, 24223931326,
  24117898869, 24011450630, 23904584607, 23797294254, 23689572942, 23581427713, 23472865694, 23363866274, 23254422594, 23144551202,
  23034245205, 22923507143, 22812358706, 22700764118, 22588716234, 22476217547, 22363275484, 22249877841, 22136022187, 22021706053,
  21906926962, 21791682394, 21675974904, 21559801943, 21443155757, 21326033690, 21208438329, 21090366987, 20971827583, 20852806736,
  20733285458, 20613271689, 20492762544, 20371848717, 20250355904, 20128364388, 20005871155, 19882873148, 19759367270, 19635350379,
  19510819290, 19385770773, 19260195651, 19134096507, 19007469970, 18880312619, 18752620984, 18624391541, 18495614525, 18366292504,
  18236421793, 18105998663, 17975019302, 17843473383, 17711363462, 17578685570, 17445435648, 17311609583, 17177203195, 17042212236,
  16906632386, 16770452326, 16633674524, 16496294437, 16358307441, 16219708831, 16080493820, 15940745310, 15800531672, 15659671563,
  15518174589, 15376020466, 15233203687, 15089734033, 14945590410, 14800767018, 14655352967, 14509247057, 14362443102, 14214934817,
  14066715758, 13917779362, 13768118944, 13617744793, 13466632739, 13314775652, 13162166207, 13008814950, 12854696191, 12699802131,
  12544143469, 12387693257, 12230500677, 12072518860, 11913719539, 11754093698, 11593632047, 11432325077, 11270183886, 11107177550,
  10943295774, 10778528003, 10612863343, 10446313090, 10278843214, 10110441843, 9941096772, 9770829725, 9599611533, 9427376795,
  9254166039, 9079952771, 8904699856, 8728433129, 8551092407, 8372713089, 8193220753, 8012636573, 7830931728, 7648085365,
  7464081542, 7278895951, 7092503078, 6904883989, 6716015008, 6525871592, 6334429970, 6141657783, 5947550941, 5752054056,
  5555135238, 5356760863, 5156895125, 4955499752, 4752534879, 4547956858, 4341720161, 4133775336, 3924080811, 3712564582,
  3499164693, 3283813936, 3066438585, 2846957714, 2625282622, 2401314423, 2174947165, 1946049276, 1714479195, 1480074051,
  1242643236, 1001962796, 757758922, 509696255, 257347166, 0]

private def c170_out : List Nat :=
[0, 194815855, 389022211, 582618986, 775606098, 967983467, 1159751013, 1350908659, 1541456329, 1731393946,
  1920721437, 2109438729, 2297545751, 2485042432, 2671928703, 2858204497, 3043869747, 3228924388, 3413368356, 3597201588,
  3780424023, 3963035601, 4145036264, 4326425953, 4507204613, 4687372189, 4866928627, 5045873874, 5224207880, 5401930594,
  5579041968, 5755541954, 5931430506, 6106707578, 6281373127, 6455427110, 6628869485, 6801700212, 6973919251, 7145526564,
  7316522114, 7486905865, 7656677782, 7825837831, 7994385979, 8162322194, 8329646445, 8496358703, 8662458938, 8827947123,
  8992823230, 9157087233, 9320739107, 9483778828, 9646206371, 9808021714, 9969224834, 10129815710, 10289794321, 10449160646,
  10607914665, 10766056360, 10923585711, 11080502700, 11236807309, 11392499521, 11547579318, 11702046684, 11855901601, 12009144054,
  12161774026, 12313791500, 12465196461, 12615988892, 12766168777, 12915736100, 13064690844, 13213032992, 13360762528, 13507879433,
  13654383691, 13800275283, 13945554190, 14090220392, 14234273870, 14377714603, 14520542570, 14662757748, 14804360113, 14945349642,
  15085726308, 15225490085, 15364640945, 15503178859, 15641103796, 15778415724, 15915114608, 16051200413, 16186673102, 16321532635,
  16455778970, 16589412064, 16722431871, 16854838343, 16986631429, 17117811076, 17248377227, 17378329823, 17507668802, 17636394099,
  17764505645, 17892003367, 18018887190, 18145157033, 18270812813, 18395854441, 18520281825, 18644094867, 18767293464, 18889877508,
  19011846887, 19133201480, 19253941163, 19374065803, 19493575261, 19612469391, 19730748039, 19848411041, 19965458225, 20081889430,
  20197704502, 20312903301, 20427485698, 20541451574, 20654800819, 20767533332, 20879649019, 20991147795, 21102029585, 21212294320,
  21321941940, 21430972392, 21539385631, 21647181620, 21754360329, 21860921734, 21966865820, 22072192577, 22176902002, 22280994100,
  22384468880, 22487326359, 22589566559, 22691189508, 22792195242, 22892583802, 22992355233, 23091509587, 23190046921, 23287967296,
  23385270779, 23481957441, 23578027357, 23673480607, 23768317275, 23862537450, 23956141224, 24049128693, 24141499957, 24233255120,
  24324394290, 24414917577, 24504825095, 24594116961, 24682793294, 24770854220, 24858299863, 24945130351, 25031345815, 25116946386,
  25201932199, 25286303391, 25370060100, 25453202466, 25535730630, 25617644736, 25698944928, 25779631351, 25859704152, 25939163479,
  26018009479, 26096242301, 26173862094, 26250869008, 26327263192, 26403044796, 26478213969, 26552770860, 26626715618, 26700048392,
  26772769329, 26844878576, 26916376279, 26987262583, 27057537632, 27127201567, 27196254529, 27264696657, 27332528087, 27399748958,
  27466359412, 27532359587, 27597749619, 27662529641, 27726699783, 27790260171, 27853210927, 27915552171, 27977284021, 28038406591,
  28098919990, 28158824323, 28218119690, 28276806187, 28334883903, 28392352925, 28449213332, 28505465198, 28561108592, 28616143577,
  28670570210, 28724388542, 28777598616, 28830200470, 28882194137, 28933579642, 28984357004, 29034526233, 29084087332, 29133040294,
  29181385107, 29229121748, 29276250186, 29322770380, 29368682280, 29413985828, 29458680954, 29502767578, 29546245611, 29589114953,
  29631375493, 29673027108, 29714069663, 29754503011, 29794326993, 29833541436, 29872146155, 29910140951, 29947525610, 29984299904,
  30020463590, 30056016410, 30090958089, 30125288337, 30159006846, 30192113289, 30224607323, 30256488586, 30287756694, 30318411246,
  30348451818, 30377877966, 30406689222, 30434885095, 30462465069, 30489428603, 30515775130, 30541504054, 30566614750, 30591106563,
  30614978806, 30638230760, 30660861669, 30682870741, 30704257144, 30725020005, 30745158406, 30764671383, 30783557922, 30801816954,
  30819447353, 30836447929, 30852817423, 30868554501, 30883657744, 30898125638, 30911956560, 30925148756, 30937703703, 30949622857,
  30960908019, 30971561139, 30981583600, 30990976767, 30999741961, 31007880509, 31015393720, 31022282883, 31028549269, 31034194104,
  31039218622, 31043624038, 31047411548, 31050582329, 31053137513, 31055078186, 31056405469, 31057120519, 31057224364, 31056717986,
  31055602459, 31053878809, 31051548072, 31048611405, 31045069748, 31040923993, 31036175042, 31030823836, 31024871237, 31018318088,
  31011165213, 31003413417, 30995063485, 30986116212, 30976572374, 30966432697, 30955697886, 30944368657, 30932445708, 30919929777,
  30906821521, 30893121480, 30878830239, 30863948361, 30848476940, 30832416038, 30815766189, 30798527906, 30780701681, 30762287985,
  30743287268, 30723699959, 30703526464, 30682767134, 30661422332, 30639492400, 30616977657, 30593878401, 30570194906, 30545927388,
  30521076077, 30495641179, 30469622877, 30443021331, 30415836640, 30388068916, 30359718248, 30330784699, 30301268310, 30271169095,
  30240487044, 30209222121, 30177374225, 30144943268, 30111929138, 30078331694, 30044150771, 30009386174, 29974038199, 29938107542,
  29901593827, 29864496737, 29826815839, 29788550669, 29749700823, 29710265776, 29670244972, 29629638382, 29588445382, 29546665316,
  29504297493, 29461341190, 29417795649, 29373660077, 29328933746, 29283615791, 29237705310, 29191201362, 29144103075, 29096409430,
  29048119368, 28999231901, 28949745886, 28899660477, 28848974558, 28797686852, 28745796037, 28693300744, 28640199556, 28586491131,
  28532173951, 28477246448, 28421707000, 28365553931, 28308785641, 28251400339, 28193396176, 28134771241, 28075523762, 28015651805,
  27955153065, 27894025488, 27832266875, 27769874823, 27706847094, 27643181110, 27578874516, 27513924533, 27448328523, 27382083694,
  27315187148, 27247635910, 27179426879, 27110556823, 27041022418, 26970820219, 26899946658, 26828398047, 26756170530, 26683260250,
  26609663047, 26535374597, 26460390404, 26384705788, 26308315871, 26231215570, 26153399574, 26074862336, 25995598051, 25915600704,
  25834863891, 25753380881, 25671144588, 25588147534, 25504381808, 25419839024, 25334510265, 25248386042, 25161456148, 25073709604,
  24985134537, 24895718022, 24805445893, 24714302458, 24622270143, 24529328962, 24435454861, 24341192959, 24246541516, 24151560371,
  24056276770, 23960596292, 23864517134, 23768033207, 23671146936, 23573856462, 23476159905, 23378055364, 23279536532, 23180605860,
  23081261387, 22981501132, 22881323093, 22780720724, 22679687396, 22578230151, 22476356116, 22374044680, 22271288984, 22168105575,
  22064487562, 21960437484, 21855977030, 21751070425, 21645710525, 21539899822, 21433645743, 21326936083, 21219768412, 21112140262,
  21004049155, 20895492571, 20786473065, 20676988087, 20567029884, 20456595800, 20345688423, 20234305065, 20122453645, 20010120782,
  19897287488, 19783961703, 19670140542, 19555914699, 19441109870, 19325806338, 19210001088, 19093691065, 18976873170, 18859544262,
  18741701156, 18623340623, 18504453484, 18385042324, 18265103771, 18144634404, 18023630753, 17902089294, 17780000261, 17657366224,
  17534183497, 17410448351, 17286156973, 17161299038, 17035877101, 16909887193, 16783325255, 16656187174, 16528468770, 16400165795,
  16271273929, 16141781853, 16011692035, 15880999932, 15749700920, 15617790294, 15485263267, 15352202740, 15218677086, 15084504961,
  14949695971, 14814229831, 14678101036, 14541319366, 14403863726, 14265728317, 14127002250, 13987584324, 13847468352, 13706648051,
  13565116976, 13422868564, 13279896130, 13136209963, 12991785893, 12846616790, 12700695328, 12554032054, 12406601279, 12258395203,
  12109424525, 11959662297, 11809157701, 11657863868, 11505752531, 11352814674, 11199041007, 11044422021, 10888968814, 10732650462,
  10575456670, 10417376883, 10258400207, 10098537938, 9937756046, 9776042659, 9613385571, 9449806507, 9285276299, 9119729544,
  8953206771, 8785681487, 8617116555, 8447537812, 8276885074, 8105193740, 7932389388, 7758493192, 7583476331, 7407317952,
  7230002112, 7051504505, 6871799616, 6690868510, 6508687513, 6325232081, 6140478443, 5954394240, 5766975381, 5578166480,
  5387935646, 5196249255, 5003071501, 4808364112, 4612087222, 4414197184, 4214648470, 4013391629, 3810385088, 3605556843,
  3398844938, 3190182165, 2979494798, 2766701911, 2551714803, 2334434587, 2114755313, 1892545408, 1667663310, 1439946150,
  1209203318, 975210862, 737694972, 496320288, 250659182, 0]

private def c171_out : List Nat :=
[0, 190945323, 381292520, 571041568, 760192442, 948745119, 1136699577, 1324055794, 1510813751, 1696973427,
  1882534804, 2067497863, 2251862588, 2435628962, 2618796970, 2801366598, 2983337831, 3164710657, 3345485064, 3525661041,
  3705238578, 3884217666, 4062598295, 4240380459, 4417564150, 4594149362, 4770136090, 4945524329, 5120314076, 5294505328,
  5468098083, 5641092339, 5813488096, 5985285354, 6156484114, 6327084377, 6497086146, 6666489423, 6835294212, 7003500517,
  7171108343, 7338117696, 7504528582, 7670341007, 7835554979, 8000170506, 8164187596, 8327606258, 8490426501, 8652648335,
  8814271770, 8975296817, 9135723487, 9295551791, 9454781740, 9613413346, 9771446621, 9928881577, 10085718226, 10241956580,
  10397596652, 10552638454, 10707081999, 10860927299, 11014174366, 11166823212, 11318873849, 11470326289, 11621180543, 11771436622,
  11921094537, 12070154298, 12218615915, 12366479397, 12513744753, 12660411990, 12806481116, 12951952138, 13096825061, 13241099889,
  13384776627, 13527855278, 13670335843, 13812218323, 13953502717, 14094189023, 14234277238, 14373767358, 14512659376, 14650953284,
  14788649072, 14925746730, 15062246244, 15198147599, 15333450777, 15468155760, 15602262525, 15735771049, 15868681305, 16000993265,
  16132706897, 16263822166, 16394339034, 16524257462, 16653577405, 16782298817, 16910421647, 17037945841, 17164871341, 17291198084,
  17416926005, 17542055033, 17666585093, 17790516106, 17913847986, 18036580644, 18158713983, 18280247903, 18401182296, 18521517048,
  18641252038, 18760387139, 18878922215, 18996857123, 19114191710, 19230925815, 19347059285, 19462591977, 19577523757, 19691854500,
  19805584095, 19918712438, 20031239433, 20143164992, 20254489036, 20365211492, 20475332296, 20584851390, 20693768724, 20802084255,
  20909797946, 21016909768, 21123419699, 21229327722, 21334633826, 21439338007, 21543440267, 21646940614, 21749839061, 21852135627,
  21953830336, 22054923218, 22155414309, 22255303651, 22354591288, 22453277271, 22551361655, 22648844500, 22745725868, 22842005828,
  22937684451, 23032761813, 23127237993, 23221113074, 23314387142, 23407060287, 23499132602, 23590604183, 23681475130, 23771745546,
  23861415535, 23950485204, 24038954663, 24126824026, 24214093409, 24300762927, 24386832699, 24472302846, 24557173489, 24641444752,
  24725116760, 24808189640, 24890663519, 24972538526, 25053814791, 25134492443, 25214571614, 25294052435, 25372935038, 25451219555,
  25528906118, 25605994860, 25682485912, 25758379406, 25833675473, 25908374244, 25982475849, 26055980418, 26128888078, 26201198957,
  26272913181, 26344030874, 26414552159, 26484477157, 26553805988, 26622538770, 26690675618, 26758216648, 26825161980, 26891511730,
  26957266012, 27022424936, 27086988608, 27150957132, 27214330607, 27277109128, 27339292790, 27400881682, 27461875890, 27522275495,
  27582080572, 27641291192, 27699907421, 27757929319, 27815356941, 27872190336, 27928429547, 27984074612, 28039125562, 28093582421,
  28147445209, 28200713936, 28253388609, 28305469228, 28356955785, 28407848264, 28458146641, 28507850884, 28556960952, 28605476797,
  28653398361, 28700725576, 28747458366, 28793596645, 28839140316, 28884089274, 28928443401, 28972202571, 29015366646, 29057935475,
  29099908897, 29141286738, 29182068811, 29222254917, 29261844843, 29300838364, 29339235238, 29377035211, 29414238014, 29450843360,
  29486850949, 29522260464, 29557071569, 29591283913, 29624897125, 29657910816, 29690324577, 29722137980, 29753350575, 29783961893,
  29813971440, 29843378699, 29872183129, 29900384164, 29927981211, 29954973650, 29981360831, 30007142075, 30032316672, 30056883877,
  30080842912, 30104192961, 30126933170, 30149062643, 30170580440, 30191485575, 30211777013, 30231453665, 30250514384, 30268957961,
  30286783118, 30303988502, 30320572678, 30336534115, 30351871176, 30366582093, 30380668270, 30394131092, 30406971927, 30419192484,
  30430794621, 30441779635, 30452148802, 30461903357, 30471044542, 30479573579, 30487491674, 30494800013, 30501499740, 30507592005,
  30513077941, 30517958662, 30522235264, 30525908798, 30528980271, 30531450725, 30533321237, 30534592758, 30535266193, 30535342538,
  30534822743, 30533707767, 30531998692, 30529696382, 30526801656, 30523315342, 30519238307, 30514571341, 30509315216, 30503470684,
  30497038478, 30490019314, 30482413916, 30474222991, 30465447196, 30456087168, 30446143556, 30435616989, 30424508138, 30412817594,
  30400545832, 30387693370, 30374260708, 30360248872, 30345657863, 30330488152, 30314740189, 30298414404, 30281511205, 30264030981,
  30245974100, 30227340908, 30208131695, 30188346766, 30167986403, 30147050867, 30125540397, 30103455211, 30080795467, 30057561338,
  30033752974, 30009370502, 29984414028, 29958883595, 29932779261, 29906101060, 29878849004, 29851023079, 29822623247, 29793649446,
  29764101589, 29733979523, 29703283110, 29672012186, 29640166563, 29607746024, 29574750327, 29541179715, 29507034831, 29472315252,
  29437020615, 29401150439, 29364704216, 29327681496, 29290081708, 29251904253, 29213149054, 29173815444, 29133902723, 29093410159,
  29052336987, 29010682407, 28968445584, 28925625750, 28882221999, 28838233389, 28793658940, 28748497741, 28702748734, 28656410823,
  28609482980, 28561964026, 28513853077, 28465148979, 28415850420, 28365956043, 28315464445, 28264374175, 28212683855, 28160391935,
  28107496814, 28053996837, 27999890297, 27945175563, 27889850813, 27833914167, 27777363685, 27720197564, 27662413843, 27604010189,
  27544984519, 27485334608, 27425058027, 27364152512, 27302615461, 27240444492, 27177636804, 27114189736, 27050100473, 26985366095,
  26919983605, 26853949883, 26787261678, 26719915645, 26651908323, 26583236125, 26513895349, 26443882122, 26373192573, 26301822527,
  26229767649, 26157023431, 26083585183, 26009448019, 25934606847, 25859056351, 25782790979, 25705804923, 25628092165, 25549646301,
  25470460603, 25390527989, 25309840987, 25228391696, 25146171742, 25063172222, 24979383665, 24894795886, 24809397933, 24723177964,
  24636123091, 24548219194, 24459450633, 24369799899, 24279247083, 24187768232, 24095903312, 24003650591, 23911008329, 23818036365,
  23724761945, 23631090647, 23537020669, 23442545923, 23347668833, 23252387540, 23156700163, 23060604803, 22964095152, 22867173661,
  22769838369, 22672087294, 22573918435, 22475325247, 22376301100, 22276853036, 22176988182, 22076685927, 21975939412, 21874765184,
  21773156352, 21671115455, 21568664182, 21465766758, 21362416039, 21258614517, 21154369619, 21049669140, 20944510650, 20838891681,
  20732809755, 20626262352, 20519252027, 20411776230, 20303827208, 20195402305, 20086504109, 19977129931, 19867287692, 19756964009,
  19646139896, 19534823291, 19423011311, 19310794648, 19197998999, 19084704648, 18970908579, 18856607737, 18741799023, 18626479296,
  18510645371, 18394294019, 18277416061, 18160014082, 18042084710, 17923624524, 17804630053, 17685097775, 17565017923, 17444393066,
  17323219520, 17201493554, 17079211357, 16956362603, 16832949846, 16708969119, 16584416361, 16459287460, 16333578237, 16207284443,
  16080401758, 15952918863, 15824838226, 15696155304, 15566865473, 15436964028, 15306446182, 15175394836, 15043878363, 14911715418,
  14778915609, 14645458650, 14511339035, 14376566545, 14241120086, 14104993858, 13968276971, 13830868226, 13692761435, 13553950315,
  13414428421, 13274189190, 13133225936, 12991548950, 12849134061, 12705974138, 12562061857, 12417407764, 12271986170, 12125789275,
  11978827778, 11831074730, 11682579315, 11533294663, 11383192507, 11232263830, 11080499343, 10927889538, 10774445512, 10620136341,
  10464951730, 10308881124, 10151913628, 9994060539, 9835287828, 9675583622, 9514935715, 9353365832, 9190844804, 9027307230,
  8862793638, 8697277535, 8530721784, 8363152222, 8194508665, 8024826511, 7854031340, 7682144325, 7509136645, 7334987446,
  7159680787, 6983192360, 6805496652, 6626574727, 6446402910, 6264956659, 6082212202, 5898137179, 5712727501, 5525927780,
  5337706127, 5148028916, 4956860343, 4764162134, 4569894425, 4374013568, 4176474035, 3977226375, 3776229015, 3573409951,
  3368707227, 3162053635, 2953375449, 2742591743, 2529613816, 2314342781, 2096672687, 1876471963, 1653599046, 1427891066,
  1199157415, 967174139, 731667430, 492301927, 248650002, 0]

private def c172_m0 : List Nat :=
[0, 188951711, 377311270, 565078676, 752253930, 938837033, 1124827987, 1310226794, 1495033458, 1679247983,
  1862870373, 2045900634, 2228338772, 2410184794, 2591438706, 2772100518, 2952170237, 3131647874, 3310533438, 3488826940,
  3666528392, 3843637806, 4020155194, 4196080570, 4371413948, 4546155342, 4720304768, 4893862241, 5066827778, 5239201396,
  5410983112, 5582172945, 5752770913, 5922777035, 6092191331, 6261013820, 6429244524, 6596883463, 6763930659, 6930386134,
  7096249911, 7261522012, 7426202460, 7590291279, 7753788493, 7916694126, 8079008202, 8240730746, 8401861783, 8562401337,
  8722349434, 8881706099, 9040471358, 9198645236, 9356227758, 9513218949, 9669618835, 9825427441, 9980644792, 10135270912,
  10289305827, 10442749560, 10595602136, 10747863579, 10899533911, 11050613156, 11201101336, 11350998473, 11500304588, 11649019702,
  11797143835, 11944677006, 12091619234, 12237970536, 12383730928, 12528900427, 12673479047, 12817466801, 12960863703, 13103669763,
  13245884991, 13387509396, 13528542984, 13668985762, 13808837733, 13948098900, 14086769264, 14224848823, 14362337574, 14499235513,
  14635542632, 14771258922, 14906384371, 15040918965, 15174862688, 15308215521, 15440977442, 15573148427, 15704728448, 15835717475,
  15966115475, 16095922411, 16225138242, 16353762924, 16481796410, 16609238648, 16736089583, 16862349155, 16988017299, 17113093947,
  17237579025, 17361472454, 17484774150, 17607484023, 17729601978, 17851127913, 17972061721, 18092403286, 18212152486, 18331309191,
  18449873264, 18567844558, 18685222917, 18802008193, 18918200249, 19033798954, 19148804187, 19263215837, 19377033804, 19490257995,
  19602888326, 19714924720, 19826367107, 19937215425, 20047469618, 20157129637, 20266195440, 20374666992, 20482544265, 20589827236,
  20696515888, 20802610212, 20908110203, 21013015862, 21117327196, 21221044218, 21324166945, 21426695400, 21528629611, 21629969611,
  21730715438, 21830867136, 21930424753, 22029388341, 22127757957, 22225533661, 22322715517, 22419303593, 22515297961, 22610698697,
  22705505879, 22799719590, 22893339915, 22986366942, 23078800763, 23170641472, 23261889167, 23352543947, 23442605915, 23532075174,
  23620951832, 23709235999, 23796927786, 23884027306, 23970534673, 24056450002, 24141773412, 24226505020, 24310644947, 24394193314,
  24477150243, 24559515857, 24641290279, 24722473633, 24803066044, 24883067637, 24962478536, 25041298867, 25119528755, 25197168325,
  25274217701, 25350677007, 25426546367, 25501825903, 25576515737, 25650615990, 25724126781, 25797048230, 25869380453, 25941123566,
  26012277683, 26082842916, 26152819375, 26222207169, 26291006403, 26359217184, 26426839621, 26493873821, 26560319887, 26626177919,
  26691448013, 26756130262, 26820224755, 26883731576, 26946650810, 27008982535, 27070726826, 27131883753, 27192453380, 27252435767,
  27311830968, 27370639033, 27428860005, 27486493922, 27543540816, 27600000714, 27655873635, 27711159592, 27765858592, 27819970635,
  27873495716, 27926433823, 27978784937, 28030549030, 28081726066, 28132316002, 28182318786, 28231734357, 28280562645, 28328803572,
  28376457050, 28423522980, 28470001256, 28515891759, 28561194361, 28605908923, 28650035296, 28693573319, 28736522818, 28778883608,
  28820655492, 28861838259, 28902431684, 28942435531, 28981849549, 29020673471, 29058907017, 29096549891, 29133601782, 29170062361,
  29205931283, 29241208186, 29275892689, 29309984393, 29343482879, 29376387709, 29408698425, 29440414546, 29471535570, 29502060972,
  29531990201, 29561322683, 29590057816, 29618194971, 29645733491, 29672672690, 29699011849, 29724750217, 29749887009, 29774421402,
  29798352536, 29821679509, 29844401377, 29866517148, 29888025783, 29908926188, 29929217214, 29948897649, 29967966213, 29986421552,
  30004262230, 30021486717, 30038093378, 30054080447, 30069449292, 30084201263, 30098337691, 30111859891, 30124769516, 30137068370,
  30148757697, 30159838722, 30170312628, 30180180606, 30189443829, 30198103452, 30206160612, 30213616404, 30220471929, 30226728271,
  30232386497, 30237447655, 30241912749, 30245782739, 30249058621, 30251741425, 30253832057, 30255331376, 30256240334, 30256559836,
  30256290797, 30255434253, 30253991026, 30251961892, 30249347636, 30246149082, 30242366978, 30238002054, 30233055022, 30227526574,
  30221417384, 30214728138, 30207459501, 30199612091, 30191186506, 30182183356, 30172603231, 30162446765, 30151714509, 30140406902,
  30128524425, 30116067540, 30103037234, 30089433475, 30075256697, 30060507315, 30045185724, 30029292297, 30012827388, 29995791330,
  29978184435, 29960006961, 29941259178, 29921941336, 29902053663, 29881596365, 29860569628, 29838973578, 29816808357, 29794074084,
  29770770856, 29746898747, 29722457770, 29697447954, 29671869303, 29645721799, 29619005400, 29591720039, 29563865625, 29535442044,
  29506449114, 29476886671, 29446754524, 29416052456, 29384780226, 29352937564, 29320524685, 29287542200, 29253989663, 29219866685,
  29185172761, 29149907359, 29114070005, 29077660106, 29040677039, 29003120702, 28964990406, 28926285429, 28887005017, 28847148384,
  28806714709, 28765703137, 28724112879, 28681943009, 28639192566, 28595860550, 28551946030, 28507447931, 28462365138, 28416696604,
  28370441134, 28323597823, 28276165501, 28228142839, 28179528464, 28130320957, 28080518852, 28030120755, 27979125102, 27927530277,
  27875334613, 27822536388, 27769133957, 27715125486, 27660509082, 27605282794, 27549444807, 27492993148, 27435925474, 27378239692,
  27319933568, 27261004663, 27201450704, 27141269081, 27080457405, 27019012868, 26956932802, 26894214386, 26830854694, 26766850725,
  26702199355, 26636897328, 26570941298, 26504327801, 26437053249, 26369113939, 26300505999, 26231225557, 26161268441, 26090630318,
  26019306686, 25947292858, 25874583955, 25801174893, 25727060363, 25652234824, 25576692478, 25500427320, 25423432962, 25345702691,
  25267229444, 25188005769, 25108023788, 25027275153, 24945750989, 24863441856, 24780337606, 24696427325, 24611699217, 24526140445,
  24439736946, 24352473145, 24264331610, 24175292523, 24085332043, 23994987199, 23904256285, 23813137570, 23721629314, 23629791356,
  23537650942, 23445113651, 23352177679, 23258836939, 23165093855, 23070946568, 22976393197, 22881431843, 22786056198, 22690268713,
  22594067427, 22497450359, 22400415507, 22302956325, 22205066184, 22106752126, 22008021278, 21908853029, 21809240520, 21709200298,
  21608725472, 21507818581, 21406501314, 21304737896, 21202521183, 21099853667, 20996742775, 20893176302, 20789151818, 20684666855,
  20579718935, 20474305538, 20368429219, 20262087428, 20155272412, 20047981515, 19940217325, 19831977153, 19723268920, 19614079243,
  19504389136, 19394206537, 19283528563, 19172445907, 19060784265, 18948623920, 18835961857, 18722795021, 18609120313, 18494934592,
  18380234673, 18265017327, 18149273375, 18033005402, 17916210036, 17798883856, 17681023391, 17562625119, 17443679273, 17324188423,
  17204148883, 17083556924, 16962408733, 16840693985, 16718415235, 16595568514, 16472149762, 16348154867, 16223579650, 16098419862,
  15972671183, 15846322294, 15719375663, 15591826747, 15463670922, 15334903483, 15205519643, 15075602303, 14945219836, 14814190897,
  14682525094, 14550202141, 14417216532, 14283578048, 14149265595, 14014273373, 13878690492, 13742415753, 13605442968, 13467765854,
  13329377966, 13190272741, 13050443494, 12909900514, 12768619631, 12626593714, 12483815439, 12340295352, 12196007764, 12050944875,
  11905117384, 11758498342, 11611136933, 11462986287, 11314018137, 11164223466, 11013592985, 10862117186, 10709807166, 10556632001,
  10402581396, 10247644796, 10091811307, 9935092224, 9777453519, 9618883319, 9459369418, 9298933541, 9137546519, 8975142951,
  8811763365, 8647381268, 8481959523, 8315523967, 8148014416, 7979466269, 7809805104, 7639052095, 7467178421, 7294163228,
  7119990575, 6944636154, 6768074452, 6590286533, 6411248722, 6230936477, 6049326026, 5866385009, 5682109337, 5496443623,
  5309355976, 5120812771, 4930778204, 4739214001, 4546080298, 4351333447, 4154927920, 3956814266, 3756950912, 3555265854,
  3351697136, 3146177550, 2938633370, 2728983670, 2517139749, 2303002720, 2086466632, 1867399914, 1645661003, 1421087029,
  1193487384, 962638115, 728265412, 490033915, 247515996, 0]

private def c172_out : List Nat :=
[0, 188943189, 377294250, 565053184, 752219991, 938794672, 1124777230, 1310167667, 1494965987, 1679172194,
  1862786292, 2045808287, 2228238185, 2410075994, 2591321720, 2771975372, 2952036959, 3131506490, 3310383976, 3488669427,
  3666362856, 3843464274, 4019973694, 4195891130, 4371216596, 4545950106, 4720091676, 4893641322, 5066599061, 5238964909,
  5410738884, 5581921005, 5752511290, 5922509758, 6091916429, 6260731323, 6428954461, 6596585864, 6763625553, 6930073551,
  7095929881, 7261194565, 7425867626, 7589949089, 7753438977, 7916337314, 8078644125, 8240359434, 8401483267, 8562015648,
  8721956603, 8881306157, 9040064335, 9198231163, 9355806667, 9512790872, 9669183803, 9824985485, 9980195944, 10134815204,
  10288843290, 10442280227, 10595126039, 10747380749, 10899044381, 11050116958, 11200598503, 11350489037, 11499788582, 11648497158,
  11796614786, 11944141485, 12091077273, 12237422168, 12383176187, 12528339345, 12672911657, 12816893137, 12960283797, 13103083649,
  13245292702, 13386910965, 13527938446, 13668375150, 13808221081, 13947476241, 14086140632, 14224214252, 14361697098, 14498589165,
  14634890446, 14770600932, 14905720611, 15040249470, 15174187492, 15307534658, 15440290947, 15572456334, 15704030792, 15835014290,
  15965406795, 16095208270, 16224418675, 16353037966, 16481066096, 16608503013, 16735348661, 16861602981, 16987265908, 17112337374,
  17236817305, 17360705622, 17484002241, 17606707072, 17728820020, 17850340983, 17971269853, 18091606516, 18211350849, 18330502723,
  18449062000, 18567028533, 18684402166, 18801182752, 18917370153, 19032964239, 19147964888, 19262371990, 19376185444, 19489405158,
  19602031047, 19714063035, 19825501051, 19936345033, 20046594926, 20156250681, 20265312256, 20373779615, 20481652730, 20588931579,
  20695616145, 20801706418, 20907202394, 21012104074, 21116411464, 21220124578, 21323243432, 21425768050, 21527698459, 21629034693,
  21729776790, 21829924794, 21929478752, 22028438717, 22126804745, 22224576896, 22321755235, 22418339830, 22514330752, 22609728077,
  22704531884, 22798742255, 22892359276, 22985383035, 23077813623, 23169651134, 23260895666, 23351547319, 23441606194, 23531072396,
  23619946032, 23708227212, 23795916048, 23883012651, 23969517136, 24055429619, 24140750217, 24225479049, 24309616235, 24393161896,
  24476116154, 24558479131, 24640250951, 24721431738, 24802021616, 24882020711, 24961429147, 25040247050, 25118474544, 25196111754,
  25273158805, 25349615821, 25425482925, 25500760239, 25575447885, 25649545985, 25723054658, 25795974022, 25868304195, 25940045292,
  26011197427, 26081760712, 26151735257, 26221121170, 26289918557, 26358127525, 26425748183, 26492780637, 26559224991, 26625081344,
  26690349793, 26755030430, 26819123345, 26882628622, 26945546344, 27007876591, 27069619437, 27130774952, 27191343200, 27251324241,
  27310718129, 27369524914, 27427744639, 27485377342, 27542423054, 27598881802, 27654753606, 27710038478, 27764736426, 27818847450,
  27872371544, 27925308696, 27977658887, 28029422089, 28080598267, 28131187376, 28181189365, 28230604173, 28279431730, 28327671958,
  28375324768, 28422390062, 28468867733, 28514757663, 28560059723, 28604773775, 28648899669, 28692437244, 28735386326, 28777746730,
  28819518259, 28860700701, 28901293833, 28941297418, 28980711204, 29019534925, 29057768301, 29095411035, 29132462816, 29168923315,
  29204792188, 29240069072, 29274753586, 29308845331, 29342343888, 29375248819, 29407559666, 29439275948, 29470397163, 29500922785,
  29530852264, 29560185025, 29588920466, 29617057959, 29644596846, 29671536441, 29697876025, 29723614847, 29748752122, 29773287027,
  29797218702, 29820546245, 29843268711, 29865385109, 29886894399, 29907795488, 29928087226, 29947768401, 29966837733, 29985293869,
  30003135372, 30020360712, 30036968253, 30052956230, 30068326011, 30083078945, 30097216364, 30110739582, 30123650253, 30135950179,
  30147640604, 30158722754, 30169197812, 30179066968, 30188331395, 30196992248, 30205050664, 30212507737, 30219364569, 30225622243,
  30231281826, 30236344366, 30240810867, 30244682289, 30247959627, 30250643912, 30252736049, 30254236898, 30255147410, 30255468490,
  30255201053, 30254346134, 30252904556, 30250877094, 30248264533, 30245067697, 30241287334, 30236924174, 30231978928, 30226452289,
  30220344931, 30213657539, 30206390778, 30198545266, 30190121601, 30181120393, 30171542232, 30161387751, 30150657502, 30139351922,
  30127471494, 30115016679, 30101988464, 30088386817, 30074212172, 30059464943, 30044145525, 30028254292, 30011791597, 29994757773,
  29977153132, 29958977931, 29940232441, 29920916912, 29901031571, 29880576625, 29859552259, 29837958600, 29815795789, 29793063945,
  29769763164, 29745893521, 29721455028, 29696447714, 29670871584, 29644726620, 29618012779, 29590729994, 29562878174, 29534457204,
  29505466903, 29475907107, 29445777624, 29415078238, 29383808707, 29351968762, 29319558617, 29286578883, 29253029113, 29218908919,
  29184217797, 29148955213, 29113120694, 29076713646, 29039733446, 29002179993, 28964052596, 28925350535, 28886073055, 28846219370,
  28805788658, 28764780066, 28723192803, 28681025944, 28638278527, 28594949553, 28551038090, 28506543062, 28461463355, 28415797923,
  28369545569, 28322705390, 28275276214, 28227256713, 28178645514, 28129441197, 28079642296, 28029247418, 27978254998, 27926663420,
  27874471017, 27821676067, 27768276925, 27714271756, 27659658669, 27604435711, 27548601068, 27492152766, 27435088463, 27377406065,
  27319103338, 27260177844, 27200627309, 27140449123, 27079640897, 27018199823, 26956123232, 26893408304, 26830052113, 26766051658,
  26701403814, 26636105325, 26570152846, 26503542912, 26436271935, 26368336212, 26299731871, 26230455040, 26160501547, 26089867060,
  26018547074, 25946536905, 25873831672, 25800426292, 25726315456, 25651493622, 25575954993, 25499693563, 25422702944, 25344976423,
  25266506937, 25187287034, 25107308836, 25026563995, 24945043636, 24862738319, 24779637896, 24695731453, 24611007193, 24525452280,
  24439052650, 24351792729, 24263655084, 24174619897, 24084663328, 23994322394, 23903595391, 23812480587, 23720976242, 23629142195,
  23537005691, 23444472310, 23351540249, 23258203419, 23164464246, 23070320870, 22975771410, 22880813967, 22785442232, 22689658657,
  22593461282, 22496848124, 22399817182, 22302361911, 22204475680, 22106165533, 22007438596, 21908274257, 21808665658, 21708629347,
  21608158431, 21507255450, 21405942094, 21304182587, 21201969785, 21099306179, 20996199198, 20892636636, 20788616063, 20684135010,
  20579191000, 20473781514, 20367909105, 20261571225, 20154760120, 20047473134, 19939712855, 19831476594, 19722772272, 19613586506,
  19503900310, 19393721622, 19283047559, 19171968813, 19060311081, 18948154646, 18835496494, 18722333568, 18608662771, 18494480961,
  18379784953, 18264571518, 18148831477, 18032567414, 17915775958, 17798453688, 17680597134, 17562202772, 17443260837, 17323773897,
  17203738267, 17083150218, 16962005938, 16840295100, 16718020260, 16595177449, 16471762608, 16347771624, 16223200317, 16098044440,
  15972299672, 15845954693, 15719011972, 15591466966, 15463315051, 15334551522, 15205171593, 15075258164, 14944879608, 14813854580,
  14682192687, 14549873645, 14416891947, 14283257374, 14148948832, 14013960521, 13878381551, 13742110723, 13605141849, 13467468646,
  13329084669, 13189983355, 13050158018, 12909618949, 12768341976, 12626319970, 12483545606, 12340029430, 12195745752, 12050686773,
  11904863192, 11758248061, 11610890563, 11462743827, 11313779588, 11163988828, 11013362258, 10861890370, 10709584261, 10556413006,
  10402366311, 10247433622, 10091604043, 9934888871, 9777254076, 9618687786, 9459177796, 9298745830, 9137362719, 8974963062,
  8811587387, 8647209200, 8481791366, 8315359720, 8147854079, 7979309842, 7809652587, 7638903488, 7467033724, 7294022442,
  7119853700, 6944503190, 6767945399, 6590161391, 6411127491, 6230819156, 6049212616, 5866275510, 5682003749, 5496341945,
  5309258208, 5120718914, 4930688257, 4739127965, 4545998173, 4351255233, 4154853617, 3956743873, 3756884429, 3555203282,
  3351638474, 3146122799, 2938582529, 2728936740, 2517096729, 2302963611, 2086431434, 1867368627, 1645633627, 1421063564,
  1193467830, 962622471, 728253679, 490026093, 247512085, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 635 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 505 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104671503 105482910 1000000 tailC_130_1024 505 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 356734641166 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    356734641166 * 811407 ^ 120 ≤ 5 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 635, (runPrimalTours 635 130 1024 120 (gsInitList180 635)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 635) (b := 130) (epsP := 1024) (s_sub_b := 505) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104671503) (bp := 105482910) (p := 811407) (q := 1000000)
    (D := 1000000000) (A := 356734641166) (B := 5) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 635 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 466) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 635 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 465) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 635 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 464) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 635 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 463) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 635 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 463) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 635 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 635 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 635 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 635 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 635 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 635 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 635 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 635 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 188940387 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 635 W14_D_FIN W14_EPS_172 (runCone 635 w14OuterCone c172_out) = 188940387 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 188940387 D24 (2789026 * 2789026) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 635 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 635 635 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 635 635 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 635, (gsSchedUQ24_180 635 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 635 w14OuterStages = (runPrimalTours 635 172 W14_EPS_172 17 (runPrimalTours 635 171 W14_EPS_172 4 (runPrimalTours 635 170 W14_EPS_172 4 (runPrimalTours 635 169 W14_EPS_172 3 (runPrimalTours 635 130 W14_EPS_PRE 120 (gsInitList180 635)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 635 w14OuterStages = (runPrimalTours 635 172 44000 17 (runPrimalTours 635 171 44000 4 (runPrimalTours 635 170 44000 4 (runPrimalTours 635 169 44000 3 (runPrimalTours 635 130 1024 120 (gsInitList180 635)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 635, (runPrimalTours 635 169 44000 3 (runPrimalTours 635 130 1024 120 (gsInitList180 635))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 635, (runPrimalTours 635 170 44000 4 (runPrimalTours 635 169 44000 3 (runPrimalTours 635 130 1024 120 (gsInitList180 635)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 635, (runPrimalTours 635 171 44000 4 (runPrimalTours 635 170 44000 4 (runPrimalTours 635 169 44000 3 (runPrimalTours 635 130 1024 120 (gsInitList180 635))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 635 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 635) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 635) (le_refl 635)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 635) (le_refl 635)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 188940387 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 635 W14_D_FIN W14_EPS_172
            (runCone 635 w14OuterCone (gsSchedUQ24_180 635 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 635 W14_D_FIN W14_EPS_172 (runCone 635 w14OuterCone c172_out) := hmono_n
      _ = 188940387 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((188940387 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2789026 * 2789026 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
