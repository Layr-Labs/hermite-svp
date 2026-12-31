import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 636` Hermite Multiplier (`gamma = 2813584 / 10000 = 281.358400`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x4 -> 170x3 -> 171x4 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `189234557` (`gamma_exact = 281.358392 <= 281.358400`).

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
def W14_GAMMA_NUM : Nat := 2813584
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 4 W14_EPS_172
  , .primal 170 3 W14_EPS_172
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
[0, 1603938880, 3202825984, 4796661312, 6385444864, 7969176640, 9547856640, 11121484864, 12690061312, 14253585984,
  15812058880, 17365480000, 18913849344, 20457166912, 21995432704, 23528646720, 25056808960, 26579919424, 28097978112, 29610985024,
  31118940160, 32621843520, 34119695104, 35612494912, 37100242944, 38582939200, 40060583680, 41533176384, 43000717312, 44463206464,
  45920643840, 47373029440, 48820363264, 50262645312, 51699875584, 53132054080, 54559180800, 55981255744, 57398278912, 58810250304,
  60217169920, 61619037760, 63015853824, 64407618112, 65794330624, 67175991360, 68552600320, 69924157504, 71290662912, 72652116544,
  74008518400, 75359868480, 76706166784, 78047413312, 79383608064, 80714751040, 82040842240, 83361881664, 84677869312, 85988805184,
  87294689280, 88595521600, 89891302144, 91182030912, 92467707904, 93748333120, 95023906560, 96294428224, 97559898112, 98820316224,
  100075682560, 101325997120, 102571259904, 103811470912, 105046630144, 106276737600, 107501793280, 108721797184, 109936749312, 111146649664,
  112351498240, 113551295040, 114746040064, 115935733312, 117120374784, 118299964480, 119474502400, 120643988544, 121808422912, 122967805504,
  124122136320, 125271415360, 126415642624, 127554818112, 128688941824, 129818013760, 130942033920, 132061002304, 133174918912, 134283783744,
  135387596800, 136486358080, 137580067584, 138668725312, 139752331264, 140830885440, 141904387840, 142972838464, 144036237312, 145094584384,
  146147879680, 147196123200, 148239314944, 149277454912, 150310543104, 151338579520, 152361564160, 153379497024, 154392378112, 155400207424,
  156402984960, 157400710720, 158393384704, 159381006912, 160363577344, 161341096000, 162313562880, 163280977984, 164243341312, 165200652864,
  166152912640, 167100120640, 168042276864, 168979381312, 169911433984, 170838434880, 171760384000, 172677281344, 173589126912, 174495920704,
  175397662720, 176294352960, 177185991424, 178072578112, 178954113024, 179830596160, 180702027520, 181568407104, 182429734912, 183286010944,
  184137235200, 184983407680, 185824528384, 186660597312, 187491614464, 188317579840, 189138493440, 189954355264, 190765165312, 191570923584,
  192371630080, 193167284800, 193957887744, 194743438912, 195523938304, 196299385920, 197069781760, 197835125824, 198595418112, 199350658624,
  200100847360, 200845984320, 201586069504, 202321102912, 203051084544, 203776014400, 204495892480, 205210718784, 205920493312, 206625216064,
  207324887040, 208019506240, 208709073664, 209393589312, 210073053184, 210747465280, 211416825600, 212081134144, 212740390912, 213394595904,
  214043749120, 214687850560, 215326900224, 215960898112, 216589844224, 217213738560, 217832581120, 218446371904, 219055110912, 219658798144,
  220257433600, 220851017280, 221439549184, 222023029312, 222601457664, 223174834240, 223743159040, 224306432064, 224864653312, 225417822784,
  225965940480, 226509006400, 227047020544, 227579982912, 228107893504, 228630752320, 229148559360, 229661314624, 230169018112, 230671669824,
  231169269760, 231661817920, 232149314304, 232631758912, 233109151744, 233581492800, 234048782080, 234511019584, 234968205312, 235420339264,
  235867421440, 236309451840, 236746430464, 237178357312, 237605232384, 238027055680, 238443827200, 238855546944, 239262214912, 239663831104,
  240060395520, 240451908160, 240838369024, 241219778112, 241596135424, 241967440960, 242333694720, 242694896704, 243051046912, 243402145344,
  243748192000, 244089186880, 244425129984, 244756021312, 245081860864, 245402648640, 245718384640, 246029068864, 246334701312, 246635281984,
  246930810880, 247221288000, 247506713344, 247787086912, 248062408704, 248332678720, 248597896960, 248858063424, 249113178112, 249363241024,
  249608252160, 249848211520, 250083119104, 250312974912, 250537778944, 250757531200, 250972231680, 251181880384, 251386477312, 251586022464,
  251780515840, 251969957440, 252154347264, 252333685312, 252507971584, 252677206080, 252841388800, 253000519744, 253154598912, 253303626304,
  253447601920, 253586525760, 253720397824, 253849218112, 253972986624, 254091703360, 254205368320, 254313981504, 254417542912, 254516052544,
  254609510400, 254697916480, 254781270784, 254859573312, 254932824064, 255001023040, 255064170240, 255122265664, 255175309312, 255223301184,
  255266241280, 255304129600, 255336966144, 255364750912, 255387483904, 255405165120, 255417794560, 255425372224, 255427898112, 255425372224,
  255417794560, 255405165120, 255387483904, 255364750912, 255336966144, 255304129600, 255266241280, 255223301184, 255175309312, 255122265664,
  255064170240, 255001023040, 254932824064, 254859573312, 254781270784, 254697916480, 254609510400, 254516052544, 254417542912, 254313981504,
  254205368320, 254091703360, 253972986624, 253849218112, 253720397824, 253586525760, 253447601920, 253303626304, 253154598912, 253000519744,
  252841388800, 252677206080, 252507971584, 252333685312, 252154347264, 251969957440, 251780515840, 251586022464, 251386477312, 251181880384,
  250972231680, 250757531200, 250537778944, 250312974912, 250083119104, 249848211520, 249608252160, 249363241024, 249113178112, 248858063424,
  248597896960, 248332678720, 248062408704, 247787086912, 247506713344, 247221288000, 246930810880, 246635281984, 246334701312, 246029068864,
  245718384640, 245402648640, 245081860864, 244756021312, 244425129984, 244089186880, 243748192000, 243402145344, 243051046912, 242694896704,
  242333694720, 241967440960, 241596135424, 241219778112, 240838369024, 240451908160, 240060395520, 239663831104, 239262214912, 238855546944,
  238443827200, 238027055680, 237605232384, 237178357312, 236746430464, 236309451840, 235867421440, 235420339264, 234968205312, 234511019584,
  234048782080, 233581492800, 233109151744, 232631758912, 232149314304, 231661817920, 231169269760, 230671669824, 230169018112, 229661314624,
  229148559360, 228630752320, 228107893504, 227579982912, 227047020544, 226509006400, 225965940480, 225417822784, 224864653312, 224306432064,
  223743159040, 223174834240, 222601457664, 222023029312, 221439549184, 220851017280, 220257433600, 219658798144, 219055110912, 218446371904,
  217832581120, 217213738560, 216589844224, 215960898112, 215326900224, 214687850560, 214043749120, 213394595904, 212740390912, 212081134144,
  211416825600, 210747465280, 210073053184, 209393589312, 208709073664, 208019506240, 207324887040, 206625216064, 205920493312, 205210718784,
  204495892480, 203776014400, 203051084544, 202321102912, 201586069504, 200845984320, 200100847360, 199350658624, 198595418112, 197835125824,
  197069781760, 196299385920, 195523938304, 194743438912, 193957887744, 193167284800, 192371630080, 191570923584, 190765165312, 189954355264,
  189138493440, 188317579840, 187491614464, 186660597312, 185824528384, 184983407680, 184137235200, 183286010944, 182429734912, 181568407104,
  180702027520, 179830596160, 178954113024, 178072578112, 177185991424, 176294352960, 175397662720, 174495920704, 173589126912, 172677281344,
  171760384000, 170838434880, 169911433984, 168979381312, 168042276864, 167100120640, 166152912640, 165200652864, 164243341312, 163280977984,
  162313562880, 161341096000, 160363577344, 159381006912, 158393384704, 157400710720, 156402984960, 155400207424, 154392378112, 153379497024,
  152361564160, 151338579520, 150310543104, 149277454912, 148239314944, 147196123200, 146147879680, 145094584384, 144036237312, 142972838464,
  141904387840, 140830885440, 139752331264, 138668725312, 137580067584, 136486358080, 135387596800, 134283783744, 133174918912, 132061002304,
  130942033920, 129818013760, 128688941824, 127554818112, 126415642624, 125271415360, 124122136320, 122967805504, 121808422912, 120643988544,
  119474502400, 118299964480, 117120374784, 115935733312, 114746040064, 113551295040, 112351498240, 111146649664, 109936749312, 108721797184,
  107501793280, 106276737600, 105046630144, 103811470912, 102571259904, 101325997120, 100075682560, 98820316224, 97559898112, 96294428224,
  95023906560, 93748333120, 92467707904, 91182030912, 89891302144, 88595521600, 87294689280, 85988805184, 84677869312, 83361881664,
  82040842240, 80714751040, 79383608064, 78047413312, 76706166784, 75359868480, 74008518400, 72652116544, 71290662912, 69924157504,
  68552600320, 67175991360, 65794330624, 64407618112, 63015853824, 61619037760, 60217169920, 58810250304, 57398278912, 55981255744,
  54559180800, 53132054080, 51699875584, 50262645312, 48820363264, 47373029440, 45920643840, 44463206464, 43000717312, 41533176384,
  40060583680, 38582939200, 37100242944, 35612494912, 34119695104, 32621843520, 31118940160, 29610985024, 28097978112, 26579919424,
  25056808960, 23528646720, 21995432704, 20457166912, 18913849344, 17365480000, 15812058880, 14253585984, 12690061312, 11121484864,
  9547856640, 7969176640, 6385444864, 4796661312, 3202825984, 1603938880, 0]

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
[0, 229340401, 457961332, 685862793, 913044782, 1139507299, 1365250342, 1590273910, 1814578001, 2038162614,
  2261027746, 2483173396, 2704599561, 2925306239, 3145293428, 3364561125, 3583109328, 3800938033, 4018047238, 4234436940,
  4450107136, 4665057823, 4879288998, 5092800657, 5305592797, 5517665415, 5729018508, 5939652072, 6149566104, 6358760601,
  6567235560, 6774990977, 6982026849, 7188343173, 7393939946, 7598817165, 7802974827, 8006412930, 8209131470, 8411130446,
  8612409854, 8812969693, 9012809960, 9211930653, 9410331771, 9608013312, 9804975274, 10001217657, 10196740459, 10391543680,
  10585627319, 10778991375, 10971635849, 11163560740, 11354766049, 11545251777, 11735017925, 11924064494, 12112391485, 12299998900,
  12486886741, 12673055010, 12858503710, 13043232843, 13227242413, 13410532423, 13593102877, 13774953778, 13956085131, 14136496941,
  14316189212, 14495161949, 14673415158, 14850948844, 15027763013, 15203857671, 15379232824, 15553888479, 15727824642, 15901041320,
  16073538521, 16245316251, 16416374519, 16586713331, 16756332696, 16925232621, 17093413114, 17260874183, 17427615836, 17593638082,
  17758940928, 17923524383, 18087388454, 18250533150, 18412958478, 18574664446, 18735651062, 18895918333, 19055466266, 19214294868,
  19372404145, 19529794104, 19686464751, 19842416091, 19997648129, 20152160869, 20305954315, 20459028471, 20611383338, 20763018919,
  20913935214, 21064132223, 21213609945, 21362368378, 21510407519, 21657727363, 21804327905, 21950209138, 22095371052, 22239813638,
  22383536883, 22526540774, 22668825296, 22810390433, 22951236166, 23091362478, 23230769348, 23369456757, 23507424683, 23644673106,
  23781202003, 23917011352, 24052101131, 24186471317, 24320121888, 24453052821, 24585264094, 24716755686, 24847527574, 24977579738,
  25106912157, 25235524811, 25363417681, 25490590748, 25617043994, 25742777403, 25867790958, 25992084644, 26115658448, 26238512356,
  26360646356, 26482060438, 26602754592, 26722728810, 26841983085, 26960517412, 27078331785, 27195426202, 27311800661, 27427455162,
  27542389706, 27656604295, 27770098934, 27882873628, 27994928384, 28106263211, 28216878119, 28326773120, 28435948226, 28544403453,
  28652138817, 28759154335, 28865450026, 28971025911, 29075882012, 29180018352, 29283434956, 29386131849, 29488109059, 29589366614,
  29689904543, 29789722877, 29888821647, 29987200886, 30084860628, 30181800907, 30278021758, 30373523217, 30468305322, 30562368109,
  30655711617, 30748335885, 30840240951, 30931426855, 31021893636, 31111641335, 31200669991, 31288979644, 31376570334, 31463442100,
  31549594982, 31635029019, 31719744249, 31803740711, 31887018441, 31969577475, 32051417849, 32132539596, 32212942750, 32292627342,
  32371593402, 32449840959, 32527370039, 32604180666, 32680272863, 32755646650, 32830302045, 32904239063, 32977457716, 33049958013,
  33121739960, 33192803560, 33263148812, 33332775710, 33401684246, 33469874407, 33537346175, 33604099527, 33670134435, 33735450866,
  33800048782, 33863928138, 33927088882, 33989530957, 34051254298, 34112258833, 34172544482, 34232111156, 34290958759, 34349087184,
  34406496316, 34463186028, 34519156182, 34574406630, 34628937211, 34682747750, 34735838058, 34788207931, 34839857149, 34890785473,
  34940992684, 34990478579, 35039242974, 35087285700, 35134606605, 35181205552, 35227082426, 35272237120, 35316669544, 35360379622,
  35403367292, 35445632505, 35487175226, 35527995433, 35568093116, 35607468277, 35646120929, 35684051098, 35721258820, 35757744141,
  35793507118, 35828547817, 35862866315, 35896462696, 35929337054, 35961489491, 35992920117, 36023629049, 36053616413, 36082882339,
  36111426967, 36139250441, 36166352911, 36192734534, 36218395470, 36243335885, 36267555949, 36291055836, 36313835724, 36335895795,
  36357236239, 36377857257, 36397759053, 36416941831, 36435405797, 36453151157, 36470178118, 36486486885, 36502077663, 36516950662,
  36531106090, 36544544153, 36557265054, 36569268995, 36580556173, 36591126782, 36600981014, 36610119056, 36618541091, 36626247298,
  36633237849, 36639512913, 36645072652, 36649917223, 36654046775, 36657461454, 36660161399, 36662146741, 36663417603, 36663974098,
  36663816330, 36662944395, 36661358378, 36659058353, 36656044382, 36652316517, 36647874799, 36642719255, 36636849899, 36630266732,
  36622969742, 36614958903, 36606234172, 36596795492, 36586642789, 36575775970, 36564194928, 36551899534, 36538889644, 36525165091,
  36510725690, 36495571233, 36479701491, 36463116212, 36445815121, 36427797918, 36409064277, 36389613846, 36369446246, 36348561068,
  36326957875, 36304636198, 36281595537, 36257835359, 36233355094, 36208154136, 36182231840, 36155587522, 36128220454, 36100129866,
  36071314940, 36041774811, 36011508562, 35980515223, 35948793764, 35916343097, 35883162068, 35849249454, 35814603959, 35779224209,
  35743108745, 35706256015, 35668664368, 35630332044, 35591257160, 35551437700, 35510871494, 35469556199, 35427489259, 35384672797,
  35341108981, 35296799859, 35251747318, 35205953290, 35159419671, 35112149040, 35064142616, 35015402224, 34965929654, 34915726659,
  34864794953, 34813136213, 34760752079, 34707644154, 34653813958, 34599263019, 34543992826, 34488004833, 34431300454, 34373881066,
  34315747959, 34256902435, 34197345756, 34137079147, 34076103793, 34014420791, 33952031249, 33888936236, 33825136782, 33760633877,
  33695428472, 33629521478, 33562913764, 33495606108, 33427599299, 33358894085, 33289491174, 33219391232, 33148594883, 33077103384,
  33004918508, 32932040619, 32858470153, 32784207387, 32709252553, 32633605956, 32557267737, 32480237991, 32402517498, 32324106254,
  32245004207, 32165211257, 32084727256, 32003552006, 31921685259, 31839126849, 31755876425, 31671933584, 31587297869, 31501968908,
  31415946135, 31329228929, 31241816754, 31153708873, 31064904932, 30975404219, 30885205811, 30794308723, 30702711905, 30610414243,
  30517414716, 30423712075, 30329304999, 30234192098, 30138371909, 30041843066, 29944603953, 29846652874, 29747988053, 29648607896,
  29548510595, 29447693854, 29346155707, 29243893999, 29140906306, 29037190421, 28932743693, 28827563762, 28721647715, 28614992824,
  28507596160, 28399454657, 28290565151, 28180924314, 28070528649, 27959374540, 27847458217, 27734775750, 27621323057, 27507095840,
  27392089801, 27276300252, 27159722293, 27042350807, 26924180439, 26805205582, 26685420367, 26564818634, 26443393921, 26321139437,
  26198048124, 26074112426, 25949324368, 25823675523, 25697156962, 25569759204, 25441472161, 25312285065, 25182186418, 25051163802,
  24919203810, 24786291892, 24652412152, 24517547103, 24381677304, 24244780911, 24106833013, 23967803913, 23828299165, 23688326691,
  23547873112, 23406919444, 23265473628, 23123532783, 22981187605, 22838263793, 22694841634, 22550918115, 22406490184, 22261554745,
  22116108661, 21970148749, 21823671784, 21676668590, 21529141755, 21381087911, 21232503640, 21083385475, 20933729897, 20783527143,
  20632779786, 20481484145, 20329636494, 20177233025, 20024263415, 19870730224, 19716629488, 19561957152, 19406709107, 19250881178,
  19094469121, 18937468620, 18779868362, 18621670819, 18462871453, 18303465645, 18143448695, 17982815822, 17821649932, 17660019403,
  17497742897, 17334830026, 17171260511, 17007028851, 16842144834, 16676587372, 16510350672, 16343523850, 16176005714, 16007790083,
  15838870681, 15669241070, 15498894695, 15327824879, 15156041919, 14983521652, 14810256957, 14636240518, 14461482890, 14285958392,
  14109659235, 13932596127, 13754742130, 13576146437, 13396762189, 13216561130, 13035534255, 12853672286, 12670965727, 12487425688,
  12303021258, 12117742155, 11931577839, 11744517429, 11556572237, 11367708249, 11177913608, 10987176126, 10795517545, 10602908715,
  10409284253, 10214684707, 10019083605, 9822443832, 9624791247, 9426065690, 9226302585, 9025427537, 8823461747, 8620376423,
  8416150742, 8210768794, 8004206306, 7796437801, 7587444382, 7377202414, 7165687397, 6952875607, 6738734733, 6523260739,
  6306398294, 6088115569, 5868379006, 5647152871, 5424398969, 5200077520, 4974144969, 4746555891, 4517260947, 4286218691,
  4053357259, 3818614853, 3581924444, 3343212510, 3102398362, 2859393575, 2614099587, 2366410838, 2116196233, 1863314807,
  1607604458, 1348875600, 1086905712, 821423134, 552096088, 278504107, 0]

private def eVec130 : List Nat :=
[0, 6776846, 13538930, 20286113, 27018256, 33735219, 40436865, 47123056, 53793656, 60448528,
  67087537, 73710549, 80317429, 86908045, 93482263, 100039952, 106580981, 113105220, 119612538, 126102806,
  132575897, 139031683, 145470036, 151890831, 158293942, 164679244, 171046614, 177395928, 183727063, 190039899,
  196334312, 202610185, 208867395, 215105826, 221325358, 227525874, 233707258, 239869394, 246012165, 252135459,
  258239161, 264323158, 270387338, 276431589, 282455802, 288459865, 294443670, 300407109, 306350073, 312272456,
  318174151, 324055054, 329915059, 335754062, 341571962, 347368654, 353144038, 358898013, 364630478, 370341336,
  376030486, 381697831, 387343275, 392966720, 398568073, 404147237, 409704120, 415238627, 420750668, 426240149,
  431706981, 437151074, 442572337, 447970684, 453346025, 458698275, 464027346, 469333155, 474615615, 479874644,
  485110158, 490322075, 495510314, 500674794, 505815435, 510932158, 516024885, 521093537, 526138039, 531158313,
  536154286, 541125882, 546073028, 550995651, 555893678, 560767038, 565615661, 570439477, 575238416, 580012411,
  584761393, 589485296, 594184055, 598857603, 603505876, 608128811, 612726345, 617298415, 621844959, 626365918,
  630861232, 635330840, 639774686, 644192710, 648584857, 652951070, 657291293, 661605473, 665893554, 670155485,
  674391212, 678600685, 682783851, 686940661, 691071065, 695175016, 699252464, 703303363, 707327667, 711325330,
  715296307, 719240555, 723158029, 727048688, 730912491, 734749395, 738559362, 742342351, 746098325, 749827246,
  753529077, 757203781, 760851323, 764471670, 768064787, 771630640, 775169200, 778680432, 782164309, 785620798,
  789049873, 792451503, 795825663, 799172325, 802491464, 805783055, 809047073, 812283496, 815492299, 818673463,
  821826965, 824952785, 828050904, 831121303, 834163964, 837178870, 840166005, 843125352, 846056898, 848960627,
  851836527, 854684585, 857504789, 860297128, 863061593, 865798172, 868506858, 871187642, 873840517, 876465477,
  879062516, 881631627, 884172808, 886686055, 889171364, 891628733, 894058161, 896459646, 898833190, 901178792,
  903496454, 905786178, 908047966, 910281823, 912487751, 914665756, 916815844, 918938019, 921032290, 923098664,
  925137149, 927147753, 929130486, 931085358, 933012381, 934911564, 936782921, 938626464, 940442207, 942230163,
  943990346, 945722773, 947427458, 949104419, 950753672, 952375234, 953969125, 955535363, 957073967, 958584957,
  960068354, 961524178, 962952453, 964353199, 965726440, 967072200, 968390501, 969681369, 970944829, 972180906,
  973389626, 974571016, 975725104, 976851916, 977951482, 979023829, 980068988, 981086987, 982077858, 983041630,
  983978336, 984888006, 985770674, 986626371, 987455132, 988256989, 989031977, 989780130, 990501483, 991196072,
  991863933, 992505104, 993119624, 993707531, 994268867, 994803672, 995311990, 995793863, 996249336, 996678454,
  997081262, 997457808, 997808139, 998132304, 998430352, 998702332, 998948297, 999168296, 999362384, 999530612,
  999673035, 999789707, 999880684, 999946020, 999985773, 1000000000, 999988758, 999952107, 999890104, 999802811,
  999690286, 999552590, 999389786, 999201935, 998989098, 998751341, 998488724, 998201313, 997889173, 997552367,
  997190961, 996805022, 996394615, 995959807, 995500666, 995017258, 994509652, 993977915, 993422118, 992842328,
  992238616, 991611050, 990959702, 990284642, 989585939, 988863666, 988117895, 987348695, 986556141, 985740303,
  984901254, 984039068, 983153817, 982245575, 981314415, 980360410, 979383635, 978384165, 977362073, 976317434,
  975250322, 974160814, 973048983, 971914906, 970758658, 969580314, 968379950, 967157642, 965913467, 964647500,
  963359817, 962050496, 960719612, 959367243, 957993465, 956598355, 955181989, 953744445, 952285800, 950806132,
  949305516, 947784031, 946241753, 944678761, 943095131, 941490941, 939866268, 938221190, 936555784, 934870129,
  933164300, 931438377, 929692436, 927926555, 926140811, 924335283, 922510047, 920665181, 918800762, 916916868,
  915013576, 913090964, 911149108, 909188087, 907207977, 905208855, 903190799, 901153885, 899098191, 897023793,
  894930769, 892819194, 890689146, 888540701, 886373936, 884188928, 881985751, 879764484, 877525201, 875268042,
  872993143, 870700642, 868390674, 866063373, 863718872, 861357304, 858978801, 856583491, 854171505, 851742972,
  849298017, 846836768, 844359349, 841865886, 839356502, 836831319, 834290458, 831734041, 829162186, 826575013,
  823972640, 821355183, 818722759, 816075482, 813413467, 810736827, 808045675, 805340122, 802620280, 799886257,
  797138163, 794376107, 791600196, 788810536, 786007233, 783190392, 780360117, 777516512, 774659679, 771789719,
  768906735, 766010825, 763102090, 760180628, 757246536, 754299913, 751340855, 748369456, 745385813, 742390019,
  739382167, 736362351, 733330663, 730287193, 727232033, 724165273, 721087001, 717997306, 714896276, 711783999,
  708660560, 705526046, 702380541, 699224131, 696056899, 692878929, 689690303, 686491103, 683281410, 680061306,
  676830869, 673590181, 670339318, 667078361, 663807386, 660526471, 657235691, 653935124, 650624843, 647304925,
  643975442, 640636469, 637288079, 633930343, 630563335, 627187125, 623801784, 620407382, 617003989, 613591674,
  610170505, 606740552, 603301881, 599854560, 596398654, 592934231, 589461355, 585980092, 582490506, 578992661,
  575486621, 571972448, 568450206, 564919956, 561381760, 557835679, 554281774, 550720105, 547150731, 543573712,
  539989107, 536396974, 532797371, 529190355, 525575984, 521954314, 518325401, 514689301, 511046069, 507395760,
  503738428, 500074128, 496402914, 492724837, 489039951, 485348309, 481649963, 477944964, 474239965, 470534966,
  466829967, 463124968, 459419969, 455714970, 452009971, 448304972, 444599973, 440894974, 437189975, 433484976,
  429779977, 426074978, 422369979, 418664980, 414959981, 411254982, 407549983, 403844984, 400139985, 396434986,
  392729987, 389024988, 385319989, 381614990, 377909991, 374204992, 370499993, 366794994, 363089995, 359384996,
  355679997, 351974998, 348269999, 344565000, 340860000, 337155000, 333450000, 329745000, 326040000, 322335000,
  318630000, 314925000, 311220000, 307515000, 303810000, 300105000, 296400000, 292695000, 288990000, 285285000,
  281580000, 277875000, 274170000, 270465000, 266760000, 263055000, 259350000, 255645000, 251940000, 248235000,
  244530000, 240825000, 237120000, 233415000, 229710000, 226005000, 222300000, 218595000, 214890000, 211185000,
  207480000, 203775000, 200070000, 196365000, 192660000, 188955000, 185250000, 181545000, 177840000, 174135000,
  170430000, 166725000, 163020000, 159315000, 155610000, 151905000, 148200000, 144495000, 140790000, 137085000,
  133380000, 129675000, 125970000, 122265000, 118560000, 114855000, 111150000, 107445000, 103740000, 100035000,
  96330000, 92625000, 88920000, 85215000, 81510000, 77805000, 74100000, 70395000, 66690000, 62985000,
  59280000, 55575000, 51870000, 48165000, 44460000, 40755000, 37050000, 33345000, 29640000, 25935000,
  22230000, 18525000, 14820000, 11115000, 7410000, 3705000, 0]

private def u130 : List Nat :=
[0, 229340402, 457961333, 685862794, 913044783, 1139507300, 1365250343, 1590273911, 1814578002, 2038162615,
  2261027747, 2483173397, 2704599562, 2925306240, 3145293429, 3364561126, 3583109329, 3800938034, 4018047239, 4234436941,
  4450107137, 4665057824, 4879288999, 5092800658, 5305592798, 5517665416, 5729018509, 5939652073, 6149566105, 6358760602,
  6567235561, 6774990979, 6982026851, 7188343175, 7393939948, 7598817167, 7802974829, 8006412932, 8209131472, 8411130448,
  8612409856, 8812969695, 9012809962, 9211930655, 9410331773, 9608013314, 9804975276, 10001217659, 10196740461, 10391543682,
  10585627321, 10778991377, 10971635851, 11163560742, 11354766051, 11545251779, 11735017927, 11924064496, 12112391487, 12299998902,
  12486886743, 12673055012, 12858503712, 13043232845, 13227242415, 13410532426, 13593102880, 13774953781, 13956085134, 14136496944,
  14316189215, 14495161952, 14673415161, 14850948847, 15027763016, 15203857674, 15379232827, 15553888482, 15727824645, 15901041323,
  16073538524, 16245316254, 16416374522, 16586713334, 16756332699, 16925232624, 17093413117, 17260874186, 17427615839, 17593638085,
  17758940931, 17923524386, 18087388457, 18250533153, 18412958481, 18574664449, 18735651065, 18895918336, 19055466269, 19214294871,
  19372404148, 19529794107, 19686464754, 19842416094, 19997648133, 20152160873, 20305954319, 20459028475, 20611383342, 20763018923,
  20913935218, 21064132227, 21213609949, 21362368382, 21510407523, 21657727367, 21804327909, 21950209142, 22095371056, 22239813642,
  22383536887, 22526540778, 22668825300, 22810390437, 22951236170, 23091362482, 23230769352, 23369456761, 23507424687, 23644673110,
  23781202007, 23917011356, 24052101135, 24186471321, 24320121892, 24453052825, 24585264098, 24716755690, 24847527578, 24977579742,
  25106912161, 25235524815, 25363417685, 25490590752, 25617043998, 25742777407, 25867790962, 25992084648, 26115658452, 26238512360,
  26360646360, 26482060442, 26602754596, 26722728814, 26841983090, 26960517417, 27078331790, 27195426207, 27311800666, 27427455167,
  27542389711, 27656604300, 27770098939, 27882873633, 27994928389, 28106263216, 28216878124, 28326773125, 28435948231, 28544403458,
  28652138822, 28759154340, 28865450031, 28971025916, 29075882017, 29180018357, 29283434961, 29386131854, 29488109064, 29589366619,
  29689904548, 29789722882, 29888821652, 29987200891, 30084860633, 30181800912, 30278021763, 30373523222, 30468305327, 30562368114,
  30655711622, 30748335890, 30840240956, 30931426860, 31021893641, 31111641340, 31200669996, 31288979649, 31376570339, 31463442105,
  31549594987, 31635029024, 31719744254, 31803740716, 31887018446, 31969577480, 32051417854, 32132539601, 32212942755, 32292627347,
  32371593407, 32449840964, 32527370044, 32604180671, 32680272868, 32755646655, 32830302050, 32904239068, 32977457721, 33049958018,
  33121739965, 33192803565, 33263148817, 33332775715, 33401684251, 33469874412, 33537346180, 33604099532, 33670134440, 33735450871,
  33800048787, 33863928143, 33927088887, 33989530962, 34051254303, 34112258838, 34172544487, 34232111161, 34290958764, 34349087189,
  34406496321, 34463186033, 34519156187, 34574406635, 34628937216, 34682747755, 34735838063, 34788207936, 34839857154, 34890785478,
  34940992689, 34990478584, 35039242979, 35087285705, 35134606610, 35181205557, 35227082431, 35272237125, 35316669549, 35360379627,
  35403367297, 35445632510, 35487175231, 35527995438, 35568093121, 35607468282, 35646120934, 35684051103, 35721258825, 35757744146,
  35793507123, 35828547822, 35862866320, 35896462701, 35929337059, 35961489496, 35992920122, 36023629054, 36053616418, 36082882344,
  36111426972, 36139250446, 36166352916, 36192734539, 36218395475, 36243335890, 36267555954, 36291055841, 36313835729, 36335895800,
  36357236244, 36377857262, 36397759058, 36416941836, 36435405802, 36453151162, 36470178123, 36486486890, 36502077668, 36516950667,
  36531106095, 36544544158, 36557265059, 36569269000, 36580556178, 36591126787, 36600981019, 36610119061, 36618541096, 36626247303,
  36633237854, 36639512918, 36645072657, 36649917228, 36654046780, 36657461459, 36660161404, 36662146746, 36663417608, 36663974103,
  36663816335, 36662944400, 36661358383, 36659058358, 36656044387, 36652316522, 36647874804, 36642719260, 36636849904, 36630266737,
  36622969747, 36614958908, 36606234177, 36596795497, 36586642794, 36575775975, 36564194933, 36551899539, 36538889649, 36525165096,
  36510725695, 36495571238, 36479701496, 36463116217, 36445815126, 36427797923, 36409064282, 36389613851, 36369446251, 36348561073,
  36326957880, 36304636203, 36281595542, 36257835364, 36233355099, 36208154141, 36182231845, 36155587527, 36128220459, 36100129871,
  36071314945, 36041774816, 36011508567, 35980515228, 35948793769, 35916343102, 35883162073, 35849249459, 35814603964, 35779224214,
  35743108750, 35706256020, 35668664373, 35630332049, 35591257165, 35551437705, 35510871499, 35469556204, 35427489264, 35384672802,
  35341108986, 35296799864, 35251747323, 35205953295, 35159419676, 35112149045, 35064142621, 35015402229, 34965929659, 34915726664,
  34864794958, 34813136218, 34760752084, 34707644159, 34653813963, 34599263024, 34543992831, 34488004838, 34431300459, 34373881071,
  34315747964, 34256902440, 34197345761, 34137079152, 34076103798, 34014420796, 33952031254, 33888936241, 33825136787, 33760633881,
  33695428476, 33629521482, 33562913768, 33495606112, 33427599303, 33358894089, 33289491178, 33219391236, 33148594887, 33077103388,
  33004918512, 32932040623, 32858470157, 32784207391, 32709252557, 32633605960, 32557267741, 32480237995, 32402517502, 32324106258,
  32245004211, 32165211261, 32084727260, 32003552010, 31921685263, 31839126853, 31755876429, 31671933588, 31587297873, 31501968912,
  31415946139, 31329228933, 31241816758, 31153708877, 31064904936, 30975404223, 30885205815, 30794308727, 30702711909, 30610414247,
  30517414720, 30423712079, 30329305003, 30234192102, 30138371913, 30041843070, 29944603957, 29846652878, 29747988057, 29648607900,
  29548510599, 29447693858, 29346155711, 29243894003, 29140906310, 29037190425, 28932743697, 28827563766, 28721647719, 28614992828,
  28507596164, 28399454661, 28290565155, 28180924317, 28070528652, 27959374543, 27847458220, 27734775753, 27621323060, 27507095843,
  27392089804, 27276300255, 27159722296, 27042350810, 26924180442, 26805205585, 26685420370, 26564818637, 26443393924, 26321139440,
  26198048127, 26074112429, 25949324371, 25823675526, 25697156965, 25569759207, 25441472164, 25312285068, 25182186421, 25051163805,
  24919203813, 24786291895, 24652412155, 24517547106, 24381677307, 24244780914, 24106833016, 23967803916, 23828299168, 23688326694,
  23547873115, 23406919447, 23265473631, 23123532786, 22981187608, 22838263796, 22694841637, 22550918118, 22406490187, 22261554748,
  22116108664, 21970148752, 21823671787, 21676668593, 21529141758, 21381087914, 21232503643, 21083385478, 20933729900, 20783527145,
  20632779788, 20481484147, 20329636496, 20177233027, 20024263417, 19870730226, 19716629490, 19561957154, 19406709109, 19250881180,
  19094469123, 18937468622, 18779868364, 18621670821, 18462871455, 18303465647, 18143448697, 17982815824, 17821649934, 17660019405,
  17497742899, 17334830028, 17171260513, 17007028853, 16842144836, 16676587374, 16510350674, 16343523852, 16176005716, 16007790085,
  15838870683, 15669241072, 15498894697, 15327824881, 15156041921, 14983521654, 14810256959, 14636240520, 14461482892, 14285958394,
  14109659237, 13932596129, 13754742132, 13576146439, 13396762191, 13216561132, 13035534257, 12853672288, 12670965729, 12487425690,
  12303021260, 12117742157, 11931577841, 11744517430, 11556572238, 11367708250, 11177913609, 10987176127, 10795517546, 10602908716,
  10409284254, 10214684708, 10019083606, 9822443833, 9624791248, 9426065691, 9226302586, 9025427538, 8823461748, 8620376424,
  8416150743, 8210768795, 8004206307, 7796437802, 7587444383, 7377202415, 7165687398, 6952875608, 6738734734, 6523260740,
  6306398295, 6088115570, 5868379007, 5647152872, 5424398970, 5200077521, 4974144970, 4746555892, 4517260948, 4286218692,
  4053357260, 3818614854, 3581924445, 3343212511, 3102398363, 2859393576, 2614099588, 2366410839, 2116196234, 1863314808,
  1607604459, 1348875601, 1086905713, 821423135, 552096089, 278504108, 0]

private def c169_out : List Nat :=
[0, 203514483, 406397920, 608650074, 810270711, 1011259599, 1211616508, 1411341209, 1610433475, 1808893082,
  2006719807, 2203913429, 2400473730, 2596400493, 2791693504, 2986352550, 3180377420, 3373767906, 3566523802, 3758644903,
  3950131007, 4140981914, 4331197426, 4520777347, 4709721483, 4898029642, 5085701635, 5272737274, 5459136374, 5644898752,
  5830024226, 6014512618, 6198363750, 6381577448, 6564153538, 6746091850, 6927392216, 7108054469, 7288078444, 7467463979,
  7646210914, 7824319090, 8001788350, 8178618541, 8354809509, 8530361105, 8705273180, 8879545587, 9053178182, 9226170823,
  9398523369, 9570235681, 9741307622, 9911739057, 10081529852, 10250679876, 10419189000, 10587057095, 10754284035, 10920869695,
  11086813952, 11252116685, 11416777773, 11580797099, 11744174545, 11906909996, 12069003337, 12230454456, 12391263242, 12551429584,
  12710953373, 12869834502, 13028072864, 13185668353, 13342620866, 13498930298, 13654596547, 13809619512, 13963999092, 14117735186,
  14270827696, 14423276523, 14575081569, 14726242736, 14876759928, 15026633048, 15175861999, 15324446686, 15472387014, 15619682886,
  15766334208, 15912340883, 16057702817, 16202419913, 16346492076, 16489919209, 16632701216, 16774837999, 16916329460, 17057175501,
  17197376023, 17336930926, 17475840108, 17614103467, 17751720900, 17888692301, 18025017565, 18160696584, 18295729248, 18430115445,
  18563855063, 18696947986, 18829394096, 18961193273, 19092345394, 19222850334, 19352707965, 19481918154, 19610480767, 19738395666,
  19865662708, 19992281748, 20118252634, 20243575212, 20368249322, 20492274799, 20615651472, 20738379165, 20860457696, 20981886875,
  21102666505, 21222796382, 21342276293, 21461106036, 21579285424, 21696814283, 21813692450, 21929919774, 22045496113, 22160421336,
  22274695322, 22388317960, 22501289149, 22613608798, 22725276824, 22836293155, 22946657728, 23056370487, 23165431386, 23273840388,
  23381597463, 23488702591, 23595155758, 23700956959, 23806106196, 23910603479, 24014448825, 24117642260, 24220183817, 24322073535,
  24423311459, 24523897642, 24623832143, 24723115027, 24821746365, 24919726233, 25017054713, 25113731893, 25209757866, 25305132731,
  25399856591, 25493929554, 25587351734, 25680123249, 25772244221, 25863714778, 25954535049, 26044705170, 26134225282, 26223095527,
  26311316051, 26398887004, 26485808539, 26572080811, 26657703979, 26742678205, 26827003653, 26910680490, 26993708886, 27076089011,
  27157821039, 27238905146, 27319341509, 27399130306, 27478271718, 27556765926, 27634613112, 27711813461, 27788367156, 27864274383,
  27939535327, 28014150174, 28088119110, 28161442322, 28234119996, 28306152318, 28377539474, 28448281648, 28518379025, 28587831788,
  28656640119, 28724804200, 28792324213, 28859200346, 28925432783, 28991021708, 29055967300, 29120269737, 29183929194, 29246945842,
  29309319850, 29371051387, 29432140616, 29492587699, 29552392792, 29611556048, 29670077615, 29727957635, 29785196248, 29841793588,
  29897749784, 29953064959, 30007739232, 30061772716, 30115165516, 30167917734, 30220029465, 30271500798, 30322331817, 30372522598,
  30422073210, 30470983715, 30519254165, 30566884607, 30613875078, 30660225607, 30705936214, 30751006910, 30795437696, 30839228565,
  30882379498, 30924890467, 30966761435, 31007992352, 31048583158, 31088533780, 31127844135, 31166514126, 31204543644, 31241932566,
  31278680757, 31314788067, 31350254332, 31385079372, 31419262993, 31452804985, 31485705122, 31517963159, 31549578835, 31580551871,
  31610881969, 31640568810, 31669612057, 31698011351, 31725766312, 31752876537, 31779341599, 31805161048, 31830334406, 31854861170,
  31878740809, 31901972762, 31924556438, 31946491215, 31967776436, 31988411409, 32008395405, 32027727655, 32046407349, 32064433632,
  32081805602, 32098522306, 32114582736, 32129985827, 32144730450, 32158815405, 32172239417, 32185001125, 32197099073, 32208531694,
  32219297289, 32229397499, 32238834311, 32247609861, 32255725713, 32263183411, 32269984455, 32276130350, 32281622581, 32286462612,
  32290651889, 32294191810, 32297083782, 32299329189, 32300929398, 32301885754, 32302199555, 32301872054, 32300904538, 32299298327,
  32297054612, 32294174536, 32290659335, 32286510194, 32281728309, 32276314995, 32270271348, 32263598416, 32256297255, 32248368959,
  32239814543, 32230635002, 32220831310, 32210404420, 32199355266, 32187684791, 32175393917, 32162483515, 32148954435, 32134807537,
  32120043661, 32104663687, 32088668413, 32072058518, 32054834724, 32036997733, 32018548779, 31999488057, 31979816236, 31959533963,
  31938641864, 31917140542, 31895030578, 31872312530, 31848986936, 31825054274, 31800515035, 31775369689, 31749618680, 31723262431,
  31696301341, 31668735749, 31640566007, 31611792443, 31582415361, 31552435041, 31521851700, 31490665569, 31458876854, 31426485736,
  31393492370, 31359896886, 31325699388, 31290899953, 31255498592, 31219495329, 31182890162, 31145683062, 31107873971, 31069462804,
  31030449966, 30990836266, 30950621434, 30909805258, 30868387408, 30826367524, 30783745304, 30740520325, 30696692131, 30652260796,
  30607225795, 30561586570, 30515342528, 30468493043, 30421037452, 30372975058, 30324305228, 30275027190, 30225140134, 30174643212,
  30123535644, 30071816501, 30019484814, 29966539684, 29912980057, 29858805176, 29804014012, 29748605374, 29692578025, 29635930681,
  29578662008, 29520770746, 29462255461, 29403114664, 29343346814, 29282950315, 29221923646, 29160265095, 29097972888, 29035045191,
  28971480309, 28907276384, 28842431183, 28776942724, 28710808882, 28644027324, 28576595884, 28508512052, 28439773543, 28370377645,
  28300321787, 28229603243, 28158219180, 28086166687, 28013442726, 27940044127, 27865967626, 27791209838, 27715767254, 27639636244,
  27562813009, 27485293747, 27407074351, 27328150551, 27248517902, 27168171773, 27087107335, 27005319552, 26922803159, 26839552652,
  26755562267, 26670826030, 26585337574, 26499090205, 26412076870, 26324290121, 26235722075, 26146364373, 26056208118, 25965243840,
  25873461345, 25780849664, 25687396927, 25593090208, 25497915331, 25401856585, 25304896366, 25207014645, 25108187301, 25008970416,
  24909423829, 24809574785, 24709328864, 24608684263, 24507634893, 24406183180, 24304327264, 24202065264, 24099395281, 23996311006,
  23892814891, 23788904976, 23684579278, 23579835796, 23474667985, 23369069214, 23263046527, 23156607050, 23049730171, 22942409032,
  22834660181, 22726476725, 22617861204, 22508835308, 22399363261, 22289437919, 22179061774, 22068242253, 21956967151, 21845234038,
  21733040445, 21620383896, 21507261870, 21393676921, 21279626501, 21165102856, 21050103330, 20934630511, 20818681710, 20702264848,
  20585366542, 20467967806, 20350076578, 20231689975, 20112898689, 19993528417, 19873659442, 19753288750, 19632413284, 19511029947,
  19389135597, 19266727049, 19143801074, 19020348493, 18896371890, 18771867894, 18646833085, 18521263991, 18395157089, 18268502614,
  18141303134, 18013554964, 17885254375, 17756397555, 17626974177, 17496986797, 17366431446, 17235304065, 17103600541, 16971316694,
  16838448277, 16704990969, 16570933450, 16436278189, 16301020643, 16165156189, 16028680120, 15891587651, 15753961682, 15615870586,
  15477133018, 15337758585, 15197727003, 15057032765, 14915685652, 14773664570, 14630963719, 14487672209, 14343688841, 14199007427,
  14053621684, 13907525167, 13760711313, 13613173436, 13464921827, 13315932314, 13166197768, 13015710864, 12864482148, 12712485930,
  12559714412, 12406178291, 12251850620, 12096780582, 11940921306, 11784244527, 11626741227, 11468402117, 11309217689, 11149199040,
  10988315245, 10826556010, 10663910781, 10500368662, 10335940950, 10170593615, 10004314785, 9837092255, 9668947749, 9499852098,
  9329739901, 9158651686, 8986560959, 8813430585, 8639286400, 8464068219, 8287811442, 8110441647, 7931980008, 7752397704,
  7571673882, 7389792600, 7206729550, 7022459219, 6836962671, 6650216231, 6462195356, 6272876276, 6082226630, 5890242329,
  5696867985, 5502071708, 5305819874, 5108076677, 4908803845, 4707961513, 4505506033, 4301391877, 4095569593, 3887997609,
  3678603922, 3467326574, 3254098359, 3038845549, 2821487220, 2601934669, 2380089011, 2155844294, 1929068947, 1699621407,
  1467338804, 1232030530, 993472631, 751391299, 505451173, 255224625, 0]

private def c170_out : List Nat :=
[0, 195256155, 389902609, 583939276, 777366071, 970182910, 1162389712, 1353986395, 1544972879, 1735349086,
  1925114938, 2114270359, 2302815274, 2490749609, 2678073292, 2864786252, 3050888418, 3236379722, 3421260097, 3605529476,
  3789187795, 3972234990, 4154670999, 4336495760, 4517709214, 4698311303, 4878301969, 5057681156, 5236448809, 5414604875,
  5592149301, 5769082037, 5945403032, 6121112238, 6296209607, 6470695093, 6644568651, 6817830236, 6990479806, 7162517319,
  7333942734, 7504756012, 7674957114, 7844546002, 8013522641, 8181886995, 8349639030, 8516778712, 8683306010, 8849220892,
  9014523327, 9179213286, 9343290741, 9506755663, 9669608026, 9831847804, 9993474971, 10154489502, 10314891373, 10474680561,
  10633857044, 10792420799, 10950371804, 11107710038, 11264435481, 11420548112, 11576047911, 11730934858, 11885208935, 12038870122,
  12191918400, 12344353751, 12496176156, 12647385597, 12797982055, 12947965511, 13097335947, 13246093344, 13394237683, 13541768945,
  13688687109, 13834992156, 13980684066, 14125762817, 14270228388, 14414080756, 14557319899, 14699945793, 14841958413, 14983357733,
  15124143727, 15264316367, 15403875625, 15542821470, 15681153870, 15818872793, 15955978205, 16092470069, 16228348347, 16363613000,
  16498263987, 16632301264, 16765724785, 16898534502, 17030730365, 17162312321, 17293280314, 17423634287, 17553374178, 17682499923,
  17811011455, 17938908703, 18066191593, 18192860046, 18318913981, 18444353312, 18569177949, 18693387798, 18816982758, 18939962726,
  19062327591, 19184077238, 19305211547, 19425730390, 19545633633, 19664921135, 19783592749, 19901648318, 20019087677, 20135910653,
  20252117081, 20367706808, 20482679691, 20597035600, 20710774414, 20823896022, 20936400320, 21048287214, 21159556618, 21270208455,
  21380242655, 21489659156, 21598457904, 21706638854, 21814201967, 21921147211, 22027474563, 22133184005, 22238275526, 22342749124,
  22446604801, 22549842566, 22652462434, 22754464427, 22855848572, 22956614905, 23056763465, 23156294297, 23255207452, 23353502986,
  23451180960, 23548241440, 23644684496, 23740510203, 23835718641, 23930309893, 24024284047, 24117641195, 24210381432, 24302504858,
  24394011577, 24484901696, 24575175325, 24664832578, 24753873571, 24842298423, 24930107259, 25017300204, 25103877386, 25189838934,
  25275184981, 25359915661, 25444031110, 25527531467, 25610416872, 25692687466, 25774343392, 25855384795, 25935811820, 26015624614,
  26094823324, 26173408098, 26251379085, 26328736434, 26405480295, 26481610818, 26557128152, 26632032447, 26706323852, 26780002517,
  26853068590, 26925522219, 26997363551, 27068592733, 27139209909, 27209215224, 27278608820, 27347390838, 27415561417, 27483120694,
  27550068808, 27616405901, 27682132112, 27747247578, 27811752432, 27875646804, 27938930821, 28001604606, 28063668279, 28125121959,
  28185965760, 28246199792, 28305824160, 28364838966, 28423244305, 28481040268, 28538226941, 28594804405, 28650772735, 28706132000,
  28760882264, 28815023585, 28868556013, 28921479594, 28973794366, 29025500362, 29076597609, 29127086125, 29176965922, 29226237004,
  29274899365, 29322952993, 29370397866, 29417233954, 29463461217, 29509079607, 29554089065, 29598489522, 29642280901, 29685463112,
  29728036056, 29769999623, 29811353691, 29852098127, 29892232784, 29931757504, 29970672116, 30008976434, 30046670261, 30083753384,
  30120225577, 30156086597, 30191336187, 30225974074, 30259999967, 30293413560, 30326214528, 30358402529, 30389977200, 30420938161,
  30451285010, 30481017325, 30510134662, 30538636555, 30566522514, 30593792025, 30620444547, 30646479514, 30671896331, 30696694375,
  30720872992, 30744431496, 30767369169, 30789685256, 30811378966, 30832449469, 30852895893, 30872717321, 30891912790, 30910481287,
  30928421745, 30945733038, 30962413978, 30978463307, 30993879692, 31008661715, 31022807864, 31036316517, 31049185922, 31061417557,
  31073012883, 31083973703, 31094301970, 31103999071, 31113066373, 31121505200, 31129316883, 31136502732, 31143064041, 31149002083,
  31154318087, 31159013290, 31163088909, 31166546144, 31169386174, 31171610134, 31173219113, 31174214234, 31174596657, 31174367413,
  31173527487, 31172077955, 31170019847, 31167354201, 31164082176, 31160204715, 31155722714, 31150637076, 31144948744, 31138658584,
  31131767441, 31124276142, 31116185494, 31107496285, 31098209312, 31088325354, 31077845138, 31066769373, 31055098778, 31042834051,
  31029975935, 31016525088, 31002482053, 30987847416, 30972621744, 30956806133, 30940400647, 30923405822, 30905822174, 30887650197,
  30868890364, 30849543128, 30829608919, 30809088146, 30787981162, 30766288333, 30744010003, 30721146493, 30697698102, 30673665108,
  30649047728, 30623846194, 30598060715, 30571691476, 30544738639, 30517202304, 30489082586, 30460379576, 30431093340, 30401223919,
  30370771331, 30339735567, 30308116593, 30275914310, 30243128632, 30209759449, 30175806622, 30141269988, 30106149354, 30070445018,
  30034157677, 29997286958, 29959832546, 29921794009, 29883170885, 29843962772, 29804169147, 29763789456, 29722823671, 29681271171,
  29639131300, 29596403371, 29553086661, 29509180415, 29464683841, 29419596213, 29373916668, 29327644305, 29280778185, 29233317438,
  29185261046, 29136607953, 29087357171, 29037507560, 28987058275, 28936008202, 28884356065, 28832100545, 28779240274, 28725773837,
  28671699892, 28617016924, 28561723366, 28505817597, 28449297944, 28392162807, 28334410398, 28276038869, 28217046310, 28157430951,
  28097190860, 28036323733, 27974827516, 27912700014, 27849938824, 27786541710, 27722506095, 27657829626, 27592509525, 27526543156,
  27459927728, 27392660344, 27324738031, 27256157689, 27186916088, 27117009905, 27046435696, 26975189895, 26903268815, 26830668602,
  26757385400, 26683415049, 26608753228, 26533395441, 26457337010, 26380573059, 26303098505, 26224908040, 26145996117, 26066356933,
  25985984473, 25904872335, 25823013789, 25740401750, 25657028742, 25572886855, 25487967705, 25402262375, 25315761377, 25228454506,
  25140330784, 25051378339, 24961584247, 24870934344, 24779412938, 24687002457, 24593682916, 24499430262, 24404789808, 24309759812,
  24214400114, 24118737960, 24022678929, 23926221218, 23829358738, 23732093914, 23634424887, 23536349777, 23437866683, 23338969298,
  23239660073, 23139937048, 23039798240, 22939241648, 22838260727, 22736848846, 22635013049, 22532760462, 22430070473, 22326936224,
  22223374263, 22119377697, 22014949066, 21910110060, 21804824903, 21699086451, 21592897195, 21486264564, 21379176352, 21271630129,
  21163623426, 21055153766, 20946218630, 20836820571, 20726957041, 20616620286, 20505807650, 20394521721, 20282759810, 20170529837,
  20057818421, 19944606574, 19830902236, 19716702523, 19602098127, 19486914745, 19371232660, 19255048858, 19138360282, 19021163835,
  18903456375, 18785234717, 18666495631, 18547229940, 18427440227, 18307123121, 18186275201, 18064892997, 17942972985, 17820505400,
  17697492810, 17573931530, 17449817831, 17325147901, 17199911413, 17074110923, 16947742462, 16820801971, 16693285337, 16565188380,
  16436506853, 16307236434, 16177365805, 16046897434, 15915826778, 15784149213, 15651860034, 15518954455, 15385515376, 15251611169,
  15117060491, 14981872948, 14846028256, 14709520908, 14572360685, 14434526493, 14296012532, 14156907912, 14017111434, 13876616910,
  13735418056, 13593508429, 13450881464, 13307530477, 13163465757, 13018663134, 12873115478, 12726815464, 12579773638, 12431964310,
  12283379681, 12134030450, 11983889669, 11833006520, 11681334134, 11528844244, 11375527834, 11221375614, 11066378075, 10910546316,
  10753849411, 10596277066, 10437818726, 10278463497, 10118222675, 9957062230, 9794970290, 9631934650, 9467977034, 9303068273,
  9137142966, 8970241641, 8802337804, 8633394320, 8463437024, 8292405733, 8120335846, 7947152941, 7772878192, 7597482778,
  7420945846, 7243251454, 7064375294, 6884291853, 6702982195, 6520422645, 6336588660, 6151456469, 5964993713, 5777196302,
  5588008848, 5397399461, 5205334517, 5011778210, 4816692268, 4620036826, 4421768236, 4221840970, 4020205576, 3816820482,
  3611613685, 3404523227, 3195481901, 2984415981, 2771244541, 2555878880, 2338220112, 2118162285, 1895573827, 1670313177,
  1442217464, 1211096080, 976725071, 738830629, 497077393, 251037735, 0]

private def c171_out : List Nat :=
[0, 191284519, 381970801, 572058820, 761548551, 950439969, 1138733051, 1326427774, 1513524116, 1700022056,
  1885921574, 2071222651, 2255925268, 2440029407, 2623535051, 2806442185, 2988750794, 3170460863, 3351572379, 3532085330,
  3711999704, 3891315491, 4070032680, 4248151263, 4425671231, 4602592577, 4778915294, 4954639377, 5129764821, 5304291622,
  5478219776, 5651549281, 5824280135, 5996412337, 6167945886, 6338880783, 6509217029, 6678954626, 6848093576, 7016633883,
  7184575550, 7351918582, 7518662984, 7684808762, 7850355922, 8015304471, 8179654416, 8343405766, 8506558529, 8669112714,
  8831068330, 8992425387, 9153183896, 9313343867, 9472905310, 9631868237, 9790232660, 9947998589, 10105166037, 10261735016,
  10417705537, 10573077613, 10727851255, 10882026476, 11035603288, 11188581702, 11340961731, 11492743386, 11643926678, 11794511619,
  11944498219, 12093886489, 12242676438, 12390868077, 12538461414, 12685456457, 12831853215, 12977651694, 13122851900, 13267453839,
  13411457516, 13554862934, 13697670096, 13839879003, 13981489656, 14122502054, 14262916194, 14402732074, 14541949688, 14680569030,
  14818590092, 14956012864, 15092837334, 15229063489, 15364691314, 15499720792, 15634151903, 15767984625, 15901218934, 16033854804,
  16165892205, 16297331106, 16428171472, 16558413265, 16688056445, 16817100968, 16945546787, 17073393851, 17200642105, 17327291492,
  17453341950, 17578793412, 17703645808, 17827899063, 17951553096, 18074607823, 18197063154, 18318918993, 18440175238, 18560831782,
  18680888511, 18800345305, 18919202035, 19037458566, 19155114755, 19272170449, 19388625486, 19504479714, 19619732989, 19734385177,
  19848436154, 19961885808, 20074734035, 20186980740, 20298625834, 20409669238, 20520110880, 20629950695, 20739188626, 20847824622,
  20955858641, 21063290646, 21170120607, 21276348502, 21381974315, 21486998035, 21591419658, 21695239186, 21798456627, 21901071994,
  22003085306, 22104496587, 22205305868, 22305513184, 22405118577, 22504122092, 22602523780, 22700323696, 22797521899, 22894118453,
  22990113426, 23085506890, 23180298920, 23274489596, 23368079000, 23461067220, 23553454345, 23645240468, 23736425686, 23827010099,
  23916993809, 24006376921, 24095159542, 24183341782, 24270923757, 24357905581, 24444287370, 24530069243, 24615251321, 24699833726,
  24783816582, 24867200014, 24949984149, 25032169115, 25113755041, 25194742056, 25275130291, 25354919877, 25434110945, 25512703628,
  25590698058, 25668094368, 25744892690, 25821093156, 25896695898, 25971701048, 26046108736, 26119919093, 26193132248, 26265748330,
  26337767467, 26409189784, 26480015407, 26550244458, 26619877059, 26688913330, 26757353389, 26825197352, 26892445335, 26959097458,
  27025153838, 27090614588, 27155479819, 27219749638, 27283424148, 27346503449, 27408987636, 27470876805, 27532171045, 27592870442,
  27652975078, 27712485028, 27771400363, 27829721149, 27887447446, 27944579310, 28001116791, 28057059932, 28112408771, 28167163339,
  28221323661, 28274889756, 28327861637, 28380239309, 28432022773, 28483212021, 28533807038, 28583807800, 28633214275, 28682026423,
  28730244196, 28777867536, 28824896376, 28871330640, 28917170243, 28962415088, 29007065070, 29051120072, 29094579967, 29137444618,
  29179713875, 29221387577, 29262465550, 29302947608, 29342833552, 29382123169, 29420816234, 29458912507, 29496411733, 29533313643,
  29569617952, 29605324360, 29640432549, 29674942185, 29708852916, 29742164372, 29774876164, 29806987884, 29838499104, 29869409375,
  29899718227, 29929425167, 29958529679, 29987031222, 30014929230, 30042223111, 30068912244, 30094995981, 30120473643, 30145344519,
  30169607866, 30193262906, 30216308823, 30238744764, 30260569832, 30281783089, 30302383549, 30322370177, 30341741884, 30360497524,
  30378635888, 30396155699, 30413055604, 30429334168, 30444989861, 30460021046, 30474425955, 30488205993, 30501362547, 30513896984,
  30525811015, 30537106499, 30547784732, 30557846992, 30567294515, 30576128542, 30584350298, 30591960988, 30598961800, 30605353878,
  30611138373, 30616316418, 30620889128, 30624857600, 30628222887, 30630985995, 30633147967, 30634709881, 30635672688, 30636037293,
  30635804694, 30634975842, 30633551696, 30631533338, 30628921634, 30625717403, 30621921474, 30617534714, 30612557914, 30606991846,
  30600837264, 30594094901, 30586765473, 30578849706, 30570348306, 30561261931, 30551591219, 30541336820, 30530499363, 30519079521,
  30507077883, 30494494926, 30481331170, 30467587113, 30453263783, 30438361182, 30422879780, 30406820029, 30390182358, 30372967178,
  30355174877, 30336805823, 30317860363, 30298338789, 30278241404, 30257568493, 30236320316, 30214497113, 30192099102, 30169126443,
  30145579308, 30121457848, 30096762192, 30071492444, 30045648649, 30019230865, 29992239128, 29964673448, 29936533813, 29907820186,
  29878532504, 29848670681, 29818234565, 29787224018, 29755638878, 29723478955, 29690744035, 29657433875, 29623548719, 29589089209,
  29554054924, 29518445501, 29482260460, 29445499292, 29408161549, 29370246661, 29331754027, 29292683572, 29253034630, 29212806501,
  29171998453, 29130609721, 29088639506, 29046086974, 29002951357, 28959231750, 28914927210, 28870036759, 28824559485, 28778494331,
  28731840201, 28684596069, 28636760755, 28588333376, 28539312778, 28489697650, 28439486635, 28388678330, 28337271285, 28285264122,
  28232655292, 28179443193, 28125626173, 28071202523, 28016170613, 27960528622, 27904274670, 27847406817, 27789923261, 27731822041,
  27673100824, 27613757528, 27553789928, 27493195596, 27431972268, 27370117341, 27307628436, 27244502751, 27180737625, 27116330243,
  27051277686, 26985576958, 26919224939, 26852218377, 26784553930, 26716228135, 26647237407, 26577578042, 26507246170, 26436237918,
  26364549113, 26292175419, 26219112330, 26145355156, 26070899010, 25995738802, 25919869215, 25843284698, 25765979442, 25687947431,
  25609182261, 25529677204, 25449425178, 25368418712, 25286649905, 25204110383, 25120791243, 25036683015, 24951775515, 24866057789,
  24779517997, 24692143252, 24603919433, 24514830901, 24424860146, 24333987261, 24242188292, 24150003254, 24057430415, 23964468035,
  23871175953, 23777581415, 23683589999, 23589199903, 23494405039, 23399207831, 23303606420, 23207598925, 23111183447, 23014353678,
  22917112069, 22819456659, 22721385466, 22622896489, 22523983183, 22424638918, 22324870736, 22224685764, 22124063391, 22022996758,
  21921502412, 21819573462, 21717212447, 21614441056, 21511223514, 21407552677, 21303431037, 21198866021, 21093845424, 20988366816,
  20882427729, 20776025685, 20669158164, 20561827721, 20454031806, 20345762666, 20237017645, 20127799331, 20018105035, 19907942678,
  19797298877, 19686154646, 19574517923, 19462385825, 19349849044, 19236733277, 19123118808, 19009002621, 18894381661, 18779252829,
  18663612984, 18547458941, 18430787471, 18313589395, 18195867298, 18077617808, 17958837504, 17839522915, 17719670519, 17599270549,
  17478325574, 17356831910, 17234785826, 17112183511, 16989014639, 16865281764, 16740980919, 16616108043, 16490659024, 16364629683,
  16238015771, 16110812968, 15983009955, 15854609200, 15725606160, 15595996211, 15465774648, 15334936684, 15203565220, 15071728629,
  14939245566, 14806125639, 14672348562, 14537908829, 14402816221, 14267049644, 14130603298, 13993566293, 13855837430, 13717410521,
  13578279283, 13438437271, 13297877922, 13156594550, 13014597446, 12871862439, 12728382398, 12584149999, 12439175788, 12293434076,
  12146917063, 11999635448, 11851562282, 11702746749, 11553141979, 11402719705, 11251470910, 11099386305, 10946456382, 10792692238,
  10638062949, 10482558220, 10326167496, 10168879882, 10010706675, 9851613846, 9691589522, 9530621497, 9368731496, 9205890350,
  9042032658, 8877198948, 8711362727, 8544486858, 8376597178, 8207633503, 8037631231, 7866515942, 7694308809, 7520981011,
  7346511694, 7170884917, 6994076372, 6816060546, 6636818503, 6456326568, 6274560199, 6091495624, 5907100483, 5721370687,
  5534250848, 5345709077, 5155711748, 4964223057, 4771204730, 4576616903, 4380415928, 4182556277, 3982988499, 3781671021,
  3578531839, 3373508997, 3166535287, 2957536983, 2746433159, 2533135114, 2317543961, 2099553749, 1879032907, 1655839872,
  1429811774, 1200758005, 968454611, 732627784, 492942163, 248970120, 0]

private def c172_m0 : List Nat :=
[0, 189246289, 377900425, 565962407, 753432235, 940309909, 1126595431, 1312288802, 1497390025, 1681899104,
  1865816042, 2049140844, 2231873515, 2414014061, 2595562489, 2776518807, 2956883022, 3136655143, 3315835180, 3494423143,
  3672419042, 3849822890, 4026634698, 4202854479, 4378482246, 4553518013, 4727961795, 4901813607, 5075073465, 5247741385,
  5419817384, 5591301480, 5762193691, 5932494035, 6102202532, 6271319201, 6439844062, 6607777135, 6775118442, 6941868005,
  7108025845, 7273591985, 7438566447, 7602949255, 7766740432, 7929940002, 8092547990, 8254564419, 8415989314, 8576822700,
  8737064602, 8896715045, 9055774055, 9214241656, 9372117874, 9529402735, 9686096264, 9842198486, 9997709426, 10152629109,
  10306957560, 10460694803, 10613840863, 10766395764, 10918359530, 11069732184, 11220513749, 11370704247, 11520303701, 11669312131,
  11817729558, 11965556002, 12112791482, 12259436017, 12405489624, 12550952320, 12695824121, 12840105041, 12983795094, 13126894292,
  13269402647, 13411320168, 13552646864, 13693382742, 13833527808, 13973082065, 14112045516, 14250418162, 14388200002, 14525391032,
  14661991247, 14798000641, 14933419204, 15068246924, 15202483788, 15336129779, 15469184878, 15601649063, 15733522310, 15864804592,
  15995495878, 16125596135, 16255105325, 16384023409, 16512350342, 16640086077, 16767230563, 16893783744, 17019745560, 17145115946,
  17269894834, 17394082150, 17517677815, 17640681745, 17763093851, 17884914037, 18006142201, 18126778235, 18246822025, 18366273448,
  18485132375, 18603398667, 18721072178, 18838152752, 18954640242, 19070534510, 19185835425, 19300542867, 19414656724, 19528176895,
  19641103289, 19753435821, 19865174414, 19976318998, 20086869511, 20196825897, 20306188107, 20414956100, 20523129840, 20630709299,
  20737694454, 20844085289, 20949881793, 21055083962, 21159691798, 21263705307, 21367124502, 21469949400, 21572180024, 21673816402,
  21774858567, 21875306558, 21975160418, 22074420195, 22173085941, 22271157713, 22368635571, 22465519579, 22561809806, 22657506323,
  22752609206, 22847118534, 22941034388, 23034356855, 23127086022, 23219221981, 23310764826, 23401714655, 23492071567, 23581835665,
  23671007053, 23759585837, 23847572129, 23934966039, 24021767680, 24107977166, 24193594613, 24278620138, 24363053860, 24446895900,
  24530146378, 24612805416, 24694873137, 24776349664, 24857235121, 24937529633, 25017233325, 25096346322, 25174868749, 25252800731,
  25330142393, 25406893860, 25483055255, 25558626702, 25633608323, 25708000240, 25781802575, 25855015447, 25927638974, 25999673274,
  26071118462, 26141974652, 26212241957, 26281920486, 26351010348, 26419511648, 26487424493, 26554748993, 26621485254, 26687633379,
  26753193469, 26818165619, 26882549922, 26946346467, 27009555339, 27072176622, 27134210395, 27195656732, 27256515703, 27316787373,
  27376471801, 27435569041, 27494079143, 27552002151, 27609338102, 27666087029, 27722248957, 27777823906, 27832811890, 27887212915,
  27941026982, 27994254086, 28046894214, 28098947347, 28150413457, 28201292509, 28251584459, 28301289255, 28350406837, 28398937135,
  28446880070, 28494235553, 28541003488, 28587183766, 28632776270, 28677780871, 28722197431, 28766025801, 28809265818, 28851917310,
  28893980092, 28935453966, 28976338721, 29016634133, 29056339966, 29095455967, 29133981871, 29171917398, 29209262251, 29246016119,
  29282178674, 29317749571, 29352728447, 29387114921, 29420908595, 29454109050, 29486715847, 29518728528, 29550146613, 29580969600,
  29611196962, 29640828150, 29669862589, 29698299678, 29726138788, 29753379262, 29780020412, 29806061521, 29831501838, 29856340577,
  29880576916, 29904209994, 29927238910, 29949662719, 29971480430, 29992691003, 30013293346, 30033286308, 30052668677, 30071439174,
  30089596445, 30107139053, 30124065469, 30140374057, 30156063052, 30171133821, 30185587715, 30199426065, 30212650185, 30225261729,
  30237262501, 30248653744, 30259436684, 30269612504, 30279182394, 30288147528, 30296509061, 30304268130, 30311425829, 30317983259,
  30323941505, 30329301634, 30334064693, 30338231688, 30341803577, 30344781357, 30347166058, 30348958585, 30350159798, 30350770649,
  30350792043, 30350224895, 30349070241, 30347328902, 30345001655, 30342089284, 30338592614, 30334512394, 30329849353, 30324604202,
  30318777634, 30312370323, 30305382955, 30297816195, 30289670661, 30280946951, 30271645674, 30261767422, 30251312827, 30240282441,
  30228676703, 30216496094, 30203741076, 30190412636, 30176510742, 30162035828, 30146988309, 30131368579, 30115177013, 30098413964,
  30081079765, 30063174728, 30044699110, 30025653183, 30006037195, 29985851375, 29965095930, 29943771044, 29921876845, 29899413474,
  29876381050, 29852779670, 29828609408, 29803870277, 29778562306, 29752685499, 29726239838, 29699225281, 29671641761, 29643489188,
  29614767446, 29585476355, 29555615749, 29525185438, 29494185206, 29462614811, 29430473983, 29397762938, 29364482286, 29330631580,
  29296210432, 29261218338, 29225654765, 29189519239, 29152811168, 29115529928, 29077675417, 29039246946, 29000243793, 28960665204,
  28920510393, 28879778540, 28838468789, 28796580351, 28754112301, 28711063676, 28667433478, 28623220775, 28578424492, 28533043514,
  28487076795, 28440523139, 28393381641, 28345651131, 28297330281, 28248417717, 28198912020, 28148811724, 28098115436, 28046821591,
  27994928573, 27942434715, 27889338296, 27835637670, 27781331003, 27726416403, 27670891918, 27614755734, 27558005877, 27500640004,
  27442656023, 27384051698, 27324824592, 27264972432, 27204492607, 27143382728, 27081639988, 27019261717, 26956245096, 26892587198,
  26828285023, 26763335446, 26697735212, 26631480974, 26564569268, 26496996507, 26428758987, 26359852836, 26290274183, 26220018855,
  26149082520, 26077460675, 26005148634, 25932141517, 25858434240, 25784021495, 25708897740, 25633057178, 25556493803, 25479201227,
  25401172738, 25322401272, 25242879378, 25162599177, 25081552321, 24999729936, 24917122582, 24833720110, 24749511607, 24664485276,
  24578628280, 24491926556, 24404364531, 24315924771, 24226587458, 24136328752, 24045685681, 23954656541, 23863239600, 23771433118,
  23679296934, 23586858293, 23494022775, 23400788577, 23307149610, 23213108300, 23118662787, 23023811190, 22928551610, 22832877738,
  22736792026, 22640292514, 22543377219, 22446044140, 22348286732, 22250098364, 22151486080, 22052457006, 21952990530, 21853079794,
  21752741346, 21651968293, 21550763175, 21449147682, 21347086038, 21244571099, 21141605356, 21038196238, 20934331539, 20830008829,
  20725225639, 20619979493, 20514267870, 20408093324, 20301453307, 20194340065, 20086750942, 19978688526, 19870150128, 19761143669,
  19651655766, 19541667433, 19431186608, 19320210408, 19208829525, 19096869656, 18984411084, 18871450795, 18757985732, 18644012798,
  18529528851, 18414530706, 18299015134, 18182972956, 18066406756, 17949313163, 17831688757, 17713530066, 17594833567, 17475589495,
  17355800418, 17235462651, 17114572465, 16993126048, 16871113073, 16748536096, 16625391148, 16501674170, 16377381049, 16252507605,
  16127049591, 16001002686, 15874355570, 15747110712, 15619263569, 15490809517, 15361743851, 15232061785, 15101846219, 14971165526,
  14839838361, 14707874331, 14575253152, 14441969317, 14308032607, 14173421928, 14038131480, 13902250373, 13765677408, 13628406397,
  13490431057, 13351744943, 13212341492, 13072214018, 12931372812, 12789793702, 12647469559, 12504393058, 12360574745, 12215988930,
  12070627815, 11924502097, 11777584829, 11629925194, 11481476321, 11332209945, 11182117048, 11031188341, 10879414316, 10726806070,
  10573332678, 10418983846, 10263749020, 10107617304, 9950599995, 9792663063, 9633794636, 9473982509, 9313248406, 9151563158,
  8988861364, 8825183552, 8660503228, 8494783257, 8328049474, 8160241696, 7991395322, 7821435930, 7650384694, 7478212793,
  7304899374, 7130428495, 6954775848, 6777915920, 6599829775, 6420493738, 6239883266, 6057974589, 5874735346, 5690161448,
  5504197507, 5316811633, 5127970202, 4937637408, 4745774979, 4552343050, 4357297973, 4160594220, 3962182339, 3762020758,
  3560037474, 3356170529, 3150352717, 2942510310, 2732562384, 2520420236, 2305984981, 2089150667, 1869785723, 1647748586,
  1422876386, 1194978515, 963831019, 729160090, 490630367, 247814222, 0]

private def c172_out : List Nat :=
[0, 189237468, 377882809, 565936022, 753397107, 940266064, 1126542895, 1312227602, 1497320188, 1681820656,
  1865729010, 2049045255, 2231769397, 2413901441, 2595441395, 2776389266, 2956745062, 3136508793, 3315680467, 3494260095,
  3672247688, 3849643258, 4026446817, 4202658377, 4378277953, 4553305558, 4727741207, 4901584915, 5074836699, 5247496574,
  5419564558, 5591040669, 5761924925, 5932217344, 6101917946, 6271026750, 6439543776, 6607469046, 6774802580, 6941544400,
  7107694529, 7273252988, 7438219801, 7602594991, 7766378581, 7929570596, 8092171059, 8254179996, 8415597430, 8576423387,
  8736657892, 8896300970, 9055352647, 9213812948, 9371681898, 9528959523, 9685645848, 9841740899, 9997244700, 10152157277,
  10306478655, 10460208859, 10613347913, 10765895841, 10917852667, 11069218414, 11219993105, 11370176763, 11519769410, 11668771067,
  11817181755, 11965001494, 12112230303, 12258868200, 12404915204, 12550371331, 12695236597, 12839511016, 12983194602, 13126287368,
  13268789325, 13410700483, 13552020850, 13692750434, 13832889240, 13972437273, 14111394534, 14249761025, 14387536745, 14524721690,
  14661315855, 14797319234, 14932731817, 15067553593, 15201784547, 15335424664, 15468473924, 15600932306, 15732799786, 15864076336,
  15994761926, 16124856522, 16254360088, 16383272583, 16511593963, 16639324181, 16766463185, 16893010920, 17018967326, 17144332339,
  17269105890, 17393287905, 17516878305, 17639877007, 17762283920, 17884098949, 18005321993, 18125952944, 18245991686, 18365438098,
  18484292050, 18602553404, 18720222014, 18837297723, 18953780385, 19069669861, 19184966021, 19299668744, 19413777918, 19527293444,
  19640215229, 19752543189, 19864277247, 19975417333, 20085963384, 20195915345, 20305273167, 20414036808, 20522206233, 20629781414,
  20736762327, 20843148957, 20948941294, 21054139332, 21158743073, 21262752525, 21366167699, 21468988613, 21571215290, 21672847758,
  21773886050, 21874330204, 21974180264, 22073436278, 22172098298, 22270166380, 22367640585, 22464520977, 22560807624, 22656500598,
  22751599975, 22846105833, 22940018254, 23033337324, 23126063131, 23218195767, 23309735325, 23400681903, 23491035601, 23580796522,
  23669964769, 23758540449, 23846523673, 23933914551, 24020713196, 24106919723, 24192534247, 24277556885, 24361987756, 24445826981,
  24529074680, 24611730975, 24693795989, 24775269845, 24856152667, 24936444580, 25016145709, 25095256179, 25173776114, 25251705640,
  25329044882, 25405793964, 25481953010, 25557522143, 25632501486, 25706891161, 25780691288, 25853901988, 25926523378, 25998555576,
  26069998698, 26140852857, 26211118166, 26280794734, 26349882670, 26418382079, 26486293068, 26553615747, 26620350221, 26686496594,
  26752054966, 26817025433, 26881408088, 26945203019, 27008410312, 27071030050, 27133062312, 27194507172, 27255364700, 27315634961,
  27375318015, 27434413915, 27492922711, 27550844446, 27608179159, 27664926881, 27721087638, 27776661450, 27831648330, 27886048285,
  27939861315, 27993087415, 28045726573, 28097778769, 28149243975, 28200122156, 28250413268, 28300117259, 28349234068, 28397763626,
  28445705854, 28493060664, 28539827957, 28586007627, 28631599555, 28676603612, 28721019660, 28764847550, 28808087120, 28850738197,
  28892800596, 28934274119, 28975158555, 29015453680, 29055159257, 29094275035, 29132800747, 29170736113, 29208080837, 29244834607,
  29280997095, 29316567956, 29351546828, 29385933329, 29419727061, 29452927605, 29485534522, 29517547354, 29548965620, 29579788819,
  29610016424, 29639647886, 29668682629, 29697120052, 29724959526, 29752200394, 29778841969, 29804883533, 29830324334, 29855163587,
  29879400470, 29903034122, 29926063642, 29948488084, 29970306458, 29991517723, 30012120787, 30032114499, 30051497648, 30070268954,
  30088427063, 30105970538, 30122897850, 30139207362, 30154897310, 30169969061, 30184423965, 30198263353, 30211488539, 30224101178,
  30236103072, 30247495464, 30258279581, 30268456605, 30278027727, 30286994119, 30295356937, 30303117317, 30310276354, 30316835149,
  30322794786, 30328156331, 30332920833, 30337089296, 30340662679, 30343641978, 30346028223, 30347822320, 30349025128, 30349637598,
  30349660636, 30349095156, 30347942195, 30346202574, 30343877068, 30340966463, 30337471582, 30333393174, 30328731969, 30323488678,
  30317663993, 30311258589, 30304273150, 30296708342, 30288564783, 30279843070, 30270543813, 30260667603, 30250215073, 30239186774,
  30227583144, 30215404665, 30202651799, 30189325533, 30175425834, 30160953137, 30145907856, 30130290385, 30114101098, 30097340349,
  30080008471, 30062105776, 30043632521, 30024588976, 30004975391, 29984791994, 29964038992, 29942716569, 29920824853, 29898363985,
  29875334083, 29851735244, 29827567542, 29802830991, 29777525619, 29751651430, 29725208406, 29698196505, 29670615660, 29642465780,
  29613746749, 29584458387, 29554600529, 29524172984, 29493175536, 29461607943, 29429469935, 29396761727, 29363483930, 29329636097,
  29295217839, 29260228652, 29224668003, 29188535419, 29151830306, 29114552041, 29076700522, 29038275059, 28999274931, 28959699384,
  28919547631, 28878818852, 28837512192, 28795626861, 28753161934, 28710116448, 28666489405, 28622279873, 28577486776, 28532109000,
  28486145498, 28439595074, 28392456824, 28344729577, 28296412005, 28247502734, 28198000345, 28147903372, 28097210422, 28045919930,
  27994030280, 27941539804, 27888446781, 27834749565, 27780446323, 27725535162, 27670014130, 27613881413, 27557135036, 27499772658,
  27441792185, 27383191383, 27323967813, 27264119202, 27203642940, 27142536638, 27080797487, 27018422819, 26955409814, 26891755545,
  26827457012, 26762511090, 26696914523, 26630663966, 26563755953, 26496186898, 26427953096, 26359050676, 26289475766, 26219224194,
  26148291627, 26076673562, 26004365313, 25931362000, 25857658539, 25783249622, 25708129707, 25632292996, 25555733485, 25478444784,
  25400420181, 25321652613, 25242134628, 25161858348, 25080815424, 24998996982, 24916393582, 24832995075, 24748790548, 24663768204,
  24577915207, 24491217493, 24403659488, 24315223759, 24225890487, 24135635833, 24044996814, 23953971726, 23862558837, 23770756407,
  23678624275, 23586189687, 23493358221, 23400128075, 23306493161, 23212455903, 23118014442, 23023166897, 22927911369, 22832241549,
  22736159889, 22639664429, 22542753186, 22445424159, 22347670803, 22249486487, 22150878255, 22051853233, 21952390810, 21852484127,
  21752149731, 21651380731, 21550179665, 21448568224, 21346510632, 21243999745, 21141038055, 21037632989, 20933772342, 20829453684,
  20724674547, 20619432453, 20513724882, 20407554388, 20300918423, 20193809233, 20086224162, 19978165798, 19869631452, 19760629045,
  19651145194, 19541160913, 19430684140, 19319711992, 19208335161, 19096379344, 18983924825, 18870968588, 18757507578, 18643538696,
  18529058801, 18414064708, 18298553188, 18182515062, 18065952915, 17948863374, 17831243020, 17713088381, 17594395935, 17475155915,
  17355370890, 17235037175, 17114151041, 16992708676, 16870699753, 16748126828, 16624985933, 16501273007, 16376983938, 16252114546,
  16126660584, 16000617731, 15873974667, 15746733862, 15618890772, 15490440773, 15361379160, 15231701146, 15101489632, 14970812991,
  14839489878, 14707529901, 14574912774, 14441632991, 14307700333, 14173093706, 14037807310, 13901930255, 13765361342, 13628094383,
  13490123095, 13351441033, 13212041634, 13071918212, 12931081058, 12789506000, 12647185909, 12504113460, 12360299199, 12215717437,
  12070360374, 11924238708, 11777325492, 11629669909, 11481225088, 11331962764, 11181873919, 11030949264, 10879179291, 10726575097,
  10573105757, 10418760978, 10263530204, 10107402540, 9950389283, 9792456403, 9633592028, 9473783953, 9313053902, 9151372706,
  8988674964, 8825001204, 8660324933, 8494609014, 8327879284, 8160075558, 7991233236, 7821277897, 7650230713, 7478062865,
  7304753498, 7130286671, 6954638076, 6777782200, 6599700107, 6420368122, 6239761702, 6057857077, 5874621886, 5690052040,
  5504092151, 5316710330, 5127872951, 4937544210, 4745685833, 4552257956, 4357216931, 4160517230, 3962109401, 3761951873,
  3559972641, 3356109748, 3150295988, 2942457633, 2732513759, 2520375664, 2305944461, 2089114199, 1869753307, 1647720222,
  1422852074, 1194958255, 963814811, 729147934, 490622263, 247810170, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 636 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 506 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104741421 105553370 1000000 tailC_130_1024 506 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 357742178948 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    357742178948 * 811949 ^ 120 ≤ 5 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 636, (runPrimalTours 636 130 1024 120 (gsInitList180 636)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 636) (b := 130) (epsP := 1024) (s_sub_b := 506) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104741421) (bp := 105553370) (p := 811949) (q := 1000000)
    (D := 1000000000) (A := 357742178948) (B := 5) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 636 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 467) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 636 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 466) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 636 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 465) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 636 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 464) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 636 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 464) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 636 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 636 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 636 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 636 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 636 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 636 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 636 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 636 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 189234557 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 636 W14_D_FIN W14_EPS_172 (runCone 636 w14OuterCone c172_out) = 189234557 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 189234557 D24 (2813584 * 2813584) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 636 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 636 636 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 636 636 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 636, (gsSchedUQ24_180 636 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 636 w14OuterStages = (runPrimalTours 636 172 W14_EPS_172 17 (runPrimalTours 636 171 W14_EPS_172 4 (runPrimalTours 636 170 W14_EPS_172 3 (runPrimalTours 636 169 W14_EPS_172 4 (runPrimalTours 636 130 W14_EPS_PRE 120 (gsInitList180 636)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 636 w14OuterStages = (runPrimalTours 636 172 44000 17 (runPrimalTours 636 171 44000 4 (runPrimalTours 636 170 44000 3 (runPrimalTours 636 169 44000 4 (runPrimalTours 636 130 1024 120 (gsInitList180 636)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 636, (runPrimalTours 636 169 44000 4 (runPrimalTours 636 130 1024 120 (gsInitList180 636))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 636, (runPrimalTours 636 170 44000 3 (runPrimalTours 636 169 44000 4 (runPrimalTours 636 130 1024 120 (gsInitList180 636)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 636, (runPrimalTours 636 171 44000 4 (runPrimalTours 636 170 44000 3 (runPrimalTours 636 169 44000 4 (runPrimalTours 636 130 1024 120 (gsInitList180 636))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 636 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 636) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 636) (le_refl 636)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 636) (le_refl 636)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 189234557 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 636 W14_D_FIN W14_EPS_172
            (runCone 636 w14OuterCone (gsSchedUQ24_180 636 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 636 W14_D_FIN W14_EPS_172 (runCone 636 w14OuterCone c172_out) := hmono_n
      _ = 189234557 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((189234557 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2813584 * 2813584 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
