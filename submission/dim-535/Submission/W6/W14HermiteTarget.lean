import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 535` Hermite Multiplier (`gamma = 1164713 / 10000 = 116.471300`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x7 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `159640035` (`gamma_exact = 116.471172 <= 116.471300`).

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
def W14_GAMMA_NUM : Nat := 1164713
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 172 24 W14_EPS_172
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
[0, 1348824192, 2692596608, 4031317248, 5364986112, 6693603200, 8017168512, 9335682048, 10649143808, 11957553792,
  13260912000, 14559218432, 15852473088, 17140675968, 18423827072, 19701926400, 20974973952, 22242969728, 23505913728, 24763805952,
  26016646400, 27264435072, 28507171968, 29744857088, 30977490432, 32205072000, 33427601792, 34645079808, 35857506048, 37064880512,
  38267203200, 39464474112, 40656693248, 41843860608, 43025976192, 44203040000, 45375052032, 46542012288, 47703920768, 48860777472,
  50012582400, 51159335552, 52301036928, 53437686528, 54569284352, 55695830400, 56817324672, 57933767168, 59045157888, 60151496832,
  61252784000, 62349019392, 63440203008, 64526334848, 65607414912, 66683443200, 67754419712, 68820344448, 69881217408, 70937038592,
  71987808000, 73033525632, 74074191488, 75109805568, 76140367872, 77165878400, 78186337152, 79201744128, 80212099328, 81217402752,
  82217654400, 83212854272, 84203002368, 85188098688, 86168143232, 87143136000, 88113076992, 89077966208, 90037803648, 90992589312,
  91942323200, 92887005312, 93826635648, 94761214208, 95690740992, 96615216000, 97534639232, 98449010688, 99358330368, 100262598272,
  101161814400, 102055978752, 102945091328, 103829152128, 104708161152, 105582118400, 106451023872, 107314877568, 108173679488, 109027429632,
  109876128000, 110719774592, 111558369408, 112391912448, 113220403712, 114043843200, 114862230912, 115675566848, 116483851008, 117287083392,
  118085264000, 118878392832, 119666469888, 120449495168, 121227468672, 122000390400, 122768260352, 123531078528, 124288844928, 125041559552,
  125789222400, 126531833472, 127269392768, 128001900288, 128729356032, 129451760000, 130169112192, 130881412608, 131588661248, 132290858112,
  132988003200, 133680096512, 134367138048, 135049127808, 135726065792, 136397952000, 137064786432, 137726569088, 138383299968, 139034979072,
  139681606400, 140323181952, 140959705728, 141591177728, 142217597952, 142838966400, 143455283072, 144066547968, 144672761088, 145273922432,
  145870032000, 146461089792, 147047095808, 147628050048, 148203952512, 148774803200, 149340602112, 149901349248, 150457044608, 151007688192,
  151553280000, 152093820032, 152629308288, 153159744768, 153685129472, 154205462400, 154720743552, 155230972928, 155736150528, 156236276352,
  156731350400, 157221372672, 157706343168, 158186261888, 158661128832, 159130944000, 159595707392, 160055419008, 160510078848, 160959686912,
  161404243200, 161843747712, 162278200448, 162707601408, 163131950592, 163551248000, 163965493632, 164374687488, 164778829568, 165177919872,
  165571958400, 165960945152, 166344880128, 166723763328, 167097594752, 167466374400, 167830102272, 168188778368, 168542402688, 168890975232,
  169234496000, 169572964992, 169906382208, 170234747648, 170558061312, 170876323200, 171189533312, 171497691648, 171800798208, 172098852992,
  172391856000, 172679807232, 172962706688, 173240554368, 173513350272, 173781094400, 174043786752, 174301427328, 174554016128, 174801553152,
  175044038400, 175281471872, 175513853568, 175741183488, 175963461632, 176180688000, 176392862592, 176599985408, 176802056448, 176999075712,
  177191043200, 177377958912, 177559822848, 177736635008, 177908395392, 178075104000, 178236760832, 178393365888, 178544919168, 178691420672,
  178832870400, 178969268352, 179100614528, 179226908928, 179348151552, 179464342400, 179575481472, 179681568768, 179782604288, 179878588032,
  179969520000, 180055400192, 180136228608, 180212005248, 180282730112, 180348403200, 180409024512, 180464594048, 180515111808, 180560577792,
  180600992000, 180636354432, 180666665088, 180691923968, 180712131072, 180727286400, 180737389952, 180742441728, 180742441728, 180737389952,
  180727286400, 180712131072, 180691923968, 180666665088, 180636354432, 180600992000, 180560577792, 180515111808, 180464594048, 180409024512,
  180348403200, 180282730112, 180212005248, 180136228608, 180055400192, 179969520000, 179878588032, 179782604288, 179681568768, 179575481472,
  179464342400, 179348151552, 179226908928, 179100614528, 178969268352, 178832870400, 178691420672, 178544919168, 178393365888, 178236760832,
  178075104000, 177908395392, 177736635008, 177559822848, 177377958912, 177191043200, 176999075712, 176802056448, 176599985408, 176392862592,
  176180688000, 175963461632, 175741183488, 175513853568, 175281471872, 175044038400, 174801553152, 174554016128, 174301427328, 174043786752,
  173781094400, 173513350272, 173240554368, 172962706688, 172679807232, 172391856000, 172098852992, 171800798208, 171497691648, 171189533312,
  170876323200, 170558061312, 170234747648, 169906382208, 169572964992, 169234496000, 168890975232, 168542402688, 168188778368, 167830102272,
  167466374400, 167097594752, 166723763328, 166344880128, 165960945152, 165571958400, 165177919872, 164778829568, 164374687488, 163965493632,
  163551248000, 163131950592, 162707601408, 162278200448, 161843747712, 161404243200, 160959686912, 160510078848, 160055419008, 159595707392,
  159130944000, 158661128832, 158186261888, 157706343168, 157221372672, 156731350400, 156236276352, 155736150528, 155230972928, 154720743552,
  154205462400, 153685129472, 153159744768, 152629308288, 152093820032, 151553280000, 151007688192, 150457044608, 149901349248, 149340602112,
  148774803200, 148203952512, 147628050048, 147047095808, 146461089792, 145870032000, 145273922432, 144672761088, 144066547968, 143455283072,
  142838966400, 142217597952, 141591177728, 140959705728, 140323181952, 139681606400, 139034979072, 138383299968, 137726569088, 137064786432,
  136397952000, 135726065792, 135049127808, 134367138048, 133680096512, 132988003200, 132290858112, 131588661248, 130881412608, 130169112192,
  129451760000, 128729356032, 128001900288, 127269392768, 126531833472, 125789222400, 125041559552, 124288844928, 123531078528, 122768260352,
  122000390400, 121227468672, 120449495168, 119666469888, 118878392832, 118085264000, 117287083392, 116483851008, 115675566848, 114862230912,
  114043843200, 113220403712, 112391912448, 111558369408, 110719774592, 109876128000, 109027429632, 108173679488, 107314877568, 106451023872,
  105582118400, 104708161152, 103829152128, 102945091328, 102055978752, 101161814400, 100262598272, 99358330368, 98449010688, 97534639232,
  96615216000, 95690740992, 94761214208, 93826635648, 92887005312, 91942323200, 90992589312, 90037803648, 89077966208, 88113076992,
  87143136000, 86168143232, 85188098688, 84203002368, 83212854272, 82217654400, 81217402752, 80212099328, 79201744128, 78186337152,
  77165878400, 76140367872, 75109805568, 74074191488, 73033525632, 71987808000, 70937038592, 69881217408, 68820344448, 67754419712,
  66683443200, 65607414912, 64526334848, 63440203008, 62349019392, 61252784000, 60151496832, 59045157888, 57933767168, 56817324672,
  55695830400, 54569284352, 53437686528, 52301036928, 51159335552, 50012582400, 48860777472, 47703920768, 46542012288, 45375052032,
  44203040000, 43025976192, 41843860608, 40656693248, 39464474112, 38267203200, 37064880512, 35857506048, 34645079808, 33427601792,
  32205072000, 30977490432, 29744857088, 28507171968, 27264435072, 26016646400, 24763805952, 23505913728, 22242969728, 20974973952,
  19701926400, 18423827072, 17140675968, 15852473088, 14559218432, 13260912000, 11957553792, 10649143808, 9335682048, 8017168512,
  6693603200, 5364986112, 4031317248, 2692596608, 1348824192, 0]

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
[0, 193174935, 385630563, 577366889, 768383917, 958681652, 1148260096, 1337119251, 1525259120, 1712679703,
  1899381000, 2085363010, 2270625731, 2455169160, 2638993292, 2822098122, 3004483643, 3186149845, 3367096719, 3547324253,
  3726832432, 3905621242, 4083690667, 4261040688, 4437671288, 4613582446, 4788774143, 4963246357, 5136999068, 5310032253,
  5482345890, 5653939957, 5824814431, 5994969290, 6164404511, 6333120072, 6501115952, 6668392128, 6834948580, 7000785287,
  7165902229, 7330299387, 7493976742, 7656934276, 7819171973, 7980689816, 8141487790, 8301565882, 8460924078, 8619562367,
  8777480737, 8934679179, 9091157685, 9246916248, 9401954863, 9556273524, 9709872229, 9862750976, 10014909765, 10166348597,
  10317067474, 10467066401, 10616345383, 10764904427, 10912743542, 11059862738, 11206262027, 11351941422, 11496900937, 11641140589,
  11784660395, 11927460375, 12069540548, 12210900937, 12351541565, 12491462457, 12630663638, 12769145136, 12906906979, 13043949196,
  13180271818, 13315874876, 13450758403, 13584922433, 13718367000, 13851092139, 13983097886, 14114384279, 14244951354, 14374799150,
  14503927706, 14632337060, 14760027252, 14886998321, 15013250308, 15138783252, 15263597193, 15387692171, 15511068226, 15633725396,
  15755663721, 15876883239, 15997383989, 16117166007, 16236229329, 16354573991, 16472200026, 16589107468, 16705296348, 16820766696,
  16935518541, 17049551909, 17162866824, 17275463309, 17387341384, 17498501067, 17608942373, 17718665314, 17827669899, 17935956134,
  18043524022, 18150373562, 18256504749, 18361917573, 18466612022, 18570588078, 18673845718, 18776384914, 18878205634, 18979307838,
  19079691482, 19179356514, 19278302877, 19376530506, 19474039329, 19570829266, 19666900228, 19762252119, 19856884832, 19950798252,
  20043992252, 20136466694, 20228221430, 20319256299, 20409571126, 20499165722, 20588039883, 20676193389, 20763626002, 20850337501,
  20936327684, 21021596367, 21106143381, 21189968574, 21273071809, 21355452971, 21437111953, 21518048666, 21598263032, 21677754990,
  21756524491, 21834571500, 21911895995, 21988497966, 22064377415, 22139534355, 22213968812, 22287680822, 22360670431, 22432937696,
  22504482683, 22575305469, 22645406138, 22714784784, 22783441509, 22851376423, 22918589643, 22985081295, 23050851510, 23115900426,
  23180228188, 23243834946, 23306720857, 23368886081, 23430330784, 23491055136, 23551059311, 23610343487, 23668907846, 23726752578,
  23783877884, 23840283968, 23895971034, 23950939288, 24005188936, 24058720185, 24111533240, 24163628306, 24215005593, 24265665309,
  24315607660, 24364832849, 24413341078, 24461132544, 24508207441, 24554565961, 24600208291, 24645134614, 24689345109, 24732839948,
  24775619300, 24817683327, 24859032186, 24899666026, 24939584993, 24978789226, 25017278856, 25055054006, 25092114789, 25128461310,
  25164093663, 25199011934, 25233216197, 25266706514, 25299482937, 25331545507, 25362894251, 25393529183, 25423450304, 25452657602,
  25481151051, 25508930608, 25535996216, 25562347801, 25587985271, 25612908517, 25637117412, 25660611810, 25683391545, 25705456432,
  25726806263, 25747440809, 25767359818, 25786563015, 25805050100, 25822820747, 25839874604, 25856211292, 25871830402, 25886731497,
  25900914108, 25914377735, 25927121845, 25939145868, 25950449198, 25961031190, 25970891160, 25980028380, 25988442080, 25996131442,
  26003095601, 26009333641, 26014844590, 26019627419, 26023681040, 26027004299, 26029595973, 26031454766, 26032579304, 26032968128,
  26032619686, 26031532328, 26029704292, 26027133696, 26023818524, 26019756607, 26014945600, 26009382948, 26003070774, 25996011246,
  25988206413, 25979658160, 25970368420, 25960339089, 25949572746, 25938070610, 25925834506, 25912866225, 25899167518, 25884740100,
  25869585648, 25853705802, 25837102165, 25819776257, 25801729606, 25782963701, 25763479996, 25743279905, 25722364805, 25700735986,
  25678394750, 25655342359, 25631580038, 25607108972, 25581930258, 25556045004, 25529454279, 25502159113, 25474160496, 25445459379,
  25416056673, 25385953247, 25355149879, 25323647358, 25291446432, 25258547810, 25224952156, 25190660095, 25155672884, 25119992296,
  25083618695, 25046552517, 25008794039, 24970343493, 24931201184, 24891367253, 24850841795, 24809625590, 24767718634, 24725120875,
  24681832213, 24637852500, 24593181538, 24547819079, 24501764957, 24455018821, 24407580268, 24359448841, 24310624168, 24261105683,
  24210892765, 24159984878, 24108381285, 24056081632, 24003085207, 23949391087, 23894998287, 23839905757, 23784112383, 23727617144,
  23670418791, 23612516003, 23553907390, 23494591489, 23434566934, 23373832109, 23312385318, 23250224785, 23187348916, 23123755903,
  23059443450, 22994409591, 22928652171, 22862168766, 22794957170, 22727014730, 22658339087, 22588927328, 22518776725, 22447884349,
  22376247134, 22303861916, 22230725367, 22156833990, 22082184169, 22006772134, 21930593955, 21853645550, 21775922621, 21697420870,
  21618135609, 21538061938, 21457194740, 21375528660, 21293058091, 21209777164, 21125679719, 21040759294, 20955009098, 20868422073,
  20780990663, 20692706893, 20603562336, 20513548063, 20422654593, 20330871838, 20238189030, 20144594671, 20050076343, 19954620639,
  19858213009, 19760837557, 19662476796, 19563111285, 19462719180, 19361275570, 19258750758, 19155750298, 19052282112, 18948332821,
  18843883441, 18738941913, 18633505356, 18527664466, 18421244942, 18314327071, 18206907840, 18098984197, 17990553046, 17881611250,
  17772155626, 17662182949, 17551684043, 17440661496, 17329111940, 17217031957, 17104418080, 16991266790, 16877568324, 16763325255,
  16648533902, 16533190539, 16417291358, 16300826036, 16183797134, 16066200686, 15948032638, 15829288881, 15709965240, 15590057471,
  15469561258, 15348465288, 15226772033, 15104476955, 14981575435, 14858062773, 14733934188, 14609272586, 14484146345, 14358374127,
  14231965544, 14104900317, 13977172946, 13848793217, 13719740043, 13590007631, 13459685097, 13328671249, 13196959906, 13064544792,
  12931419469, 12797577382, 12663011854, 12527733182, 12391717203, 12254956796, 12117444645, 11979191305, 11840171095, 11700376226,
  11559817406, 11418467697, 11276376292, 11133496332, 10989799561, 10845276974, 10699919293, 10553717022, 10406681271, 10258781129,
  10110006314, 9960346286, 9809790164, 9658349260, 9505989560, 9352699207, 9198466013, 9043311720, 8887207178, 8730087004,
  8571991746, 8412894932, 8252759447, 8091611150, 7929389881, 7766131064, 7601760304, 7436298802, 7269717766, 7101996373,
  6933118713, 6763060513, 6591796296, 6419307165, 6245569485, 6070558756, 5894251254, 5716614668, 5537644962, 5357286805,
  5175508368, 4992276093, 4807554246, 4621304632, 4433487471, 4244059208, 4052974418, 3860183762, 3665645794, 3469288650,
  3271050532, 3070864411, 2868656765, 2664346905, 2457846406, 2249056706, 2037872245, 1824161928, 1607784790, 1388578729,
  1166354159, 940888559, 711910269, 479087511, 241999818, 0]

private def eVec130 : List Nat :=
[0, 8524272, 17022104, 25493266, 33937531, 42354673, 50744469, 59106696, 67441132, 75747559,
  84025760, 92275518, 100496619, 108688851, 116852002, 124985864, 133090229, 141164890, 149209643, 157224286,
  165208617, 173162437, 181085548, 188977755, 196838862, 204668678, 212467011, 220233671, 227968472, 235671228,
  243341755, 250979870, 258585393, 266158145, 273697950, 281204632, 288678017, 296117935, 303524215, 310896690,
  318235192, 325539559, 332809627, 340045235, 347246225, 354412439, 361543723, 368639922, 375700884, 382726461,
  389716504, 396670867, 403589405, 410471976, 417318440, 424128656, 430902489, 437639803, 444340464, 451004341,
  457631304, 464221226, 470773979, 477289440, 483767485, 490207996, 496610851, 502975935, 509303131, 515592327,
  521843411, 528056272, 534230802, 540366896, 546464447, 552523355, 558543516, 564524833, 570467207, 576370542,
  582234745, 588059724, 593845386, 599591644, 605298411, 610965600, 616593129, 622180914, 627728876, 633236937,
  638705018, 644133045, 649520944, 654868643, 660176072, 665443162, 670669845, 675856058, 681001735, 686106814,
  691171236, 696194941, 701177871, 706119972, 711021188, 715881467, 720700759, 725479013, 730216182, 734912218,
  739567078, 744180718, 748753097, 753284172, 757773907, 762222263, 766629205, 770994698, 775318710, 779601208,
  783842162, 788041545, 792199329, 796315488, 800389998, 804422835, 808413979, 812363409, 816271106, 820137053,
  823961233, 827743632, 831484237, 835183035, 838840016, 842455170, 846028489, 849559965, 853049595, 856497372,
  859903295, 863267361, 866589569, 869869921, 873108418, 876305064, 879459862, 882572819, 885643940, 888673235,
  891660715, 894606395, 897510289, 900372417, 903192798, 905971456, 908708414, 911403699, 914057341, 916669371,
  919239820, 921768724, 924256119, 926702045, 929106541, 931469650, 933791416, 936071885, 938311104, 940509123,
  942665992, 944781765, 946856496, 948890240, 950883055, 952835001, 954746136, 956616524, 958446228, 960235313,
  961983845, 963691891, 965359522, 966986806, 968573816, 970120625, 971627307, 973093938, 974520594, 975907352,
  977254293, 978561496, 979829042, 981057014, 982245496, 983394572, 984504327, 985574848, 986606222, 987598539,
  988551888, 989466359, 990342043, 991179033, 991977422, 992737303, 993458773, 994141926, 994786858, 995393668,
  995962452, 996493311, 996986342, 997441647, 997859326, 998239481, 998582214, 998887628, 999155826, 999386913,
  999580994, 999738173, 999858556, 999942250, 999989362, 1000000000, 999974271, 999912284, 999814147, 999679971,
  999509866, 999303940, 999062307, 998785075, 998472358, 998124267, 997740915, 997322414, 996868877, 996380418,
  995857150, 995299188, 994706646, 994079639, 993418281, 992722687, 991992974, 991229257, 990431652, 989600275,
  988735243, 987836671, 986904678, 985939379, 984940893, 983909336, 982844827, 981747481, 980617419, 979454756,
  978259612, 977032105, 975772352, 974480473, 973156585, 971800808, 970413259, 968994058, 967543323, 966061172,
  964547726, 963003102, 961427419, 959820797, 958183353, 956515208, 954816480, 953087287, 951327865, 949538445,
  947719258, 945870534, 943992499, 942085380, 940149399, 938184779, 936191740, 934170501, 932121278, 930044287,
  927939742, 925807854, 923648833, 921462890, 919250229, 917011058, 914745580, 912453997, 910136511, 907793320,
  905424622, 903030613, 900611488, 898167441, 895698663, 893205343, 890687672, 888145836, 885580022, 882990413,
  880377192, 877740542, 875080643, 872397673, 869691809, 866963229, 864212106, 861438615, 858642926, 855825212,
  852985641, 850124381, 847241599, 844337462, 841412132, 838465774, 835498549, 832510617, 829502138, 826473269,
  823424168, 820354990, 817265890, 814157021, 811028535, 807880583, 804713314, 801526878, 798321421, 795097090,
  791854031, 788592386, 785312300, 782013914, 778697369, 775362804, 772010358, 768640169, 765252373, 761847106,
  758424501, 754984693, 751527814, 748053994, 744563365, 741056056, 737532194, 733991908, 730435323, 726862565,
  723273758, 719669027, 716048492, 712412277, 708760501, 705093284, 701410745, 697713002, 694000172, 690272371,
  686529713, 682772314, 679000287, 675213744, 671412796, 667597556, 663768132, 659924633, 656067169, 652195846,
  648310771, 644412050, 640499787, 636574088, 632635055, 628682791, 624717397, 620738975, 616747625, 612743446,
  608726537, 604696996, 600654920, 596600406, 592533549, 588454444, 584363185, 580259866, 576144580, 572017418,
  567878472, 563727833, 559565591, 555391835, 551206652, 547010133, 542802363, 538594593, 534386823, 530179053,
  525971283, 521763513, 517555743, 513347973, 509140203, 504932433, 500724663, 496516893, 492309123, 488101353,
  483893583, 479685813, 475478043, 471270273, 467062503, 462854733, 458646963, 454439193, 450231423, 446023653,
  441815883, 437608113, 433400343, 429192573, 424984803, 420777033, 416569263, 412361493, 408153723, 403945953,
  399738183, 395530413, 391322643, 387114873, 382907103, 378699333, 374491563, 370283793, 366076023, 361868253,
  357660483, 353452713, 349244943, 345037173, 340829403, 336621633, 332413863, 328206093, 323998323, 319790553,
  315582783, 311375013, 307167243, 302959473, 298751703, 294543933, 290336163, 286128393, 281920623, 277712853,
  273505083, 269297313, 265089543, 260881773, 256674003, 252466233, 248258463, 244050693, 239842923, 235635153,
  231427383, 227219613, 223011843, 218804073, 214596303, 210388533, 206180763, 201972993, 197765223, 193557453,
  189349683, 185141913, 180934143, 176726373, 172518603, 168310833, 164103063, 159895293, 155687523, 151479753,
  147271983, 143064213, 138856443, 134648672, 130440901, 126233130, 122025359, 117817588, 113609817, 109402046,
  105194275, 100986504, 96778733, 92570962, 88363191, 84155420, 79947649, 75739878, 71532107, 67324336,
  63116565, 58908794, 54701023, 50493252, 46285481, 42077710, 37869939, 33662168, 29454397, 25246626,
  21038855, 16831084, 12623313, 8415542, 4207771, 0]

private def u130 : List Nat :=
[0, 193174936, 385630564, 577366890, 768383918, 958681653, 1148260097, 1337119252, 1525259121, 1712679705,
  1899381002, 2085363012, 2270625733, 2455169162, 2638993294, 2822098124, 3004483645, 3186149847, 3367096722, 3547324256,
  3726832435, 3905621245, 4083690670, 4261040691, 4437671291, 4613582449, 4788774146, 4963246361, 5136999072, 5310032257,
  5482345894, 5653939961, 5824814435, 5994969294, 6164404515, 6333120076, 6501115957, 6668392133, 6834948585, 7000785292,
  7165902234, 7330299392, 7493976747, 7656934281, 7819171978, 7980689821, 8141487796, 8301565888, 8460924084, 8619562373,
  8777480743, 8934679185, 9091157691, 9246916254, 9401954869, 9556273530, 9709872236, 9862750983, 10014909772, 10166348604,
  10317067481, 10467066408, 10616345390, 10764904434, 10912743549, 11059862745, 11206262034, 11351941430, 11496900945, 11641140597,
  11784660403, 11927460383, 12069540556, 12210900945, 12351541573, 12491462465, 12630663646, 12769145144, 12906906987, 13043949205,
  13180271827, 13315874885, 13450758412, 13584922442, 13718367009, 13851092148, 13983097895, 14114384288, 14244951363, 14374799159,
  14503927715, 14632337070, 14760027262, 14886998331, 15013250318, 15138783262, 15263597203, 15387692181, 15511068236, 15633725406,
  15755663731, 15876883249, 15997383999, 16117166017, 16236229339, 16354574002, 16472200037, 16589107479, 16705296359, 16820766707,
  16935518552, 17049551920, 17162866835, 17275463320, 17387341395, 17498501078, 17608942384, 17718665325, 17827669910, 17935956145,
  18043524033, 18150373574, 18256504761, 18361917585, 18466612034, 18570588090, 18673845730, 18776384926, 18878205646, 18979307850,
  19079691494, 19179356526, 19278302889, 19376530518, 19474039341, 19570829278, 19666900240, 19762252131, 19856884844, 19950798264,
  20043992265, 20136466707, 20228221443, 20319256312, 20409571139, 20499165735, 20588039896, 20676193402, 20763626015, 20850337514,
  20936327697, 21021596380, 21106143394, 21189968587, 21273071822, 21355452984, 21437111966, 21518048679, 21598263045, 21677755003,
  21756524504, 21834571513, 21911896008, 21988497979, 22064377429, 22139534369, 22213968826, 22287680836, 22360670445, 22432937710,
  22504482697, 22575305483, 22645406152, 22714784798, 22783441523, 22851376437, 22918589657, 22985081309, 23050851524, 23115900440,
  23180228202, 23243834960, 23306720871, 23368886095, 23430330798, 23491055150, 23551059325, 23610343501, 23668907860, 23726752592,
  23783877898, 23840283982, 23895971048, 23950939302, 24005188950, 24058720199, 24111533254, 24163628320, 24215005607, 24265665323,
  24315607674, 24364832863, 24413341092, 24461132558, 24508207455, 24554565975, 24600208305, 24645134628, 24689345123, 24732839962,
  24775619314, 24817683341, 24859032200, 24899666040, 24939585007, 24978789240, 25017278870, 25055054020, 25092114803, 25128461324,
  25164093677, 25199011948, 25233216211, 25266706528, 25299482951, 25331545521, 25362894265, 25393529197, 25423450318, 25452657616,
  25481151065, 25508930622, 25535996230, 25562347815, 25587985285, 25612908531, 25637117426, 25660611824, 25683391559, 25705456446,
  25726806277, 25747440823, 25767359832, 25786563029, 25805050114, 25822820761, 25839874618, 25856211306, 25871830416, 25886731511,
  25900914122, 25914377749, 25927121859, 25939145882, 25950449212, 25961031204, 25970891174, 25980028394, 25988442094, 25996131456,
  26003095615, 26009333655, 26014844604, 26019627433, 26023681054, 26027004313, 26029595987, 26031454780, 26032579318, 26032968142,
  26032619700, 26031532342, 26029704306, 26027133710, 26023818538, 26019756621, 26014945614, 26009382962, 26003070788, 25996011260,
  25988206427, 25979658174, 25970368434, 25960339103, 25949572760, 25938070624, 25925834520, 25912866239, 25899167532, 25884740114,
  25869585661, 25853705815, 25837102178, 25819776270, 25801729619, 25782963714, 25763480009, 25743279918, 25722364818, 25700735999,
  25678394763, 25655342372, 25631580051, 25607108985, 25581930271, 25556045017, 25529454292, 25502159126, 25474160509, 25445459392,
  25416056686, 25385953260, 25355149892, 25323647371, 25291446445, 25258547823, 25224952169, 25190660108, 25155672897, 25119992308,
  25083618707, 25046552529, 25008794051, 24970343505, 24931201196, 24891367265, 24850841807, 24809625602, 24767718646, 24725120887,
  24681832225, 24637852512, 24593181550, 24547819091, 24501764969, 24455018833, 24407580280, 24359448853, 24310624180, 24261105695,
  24210892777, 24159984890, 24108381296, 24056081643, 24003085218, 23949391098, 23894998298, 23839905768, 23784112394, 23727617155,
  23670418802, 23612516014, 23553907401, 23494591500, 23434566945, 23373832120, 23312385329, 23250224796, 23187348927, 23123755914,
  23059443461, 22994409602, 22928652182, 22862168776, 22794957180, 22727014740, 22658339097, 22588927338, 22518776735, 22447884359,
  22376247144, 22303861926, 22230725377, 22156834000, 22082184179, 22006772144, 21930593965, 21853645560, 21775922631, 21697420880,
  21618135619, 21538061948, 21457194749, 21375528669, 21293058100, 21209777173, 21125679728, 21040759303, 20955009107, 20868422082,
  20780990672, 20692706902, 20603562345, 20513548072, 20422654602, 20330871847, 20238189039, 20144594680, 20050076352, 19954620648,
  19858213017, 19760837565, 19662476804, 19563111293, 19462719188, 19361275578, 19258750766, 19155750306, 19052282120, 18948332829,
  18843883449, 18738941921, 18633505364, 18527664474, 18421244950, 18314327079, 18206907848, 18098984204, 17990553053, 17881611257,
  17772155633, 17662182956, 17551684050, 17440661503, 17329111947, 17217031964, 17104418087, 16991266797, 16877568331, 16763325262,
  16648533909, 16533190546, 16417291365, 16300826043, 16183797140, 16066200692, 15948032644, 15829288887, 15709965246, 15590057477,
  15469561264, 15348465294, 15226772039, 15104476961, 14981575441, 14858062779, 14733934194, 14609272592, 14484146351, 14358374133,
  14231965550, 14104900322, 13977172951, 13848793222, 13719740048, 13590007636, 13459685102, 13328671254, 13196959911, 13064544797,
  12931419474, 12797577387, 12663011859, 12527733187, 12391717208, 12254956801, 12117444650, 11979191310, 11840171099, 11700376230,
  11559817410, 11418467701, 11276376296, 11133496336, 10989799565, 10845276978, 10699919297, 10553717026, 10406681275, 10258781133,
  10110006318, 9960346290, 9809790168, 9658349264, 9505989564, 9352699210, 9198466016, 9043311723, 8887207181, 8730087007,
  8571991749, 8412894935, 8252759450, 8091611153, 7929389884, 7766131067, 7601760307, 7436298805, 7269717769, 7101996376,
  6933118716, 6763060516, 6591796298, 6419307167, 6245569487, 6070558758, 5894251256, 5716614670, 5537644964, 5357286807,
  5175508370, 4992276095, 4807554248, 4621304634, 4433487473, 4244059210, 4052974420, 3860183764, 3665645796, 3469288651,
  3271050533, 3070864412, 2868656766, 2664346906, 2457846407, 2249056707, 2037872246, 1824161929, 1607784791, 1388578730,
  1166354160, 940888560, 711910270, 479087512, 241999819, 0]

private def c170_out : List Nat :=
[0, 162241104, 323881003, 484919645, 645356975, 805192936, 964427466, 1123060501, 1281091974, 1438521815,
  1595349949, 1751576299, 1907200783, 2062223315, 2216643805, 2370462159, 2523678277, 2676292055, 2828303384, 2979712150,
  3130518231, 3280721502, 3430321830, 3579319075, 3727713090, 3875503722, 4022690807, 4169274175, 4315253646, 4460629049,
  4605400222, 4749567015, 4893129290, 5036086919, 5178439781, 5320187764, 5461330764, 5601868686, 5741801442, 5881128953,
  6019851146, 6157967957, 6295479328, 6432385210, 6568685560, 6704380341, 6839469524, 6973953086, 7107831010, 7241103287,
  7373769912, 7505830886, 7637286217, 7768135919, 7898380012, 8028018521, 8157051476, 8285478913, 8413300873, 8540517400,
  8667128545, 8793134362, 8918534909, 9043330249, 9167520449, 9291105580, 9414085716, 9536460936, 9658231322, 9779396959,
  9899957936, 10019914346, 10139266283, 10258013845, 10376157133, 10493696252, 10610631308, 10726962409, 10842689665, 10957813189,
  11072333095, 11186249499, 11299562520, 11412272277, 11524378891, 11635882484, 11746783179, 11857081101, 11966776375, 12075869127,
  12184359484, 12292247573, 12399533521, 12506217455, 12612299504, 12717779794, 12822658453, 12926935608, 13030611386, 13133685912,
  13236159311, 13338031707, 13439303224, 13539973983, 13640044105, 13739513708, 13838382910, 13936651826, 14034320570, 14131389257,
  14227858004, 14323726927, 14418996138, 14513665745, 14607735855, 14701206569, 14794077987, 14886350203, 14978023311, 15069097401,
  15159572557, 15249448861, 15338726388, 15427405208, 15515485387, 15602966986, 15689850060, 15776134659, 15861820826, 15946908600,
  16031398012, 16115289087, 16198581845, 16281276298, 16363372453, 16444870311, 16525769865, 16606071100, 16685773993, 16764878513,
  16843384621, 16921292270, 16998601402, 17075311952, 17151423843, 17226936992, 17301851303, 17376166671, 17449882981, 17523000107,
  17595517912, 17667436247, 17738754952, 17809473854, 17879592768, 17949111495, 18018029824, 18086347530, 18154064373, 18221180100,
  18287694441, 18353607112, 18418917813, 18483626227, 18547732019, 18611234839, 18674134316, 18736430061, 18798121666, 18859208702,
  18919690720, 18979567249, 19038837796, 19097501844, 19155558851, 19213008249, 19269849445, 19326081817, 19381704714, 19436717455,
  19491119328, 19544909586, 19598087448, 19650652096, 19702602672, 19753938276, 19804657965, 19854760749, 19904245587, 19953111385,
  20001356990, 20048981187, 20095982691, 20142360141, 20188112092, 20233237005, 20277733232, 20321598992, 20364835712, 20407444802,
  20449428014, 20490787250, 20531523847, 20571639121, 20611134347, 20650010805, 20688269758, 20725912449, 20762940103, 20799353901,
  20835155031, 20870344663, 20904923949, 20938894021, 20972255967, 21005010829, 21037159684, 21068703645, 21099643698, 21129980782,
  21159715927, 21188850118, 21217384349, 21245319734, 21272657172, 21299397514, 21325541620, 21351090390, 21376044645, 21400405189,
  21424172805, 21447348258, 21469932293, 21491925665, 21513329112, 21534143319, 21554368954, 21574006695, 21593057199, 21611521168,
  21629399221, 21646691860, 21663399631, 21679523061, 21695063207, 21710020094, 21724394220, 21738186061, 21751396073, 21764024692,
  21776072331, 21787539383, 21798426220, 21808733157, 21818460522, 21827608623, 21836177745, 21844168150, 21851580079, 21858413714,
  21864669251, 21870346863, 21875446700, 21879968888, 21883913493, 21887280594, 21890070248, 21892282487, 21893917318, 21894974724,
  21895454663, 21895357067, 21894681804, 21893428755, 21891597776, 21889188697, 21886201320, 21882635421, 21878491266, 21873769519,
  21868469776, 21862591690, 21856134798, 21849098606, 21841482682, 21833286471, 21824509388, 21815151376, 21805211782, 21794689920,
  21783585073, 21771896490, 21759623384, 21746764935, 21733320387, 21719288848, 21704669387, 21689461038, 21673662901, 21657273931,
  21640293042, 21622719219, 21604551294, 21585788394, 21566429376, 21546472939, 21525917734, 21504762368, 21483005398, 21460645456,
  21437680999, 21414110434, 21389932115, 21365144341, 21339745487, 21313733739, 21287107222, 21259864002, 21232002282, 21203520106,
  21174415144, 21144685319, 21114328408, 21083341985, 21051723790, 21019471221, 20986581900, 20953053026, 20918881938, 20884065822,
  20848601757, 20812486746, 20775717667, 20738291265, 20700204194, 20661452988, 20622034057, 20581943692, 20541178016, 20499733151,
  20457604915, 20414788964, 20371280780, 20327075663, 20282168715, 20236554832, 20190228683, 20143184701, 20095417061, 20046919728,
  19997686277, 19947709959, 19896983667, 19845499904, 19793250740, 19740227771, 19686422059, 19631824096, 19576423657, 19520209743,
  19463170463, 19405292874, 19346562791, 19286964503, 19226480419, 19165090534, 19102770777, 19040063219, 18976966120, 18913539319,
  18849810062, 18785683927, 18721159112, 18656229529, 18590897602, 18525161472, 18459019258, 18392469061, 18325504572, 18258128243,
  18190338114, 18122132202, 18053508506, 17984460481, 17914981497, 17845078596, 17774758905, 17704001813, 17632800461, 17561171396,
  17489107727, 17416611992, 17343705882, 17270353621, 17196548065, 17122291706, 17047591971, 16972436655, 16896823328, 16820749522,
  16744212759, 16667210519, 16589745356, 16511814722, 16433410863, 16354531123, 16275178090, 16195349075, 16115051999, 16034273479,
  15952994529, 15871223087, 15788956270, 15706284770, 15623034284, 15539285096, 15455034190, 15370278511, 15285014960, 15199240396,
  15112951634, 15026145445, 14938812650, 14850955834, 14762571625, 14673656602, 14584207294, 14494220179, 14403685490, 14312605796,
  14220977413, 14128796610, 14036059576, 13942755984, 13848888390, 13754452826, 13659445231, 13563861493, 13467697433, 13370948802,
  13273611280, 13175673547, 13077138073, 12978000314, 12878255646, 12777899364, 12676926681, 12575420498, 12473449188, 12370831406,
  12267576760, 12163664964, 12059090512, 11953863185, 11847961889, 11741380824, 11634209100, 11526345518, 11417783890, 11308517933,
  11198541202, 11087847134, 10976429043, 10864297220, 10751427494, 10637812734, 10523445616, 10408336686, 10292460255, 10175808523,
  10058392188, 9940184303, 9821234051, 9701494562, 9580937569, 9459554055, 9337334731, 9214270089, 9090371226, 8965607218,
  8839967770, 8713442327, 8586019994, 8457712068, 8328484519, 8198325475, 8067222731, 7935198011, 7802222146, 7668229735,
  7533261306, 7397290366, 7260279778, 7122255379, 6983156984, 6843019993, 6701769985, 6559428132, 6415965615, 6271361579,
  6125600083, 5978656819, 5830506274, 5681129512, 5530502858, 5378601769, 5225402475, 5070872615, 4915008100, 4757753542,
  4599077052, 4438945004, 4277321594, 4114168548, 3949446002, 3783110308, 3615115938, 3445413441, 3273961244, 3100687343,
  2925529782, 2748421353, 2569288330, 2388049787, 2204617023, 2018891151, 1830766220, 1640110659, 1446782905, 1250620088,
  1051431600, 848993487, 643031941, 433211601, 219104839, 0]

private def c172_m0 : List Nat :=
[0, 159642059, 318693056, 477152947, 635021685, 792299219, 948985493, 1105080447, 1260584016, 1415496132,
  1569816721, 1723545705, 1876682999, 2029228514, 2181182154, 2332543817, 2483313396, 2633490775, 2783075833, 2932068440,
  3080468458, 3228275740, 3375490130, 3522111481, 3668139655, 3813574522, 3958415961, 4102663860, 4246318119, 4389378646,
  4531845356, 4673718173, 4814997026, 4955681853, 5095772598, 5235269213, 5374171656, 5512479891, 5650193890, 5787313630,
  5923839095, 6059770275, 6195107165, 6329849766, 6463998086, 6597552137, 6730511936, 6862877506, 6994648875, 7125826076,
  7256409148, 7386398134, 7515793082, 7644594044, 7772801076, 7900414239, 8027433597, 8153859218, 8279691174, 8404929541,
  8529574397, 8653625824, 8777083908, 8899948737, 9022220402, 9143898997, 9264984620, 9385477371, 9505377352, 9624684667,
  9743399423, 9861521730, 9979051700, 10095989444, 10212335077, 10328088715, 10443250475, 10557820476, 10671798837, 10785185680,
  10897981127, 11010185300, 11121798323, 11232820319, 11343251414, 11453091732, 11562341398, 11671000537, 11779069274, 11886547734,
  11993436041, 12099734320, 12205442693, 12310561283, 12415090212, 12519029601, 12622379569, 12725140235, 12827311716, 12928894128,
  13029887584, 13130292197, 13230108076, 13329335330, 13427974064, 13526024385, 13623486402, 13720360222, 13816645948, 13912343680,
  14007453513, 14101975541, 14195909852, 14289256532, 14382015663, 14474187325, 14565771592, 14656768534, 14747178216, 14837000697,
  14926236031, 15014884267, 15102945449, 15190419615, 15277306797, 15363607020, 15449320305, 15534446664, 15618986105, 15702938627,
  15786304225, 15869082888, 15951274595, 16032879319, 16113897024, 16194327666, 16274171194, 16353427546, 16432096653, 16510178436,
  16587672807, 16664579668, 16740898911, 16816630419, 16891774062, 16966329703, 17040297192, 17113676367, 17186467055, 17258669070,
  17330282215, 17401306279, 17471741038, 17541586255, 17610841679, 17679507043, 17747582067, 17815066455, 17881959895, 17948262059,
  18013972601, 18079091159, 18143617353, 18207550783, 18270891031, 18333637658, 18395790205, 18457348192, 18518311117, 18578678454,
  18638449653, 18697624139, 18756201311, 18814180540, 18871561168, 18928342508, 18984523843, 19040104421, 19095083456, 19149460126,
  19203233571, 19256402889, 19308967134, 19360925316, 19412276395, 19463019278, 19513152815, 19562675794, 19611586935, 19659884884,
  19707568204, 19754635366, 19801084734, 19846914543, 19892126160, 19936720935, 19980700199, 20024065267, 20066817792, 20108959577,
  20150491865, 20191415883, 20231732813, 20271443846, 20310550154, 20349052892, 20386953197, 20424252164, 20460950894, 20497050470,
  20532551959, 20567456410, 20601764826, 20635478167, 20668597428, 20701123640, 20733057708, 20764400492, 20795152942, 20825315964,
  20854890473, 20883877505, 20912277881, 20940092377, 20967321778, 20993966908, 21020028515, 21045507329, 21070404061, 21094719404,
  21118454031, 21141608628, 21164183860, 21186180344, 21207598679, 21228439474, 21248703320, 21268390849, 21287502614, 21306039052,
  21324000645, 21341387855, 21358201668, 21374442052, 21390109442, 21405204252, 21419726876, 21433677688, 21447057041, 21459865269,
  21472102683, 21483769541, 21494866113, 21505392649, 21515349376, 21524736502, 21533554211, 21541802630, 21549481900, 21556592140,
  21563133447, 21569105894, 21574509495, 21579344278, 21583610248, 21587307387, 21590435651, 21592994975, 21594985267, 21596406412,
  21597258229, 21597540553, 21597253194, 21596395935, 21594968533, 21592970720, 21590402710, 21587265114, 21583557485, 21579279435,
  21574430459, 21569010024, 21563017657, 21556452764, 21549314722, 21541603429, 21533318195, 21524458299, 21515022987, 21505011472,
  21494422934, 21483256518, 21471511434, 21459186756, 21446281522, 21432794734, 21418725460, 21404072624, 21388835111, 21373011875,
  21356601720, 21339603742, 21322016770, 21303839475, 21285070484, 21265708378, 21245751690, 21225199028, 21204048826, 21182299469,
  21159949288, 21136996563, 21113439648, 21089276709, 21064505854, 21039125130, 21013132723, 20986526660, 20959304598, 20931464444,
  20903003963, 20873920716, 20844212431, 20813876497, 20782910525, 20751311707, 20719077374, 20686204706, 20652690777, 20618532586,
  20583727008, 20548270788, 20512160580, 20475392919, 20437964218, 20399870772, 20361108710, 20321674160, 20281562950, 20240770748,
  20199293049, 20157125169, 20114262227, 20070699139, 20026430597, 19981451059, 19935754728, 19889335599, 19842187282, 19794303065,
  19745675885, 19696298290, 19646162402, 19595259873, 19543581827, 19491118825, 19437860719, 19383796594, 19328914654, 19273202063,
  19216644757, 19159227162, 19100931845, 19041738987, 18981624749, 18921126146, 18860241473, 18798969000, 18737306985, 18675315268,
  18613021095, 18550330045, 18487240315, 18423745816, 18359848973, 18295547927, 18230840798, 18165725685, 18100196281, 18034255037,
  17967899993, 17901129166, 17833940555, 17766327615, 17698283715, 17629815899, 17560931293, 17491609285, 17421843017, 17351649037,
  17281020452, 17209959802, 17138488777, 17066571601, 16994201130, 16921379855, 16848115205, 16774394974, 16700216732, 16625578010,
  16550476331, 16474909176, 16398879098, 16322383549, 16245414775, 16167970120, 16090052172, 16011658242, 15932796250, 15853452815,
  15773608949, 15693272592, 15612440860, 15531204445, 15449389044, 15367074940, 15284259119, 15200938524, 15117110058, 15032770579,
  14947916902, 14862545797, 14776648087, 14690226355, 14603277230, 14515797291, 14427783068, 14339231037, 14250131433, 14160486824,
  14070293525, 13979547807, 13888245858, 13796377351, 13703944842, 13610944362, 13517371852, 13423223199, 13328494223, 13233180677,
  13137278239, 13040775591, 12943675201, 12845972526, 12747662942, 12648741744, 12549204146, 12449133048, 12348596822, 12247414125,
  12145594563, 12043117852, 11939978485, 11836186243, 11731720032, 11626574052, 11520837413, 11414408916, 11307282373, 11199451500,
  11090909854, 10981650870, 10871667864, 10760971125, 10649536483, 10537356808, 10424424775, 10310750930, 10196309583, 10081092935,
  9965111685, 9848338885, 9730823717, 9612519312, 9493397403, 9373448974, 9252664735, 9131035177, 9008571399, 8885242475,
  8761038111, 8635947752, 8509960504, 8383087663, 8255295199, 8126571240, 7996903581, 7866313946, 7734773166, 7602215840,
  7468682496, 7334146640, 7198571137, 7061981822, 6924318512, 6785616606, 6645801682, 6504894914, 6362867481, 6219698530,
  6075372119, 5929863940, 5783148480, 5635206803, 5486015234, 5335549230, 5183785020, 5030690245, 4876260815, 4720441342,
  4563199936, 4404502973, 4244314647, 4082596686, 3919309225, 3754408616, 3587849331, 3419581918, 3249564805, 3077725989,
  2904003512, 2728330167, 2550632228, 2370828769, 2188831089, 2004540302, 1817850456, 1628629979, 1436737310, 1242009578,
  1044256175, 843253147, 638726686, 430341431, 217669754, 0]

private def c172_out : List Nat :=
[0, 159640044, 318689034, 477146927, 635013676, 792289229, 948973530, 1105066520, 1260568134, 1415478304,
  1569796956, 1723524011, 1876659385, 2029202989, 2181154727, 2332514497, 2483282191, 2633457695, 2783040887, 2932031636,
  3080429805, 3228235248, 3375447808, 3522067339, 3668093702, 3813526767, 3958366413, 4102612528, 4246265013, 4389323775,
  4531788730, 4673659801, 4814936918, 4955620018, 5095709046, 5235203953, 5374104698, 5512411245, 5650123565, 5787241636,
  5923765442, 6059694972, 6195030222, 6329771193, 6463917893, 6597470334, 6730428533, 6862792512, 6994562300, 7125737930,
  7256319441, 7386306876, 7515700283, 7644499713, 7772705224, 7900316876, 8027334733, 8153758863, 8279589338, 8404826233,
  8529469627, 8653519603, 8776976246, 8899839644, 9022109888, 9143787073, 9264871296, 9385362657, 9505261258, 9624567203,
  9743280598, 9861401555, 9978930185, 10095866600, 10212210914, 10327963243, 10443123704, 10557692416, 10671669499, 10785055073,
  10897849261, 11010052186, 11121663971, 11232684740, 11343114617, 11452953728, 11562202197, 11670860149, 11778927710, 11886405004,
  11993292155, 12099589288, 12205296525, 12310413990, 12414941804, 12518880088, 12622228961, 12724988542, 12827158949, 12928740297,
  13029732699, 13130136268, 13229951113, 13329177343, 13427815064, 13525864382, 13623325406, 13720198243, 13816482996, 13912179765,
  14007288646, 14101809732, 14195743111, 14289088868, 14381847087, 14474017847, 14565601223, 14656597283, 14747006093, 14836827712,
  14926062194, 15014709589, 15102769940, 15190243285, 15277129655, 15363429077, 15449141570, 15534267148, 15618805818, 15702757579,
  15786122426, 15868900347, 15951091323, 16032695325, 16113712319, 16194142260, 16273985096, 16353240767, 16431909202, 16509990323,
  16587484042, 16664390261, 16740708872, 16816439757, 16891582788, 16966137825, 17040104720, 17113483311, 17186273425, 17258474876,
  17330087466, 17401110985, 17471545209, 17541389901, 17610644809, 17679309667, 17747384195, 17814868096, 17881761059, 17948062755,
  18013772839, 18078890949, 18143416704, 18207349704, 18270689531, 18333435747, 18395587893, 18457145489, 18518108032, 18578474996,
  18638245832, 18697419964, 18755996791, 18813975684, 18871355986, 18928137009, 18984318036, 19039898315, 19094877061, 19149253451,
  19203026625, 19256195681, 19308759674, 19360717613, 19412068458, 19462811116, 19512944437, 19562467209, 19611378152, 19659675912,
  19707359053, 19754426044, 19800875250, 19846704906, 19891916379, 19936511019, 19980490157, 20023855107, 20066607523, 20108749208,
  20150281405, 20191205340, 20231522195, 20271233162, 20310339412, 20348842101, 20386742365, 20424041299, 20460740004, 20496839564,
  20532341045, 20567245495, 20601553919, 20635267276, 20668386561, 20700912805, 20732846912, 20764189743, 20794942248, 20825105333,
  20854679913, 20883667023, 20912067485, 20939882074, 20967111576, 20993756814, 21019818537, 21045297474, 21070194336, 21094509816,
  21118244588, 21141399336, 21163974727, 21185971377, 21207389885, 21228230860, 21248494893, 21268182616, 21287294581, 21305831226,
  21323793033, 21341180464, 21357994505, 21374235124, 21389902755, 21404997812, 21419520690, 21433471763, 21446851384, 21459659886,
  21471897581, 21483564726, 21494661591, 21505188426, 21515145459, 21524532896, 21533350923, 21541599666, 21549279266, 21556389842,
  21562931491, 21568904287, 21574308243, 21579143387, 21583409724, 21587107235, 21590235877, 21592795585, 21594786267, 21596207807,
  21597060025, 21597342756, 21597055809, 21596198968, 21594771990, 21592774606, 21590207031, 21587069875, 21583362692, 21579085093,
  21574236574, 21568816601, 21562824701, 21556260280, 21549122716, 21541411906, 21533127160, 21524267758, 21514832945, 21504821934,
  21494233905, 21483068002, 21471323437, 21458999283, 21446094578, 21432608324, 21418539588, 21403887295, 21388650331, 21372827649,
  21356418052, 21339420637, 21321834232, 21303657509, 21284889095, 21265527571, 21245571470, 21225019399, 21203869792, 21182121035,
  21159771459, 21136819343, 21113263042, 21089100721, 21064330488, 21038950391, 21012958616, 20986353188, 20959131766, 20931292256,
  20902832423, 20873749829, 20844042201, 20813706928, 20782741621, 20751143472, 20718909813, 20686037823, 20652524576, 20618367071,
  20583562183, 20548106657, 20511997147, 20475230187, 20437802191, 20399709454, 20360948106, 20321514274, 20281403786, 20240612309,
  20199135339, 20156968192, 20114105987, 20070543639, 20026275841, 19981297051, 19935601471, 19889183096, 19842035537, 19794152082,
  19745525668, 19696148843, 19646013728, 19595111975, 19543434709, 19490972491, 19437715171, 19383651836, 19328770690, 19273058896,
  19216502390, 19159085599, 19100791089, 19041599042, 18981485617, 18920987828, 18860103969, 18798832309, 18737171108, 18675180205,
  18612886846, 18550196610, 18487107694, 18423614009, 18359717980, 18295417748, 18230711433, 18165597134, 18100068544, 18034128114,
  17967773883, 17901003870, 17833816073, 17766203946, 17698160860, 17629693857, 17560810064, 17491488870, 17421723416, 17351530249,
  17280902478, 17209842642, 17138372430, 17066456067, 16994086409, 16921265948, 16848002111, 16774282693, 16700105264, 16625467356,
  16550366491, 16474800149, 16398770885, 16322276149, 16245308188, 16167864346, 16089947211, 16011554095, 15932692917, 15853350296,
  15773507244, 15693171701, 15612340782, 15531105181, 15449290594, 15366977304, 15284162296, 15200842515, 15117014862, 15032676196,
  14947823332, 14862453041, 14776556144, 14690135226, 14603186915, 14515707790, 14427694381, 14339143164, 14250044373, 14160400578,
  14070208093, 13979463189, 13888162053, 13796294360, 13703862665, 13610862999, 13517291303, 13423143464, 13328415302, 13233102569,
  13137200945, 13040699111, 12943599535, 12845897674, 12747588904, 12648668520, 12549131735, 12449061450, 12348526038, 12247344155,
  12145525407, 12043049509, 11939910955, 11836119527, 11731654129, 11626508962, 11520773136, 11414345452, 11307219722, 11199389663,
  11090848830, 10981590660, 10871608468, 10760912543, 10649478715, 10537299854, 10424368634, 10310695602, 10196255069, 10081039235,
  9965058799, 9848286813, 9730772459, 9612468868, 9493347773, 9373400157, 9252616732, 9130987988, 9008525023, 8885196913,
  8760993363, 8635903818, 8509917384, 8383045357, 8255253707, 8126530562, 7996863716, 7866274894, 7734734928, 7602178415,
  7468645884, 7334110842, 7198536152, 7061947651, 6924285155, 6785584063, 6645769953, 6504863999, 6362837380, 6219669243,
  6075343645, 5929836279, 5783121632, 5635180768, 5485990012, 5335524822, 5183761426, 5030667464, 4876238847, 4720420188,
  4563179596, 4404483447, 4244295935, 4082578788, 3919292140, 3754392344, 3587833872, 3419567273, 3249550974, 3077712971,
  2903991308, 2728318777, 2550621652, 2370819007, 2188822141, 2004532167, 1817843135, 1628623472, 1436731616, 1242004698,
  1044252108, 843249894, 638724246, 430339804, 217668940, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 535 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 405 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 95920401 96663970 1000000 tailC_130_1024 405 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 263042920825 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    263042920825 * 743569 ^ 80 ≤ 14 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 14 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 535, (runPrimalTours 535 130 1024 80 (gsInitList180 535)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 535) (b := 130) (epsP := 1024) (s_sub_b := 405) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 95920401) (bp := 96663970) (p := 743569) (q := 1000000)
    (D := 1000000000) (A := 263042920825) (B := 14) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 535 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 365) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 535 172 44000 14 c170_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 363) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 535 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 363) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 535 172 44000 24 c170_out = c172_out := by
  have ha0 : runPrimalTours 535 172 44000 14 c170_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 535 172 44000 24 c170_out = c172_out :=
    (congrArg (fun t => runPrimalTours 535 172 44000 t c170_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 535 172 44000 14 10 c170_out).trans
        ((congrArg (runPrimalTours 535 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 535 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 535 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 159640035 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 535 W14_D_FIN W14_EPS_172 (runCone 535 w14OuterCone c172_out) = 159640035 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 159640035 D24 (1164713 * 1164713) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 535 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 535 535 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 535 535 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 535, (gsSchedUQ24_180 535 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 535 w14OuterStages = (runPrimalTours 535 172 W14_EPS_172 24 (runPrimalTours 535 170 W14_EPS_172 7 (runPrimalTours 535 130 W14_EPS_PRE 80 (gsInitList180 535)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 535 w14OuterStages = (runPrimalTours 535 172 44000 24 (runPrimalTours 535 170 44000 7 (runPrimalTours 535 130 1024 80 (gsInitList180 535)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 535, (runPrimalTours 535 170 44000 7 (runPrimalTours 535 130 1024 80 (gsInitList180 535))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 535 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 535) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 535) (le_refl 535)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 535) (le_refl 535)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 159640035 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 535 W14_D_FIN W14_EPS_172
            (runCone 535 w14OuterCone (gsSchedUQ24_180 535 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 535 W14_D_FIN W14_EPS_172 (runCone 535 w14OuterCone c172_out) := hmono_n
      _ = 159640035 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((159640035 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1164713 * 1164713 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
