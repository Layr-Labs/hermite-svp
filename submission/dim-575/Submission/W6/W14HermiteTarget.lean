import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 575` Hermite Multiplier (`gamma = 1649990 / 10000 = 164.999000`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x2 -> 170x4 -> 171x3 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `171326894` (`gamma_exact = 164.998986 <= 164.999000`).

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
def W14_GAMMA_NUM : Nat := 1649990
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 21 W14_EPS_172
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
[0, 1449859712, 2894667648, 4334423808, 5769128192, 7198780800, 8623381632, 10042930688, 11457427968, 12866873472,
  14271267200, 15670609152, 17064899328, 18454137728, 19838324352, 21217459200, 22591542272, 23960573568, 25324553088, 26683480832,
  28037356800, 29386180992, 30729953408, 32068674048, 33402342912, 34730960000, 36054525312, 37373038848, 38686500608, 39994910592,
  41298268800, 42596575232, 43889829888, 45178032768, 46461183872, 47739283200, 49012330752, 50280326528, 51543270528, 52801162752,
  54054003200, 55301791872, 56544528768, 57782213888, 59014847232, 60242428800, 61464958592, 62682436608, 63894862848, 65102237312,
  66304560000, 67501830912, 68694050048, 69881217408, 71063332992, 72240396800, 73412408832, 74579369088, 75741277568, 76898134272,
  78049939200, 79196692352, 80338393728, 81475043328, 82606641152, 83733187200, 84854681472, 85971123968, 87082514688, 88188853632,
  89290140800, 90386376192, 91477559808, 92563691648, 93644771712, 94720800000, 95791776512, 96857701248, 97918574208, 98974395392,
  100025164800, 101070882432, 102111548288, 103147162368, 104177724672, 105203235200, 106223693952, 107239100928, 108249456128, 109254759552,
  110255011200, 111250211072, 112240359168, 113225455488, 114205500032, 115180492800, 116150433792, 117115323008, 118075160448, 119029946112,
  119979680000, 120924362112, 121863992448, 122798571008, 123728097792, 124652572800, 125571996032, 126486367488, 127395687168, 128299955072,
  129199171200, 130093335552, 130982448128, 131866508928, 132745517952, 133619475200, 134488380672, 135352234368, 136211036288, 137064786432,
  137913484800, 138757131392, 139595726208, 140429269248, 141257760512, 142081200000, 142899587712, 143712923648, 144521207808, 145324440192,
  146122620800, 146915749632, 147703826688, 148486851968, 149264825472, 150037747200, 150805617152, 151568435328, 152326201728, 153078916352,
  153826579200, 154569190272, 155306749568, 156039257088, 156766712832, 157489116800, 158206468992, 158918769408, 159626018048, 160328214912,
  161025360000, 161717453312, 162404494848, 163086484608, 163763422592, 164435308800, 165102143232, 165763925888, 166420656768, 167072335872,
  167718963200, 168360538752, 168997062528, 169628534528, 170254954752, 170876323200, 171492639872, 172103904768, 172710117888, 173311279232,
  173907388800, 174498446592, 175084452608, 175665406848, 176241309312, 176812160000, 177377958912, 177938706048, 178494401408, 179045044992,
  179590636800, 180131176832, 180666665088, 181197101568, 181722486272, 182242819200, 182758100352, 183268329728, 183773507328, 184273633152,
  184768707200, 185258729472, 185743699968, 186223618688, 186698485632, 187168300800, 187633064192, 188092775808, 188547435648, 188997043712,
  189441600000, 189881104512, 190315557248, 190744958208, 191169307392, 191588604800, 192002850432, 192412044288, 192816186368, 193215276672,
  193609315200, 193998301952, 194382236928, 194761120128, 195134951552, 195503731200, 195867459072, 196226135168, 196579759488, 196928332032,
  197271852800, 197610321792, 197943739008, 198272104448, 198595418112, 198913680000, 199226890112, 199535048448, 199838155008, 200136209792,
  200429212800, 200717164032, 201000063488, 201277911168, 201550707072, 201818451200, 202081143552, 202338784128, 202591372928, 202838909952,
  203081395200, 203318828672, 203551210368, 203778540288, 204000818432, 204218044800, 204430219392, 204637342208, 204839413248, 205036432512,
  205228400000, 205415315712, 205597179648, 205773991808, 205945752192, 206112460800, 206274117632, 206430722688, 206582275968, 206728777472,
  206870227200, 207006625152, 207137971328, 207264265728, 207385508352, 207501699200, 207612838272, 207718925568, 207819961088, 207915944832,
  208006876800, 208092756992, 208173585408, 208249362048, 208320086912, 208385760000, 208446381312, 208501950848, 208552468608, 208597934592,
  208638348800, 208673711232, 208704021888, 208729280768, 208749487872, 208764643200, 208774746752, 208779798528, 208779798528, 208774746752,
  208764643200, 208749487872, 208729280768, 208704021888, 208673711232, 208638348800, 208597934592, 208552468608, 208501950848, 208446381312,
  208385760000, 208320086912, 208249362048, 208173585408, 208092756992, 208006876800, 207915944832, 207819961088, 207718925568, 207612838272,
  207501699200, 207385508352, 207264265728, 207137971328, 207006625152, 206870227200, 206728777472, 206582275968, 206430722688, 206274117632,
  206112460800, 205945752192, 205773991808, 205597179648, 205415315712, 205228400000, 205036432512, 204839413248, 204637342208, 204430219392,
  204218044800, 204000818432, 203778540288, 203551210368, 203318828672, 203081395200, 202838909952, 202591372928, 202338784128, 202081143552,
  201818451200, 201550707072, 201277911168, 201000063488, 200717164032, 200429212800, 200136209792, 199838155008, 199535048448, 199226890112,
  198913680000, 198595418112, 198272104448, 197943739008, 197610321792, 197271852800, 196928332032, 196579759488, 196226135168, 195867459072,
  195503731200, 195134951552, 194761120128, 194382236928, 193998301952, 193609315200, 193215276672, 192816186368, 192412044288, 192002850432,
  191588604800, 191169307392, 190744958208, 190315557248, 189881104512, 189441600000, 188997043712, 188547435648, 188092775808, 187633064192,
  187168300800, 186698485632, 186223618688, 185743699968, 185258729472, 184768707200, 184273633152, 183773507328, 183268329728, 182758100352,
  182242819200, 181722486272, 181197101568, 180666665088, 180131176832, 179590636800, 179045044992, 178494401408, 177938706048, 177377958912,
  176812160000, 176241309312, 175665406848, 175084452608, 174498446592, 173907388800, 173311279232, 172710117888, 172103904768, 171492639872,
  170876323200, 170254954752, 169628534528, 168997062528, 168360538752, 167718963200, 167072335872, 166420656768, 165763925888, 165102143232,
  164435308800, 163763422592, 163086484608, 162404494848, 161717453312, 161025360000, 160328214912, 159626018048, 158918769408, 158206468992,
  157489116800, 156766712832, 156039257088, 155306749568, 154569190272, 153826579200, 153078916352, 152326201728, 151568435328, 150805617152,
  150037747200, 149264825472, 148486851968, 147703826688, 146915749632, 146122620800, 145324440192, 144521207808, 143712923648, 142899587712,
  142081200000, 141257760512, 140429269248, 139595726208, 138757131392, 137913484800, 137064786432, 136211036288, 135352234368, 134488380672,
  133619475200, 132745517952, 131866508928, 130982448128, 130093335552, 129199171200, 128299955072, 127395687168, 126486367488, 125571996032,
  124652572800, 123728097792, 122798571008, 121863992448, 120924362112, 119979680000, 119029946112, 118075160448, 117115323008, 116150433792,
  115180492800, 114205500032, 113225455488, 112240359168, 111250211072, 110255011200, 109254759552, 108249456128, 107239100928, 106223693952,
  105203235200, 104177724672, 103147162368, 102111548288, 101070882432, 100025164800, 98974395392, 97918574208, 96857701248, 95791776512,
  94720800000, 93644771712, 92563691648, 91477559808, 90386376192, 89290140800, 88188853632, 87082514688, 85971123968, 84854681472,
  83733187200, 82606641152, 81475043328, 80338393728, 79196692352, 78049939200, 76898134272, 75741277568, 74579369088, 73412408832,
  72240396800, 71063332992, 69881217408, 68694050048, 67501830912, 66304560000, 65102237312, 63894862848, 62682436608, 61464958592,
  60242428800, 59014847232, 57782213888, 56544528768, 55301791872, 54054003200, 52801162752, 51543270528, 50280326528, 49012330752,
  47739283200, 46461183872, 45178032768, 43889829888, 42596575232, 41298268800, 39994910592, 38686500608, 37373038848, 36054525312,
  34730960000, 33402342912, 32068674048, 30729953408, 29386180992, 28037356800, 26683480832, 25324553088, 23960573568, 22591542272,
  21217459200, 19838324352, 18454137728, 17064899328, 15670609152, 14271267200, 12866873472, 11457427968, 10042930688, 8623381632,
  7198780800, 5769128192, 4334423808, 2894667648, 1449859712, 0]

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
[0, 207488795, 414258024, 620307690, 825637796, 1030248345, 1234139342, 1437310791, 1639762697, 1841495064,
  2042507897, 2242801202, 2442374984, 2641229249, 2839364002, 3036779251, 3233475001, 3429451260, 3624708034, 3819245330,
  4013063156, 4206161519, 4398540427, 4590199887, 4781139908, 4971360497, 5160861662, 5349643411, 5537705753, 5725048695,
  5911672245, 6097576412, 6282761203, 6467226627, 6650972691, 6833999402, 7016306768, 7197894797, 7378763495, 7558912868,
  7738342923, 7917053666, 8095045102, 8272317236, 8448870072, 8624703614, 8799817865, 8974212828, 9147888504, 9320844895,
  9493082000, 9664599818, 9835398347, 10005477584, 10174837524, 10343478162, 10511399490, 10678601500, 10845084182, 11010847523,
  11175891510, 11340216128, 11503821360, 11666707189, 11828873596, 11990320562, 12151048067, 12311056089, 12470344607, 12628913600,
  12786763045, 12943892919, 13100303201, 13255993867, 13410964896, 13565216265, 13718747952, 13871559936, 14023652196, 14175024711,
  14325677461, 14475610427, 14624823590, 14773316932, 14921090436, 15068144087, 15214477869, 15360091768, 15504985772, 15649159868,
  15792614046, 15935348296, 16077362610, 16218656981, 16359231403, 16499085872, 16638220385, 16776634940, 16914329537, 17051304177,
  17187558862, 17323093596, 17457908385, 17592003237, 17725378160, 17858033164, 17989968260, 18121183462, 18251678785, 18381454244,
  18510509858, 18638845645, 18766461626, 18893357823, 19019534259, 19144990959, 19269727948, 19393745254, 19517042904, 19639620929,
  19761479358, 19882618224, 20003037559, 20122737396, 20241717770, 20359978717, 20477520272, 20594342472, 20710445355, 20825828959,
  20940493322, 21054438484, 21167664484, 21280171361, 21391959155, 21503027907, 21613377656, 21723008442, 21831920304, 21940113282,
  22047587415, 22154342741, 22260379298, 22365697123, 22470296253, 22574176722, 22677338565, 22779781815, 22881506503, 22982512659,
  23082800311, 23182369486, 23281220209, 23379352502, 23476766385, 23573461876, 23669438989, 23764697737, 23859238130, 23953060173,
  24046163869, 24138549216, 24230216210, 24321164842, 24411395099, 24500906962, 24589700409, 24677775413, 24765131940, 24851769952,
  24937689403, 25022890243, 25107372414, 25191135851, 25274180482, 25356506226, 25438112996, 25519000694, 25599169215, 25678618442,
  25757348249, 25835358499, 25912649043, 25989219719, 26065070353, 26140200757, 26214610726, 26288300040, 26361268460, 26433515766,
  26505041757, 26575846248, 26645929070, 26715290071, 26783929114, 26851846083, 26919040873, 26985513393, 27051263567, 27116291333,
  27180596642, 27244179459, 27307039762, 27369177541, 27430592798, 27491285546, 27551255811, 27610503628, 27669029044, 27726832117,
  27783912912, 27840271505, 27895907982, 27950822436, 28005014969, 28058485691, 28111234719, 28163262178, 28214568200, 28265152923,
  28315016492, 28364159058, 28412580776, 28460281807, 28507262317, 28553522476, 28599062459, 28643882443, 28687982610, 28731363149,
  28774024263, 28815966154, 28857189028, 28897693090, 28937478546, 28976545602, 29014894465, 29052525339, 29089438434, 29125633958,
  29161112117, 29195873114, 29229917150, 29263244423, 29295855128, 29327749456, 29358927594, 29389389725, 29419136027, 29448166674,
  29476481834, 29504081669, 29530966335, 29557135982, 29582590756, 29607330797, 29631356235, 29654667193, 29677263784, 29699146112,
  29720314273, 29740768351, 29760508421, 29779534546, 29797846777, 29815445154, 29832329705, 29848500444, 29863957372, 29878700477,
  29892729734, 29906045099, 29918646515, 29930533907, 29941707184, 29952166238, 29961910940, 29970941146, 29979256689, 29986857383,
  29993743021, 29999913374, 30005368191, 30010107196, 30014130089, 30017436544, 30020026209, 30021898704, 30023053622, 30023490524,
  30023208943, 30022208378, 30020488295, 30018048125, 30014887262, 30011005062, 30006400839, 30001073867, 29995023374, 29988248544,
  29980748511, 29972522358, 29963569114, 29953887751, 29943477179, 29932336245, 29920463727, 29907858328, 29894518674, 29880443306,
  29865630672, 29850079121, 29833786892, 29816752104, 29798972740, 29780446630, 29761171430, 29741144586, 29720368220, 29698844500,
  29676575474, 29653563029, 29629809097, 29605315574, 29580085039, 29554118710, 29527418414, 29499985940, 29471823040, 29442931429,
  29413312784, 29382968746, 29351900917, 29320110817, 29287599973, 29254369876, 29220421978, 29185757695, 29150378402, 29114285391,
  29077479963, 29039963380, 29001736866, 28962801607, 28923158700, 28882809253, 28841754336, 28799994978, 28757532169, 28714366860,
  28670499961, 28625932343, 28580664782, 28534698068, 28488032950, 28440670135, 28392610289, 28343854036, 28294402633, 28244257852,
  28193420059, 28141889689, 28089667019, 28036752280, 27983145778, 27928847654, 27873858004, 27818177607, 27761806459, 27704744508,
  27646991654, 27588547749, 27529412595, 27469585944, 27409067630, 27347857302, 27285954556, 27223358936, 27160070071, 27096087394,
  27031410283, 26966038204, 26899970418, 26833206572, 26765745955, 26697587643, 26628730650, 26559173927, 26488916360, 26417956929,
  26346294383, 26273927403, 26200854598, 26127074504, 26052585757, 25977386739, 25901475756, 25824851031, 25747510969, 25669453764,
  25590677119, 25511179068, 25430957456, 25350009859, 25268334070, 25185927437, 25102787602, 25018911650, 24934296854, 24848940286,
  24762838879, 24675989469, 24588388728, 24500033159, 24410919145, 24321042917, 24230400545, 24138987948, 24046800826, 23953834883,
  23860085429, 23765547566, 23670216175, 23574085902, 23477151141, 23379406021, 23280844383, 23181459766, 23081245378, 22980194161,
  22878298558, 22775550596, 22671941847, 22567463382, 22462105720, 22355858773, 22248711772, 22140653220, 22031670699, 21921750803,
  21810878981, 21699039336, 21586214383, 21472384679, 21357528381, 21241620579, 21124631575, 21007166923, 20889234545, 20770821062,
  20651907489, 20532501769, 20412601020, 20292295938, 20171412222, 20050030158, 19928146735, 19805758900, 19682863557, 19559457568,
  19435537752, 19311100882, 19186137784, 19060651045, 18934637296, 18808093121, 18681015052, 18553399569, 18425236911, 18296529650,
  18167274104, 18037466548, 17907103174, 17776173660, 17644680565, 17512619925, 17379987684, 17246779734, 17112991900, 16978619939,
  16843659534, 16708099371, 16571941923, 16435182653, 16297816941, 16159840087, 16021247310, 15882121516, 15742531083, 15602294672,
  15461421896, 15319892476, 15177700912, 15034856991, 14891339625, 14747143020, 14602356294, 14456878253, 14310702717, 14163823410,
  14016233895, 13867927616, 13718897895, 13569155030, 13418674859, 13267450260, 13115473917, 12962756384, 12809271982, 12655012921,
  12499989908, 12344176006, 12187620408, 12030276255, 11872115292, 11713128513, 11553306640, 11392640177, 11231140234, 11068775900,
  10905536893, 10741412673, 10576392359, 10410487263, 10243663370, 10075908825, 9907211439, 9737592954, 9567024220, 9395439854,
  9222880404, 9049319398, 8874719721, 8699107232, 8522421771, 8344698762, 8165863809, 7985938114, 7804892885, 7622707300,
  7439365448, 7254843056, 7069114647, 6882161323, 6693959450, 6504484529, 6313712834, 6121612056, 5928178157, 5733355807,
  5537113178, 5339416710, 5140230670, 4939516863, 4737235510, 4533343055, 4327794073, 4120539225, 3911537065, 3700715729,
  3488013418, 3273363105, 3056691267, 2837917215, 2616952523, 2393698631, 2168049977, 1939875467, 1709034137, 1475363883,
  1238675121, 998745329, 755302847, 508015896, 256464011, 0]

private def eVec130 : List Nat :=
[0, 7738363, 15456012, 23152758, 30828418, 38482804, 46115735, 53727027, 61316500, 68883973,
  76429268, 83952207, 91452612, 98930310, 106385126, 113816886, 121225419, 128610555, 135972123, 143309956,
  150623887, 157913750, 165179380, 172420614, 179637288, 186829244, 193996319, 201138357, 208255199, 215346688,
  222412671, 229452992, 236467500, 243456043, 250418471, 257354633, 264264384, 271147575, 278004062, 284833700,
  291636346, 298411858, 305160096, 311880920, 318574192, 325239774, 331877531, 338487329, 345069033, 351622512,
  358147634, 364644270, 371112291, 377551568, 383961978, 390343393, 396695690, 403018746, 409312440, 415576652,
  421811262, 428016153, 434191207, 440336310, 446451346, 452536204, 458590770, 464614935, 470608588, 476571623,
  482503932, 488405410, 494275951, 500115454, 505923817, 511700938, 517446719, 523161061, 528843869, 534495046,
  540114499, 545702134, 551257860, 556781587, 562273226, 567732689, 573159890, 578554744, 583917166, 589247075,
  594544388, 599809027, 605040913, 610239967, 615406115, 620539281, 625639391, 630706374, 635740159, 640740676,
  645707856, 650641633, 655541940, 660408714, 665241890, 670041407, 674807205, 679539222, 684237402, 688901688,
  693532023, 698128353, 702690625, 707218788, 711712789, 716172580, 720598113, 724989339, 729346215, 733668694,
  737956734, 742210292, 746429327, 750613800, 754763672, 758878905, 762959464, 767005312, 771016418, 774992747,
  778934268, 782840951, 786712766, 790549687, 794351684, 798118734, 801850811, 805547891, 809209953, 812836974,
  816428936, 819985818, 823507603, 826994273, 830445814, 833862210, 837243448, 840589515, 843900400, 847176091,
  850416581, 853621859, 856791920, 859926757, 863026364, 866090737, 869119873, 872113769, 875072425, 877995840,
  880884015, 883736952, 886554652, 889337121, 892084362, 894796380, 897473184, 900114779, 902721174, 905292379,
  907828403, 910329259, 912794957, 915225510, 917620934, 919981241, 922306448, 924596571, 926851627, 929071635,
  931256613, 933406582, 935521562, 937601574, 939646641, 941656785, 943632032, 945572405, 947477930, 949348635,
  951184547, 952985698, 954752120, 956483846, 958180911, 959843353, 961471209, 963064518, 964623322, 966147664,
  967637587, 969093136, 970514358, 971901300, 973254013, 974572546, 975856952, 977107282, 978323591, 979505935,
  980654370, 981768953, 982849744, 983896801, 984910187, 985889962, 986836190, 987748935, 988628263, 989474238,
  990286928, 991066401, 991812726, 992525972, 993206210, 993853512, 994467950, 995049597, 995598527, 996114815,
  996598536, 997049767, 997468586, 997855069, 998209295, 998531345, 998821297, 999079232, 999305232, 999499378,
  999661754, 999792441, 999891525, 999959090, 999995219, 1000000000, 999973518, 999915859, 999827110, 999707360,
  999556697, 999375208, 999162983, 998920111, 998646683, 998342789, 998008519, 997643964, 997249217, 996824369,
  996369513, 995884741, 995370146, 994825822, 994251863, 993648362, 993015413, 992353112, 991661553, 990940832,
  990191044, 989412285, 988604650, 987768236, 986903139, 986009457, 985087285, 984136721, 983157862, 982150806,
  981115650, 980052493, 978961431, 977842563, 976695987, 975521802, 974320106, 973090998, 971834576, 970550940,
  969240188, 967902419, 966537732, 965146227, 963728003, 962283159, 960811794, 959314007, 957789899, 956239569,
  954663116, 953060639, 951432238, 949778014, 948098064, 946392490, 944661390, 942904863, 941123010, 939315930,
  937483722, 935626486, 933744320, 931837325, 929905600, 927949243, 925968354, 923963033, 921933466, 919879840,
  917802341, 915701152, 913576456, 911428433, 909257262, 907063122, 904846189, 902606639, 900344646, 898060382,
  895754019, 893425726, 891075673, 888704026, 886310952, 883896616, 881461181, 879004809, 876527662, 874029900,
  871511680, 868973160, 866414497, 863835846, 861237359, 858619190, 855981491, 853324410, 850648098, 847952703,
  845238371, 842505247, 839753477, 836983204, 834194570, 831387716, 828562783, 825719910, 822859234, 819980892,
  817085022, 814171756, 811241230, 808293575, 805328924, 802347407, 799349155, 796334295, 793302956, 790255265,
  787191346, 784111326, 781015327, 777903473, 774775886, 771632686, 768473994, 765299930, 762110610, 758906153,
  755686676, 752452292, 749203118, 745939267, 742660852, 739367985, 736060777, 732739338, 729403779, 726054206,
  722690730, 719313455, 715922489, 712517936, 709099902, 705668490, 702223802, 698765942, 695295009, 691811106,
  688314331, 684804784, 681282563, 677747765, 674200487, 670640826, 667068875, 663484731, 659888486, 656280235,
  652660068, 649028078, 645384356, 641728992, 638062075, 634383695, 630693939, 626992896, 623280651, 619557292,
  615822903, 612077570, 608321376, 604554405, 600776741, 596988464, 593189658, 589380403, 585560779, 581730866,
  577890743, 574040489, 570180182, 566309899, 562429716, 558539711, 554639958, 550730533, 546811509, 542882961,
  538944962, 534997585, 531040901, 527074983, 523099901, 519115727, 515122530, 511129333, 507136136, 503142939,
  499149742, 495156545, 491163348, 487170151, 483176954, 479183757, 475190560, 471197363, 467204166, 463210968,
  459217770, 455224572, 451231374, 447238176, 443244978, 439251780, 435258582, 431265384, 427272186, 423278988,
  419285790, 415292592, 411299394, 407306196, 403312998, 399319800, 395326602, 391333404, 387340206, 383347008,
  379353810, 375360612, 371367414, 367374216, 363381018, 359387820, 355394622, 351401424, 347408226, 343415028,
  339421830, 335428632, 331435434, 327442236, 323449038, 319455840, 315462642, 311469444, 307476246, 303483048,
  299489850, 295496652, 291503454, 287510256, 283517058, 279523860, 275530662, 271537464, 267544266, 263551068,
  259557870, 255564672, 251571474, 247578276, 243585078, 239591880, 235598682, 231605484, 227612286, 223619088,
  219625890, 215632692, 211639494, 207646296, 203653098, 199659900, 195666702, 191673504, 187680306, 183687108,
  179693910, 175700712, 171707514, 167714316, 163721118, 159727920, 155734722, 151741524, 147748326, 143755128,
  139761930, 135768732, 131775534, 127782336, 123789138, 119795940, 115802742, 111809544, 107816346, 103823148,
  99829950, 95836752, 91843554, 87850356, 83857158, 79863960, 75870762, 71877564, 67884366, 63891168,
  59897970, 55904772, 51911574, 47918376, 43925178, 39931980, 35938782, 31945584, 27952386, 23959188,
  19965990, 15972792, 11979594, 7986396, 3993198, 0]

private def u130 : List Nat :=
[0, 207488796, 414258025, 620307691, 825637797, 1030248346, 1234139343, 1437310792, 1639762698, 1841495065,
  2042507898, 2242801203, 2442374985, 2641229250, 2839364003, 3036779252, 3233475002, 3429451261, 3624708035, 3819245331,
  4013063157, 4206161520, 4398540428, 4590199888, 4781139909, 4971360498, 5160861663, 5349643412, 5537705754, 5725048696,
  5911672246, 6097576413, 6282761204, 6467226628, 6650972692, 6833999403, 7016306769, 7197894798, 7378763496, 7558912869,
  7738342924, 7917053667, 8095045103, 8272317237, 8448870073, 8624703615, 8799817866, 8974212830, 9147888506, 9320844897,
  9493082002, 9664599820, 9835398349, 10005477586, 10174837526, 10343478164, 10511399492, 10678601502, 10845084184, 11010847525,
  11175891512, 11340216130, 11503821362, 11666707191, 11828873598, 11990320564, 12151048069, 12311056091, 12470344609, 12628913602,
  12786763047, 12943892921, 13100303203, 13255993869, 13410964898, 13565216267, 13718747954, 13871559938, 14023652198, 14175024713,
  14325677463, 14475610429, 14624823592, 14773316934, 14921090438, 15068144089, 15214477871, 15360091770, 15504985774, 15649159870,
  15792614048, 15935348298, 16077362612, 16218656983, 16359231405, 16499085874, 16638220387, 16776634942, 16914329539, 17051304179,
  17187558864, 17323093598, 17457908387, 17592003239, 17725378162, 17858033167, 17989968263, 18121183465, 18251678788, 18381454247,
  18510509861, 18638845648, 18766461629, 18893357826, 19019534262, 19144990962, 19269727951, 19393745257, 19517042907, 19639620932,
  19761479361, 19882618227, 20003037562, 20122737399, 20241717773, 20359978720, 20477520275, 20594342475, 20710445358, 20825828962,
  20940493325, 21054438487, 21167664487, 21280171364, 21391959158, 21503027910, 21613377659, 21723008445, 21831920307, 21940113285,
  22047587418, 22154342744, 22260379301, 22365697126, 22470296256, 22574176725, 22677338568, 22779781818, 22881506506, 22982512662,
  23082800314, 23182369489, 23281220212, 23379352505, 23476766388, 23573461879, 23669438992, 23764697740, 23859238133, 23953060176,
  24046163872, 24138549219, 24230216213, 24321164845, 24411395102, 24500906965, 24589700412, 24677775416, 24765131943, 24851769955,
  24937689406, 25022890246, 25107372417, 25191135854, 25274180485, 25356506229, 25438112999, 25519000697, 25599169218, 25678618445,
  25757348252, 25835358502, 25912649046, 25989219722, 26065070356, 26140200760, 26214610729, 26288300043, 26361268463, 26433515769,
  26505041760, 26575846251, 26645929073, 26715290074, 26783929117, 26851846086, 26919040876, 26985513396, 27051263570, 27116291336,
  27180596645, 27244179462, 27307039765, 27369177544, 27430592801, 27491285549, 27551255814, 27610503631, 27669029047, 27726832120,
  27783912915, 27840271508, 27895907985, 27950822439, 28005014972, 28058485694, 28111234722, 28163262181, 28214568203, 28265152926,
  28315016495, 28364159061, 28412580779, 28460281810, 28507262320, 28553522479, 28599062462, 28643882446, 28687982613, 28731363152,
  28774024266, 28815966157, 28857189031, 28897693093, 28937478549, 28976545605, 29014894468, 29052525342, 29089438437, 29125633961,
  29161112120, 29195873117, 29229917153, 29263244426, 29295855131, 29327749459, 29358927597, 29389389728, 29419136030, 29448166677,
  29476481837, 29504081672, 29530966338, 29557135985, 29582590759, 29607330800, 29631356238, 29654667196, 29677263787, 29699146115,
  29720314276, 29740768354, 29760508424, 29779534549, 29797846780, 29815445157, 29832329708, 29848500447, 29863957375, 29878700480,
  29892729737, 29906045102, 29918646518, 29930533910, 29941707187, 29952166241, 29961910943, 29970941149, 29979256692, 29986857386,
  29993743024, 29999913377, 30005368194, 30010107199, 30014130092, 30017436547, 30020026212, 30021898707, 30023053625, 30023490527,
  30023208946, 30022208381, 30020488298, 30018048128, 30014887265, 30011005065, 30006400842, 30001073870, 29995023377, 29988248547,
  29980748514, 29972522361, 29963569117, 29953887754, 29943477182, 29932336248, 29920463730, 29907858331, 29894518677, 29880443309,
  29865630675, 29850079124, 29833786895, 29816752107, 29798972743, 29780446633, 29761171433, 29741144589, 29720368223, 29698844503,
  29676575477, 29653563032, 29629809100, 29605315577, 29580085042, 29554118713, 29527418417, 29499985943, 29471823043, 29442931432,
  29413312787, 29382968749, 29351900920, 29320110820, 29287599976, 29254369879, 29220421981, 29185757698, 29150378405, 29114285394,
  29077479966, 29039963383, 29001736869, 28962801610, 28923158703, 28882809256, 28841754339, 28799994981, 28757532172, 28714366863,
  28670499964, 28625932346, 28580664785, 28534698071, 28488032953, 28440670138, 28392610292, 28343854039, 28294402636, 28244257855,
  28193420062, 28141889692, 28089667022, 28036752283, 27983145781, 27928847657, 27873858007, 27818177610, 27761806462, 27704744511,
  27646991657, 27588547752, 27529412598, 27469585947, 27409067633, 27347857305, 27285954559, 27223358939, 27160070074, 27096087397,
  27031410286, 26966038207, 26899970421, 26833206575, 26765745958, 26697587646, 26628730653, 26559173930, 26488916363, 26417956932,
  26346294386, 26273927406, 26200854601, 26127074507, 26052585760, 25977386742, 25901475759, 25824851034, 25747510972, 25669453767,
  25590677122, 25511179071, 25430957459, 25350009862, 25268334073, 25185927440, 25102787605, 25018911652, 24934296856, 24848940288,
  24762838881, 24675989471, 24588388730, 24500033161, 24410919147, 24321042919, 24230400547, 24138987950, 24046800828, 23953834885,
  23860085431, 23765547568, 23670216177, 23574085904, 23477151143, 23379406023, 23280844385, 23181459768, 23081245380, 22980194163,
  22878298560, 22775550598, 22671941849, 22567463384, 22462105722, 22355858775, 22248711774, 22140653222, 22031670701, 21921750805,
  21810878983, 21699039338, 21586214385, 21472384681, 21357528383, 21241620581, 21124631577, 21007166925, 20889234547, 20770821064,
  20651907491, 20532501771, 20412601022, 20292295940, 20171412224, 20050030160, 19928146737, 19805758902, 19682863559, 19559457570,
  19435537754, 19311100884, 19186137786, 19060651047, 18934637298, 18808093123, 18681015054, 18553399571, 18425236913, 18296529652,
  18167274106, 18037466550, 17907103176, 17776173662, 17644680567, 17512619927, 17379987686, 17246779736, 17112991902, 16978619941,
  16843659536, 16708099373, 16571941925, 16435182655, 16297816943, 16159840089, 16021247312, 15882121518, 15742531085, 15602294674,
  15461421898, 15319892478, 15177700913, 15034856992, 14891339626, 14747143021, 14602356295, 14456878254, 14310702718, 14163823411,
  14016233896, 13867927617, 13718897896, 13569155031, 13418674860, 13267450261, 13115473918, 12962756385, 12809271983, 12655012922,
  12499989909, 12344176007, 12187620409, 12030276256, 11872115293, 11713128514, 11553306641, 11392640178, 11231140235, 11068775901,
  10905536894, 10741412674, 10576392360, 10410487264, 10243663371, 10075908826, 9907211440, 9737592955, 9567024221, 9395439855,
  9222880405, 9049319399, 8874719722, 8699107233, 8522421772, 8344698763, 8165863810, 7985938115, 7804892886, 7622707301,
  7439365449, 7254843057, 7069114648, 6882161324, 6693959451, 6504484530, 6313712835, 6121612057, 5928178158, 5733355808,
  5537113179, 5339416711, 5140230671, 4939516864, 4737235511, 4533343056, 4327794074, 4120539226, 3911537066, 3700715730,
  3488013419, 3273363106, 3056691268, 2837917216, 2616952524, 2393698632, 2168049978, 1939875468, 1709034138, 1475363884,
  1238675122, 998745330, 755302848, 508015897, 256464012, 0]

private def c169_out : List Nat :=
[0, 190978221, 381312561, 571002690, 760048279, 948449000, 1136204528, 1323314538, 1509778708, 1695596717,
  1880768246, 2065292977, 2249170594, 2432400784, 2614983235, 2796917636, 2978203679, 3158841057, 3338829465, 3518168601,
  3696858164, 3874897855, 4052287376, 4229026433, 4405114733, 4580551984, 4755337898, 4929472187, 5102954566, 5275784752,
  5447962464, 5619487423, 5790359351, 5960577974, 6130143017, 6299054210, 6467311283, 6634913968, 6801861999, 6968155112,
  7133793045, 7298775538, 7463102332, 7626773170, 7789787797, 7952145959, 8113847404, 8274891882, 8435279144, 8595008943,
  8754081032, 8912495168, 9070251107, 9227348608, 9383787430, 9539567334, 9694688082, 9849149437, 10002951163, 10156093026,
  10308574792, 10460396228, 10611557101, 10762057180, 10911896235, 11061074035, 11209590351, 11357444954, 11504637615, 11651168106,
  11797036198, 11942241663, 12086784273, 12230663800, 12373880016, 12516432691, 12658321597, 12799546505, 12940107184, 13080003404,
  13219234933, 13357801538, 13495702986, 13632939041, 13769509468, 13905414028, 14040652483, 14175224590, 14309130107, 14442368788,
  14574940386, 14706844650, 14838081327, 14968650161, 15098550893, 15227783261, 15356346998, 15484241834, 15611467495, 15738023702,
  15863910172, 15989126616, 16113672740, 16237548244, 16360752822, 16483286160, 16605147938, 16726337828, 16846855493, 16966700587,
  17085872754, 17204371648, 17322196936, 17439348294, 17555825409, 17671627977, 17786755705, 17901208313, 18014985526, 18128087080,
  18240512721, 18352262202, 18463335285, 18573731742, 18683451352, 18792493904, 18900859193, 19008547022, 19115557203, 19221889553,
  19327543899, 19432520073, 19536817914, 19640437268, 19743377986, 19845639928, 19947222957, 20048126943, 20148351762, 20247897294,
  20346763425, 20444950046, 20542457053, 20639284346, 20735431829, 20830899412, 20925687006, 21019794528, 21113221898, 21205969039,
  21298035878, 21389422346, 21480128385, 21570153937, 21659498947, 21748163362, 21836147129, 21923450197, 22010072517, 22096014039,
  22181274718, 22265854508, 22349753365, 22432971242, 22515508093, 22597363872, 22678538530, 22759032020, 22838844291, 22917975293,
  22996424972, 23074193273, 23151280140, 23227685513, 23303409330, 23378451526, 23452812035, 23526490788, 23599487711, 23671802728,
  23743435756, 23814386709, 23884655497, 23954242023, 24023146186, 24091367878, 24158906986, 24225763389, 24291936962, 24357427571,
  24422235075, 24486359326, 24549800169, 24612557439, 24674630962, 24736020556, 24796726028, 24856747176, 24916083787, 24974735637,
  25032702492, 25089984104, 25146580215, 25202490553, 25257714832, 25312252753, 25366104002, 25419268251, 25471745154, 25523534351,
  25574635463, 25625048093, 25674771828, 25723806234, 25772150857, 25819805221, 25866768828, 25913041156, 25958621660, 26003509768,
  26047704882, 26091206374, 26134013587, 26176125834, 26217542392, 26258262505, 26298285379, 26337610179, 26376236028, 26414162004,
  26451387137, 26487910404, 26523730726, 26558846961, 26593257900, 26626962259, 26659958673, 26692245681, 26723821715, 26754685079,
  26784837686, 26814281790, 26843019793, 26871053526, 26898384797, 26925015367, 26950947001, 26976181444, 27000720418, 27024565624,
  27047718716, 27070181353, 27091955171, 27113041786, 27133442792, 27153159736, 27172194114, 27190547458, 27208221331, 27225217165,
  27241536343, 27257180339, 27272150576, 27286448484, 27300075614, 27313033294, 27325322804, 27336945429, 27347902493, 27358195237,
  27367824883, 27376792629, 27385099653, 27392747110, 27399736163, 27406067954, 27411743572, 27416764084, 27421130566, 27424844071,
  27427905693, 27430316441, 27432077205, 27433188917, 27433652487, 27433469355, 27432639921, 27431165059, 27429045619, 27426282429,
  27422876293, 27418827991, 27414138280, 27408807895, 27402837510, 27396227811, 27388979460, 27381093096, 27372569333, 27363408759,
  27353611903, 27343179305, 27332111480, 27320408918, 27308072083, 27295101377, 27281497212, 27267259976, 27252390031, 27236887711,
  27220753324, 27203987151, 27186589446, 27168560394, 27149900194, 27130609017, 27110687005, 27090134272, 27068950903, 27047137472,
  27024694956, 27001623251, 26977922312, 26953591974, 26928632040, 26903042373, 26876822710, 26849972758, 26822492750, 26794382321,
  26765641071, 26736268565, 26706264332, 26675627866, 26644358624, 26612456126, 26579919754, 26546748849, 26512942715, 26478500721,
  26443422087, 26407705994, 26371351689, 26334358264, 26296725109, 26258451339, 26219535908, 26179977721, 26139775637, 26098928463,
  26057435080, 26015294193, 25972504453, 25929064457, 25884972746, 25840227935, 25794828448, 25748772646, 25702058829, 25654685436,
  25606650741, 25557952641, 25508589288, 25458558685, 25407858629, 25356487082, 25304441663, 25251720213, 25198320147, 25144239020,
  25089474230, 25034023069, 24977882748, 24921050353, 24863522836, 24805297053, 24746369741, 24686737510, 24626396849, 24565344077,
  24503575510, 24441087158, 24377874867, 24313934308, 24249260965, 24183850124, 24117696861, 24050796024, 23983142222, 23914729803,
  23845552902, 23775605264, 23704880304, 23633371077, 23561070244, 23487970031, 23414062184, 23339337913, 23263787854, 23187401919,
  23110169242, 23032078057, 22953115542, 22873267623, 22792518691, 22710851244, 22628245354, 22544677000, 22460719105, 22376431508,
  22291841454, 22206854523, 22121468912, 22035678532, 21949485809, 21862888883, 21775885873, 21688474879, 21600649594, 21512412469,
  21423761544, 21334694836, 21245210344, 21155301523, 21064961742, 20974198045, 20883017558, 20791399669, 20699337520, 20606847659,
  20513923193, 20420566662, 20326799756, 20232586699, 20137920347, 20042803191, 19947242660, 19851226548, 19754752425, 19657817822,
  19560420262, 19462557226, 19364231267, 19265439837, 19166175182, 19066434646, 18966220817, 18865531006, 18764373134, 18662733818,
  18560594071, 18457961833, 18354834220, 18251301924, 18147190642, 18042580657, 17937468955, 17831852479, 17725728132, 17619092772,
  17511943214, 17404276228, 17296082637, 17187365024, 17078120018, 16968344198, 16858034094, 16747186182, 16635790697, 16523850207,
  16411361027, 16298319428, 16184721598, 16070557210, 15955828820, 15840532459, 15724664068, 15608219534, 15491194677, 15373585250,
  15255386931, 15136588402, 15017192131, 14897193575, 14776588110, 14655371031, 14533537552, 14411170573, 14288338467, 14164859889,
  14040744446, 13915971854, 13790536606, 13664448483, 13537686391, 13410244530, 13282212010, 13153487632, 13024065208, 12893938454,
  12763100927, 12631546062, 12499267175, 12366274555, 12232544032, 12098068476, 11962840562, 11826870836, 11690133608, 11552621079,
  11414343948, 11275275267, 11135464218, 10994863932, 10853446142, 10711201832, 10568121712, 10424196274, 10279436615, 10133811810,
  9987311565, 9839925325, 9691642196, 9542473474, 9392385129, 9241365289, 9089401749, 8936516233, 8782679572, 8627826365,
  8471997140, 8315165403, 8157294019, 7998408823, 7838449632, 7677451845, 7515341040, 7352138391, 7187815077, 7022350245,
  6855727953, 6687923893, 6518912552, 6348674994, 6177187544, 6004425659, 5830365569, 5654974913, 5478249602, 5300134248,
  5120596961, 4939604117, 4757119910, 4573106068, 4387522726, 4200326236, 4011471070, 3820907776, 3628594782, 3434460085,
  3238441727, 3040472501, 2840478681, 2638379341, 2434085780, 2227499112, 2018513385, 1806997027, 1592808477, 1375784864,
  1155735580, 932436671, 705614329, 474933193, 239965635, 0]

private def c170_out : List Nat :=
[0, 176321752, 352034540, 527138319, 701633045, 875518672, 1048795157, 1221462456, 1393520525, 1564969322,
  1735808804, 1906038928, 2075659652, 2244670934, 2413072732, 2580865003, 2748047706, 2914620797, 3080584235, 3245937976,
  3410681978, 3574816197, 3738340590, 3901255112, 4063559718, 4225254363, 4386339001, 4546813585, 4706678067, 4865932399,
  5024576530, 5182610411, 5340033989, 5496847211, 5653050023, 5808642369, 5963624192, 6117995433, 6271756031, 6424905923,
  6577445045, 6729373330, 6880690710, 7031397114, 7181492469, 7330976698, 7479849724, 7628111465, 7775761836, 7922800750,
  8069228117, 8215043843, 8360247830, 8504839976, 8648820177, 8792188322, 8934944298, 9077087985, 9218619261, 9359537996,
  9499844057, 9639537303, 9778617589, 9917084762, 10054938663, 10192179125, 10328805974, 10464819027, 10600218091, 10735002985,
  10869173537, 11002729587, 11135670987, 11267997598, 11399709292, 11530805948, 11661287455, 11791153709, 11920404617, 12049040091,
  12177060054, 12304464435, 12431253172, 12557426210, 12682983501, 12807925006, 12932250690, 13055960528, 13179054501, 13301532596,
  13423394806, 13544641131, 13665271578, 13785286159, 13904684893, 14023467806, 14141634928, 14259186295, 14376121948, 14492441934,
  14608146304, 14723235114, 14837708425, 14951566302, 15064808815, 15177436038, 15289448049, 15400844930, 15511626767, 15621793649,
  15731345671, 15840282930, 15948605526, 16056313562, 16163407145, 16269886386, 16375751398, 16481002295, 16585639195, 16689662217,
  16793071483, 16895867117, 16998049245, 17099617995, 17200573497, 17300915881, 17400645280, 17499761827, 17598265657, 17696156907,
  17793435712, 17890102210, 17986156539, 18081598837, 18176429242, 18270647893, 18364254929, 18457250488, 18549634708, 18641407727,
  18732569682, 18823120709, 18913060945, 19002390524, 19091109579, 19179218242, 19266716644, 19353604914, 19439883179, 19525551568,
  19610610212, 19695059241, 19778898782, 19862128958, 19944749889, 20026761693, 20108164483, 20188958369, 20269143461, 20348719864,
  20427687678, 20506047000, 20583797922, 20660940530, 20737474906, 20813401127, 20888719265, 20963429387, 21037531552, 21111025816,
  21183912227, 21256190829, 21327861657, 21398924742, 21469380108, 21539227774, 21608467750, 21677100040, 21745124639, 21812541533,
  21879350702, 21945552117, 22011145739, 22076131521, 22140509406, 22204279328, 22267441211, 22329994969, 22391940505, 22453277713,
  22514006476, 22574126664, 22633638135, 22692540737, 22750834304, 22808518657, 22865593605, 22922058942, 22977914449, 23033159892,
  23087795022, 23141819575, 23195233270, 23248035811, 23300226885, 23351806160, 23402773287, 23453127897, 23502869603, 23551997996,
  23600512649, 23648413111, 23695698910, 23742369549, 23788424508, 23833863240, 23878685173, 23922889706, 23966476209, 24009444023,
  24051792456, 24093520784, 24134628246, 24175114045, 24214977345, 24254217269, 24292832894, 24330823251, 24368187322, 24404924034,
  24441032256, 24476510794, 24511358385, 24545573690, 24579155286, 24612101656, 24644411172, 24676082077, 24707115846, 24737513935,
  24767278144, 24796410423, 24824912154, 24852784701, 24880029385, 24906647532, 24932640449, 24958009426, 24982755733, 25006880596,
  25030385248, 25053270903, 25075538757, 25097189986, 25118225721, 25138647048, 25158455087, 25177650994, 25196235797, 25214210478,
  25231576109, 25248333717, 25264484336, 25280029123, 25294969018, 25309304912, 25323037706, 25336168340, 25348697676, 25360626557,
  25371955807, 25382686229, 25392818608, 25402353738, 25411292395, 25419635304, 25427383170, 25434536709, 25441096617, 25447063633,
  25452438412, 25457221494, 25461413463, 25465014883, 25468026846, 25470449414, 25472283121, 25473528479, 25474185980, 25474256094,
  25473739271, 25472635938, 25470946502, 25468671312, 25465810732, 25462365103, 25458334745, 25453719953, 25448521003, 25442738109,
  25436371500, 25429421383, 25421887940, 25413771331, 25405071653, 25395789018, 25385923515, 25375475207, 25364444134, 25352830310,
  25340633724, 25327854340, 25314492056, 25300546785, 25286018413, 25270906800, 25255211779, 25238933156, 25222071225, 25204626682,
  25186599151, 25167988315, 25148793740, 25129014962, 25108651577, 25087703059, 25066168851, 25044048924, 25021342654, 24998049384,
  24974168423, 24949699048, 24924640500, 24898991986, 24872752778, 24845922010, 24818498779, 24790482145, 24761871234, 24732665028,
  24702862468, 24672462564, 24641464174, 24609866451, 24577668278, 24544868379, 24511465431, 24477458065, 24442844864, 24407624484,
  24371795408, 24335356067, 24298304839, 24260640048, 24222360093, 24183463183, 24143947469, 24103811039, 24063052120, 24021668780,
  23979658712, 23937019861, 23893750029, 23849846812, 23805307973, 23760130932, 23714313334, 23667852401, 23620745493, 23572989819,
  23524582480, 23475520501, 23425800781, 23375420087, 23324375095, 23272662359, 23220278311, 23167219264, 23113481361, 23059060744,
  23003953253, 22948154564, 22891660180, 22834465422, 22776565411, 22717955063, 22658629068, 22598581878, 22537807688, 22476300483,
  22414053858, 22351061082, 22287315069, 22222808340, 22157532984, 22091480616, 22024642317, 21957008599, 21888569254, 21819313303,
  21749228872, 21678303037, 21606521631, 21533868962, 21460327455, 21385877125, 21310493917, 21234722908, 21158562358, 21082072106,
  21005279398, 20928089813, 20850501548, 20772508514, 20694113136, 20615313555, 20536107891, 20456494243, 20376466304, 20296026525,
  20215172945, 20133903583, 20052216437, 19970104961, 19887562526, 19804596174, 19721213032, 19637392489, 19553127686, 19468435170,
  19383308050, 19297748865, 19211779305, 19125363593, 19038494586, 18951174776, 18863411590, 18775192823, 18686516046, 18597378789,
  18507778575, 18417712884, 18327184271, 18236190187, 18144722878, 18052779688, 17960363204, 17867470739, 17774110212, 17680268242,
  17585925841, 17491090949, 17395760681, 17300025731, 17203711795, 17106899156, 17009584800, 16911765670, 16813438668, 16714600653,
  16615248441, 16515378801, 16414982556, 16314062289, 16212614629, 16110636155, 16008123397, 15905072831, 15801474692, 15697331548,
  15592639714, 15487395461, 15381594976, 15275227934, 15168296890, 15060797875, 14952726830, 14844079642, 14734852131, 14625040049,
  14514639076, 14403637893, 14292038968, 14179837758, 14067029639, 13953609906, 13839573772, 13725004139, 13609969378, 13494288146,
  13377970049, 13260994803, 13143356901, 13025066124, 12906101378, 12786456863, 12666221689, 12545294656, 12423669578, 12301340170,
  12178299988, 12054542469, 11930060928, 11804865654, 11678932477, 11552254267, 11424823699, 11296651318, 11167711436, 11037996253,
  10907516468, 10776245133, 10644231430, 10511428490, 10377808046, 10243361082, 10108078308, 9971950215, 9834987901, 9697160442,
  9558457543, 9418868649, 9278382866, 9137011490, 8994720491, 8851497997, 8707331803, 8562243632, 8416204317, 8269148456,
  8121116577, 7972082186, 7822008147, 7670920297, 7518758452, 7365558011, 7211244552, 7055839249, 6899313281, 6741645795,
  6582820849, 6422814135, 6261600139, 6099159927, 5935469823, 5770505284, 5604242539, 5436649229, 5267721264, 5097403256,
  4925663315, 4752467817, 4577780956, 4401564460, 4223778464, 4044379320, 3863321499, 3680555551, 3496039903, 3309702551,
  3121481539, 2931309659, 2739113185, 2544811191, 2348314976, 2149525654, 1948337273, 1744618261, 1538227057, 1329000790,
  1116748852, 901247289, 682222292, 459338502, 232168289, 0]

private def c171_out : List Nat :=
[0, 173204920, 345812076, 517821468, 689233097, 860046964, 1030263070, 1199881414, 1368901997, 1537324819,
  1705149879, 1872377176, 2039006709, 2205038476, 2370472475, 2535308703, 2699547157, 2863187832, 3026230722, 3188675822,
  3350523126, 3511772625, 3672424311, 3832478174, 3991934202, 4150792383, 4309052704, 4466715150, 4623779704, 4780246348,
  4936115063, 5091385827, 5246058616, 5400133406, 5553610169, 5706488877, 5858769498, 6010451998, 6161536341, 6312022488,
  6461910398, 6611200027, 6759891328, 6907984251, 7055478743, 7202374748, 7348672206, 7494371053, 7639471222, 7783972643,
  7927875239, 8071178932, 8213883637, 8355989266, 8497495725, 8638402915, 8778710731, 8918419064, 9057527797, 9196036808,
  9333945968, 9471255141, 9607964183, 9744072941, 9879581255, 10014488955, 10148795881, 10282501881, 10415606812, 10548110543,
  10680012954, 10811313934, 10942013380, 11072111196, 11201607295, 11330501597, 11458794030, 11586484530, 11713573040, 11840059509,
  11965943895, 12091226161, 12215906277, 12339984221, 12463459976, 12586333531, 12708604881, 12830274029, 12951340981, 13071805749,
  13191668353, 13310928816, 13429587168, 13547643445, 13665097686, 13781949936, 13898200245, 14013848666, 14128895258, 14243340083,
  14357183207, 14470424701, 14583064639, 14695103099, 14806540162, 14917375913, 15027610441, 15137243837, 15246276195, 15354707614,
  15462538194, 15569768037, 15676397249, 15782425941, 15887854222, 15992682205, 16096910004, 16200537735, 16303565516, 16405993467,
  16507821710, 16609050367, 16709679562, 16809709419, 16909140065, 17007971626, 17106204229, 17203838003, 17300873076, 17397309577,
  17493147634, 17588387377, 17683028934, 17777072434, 17870518005, 17963365775, 18055615871, 18147268419, 18238323544, 18328781371,
  18418642023, 18507905622, 18596572288, 18684642140, 18772115295, 18858991867, 18945271970, 19030955718, 19116043227, 19200534612,
  19284429984, 19367729451, 19450433117, 19532541083, 19614053447, 19694970301, 19775291738, 19855017847, 19934148710, 20012684406,
  20090625009, 20167970588, 20244721207, 20320876924, 20396437793, 20471403861, 20545775169, 20619551754, 20692733645, 20765320866,
  20837313433, 20908711357, 20979514642, 21049723287, 21119337283, 21188356612, 21256781249, 21324611161, 21391846306, 21458486635,
  21524532088, 21589982597, 21654838084, 21719098462, 21782763635, 21845833495, 21908307923, 21970186793, 22031469965, 22092157289,
  22152248602, 22211743729, 22270642483, 22328944664, 22386650058, 22443758439, 22500269566, 22556183184, 22611499022, 22666216794,
  22720336198, 22773856917, 22826778615, 22879100940, 22930823521, 22981945969, 23032467874, 23082388808, 23131708321, 23180425943,
  23228541180, 23276053515, 23322962407, 23369267289, 23414967569, 23460062626, 23504551810, 23548434442, 23591709811, 23634377174,
  23676435751, 23717884727, 23758723248, 23798950417, 23838565295, 23877566897, 23915954187, 23953726075, 23990881416, 24027419000,
  24063337550, 24098635713, 24133312054, 24167365042, 24200793041, 24233594282, 24265770173, 24297322104, 24328251445, 24358559909,
  24388249358, 24417321091, 24445776389, 24473616490, 24500842639, 24527456062, 24553457967, 24578849545, 24603631943, 24627806314,
  24651373794, 24674335501, 24696692534, 24718445948, 24739596752, 24760145992, 24780094748, 24799443974, 24818194577, 24836347557,
  24853903868, 24870864472, 24887230453, 24903002679, 24918181972, 24932769163, 24946765121, 24960170640, 24972986494, 24985213439,
  24996852211, 25007903528, 25018368118, 25028246690, 25037539904, 25046248400, 25054372829, 25061913824, 25068872059, 25075248127,
  25081042506, 25086255717, 25090888263, 25094941172, 25098414448, 25101308564, 25103623974, 25105361109, 25106520382, 25107102183,
  25107106882, 25106534828, 25105386315, 25103661649, 25101361115, 25098484977, 25095033477, 25091006834, 25086405209, 25081228778,
  25075477693, 25069152084, 25062252058, 25054777662, 25046728956, 25038105977, 25028908738, 25019137228, 25008791411, 24997871228,
  24986376594, 24974307358, 24961663385, 24948444513, 24934650556, 24920281300, 24905336504, 24889816414, 24873721675, 24857051867,
  24839806628, 24821985480, 24803587916, 24784613489, 24765061631, 24744931744, 24724223753, 24702936994, 24681070769, 24658624347,
  24635596965, 24611987826, 24587796098, 24563021013, 24537661668, 24511717123, 24485186400, 24458068589, 24430362635, 24402067444,
  24373181990, 24343705096, 24313635879, 24282973188, 24251715712, 24219862097, 24187410941, 24154360794, 24120710282, 24086457855,
  24051601915, 24016140809, 23980072831, 23943396352, 23906109552, 23868210552, 23829697415, 23790568339, 23750821365, 23710454161,
  23669464647, 23627850600, 23585609591, 23542739359, 23499237302, 23455101042, 23410327779, 23364914852, 23318859449, 23272158652,
  23224809466, 23176808771, 23128153318, 23078839765, 23028864651, 22978224392, 22926915286, 22874933463, 22822275052, 22768935881,
  22714911615, 22660197749, 22604789594, 22548682266, 22491870674, 22434349504, 22376113205, 22317155970, 22257471783, 22197054242,
  22135896620, 22073991836, 22011332420, 21947910472, 21883717620, 21818744962, 21752983028, 21686421636, 21619049833, 21550855780,
  21481826591, 21411948146, 21341204806, 21269579064, 21197051013, 21123596701, 21049756319, 20975528136, 20900910412, 20825962986,
  20750713104, 20675066345, 20599020906, 20522570698, 20445718146, 20368461391, 20290798553, 20212727731, 20134242618, 20055345665,
  19976034911, 19896308375, 19816164055, 19735595405, 19654595796, 19573172270, 19491331954, 19409054237, 19326332260, 19243182570,
  19159598276, 19075581917, 18991155183, 18906282297, 18820956116, 18735179132, 18648958772, 18562282831, 18475148880, 18387554449,
  18299497061, 18210974196, 18121988409, 18032537151, 17942612668, 17852212304, 17761338646, 17669989007, 17578171306, 17485872162,
  17393072587, 17299780521, 17205993079, 17111800955, 17017029845, 16921760032, 16825988502, 16729712198, 16632928022, 16535632834,
  16437823448, 16339496634, 16240643215, 16141265774, 16041360940, 15940925292, 15839955360, 15738447620, 15636392307, 15533791989,
  15430642981, 15326941554, 15222683895, 15117859679, 15012471461, 14906515272, 14799987053, 14692882691, 14585198006, 14476928750,
  14368070603, 14258612246, 14148556147, 14037897763, 13926632470, 13814755563, 13702262255, 13589235448, 13475743513, 13361605107,
  13246829836, 13131397416, 13015302340, 12898554389, 12781132469, 12663030780, 12544338432, 12424954225, 12304871973, 12184085391,
  12062588035, 11940373342, 11817434627, 11693782179, 11569391828, 11444256444, 11318368702, 11191739147, 11064342091, 10936169734,
  10807232775, 10677504266, 10547033389, 10415773275, 10283695657, 10150791519, 10017051571, 9882466304, 9747046816, 9610762183,
  9473602110, 9335556042, 9196613085, 9056784535, 8916036362, 8774356694, 8631733326, 8488187982, 8343691493, 8198178458,
  8051689405, 7904197840, 7755666627, 7606121603, 7455502584, 7303844969, 7151074336, 6997211859, 6842228717, 6686104057,
  6528821937, 6370358049, 6210686879, 6049789493, 5887642215, 5724220502, 5559500583, 5393450099, 5226064960, 5057289778,
  4887092663, 4715439991, 4542295956, 4367622286, 4191379116, 4013522798, 3834007804, 3652784682, 3469811860, 3285017334,
  3098339148, 2909710094, 2719056446, 2526297278, 2331343889, 2134097393, 1934451838, 1732275652, 1527427274, 1319743833,
  1109034721, 895075984, 677593813, 456252849, 230625463, 0]

private def c172_m0 : List Nat :=
[0, 171330625, 342070127, 512218530, 681775857, 850742131, 1019117374, 1186901609, 1354094857, 1520697138,
  1686708472, 1852128879, 2016958377, 2181196984, 2344844716, 2507901589, 2670367618, 2832242817, 2993527198, 3154220772,
  3314323549, 3473835538, 3632756746, 3791087178, 3948826839, 4105975731, 4262533854, 4418501208, 4573877789, 4728663593,
  4882858612, 5036462837, 5189476257, 5341898858, 5493730623, 5644971533, 5795621567, 5945680700, 6095148905, 6244026152,
  6392312407, 6540007633, 6687111790, 6833624834, 6979546717, 7124877388, 7269616791, 7413764867, 7557321551, 7700286774,
  7842660463, 7984442539, 8125632918, 8266231510, 8406238219, 8545652944, 8684475577, 8822706003, 8960344100, 9097389738,
  9233842780, 9369703078, 9504970477, 9639644830, 9773725998, 9907213851, 10040108268, 10172409138, 10304116360, 10435229843,
  10565749502, 10695675259, 10825007045, 10953744797, 11081888460, 11209437985, 11336393330, 11462754460, 11588521346, 11713693966,
  11838272304, 11962256349, 12085646096, 12208441547, 12330642709, 12452249595, 12573262221, 12693680611, 12813504792, 12932734797,
  13051370666, 13169412441, 13286860171, 13403713907, 13519973706, 13635639628, 13750711738, 13865190104, 13979074797, 14092365893,
  14205063471, 14317167613, 14428678404, 14539595932, 14649920289, 14759651569, 14868789870, 14977335291, 15085287935, 15192647905,
  15299415308, 15405590256, 15511172859, 15616163229, 15720561480, 15824367729, 15927582093, 16030204690, 16132235640, 16233675065,
  16334523086, 16434779826, 16534445408, 16633519957, 16732003597, 16829896453, 16927198650, 17023910313, 17120031567, 17215562536,
  17310503345, 17404854118, 17498614979, 17591786050, 17684367452, 17776359307, 17867761734, 17958574852, 18048798778, 18138433628,
  18227479515, 18315936551, 18403804847, 18491084510, 18577775647, 18663878363, 18749392769, 18834318970, 18918657070, 19002407169,
  19085569363, 19168143745, 19250130403, 19331529422, 19412340886, 19492564874, 19572201460, 19651250714, 19729712701, 19807587480,
  19884875105, 19961575626, 20037689086, 20113215523, 20188154969, 20262507450, 20336272986, 20409451590, 20482043268, 20554048021,
  20625465844, 20696296724, 20766540642, 20836197570, 20905267473, 20973750306, 21041646018, 21108954548, 21175675827, 21241809775,
  21307356304, 21372315317, 21436686706, 21500470353, 21563666129, 21626273896, 21688293504, 21749724792, 21810567586, 21870821702,
  21930486941, 21989563093, 22048049933, 22105947225, 22163254717, 22219972143, 22276099223, 22331635661, 22386581144, 22440935345,
  22494697918, 22547868501, 22600446713, 22652432155, 22703824409, 22754623036, 22804827577, 22854437552, 22903452459, 22951871772,
  22999694941, 23046921391, 23093550520, 23139581700, 23185014274, 23229847554, 23274080822, 23317713327, 23360744284, 23403172870,
  23444998225, 23486219446, 23526835590, 23566845665, 23606248631, 23645043395, 23683228807, 23720803655, 23757766659, 23794116465,
  23829851637, 23864970645, 23899471853, 23933353497, 23966616943, 23999263541, 24031294623, 24062711503, 24093515835, 24123709421,
  24153293505, 24182269313, 24210638028, 24238400840, 24265558922, 24292113429, 24318065498, 24343416223, 24368166706, 24392318030,
  24415871262, 24438827450, 24461187599, 24482952668, 24504123652, 24524701582, 24544687363, 24564081854, 24582886007, 24601100727,
  24618726929, 24635765649, 24652217709, 24668083884, 24683364959, 24698061758, 24712175030, 24725705504, 24738653891, 24751020884,
  24762807157, 24774013395, 24784640264, 24794688381, 24804158344, 24813050762, 24821366227, 24829105371, 24836268746, 24842856790,
  24848869984, 24854308791, 24859174197, 24863466170, 24867185144, 24870331534, 24872905734, 24874908118, 24876339039, 24877198830,
  24877487804, 24877206217, 24876354341, 24874932424, 24872940695, 24870379360, 24867248604, 24863548554, 24859279351, 24854441115,
  24849033941, 24843057904, 24836513017, 24829399309, 24821716784, 24813465424, 24804645186, 24795256003, 24785297785, 24774770416,
  24763673716, 24752007519, 24739771635, 24726965848, 24713589915, 24699643567, 24685127018, 24670040880, 24654384706, 24638158107,
  24621360578, 24603991587, 24586050660, 24567537204, 24548450596, 24528790733, 24508556926, 24487748454, 24466364563, 24444404466,
  24421867342, 24398752337, 24375058661, 24350785388, 24325931556, 24300496166, 24274478287, 24247876843, 24220690719, 24192918869,
  24164560097, 24135613499, 24106077904, 24075951983, 24045234363, 24013923625, 23982018302, 23949517002, 23916418159, 23882720158,
  23848421331, 23813519957, 23778014390, 23741902796, 23705183283, 23667853899, 23629912829, 23591358100, 23552187369, 23512398543,
  23471989387, 23430957463, 23389300498, 23347015882, 23304101225, 23260553719, 23216370696, 23171549335, 23126086711, 23079979822,
  23033225544, 22985820621, 22937761707, 22889045337, 22839667925, 22789625766, 22738914988, 22687531720, 22635471790, 22582730864,
  22529304440, 22475187832, 22420376160, 22364864340, 22308647063, 22251718788, 22194073717, 22135705845, 22076608784, 22016775821,
  21956199892, 21894873546, 21832788905, 21769937620, 21706310816, 21641899054, 21576692185, 21510679296, 21443848590, 21376187230,
  21307681153, 21238314785, 21168070692, 21096929057, 21024866039, 20952418657, 20879585205, 20806363952, 20732753158, 20658812662,
  20584569710, 20509929881, 20434891371, 20359448093, 20283602471, 20207352646, 20130696737, 20053632845, 19976154662, 19898264639,
  19819960815, 19741241209, 19662103819, 19582542099, 19502549420, 19422132824, 19341299438, 19260028651, 19178313604, 19096170844,
  19013593480, 18930584051, 18847164246, 18763298290, 18678979039, 18594208985, 18508995555, 18423326544, 18337199522, 18250612021,
  18163561563, 18076045628, 17988066771, 17899622442, 17810704888, 17721311453, 17631444725, 17541102015, 17450291244, 17358999029,
  17267206384, 17174921247, 17082140735, 16988955541, 16895191361, 16800928478, 16706163877, 16610894503, 16515117257, 16418828998,
  16322026541, 16224706657, 16126860167, 16028489656, 15929591752, 15830163034, 15730200031, 15629699221, 15528650837, 15427057449,
  15324915371, 15222220874, 15118970145, 15015152859, 14910771571, 14805822312, 14700301022, 14594203589, 14487525834, 14380263508,
  14272412291, 14163960864, 14054911695, 13945260241, 13835001878, 13724131901, 13612645523, 13500625645, 13388140640, 13275009163,
  13161240822, 13046815331, 12931727184, 12815986163, 12699571172, 12582476412, 12464790993, 12346413716, 12227338393, 12107558741,
  11987068315, 11865860552, 11743928767, 11621283249, 11497899828, 11373771373, 11248890560, 11123267935, 10996877809, 10869712382,
  10741782353, 10613060773, 10483596826, 10353343642, 10222272954, 10090375745, 9957642726, 9824064389, 9689651831, 9554374128,
  9418220985, 9281181847, 9143245820, 9004424199, 8864682956, 8724010218, 8582393779, 8439855364, 8296365804, 8151859698,
  8006377574, 7859892939, 7712368656, 7563830562, 7414218473, 7263567788, 7111804085, 6958948538, 6804972326, 6649854596,
  6493579405, 6336122446, 6177458206, 6017567749, 5856427400, 5694012617, 5530299628, 5365256073, 5198877863, 5031109611,
  4861919426, 4691273683, 4519136578, 4345469837, 4170233596, 3993384207, 3814876142, 3634659950, 3452694058, 3268906462,
  3083235206, 2895613082, 2705966364, 2514214126, 2320267667, 2124028100, 1925389474, 1724220218, 1520378769, 1313702257,
  1104000074, 891048267, 674573026, 454238991, 229618534, 0]

private def c172_out : List Nat :=
[0, 171327011, 342062912, 512207726, 681761478, 850724190, 1019095884, 1186876583, 1354066308, 1520665080,
  1686672919, 1852089844, 2016915874, 2181151026, 2344795318, 2507848765, 2670311381, 2832183181, 2993464177, 3154154380,
  3314253800, 3473762446, 3632680325, 3791007443, 3948743804, 4105889411, 4262444264, 4418408362, 4573781702, 4728564279,
  4882756086, 5036357114, 5189367351, 5341786784, 5493615396, 5644853168, 5795500079, 5945556104, 6095021216, 6243895385,
  6392178577, 6539870756, 6686971881, 6833481908, 6979400790, 7124728475, 7269464908, 7413610029, 7557163774, 7700126074,
  7842496855, 7984276039, 8125463541, 8266059272, 8406063136, 8545475032, 8684294852, 8822522481, 8960157797, 9097200670,
  9233650963, 9369508528, 9504773210, 9639444862, 9773523345, 9907008530, 10039900295, 10172198529, 10303903132, 10435014012,
  10565531084, 10695454271, 10824783503, 10953518718, 11081659860, 11209206881, 11336159738, 11462518397, 11588282828, 11713453010,
  11838028926, 11962010566, 12085397925, 12208191004, 12330389811, 12451994358, 12573004662, 12693420747, 12813242640, 12932470374,
  13051103988, 13169143525, 13286589033, 13403440565, 13519698176, 13635361927, 13750431883, 13864908111, 13978790684, 14092079676,
  14204775167, 14316877238, 14428385976, 14539301468, 14649623806, 14759353084, 14868489399, 14977032851, 15084983543, 15192341578,
  15299107063, 15405280109, 15510860827, 15615849329, 15720245730, 15824050145, 15927262691, 16029883488, 16131912655, 16233350313,
  16334196584, 16434451591, 16534115457, 16633188306, 16731670263, 16829561453, 16926862001, 17023572031, 17119691669, 17215221039,
  17310160266, 17404509474, 17498268786, 17591438325, 17684018212, 17776008568, 17867409513, 17958221166, 18048443644, 18138077062,
  18227121533, 18315577170, 18403444083, 18490722380, 18577412167, 18663513551, 18749026641, 18833951543, 18918288360, 19002037192,
  19085198136, 19167771284, 19249756725, 19331154543, 19411964822, 19492187642, 19571823076, 19650871195, 19729332063, 19807205739,
  19884492278, 19961191728, 20037304134, 20112829533, 20187767957, 20262119432, 20335883978, 20409061608, 20481652329, 20553656140,
  20625073037, 20695903007, 20766146031, 20835802081, 20904871122, 20973353109, 21041247991, 21108555707, 21175276187, 21241409352,
  21306955114, 21371913375, 21436284028, 21500066955, 21563262026, 21625869104, 21687888039, 21749318669, 21810160821, 21870414310,
  21930078938, 21989154494, 22047640754, 22105537481, 22162844424, 22219561316, 22275687877, 22331223811, 22386168806, 22440522534,
  22494284649, 22547454789, 22600032574, 22652017604, 22703409460, 22754207704, 22804411877, 22854021499, 22903036068, 22951455058,
  22999277919, 23046504075, 23093132926, 23139163842, 23184596166, 23229429211, 23273662259, 23317294559, 23360325325, 23402753735,
  23444578928, 23485800003, 23526416014, 23566425971, 23605828833, 23644623508, 23682808845, 23720383632, 23757346589, 23793696363,
  23829431517, 23864550521, 23899051740, 23932933408, 23966196892, 23998843542, 24030874690, 24062291650, 24093096075, 24123289768,
  24152873973, 24181849915, 24210218777, 24237981750, 24265140006, 24291694700, 24317646969, 24342997907, 24367748616, 24391900179,
  24415453663, 24438410115, 24460770540, 24482535898, 24503707183, 24524285427, 24544271534, 24563666364, 24582470868, 24600685951,
  24618312528, 24635351635, 24651804094, 24667670679, 24682952176, 24697649409, 24711763126, 24725294057, 24738242913, 24750610386,
  24762397151, 24773603892, 24784231275, 24794279917, 24803750416, 24812643382, 24820959405, 24828699118, 24835863073, 24842451707,
  24848465503, 24853904922, 24858770951, 24863063557, 24866783175, 24869930219, 24872505083, 24874508141, 24875939747, 24876800233,
  24877089912, 24876809041, 24875957890, 24874536708, 24872545724, 24869985144, 24866855153, 24863155877, 24858887458, 24854050015,
  24848643645, 24842668421, 24836124356, 24829011479, 24821329795, 24813079284, 24804259905, 24794871590, 24784914249, 24774387767,
  24763291962, 24751626670, 24739391699, 24726586834, 24713211831, 24699266422, 24684750822, 24669665641, 24654010432, 24637784807,
  24620988261, 24603620261, 24585680333, 24567167885, 24548082292, 24528423453, 24508190679, 24487383248, 24466000405, 24444041364,
  24421505305, 24398391372, 24374698776, 24350426591, 24325573855, 24300139569, 24274122802, 24247522477, 24220337480, 24192566765,
  24164209135, 24135263686, 24105729248, 24075604491, 24044888043, 24013578484, 23981674348, 23949174241, 23916076599, 23882379806,
  23848082194, 23813182042, 23777677704, 23741567346, 23704849076, 23667520942, 23629581129, 23591027663, 23551858202, 23512070653,
  23471662781, 23430632148, 23388976480, 23346693168, 23303779821, 23260233632, 23216051933, 23171231902, 23125770614, 23079665068,
  23032912139, 22985508571, 22937451019, 22888736017, 22839359979, 22789319200, 22738609809, 22687227933, 22635169401, 22582429880,
  22529004866, 22474889675, 22420079425, 22364569033, 22308353190, 22251426355, 22193782730, 22135416310, 22076320706, 22016489205,
  21955914745, 21894589873, 21832506711, 21769656911, 21706031598, 21641621332, 21576415965, 21510404583, 21443575389, 21375915547,
  21307410993, 21238046153, 21167803594, 21096663498, 21024602024, 20952156185, 20879324277, 20806104568, 20732495318, 20658556366,
  20584314958, 20509676673, 20434639707, 20359197973, 20283353895, 20207105614, 20130451249, 20053388901, 19975912262, 19898023783,
  19819721503, 19741003441, 19661867594, 19582307418, 19502316283, 19421901231, 19341069389, 19259800146, 19178086643, 19095945427,
  19013369607, 18930361722, 18846943461, 18763079049, 18678761342, 18593992832, 18508780946, 18423113479, 18336988001, 18250402044,
  18163353130, 18075838739, 17987861426, 17899418641, 17810502631, 17721110740, 17631245556, 17540904390, 17450095163, 17358804492,
  17267013391, 17174729798, 17081950830, 16988767179, 16895004543, 16800743204, 16705980147, 16610712317, 16514936615, 16418649900,
  16321848987, 16224530647, 16126685701, 16028316734, 15929420374, 15829993200, 15730031741, 15629532475, 15528485635, 15426893791,
  15324753257, 15222060303, 15118811118, 15014995376, 14910615631, 14805667916, 14700148170, 14594052281, 14487376070, 14380115288,
  14272265615, 14163815732, 14054768107, 13945118197, 13834861378, 13723992945, 13612508111, 13500489777, 13388006316, 13274876383,
  13161109586, 13046685639, 12931599036, 12815859558, 12699446111, 12582352895, 12464669020, 12346293287, 12227219508, 12107441400,
  11986952518, 11865746299, 11743816058, 11621172084, 11497790207, 11373663296, 11248784027, 11123162946, 10996774364, 10869610481,
  10741681996, 10612961960, 10483499557, 10353247917, 10222178773, 10090283108, 9957551633, 9823974840, 9689563826, 9554287667,
  9418136068, 9281098474, 9143163991, 9004343914, 8864604215, 8723933021, 8582318126, 8439781255, 8296293239, 8151788677,
  8006308097, 7859825006, 7712302267, 7563765717, 7414155172, 7263506031, 7111743872, 6958889869, 6804915201, 6649799014,
  6493525367, 6336069952, 6177407256, 6017518343, 5856379538, 5693966299, 5530254854, 5365212843, 5198836177, 5031069468,
  4861880827, 4691236628, 4519101067, 4345435870, 4170201173, 3993353328, 3814846807, 3634632159, 3452667811, 3268881759,
  3083212047, 2895591467, 2705946293, 2514195599, 2320250684, 2124012661, 1925375579, 1724207867, 1520367962, 1313692994,
  1103992355, 891042091, 674568394, 454235903, 229616990, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 575 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 445 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99887796 100662120 1000000 tailC_130_1024 445 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 298857131803 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    298857131803 * 774324 ^ 100 ≤ 3 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 575, (runPrimalTours 575 130 1024 100 (gsInitList180 575)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 575) (b := 130) (epsP := 1024) (s_sub_b := 445) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99887796) (bp := 100662120) (p := 774324) (q := 1000000)
    (D := 1000000000) (A := 298857131803) (B := 3) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 575 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 406) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 575 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 405) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 575 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 404) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 575 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 403) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 575 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 403) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 575 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 575 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 575 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 575 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 575 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 575 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 575 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 575 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 171326894 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 575 W14_D_FIN W14_EPS_172 (runCone 575 w14OuterCone c172_out) = 171326894 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 171326894 D24 (1649990 * 1649990) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 575 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 575 575 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 575 575 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 575, (gsSchedUQ24_180 575 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 575 w14OuterStages = (runPrimalTours 575 172 W14_EPS_172 21 (runPrimalTours 575 171 W14_EPS_172 3 (runPrimalTours 575 170 W14_EPS_172 4 (runPrimalTours 575 169 W14_EPS_172 2 (runPrimalTours 575 130 W14_EPS_PRE 100 (gsInitList180 575)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 575 w14OuterStages = (runPrimalTours 575 172 44000 21 (runPrimalTours 575 171 44000 3 (runPrimalTours 575 170 44000 4 (runPrimalTours 575 169 44000 2 (runPrimalTours 575 130 1024 100 (gsInitList180 575)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 575, (runPrimalTours 575 169 44000 2 (runPrimalTours 575 130 1024 100 (gsInitList180 575))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 575, (runPrimalTours 575 170 44000 4 (runPrimalTours 575 169 44000 2 (runPrimalTours 575 130 1024 100 (gsInitList180 575)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 575, (runPrimalTours 575 171 44000 3 (runPrimalTours 575 170 44000 4 (runPrimalTours 575 169 44000 2 (runPrimalTours 575 130 1024 100 (gsInitList180 575))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 575 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 575) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 575) (le_refl 575)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 575) (le_refl 575)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 171326894 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 575 W14_D_FIN W14_EPS_172
            (runCone 575 w14OuterCone (gsSchedUQ24_180 575 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 575 W14_D_FIN W14_EPS_172 (runCone 575 w14OuterCone c172_out) := hmono_n
      _ = 171326894 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((171326894 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1649990 * 1649990 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
