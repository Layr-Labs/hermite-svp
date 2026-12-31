import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 657` Hermite Multiplier (`gamma = 3382443 / 10000 = 338.244300`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x7 -> 171x2 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `195413156` (`gamma_exact = 338.243440 <= 338.244300`).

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
def W14_GAMMA_NUM : Nat := 3382443
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 7 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 16 W14_EPS_172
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
[0, 1656982528, 3308913280, 4955792256, 6597619456, 8234394880, 9866118528, 11492790400, 13114410496, 14730978816,
  16342495360, 17948960128, 19550373120, 21146734336, 22738043776, 24324301440, 25905507328, 27481661440, 29052763776, 30618814336,
  32179813120, 33735760128, 35286655360, 36832498816, 38373290496, 39909030400, 41439718528, 42965354880, 44485939456, 46001472256,
  47511953280, 49017382528, 50517760000, 52013085696, 53503359616, 54988581760, 56468752128, 57943870720, 59413937536, 60878952576,
  62338915840, 63793827328, 65243687040, 66688494976, 68128251136, 69562955520, 70992608128, 72417208960, 73836758016, 75251255296,
  76660700800, 78065094528, 79464436480, 80858726656, 82247965056, 83632151680, 85011286528, 86385369600, 87754400896, 89118380416,
  90477308160, 91831184128, 93180008320, 94523780736, 95862501376, 97196170240, 98524787328, 99848352640, 101166866176, 102480327936,
  103788737920, 105092096128, 106390402560, 107683657216, 108971860096, 110255011200, 111533110528, 112806158080, 114074153856, 115337097856,
  116594990080, 117847830528, 119095619200, 120338356096, 121576041216, 122808674560, 124036256128, 125258785920, 126476263936, 127688690176,
  128896064640, 130098387328, 131295658240, 132487877376, 133675044736, 134857160320, 136034224128, 137206236160, 138373196416, 139535104896,
  140691961600, 141843766528, 142990519680, 144132221056, 145268870656, 146400468480, 147527014528, 148648508800, 149764951296, 150876342016,
  151982680960, 153083968128, 154180203520, 155271387136, 156357518976, 157438599040, 158514627328, 159585603840, 160651528576, 161712401536,
  162768222720, 163818992128, 164864709760, 165905375616, 166940989696, 167971552000, 168997062528, 170017521280, 171032928256, 172043283456,
  173048586880, 174048838528, 175044038400, 176034186496, 177019282816, 177999327360, 178974320128, 179944261120, 180909150336, 181868987776,
  182823773440, 183773507328, 184718189440, 185657819776, 186592398336, 187521925120, 188446400128, 189365823360, 190280194816, 191189514496,
  192093782400, 192992998528, 193887162880, 194776275456, 195660336256, 196539345280, 197413302528, 198282208000, 199146061696, 200004863616,
  200858613760, 201707312128, 202550958720, 203389553536, 204223096576, 205051587840, 205875027328, 206693415040, 207506750976, 208315035136,
  209118267520, 209916448128, 210709576960, 211497654016, 212280679296, 213058652800, 213831574528, 214599444480, 215362262656, 216120029056,
  216872743680, 217620406528, 218363017600, 219100576896, 219833084416, 220560540160, 221282944128, 222000296320, 222712596736, 223419845376,
  224122042240, 224819187328, 225511280640, 226198322176, 226880311936, 227557249920, 228229136128, 228895970560, 229557753216, 230214484096,
  230866163200, 231512790528, 232154366080, 232790889856, 233422361856, 234048782080, 234670150528, 235286467200, 235897732096, 236503945216,
  237105106560, 237701216128, 238292273920, 238878279936, 239459234176, 240035136640, 240605987328, 241171786240, 241732533376, 242288228736,
  242838872320, 243384464128, 243925004160, 244460492416, 244990928896, 245516313600, 246036646528, 246551927680, 247062157056, 247567334656,
  248067460480, 248562534528, 249052556800, 249537527296, 250017446016, 250492312960, 250962128128, 251426891520, 251886603136, 252341262976,
  252790871040, 253235427328, 253674931840, 254109384576, 254538785536, 254963134720, 255382432128, 255796677760, 256205871616, 256610013696,
  257009104000, 257403142528, 257792129280, 258176064256, 258554947456, 258928778880, 259297558528, 259661286400, 260019962496, 260373586816,
  260722159360, 261065680128, 261404149120, 261737566336, 262065931776, 262389245440, 262707507328, 263020717440, 263328875776, 263631982336,
  263930037120, 264223040128, 264510991360, 264793890816, 265071738496, 265344534400, 265612278528, 265874970880, 266132611456, 266385200256,
  266632737280, 266875222528, 267112656000, 267345037696, 267572367616, 267794645760, 268011872128, 268224046720, 268431169536, 268633240576,
  268830259840, 269022227328, 269209143040, 269391006976, 269567819136, 269739579520, 269906288128, 270067944960, 270224550016, 270376103296,
  270522604800, 270664054528, 270800452480, 270931798656, 271058093056, 271179335680, 271295526528, 271406665600, 271512752896, 271613788416,
  271709772160, 271800704128, 271886584320, 271967412736, 272043189376, 272113914240, 272179587328, 272240208640, 272295778176, 272346295936,
  272391761920, 272432176128, 272467538560, 272497849216, 272523108096, 272543315200, 272558470528, 272568574080, 272573625856, 272573625856,
  272568574080, 272558470528, 272543315200, 272523108096, 272497849216, 272467538560, 272432176128, 272391761920, 272346295936, 272295778176,
  272240208640, 272179587328, 272113914240, 272043189376, 271967412736, 271886584320, 271800704128, 271709772160, 271613788416, 271512752896,
  271406665600, 271295526528, 271179335680, 271058093056, 270931798656, 270800452480, 270664054528, 270522604800, 270376103296, 270224550016,
  270067944960, 269906288128, 269739579520, 269567819136, 269391006976, 269209143040, 269022227328, 268830259840, 268633240576, 268431169536,
  268224046720, 268011872128, 267794645760, 267572367616, 267345037696, 267112656000, 266875222528, 266632737280, 266385200256, 266132611456,
  265874970880, 265612278528, 265344534400, 265071738496, 264793890816, 264510991360, 264223040128, 263930037120, 263631982336, 263328875776,
  263020717440, 262707507328, 262389245440, 262065931776, 261737566336, 261404149120, 261065680128, 260722159360, 260373586816, 260019962496,
  259661286400, 259297558528, 258928778880, 258554947456, 258176064256, 257792129280, 257403142528, 257009104000, 256610013696, 256205871616,
  255796677760, 255382432128, 254963134720, 254538785536, 254109384576, 253674931840, 253235427328, 252790871040, 252341262976, 251886603136,
  251426891520, 250962128128, 250492312960, 250017446016, 249537527296, 249052556800, 248562534528, 248067460480, 247567334656, 247062157056,
  246551927680, 246036646528, 245516313600, 244990928896, 244460492416, 243925004160, 243384464128, 242838872320, 242288228736, 241732533376,
  241171786240, 240605987328, 240035136640, 239459234176, 238878279936, 238292273920, 237701216128, 237105106560, 236503945216, 235897732096,
  235286467200, 234670150528, 234048782080, 233422361856, 232790889856, 232154366080, 231512790528, 230866163200, 230214484096, 229557753216,
  228895970560, 228229136128, 227557249920, 226880311936, 226198322176, 225511280640, 224819187328, 224122042240, 223419845376, 222712596736,
  222000296320, 221282944128, 220560540160, 219833084416, 219100576896, 218363017600, 217620406528, 216872743680, 216120029056, 215362262656,
  214599444480, 213831574528, 213058652800, 212280679296, 211497654016, 210709576960, 209916448128, 209118267520, 208315035136, 207506750976,
  206693415040, 205875027328, 205051587840, 204223096576, 203389553536, 202550958720, 201707312128, 200858613760, 200004863616, 199146061696,
  198282208000, 197413302528, 196539345280, 195660336256, 194776275456, 193887162880, 192992998528, 192093782400, 191189514496, 190280194816,
  189365823360, 188446400128, 187521925120, 186592398336, 185657819776, 184718189440, 183773507328, 182823773440, 181868987776, 180909150336,
  179944261120, 178974320128, 177999327360, 177019282816, 176034186496, 175044038400, 174048838528, 173048586880, 172043283456, 171032928256,
  170017521280, 168997062528, 167971552000, 166940989696, 165905375616, 164864709760, 163818992128, 162768222720, 161712401536, 160651528576,
  159585603840, 158514627328, 157438599040, 156357518976, 155271387136, 154180203520, 153083968128, 151982680960, 150876342016, 149764951296,
  148648508800, 147527014528, 146400468480, 145268870656, 144132221056, 142990519680, 141843766528, 140691961600, 139535104896, 138373196416,
  137206236160, 136034224128, 134857160320, 133675044736, 132487877376, 131295658240, 130098387328, 128896064640, 127688690176, 126476263936,
  125258785920, 124036256128, 122808674560, 121576041216, 120338356096, 119095619200, 117847830528, 116594990080, 115337097856, 114074153856,
  112806158080, 111533110528, 110255011200, 108971860096, 107683657216, 106390402560, 105092096128, 103788737920, 102480327936, 101166866176,
  99848352640, 98524787328, 97196170240, 95862501376, 94523780736, 93180008320, 91831184128, 90477308160, 89118380416, 87754400896,
  86385369600, 85011286528, 83632151680, 82247965056, 80858726656, 79464436480, 78065094528, 76660700800, 75251255296, 73836758016,
  72417208960, 70992608128, 69562955520, 68128251136, 66688494976, 65243687040, 63793827328, 62338915840, 60878952576, 59413937536,
  57943870720, 56468752128, 54988581760, 53503359616, 52013085696, 50517760000, 49017382528, 47511953280, 46001472256, 44485939456,
  42965354880, 41439718528, 39909030400, 38373290496, 36832498816, 35286655360, 33735760128, 32179813120, 30618814336, 29052763776,
  27481661440, 25905507328, 24324301440, 22738043776, 21146734336, 19550373120, 17948960128, 16342495360, 14730978816, 13114410496,
  11492790400, 9866118528, 8234394880, 6597619456, 4955792256, 3308913280, 1656982528, 0]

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
[0, 236865868, 473012251, 708439150, 943146567, 1177134504, 1410402962, 1642951942, 1874781446, 2105891475,
  2336282030, 2565953112, 2794904723, 3023136863, 3250649533, 3477442734, 3703516466, 3928870729, 4153505524, 4377420851,
  4600616710, 4823093100, 5044850021, 5265887472, 5486205453, 5705803963, 5924683000, 6142842563, 6360282651, 6577003262,
  6793004395, 7008286048, 7222848218, 7436690904, 7649814103, 7862217812, 8073902030, 8284866753, 8495111979, 8704637705,
  8913443927, 9121530643, 9328897850, 9535545545, 9741473724, 9946682385, 10151171523, 10354941136, 10557991221, 10760321774,
  10961932791, 11162824270, 11362996207, 11562448600, 11761181445, 11959194739, 12156488479, 12353062662, 12548917285, 12744052346,
  12938467842, 13132163771, 13325140130, 13517396917, 13708934131, 13899751769, 14089849830, 14279228313, 14467887216, 14655826538,
  14843046279, 15029546438, 15215327014, 15400388008, 15584729420, 15768351250, 15951253498, 16133436166, 16314899255, 16495642766,
  16675666701, 16854971062, 17033555851, 17211421071, 17388566724, 17564992814, 17740699344, 17915686318, 18089953740, 18263501614,
  18436329944, 18608438735, 18779827993, 18950497722, 19120447928, 19289678617, 19458189795, 19625981468, 19793053643, 19959406326,
  20125039525, 20289953246, 20454147497, 20617622285, 20780377618, 20942413503, 21103729948, 21264326961, 21424204551, 21583362725,
  21741801491, 21899520857, 22056520832, 22212801423, 22368362639, 22523204487, 22677326975, 22830730111, 22983413902, 23135378355,
  23286623477, 23437149275, 23586955755, 23736042922, 23884410782, 24032059340, 24178988601, 24325198568, 24470689244, 24615460632,
  24759512733, 24902845548, 25045459077, 25187353319, 25328528272, 25468983933, 25608720298, 25747737360, 25886035113, 26023613548,
  26160472654, 26296612420, 26432032832, 26566733874, 26700715531, 26833977785, 26966520617, 27098344008, 27229447937, 27359832384,
  27489497327, 27618442744, 27746668613, 27874174912, 28000961618, 28127028709, 28252376162, 28377003956, 28500912068, 28624100477,
  28746569161, 28868318100, 28989347274, 29109656664, 29229246251, 29348116018, 29466265947, 29583696022, 29700406229, 29816396553,
  29931666981, 30046217502, 30160048104, 30273158779, 30385549518, 30497220314, 30608171161, 30718402055, 30827912992, 30936703972,
  31044774993, 31152126057, 31258757167, 31364668326, 31469859540, 31574330816, 31678082163, 31781113591, 31883425112, 31985016739,
  32085888486, 32186040370, 32285472408, 32384184620, 32482177026, 32579449647, 32676002508, 32771835632, 32866949046, 32961342776,
  33055016851, 33147971300, 33240206154, 33331721444, 33422517203, 33512593465, 33601950264, 33690587635, 33778505615, 33865704240,
  33952183548, 34037943576, 34122984364, 34207305950, 34290908374, 34373791676, 34455955895, 34537401071, 34618127244, 34698134454,
  34777422741, 34855992144, 34933842701, 35010974452, 35087387434, 35163081684, 35238057238, 35312314132, 35385852400, 35458672074,
  35530773186, 35602155766, 35672819843, 35742765443, 35811992590, 35880501307, 35948291614, 36015363529, 36081717067, 36147352240,
  36212269057, 36276467524, 36339947644, 36402709416, 36464752835, 36526077892, 36586684573, 36646572861, 36705742733, 36764194161,
  36821927113, 36878941549, 36935237425, 36990814689, 37045673284, 37099813145, 37153234200, 37205936369, 37257919564, 37309183687,
  37359728632, 37409554284, 37458660516, 37507047191, 37554714159, 37601661260, 37647888319, 37693395147, 37738181540, 37782247278,
  37825592123, 37868215854, 37910118269, 37951299184, 37991758431, 38031495856, 38070511324, 38108804718, 38146375933, 38183224878,
  38219351477, 38254755667, 38289437401, 38323396643, 38356633370, 38389147573, 38420939254, 38452008427, 38482355116, 38511979358,
  38540881199, 38569060696, 38596517916, 38623252934, 38649265835, 38674556713, 38699125670, 38722972816, 38746098269, 38768502153,
  38790184600, 38811145748, 38831385742, 38850904732, 38869702875, 38887780331, 38905137266, 38921773850, 38937690257, 38952886666,
  38967363257, 38981120221, 38994157759, 39006476075, 39018075374, 39028955861, 39039117742, 39048561223, 39057286510, 39065293809,
  39072583329, 39079155277, 39085009860, 39090147282, 39094567743, 39098271441, 39101258570, 39103529322, 39105083884, 39105922440,
  39106045167, 39105452239, 39104143824, 39102120083, 39099381174, 39095927246, 39091758445, 39086874910, 39081276772, 39074964154,
  39067937169, 39060195922, 39051740507, 39042571010, 39032687505, 39022090055, 39010778711, 38998753513, 38986014489, 38972561653,
  38958395006, 38943514536, 38927920217, 38911612007, 38894589847, 38876853664, 38858403366, 38839238844, 38819359971, 38798766601,
  38777458569, 38755435688, 38732697751, 38709244529, 38685075770, 38660191199, 38634590516, 38608273395, 38581239485, 38553488405,
  38525019747, 38495833074, 38465927917, 38435303777, 38403960119, 38371896374, 38339111936, 38305606160, 38271378362, 38236427814,
  38200753746, 38164355340, 38127231732, 38089382004, 38050805185, 38011500247, 37971466100, 37930701591, 37889205497, 37846976523,
  37804013294, 37760314350, 37715878141, 37670703015, 37624787211, 37578128848, 37530725908, 37482576223, 37433677448, 37384027028,
  37333627087, 37282479792, 37230587191, 37177951170, 37124573662, 37070456564, 37015602454, 36960012550, 36903688679, 36846632630,
  36788846155, 36730330969, 36671088749, 36611121135, 36550429730, 36489016054, 36426881635, 36364027963, 36300456490, 36236168631,
  36171165763, 36105449177, 36039020173, 35971880015, 35904029926, 35835471092, 35766204610, 35696231588, 35625553095, 35554170161,
  35482083777, 35409294892, 35335804418, 35261613225, 35186722089, 35111131800, 35034843107, 34957856717, 34880173296, 34801793467,
  34722718488, 34642950132, 34562488763, 34481334818, 34399488572, 34316950258, 34233720181, 34149798482, 34065185256, 33979881283,
  33893886559, 33807201032, 33719824603, 33631757122, 33542998392, 33453548166, 33363406276, 33272572372, 33181046051, 33088826856,
  32995914415, 32902308163, 32808007477, 32713011822, 32617320461, 32520933040, 32423848847, 32326066959, 32227586391, 32128406093,
  32028524951, 31927941944, 31826655823, 31724665268, 31621968888, 31518565219, 31414452896, 31309630303, 31204095744, 31097847444,
  30990883807, 30883203026, 30774802806, 30665681180, 30555835992, 30445264819, 30333965455, 30221935247, 30109171836, 29995672309,
  29881433938, 29766453794, 29650728812, 29534255826, 29417031510, 29299052365, 29180314776, 29060814973, 28940549026, 28819512853,
  28697702156, 28575112638, 28451739609, 28327578171, 28202623205, 28076869357, 27950311020, 27822942325, 27694757112, 27565748919,
  27435910955, 27305236162, 27173716984, 27041345447, 26908113122, 26774011081, 26639029843, 26503159321, 26366388745, 26228706618,
  26090100522, 25950557051, 25810061654, 25668598434, 25526149905, 25382696626, 25238216753, 25092685375, 24946072796, 24798984568,
  24651428615, 24503391556, 24354854408, 24205825112, 24056300787, 23906372129, 23755864838, 23604859199, 23453352200, 23301340789,
  23148821871, 22995792307, 22842248916, 22688188471, 22533601797, 22378491482, 22222854158, 22066686407, 21909984762, 21752745704,
  21594959470, 21436628633, 21277749512, 21118318381, 20958331432, 20797778343, 20636661673, 20474977458, 20312721642, 20149890117,
  19986478708, 19822483171, 19657899191, 19492715453, 19326934430, 19160551584, 18993562296, 18825961867, 18657745514, 18488996144,
  18319782136, 18149922150, 17979425799, 17808272804, 17636457665, 17463990169, 17290849228, 17117029048, 16942618746, 16767517130,
  16591718019, 16415215137, 16238002047, 16060072193, 15881418897, 15702052457, 15521948711, 15341100537, 15159500618, 14977159510,
  14794051533, 14610168896, 14425522308, 14240084831, 14053905658, 13866937930, 13679153391, 13490543036, 13301097588, 13110807549,
  12919684030, 12727696120, 12534833538, 12341085742, 12146441853, 11950913181, 11754465713, 11557087593, 11358766632, 11159524572,
  10959332262, 10758124320, 10555941295, 10352756713, 10148533460, 9943297395, 9736988358, 9529641774, 9321183246, 9111633976,
  8900965172, 8689156011, 8476190584, 8262044617, 8046692632, 7830115733, 7612290285, 7393191788, 7172796518, 6951072164,
  6728014690, 6503568765, 6277702560, 6050382517, 5821572902, 5591235520, 5359330591, 5125814561, 4890642003, 4653763580,
  4415137844, 4174692933, 3932367047, 3688093158, 3441797745, 3193400118, 2942811851, 2689934383, 2434662154, 2176864069,
  1916399164, 1653105335, 1386792997, 1117239630, 844173573, 567263047, 286087586, 0]

private def eVec130 : List Nat :=
[0, 6497230, 12981215, 19451828, 25908941, 32352429, 38782166, 45198027, 51599888, 57987625,
  64361114, 70720233, 77064859, 83394872, 89710150, 96010574, 102296022, 108566377, 114821519, 121061331,
  127285695, 133494494, 139687613, 145864936, 152026347, 158171733, 164300980, 170413974, 176510604, 182590756,
  188654321, 194701186, 200731243, 206744382, 212740493, 218719469, 224681202, 230625586, 236552513, 242461878,
  248353577, 254227504, 260083556, 265921630, 271741623, 277543433, 283326959, 289092100, 294838757, 300566830,
  306276220, 311966830, 317638562, 323291318, 328925004, 334539524, 340134782, 345710685, 351267139, 356804052,
  362321331, 367818884, 373296621, 378754452, 384192286, 389610036, 395007613, 400384929, 405741897, 411078432,
  416394447, 421689858, 426964581, 432218531, 437451626, 442663785, 447854924, 453024963, 458173823, 463301423,
  468407685, 473492530, 478555881, 483597661, 488617794, 493616204, 498592816, 503547557, 508480353, 513391130,
  518279817, 523146342, 527990635, 532812625, 537612243, 542389420, 547144088, 551876180, 556585628, 561272367,
  565936332, 570577456, 575195678, 579790932, 584363157, 588912290, 593438269, 597941035, 602420528, 606876687,
  611309454, 615718771, 620104581, 624466827, 628805452, 633120403, 637411623, 641679060, 645922658, 650142367,
  654338134, 658509907, 662657636, 666781270, 670880761, 674956059, 679007117, 683033887, 687036323, 691014377,
  694968006, 698897163, 702801805, 706681888, 710537370, 714368208, 718174361, 721955788, 725712448, 729444302,
  733151311, 736833436, 740490640, 744122886, 747730138, 751312358, 754869514, 758401569, 761908491, 765390246,
  768846802, 772278126, 775684188, 779064958, 782420404, 785750500, 789055215, 792334522, 795588395, 798816806,
  802019730, 805197142, 808349018, 811475333, 814576066, 817651192, 820700692, 823724543, 826722726, 829695221,
  832642008, 835563071, 838458390, 841327950, 844171734, 846989726, 849781912, 852548277, 855288808, 858003492,
  860692317, 863355270, 865992343, 868603523, 871188802, 873748171, 876281621, 878789146, 881270737, 883726389,
  886156097, 888559855, 890937659, 893289505, 895615391, 897915313, 900189271, 902437264, 904659290, 906855350,
  909025444, 911169575, 913287744, 915379954, 917446209, 919486511, 921500866, 923489278, 925451754, 927388300,
  929298922, 931183629, 933042428, 934875328, 936682338, 938463469, 940218730, 941948133, 943651689, 945329411,
  946981310, 948607402, 950207698, 951782215, 953330966, 954853967, 956351235, 957822786, 959268637, 960688805,
  962083309, 963452168, 964795401, 966113028, 967405069, 968671544, 969912476, 971127885, 972317795, 973482227,
  974621206, 975734755, 976822899, 977885662, 978923069, 979935146, 980921919, 981883415, 982819662, 983730686,
  984616515, 985477179, 986312705, 987123124, 987908466, 988668759, 989404036, 990114327, 990799663, 991460077,
  992095601, 992706268, 993292110, 993853162, 994389458, 994901031, 995387917, 995850150, 996287767, 996700803,
  997089294, 997453278, 997792793, 998107877, 998398570, 998664914, 998906949, 999124718, 999318263, 999487629,
  999632860, 999754002, 999851100, 999924200, 999973352, 999998602, 1000000000, 999977595, 999931437, 999861577,
  999768066, 999650957, 999510302, 999346153, 999158566, 998947594, 998713292, 998455716, 998174921, 997870964,
  997543902, 997193793, 996820694, 996424663, 996005761, 995564045, 995099576, 994612414, 994102620, 993570254,
  993015378, 992438055, 991838345, 991216312, 990572019, 989905528, 989216904, 988506211, 987773512, 987018873,
  986242358, 985444033, 984623962, 983782213, 982918851, 982033941, 981127552, 980199749, 979250600, 978280172,
  977288533, 976275751, 975241892, 974187026, 973111222, 972014546, 970897069, 969758859, 968599986, 967420518,
  966220525, 965000077, 963759243, 962498094, 961216698, 959915127, 958593450, 957251738, 955890062, 954508491,
  953107097, 951685951, 950245122, 948784682, 947304703, 945805254, 944286408, 942748235, 941190806, 939614194,
  938018468, 936403701, 934769964, 933117328, 931445865, 929755646, 928046743, 926319227, 924573169, 922808642,
  921025716, 919224463, 917404955, 915567263, 913711458, 911837612, 909945797, 908036083, 906108542, 904163245,
  902200263, 900219668, 898221531, 896205923, 894172914, 892122577, 890054981, 887970198, 885868299, 883749353,
  881613432, 879460607, 877290947, 875104524, 872901407, 870681666, 868445373, 866192596, 863923407, 861637873,
  859336123, 857018279, 854684466, 852334807, 849969423, 847588436, 845191966, 842780131, 840353050, 837910840,
  835453618, 832981499, 830494598, 827993027, 825476901, 822946331, 820401429, 817842304, 815269065, 812681822,
  810080683, 807465753, 804837139, 802194947, 799539281, 796870244, 794187940, 791492470, 788783936, 786062438,
  783328076, 780580948, 777821154, 775048790, 772263954, 769466740, 766657245, 763835563, 761001787, 758156011,
  755298327, 752428826, 749547600, 746654738, 743750330, 740834465, 737907231, 734968716, 732019006, 729058188,
  726086346, 723103566, 720109931, 717105526, 714090433, 711064734, 708028512, 704981846, 701924817, 698857505,
  695779989, 692692348, 689594659, 686487000, 683369447, 680242077, 677104964, 673958185, 670801813, 667635922,
  664460585, 661275875, 658081865, 654878625, 651666226, 648444740, 645214236, 641974782, 638726450, 635469305,
  632203417, 628928852, 625645678, 622353960, 619053765, 615745156, 612428200, 609102961, 605769501, 602427885,
  599078174, 595720432, 592354721, 588981100, 585599632, 582210376, 578813393, 575408742, 571996481, 568576671,
  565149367, 561714629, 558272514, 554823077, 551366376, 547902466, 544431403, 540953241, 537468037, 533975842,
  530476712, 526970700, 523457858, 519938240, 516411897, 512878880, 509339243, 505793034, 502240305, 498681107,
  495115488, 491543498, 487965186, 484380601, 480789791, 477192804, 473589688, 469980489, 466365255, 462750021,
  459134787, 455519553, 451904319, 448289085, 444673851, 441058617, 437443383, 433828149, 430212915, 426597681,
  422982447, 419367213, 415751979, 412136745, 408521511, 404906277, 401291043, 397675809, 394060575, 390445341,
  386830107, 383214873, 379599639, 375984405, 372369171, 368753937, 365138703, 361523469, 357908235, 354293001,
  350677767, 347062533, 343447299, 339832065, 336216831, 332601597, 328986363, 325371129, 321755895, 318140661,
  314525427, 310910193, 307294959, 303679725, 300064491, 296449257, 292834023, 289218789, 285603555, 281988321,
  278373087, 274757853, 271142619, 267527385, 263912151, 260296917, 256681683, 253066449, 249451215, 245835980,
  242220745, 238605510, 234990275, 231375040, 227759805, 224144570, 220529335, 216914100, 213298865, 209683630,
  206068395, 202453160, 198837925, 195222690, 191607455, 187992220, 184376985, 180761750, 177146515, 173531280,
  169916045, 166300810, 162685575, 159070340, 155455105, 151839870, 148224635, 144609400, 140994165, 137378930,
  133763695, 130148460, 126533225, 122917990, 119302755, 115687520, 112072285, 108457050, 104841815, 101226580,
  97611345, 93996110, 90380875, 86765640, 83150405, 79535170, 75919935, 72304700, 68689465, 65074230,
  61458995, 57843760, 54228525, 50613290, 46998055, 43382820, 39767585, 36152350, 32537115, 28921880,
  25306645, 21691410, 18076175, 14460940, 10845705, 7230470, 3615235, 0]

private def u130 : List Nat :=
[0, 236865869, 473012252, 708439151, 943146568, 1177134505, 1410402964, 1642951944, 1874781448, 2105891477,
  2336282032, 2565953114, 2794904726, 3023136866, 3250649536, 3477442737, 3703516469, 3928870732, 4153505528, 4377420855,
  4600616714, 4823093104, 5044850025, 5265887476, 5486205458, 5705803968, 5924683005, 6142842568, 6360282656, 6577003267,
  6793004401, 7008286054, 7222848224, 7436690910, 7649814109, 7862217818, 8073902037, 8284866760, 8495111986, 8704637712,
  8913443934, 9121530650, 9328897858, 9535545553, 9741473732, 9946682393, 10151171531, 10354941144, 10557991229, 10760321783,
  10961932800, 11162824279, 11362996216, 11562448609, 11761181454, 11959194749, 12156488489, 12353062672, 12548917295, 12744052356,
  12938467852, 13132163781, 13325140141, 13517396928, 13708934142, 13899751780, 14089849841, 14279228324, 14467887227, 14655826550,
  14843046291, 15029546450, 15215327026, 15400388020, 15584729432, 15768351262, 15951253511, 16133436179, 16314899268, 16495642779,
  16675666714, 16854971075, 17033555864, 17211421085, 17388566738, 17564992828, 17740699358, 17915686332, 18089953754, 18263501628,
  18436329958, 18608438750, 18779828008, 18950497737, 19120447943, 19289678632, 19458189810, 19625981483, 19793053659, 19959406342,
  20125039541, 20289953262, 20454147513, 20617622301, 20780377634, 20942413519, 21103729965, 21264326978, 21424204568, 21583362742,
  21741801508, 21899520874, 22056520849, 22212801440, 22368362656, 22523204505, 22677326993, 22830730129, 22983413920, 23135378373,
  23286623495, 23437149293, 23586955773, 23736042941, 23884410801, 24032059359, 24178988620, 24325198587, 24470689263, 24615460651,
  24759512752, 24902845567, 25045459096, 25187353339, 25328528292, 25468983953, 25608720318, 25747737380, 25886035133, 26023613568,
  26160472674, 26296612440, 26432032852, 26566733895, 26700715552, 26833977806, 26966520638, 27098344029, 27229447958, 27359832405,
  27489497348, 27618442765, 27746668634, 27874174934, 28000961640, 28127028731, 28252376184, 28377003978, 28500912090, 28624100499,
  28746569183, 28868318122, 28989347296, 29109656686, 29229246273, 29348116041, 29466265970, 29583696045, 29700406252, 29816396576,
  29931667004, 30046217525, 30160048127, 30273158802, 30385549541, 30497220337, 30608171184, 30718402079, 30827913016, 30936703996,
  31044775017, 31152126081, 31258757191, 31364668350, 31469859564, 31574330840, 31678082187, 31781113615, 31883425136, 31985016763,
  32085888510, 32186040394, 32285472433, 32384184645, 32482177051, 32579449672, 32676002533, 32771835657, 32866949071, 32961342801,
  33055016876, 33147971325, 33240206179, 33331721469, 33422517228, 33512593490, 33601950289, 33690587660, 33778505640, 33865704266,
  33952183574, 34037943602, 34122984390, 34207305976, 34290908400, 34373791702, 34455955921, 34537401097, 34618127270, 34698134480,
  34777422767, 34855992170, 34933842727, 35010974478, 35087387460, 35163081710, 35238057264, 35312314158, 35385852426, 35458672100,
  35530773212, 35602155793, 35672819870, 35742765470, 35811992617, 35880501334, 35948291641, 36015363556, 36081717094, 36147352267,
  36212269084, 36276467551, 36339947671, 36402709443, 36464752862, 36526077919, 36586684600, 36646572888, 36705742760, 36764194188,
  36821927140, 36878941576, 36935237452, 36990814716, 37045673311, 37099813172, 37153234227, 37205936396, 37257919591, 37309183714,
  37359728659, 37409554311, 37458660543, 37507047218, 37554714186, 37601661287, 37647888346, 37693395174, 37738181567, 37782247305,
  37825592150, 37868215881, 37910118296, 37951299211, 37991758458, 38031495883, 38070511351, 38108804745, 38146375960, 38183224905,
  38219351504, 38254755694, 38289437428, 38323396670, 38356633397, 38389147600, 38420939281, 38452008454, 38482355143, 38511979385,
  38540881226, 38569060723, 38596517943, 38623252961, 38649265862, 38674556740, 38699125697, 38722972843, 38746098296, 38768502180,
  38790184627, 38811145775, 38831385769, 38850904759, 38869702902, 38887780358, 38905137293, 38921773877, 38937690284, 38952886693,
  38967363284, 38981120248, 38994157786, 39006476102, 39018075401, 39028955888, 39039117769, 39048561250, 39057286537, 39065293836,
  39072583356, 39079155304, 39085009887, 39090147309, 39094567770, 39098271468, 39101258597, 39103529349, 39105083911, 39105922467,
  39106045194, 39105452266, 39104143851, 39102120110, 39099381201, 39095927273, 39091758472, 39086874937, 39081276799, 39074964181,
  39067937196, 39060195949, 39051740534, 39042571036, 39032687531, 39022090081, 39010778737, 38998753539, 38986014515, 38972561679,
  38958395032, 38943514562, 38927920243, 38911612033, 38894589873, 38876853690, 38858403392, 38839238870, 38819359997, 38798766627,
  38777458595, 38755435714, 38732697777, 38709244555, 38685075796, 38660191225, 38634590542, 38608273421, 38581239510, 38553488430,
  38525019772, 38495833099, 38465927942, 38435303802, 38403960144, 38371896399, 38339111961, 38305606185, 38271378387, 38236427839,
  38200753771, 38164355365, 38127231757, 38089382029, 38050805210, 38011500272, 37971466125, 37930701615, 37889205521, 37846976547,
  37804013318, 37760314374, 37715878165, 37670703039, 37624787235, 37578128872, 37530725932, 37482576247, 37433677472, 37384027052,
  37333627111, 37282479816, 37230587215, 37177951194, 37124573685, 37070456587, 37015602477, 36960012573, 36903688702, 36846632653,
  36788846178, 36730330992, 36671088772, 36611121158, 36550429753, 36489016077, 36426881658, 36364027986, 36300456513, 36236168653,
  36171165785, 36105449199, 36039020195, 35971880037, 35904029948, 35835471114, 35766204632, 35696231610, 35625553117, 35554170183,
  35482083799, 35409294914, 35335804440, 35261613246, 35186722110, 35111131821, 35034843128, 34957856738, 34880173317, 34801793488,
  34722718509, 34642950153, 34562488784, 34481334839, 34399488593, 34316950279, 34233720201, 34149798502, 34065185276, 33979881303,
  33893886579, 33807201052, 33719824623, 33631757142, 33542998412, 33453548186, 33363406296, 33272572392, 33181046070, 33088826875,
  32995914434, 32902308182, 32808007496, 32713011841, 32617320480, 32520933059, 32423848866, 32326066978, 32227586410, 32128406112,
  32028524969, 31927941962, 31826655841, 31724665286, 31621968906, 31518565237, 31414452914, 31309630321, 31204095762, 31097847462,
  30990883825, 30883203043, 30774802823, 30665681197, 30555836009, 30445264836, 30333965472, 30221935264, 30109171853, 29995672326,
  29881433955, 29766453811, 29650728828, 29534255842, 29417031526, 29299052381, 29180314792, 29060814989, 28940549042, 28819512869,
  28697702172, 28575112654, 28451739625, 28327578186, 28202623220, 28076869372, 27950311035, 27822942340, 27694757127, 27565748934,
  27435910970, 27305236177, 27173716999, 27041345462, 26908113136, 26774011095, 26639029857, 26503159335, 26366388759, 26228706632,
  26090100536, 25950557065, 25810061668, 25668598448, 25526149918, 25382696639, 25238216766, 25092685388, 24946072809, 24798984581,
  24651428628, 24503391569, 24354854421, 24205825125, 24056300800, 23906372141, 23755864850, 23604859211, 23453352212, 23301340801,
  23148821883, 22995792319, 22842248928, 22688188483, 22533601809, 22378491493, 22222854169, 22066686418, 21909984773, 21752745715,
  21594959481, 21436628644, 21277749523, 21118318392, 20958331443, 20797778353, 20636661683, 20474977468, 20312721652, 20149890127,
  19986478718, 19822483181, 19657899201, 19492715463, 19326934440, 19160551593, 18993562305, 18825961876, 18657745523, 18488996153,
  18319782145, 18149922159, 17979425808, 17808272813, 17636457674, 17463990178, 17290849236, 17117029056, 16942618754, 16767517138,
  16591718027, 16415215145, 16238002055, 16060072201, 15881418905, 15702052465, 15521948718, 15341100544, 15159500625, 14977159517,
  14794051540, 14610168903, 14425522315, 14240084838, 14053905665, 13866937937, 13679153397, 13490543042, 13301097594, 13110807555,
  12919684036, 12727696126, 12534833544, 12341085748, 12146441859, 11950913187, 11754465718, 11557087598, 11358766637, 11159524577,
  10959332267, 10758124325, 10555941300, 10352756718, 10148533465, 9943297400, 9736988363, 9529641778, 9321183250, 9111633980,
  8900965176, 8689156015, 8476190588, 8262044621, 8046692636, 7830115737, 7612290289, 7393191791, 7172796521, 6951072167,
  6728014693, 6503568768, 6277702563, 6050382520, 5821572905, 5591235523, 5359330594, 5125814563, 4890642005, 4653763582,
  4415137846, 4174692935, 3932367049, 3688093160, 3441797747, 3193400120, 2942811853, 2689934384, 2434662155, 2176864070,
  1916399165, 1653105336, 1386792998, 1117239631, 844173574, 567263048, 286087587, 0]

private def c169_out : List Nat :=
[0, 215316525, 429997192, 644041723, 857449839, 1070221263, 1282355718, 1493852927, 1704712614, 1914934504,
  2124518322, 2333463794, 2541770645, 2749438601, 2956467388, 3162856733, 3368606364, 3573716007, 3778185389, 3982014238,
  4185202282, 4387749248, 4589654864, 4790918857, 4991540954, 5191520883, 5390858371, 5589553145, 5787604933, 5985013462,
  6181778461, 6377899657, 6573376779, 6768209556, 6962397717, 7155940992, 7348839111, 7541091805, 7732698806, 7923659846,
  8113974659, 8303642978, 8492664537, 8681039072, 8868766319, 9055846015, 9242277899, 9428061709, 9613197186, 9797684070,
  9981522104, 10164711031, 10347250596, 10529140543, 10710380620, 10890970574, 11070910155, 11250199113, 11428837199, 11606824166,
  11784159768, 11960843760, 12136875899, 12312255943, 12486983650, 12661058782, 12834481100, 13007250368, 13179366350, 13350828813,
  13521637523, 13691792250, 13861292764, 14030138836, 14198330240, 14365866749, 14532748140, 14698974189, 14864544675, 15029459378,
  15193718079, 15357320560, 15520266605, 15682555999, 15844188528, 16005163979, 16165482141, 16325142804, 16484145759, 16642490798,
  16800177714, 16957206301, 17113576355, 17269287673, 17424340052, 17578733290, 17732467186, 17885541541, 18037956156, 18189710833,
  18340805375, 18491239585, 18641013268, 18790126228, 18938578270, 19086369201, 19233498826, 19379966953, 19525773389, 19670917941,
  19815400418, 19959220627, 20102378376, 20244873474, 20386705729, 20527874950, 20668380944, 20808223519, 20947402483, 21085917642,
  21223768804, 21360955775, 21497478360, 21633336364, 21768529591, 21903057844, 22036920925, 22170118635, 22302650773, 22434517138,
  22565717527, 22696251734, 22826119553, 22955320775, 23083855189, 23211722583, 23338922741, 23465455445, 23591320475, 23716517607,
  23841046614, 23964907267, 24088099332, 24210622571, 24332476743, 24453661601, 24574176895, 24694022370, 24813197764, 24931702810,
  25049537236, 25166700761, 25283193097, 25399013949, 25514163035, 25628640089, 25742444859, 25855577107, 25968036608, 26079823147,
  26190936523, 26301376546, 26411143038, 26520235832, 26628654772, 26736399713, 26843470521, 26949867072, 27055589254, 27160636963,
  27265010107, 27368708602, 27471732375, 27574081362, 27675755508, 27776754767, 27877079101, 27976728483, 28075702894, 28174002324,
  28271626770, 28368576238, 28464850742, 28560450303, 28655374949, 28749624716, 28843199646, 28936099789, 29028325201, 29119875945,
  29210752090, 29300953712, 29390480892, 29479333717, 29567512282, 29655016685, 29741847031, 29828003430, 29913485995, 29998294850,
  30082430118, 30165891928, 30248680414, 30330795714, 30412237970, 30493007327, 30573103935, 30652527948, 30731279523, 30809358819,
  30886766000, 30963501232, 31039564684, 31114956529, 31189676940, 31263726094, 31337104169, 31409811347, 31481847810, 31553213742,
  31623909329, 31693934758, 31763290217, 31831975896, 31899991985, 31967338675, 32034016158, 32100024626, 32165364270, 32230035283,
  32294037856, 32357372181, 32420038449, 32482036855, 32543367596, 32604030869, 32664026870, 32723355793, 32782017829, 32840013169,
  32897341999, 32954004504, 33010000869, 33065331276, 33119995904, 33173994928, 33227328520, 33279996847, 33332000073, 33383338359,
  33434011860, 33484020727, 33533365106, 33582045139, 33630060962, 33677412706, 33724100498, 33770124457, 33815484699, 33860181334,
  33904214465, 33947584188, 33990290593, 34032333762, 34073713769, 34114430682, 34154484559, 34193875450, 34232603397, 34270668432,
  34308070580, 34344809854, 34380886259, 34416299789, 34451050429, 34485138152, 34518562920, 34551324684, 34583423382, 34614858940,
  34645631271, 34675740276, 34705185841, 34733967838, 34762086126, 34789540548, 34816330931, 34842457087, 34867918810, 34892715878,
  34916848051, 34940315070, 34963116656, 34985252512, 35006722320, 35027525740, 35047662410, 35067131945, 35085933936, 35104067947,
  35121533517, 35138330157, 35154457349, 35169914545, 35184701165, 35198816596, 35212260190, 35225031262, 35237129087, 35248552899,
  35259301887, 35269375195, 35278771914, 35287491082, 35295531679, 35302892622, 35309572757, 35315570854, 35320885599, 35325515582,
  35329459283, 35332715049, 35335284647, 35337170185, 35338373921, 35338897541, 35338742711, 35337911050, 35336404182, 35334223711,
  35331371220, 35327848271, 35323656380, 35318797068, 35313271836, 35307082164, 35300229511, 35292715290, 35284540865, 35275707634,
  35266217030, 35256070353, 35245268858, 35233813888, 35221706738, 35208948711, 35195541230, 35181485497, 35166782667, 35151433900,
  35135440396, 35118803273, 35101523630, 35083602545, 35065041073, 35045840249, 35026001117, 35005524700, 34984411969, 34962663873,
  34940281371, 34917265400, 34893616939, 34869336882, 34844426005, 34818885126, 34792715043, 34765917083, 34738491536, 34710439165,
  34681760710, 34652456888, 34622528395, 34591975904, 34560800064, 34529001502, 34496580786, 34463538498, 34429875194, 34395591408,
  34360687651, 34325164408, 34289022105, 34252261181, 34214882049, 34176885098, 34138270693, 34099039135, 34059190738, 34018725792,
  33977644560, 33935947279, 33893634161, 33850705391, 33807161127, 33763001460, 33718226494, 33672836307, 33626830947, 33580210435,
  33532974765, 33485124419, 33436660282, 33387582161, 33337889920, 33287583305, 33236662030, 33185125869, 33132974472, 33080207458,
  33026824974, 32972826568, 32918211755, 32862980014, 32807130789, 32750663490, 32693577490, 32635872227, 32577546998, 32518601064,
  32459033646, 32398844031, 32338031360, 32276594732, 32214533315, 32151846122, 32088532463, 32024591374, 31960021732, 31894822365,
  31828992053, 31762529528, 31695433594, 31627702881, 31559335964, 31490331365, 31420687551, 31350403063, 31279476252, 31207905406,
  31135688751, 31062824654, 30989311318, 30915146569, 30840328486, 30764855004, 30688723848, 30611932912, 30534479744, 30456362117,
  30377577378, 30298123013, 30217996353, 30137194621, 30055714964, 29973554400, 29890709814, 29807177998, 29722955623, 29638039233,
  29552425254, 29466109940, 29379089544, 29291360013, 29202917129, 29113756500, 29023873549, 28933263499, 28841921365, 28749841934,
  28657019753, 28563449111, 28469124083, 28374038353, 28278185277, 28181557852, 28084148679, 27985949926, 27886953282, 27787149898,
  27686530353, 27585084502, 27482801423, 27379669294, 27275675236, 27170805120, 27065043282, 26958372165, 26850771785, 26742218067,
  26633274808, 26524001847, 26414426430, 26304454136, 26194083161, 26083307418, 25972129331, 25860547041, 25748558667, 25636162310,
  25523351662, 25410129174, 25296492885, 25182440814, 25067970959, 24953076774, 24837751630, 24722002569, 24605836718, 24489233466,
  24372185954, 24254710729, 24136800900, 24018459006, 23899706736, 23780508315, 23660856599, 23540754080, 23420208185, 23299206709,
  23177747222, 23055827256, 22933444333, 22810595933, 22687284611, 22563507817, 22439257798, 22314531898, 22189332705, 22063657530,
  21937514294, 21810889614, 21683764504, 21556146902, 21428033925, 21299516266, 21170419621, 21040824273, 20910727207, 20780125368,
  20649015657, 20517394933, 20385260011, 20252607662, 20119428707, 19985725731, 19851495362, 19716734179, 19581438712, 19445605437,
  19309224588, 19172298735, 19034824192, 18896797230, 18758214036, 18619064285, 18479350532, 18339068808, 18198215053, 18056785155,
  17914774935, 17772180144, 17628996462, 17485212570, 17340830936, 17195847017, 17050256189, 16904053747, 16757234904, 16609882561,
  16462065091, 16313601150, 16164500344, 16014742388, 15864321776, 15713248290, 15561500834, 15409073609, 15256055725, 15102345983,
  14947938195, 14792826078, 14637003187, 14480462959, 14323198709, 14165220726, 14006504840, 13847043920, 13686830642, 13525875552,
  13364152961, 13201655069, 13038392575, 12874338530, 12709542118, 12543956469, 12377553316, 12210323642, 12042258158, 11873347356,
  11703602333, 11532992165, 11361506557, 11189134954, 11015866462, 10841712376, 10666638668, 10490633465, 10313684561, 10135813681,
  9956991656, 9777153085, 9596338496, 9414521396, 9231664648, 9047794089, 8862849535, 8676866385, 8489770217, 8301582205,
  8112273528, 7921823333, 7730215677, 7537426253, 7343429548, 7148206626, 6951733812, 6753986564, 6554941110, 6354565090,
  6152854415, 5949753698, 5745231048, 5539252841, 5331783271, 5122784066, 4912215360, 4700033506, 4486192976, 4270644319,
  4053345962, 3834225901, 3613222180, 3390267591, 3165288408, 2938203705, 2708924781, 2477352749, 2243381659, 2006879938,
  1767706024, 1525697047, 1280662399, 1032378127, 780570421, 524903921, 264950999, 0]

private def c170_out : List Nat :=
[0, 198892062, 397182248, 594870510, 791956802, 988441077, 1184323291, 1379603398, 1574281353, 1768357113,
  1961830633, 2154701871, 2346970785, 2538637333, 2729701474, 2920163168, 3110022375, 3299279056, 3487933173, 3675984689,
  3863433567, 4050279771, 4236523266, 4422164018, 4607201993, 4791637159, 4975469484, 5158698938, 5341325490, 5523349112,
  5704769775, 5885587452, 6065802117, 6245413744, 6424422309, 6602827788, 6780630158, 6957829398, 7134425487, 7310418406,
  7485808135, 7660594656, 7834777953, 8008358009, 8181334809, 8353708339, 8525478585, 8696645535, 8867209178, 9037169503,
  9206526500, 9375280160, 9543430475, 9710977439, 9877921045, 10044261287, 10209998161, 10375131664, 10539661792, 10703588543,
  10866911916, 11029631910, 11191748525, 11353261762, 11514171623, 11674478110, 11834181227, 11993280977, 12151777364, 12309670394,
  12466960072, 12623646404, 12779729398, 12935209060, 13090085399, 13244358423, 13398028140, 13551094560, 13703557693, 13855417548,
  14006674136, 14157327467, 14307377552, 14456824401, 14605668026, 14753908438, 14901545649, 15048579670, 15195010512, 15340838186,
  15486062704, 15630684077, 15774702316, 15918117431, 16060929433, 16203138332, 16344744138, 16485746860, 16626146507, 16765943088,
  16905136609, 17043727079, 17181714503, 17319098887, 17455880236, 17592058553, 17727633841, 17862606102, 17996975337, 18130741546,
  18263904726, 18396464875, 18528421988, 18659776059, 18790527081, 18920675044, 19050219938, 19179161749, 19307500464, 19435236065,
  19562368533, 19688897848, 19814823986, 19940146921, 20064866625, 20188983067, 20312496213, 20435406026, 20557712466, 20679415490,
  20800515052, 20921011102, 21040903587, 21160192449, 21278877627, 21396959055, 21514436663, 21631310377, 21747580118, 21863245802,
  21978307339, 22092764634, 22206617586, 22319866088, 22432510027, 22544549282, 22655983726, 22766813223, 22877037631, 22986656797,
  23095670559, 23204078765, 23311881272, 23419077948, 23525668673, 23631653336, 23737031835, 23841804075, 23945969970, 24049529441,
  24152482418, 24254828838, 24356568646, 24457701794, 24558228241, 24658147954, 24757460905, 24856167075, 24954266450, 25051759022,
  25148644791, 25244923762, 25340595946, 25435661360, 25530120026, 25623971973, 25717217236, 25809855855, 25901887874, 25993313343,
  26084132317, 26174344856, 26263951023, 26352950886, 26441344518, 26529131995, 26616313397, 26702888808, 26788858316, 26874222013,
  26958979994, 27043132356, 27126679202, 27209620636, 27291956766, 27373687702, 27454813556, 27535334446, 27615250490, 27694561808,
  27773268522, 27851370756, 27928868636, 28005762290, 28082051847, 28157737438, 28232819195, 28307297251, 28381171741, 28454442799,
  28527110562, 28599175166, 28670636748, 28741495446, 28811751397, 28881404740, 28950455611, 29018904149, 29086750490, 29153994771,
  29220637129, 29286677698, 29352116614, 29416954009, 29481190017, 29544824768, 29607858392, 29670291017, 29732122769, 29793353772,
  29853984149, 29914014024, 29973443522, 30032272768, 30090501882, 30148130981, 30205160179, 30261589587, 30317419312, 30372649456,
  30427280121, 30481311405, 30534743400, 30587576195, 30639809873, 30691444513, 30742480187, 30792916963, 30842754904, 30891994067,
  30940634503, 30988676257, 31036119367, 31082963866, 31129209780, 31174857128, 31219905925, 31264356177, 31308207884, 31351461038,
  31394115622, 31436171612, 31477628974, 31518487668, 31558747642, 31598408837, 31637471184, 31675934603, 31713799006, 31751064294,
  31787730356, 31823797073, 31859264314, 31894131935, 31928399782, 31962067687, 31995135470, 32027602939, 32059469887, 32090736095,
  32121401328, 32151465337, 32180927859, 32209788614, 32238047307, 32265703626, 32292757241, 32319207806, 32345054956, 32370298306,
  32394937453, 32418971972, 32442401420, 32465225329, 32487443211, 32509054553, 32530058818, 32550455443, 32570243838, 32589423385,
  32607993438, 32625953320, 32643302322, 32660039702, 32676164683, 32691676450, 32706574150, 32720856887, 32734523721, 32747573665,
  32760005683, 32771818684, 32783011519, 32793582976, 32803531774, 32812856556, 32821555880, 32829628210, 32837071901, 32843885176,
  32850069463, 32855626169, 32860557047, 32864864000, 32868548362, 32871611451, 32874054541, 32875878911, 32877085824, 32877676523,
  32877652233, 32877014134, 32875763415, 32873901245, 32871428775, 32868347137, 32864657419, 32860360663, 32855457946, 32849950380,
  32843838951, 32837124597, 32829808349, 32821891191, 32813374117, 32804258241, 32794544461, 32784233628, 32773326602, 32761824282,
  32749727490, 32737037029, 32723753682, 32709878213, 32695411368, 32680353902, 32664706551, 32648470001, 32631644919, 32614231983,
  32596231851, 32577645224, 32558472719, 32538714840, 32518372132, 32497445122, 32475934867, 32453841391, 32431165192, 32407906746,
  32384066509, 32359644916, 32334642380, 32309059294, 32282896030, 32256152902, 32228830239, 32200928348, 32172447514, 32143387999,
  32113750043, 32083533829, 32052739552, 32021367384, 31989417476, 31956889954, 31923784883, 31890102342, 31855842388, 31821005052,
  31785590342, 31749598240, 31713028704, 31675881667, 31638156995, 31599854569, 31560974246, 31521515854, 31481479197, 31440864050,
  31399670678, 31357899746, 31315550848, 31272623639, 31229117654, 31185032400, 31140367444, 31095122232, 31049296178, 31002889224,
  30955900718, 30908329975, 30860176276, 30811438869, 30762116969, 30712209754, 30661716470, 30610636223, 30558968083, 30506711083,
  30453864323, 30400426757, 30346397301, 30291774938, 30236558500, 30180747114, 30124339638, 30067334769, 30009731160, 29951527416,
  29892722094, 29833313826, 29773301070, 29712682232, 29651455665, 29589619669, 29527172619, 29464112700, 29400438037, 29336146696,
  29271236881, 29205706634, 29139553626, 29072775779, 29005370871, 28937336475, 28868670331, 28799369836, 28729432614, 28658855862,
  28587636920, 28515772973, 28443261100, 28370098304, 28296281463, 28221807322, 28146672535, 28070873635, 27994407033, 27917269019,
  27839455716, 27760963246, 27681787427, 27601923914, 27521368191, 27440115556, 27358161111, 27275499753, 27192126150, 27108034735,
  27023219683, 26937674958, 26851394136, 26764370467, 26676596845, 26588065772, 26498769318, 26408699079, 26317846117, 26226200924,
  26133753275, 26040492170, 25946405719, 25851480978, 25755703762, 25659058361, 25561527182, 25463090222, 25363723408, 25263968793,
  25163824637, 25063350779, 24962574465, 24861401273, 24759829401, 24657852761, 24555473777, 24452690590, 24349501319, 24245904065,
  24141892519, 24037469133, 23932631947, 23827378978, 23721708225, 23615613143, 23509087102, 23402137144, 23294770396, 23186966247,
  23078717838, 22970041716, 22860930990, 22751388198, 22641435031, 22531035713, 22420183100, 22308879684, 22197132892, 22084930519,
  21972270135, 21859149272, 21745565452, 21631516155, 21517003935, 21402026244, 21286575328, 21170648531, 21054248441, 20937372369,
  20820028236, 20702202659, 20583876652, 20465058153, 20345744279, 20226025722, 20105728179, 19984931934, 19863633971, 19741831235,
  19619520627, 19496699006, 19373363187, 19249509941, 19125130089, 19000226216, 18874794950, 18748832870, 18622336505, 18495302333,
  18367720587, 18239593836, 18110918396, 17981690536, 17851906445, 17721555796, 17590641145, 17459158524, 17327103872, 17194473077,
  17061261960, 16927466272, 16793081693, 16658096904, 16522514373, 16386329557, 16249537832, 16112134493, 15974114753, 15835561513,
  15696543146, 15556878307, 15416576604, 15275617751, 15133996242, 14991721858, 14848773505, 14705145383, 14560926602, 14416015963,
  14270407278, 14124094264, 13977070476, 13829329351, 13680864203, 13531685323, 13381768540, 13231106723, 13079692548, 12927536561,
  12774613073, 12620914284, 12466450892, 12311195950, 12155198641, 11998412095, 11840808045, 11682377474, 11523111093, 11362999394,
  11202053474, 11040242409, 10877555904, 10713983404, 10549514014, 10384159031, 10217884426, 10050678325, 9882528524, 9713456747,
  9543433825, 9372394357, 9200378871, 9027360874, 8853303229, 8678231773, 8502086321, 8324902273, 8146605208, 7967216298,
  7786706724, 7605055631, 7422247078, 7238256757, 7053059155, 6866635336, 6678961625, 6490013479, 6299767128, 6108190211,
  5915278639, 5720977024, 5525253477, 5328074372, 5129403905, 4929203802, 4727434199, 4524051448, 4319010021, 4112260467,
  3903761213, 3693440255, 3481235637, 3267080151, 3050900071, 2832614471, 2612134650, 2389361721, 2164189733, 1936487115,
  1706112304, 1472902430, 1236666885, 997181715, 754173112, 507305715, 256151896, 0]

private def c171_out : List Nat :=
[0, 197614030, 394630219, 591048530, 786868928, 982091376, 1176715840, 1370742284, 1564170674, 1757000975,
  1949233154, 2140867179, 2331903017, 2522340636, 2712180005, 2901421093, 3090063871, 3278108309, 3465554378, 3652402051,
  3838651301, 4024302101, 4209354425, 4393808249, 4577663548, 4760920299, 4943578479, 5125638066, 5307099039, 5487961378,
  5668225064, 5847890078, 6026956402, 6205424019, 6383292913, 6560563069, 6737234472, 6913307109, 7088780967, 7263656034,
  7437932298, 7611609750, 7784688380, 7957168179, 8129049140, 8300331255, 8471014519, 8641098926, 8810584471, 8979471151,
  9147758962, 9315447903, 9482537971, 9649029167, 9814921490, 9980214940, 10144909520, 10309005231, 10472502076, 10635400059,
  10797699184, 10959399455, 11120500878, 11281003459, 11440907205, 11600212123, 11758918221, 11917025508, 12074533992, 12231443683,
  12387754591, 12543466726, 12698580099, 12853094721, 13007010604, 13160327759, 13313046199, 13465165936, 13616686983, 13767609352,
  13917933057, 14067658111, 14216784527, 14365312318, 14513241497, 14660572078, 14807304073, 14953437496, 15098972360, 15243908677,
  15388246459, 15531985719, 15675126469, 15817668720, 15959612482, 16100957767, 16241704584, 16381852942, 16521402850, 16660354316,
  16798707347, 16936461949, 17073618128, 17210175887, 17346135231, 17481496161, 17616258679, 17750422784, 17883988475, 18016955750,
  18149324604, 18281095031, 18412267023, 18542840571, 18672815665, 18802192291, 18930970435, 19059150080, 19186731206, 19313713793,
  19440097816, 19565883250, 19691070065, 19815658230, 19939647711, 20063038470, 20185830467, 20308023659, 20429617998, 20550613434,
  20671009913, 20790807377, 20910005763, 21028605006, 21146605034, 21264005773, 21380807143, 21497009058, 21612611428, 21727614158,
  21842017145, 21955820282, 22069023455, 22181626543, 22293629417, 22405031941, 22515833971, 22626035355, 22735635930, 22844635543,
  22953034049, 23060831316, 23168027222, 23274621654, 23380614507, 23486005684, 23590795097, 23694982664, 23798568312, 23901551975,
  24003933594, 24105713118, 24206890502, 24307465709, 24407438707, 24506809472, 24605577986, 24703744237, 24801308219, 24898269933,
  24994629384, 25090386584, 25185541549, 25280094303, 25374044874, 25467393297, 25560139610, 25652283856, 25743826084, 25834766347,
  25925104702, 26014841210, 26103975936, 26192508949, 26280440323, 26367770135, 26454498465, 26540625397, 26626151018, 26711075418,
  26795398692, 26879120936, 26962242250, 27044762735, 27126682496, 27208001643, 27288720284, 27368838532, 27448356499, 27527274301,
  27605592055, 27683309880, 27760427897, 27836946228, 27912864995, 27988184322, 28062904335, 28137025160, 28210546923, 28283469752,
  28355793774, 28427519117, 28498645910, 28569174280, 28639104356, 28708436266, 28777170138, 28845306098, 28912844273, 28979784788,
  29046127769, 29111873339, 29177021620, 29241572734, 29305526801, 29368883939, 29431644264, 29493807891, 29555374932, 29616345501,
  29676719714, 29736497685, 29795679524, 29854265339, 29912255234, 29969649309, 30026447662, 30082650385, 30138257570, 30193269304,
  30247685671, 30301506749, 30354732612, 30407363327, 30459398959, 30510839565, 30561685199, 30611935907, 30661591731, 30710652707,
  30759118864, 30806990224, 30854266805, 30900948616, 30947035663, 30992527943, 31037425446, 31081728155, 31125436045, 31168549082,
  31211067224, 31252990421, 31294318614, 31335051734, 31375189703, 31414732435, 31453679832, 31492031786, 31529788179, 31566948883,
  31603513760, 31639482658, 31674855415, 31709631856, 31743811793, 31777395026, 31810381342, 31842770514, 31874562301, 31905756447,
  31936352681, 31966350718, 31995750256, 32024550977, 32052752546, 32080354610, 32107356798, 32133758721, 32159559969, 32184760114,
  32209358706, 32233355274, 32256749325, 32279540342, 32301727784, 32323311084, 32344289649, 32364662858, 32384430062, 32403590582,
  32422143707, 32440088693, 32457424761, 32474151096, 32490266843, 32505771106, 32520662946, 32534941377, 32548605364, 32561653817,
  32574085590, 32585899474, 32597094192, 32607668391, 32617620636, 32626949397, 32635653036, 32643729786, 32651181055, 32658008233,
  32664212692, 32669796145, 32674760455, 32679106922, 32682836828, 32685951411, 32688451917, 32690339572, 32691615587, 32692281152,
  32692337414, 32691785528, 32690626630, 32688861839, 32686492255, 32683518933, 32679942884, 32675765153, 32670986821, 32665608843,
  32659632128, 32653057676, 32645886440, 32638119384, 32629757593, 32620801935, 32611253233, 32601112318, 32590380061, 32579057255,
  32567144676, 32554643079, 32541553202, 32527875763, 32513611491, 32498761096, 32483325238, 32467304558, 32450699708, 32433511320,
  32415740070, 32397386551, 32378451242, 32358934665, 32338837322, 32318160243, 32296903432, 32275067363, 32252652490, 32229659245,
  32206088041, 32181939269, 32157213300, 32131910483, 32106031113, 32079575496, 32052543918, 32024936643, 31996753913, 31967995949,
  31938662912, 31908754978, 31878272300, 31847215009, 31815583213, 31783376957, 31750596303, 31717241289, 31683311928, 31648808210,
  31613730100, 31578077538, 31541850440, 31505048655, 31467672049, 31429720461, 31391193705, 31352091567, 31312413808, 31272160674,
  31231332809, 31189929795, 31147951270, 31105396756, 31062265747, 31018557797, 30974272337, 30929408770, 30883967023, 30837946430,
  30791346295, 30744165888, 30696404445, 30648061170, 30599135231, 30549625861, 30499532157, 30448853180, 30397587952, 30345735564,
  30293294961, 30240265049, 30186644803, 30132433046, 30077628896, 30022231201, 29966238652, 29909649895, 29852463528, 29794678102,
  29736292243, 29677304402, 29617712980, 29557516326, 29496712734, 29435300574, 29373278027, 29310643216, 29247394202, 29183529186,
  29119046207, 29053942935, 28988217289, 28921867047, 28854889781, 28787283229, 28719044791, 28650172088, 28580662321, 28510512830,
  28439720802, 28368283319, 28296197388, 28223459889, 28150067573, 28076017098, 28001305004, 27925927707, 27849881505, 27773162529,
  27695766908, 27617690470, 27538928881, 27459477636, 27379332047, 27298487229, 27216938092, 27134679322, 27051705369, 26968010426,
  26883588477, 26798433121, 26712537631, 26625894926, 26538497537, 26450337564, 26361406635, 26271695848, 26181195734, 26089896110,
  25997786025, 25904853639, 25811086067, 25716469190, 25620987369, 25524623096, 25427356465, 25329163524, 25230584514, 25131617703,
  25032261351, 24932575297, 24832586787, 24732201400, 24631417332, 24530228496, 24428637316, 24326641933, 24224240466, 24121431016,
  24018207275, 23914571694, 23810522312, 23706057148, 23601174199, 23495866921, 23390128684, 23283966530, 23177387586, 23070371241,
  22962910636, 22855022318, 22746699396, 22637944409, 22528779046, 22419167532, 22309102723, 22198587111, 22087628123, 21976213554,
  21864340974, 21752007915, 21639211899, 21525950406, 21412225991, 21298036104, 21183372992, 21068233999, 20952621713, 20836533445,
  20719977116, 20602939343, 20485401140, 20367370445, 20248844375, 20129913622, 20010403884, 19890395443, 19769885284, 19648870352,
  19527347548, 19405313731, 19282765716, 19159700274, 19036108226, 18911992157, 18787348695, 18662174419, 18536465858, 18410219490,
  18283425548, 18156086602, 18028198966, 17899758910, 17770762623, 17641199779, 17511072932, 17380378115, 17249111267, 17117268276,
  16984844963, 16851837079, 16718240304, 16584043319, 16449248592, 16313851580, 16177847659, 16041232124, 15904000188, 15766234752,
  15628004189, 15489127154, 15349613255, 15209442206, 15068608501, 14927121921, 14784961372, 14642121054, 14498690077, 14354567242,
  14209746361, 14064221151, 13917985167, 13771031846, 13623354503, 13474963427, 13325834448, 13175960435, 13025334064, 12873965881,
  12721830197, 12568919212, 12415243625, 12260776487, 12105566982, 11949568240, 11792751994, 11635109227, 11476630650, 11317306755,
  11157148639, 10996125378, 10834226677, 10671441981, 10507760396, 10343193217, 10177706416, 10011288120, 9843926123, 9675642150,
  9506407032, 9336155368, 9164927686, 8992697493, 8819427652, 8645144000, 8469786353, 8293390110, 8115880849, 7937279744,
  7757557974, 7576694685, 7394673936, 7211471419, 7027061621, 6841425606, 6654539699, 6466379358, 6276920811, 6086131698,
  5894007930, 5700494119, 5505558376, 5309167075, 5111284412, 4911872113, 4710890314, 4508295367, 4304041744, 4098079994,
  3890368544, 3680835390, 3469418576, 3256050894, 3040658618, 2823160822, 2603468805, 2381483680, 2157099496, 1930184682,
  1700597675, 1468175605, 1232727864, 994030499, 751809700, 505730107, 255364092, 0]

private def c172_m0 : List Nat :=
[0, 195429680, 390267340, 584512967, 778166549, 971228074, 1163697531, 1355574910, 1546860200, 1737553392,
  1927654476, 2117163444, 2306080287, 2494404998, 2682137569, 2869277994, 3055826267, 3241782383, 3427146337, 3611918124,
  3796097742, 3979685187, 4162680457, 4345083551, 4526894468, 4708113207, 4888739769, 5068774156, 5248216369, 5427066410,
  5605324283, 5782989992, 5960063541, 6136544935, 6312434181, 6487731285, 6662436255, 6836549098, 7010069824, 7182998441,
  7355334960, 7527079392, 7698231748, 7868792039, 8038760279, 8208136481, 8376920659, 8545112827, 8712713001, 8879721197,
  9046137430, 9211961718, 9377194078, 9541834528, 9705883087, 9869339774, 10032204608, 10194477609, 10356158798, 10517248196,
  10677745825, 10837651706, 10996965862, 11155688315, 11313819089, 11471358207, 11628305693, 11784661571, 11940425865, 12095598600,
  12250179801, 12404169493, 12557567701, 12710374450, 12862589765, 13014213672, 13165246195, 13315687361, 13465537194, 13614795720,
  13763462963, 13911538949, 14059023702, 14205917246, 14352219605, 14497930804, 14643050865, 14787579811, 14931517665, 15074864448,
  15217620182, 15359784887, 15501358583, 15642341290, 15782733026, 15922533808, 16061743653, 16200362577, 16338390594, 16475827718,
  16612673961, 16748929335, 16884593849, 17019667512, 17154150331, 17288042312, 17421343458, 17554053772, 17686173255, 17817701906,
  17948639721, 18078986695, 18208742821, 18337908090, 18466482491, 18594466009, 18721858628, 18848660329, 18974871090, 19100490887,
  19225519692, 19349957475, 19473804203, 19597059839, 19719724342, 19841797668, 19963279770, 20084170596, 20204470091, 20324178195,
  20443294843, 20561819967, 20679753493, 20797095342, 20913845430, 21030003667, 21145569958, 21260544201, 21374926288, 21488716104,
  21601913527, 21714518428, 21826530668, 21937950101, 22048776571, 22159009931, 22268650042, 22377696775, 22486150008, 22594009629,
  22701275539, 22807947646, 22914025865, 23019510119, 23124400338, 23228696459, 23332398427, 23435506194, 23538019717, 23639938962,
  23741263899, 23841994506, 23942130767, 24041672672, 24140620216, 24238973401, 24336732233, 24433896725, 24530466895, 24626442765,
  24721824363, 24816611722, 24910804882, 25004403885, 25097408780, 25189819618, 25281636456, 25372859354, 25463488377, 25553523593,
  25642965074, 25731812895, 25820067136, 25907727878, 25994795207, 26081269211, 26167149982, 26252437614, 26337132204, 26421233852,
  26504742661, 26587658735, 26669982180, 26751713108, 26832851629, 26913397856, 26993351903, 27072713886, 27151483922, 27229662130,
  27307248631, 27384243545, 27460646994, 27536459101, 27611679990, 27686309785, 27760348610, 27833796591, 27906653852, 27978920519,
  28050596717, 28121682570, 28192178203, 28262083740, 28331399305, 28400125020, 28468261007, 28535807387, 28602764280, 28669131805,
  28734910079, 28800099217, 28864699333, 28928710540, 28992132948, 29054966664, 29117211795, 29178868448, 29239936732, 29300416753,
  29360308615, 29419612418, 29478328258, 29536456228, 29593996417, 29650948909, 29707313789, 29763091135, 29818281022, 29872883520,
  29926898694, 29980326603, 30033167302, 30085420840, 30137087261, 30188166603, 30238658897, 30288564170, 30337882442, 30386613726,
  30434758029, 30482315351, 30529285687, 30575669025, 30621465346, 30666674622, 30711296817, 30755331888, 30798779783, 30841640442,
  30883913795, 30925599763, 30966698258, 31007209182, 31047132428, 31086467878, 31125215404, 31163374867, 31200946118, 31237928995,
  31274323326, 31310128925, 31345345594, 31379973124, 31414011290, 31447459855, 31480318568, 31512587163, 31544265359, 31575352861,
  31605849357, 31635754518, 31665068000, 31693789441, 31721918460, 31749454657, 31776397615, 31802746895, 31828502038, 31853662565,
  31878227973, 31902197737, 31925571307, 31948348107, 31970527537, 31992108968, 32013091743, 32033475174, 32053258544, 32072441102,
  32091022063, 32109000604, 32126375864, 32143146943, 32159312895, 32174872730, 32189825408, 32204169835, 32217904862, 32231029277,
  32243541801, 32255441080, 32266725677, 32277394063, 32287444602, 32296875529, 32305688211, 32313883999, 32321464225, 32328430202,
  32334783585, 32340526177, 32345659222, 32350183946, 32354101532, 32357413171, 32360120036, 32362223282, 32363724046, 32364623423,
  32364922514, 32364622404, 32363724159, 32362228828, 32360137415, 32357450880, 32354170219, 32350296462, 32345830515, 32340773238,
  32335125582, 32328888453, 32322062766, 32314649556, 32306649646, 32298063811, 32288892837, 32279137549, 32268798694, 32257877003,
  32246373187, 32234287939, 32221621933, 32208375854, 32194550368, 32180146093, 32165163627, 32149603579, 32133466541, 32116753146,
  32099463946, 32081599378, 32063159925, 32044146049, 32024558737, 32004397957, 31983664143, 31962357710, 31940479052, 31918028544,
  31895006539, 31871413370, 31847249350, 31822514736, 31797209799, 31771334788, 31744889932, 31717875437, 31690291489, 31662138214,
  31633415754, 31604124229, 31574263735, 31543834346, 31512836075, 31481268951, 31449132980, 31416428142, 31383154396, 31349311675,
  31314899888, 31279918920, 31244368590, 31208248734, 31171559161, 31134299655, 31096469974, 31058069849, 31019099494, 30979559521,
  30939449483, 30898768991, 30857517542, 30815694602, 30773299698, 30730332238, 30686791597, 30642677675, 30597989781, 30552727195,
  30506889162, 30460474896, 30413483577, 30365914350, 30317766425, 30269038877, 30219730744, 30169841028, 30119368797, 30068312975,
  30016672448, 29964446170, 29911632944, 29858231867, 29804241768, 29749661318, 29694489144, 29638723828, 29582363903, 29525407976,
  29467854482, 29409701806, 29350948280, 29291592183, 29231631870, 29171065507, 29109891202, 29048107002, 28985711094, 28922701503,
  28859075888, 28794832155, 28729968070, 28664481195, 28598369256, 28531629644, 28464259969, 28396257424, 28327619340, 28258342896,
  28188425168, 28117863154, 28046653729, 27974793638, 27902279535, 27829107956, 27755275314, 27680777904, 27605611855, 27529773296,
  27453258054, 27376061797, 27298180021, 27219608042, 27140340979, 27060373748, 26979701041, 26898317316, 26816216776, 26733393416,
  26649840847, 26565552357, 26480520883, 26394738973, 26308198749, 26220891863, 26132809440, 26043942041, 25954279516, 25863810953,
  25772524555, 25680407485, 25587445680, 25493623566, 25398923710, 25303326294, 25206807478, 25109904298, 25012615048, 24914937997,
  24816871405, 24718475111, 24619776361, 24520680734, 24421186427, 24321287351, 24220985931, 24120280308, 24019168602, 23917648912,
  23815714931, 23713369110, 23610609488, 23507434084, 23403840896, 23299823378, 23195374901, 23090502507, 22985213323, 22879486738,
  22773315893, 22666717335, 22559684173, 22452218946, 22344343343, 22236021589, 22127246540, 22018020688, 21908351460, 21798226651,
  21687643831, 21576600532, 21465094276, 21353122543, 21240687888, 21127787761, 21014414409, 20900565176, 20786242650, 20671444143,
  20556177574, 20440429562, 20324181119, 20207440185, 20090203875, 19972562883, 19854342905, 19735624224, 19616403825, 19496678653,
  19376445609, 19255701552, 19134443297, 19012667615, 18890365327, 18767539018, 18644185316, 18520300800, 18395882000, 18270925392,
  18145421210, 18019372024, 17892774148, 17765623853, 17637917326, 17509644242, 17380807156, 17251402099, 17121425012, 16990871782,
  16859738229, 16728020105, 16595713090, 16462805865, 16329300898, 16195193646, 16060479485, 15925153710, 15789211534, 15652735858,
  15515795055, 15378207781, 15239983642, 15101102353, 14961558408, 14821361589, 14680490800, 14538940242, 14396799025, 14253965950,
  14110434829, 13966199379, 13821253155, 13675589594, 13529202011, 13382100695, 13234261476, 13085677224, 12936340613, 12786262190,
  12635416266, 12483795041, 12331409214, 12178231837, 12024312092, 11869603110, 11714076624, 11557723617, 11400534801, 11242500666,
  11083632310, 10923898809, 10763289868, 10601794932, 10439403107, 10276125689, 10111928648, 9946800112, 9780727875, 9613733662,
  9445788305, 9276826401, 9106888479, 8935948046, 8763967965, 8590974073, 8416906186, 8241799703, 8065580202, 7888268857,
  7709836847, 7530263319, 7349532330, 7167619573, 6984499535, 6800153280, 6614557133, 6427686552, 6239517765, 6050018412,
  5859184404, 5666960354, 5473314371, 5278212831, 5081619928, 4883497390, 4683805351, 4482500164, 4279536301, 4074864311,
  3868442621, 3660199227, 3450072173, 3237994251, 3023891735, 2807683699, 2589281442, 2368586077, 2145491654, 1919866600,
  1691569353, 1460437044, 1226279063, 988871458, 747940419, 503150586, 254074331, 0]

private def c172_out : List Nat :=
[0, 195419651, 390247309, 584482962, 778126597, 971178204, 1163637771, 1355505288, 1546780745, 1737464132,
  1927555440, 2117054660, 2305961785, 2494276806, 2681999717, 2869130512, 3055669185, 3241615730, 3426970143, 3611732420,
  3795902557, 3979480552, 4162466403, 4344860108, 4526661667, 4707871080, 4888488347, 5068513469, 5247946449, 5426787289,
  5605035993, 5782692564, 5959757007, 6136229328, 6312109533, 6487397628, 6662093622, 6836197522, 7009709337, 7182629077,
  7354956751, 7526692371, 7697835948, 7868387495, 8038347024, 8207714548, 8376490082, 8544673641, 8712265239, 8879264893,
  9045672619, 9211488434, 9376712355, 9541344401, 9705384591, 9868832943, 10031689477, 10193954214, 10355627174, 10516708378,
  10677197848, 10837095606, 10996401674, 11155116075, 11313238833, 11470769971, 11627709512, 11784057481, 11939813903, 12094978802,
  12249552203, 12403534131, 12556924611, 12709723669, 12861931330, 13013547619, 13164572562, 13315006184, 13464848511, 13614099568,
  13762759379, 13910827970, 14058305365, 14205191589, 14351486666, 14497190620, 14642303473, 14786825249, 14930755971, 15074095660,
  15216844338, 15359002025, 15500568741, 15641544506, 15781929338, 15921723255, 16060926273, 16199538408, 16337559675, 16474990087,
  16611829657, 16748078396, 16883736314, 17018803420, 17153279721, 17287165222, 17420459928, 17553163841, 17685276961, 17816799288,
  17947730818, 18078071547, 18207821467, 18336980569, 18465548842, 18593526272, 18720912842, 18847708533, 18973913324, 19099527190,
  19224550105, 19348982037, 19472822953, 19596072817, 19718731588, 19840799222, 19962275671, 20083160884, 20203454806, 20323157376,
  20442268531, 20560788201, 20678716313, 20796052788, 20912797542, 21028950486, 21144511524, 21259480554, 21373857468, 21487642151,
  21600834482, 21713434330, 21825441558, 21936856019, 22047677557, 22157906025, 22267541285, 22376583207, 22485031669, 22592886560,
  22700147781, 22806815239, 22912888849, 23018368534, 23123254225, 23227545859, 23331243380, 23434346740, 23536855897, 23638770815,
  23740091466, 23840817828, 23940949884, 24040487624, 24139431044, 24237780144, 24335534932, 24432695421, 24529261627, 24625233574,
  24720611289, 24815394806, 24909584163, 25003179404, 25096180577, 25188587733, 25280400929, 25371620226, 25462245688, 25552277383,
  25641715383, 25730559763, 25818810602, 25906467983, 25993531990, 26080002712, 26165880241, 26251164670, 26335856098, 26419954624,
  26503460350, 26586373381, 26668693822, 26750421786, 26831557382, 26912100724, 26992051925, 27071411102, 27150178372, 27228353853,
  27305937666, 27382929931, 27459330771, 27535140308, 27610358666, 27684985969, 27759022341, 27832467908, 27905322794, 27977587124,
  28049261024, 28120344618, 28190838031, 28260741387, 28330054809, 28398778419, 28466912340, 28534456692, 28601411596, 28667777169,
  28733553530, 28798740793, 28863339072, 28927348480, 28990769127, 29053601120, 29115844566, 29177499571, 29238566245, 29299044694,
  29358935022, 29418237328, 29476951708, 29535078256, 29592617060, 29649568205, 29705931774, 29761707847, 29816896498, 29871497797,
  29925511809, 29978938593, 30031778203, 30084030689, 30135696094, 30186774457, 30237265809, 30287170176, 30336487578, 30385218028,
  30433361533, 30480918094, 30527887705, 30574270354, 30620066021, 30665274679, 30709896293, 30753930818, 30797378203, 30840238387,
  30882511300, 30924196864, 30965294990, 31005805580, 31045728527, 31085063714, 31123811011, 31161970280, 31199541372, 31236524125,
  31272918366, 31308723910, 31343940559, 31378568102, 31412606315, 31446054962, 31478913791, 31511182536, 31542860916, 31573948636,
  31604445383, 31634350830, 31663664632, 31692386426, 31720515831, 31748052448, 31774995859, 31801345625, 31827101288, 31852262367,
  31876828361, 31900798743, 31924172964, 31946950448, 31969130594, 31990712774, 32011696330, 32032080575, 32051864791, 32071048228,
  32089630099, 32107609582, 32124985817, 32141757902, 32157924892, 32173485797, 32188439576, 32202785136, 32216521328, 32229646939,
  32242160690, 32254061227, 32265347113, 32276016819, 32286068709, 32295501018, 32304315113, 32312512344, 32320094043, 32327061524,
  32333416441, 32339160597, 32344295235, 32348821582, 32352740820, 32356054140, 32358762715, 32360867699, 32362370230, 32363271402,
  32363572317, 32363274059, 32362377694, 32360884271, 32358794793, 32356110221, 32352831550, 32348959810, 32344495907, 32339440701,
  32333795142, 32327560137, 32320736600, 32313325567, 32305327860, 32296744254, 32287575535, 32277822526, 32267485976, 32256566615,
  32245065154, 32232982286, 32220318685, 32207075036, 32193252005, 32178850209, 32163870246, 32148312726, 32132178240, 32115467420,
  32098180819, 32080318874, 32061882068, 32042870862, 32023286243, 32003128179, 31982397104, 31961093432, 31939217558, 31916769856,
  31893750680, 31870160363, 31845999217, 31821267499, 31795965479, 31770093407, 31743651512, 31716639999, 31689059054, 31660908804,
  31632189390, 31602900932, 31573043525, 31542617244, 31511622102, 31480058128, 31447925326, 31415223678, 31381953142, 31348113651,
  31313705114, 31278727416, 31243180376, 31207063829, 31170377585, 31133121427, 31095295113, 31056898374, 31017931425, 30978394876,
  30938288281, 30897611251, 30856363282, 30814543841, 30772152455, 30729188530, 30685651443, 30641541092, 30596856788, 30551597809,
  30505763402, 30459352779, 30412365120, 30364799571, 30316655341, 30267931506, 30218627103, 30168741133, 30118272665, 30067220623,
  30015583893, 29963361428, 29910552032, 29857154801, 29803168564, 29748591993, 29693423715, 29637662310, 29581306312, 29524354328,
  29466804793, 29408656092, 29349906556, 29290554465, 29230598173, 29170035846, 29108865592, 29047085459, 28984693632, 28921688138,
  28858066634, 28793827028, 28728967084, 28663484365, 28597376597, 28530641170, 28463275694, 28395277362, 28326643505, 28257371303,
  28187457830, 28116900086, 28045694945, 27973839152, 27901329360, 27828162106, 27754333802, 27679840744, 27604679060, 27528844879,
  27452334029, 27375142177, 27297264819, 27218697271, 27139434651, 27059471876, 26978803638, 26897424395, 26815328350, 26732509498,
  26648961449, 26564677492, 26479650563, 26393873210, 26307337555, 26220035250, 26131957420, 26043094626, 25953436718, 25862972784,
  25771691026, 25679578609, 25586621468, 25492804030, 25398108862, 25302516145, 25206002039, 25109103569, 25011819029, 24914146688,
  24816084806, 24717693222, 24618999182, 24519908265, 24420418668, 24320524302, 24220227592, 24119526679, 24018419683, 23916904703,
  23814975432, 23712634321, 23609879409, 23506708715, 23403120237, 23299107429, 23194663662, 23089795978, 22984511504, 22878789629,
  22772623494, 22666029646, 22559001194, 22451540677, 22343669785, 22235352741, 22126582402, 22017361260, 21907696742, 21797576643,
  21686998534, 21575959945, 21464458399, 21352491376, 21240061431, 21127166014, 21013797373, 20899952851, 20785635035, 20670841238,
  20555579379, 20439836077, 20323592344, 20206856120, 20089624520, 19971988238, 19853772970, 19735058999, 19615843311, 19496122849,
  19375894515, 19255155168, 19133901624, 19012130652, 18889833075, 18767011476, 18643662484, 18519782678, 18395368588, 18270416690,
  18144917219, 18018872743, 17892279577, 17765133992, 17637432175, 17509163801, 17380331425, 17250931078, 17120958701, 16990410181,
  16859281338, 16727567924, 16595265619, 16462363104, 16328862847, 16194760305, 16060050854, 15924729789, 15788792323, 15652321358,
  15515385265, 15377802701, 15239583272, 15100706694, 14961167460, 14820975351, 14680109273, 14538563426, 14396426920, 14253598555,
  14110072144, 13965841404, 13820899890, 13675241039, 13528858166, 13381761560, 13233927051, 13085347509, 12936015609, 12785941896,
  12635100682, 12483484167, 12331103050, 12177930383, 12024015348, 11869311076, 11713789300, 11557441004, 11400256898, 11242227473,
  11083363827, 10923635036, 10763030805, 10601540579, 10439153464, 10275880756, 10111688425, 9946564599, 9780497073, 9613507570,
  9445566923, 9276609729, 9106676518, 8935740795, 8763765424, 8590776242, 8416713065, 8241611292, 8065396501, 7888089866,
  7709662566, 7530093748, 7349367470, 7167459424, 6984344096, 6800002552, 6614411116, 6427545245, 6239381168, 6049886526,
  5859057229, 5666837889, 5473196616, 5278099786, 5081511593, 4883393765, 4683706437, 4482405961, 4279446808, 4074779528,
  3868362548, 3660123864, 3450001520, 3237928308, 3023830502, 2807627176, 2589229629, 2368538975, 2145449262, 1919828918,
  1691536382, 1460408783, 1226255513, 988852618, 747926289, 503141166, 254069621, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 657 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 527 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106144167 106966990 1000000 tailC_130_1024 527 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 379199399763 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    379199399763 * 822823 ^ 120 ≤ 27 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 27 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 657, (runPrimalTours 657 130 1024 120 (gsInitList180 657)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 657) (b := 130) (epsP := 1024) (s_sub_b := 527) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106144167) (bp := 106966990) (p := 822823) (q := 1000000)
    (D := 1000000000) (A := 379199399763) (B := 27) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 657 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 488) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 657 170 44000 7 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 487) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 657 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 486) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 657 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 485) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 657 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 485) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 657 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 657 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 657 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 657 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 657 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 657 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 657 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 657 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 195413156 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 657 W14_D_FIN W14_EPS_172 (runCone 657 w14OuterCone c172_out) = 195413156 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 195413156 D24 (3382443 * 3382443) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 657 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 657 657 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 657 657 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 657, (gsSchedUQ24_180 657 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 657 w14OuterStages = (runPrimalTours 657 172 W14_EPS_172 16 (runPrimalTours 657 171 W14_EPS_172 2 (runPrimalTours 657 170 W14_EPS_172 7 (runPrimalTours 657 169 W14_EPS_172 3 (runPrimalTours 657 130 W14_EPS_PRE 120 (gsInitList180 657)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 657 w14OuterStages = (runPrimalTours 657 172 44000 16 (runPrimalTours 657 171 44000 2 (runPrimalTours 657 170 44000 7 (runPrimalTours 657 169 44000 3 (runPrimalTours 657 130 1024 120 (gsInitList180 657)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 657, (runPrimalTours 657 169 44000 3 (runPrimalTours 657 130 1024 120 (gsInitList180 657))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 657, (runPrimalTours 657 170 44000 7 (runPrimalTours 657 169 44000 3 (runPrimalTours 657 130 1024 120 (gsInitList180 657)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr
  have h3 : ∀ r ≤ 657, (runPrimalTours 657 171 44000 2 (runPrimalTours 657 170 44000 7 (runPrimalTours 657 169 44000 3 (runPrimalTours 657 130 1024 120 (gsInitList180 657))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 657 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 657) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 657) (le_refl 657)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 657) (le_refl 657)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 195413156 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 657 W14_D_FIN W14_EPS_172
            (runCone 657 w14OuterCone (gsSchedUQ24_180 657 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 657 W14_D_FIN W14_EPS_172 (runCone 657 w14OuterCone c172_out) := hmono_n
      _ = 195413156 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((195413156 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3382443 * 3382443 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
