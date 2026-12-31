import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 652` Hermite Multiplier (`gamma = 3237341 / 10000 = 323.734100`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x9 -> 171x3 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `193941976` (`gamma_exact = 323.733709 <= 323.734100`).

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
def W14_GAMMA_NUM : Nat := 3237341
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1644353088, 3283654400, 4917903936, 6547101696, 8171247680, 9790341888, 11404384320, 13013374976, 14617313856,
  16216200960, 17810036288, 19398819840, 20982551616, 22561231616, 24134859840, 25703436288, 27266960960, 28825433856, 30378854976,
  31927224320, 33470541888, 35008807680, 36542021696, 38070183936, 39593294400, 41111353088, 42624360000, 44132315136, 45635218496,
  47133070080, 48625869888, 50113617920, 51596314176, 53073958656, 54546551360, 56014092288, 57476581440, 58934018816, 60386404416,
  61833738240, 63276020288, 64713250560, 66145429056, 67572555776, 68994630720, 70411653888, 71823625280, 73230544896, 74632412736,
  76029228800, 77420993088, 78807705600, 80189366336, 81565975296, 82937532480, 84304037888, 85665491520, 87021893376, 88373243456,
  89719541760, 91060788288, 92396983040, 93728126016, 95054217216, 96375256640, 97691244288, 99002180160, 100308064256, 101608896576,
  102904677120, 104195405888, 105481082880, 106761708096, 108037281536, 109307803200, 110573273088, 111833691200, 113089057536, 114339372096,
  115584634880, 116824845888, 118060005120, 119290112576, 120515168256, 121735172160, 122950124288, 124160024640, 125364873216, 126564670016,
  127759415040, 128949108288, 130133749760, 131313339456, 132487877376, 133657363520, 134821797888, 135981180480, 137135511296, 138284790336,
  139429017600, 140568193088, 141702316800, 142831388736, 143955408896, 145074377280, 146188293888, 147297158720, 148400971776, 149499733056,
  150593442560, 151682100288, 152765706240, 153844260416, 154917762816, 155986213440, 157049612288, 158107959360, 159161254656, 160209498176,
  161252689920, 162290829888, 163323918080, 164351954496, 165374939136, 166392872000, 167405753088, 168413582400, 169416359936, 170414085696,
  171406759680, 172394381888, 173376952320, 174354470976, 175326937856, 176294352960, 177256716288, 178214027840, 179166287616, 180113495616,
  181055651840, 181992756288, 182924808960, 183851809856, 184773758976, 185690656320, 186602501888, 187509295680, 188411037696, 189307727936,
  190199366400, 191085953088, 191967488000, 192843971136, 193715402496, 194581782080, 195443109888, 196299385920, 197150610176, 197996782656,
  198837903360, 199673972288, 200504989440, 201330954816, 202151868416, 202967730240, 203778540288, 204584298560, 205385005056, 206180659776,
  206971262720, 207756813888, 208537313280, 209312760896, 210083156736, 210848500800, 211608793088, 212364033600, 213114222336, 213859359296,
  214599444480, 215334477888, 216064459520, 216789389376, 217509267456, 218224093760, 218933868288, 219638591040, 220338262016, 221032881216,
  221722448640, 222406964288, 223086428160, 223760840256, 224430200576, 225094509120, 225753765888, 226407970880, 227057124096, 227701225536,
  228340275200, 228974273088, 229603219200, 230227113536, 230845956096, 231459746880, 232068485888, 232672173120, 233270808576, 233864392256,
  234452924160, 235036404288, 235614832640, 236188209216, 236756534016, 237319807040, 237878028288, 238431197760, 238979315456, 239522381376,
  240060395520, 240593357888, 241121268480, 241644127296, 242161934336, 242674689600, 243182393088, 243685044800, 244182644736, 244675192896,
  245162689280, 245645133888, 246122526720, 246594867776, 247062157056, 247524394560, 247981580288, 248433714240, 248880796416, 249322826816,
  249759805440, 250191732288, 250618607360, 251040430656, 251457202176, 251868921920, 252275589888, 252677206080, 253073770496, 253465283136,
  253851744000, 254233153088, 254609510400, 254980815936, 255347069696, 255708271680, 256064421888, 256415520320, 256761566976, 257102561856,
  257438504960, 257769396288, 258095235840, 258416023616, 258731759616, 259042443840, 259348076288, 259648656960, 259944185856, 260234662976,
  260520088320, 260800461888, 261075783680, 261346053696, 261611271936, 261871438400, 262126553088, 262376616000, 262621627136, 262861586496,
  263096494080, 263326349888, 263551153920, 263770906176, 263985606656, 264195255360, 264399852288, 264599397440, 264793890816, 264983332416,
  265167722240, 265347060288, 265521346560, 265690581056, 265854763776, 266013894720, 266167973888, 266317001280, 266460976896, 266599900736,
  266733772800, 266862593088, 266986361600, 267105078336, 267218743296, 267327356480, 267430917888, 267529427520, 267622885376, 267711291456,
  267794645760, 267872948288, 267946199040, 268014398016, 268077545216, 268135640640, 268188684288, 268236676160, 268279616256, 268317504576,
  268350341120, 268378125888, 268400858880, 268418540096, 268431169536, 268438747200, 268441273088, 268438747200, 268431169536, 268418540096,
  268400858880, 268378125888, 268350341120, 268317504576, 268279616256, 268236676160, 268188684288, 268135640640, 268077545216, 268014398016,
  267946199040, 267872948288, 267794645760, 267711291456, 267622885376, 267529427520, 267430917888, 267327356480, 267218743296, 267105078336,
  266986361600, 266862593088, 266733772800, 266599900736, 266460976896, 266317001280, 266167973888, 266013894720, 265854763776, 265690581056,
  265521346560, 265347060288, 265167722240, 264983332416, 264793890816, 264599397440, 264399852288, 264195255360, 263985606656, 263770906176,
  263551153920, 263326349888, 263096494080, 262861586496, 262621627136, 262376616000, 262126553088, 261871438400, 261611271936, 261346053696,
  261075783680, 260800461888, 260520088320, 260234662976, 259944185856, 259648656960, 259348076288, 259042443840, 258731759616, 258416023616,
  258095235840, 257769396288, 257438504960, 257102561856, 256761566976, 256415520320, 256064421888, 255708271680, 255347069696, 254980815936,
  254609510400, 254233153088, 253851744000, 253465283136, 253073770496, 252677206080, 252275589888, 251868921920, 251457202176, 251040430656,
  250618607360, 250191732288, 249759805440, 249322826816, 248880796416, 248433714240, 247981580288, 247524394560, 247062157056, 246594867776,
  246122526720, 245645133888, 245162689280, 244675192896, 244182644736, 243685044800, 243182393088, 242674689600, 242161934336, 241644127296,
  241121268480, 240593357888, 240060395520, 239522381376, 238979315456, 238431197760, 237878028288, 237319807040, 236756534016, 236188209216,
  235614832640, 235036404288, 234452924160, 233864392256, 233270808576, 232672173120, 232068485888, 231459746880, 230845956096, 230227113536,
  229603219200, 228974273088, 228340275200, 227701225536, 227057124096, 226407970880, 225753765888, 225094509120, 224430200576, 223760840256,
  223086428160, 222406964288, 221722448640, 221032881216, 220338262016, 219638591040, 218933868288, 218224093760, 217509267456, 216789389376,
  216064459520, 215334477888, 214599444480, 213859359296, 213114222336, 212364033600, 211608793088, 210848500800, 210083156736, 209312760896,
  208537313280, 207756813888, 206971262720, 206180659776, 205385005056, 204584298560, 203778540288, 202967730240, 202151868416, 201330954816,
  200504989440, 199673972288, 198837903360, 197996782656, 197150610176, 196299385920, 195443109888, 194581782080, 193715402496, 192843971136,
  191967488000, 191085953088, 190199366400, 189307727936, 188411037696, 187509295680, 186602501888, 185690656320, 184773758976, 183851809856,
  182924808960, 181992756288, 181055651840, 180113495616, 179166287616, 178214027840, 177256716288, 176294352960, 175326937856, 174354470976,
  173376952320, 172394381888, 171406759680, 170414085696, 169416359936, 168413582400, 167405753088, 166392872000, 165374939136, 164351954496,
  163323918080, 162290829888, 161252689920, 160209498176, 159161254656, 158107959360, 157049612288, 155986213440, 154917762816, 153844260416,
  152765706240, 151682100288, 150593442560, 149499733056, 148400971776, 147297158720, 146188293888, 145074377280, 143955408896, 142831388736,
  141702316800, 140568193088, 139429017600, 138284790336, 137135511296, 135981180480, 134821797888, 133657363520, 132487877376, 131313339456,
  130133749760, 128949108288, 127759415040, 126564670016, 125364873216, 124160024640, 122950124288, 121735172160, 120515168256, 119290112576,
  118060005120, 116824845888, 115584634880, 114339372096, 113089057536, 111833691200, 110573273088, 109307803200, 108037281536, 106761708096,
  105481082880, 104195405888, 102904677120, 101608896576, 100308064256, 99002180160, 97691244288, 96375256640, 95054217216, 93728126016,
  92396983040, 91060788288, 89719541760, 88373243456, 87021893376, 85665491520, 84304037888, 82937532480, 81565975296, 80189366336,
  78807705600, 77420993088, 76029228800, 74632412736, 73230544896, 71823625280, 70411653888, 68994630720, 67572555776, 66145429056,
  64713250560, 63276020288, 61833738240, 60386404416, 58934018816, 57476581440, 56014092288, 54546551360, 53073958656, 51596314176,
  50113617920, 48625869888, 47133070080, 45635218496, 44132315136, 42624360000, 41111353088, 39593294400, 38070183936, 36542021696,
  35008807680, 33470541888, 31927224320, 30378854976, 28825433856, 27266960960, 25703436288, 24134859840, 22561231616, 20982551616,
  19398819840, 17810036288, 16216200960, 14617313856, 13013374976, 11404384320, 9790341888, 8171247680, 6547101696, 4917903936,
  3283654400, 1644353088, 0]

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
[0, 235073879, 469428280, 703063205, 935978655, 1168174631, 1399651134, 1630408166, 1860445727, 2089763818,
  2318362440, 2546241593, 2773401277, 2999841493, 3225562241, 3450563521, 3674845332, 3898407674, 4121250546, 4343373948,
  4564777879, 4785462337, 5005427321, 5224672830, 5443198862, 5661005416, 5878092490, 6094460081, 6310108188, 6525036808,
  6739245938, 6952735577, 7165505721, 7377556368, 7588887515, 7799499158, 8009391295, 8218563923, 8427017039, 8634750639,
  8841764721, 9048059280, 9253634314, 9458489820, 9662625794, 9866042232, 10068739132, 10270716490, 10471974304, 10672512570,
  10872331285, 11071430446, 11269810050, 11467470094, 11664410576, 11860631493, 12056132843, 12250914623, 12444976831, 12638319466,
  12830942525, 13022846007, 13214029911, 13404494235, 13594238978, 13783264140, 13971569720, 14159155717, 14346022132, 14532168965,
  14717596216, 14902303885, 15086291974, 15269560484, 15452109416, 15633938772, 15815048554, 15995438764, 16175109405, 16354060479,
  16532291990, 16709803941, 16886596336, 17062669179, 17238022474, 17412656225, 17586570437, 17759765116, 17932240266, 18103995893,
  18275032003, 18445348602, 18614945696, 18783823292, 18951981396, 19119420016, 19286139158, 19452138830, 19617419039, 19781979793,
  19945821099, 20108942965, 20271345399, 20433028410, 20593992005, 20754236192, 20913760979, 21072566375, 21230652387, 21388019024,
  21544666293, 21700594202, 21855802759, 22010291971, 22164061845, 22317112388, 22469443607, 22621055508, 22771948096, 22922121377,
  23071575356, 23220310038, 23368325426, 23515621523, 23662198332, 23808055854, 23953194090, 24097613040, 24241312703, 24384293077,
  24526554159, 24668095945, 24808918428, 24949021602, 25088405458, 25227069985, 25365015172, 25502241005, 25638747468, 25774534546,
  25909602221, 26043950474, 26177579286, 26310488636, 26442678504, 26574148868, 26704899706, 26834930996, 26964242716, 27092834843,
  27220707355, 27347860229, 27474293444, 27600006977, 27725000807, 27849274912, 27972829272, 28095663867, 28217778678, 28339173686,
  28459848874, 28579804224, 28699039720, 28817555348, 28935351093, 29052426942, 29168782884, 29284418907, 29399335003, 29513531163,
  29627007380, 29739763648, 29851799963, 29963116321, 30073712722, 30183589164, 30292745649, 30401182180, 30508898760, 30615895395,
  30722172092, 30827728860, 30932565709, 31036682651, 31140079699, 31242756867, 31344714172, 31445951631, 31546469264, 31646267091,
  31745345133, 31843703415, 31941341960, 32038260795, 32134459946, 32229939442, 32324699312, 32418739587, 32512060298, 32604661478,
  32696543161, 32787705381, 32878148173, 32967871574, 33056875620, 33145160349, 33232725798, 33319572007, 33405699014, 33491106859,
  33575795582, 33659765222, 33743015819, 33825547413, 33907360044, 33988453752, 34068828576, 34148484554, 34227421726, 34305640129,
  34383139800, 34459920775, 34535983090, 34611326779, 34685951874, 34759858407, 34833046408, 34905515906, 34977266927, 35048299495,
  35118613633, 35188209361, 35257086697, 35325245656, 35392686250, 35459408488, 35525412376, 35590697917, 35655265110, 35719113950,
  35782244428, 35844656530, 35906350239, 35967325532, 36027582382, 36087120755, 36145940612, 36204041909, 36261424595, 36318088611,
  36374033893, 36429260369, 36483767959, 36537556575, 36590626119, 36642976485, 36694607558, 36745519211, 36795711307, 36845183696,
  36893936218, 36941968698, 36989280947, 37035872761, 37081743920, 37126894186, 37171323338, 37215031175, 37258017511, 37300282179,
  37341825025, 37382645914, 37422744729, 37462121365, 37500775731, 37538707751, 37575917362, 37612404517, 37648169180, 37683211328,
  37717530952, 37751128054, 37784002648, 37816154758, 37847584421, 37878291683, 37908276601, 37937539242, 37966079681, 37993898003,
  38020994302, 38047368680, 38073021247, 38097952121, 38122161426, 38145649294, 38168415863, 38190461278, 38211785689, 38232389253,
  38252272130, 38271434486, 38289876491, 38307598319, 38324600149, 38340882161, 38356444546, 38371287505, 38385411242, 38398815962,
  38411501870, 38423469172, 38434718074, 38445248782, 38455061502, 38464156443, 38472533813, 38480193817, 38487136660, 38493362542,
  38498871661, 38503664211, 38507740384, 38511100368, 38513744345, 38515672493, 38516884986, 38517381992, 38517163672, 38516230184,
  38514581677, 38512218297, 38509140183, 38505347467, 38500840270, 38495618706, 38489682880, 38483032886, 38475668810, 38467590726,
  38458798697, 38449292774, 38439072997, 38428139394, 38416491979, 38404130753, 38391055704, 38377266806, 38362764017, 38347547278,
  38331616516, 38314971639, 38297612538, 38279539086, 38260751137, 38241248526, 38221031066, 38200098550, 38178450749, 38156087411,
  38133008261, 38109212999, 38084701300, 38059472811, 38033527152, 38006863915, 37979482663, 37951382927, 37922564208, 37893025971,
  37862767647, 37831788630, 37800088275, 37767665898, 37734520771, 37700652124, 37666059139, 37630740952, 37594696645, 37557925247,
  37520425730, 37482197004, 37443237916, 37403547243, 37363123690, 37321965882, 37280072359, 37237441571, 37194071866, 37149961483,
  37105108541, 37059511022, 37013166758, 36966073404, 36918228405, 36869633885, 36820292011, 36770204831, 36719374231, 36667802144,
  36615490467, 36562441778, 36508657295, 36454138845, 36398888217, 36342907163, 36286197398, 36228760599, 36170598406, 36111712422,
  36052104167, 35991775169, 35930726918, 35868960866, 35806478428, 35743280981, 35679369816, 35614746233, 35549411496, 35483366828,
  35416613415, 35349152354, 35280984753, 35212111681, 35142534168, 35072253205, 35001269741, 34929584688, 34857198916, 34784113201,
  34710328333, 34635845061, 34560664092, 34484786092, 34408211684, 34330942126, 34252979191, 34174323243, 34094974719, 34014933894,
  33934201001, 33852776345, 33770660067, 33687852262, 33604353710, 33520164407, 33435284301, 33349713293, 33263451233, 33176497924,
  33088853119, 33000516651, 32911488168, 32821767268, 32731353494, 32640246474, 32548445643, 32455950378, 32362760144, 32268874204,
  32174292204, 32079013432, 31983036965, 31886361818, 31788986941, 31690911220, 31592133634, 31492652934, 31392467800, 31291576841,
  31189978593, 31087671691, 30984654519, 30880925381, 30776482502, 30671324286, 30565448926, 30458854127, 30351537922, 30243498155,
  30134732403, 30025238460, 29915013673, 29804055683, 29692361577, 29579928627, 29466753904, 29352834343, 29238166778, 29122747883,
  29006574159, 28889641991, 28771947609, 28653487083, 28534256331, 28414251055, 28293466958, 28171899350, 28049543333, 27926393788,
  27802445361, 27677692445, 27552129171, 27425749379, 27298546607, 27170514064, 27041644692, 26911930935, 26781364819, 26649937915,
  26517641295, 26384465478, 26250400377, 26115435222, 25979558516, 25842757841, 25705019791, 25566329815, 25426672016, 25286028908,
  25144381050, 25001706598, 24857980641, 24713173483, 24567890676, 24422140144, 24275908506, 24129176779, 23981952904, 23834234000,
  23686110763, 23537408893, 23388208675, 23238507098, 23088301108, 22937587611, 22786363468, 22634625498, 22482370474, 22329589221,
  22176284327, 22022452424, 21868090094, 21713193870, 21557760233, 21401779420, 21245254004, 21088180304, 20930554594, 20772373066,
  20613625398, 20454314149, 20294435355, 20133984960, 19972958856, 19811352868, 19649162752, 19486384193, 19323005876, 19159030274,
  18994452849, 18829268982, 18663473974, 18497063042, 18330119093, 18162710506, 17994655941, 17825965011, 17656617437, 17486607719,
  17315945644, 17144610124, 16972595365, 16799990484, 16626694289, 16452700599, 16278003138, 16102595469, 15926471036, 15749623161,
  15572062142, 15393763817, 15214721064, 15034926566, 14854390879, 14673088323, 14491011107, 14308169940, 14124537884, 13940164132,
  13755001825, 13569022707, 13382217773, 13194577746, 13006093129, 12816775031, 12626592542, 12435535381, 12243593006, 12050754538,
  11857031287, 11662389240, 11466816541, 11270301001, 11072864362, 10874477473, 10675074952, 10474697348, 10273318187, 10070900355,
  9867469711, 9662966095, 9457424932, 9250771825, 9043027976, 8834164593, 8624160853, 8413000847, 8200660301, 7987113737,
  7772342259, 7556322232, 7339029156, 7120439307, 6900520375, 6679268322, 6456627818, 6232567034, 6007052412, 5780048218,
  5551516257, 5321416749, 5089706140, 4856339003, 4621266001, 4384445686, 4145806196, 3905285731, 3662817263, 3418327271,
  3171735065, 2922952219, 2671880172, 2418413364, 2162420700, 1903761216, 1642272808, 1377765892, 1110017946, 838757310,
  563652205, 284282165, 0]

private def eVec130 : List Nat :=
[0, 6561745, 13109904, 19644346, 26164943, 32671563, 39164080, 45642366, 52106293, 58555735,
  64990565, 71410659, 77815891, 84206137, 90581274, 96941179, 103285729, 109614803, 115928279, 122226038,
  128507959, 134773923, 141023811, 147257505, 153474889, 159675844, 165860256, 172028009, 178178987, 184313078,
  190430166, 196530140, 202612886, 208678294, 214726252, 220756650, 226769379, 232764329, 238741392, 244700460,
  250641426, 256564184, 262468627, 268354652, 274222153, 280071027, 285901171, 291712482, 297504858, 303278198,
  309032402, 314767370, 320483004, 326179204, 331855872, 337512913, 343150229, 348767724, 354365305, 359942875,
  365500343, 371037614, 376554596, 382051198, 387527329, 392982899, 398417817, 403831996, 409225347, 414597782,
  419949215, 425279560, 430588730, 435876642, 441143212, 446388355, 451611990, 456814035, 461994408, 467153028,
  472289816, 477404693, 482497580, 487568399, 492617073, 497643526, 502647683, 507629467, 512588806, 517525625,
  522439851, 527331412, 532200237, 537046255, 541869396, 546669590, 551446768, 556200864, 560931808, 565639535,
  570323979, 574985074, 579622756, 584236961, 588827625, 593394688, 597938086, 602457758, 606953644, 611425685,
  615873822, 620297995, 624698148, 629074224, 633426166, 637753918, 642057427, 646336637, 650591495, 654821948,
  659027945, 663209433, 667366362, 671498682, 675606343, 679689297, 683747495, 687780891, 691789436, 695773086,
  699731795, 703665519, 707574212, 711457832, 715316336, 719149683, 722957829, 726740736, 730498363, 734230670,
  737937618, 741619171, 745275290, 748905938, 752511080, 756090681, 759644706, 763173120, 766675891, 770152987,
  773604375, 777030024, 780429904, 783803985, 787152239, 790474636, 793771150, 797041753, 800286419, 803505123,
  806697839, 809864545, 813005215, 816119829, 819208364, 822270798, 825307111, 828317283, 831301295, 834259128,
  837190766, 840096190, 842975385, 845828334, 848655023, 851455438, 854229564, 856977390, 859698902, 862394090,
  865062943, 867705450, 870321602, 872911390, 875474807, 878011844, 880522495, 883006755, 885464617, 887896076,
  890301130, 892679774, 895032006, 897357824, 899657226, 901930211, 904176780, 906396933, 908590670, 910757995,
  912898909, 915013415, 917101518, 919163221, 921198530, 923207450, 925189987, 927146148, 929075941, 930979373,
  932856454, 934707193, 936531599, 938329682, 940101455, 941846929, 943566115, 945259027, 946925678, 948566082,
  950180253, 951768207, 953329960, 954865527, 956374925, 957858172, 959315285, 960746283, 962151185, 963530010,
  964882779, 966209512, 967510229, 968784953, 970033706, 971256511, 972453390, 973624367, 974769466, 975888712,
  976982131, 978049747, 979091587, 980107677, 981098045, 982062718, 983001724, 983915091, 984802849, 985665027,
  986501655, 987312763, 988098381, 988858542, 989593276, 990302616, 990986594, 991645243, 992278596, 992886688,
  993469552, 994027222, 994559735, 995067125, 995549428, 996006680, 996438919, 996846182, 997228508, 997585937,
  997918510, 998226267, 998509253, 998767509, 999001079, 999210009, 999394344, 999554130, 999689414, 999800243,
  999886667, 999948735, 999986495, 1000000000, 999989299, 999954446, 999895491, 999812489, 999705493, 999574557,
  999419737, 999241087, 999038664, 998812524, 998562724, 998289322, 997992377, 997671946, 997328089, 996960865,
  996570334, 996156558, 995719597, 995259512, 994776365, 994270219, 993741136, 993189180, 992614413, 992016899,
  991396704, 990753890, 990088524, 989400670, 988690394, 987957763, 987202841, 986425696, 985626394, 984805003,
  983961589, 983096221, 982208967, 981299894, 980369072, 979416568, 978442451, 977446791, 976429657, 975391119,
  974331246, 973250108, 972147775, 971024318, 969879807, 968714312, 967527905, 966320656, 965092636, 963843917,
  962574570, 961284667, 959974279, 958643477, 957292334, 955920922, 954529312, 953117577, 951685789, 950234020,
  948762343, 947270829, 945759552, 944228584, 942677998, 941107866, 939518261, 937909256, 936280923, 934633335,
  932966566, 931280687, 929575772, 927851894, 926109126, 924347539, 922567208, 920768205, 918950603, 917114475,
  915259893, 913386931, 911495661, 909586155, 907658488, 905712730, 903748955, 901767236, 899767644, 897750253,
  895715134, 893662361, 891592005, 889504138, 887398833, 885276162, 883136197, 880979009, 878804671, 876613254,
  874404830, 872179470, 869937247, 867678230, 865402492, 863110161, 860801365, 858476230, 856134883, 853777447,
  851404047, 849014805, 846609844, 844189284, 841753245, 839301846, 836835205, 834353441, 831856668, 829345002,
  826818559, 824277451, 821721792, 819151693, 816567265, 813968619, 811355865, 808729109, 806088462, 803434028,
  800765914, 798084226, 795389068, 792680543, 789958755, 787223804, 784475794, 781714823, 778940992, 776154400,
  773355144, 770543323, 767719033, 764882369, 762033427, 759172302, 756299087, 753413875, 750516758, 747607829,
  744687177, 741754893, 738811067, 735855787, 732889141, 729911218, 726922102, 723921882, 720910642, 717888466,
  714855440, 711811645, 708757167, 705692085, 702616483, 699530441, 696434038, 693327356, 690210473, 687083467,
  683946417, 680799400, 677642491, 674475768, 671299306, 668113180, 664917464, 661712231, 658497556, 655273511,
  652040167, 648797597, 645545871, 642285060, 639015234, 635736461, 632448811, 629152353, 625847153, 622533279,
  619210798, 615879776, 612540279, 609192372, 605836119, 602471586, 599098834, 595717929, 592328931, 588931905,
  585526911, 582114011, 578693265, 575264734, 571828478, 568384556, 564933027, 561473950, 558007383, 554533383,
  551052008, 547563314, 544067357, 540564194, 537053880, 533536470, 530012018, 526480579, 522942207, 519396954,
  515844873, 512286018, 508720440, 505148191, 501569323, 497983885, 494391930, 490793506, 487188664, 483577453,
  479959922, 476336120, 472706094, 469069894, 465433694, 461797494, 458161294, 454525094, 450888894, 447252694,
  443616494, 439980294, 436344094, 432707894, 429071694, 425435494, 421799294, 418163094, 414526894, 410890694,
  407254494, 403618294, 399982094, 396345894, 392709694, 389073494, 385437294, 381801094, 378164894, 374528694,
  370892494, 367256294, 363620094, 359983894, 356347694, 352711494, 349075294, 345439094, 341802894, 338166693,
  334530492, 330894291, 327258090, 323621889, 319985688, 316349487, 312713286, 309077085, 305440884, 301804683,
  298168482, 294532281, 290896080, 287259879, 283623678, 279987477, 276351276, 272715075, 269078874, 265442673,
  261806472, 258170271, 254534070, 250897869, 247261668, 243625467, 239989266, 236353065, 232716864, 229080663,
  225444462, 221808261, 218172060, 214535859, 210899658, 207263457, 203627256, 199991055, 196354854, 192718653,
  189082452, 185446251, 181810050, 178173849, 174537648, 170901447, 167265246, 163629045, 159992844, 156356643,
  152720442, 149084241, 145448040, 141811839, 138175638, 134539437, 130903236, 127267035, 123630834, 119994633,
  116358432, 112722231, 109086030, 105449829, 101813628, 98177427, 94541226, 90905025, 87268824, 83632623,
  79996422, 76360221, 72724020, 69087819, 65451618, 61815417, 58179216, 54543015, 50906814, 47270613,
  43634412, 39998211, 36362010, 32725809, 29089608, 25453407, 21817206, 18181005, 14544804, 10908603,
  7272402, 3636201, 0]

private def u130 : List Nat :=
[0, 235073880, 469428281, 703063206, 935978656, 1168174632, 1399651135, 1630408167, 1860445728, 2089763820,
  2318362442, 2546241595, 2773401279, 2999841495, 3225562243, 3450563523, 3674845334, 3898407676, 4121250549, 4343373951,
  4564777882, 4785462340, 5005427324, 5224672833, 5443198865, 5661005419, 5878092493, 6094460085, 6310108192, 6525036812,
  6739245942, 6952735581, 7165505725, 7377556372, 7588887519, 7799499162, 8009391300, 8218563928, 8427017044, 8634750644,
  8841764726, 9048059285, 9253634319, 9458489825, 9662625799, 9866042238, 10068739138, 10270716496, 10471974310, 10672512576,
  10872331291, 11071430452, 11269810056, 11467470100, 11664410582, 11860631500, 12056132850, 12250914630, 12444976838, 12638319473,
  12830942532, 13022846014, 13214029918, 13404494242, 13594238985, 13783264148, 13971569728, 14159155725, 14346022140, 14532168973,
  14717596224, 14902303893, 15086291982, 15269560492, 15452109424, 15633938781, 15815048563, 15995438773, 16175109414, 16354060488,
  16532291999, 16709803950, 16886596345, 17062669188, 17238022483, 17412656234, 17586570447, 17759765126, 17932240276, 18103995903,
  18275032013, 18445348612, 18614945706, 18783823302, 18951981406, 19119420026, 19286139168, 19452138841, 19617419050, 19781979804,
  19945821110, 20108942976, 20271345410, 20433028421, 20593992016, 20754236203, 20913760990, 21072566386, 21230652398, 21388019036,
  21544666305, 21700594214, 21855802771, 22010291983, 22164061857, 22317112400, 22469443619, 22621055520, 22771948108, 22922121389,
  23071575368, 23220310050, 23368325439, 23515621536, 23662198345, 23808055867, 23953194103, 24097613053, 24241312716, 24384293090,
  24526554172, 24668095958, 24808918441, 24949021615, 25088405471, 25227069998, 25365015186, 25502241019, 25638747482, 25774534560,
  25909602235, 26043950488, 26177579300, 26310488650, 26442678518, 26574148882, 26704899720, 26834931010, 26964242730, 27092834857,
  27220707369, 27347860243, 27474293459, 27600006992, 27725000822, 27849274927, 27972829287, 28095663882, 28217778693, 28339173701,
  28459848889, 28579804239, 28699039735, 28817555363, 28935351108, 29052426957, 29168782899, 29284418922, 29399335018, 29513531179,
  29627007396, 29739763664, 29851799979, 29963116337, 30073712738, 30183589180, 30292745665, 30401182196, 30508898776, 30615895411,
  30722172108, 30827728876, 30932565725, 31036682667, 31140079715, 31242756883, 31344714188, 31445951647, 31546469280, 31646267107,
  31745345150, 31843703432, 31941341977, 32038260812, 32134459963, 32229939459, 32324699329, 32418739604, 32512060315, 32604661495,
  32696543178, 32787705398, 32878148190, 32967871591, 33056875637, 33145160366, 33232725815, 33319572024, 33405699031, 33491106876,
  33575795599, 33659765239, 33743015836, 33825547430, 33907360061, 33988453769, 34068828593, 34148484572, 34227421744, 34305640147,
  34383139818, 34459920793, 34535983108, 34611326797, 34685951892, 34759858425, 34833046426, 34905515924, 34977266945, 35048299513,
  35118613651, 35188209379, 35257086715, 35325245674, 35392686268, 35459408506, 35525412394, 35590697935, 35655265128, 35719113968,
  35782244446, 35844656548, 35906350257, 35967325550, 36027582400, 36087120773, 36145940630, 36204041927, 36261424613, 36318088629,
  36374033911, 36429260387, 36483767977, 36537556593, 36590626137, 36642976503, 36694607576, 36745519229, 36795711325, 36845183714,
  36893936236, 36941968716, 36989280965, 37035872779, 37081743938, 37126894204, 37171323356, 37215031193, 37258017529, 37300282197,
  37341825043, 37382645932, 37422744747, 37462121383, 37500775749, 37538707769, 37575917380, 37612404535, 37648169198, 37683211346,
  37717530970, 37751128072, 37784002666, 37816154776, 37847584439, 37878291701, 37908276619, 37937539260, 37966079699, 37993898021,
  38020994320, 38047368698, 38073021265, 38097952139, 38122161444, 38145649312, 38168415881, 38190461296, 38211785707, 38232389271,
  38252272148, 38271434504, 38289876509, 38307598337, 38324600167, 38340882179, 38356444564, 38371287523, 38385411260, 38398815980,
  38411501888, 38423469190, 38434718092, 38445248800, 38455061520, 38464156461, 38472533831, 38480193835, 38487136678, 38493362560,
  38498871679, 38503664229, 38507740402, 38511100386, 38513744363, 38515672511, 38516885004, 38517382010, 38517163690, 38516230202,
  38514581695, 38512218315, 38509140201, 38505347485, 38500840288, 38495618724, 38489682898, 38483032904, 38475668828, 38467590744,
  38458798715, 38449292792, 38439073015, 38428139412, 38416491997, 38404130771, 38391055722, 38377266824, 38362764035, 38347547296,
  38331616534, 38314971657, 38297612556, 38279539103, 38260751154, 38241248543, 38221031083, 38200098567, 38178450766, 38156087428,
  38133008278, 38109213016, 38084701317, 38059472828, 38033527169, 38006863932, 37979482680, 37951382944, 37922564225, 37893025988,
  37862767664, 37831788647, 37800088292, 37767665915, 37734520788, 37700652141, 37666059156, 37630740969, 37594696662, 37557925264,
  37520425747, 37482197021, 37443237933, 37403547260, 37363123706, 37321965898, 37280072375, 37237441587, 37194071882, 37149961499,
  37105108557, 37059511038, 37013166774, 36966073420, 36918228421, 36869633901, 36820292027, 36770204847, 36719374247, 36667802160,
  36615490483, 36562441794, 36508657311, 36454138861, 36398888233, 36342907179, 36286197414, 36228760615, 36170598421, 36111712437,
  36052104182, 35991775184, 35930726933, 35868960881, 35806478443, 35743280996, 35679369831, 35614746248, 35549411511, 35483366843,
  35416613430, 35349152369, 35280984768, 35212111696, 35142534183, 35072253220, 35001269756, 34929584703, 34857198931, 34784113215,
  34710328347, 34635845075, 34560664106, 34484786106, 34408211698, 34330942140, 34252979205, 34174323257, 34094974733, 34014933908,
  33934201015, 33852776359, 33770660081, 33687852276, 33604353724, 33520164421, 33435284315, 33349713307, 33263451246, 33176497937,
  33088853132, 33000516664, 32911488181, 32821767281, 32731353507, 32640246487, 32548445656, 32455950391, 32362760157, 32268874217,
  32174292217, 32079013445, 31983036978, 31886361831, 31788986954, 31690911233, 31592133646, 31492652946, 31392467812, 31291576853,
  31189978605, 31087671703, 30984654531, 30880925393, 30776482514, 30671324298, 30565448938, 30458854139, 30351537934, 30243498167,
  30134732415, 30025238472, 29915013685, 29804055694, 29692361588, 29579928638, 29466753915, 29352834354, 29238166789, 29122747894,
  29006574170, 28889642002, 28771947620, 28653487094, 28534256342, 28414251066, 28293466969, 28171899361, 28049543344, 27926393798,
  27802445371, 27677692455, 27552129181, 27425749389, 27298546617, 27170514074, 27041644702, 26911930945, 26781364829, 26649937925,
  26517641305, 26384465488, 26250400387, 26115435232, 25979558526, 25842757850, 25705019800, 25566329824, 25426672025, 25286028917,
  25144381059, 25001706607, 24857980650, 24713173492, 24567890685, 24422140153, 24275908515, 24129176788, 23981952913, 23834234009,
  23686110771, 23537408901, 23388208683, 23238507106, 23088301116, 22937587619, 22786363476, 22634625506, 22482370482, 22329589229,
  22176284335, 22022452432, 21868090102, 21713193878, 21557760241, 21401779428, 21245254011, 21088180311, 20930554601, 20772373073,
  20613625405, 20454314156, 20294435362, 20133984967, 19972958863, 19811352875, 19649162759, 19486384200, 19323005883, 19159030281,
  18994452856, 18829268988, 18663473980, 18497063048, 18330119099, 18162710512, 17994655947, 17825965017, 17656617443, 17486607725,
  17315945650, 17144610130, 16972595371, 16799990490, 16626694295, 16452700605, 16278003143, 16102595474, 15926471041, 15749623166,
  15572062147, 15393763822, 15214721069, 15034926571, 14854390884, 14673088328, 14491011112, 14308169945, 14124537889, 13940164137,
  13755001830, 13569022711, 13382217777, 13194577750, 13006093133, 12816775035, 12626592546, 12435535385, 12243593010, 12050754542,
  11857031291, 11662389244, 11466816545, 11270301005, 11072864366, 10874477477, 10675074956, 10474697351, 10273318190, 10070900358,
  9867469714, 9662966098, 9457424935, 9250771828, 9043027979, 8834164596, 8624160856, 8413000850, 8200660304, 7987113740,
  7772342262, 7556322235, 7339029158, 7120439309, 6900520377, 6679268324, 6456627820, 6232567036, 6007052414, 5780048220,
  5551516259, 5321416751, 5089706142, 4856339005, 4621266003, 4384445688, 4145806198, 3905285732, 3662817264, 3418327272,
  3171735066, 2922952220, 2671880173, 2418413365, 2162420701, 1903761217, 1642272809, 1377765893, 1110017947, 838757311,
  563652206, 284282166, 0]

private def c170_out : List Nat :=
[0, 197924817, 395246195, 591964078, 788078412, 983589144, 1178496220, 1372799588, 1566499196, 1759594994,
  1952086931, 2143974958, 2335259026, 2525939087, 2716015094, 2905487002, 3094354765, 3282618338, 3470277678, 3657332742,
  3843783489, 4029629878, 4214871869, 4399509423, 4583542502, 4766971069, 4949795088, 5132014524, 5313629343, 5494639512,
  5675044999, 5854845773, 6034041804, 6212633063, 6390619521, 6568001152, 6744777930, 6920949829, 7096516826, 7271478897,
  7445836021, 7619588176, 7792735343, 7965277502, 8137214635, 8308546725, 8479273755, 8649395711, 8818912578, 8987824342,
  9156130991, 9323832514, 9490928899, 9657420137, 9823306219, 9988587137, 10153262883, 10317333451, 10480798835, 10643659030,
  10805914032, 10967563838, 11128608445, 11289047852, 11448882057, 11608111060, 11766734861, 11924753461, 12082166862, 12238975065,
  12395178073, 12550775889, 12705768517, 12860155961, 13013938225, 13167115313, 13319687231, 13471653985, 13623015580, 13773772022,
  13923923317, 14073469471, 14222410490, 14370746381, 14518477151, 14665602805, 14812123350, 14958038793, 15103349139, 15248054395,
  15392154566, 15535649657, 15678539673, 15820824619, 15962504498, 16103579314, 16244049070, 16383913769, 16523173412, 16661827999,
  16799877531, 16937322006, 17074161422, 17210395777, 17346025066, 17481049284, 17615468424, 17749282479, 17882491439, 18015095293,
  18147094028, 18278487630, 18409276083, 18539459370, 18669037470, 18798010362, 18926378022, 19054140423, 19181297537, 19307849332,
  19433795774, 19559136827, 19683872452, 19808002606, 19931527243, 20054446315, 20176759769, 20298467549, 20419569596, 20540065846,
  20659956231, 20779240679, 20897919114, 21015991454, 21133457613, 21250317499, 21366571016, 21482218061, 21597258524, 21711692291,
  21825519240, 21938739241, 22051352157, 22163357844, 22274756148, 22385546905, 22495729962, 22605305175, 22714272410, 22822631547,
  22930382473, 23037525085, 23144059287, 23249984992, 23355302121, 23460010604, 23564110376, 23667601383, 23770483575, 23872756912,
  23974421360, 24075476891, 24175923486, 24275761131, 24374989819, 24473609549, 24571620326, 24669022162, 24765815074, 24861999085,
  24957574224, 25052540527, 25146898034, 25240646790, 25333786846, 25426318258, 25518241086, 25609555395, 25700261254, 25790358736,
  25879847919, 25968728884, 26057001717, 26144666507, 26231723346, 26318172331, 26404013562, 26489247142, 26573873178, 26657891779,
  26741303056, 26824107124, 26906304102, 26987894111, 27068877272, 27149253709, 27229023548, 27308186917, 27386743946, 27464694767,
  27542039513, 27618778318, 27694911317, 27770438647, 27845360446, 27919676852, 27993388005, 28066494044, 28138995109, 28210891340,
  28282182878, 28352869863, 28422952435, 28492430734, 28561304900, 28629575072, 28697241388, 28764303986, 28830763002, 28896618572,
  28961870830, 29026519908, 29090565938, 29154009049, 29216849368, 29279087022, 29340722136, 29401754841, 29462185263, 29522013527,
  29581239753, 29639864059, 29697886558, 29755307361, 29812126574, 29868344303, 29923960648, 29978975706, 30033389569, 30087202324,
  30140414053, 30193024832, 30245034733, 30296443823, 30347252162, 30397459804, 30447066799, 30496073189, 30544479011, 30592284295,
  30639489063, 30686093334, 30732097118, 30777500420, 30822303235, 30866505550, 30910107345, 30953108591, 30995509251, 31037309278,
  31078508616, 31119107201, 31159104957, 31198501800, 31237297635, 31275492356, 31313085847, 31350077982, 31386468621, 31422257614,
  31457444798, 31492029997, 31526013023, 31559393673, 31592171733, 31624346972, 31655919146, 31686887995, 31717253245, 31747014604,
  31776171765, 31804724403, 31832672176, 31860014723, 31886751664, 31912882600, 31938407111, 31963324757, 31987635077, 32011337586,
  32034431775, 32056917112, 32078793038, 32100058969, 32120714291, 32140758362, 32160190510, 32179010031, 32197216187, 32214808205,
  32231785275, 32248146548, 32263891133, 32279018096, 32293526454, 32307415175, 32320683172, 32333329302, 32345352357, 32356751060,
  32367524059, 32377669917, 32387187103, 32396073976, 32404328764, 32411952904, 32418947814, 32425315256, 32431057142, 32436174817,
  32440669607, 32444542796, 32447795674, 32450429511, 32452445561, 32453845057, 32454629189, 32454799155, 32454356133, 32453301283,
  32451635747, 32449360621, 32446476955, 32442985836, 32438888385, 32434185596, 32428878416, 32422967885, 32416454995, 32409340748,
  32401626268, 32393312461, 32384400185, 32374890310, 32364783742, 32354081312, 32342783831, 32330892090, 32318406861, 32305328898,
  32291658964, 32277397803, 32262546110, 32247104559, 32231073835, 32214454605, 32197247576, 32179453375, 32161072512, 32142105540,
  32122552994, 32102415937, 32081694402, 32060388893, 32038499895, 32016027870, 31992973261, 31969336488, 31945117951, 31920318029,
  31894937044, 31868975332, 31842433206, 31815310958, 31787608858, 31759327153, 31730466031, 31701025695, 31671006324, 31640408075,
  31609231081, 31577475414, 31545141160, 31512228382, 31478737117, 31444667380, 31410019160, 31374792420, 31338987100, 31302603073,
  31265640227, 31228098423, 31189977497, 31151277259, 31111997489, 31072138459, 31031700840, 30990684233, 30949088297, 30906912575,
  30864156579, 30820819882, 30776901935, 30732402159, 30687320502, 30641656317, 30595408924, 30548577611, 30501161632, 30453160206,
  30404572518, 30355397819, 30305635221, 30255283799, 30204342592, 30152810705, 30100687098, 30047970691, 29994660474, 29940755283,
  29886254251, 29831156241, 29775459956, 29719164053, 29662267142, 29604767787, 29546664624, 29487956116, 29428640674, 29368716656,
  29308182366, 29247036185, 29185276303, 29122900851, 29059907898, 28996295653, 28932062164, 28867205106, 28801722405, 28735611845,
  28668871004, 28601497625, 28533489111, 28464843090, 28395556764, 28325627477, 28255052419, 28183828674, 28111953249, 28039423026,
  27966234755, 27892385093, 27817870579, 27742687628, 27666832534, 27590301425, 27513090426, 27435195360, 27356611887, 27277335494,
  27197361484, 27116684963, 27035300831, 26953203761, 26870388190, 26786848297, 26702578050, 26617571030, 26531820490, 26445319328,
  26358060050, 26270034730, 26181234967, 26091651828, 26001275809, 25910096688, 25818103470, 25725284267, 25631626140, 25537114908,
  25441734863, 25345468417, 25248295570, 25150192254, 25051701137, 24952820479, 24853610119, 24754097303, 24654187609, 24553879235,
  24453166093, 24352050607, 24250530918, 24148605145, 24046271389, 23943523341, 23840363453, 23736789765, 23632800294, 23528393039,
  23423561455, 23318298912, 23212612452, 23106509202, 22999968551, 22892983640, 22785571016, 22677723788, 22569444494, 22460754825,
  22351619005, 22242029890, 22131989972, 22021506678, 21910567803, 21799170917, 21687313552, 21574993230, 21462207431, 21348958709,
  21235244516, 21121057098, 21006393799, 20891257207, 20775644633, 20659563998, 20543001919, 20425939410, 20308384409, 20190334033,
  20071878974, 19952844929, 19833312182, 19713277717, 19592738479, 19471691369, 19350133246, 19228060925, 19105471177, 18982354823,
  18858714448, 18734546679, 18609848097, 18484615230, 18358844556, 18232526308, 18105663055, 17978251112, 17850286750, 17721766157,
  17592679006, 17463027853, 17332808730, 17202017576, 17070650279, 16938702660, 16806170470, 16673049389, 16539328097, 16405009064,
  16270087746, 16134559519, 15998419678, 15861663436, 15724373694, 15586618825, 15448217484, 15309179279, 15169483924, 15029125913,
  14888115027, 14746430172, 14604065548, 14461110265, 14317463124, 14173117937, 14028068421, 13882308131, 13735830504, 13588628854,
  13440713472, 13292060186, 13142661867, 12992511190, 12841618701, 12689958711, 12537523420, 12384323526, 12230332082, 12075598271,
  11920075222, 11763734670, 11606567597, 11448564714, 11289716513, 11130034091, 10969486524, 10808063517, 10645754515, 10482548623,
  10318457138, 10153446030, 9987503427, 9820617124, 9652808845, 9484049421, 9314273451, 9143521463, 8971766964, 8798972817,
  8625164859, 8450282905, 8274362355, 8097328788, 7919203376, 7739957300, 7559569705, 7378024650, 7195297827, 7011363723,
  6826203402, 6639793189, 6452108541, 6263125688, 6072812269, 5881164195, 5688126078, 5493666029, 5297750422, 5100343453,
  4901406848, 4700900743, 4498781490, 4295003561, 4089517504, 3882281748, 3673224288, 3462283167, 3249391179, 3034474597,
  2817452495, 2598236172, 2376726741, 2152818251, 1926379131, 1697267818, 1465321442, 1230349395, 992127723, 750382618,
  504778719, 254888398, 0]

private def c171_out : List Nat :=
[0, 195921335, 391245159, 585971440, 780100146, 973631246, 1166564709, 1358900505, 1550638604, 1741778977,
  1932321596, 2122266433, 2311613461, 2500362653, 2688513984, 2876067429, 3063022964, 3249380565, 3435140209, 3620301874,
  3804865539, 3988831183, 4172198786, 4354968329, 4537139795, 4718713165, 4899688424, 5080065555, 5259844543, 5439025375,
  5617608037, 5795592516, 5972978801, 6149766880, 6325956744, 6501548383, 6676541789, 6850936954, 7024733872, 7197932536,
  7370532941, 7542535083, 7713938957, 7884744561, 8054951893, 8224560951, 8393571735, 8561984244, 8729798480, 8897014443,
  9063632136, 9229651562, 9395072724, 9559895627, 9724120275, 9887746673, 10050774828, 10213204746, 10375036435, 10536269903,
  10696905158, 10856942208, 11016381064, 11175221735, 11333464232, 11491108565, 11648154746, 11804602787, 11960452699, 12115704495,
  12270358187, 12424413788, 12577871311, 12730730769, 12882992176, 13034655544, 13185720888, 13336188221, 13486057556, 13635328907,
  13784002288, 13932077711, 14079555190, 14226434738, 14372716367, 14518400089, 14663485917, 14807973862, 14951863935, 15095156147,
  15237850508, 15379947027, 15521445713, 15662346574, 15802649617, 15942354848, 16081462273, 16219971897, 16357883723, 16495197753,
  16631913989, 16768032430, 16903553075, 17038475922, 17172800966, 17306528201, 17439657620, 17572189214, 17704122972, 17835458881,
  17966196926, 18096337091, 18225879357, 18354823702, 18483170102, 18610918532, 18738068963, 18864621363, 18990575698, 19115931931,
  19240690022, 19364849927, 19488411600, 19611374990, 19733740043, 19855506701, 19976674902, 20097244580, 20217215665, 20336588081,
  20455361749, 20573536585, 20691112498, 20808089392, 20924467167, 21040245714, 21155424920, 21270004664, 21383984819, 21497365249,
  21610145810, 21722326349, 21833906706, 21944886727, 22055266269, 22165045197, 22274223387, 22382800728, 22490777115, 22598152452,
  22704926652, 22811099635, 22916671328, 23021641666, 23126010591, 23229778054, 23332944010, 23435508423, 23537471264, 23638832510,
  23739592143, 23839750153, 23939306536, 24038261293, 24136614432, 24234365966, 24331515913, 24428064297, 24524011148, 24619356501,
  24714100398, 24808242883, 24901784006, 24994723822, 25087062390, 25178799774, 25269936040, 25360471260, 25450405509, 25539738866,
  25628471413, 25716603237, 25804134427, 25891065075, 25977395277, 26063125133, 26148254744, 26232784215, 26316713652, 26400043165,
  26482772868, 26564902876, 26646433304, 26727364270, 26807695894, 26887428298, 26966561605, 27045095939, 27123031427, 27200368195,
  27277106372, 27353246087, 27428787469, 27503730650, 27578075760, 27651822930, 27724972292, 27797523978, 27869478119, 27940834847,
  28011594293, 28081756588, 28151321862, 28220290244, 28288661863, 28356436847, 28423615323, 28490197416, 28556183250, 28621572947,
  28686366628, 28750564412, 28814166416, 28877172755, 28939583545, 29001398905, 29062618950, 29123243794, 29183273545, 29242708310,
  29301548192, 29359793289, 29417443697, 29474499509, 29530960814, 29586827697, 29642100239, 29696778514, 29750862592, 29804352539,
  29857248414, 29909550271, 29961258159, 30012372121, 30062892193, 30112818407, 30162150786, 30210889348, 30259034104, 30306585060,
  30353542215, 30399905561, 30445675080, 30490850749, 30535432534, 30579420395, 30622814282, 30665614137, 30707819891, 30749431468,
  30790448780, 30830871732, 30870700216, 30909934114, 30948573299, 30986617633, 31024066965, 31060921132, 31097179960, 31132843261,
  31167910836, 31202382472, 31236257941, 31269537003, 31302219402, 31334304868, 31365793115, 31396683841, 31426976728, 31456671440,
  31485767625, 31514264912, 31542162910, 31569461211, 31596159386, 31622256984, 31647753535, 31672648545, 31696941496, 31720631847,
  31743719031, 31766202454, 31788081495, 31809355505, 31830023803, 31850085678, 31869540386, 31888387147, 31906625145, 31924253524,
  31941271388, 31957677798, 31973471766, 31988652256, 32003218179, 32017168387, 32030501670, 32043216750, 32055312274, 32066786805,
  32077638813, 32087866659, 32097468574, 32106445961, 32114800205, 32122532672, 32129645069, 32136139254, 32142016522, 32147278148,
  32151925366, 32155959416, 32159381520, 32162192882, 32164394688, 32165988079, 32166974205, 32167354197, 32167129169, 32166300216,
  32164868387, 32162834689, 32160200161, 32156965880, 32153132796, 32148701812, 32143673924, 32138050080, 32131831239, 32125018481,
  32117612670, 32109614623, 32101025167, 32091845168, 32082075415, 32071716679, 32060769711, 32049235244, 32037113991, 32024406677,
  32011114006, 31997236635, 31982775200, 31967730349, 31952102710, 31935892953, 31919101668, 31901729329, 31883776454, 31865243541,
  31846131615, 31826440676, 31806171194, 31785323619, 31763898379, 31741895882, 31719316516, 31696160647, 31672428621, 31648120727,
  31623237269, 31597778528, 31571744764, 31545136216, 31517953100, 31490195573, 31461863808, 31432957954, 31403478138, 31373424463,
  31342796973, 31311595724, 31279820751, 31247472063, 31214549646, 31181053462, 31146983447, 31112339513, 31077121507, 31041329290,
  31004962698, 30968021541, 30930505602, 30892414637, 30853748890, 30814509002, 30774694549, 30734305168, 30693340378, 30651799668,
  30609682588, 30566988568, 30523717006, 30479867826, 30435440359, 30390433906, 30344847733, 30298681073, 30251933127, 30204603060,
  30156690102, 30108193346, 30059111850, 30009444634, 29959190784, 29908349243, 29856918914, 29804898769, 29752287628, 29699084605,
  29645288547, 29590898141, 29535912029, 29480328807, 29424147024, 29367365301, 29309982087, 29251995781, 29193404728, 29134207220,
  29074401624, 29013986118, 28952958822, 28891317795, 28829061234, 28766187177, 28702693290, 28638577490, 28573837551, 28508471043,
  28442475702, 28375848924, 28308588329, 28240691114, 28172154617, 28102976023, 28033152411, 27962680785, 27891558023, 27819780873,
  27747345991, 27674249913, 27600489054, 27526059710, 27450958008, 27375180076, 27298721739, 27221578661, 27143746334, 27065220067,
  26985994974, 26906065962, 26825427715, 26744074680, 26662001048, 26579200801, 26495667535, 26411394522, 26326374678, 26240600531,
  26154064180, 26066757250, 25978670837, 25889795470, 25800120964, 25709636366, 25618329833, 25526188478, 25433198180, 25339343298,
  25244606322, 25148967344, 25052402410, 24955451406, 24858112602, 24760384257, 24662326210, 24563965706, 24465208325, 24366052264,
  24266491434, 24166528260, 24066160883, 23965387423, 23864205979, 23762610244, 23660602669, 23558181294, 23455344136, 23352089194,
  23248409923, 23144299692, 23039765545, 22934814608, 22829426269, 22723593670, 22617333359, 22510638443, 22403511462, 22295974106,
  22187990599, 22079553797, 21970666191, 21861335210, 21751548648, 21641304075, 21530599022, 21419431012, 21307797526, 21195701117,
  21083139237, 20970104132, 20856593146, 20742608867, 20628148606, 20513220284, 20397810518, 20281900321, 20165497633, 20048599570,
  19931296824, 19813415092, 19695034657, 19576152505, 19456765579, 19336870782, 19216464972, 19095544964, 18974107528, 18852143487,
  18729655424, 18606639968, 18483093698, 18359013144, 18234394782, 18109228847, 17983517907, 17857258277, 17730446228, 17603077948,
  17475143110, 17346644270, 17217577459, 17087938618, 16957723634, 16826928327, 16695548450, 16563579681, 16431010702, 16297843981,
  16164074975, 16029699060, 15894711531, 15759107602, 15622970173, 15486367617, 15349118589, 15211232696, 15072689654, 14933483956,
  14793625383, 14653092841, 14511880530, 14370077560, 14227582732, 14084389858, 13940492654, 13795884677, 13650559362, 13504510025,
  13357746955, 13210245982, 13061999976, 12913001612, 12763261436, 12612753758, 12461470779, 12309423198, 12156584067, 12003002568,
  11848631832, 11693443592, 11537428832, 11380578262, 11222882374, 11064352265, 10904957010, 10744686315, 10583529625, 10421476046,
  10258536874, 10094678079, 9929887789, 9764153799, 9597497833, 9429890722, 9261267065, 9091667390, 8921065203, 8749423369,
  8576767723, 8403038082, 8228269845, 8052388590, 7875415491, 7697321727, 7518086445, 7337693703, 7156119193, 6973337402,
  6789329394, 6604071494, 6417539159, 6229708619, 6040547513, 5850051752, 5658165948, 5464858211, 5270094917, 5073840260,
  4876055968, 4676702176, 4475735236, 4273109620, 4068775876, 3862692432, 3654787285, 3444998477, 3233258801, 3019494531,
  2803624741, 2585560730, 2365203612, 2142447435, 1917160627, 1689201627, 1458407564, 1224587830, 987518471, 746925679,
  502474093, 253736085, 0]

private def c172_m0 : List Nat :=
[0, 193955725, 387319382, 580090961, 772270452, 963857846, 1154853134, 1345256308, 1535067361, 1724286285,
  1912913074, 2100947721, 2288390222, 2475240572, 2661498766, 2847164802, 3032238676, 3216720386, 3400609931, 3583907310,
  3766612523, 3948725570, 4130246453, 4311175173, 4491511733, 4671256136, 4850408386, 5028968488, 5206936447, 5384312269,
  5561095961, 5737287530, 5912886984, 6087894332, 6262309584, 6436132749, 6609363838, 6782002863, 6954049836, 7125504769,
  7296367676, 7466638571, 7636317468, 7805404383, 7973899331, 8141802329, 8309113394, 8475832543, 8641959795, 8807495167,
  8972438679, 9136790351, 9300550202, 9463718254, 9626294527, 9788279043, 9949671823, 10110472891, 10270682269, 10430299980,
  10589326047, 10747760495, 10905603347, 11062854628, 11219514363, 11375582576, 11531059292, 11685944537, 11840238335, 11993940712,
  12147051693, 12299571304, 12451499570, 12602836516, 12753582168, 12903736550, 13053299687, 13202271604, 13350652325, 13498441875,
  13645640276, 13792247553, 13938263728, 14083688823, 14228522861, 14372765862, 14516417848, 14659478838, 14801948851, 14943827906,
  15085116021, 15225813212, 15365919495, 15505434884, 15644359393, 15782693034, 15920435819, 16057587758, 16194148859, 16330119129,
  16465498574, 16600287197, 16734485002, 16868091989, 17001108156, 17133533501, 17265368018, 17396611701, 17527264540, 17657326524,
  17786797638, 17915677866, 18043967190, 18171665587, 18298773033, 18425289501, 18551214961, 18676549378, 18801292716, 18925444935,
  19049005991, 19171975836, 19294354418, 19416141682, 19537337569, 19657942014, 19777954948, 19897376297, 20016205982, 20134443920,
  20252090020, 20369144188, 20485606321, 20601476312, 20716754045, 20831439399, 20945532244, 21059032441, 21171939845, 21284254299,
  21395975656, 21507103778, 21617638535, 21727579806, 21836927479, 21945681454, 22053841639, 22161407950, 22268380309, 22374758646,
  22480542899, 22585733013, 22690328939, 22794330635, 22897738065, 23000551201, 23102770021, 23204394508, 23305424652, 23405860449,
  23505701899, 23604949010, 23703601795, 23801660271, 23899124460, 23995994391, 24092270096, 24187951615, 24283038991, 24377532271,
  24471431508, 24564736758, 24657448082, 24749565544, 24841089212, 24932019158, 25022355458, 25112098190, 25201247437, 25289803284,
  25377765819, 25465135134, 25551911323, 25638094483, 25723684715, 25808682121, 25893086804, 25976898872, 26060118435, 26142745605,
  26224780493, 26306223214, 26387073884, 26467332621, 26546999543, 26626074770, 26704558423, 26782450625, 26859751498, 26936461165,
  27012579751, 27088107380, 27163044177, 27237390267, 27311145776, 27384310828, 27456885548, 27528870061, 27600264491, 27671068961,
  27741283594, 27810908512, 27879943835, 27948389684, 28016246177, 28083513431, 28150191562, 28216280684, 28281780909, 28346692347,
  28411015106, 28474749293, 28537895013, 28600452377, 28662421490, 28723802457, 28784595377, 28844800346, 28904417457, 28963446799,
  29021888457, 29079742514, 29137009050, 29193688139, 29249779851, 29305284251, 29360201398, 29414531347, 29468274147, 29521429842,
  29573998469, 29625980061, 29677374644, 29728182237, 29778402854, 29828036502, 29877083181, 29925542886, 29973415605, 30020701318,
  30067399998, 30113511609, 30159036107, 30203973441, 30248323550, 30292086365, 30335261806, 30377849786, 30419850206, 30461262960,
  30502087929, 30542324985, 30581973990, 30621034794, 30659507236, 30697391142, 30734686328, 30771392595, 30807509734, 30843037520,
  30877975716, 30912324071, 30946082319, 30979250180, 31011827357, 31043813539, 31075208398, 31106011589, 31136222749, 31165841498,
  31194867436, 31223300146, 31251139188, 31278384105, 31305034416, 31331089619, 31356549188, 31381412574, 31405679201, 31429348468,
  31452419747, 31474892380, 31496765680, 31518038930, 31538711378, 31558782239, 31578250690, 31597115871, 31615376881, 31633032775,
  31650082562, 31666525202, 31682359602, 31697584612, 31712199020, 31726201547, 31739590839, 31752365459, 31764523878, 31776064460,
  31786985440, 31797288185, 31806974046, 31816044354, 31824500424, 31832343909, 31839576613, 31846199780, 31852214635, 31857622362,
  31862424151, 31866621175, 31870214589, 31873205531, 31875595095, 31877384382, 31878574477, 31879166447, 31879161339, 31878560158,
  31877363864, 31875573453, 31873189955, 31870214275, 31866647274, 31862489903, 31857743067, 31852407681, 31846484782, 31839975191,
  31832879684, 31825199046, 31816934101, 31808085598, 31798654267, 31788640819, 31778045947, 31766870325, 31755114638, 31742779552,
  31729865685, 31716373635, 31702304011, 31687657405, 31672434449, 31656635696, 31640261583, 31623312592, 31605789186, 31587692351,
  31569022055, 31549778733, 31529962799, 31509574648, 31488614654, 31467083170, 31444980530, 31422307046, 31399062975, 31375248588,
  31350864134, 31325909842, 31300385918, 31274292548, 31247629858, 31220397990, 31192597063, 31164227174, 31135288397, 31105780745,
  31075704247, 31045058907, 31013844708, 30982061606, 30949709536, 30916788407, 30883298103, 30849238444, 30814609265, 30779410376,
  30743641560, 30707302575, 30670393152, 30632913505, 30594864246, 30556244928, 30517055163, 30477294446, 30436962245, 30396058086,
  30354581376, 30312531491, 30269908330, 30226711204, 30182939391, 30138592138, 30093668657, 30048168129, 30002089698, 29955432575,
  29908195835, 29860378515, 29811979617, 29762998210, 29713433217, 29663283524, 29612548086, 29561225705, 29509315478, 29456816235,
  29403726646, 29350045339, 29295770895, 29240901847, 29185436802, 29129374196, 29072712412, 29015449784, 28957584590, 28899115184,
  28840039733, 28780356345, 28720063067, 28659158086, 28597639427, 28535504748, 28472751957, 28409378818, 28345382894, 28280761911,
  28215513259, 28149634549, 28083122973, 28015975863, 27948190398, 27879763653, 27810692627, 27740974195, 27670605101, 27599582000,
  27527901427, 27455559795, 27382553399, 27308878369, 27234530833, 27159506618, 27083801392, 27007410652, 26930329713, 26852553694,
  26774077511, 26694895856, 26615003188, 26534393709, 26453061414, 26370999914, 26288202497, 26204662100, 26120371271, 26035322132,
  25949506334, 25862915003, 25775538700, 25687367276, 25598389817, 25508594527, 25417968569, 25326497880, 25234166886, 25140958153,
  25046851864, 24951824179, 24856412129, 24760614010, 24664428090, 24567852629, 24470947466, 24373739846, 24276135349, 24178132172,
  24079724226, 23980913936, 23881699443, 23782078867, 23682050307, 23581607456, 23480752765, 23379484274, 23277800000, 23175697942,
  23073171555, 22970214208, 22866832945, 22763034892, 22658799437, 22554119722, 22449012295, 22343470263, 22237496166, 22131111694,
  22024281071, 21916997153, 21809262431, 21701084334, 21592450656, 21483358967, 21373806798, 21263791672, 21153311070, 21042367545,
  20930958549, 20819076328, 20706718226, 20593886831, 20480579454, 20366804016, 20252547134, 20137789821, 20022540017, 19906794838,
  19790644976, 19673916128, 19556688577, 19438959309, 19320725267, 19201983354, 19082730428, 18962963304, 18842678752, 18721867595,
  18600532416, 18478669844, 18356276458, 18233348788, 18109883310, 17985870259, 17861312203, 17736205457, 17610546292, 17484330896,
  17357548942, 17230202986, 17102289059, 16973803102, 16844741002, 16715098579, 16584871586, 16454055701, 16322639606, 16190625769,
  16058009647, 15924786616, 15790951971, 15656500926, 15521516381, 15386066709, 15249970565, 15113237556, 14975847398, 14837794584,
  14699088895, 14559709237, 14419649810, 14278999724, 14137657780, 13995617790, 13852873470, 13709418377, 13565245946, 13420349493,
  13274739307, 13128391218, 12981298096, 12833452616, 12684865324, 12535510530, 12385380435, 12234485738, 12082799491, 11930370876,
  11777153024, 11623117668, 11468255792, 11312558106, 11156015102, 10998637877, 10840395506, 10681277695, 10521273889, 10360373194,
  10198586906, 10035880995, 9872243589, 9707662483, 9542159401, 9375705174, 9208234401, 9039787610, 8870338307, 8699849357,
  8528346595, 8355769838, 8182154485, 8007426114, 7831605899, 7654665019, 7476582621, 7297342763, 7116921137, 6935292230,
  6752437106, 6568332090, 6382952639, 6196274983, 6008266761, 5818923884, 5628190964, 5436036111, 5242425701, 5047323928,
  4850692520, 4652491612, 4452677556, 4251204824, 4048023964, 3843093404, 3636341141, 3427705217, 3217118425, 3004507039,
  2789790133, 2572879006, 2353674772, 2132071479, 1907937555, 1681131439, 1451490260, 1218823410, 982906935, 743467027,
  500168325, 252583201, 0]

private def c172_out : List Nat :=
[0, 193947338, 387302632, 580065871, 772237046, 963816147, 1154803166, 1345198095, 1535000927, 1724211654,
  1912830270, 2100856770, 2288291148, 2475133400, 2661383521, 2847041508, 3032107359, 3216581072, 3400462645, 3583752078,
  3766449370, 3948554522, 4130067536, 4310988413, 4491317156, 4671053769, 4850198255, 5028750619, 5206710867, 5384079005,
  5560855040, 5737038979, 5912630830, 6087630603, 6262038306, 6435853950, 6609077546, 6781709106, 6953748641, 7125196165,
  7296051691, 7466315233, 7635986805, 7805066423, 7973554103, 8141449861, 8308753715, 8475465682, 8641585780, 8807114028,
  8972050445, 9136395050, 9300147864, 9463308908, 9625878202, 9787855769, 9949241630, 10110035808, 10270238326, 10429849207,
  10588868474, 10747296152, 10905132264, 11062376835, 11219029890, 11375091454, 11530561551, 11685440207, 11839727448, 11993423298,
  12146527783, 12299040929, 12450962761, 12602293304, 12753032583, 12903180624, 13052737451, 13201703089, 13350077563, 13497860896,
  13645053113, 13791654237, 13937664290, 14083083296, 14227911276, 14372148251, 14515794242, 14658849269, 14801313352, 14943186509,
  15084468757, 15225160114, 15365260595, 15504770214, 15643688986, 15782016922, 15919754034, 16056900332, 16193455825, 16329420520,
  16464794422, 16599577536, 16733769864, 16867371406, 17000382162, 17132802128, 17264631300, 17395869670, 17526517229, 17656573966,
  17786039866, 17914914914, 18043199090, 18170892373, 18297994738, 18424506158, 18550426603, 18675756039, 18800494430, 18924641735,
  19048197910, 19171162907, 19293536675, 19415319159, 19536510299, 19657110030, 19777118284, 19896534987, 20015360060, 20133593419,
  20251234974, 20368284630, 20484742286, 20600607833, 20715881157, 20830562135, 20944650638, 21058146527, 21171049657, 21283359871,
  21395077022, 21506200972, 21616731591, 21726668757, 21836012359, 21944762298, 22052918481, 22160480823, 22267449247, 22373823684,
  22479604071, 22584790352, 22689382479, 22793380410, 22896784110, 22999593550, 23101808708, 23203429567, 23304456117, 23404888354,
  23504726279, 23603969899, 23702619226, 23800674278, 23898135077, 23995001652, 24091274035, 24186952266, 24282036388, 24376526448,
  24470422499, 24563724597, 24656432802, 24748547179, 24840067796, 24930994725, 25021328042, 25111067825, 25200214156, 25288767121,
  25376726808, 25464093308, 25550866716, 25637047129, 25722634647, 25807629372, 25892031408, 25975840862, 26059057845, 26141682468,
  26223714843, 26305155085, 26386003309, 26466259632, 26545924174, 26624997054, 26703478394, 26781368315, 26858666940, 26935374393,
  27011490797, 27087016277, 27161950959, 27236294967, 27310048426, 27383211461, 27455784197, 27527766758, 27599159269, 27669961853,
  27740174632, 27809797728, 27878831262, 27947275354, 28015130123, 28082395685, 28149072157, 28215159652, 28280658282, 28345568157,
  28409889385, 28473622072, 28536766325, 28599322253, 28661289963, 28722669558, 28783461138, 28843664799, 28903280633, 28962308730,
  29020749174, 29078602049, 29135867434, 29192545404, 29248636028, 29304139371, 29359055493, 29413384448, 29467126285, 29520281047,
  29572848773, 29624829494, 29676223237, 29727030021, 29777249860, 29826882760, 29875928722, 29924387740, 29972259802, 30019544889,
  30066242973, 30112354018, 30157877981, 30202814810, 30247164444, 30290926813, 30334101839, 30376689433, 30418689498, 30460101926,
  30500926599, 30541163389, 30580812157, 30619872753, 30658345016, 30696228773, 30733523839, 30770230016, 30806347093, 30841874846,
  30876813039, 30911161420, 30944919723, 30978087667, 31010664956, 31042651279, 31074046307, 31104849695, 31135061081, 31164680084,
  31193706305, 31222139326, 31249978707, 31277223991, 31303874697, 31329930323, 31355390343, 31380254207, 31404521341, 31428191142,
  31451262982, 31473736204, 31495610121, 31516884015, 31537557134, 31557628693, 31577097870, 31595963804, 31614225594, 31631882294,
  31648932914, 31665376414, 31681211701, 31696437625, 31711052973, 31725056466, 31738446751, 31751222390, 31763381854, 31774923508,
  31785845586, 31796149456, 31805836467, 31814907951, 31823365222, 31831209934, 31838443890, 31845068333, 31851084490, 31856493543,
  31861296683, 31865495083, 31869089897, 31872082263, 31874473275, 31876264035, 31877455627, 31878049116, 31878045552, 31877445938,
  31876251234, 31874462436, 31872080574, 31869106553, 31865541234, 31861385567, 31856640458, 31851306821, 31845385693, 31838877895,
  31831784203, 31824105402, 31815842316, 31806995694, 31797566265, 31787554740, 31776961812, 31765788155, 31754034454, 31741701376,
  31728789537, 31715299535, 31701231980, 31686587463, 31671366617, 31655569993, 31639198030, 31622251209, 31604729992, 31586635366,
  31567967299, 31548726225, 31528912559, 31508526695, 31487569006, 31466039847, 31443939550, 31421268428, 31398026738, 31374214750,
  31349832714, 31324880858, 31299359388, 31273268490, 31246608290, 31219378930, 31191580529, 31163213183, 31134276967, 31104771894,
  31074697992, 31044055266, 31012843697, 30981063243, 30948713837, 30915795389, 30882307783, 30848250839, 30813624392, 30778428250,
  30742662198, 30706325993, 30669419366, 30631942532, 30593896102, 30555279629, 30516092725, 30476334885, 30436005576, 30395104324,
  30353630537, 30311583591, 30268963384, 30225769227, 30182000398, 30137656144, 30092735677, 30047238177, 30001162790, 29954508726,
  29907275059, 29859460827, 29811065031, 29762086740, 29712524878, 29662378330, 29611646050, 29560326842, 29508419802, 29455923759,
  29402837385, 29349159306, 29294888103, 29240022310, 29184560534, 29128501209, 29071842721, 29014583401, 28956721528, 28898255457,
  28839183354, 28779503326, 28719213422, 28658311827, 28596796567, 28534665300, 28471915933, 28408546231, 28344553756, 28279936234,
  28214691056, 28148815832, 28082307754, 28015164154, 27947382211, 27878958999, 27809891518, 27740176643, 27669811118, 27598791597,
  27527114616, 27454776587, 27381773806, 27308102402, 27233758503, 27158737937, 27083036371, 27006649302, 26929572045, 26851799719,
  26773327240, 26694149300, 26614260357, 26533654614, 26452326066, 26370268323, 26287474674, 26203938055, 26119651015, 26034605675,
  25948793687, 25862206176, 25774833703, 25686666118, 25597692509, 25507901078, 25417278990, 25325812180, 25233485075, 25140280242,
  25046177862, 24951154095, 24855745964, 24759951763, 24663769761, 24567198218, 24470296973, 24373093272, 24275492694, 24177493436,
  24079089409, 23980283038, 23881072464, 23781455807, 23681431166, 23580992234, 23480141462, 23378876889, 23277196534, 23175098395,
  23072575926, 22969622498, 22866245153, 22762451018, 22658219482, 22553543686, 22448440177, 22342902064, 22236931886, 22130551332,
  22023724627, 21916444627, 21808713824, 21700539645, 21591909885, 21482822114, 21373273864, 21263262657, 21152785973, 21041846367,
  20930441289, 20818562986, 20706208802, 20593381325, 20480077867, 20366306347, 20252053384, 20137299990, 20022054105, 19906312844,
  19790166901, 19673441972, 19556218340, 19438492990, 19320262867, 19201524872, 19082275864, 18962512658, 18842232025, 18721424786,
  18600093526, 18478234873, 18355845406, 18232921655, 18109460096, 17985450963, 17860896826, 17735793999, 17610138753, 17483927275,
  17357149240, 17229807203, 17101897195, 16973415157, 16844356976, 16714718472, 16584495397, 16453683431, 16322271255, 16190261337,
  16057649134, 15924430022, 15790599296, 15656152169, 15521171542, 15385725788, 15249633563, 15112904473, 14975518233, 14837469338,
  14698767568, 14559391828, 14419336319, 14278690152, 14137352126, 13995316054, 13852575653, 13709124478, 13564955966, 13420063432,
  13274457165, 13128112995, 12981023792, 12833182230, 12684598856, 12535247981, 12385121805, 12234231027, 12082548699, 11930124003,
  11776910070, 11622878633, 11468020676, 11312326909, 11155787823, 10998414516, 10840176064, 10681062172, 10521062285, 10360165509,
  10198383140, 10035681148, 9872047661, 9707470473, 9541971309, 9375521001, 9208054146, 9039611273, 8870165889, 8699680857,
  8528182014, 8355609176, 8181997742, 8007273290, 7831456994, 7654520033, 7476441554, 7297205614, 7116787907, 6935162918,
  6752311712, 6568210614, 6382835082, 6196161344, 6008157040, 5818818081, 5628089080, 5435938146, 5242331655, 5047233801,
  4850606312, 4652409322, 4452599184, 4251130370, 4047953429, 3843026788, 3636278443, 3427646438, 3217063565, 3004456098,
  2789743111, 2572835903, 2353635587, 2132036213, 1907906208, 1681104010, 1451466750, 1218803818, 982891262, 743455272,
  500160488, 252579282, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 652 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 522 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105821022 106641340 1000000 tailC_130_1024 522 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 374036232596 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    374036232596 * 820318 ^ 120 ≤ 18 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 18 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 652, (runPrimalTours 652 130 1024 120 (gsInitList180 652)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 652) (b := 130) (epsP := 1024) (s_sub_b := 522) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105821022) (bp := 106641340) (p := 820318) (q := 1000000)
    (D := 1000000000) (A := 374036232596) (B := 18) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 652 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 482) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 652 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 481) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 652 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 480) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 652 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 480) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 652 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 652 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 652 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 652 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 652 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 652 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 652 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 652 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 193941976 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 652 W14_D_FIN W14_EPS_172 (runCone 652 w14OuterCone c172_out) = 193941976 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 193941976 D24 (3237341 * 3237341) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 652 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 652 652 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 652 652 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 652, (gsSchedUQ24_180 652 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 652 w14OuterStages = (runPrimalTours 652 172 W14_EPS_172 16 (runPrimalTours 652 171 W14_EPS_172 3 (runPrimalTours 652 170 W14_EPS_172 9 (runPrimalTours 652 130 W14_EPS_PRE 120 (gsInitList180 652))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 652 w14OuterStages = (runPrimalTours 652 172 44000 16 (runPrimalTours 652 171 44000 3 (runPrimalTours 652 170 44000 9 (runPrimalTours 652 130 1024 120 (gsInitList180 652))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 652, (runPrimalTours 652 170 44000 9 (runPrimalTours 652 130 1024 120 (gsInitList180 652))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 652, (runPrimalTours 652 171 44000 3 (runPrimalTours 652 170 44000 9 (runPrimalTours 652 130 1024 120 (gsInitList180 652)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 652 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 652) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 652) (le_refl 652)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 652) (le_refl 652)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 193941976 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 652 W14_D_FIN W14_EPS_172
            (runCone 652 w14OuterCone (gsSchedUQ24_180 652 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 652 W14_D_FIN W14_EPS_172 (runCone 652 w14OuterCone c172_out) := hmono_n
      _ = 193941976 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((193941976 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3237341 * 3237341 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
