import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 606` Hermite Multiplier (`gamma = 2163300 / 10000 = 216.330000`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x4 -> 171x3 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `180415440` (`gamma_exact = 216.328721 <= 216.330000`).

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
def W14_GAMMA_NUM : Nat := 2163300
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 19 W14_EPS_172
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
[0, 1528162240, 3051272704, 4569331392, 6082338304, 7590293440, 9093196800, 10591048384, 12083848192, 13571596224,
  15054292480, 16531936960, 18004529664, 19472070592, 20934559744, 22391997120, 23844382720, 25291716544, 26733998592, 28171228864,
  29603407360, 31030534080, 32452609024, 33869632192, 35281603584, 36688523200, 38090391040, 39487207104, 40878971392, 42265683904,
  43647344640, 45023953600, 46395510784, 47762016192, 49123469824, 50479871680, 51831221760, 53177520064, 54518766592, 55854961344,
  57186104320, 58512195520, 59833234944, 61149222592, 62460158464, 63766042560, 65066874880, 66362655424, 67653384192, 68939061184,
  70219686400, 71495259840, 72765781504, 74031251392, 75291669504, 76547035840, 77797350400, 79042613184, 80282824192, 81517983424,
  82748090880, 83973146560, 85193150464, 86408102592, 87618002944, 88822851520, 90022648320, 91217393344, 92407086592, 93591728064,
  94771317760, 95945855680, 97115341824, 98279776192, 99439158784, 100593489600, 101742768640, 102886995904, 104026171392, 105160295104,
  106289367040, 107413387200, 108532355584, 109646272192, 110755137024, 111858950080, 112957711360, 114051420864, 115140078592, 116223684544,
  117302238720, 118375741120, 119444191744, 120507590592, 121565937664, 122619232960, 123667476480, 124710668224, 125748808192, 126781896384,
  127809932800, 128832917440, 129850850304, 130863731392, 131871560704, 132874338240, 133872064000, 134864737984, 135852360192, 136834930624,
  137812449280, 138784916160, 139752331264, 140714694592, 141672006144, 142624265920, 143571473920, 144513630144, 145450734592, 146382787264,
  147309788160, 148231737280, 149148634624, 150060480192, 150967273984, 151869016000, 152765706240, 153657344704, 154543931392, 155425466304,
  156301949440, 157173380800, 158039760384, 158901088192, 159757364224, 160608588480, 161454760960, 162295881664, 163131950592, 163962967744,
  164788933120, 165609846720, 166425708544, 167236518592, 168042276864, 168842983360, 169638638080, 170429241024, 171214792192, 171995291584,
  172770739200, 173541135040, 174306479104, 175066771392, 175822011904, 176572200640, 177317337600, 178057422784, 178792456192, 179522437824,
  180247367680, 180967245760, 181682072064, 182391846592, 183096569344, 183796240320, 184490859520, 185180426944, 185864942592, 186544406464,
  187218818560, 187888178880, 188552487424, 189211744192, 189865949184, 190515102400, 191159203840, 191798253504, 192432251392, 193061197504,
  193685091840, 194303934400, 194917725184, 195526464192, 196130151424, 196728786880, 197322370560, 197910902464, 198494382592, 199072810944,
  199646187520, 200214512320, 200777785344, 201336006592, 201889176064, 202437293760, 202980359680, 203518373824, 204051336192, 204579246784,
  205102105600, 205619912640, 206132667904, 206640371392, 207143023104, 207640623040, 208133171200, 208620667584, 209103112192, 209580505024,
  210052846080, 210520135360, 210982372864, 211439558592, 211891692544, 212338774720, 212780805120, 213217783744, 213649710592, 214076585664,
  214498408960, 214915180480, 215326900224, 215733568192, 216135184384, 216531748800, 216923261440, 217309722304, 217691131392, 218067488704,
  218438794240, 218805048000, 219166249984, 219522400192, 219873498624, 220219545280, 220560540160, 220896483264, 221227374592, 221553214144,
  221874001920, 222189737920, 222500422144, 222806054592, 223106635264, 223402164160, 223692641280, 223978066624, 224258440192, 224533761984,
  224804032000, 225069250240, 225329416704, 225584531392, 225834594304, 226079605440, 226319564800, 226554472384, 226784328192, 227009132224,
  227228884480, 227443584960, 227653233664, 227857830592, 228057375744, 228251869120, 228441310720, 228625700544, 228805038592, 228979324864,
  229148559360, 229312742080, 229471873024, 229625952192, 229774979584, 229918955200, 230057879040, 230191751104, 230320571392, 230444339904,
  230563056640, 230676721600, 230785334784, 230888896192, 230987405824, 231080863680, 231169269760, 231252624064, 231330926592, 231404177344,
  231472376320, 231535523520, 231593618944, 231646662592, 231694654464, 231737594560, 231775482880, 231808319424, 231836104192, 231858837184,
  231876518400, 231889147840, 231896725504, 231899251392, 231896725504, 231889147840, 231876518400, 231858837184, 231836104192, 231808319424,
  231775482880, 231737594560, 231694654464, 231646662592, 231593618944, 231535523520, 231472376320, 231404177344, 231330926592, 231252624064,
  231169269760, 231080863680, 230987405824, 230888896192, 230785334784, 230676721600, 230563056640, 230444339904, 230320571392, 230191751104,
  230057879040, 229918955200, 229774979584, 229625952192, 229471873024, 229312742080, 229148559360, 228979324864, 228805038592, 228625700544,
  228441310720, 228251869120, 228057375744, 227857830592, 227653233664, 227443584960, 227228884480, 227009132224, 226784328192, 226554472384,
  226319564800, 226079605440, 225834594304, 225584531392, 225329416704, 225069250240, 224804032000, 224533761984, 224258440192, 223978066624,
  223692641280, 223402164160, 223106635264, 222806054592, 222500422144, 222189737920, 221874001920, 221553214144, 221227374592, 220896483264,
  220560540160, 220219545280, 219873498624, 219522400192, 219166249984, 218805048000, 218438794240, 218067488704, 217691131392, 217309722304,
  216923261440, 216531748800, 216135184384, 215733568192, 215326900224, 214915180480, 214498408960, 214076585664, 213649710592, 213217783744,
  212780805120, 212338774720, 211891692544, 211439558592, 210982372864, 210520135360, 210052846080, 209580505024, 209103112192, 208620667584,
  208133171200, 207640623040, 207143023104, 206640371392, 206132667904, 205619912640, 205102105600, 204579246784, 204051336192, 203518373824,
  202980359680, 202437293760, 201889176064, 201336006592, 200777785344, 200214512320, 199646187520, 199072810944, 198494382592, 197910902464,
  197322370560, 196728786880, 196130151424, 195526464192, 194917725184, 194303934400, 193685091840, 193061197504, 192432251392, 191798253504,
  191159203840, 190515102400, 189865949184, 189211744192, 188552487424, 187888178880, 187218818560, 186544406464, 185864942592, 185180426944,
  184490859520, 183796240320, 183096569344, 182391846592, 181682072064, 180967245760, 180247367680, 179522437824, 178792456192, 178057422784,
  177317337600, 176572200640, 175822011904, 175066771392, 174306479104, 173541135040, 172770739200, 171995291584, 171214792192, 170429241024,
  169638638080, 168842983360, 168042276864, 167236518592, 166425708544, 165609846720, 164788933120, 163962967744, 163131950592, 162295881664,
  161454760960, 160608588480, 159757364224, 158901088192, 158039760384, 157173380800, 156301949440, 155425466304, 154543931392, 153657344704,
  152765706240, 151869016000, 150967273984, 150060480192, 149148634624, 148231737280, 147309788160, 146382787264, 145450734592, 144513630144,
  143571473920, 142624265920, 141672006144, 140714694592, 139752331264, 138784916160, 137812449280, 136834930624, 135852360192, 134864737984,
  133872064000, 132874338240, 131871560704, 130863731392, 129850850304, 128832917440, 127809932800, 126781896384, 125748808192, 124710668224,
  123667476480, 122619232960, 121565937664, 120507590592, 119444191744, 118375741120, 117302238720, 116223684544, 115140078592, 114051420864,
  112957711360, 111858950080, 110755137024, 109646272192, 108532355584, 107413387200, 106289367040, 105160295104, 104026171392, 102886995904,
  101742768640, 100593489600, 99439158784, 98279776192, 97115341824, 95945855680, 94771317760, 93591728064, 92407086592, 91217393344,
  90022648320, 88822851520, 87618002944, 86408102592, 85193150464, 83973146560, 82748090880, 81517983424, 80282824192, 79042613184,
  77797350400, 76547035840, 75291669504, 74031251392, 72765781504, 71495259840, 70219686400, 68939061184, 67653384192, 66362655424,
  65066874880, 63766042560, 62460158464, 61149222592, 59833234944, 58512195520, 57186104320, 55854961344, 54518766592, 53177520064,
  51831221760, 50479871680, 49123469824, 47762016192, 46395510784, 45023953600, 43647344640, 42265683904, 40878971392, 39487207104,
  38090391040, 36688523200, 35281603584, 33869632192, 32452609024, 31030534080, 29603407360, 28171228864, 26733998592, 25291716544,
  23844382720, 22391997120, 20934559744, 19472070592, 18004529664, 16531936960, 15054292480, 13571596224, 12083848192, 10591048384,
  9093196800, 7590293440, 6082338304, 4569331392, 3051272704, 1528162240, 0]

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
[0, 218592439, 436465334, 653618681, 870052477, 1085766719, 1300761404, 1515036529, 1728592092, 1941428090,
  2153544521, 2364941382, 2575618671, 2785576387, 2994814527, 3203333090, 3411132075, 3618211480, 3824571304, 4030211547,
  4235132208, 4439333287, 4642814783, 4845576697, 5047619029, 5248941779, 5449544949, 5649428540, 5848592553, 6047036990,
  6244761853, 6441767144, 6638052866, 6833619022, 7028465614, 7222592646, 7416000122, 7608688046, 7800656422, 7991905254,
  8182434547, 8372244307, 8561334538, 8749705246, 8937356437, 9124288117, 9310500292, 9495992969, 9680766154, 9864819855,
  10048154078, 10230768831, 10412664121, 10593839956, 10774296343, 10954033290, 11133050805, 11311348897, 11488927573, 11665786841,
  11841926710, 12017347187, 12192048281, 12366029999, 12539292349, 12711835339, 12883658977, 13054763270, 13225148225, 13394813849,
  13563760149, 13731987131, 13899494800, 14066283162, 14232352222, 14397701985, 14562332454, 14726243632, 14889435522, 15051908125,
  15213661442, 15374695473, 15535010218, 15694605674, 15853481837, 16011638704, 16169076268, 16325794523, 16481793460, 16637073068,
  16791633336, 16945474250, 17098595795, 17250997954, 17402680710, 17553644044, 17703887937, 17853412368, 18002217317, 18150302762,
  18297668681, 18444315052, 18590241853, 18735449061, 18879936654, 19023704609, 19166752905, 19309081519, 19450690430, 19591579616,
  19731749057, 19871198734, 20009928626, 20147938715, 20285228984, 20421799415, 20557649992, 20692780701, 20827191527, 20960882457,
  21093853480, 21226104585, 21357635762, 21488447003, 21618538301, 21747909650, 21876561046, 22004492486, 22131703968, 22258195491,
  22383967057, 22509018669, 22633350330, 22756962046, 22879853824, 23002025673, 23123477603, 23244209626, 23364221755, 23483514004,
  23602086390, 23719938930, 23837071644, 23953484552, 24069177676, 24184151039, 24298404665, 24411938581, 24524752813, 24636847390,
  24748222341, 24858877697, 24968813489, 25078029750, 25186526514, 25294303815, 25401361688, 25507700170, 25613319297, 25718219107,
  25822399638, 25925860928, 26028603016, 26130625942, 26231929746, 26332514467, 26432380145, 26531526820, 26629954532, 26727663321,
  26824653226, 26920924286, 27016476539, 27111310023, 27205424775, 27298820831, 27391498227, 27483456997, 27574697173, 27665218787,
  27755021870, 27844106449, 27932472551, 28020120200, 28107049419, 28193260229, 28278752646, 28363526686, 28447582361, 28530919680,
  28613538650, 28695439272, 28776621546, 28857085467, 28936831026, 29015858209, 29094166999, 29171757373, 29248629304, 29324782758,
  29400217696, 29474934074, 29548931841, 29622210938, 29694771301, 29766612858, 29837735529, 29908139226, 29977823851, 30046789299,
  30115035453, 30182562187, 30249369364, 30315456835, 30380824438, 30445471999, 30509399329, 30572606225, 30635092465, 30696857812,
  30757902045, 30818224963, 30877826380, 30936706129, 30994864057, 31052300027, 31109013923, 31165005640, 31220275087, 31274822188,
  31328646880, 31381749116, 31434128860, 31485786090, 31536720795, 31586932978, 31636422653, 31685189844, 31733234588, 31780556931,
  31827156930, 31873034652, 31918190172, 31962623575, 32006334955, 32049324414, 32091592062, 32133138017, 32173962403, 32214065352,
  32253447002, 32292107498, 32330046990, 32367265635, 32403763593, 32439541030, 32474598116, 32508935025, 32542551936, 32575449029,
  32607626495, 32639084535, 32669823353, 32699843154, 32729144143, 32757726526, 32785590509, 32812736298, 32839164099, 32864874121,
  32889866572, 32914141657, 32937699581, 32960540544, 32982664744, 33004072375, 33024763629, 33044738694, 33063997752, 33082540981,
  33100368555, 33117480642, 33133877404, 33149558997, 33164525571, 33178777272, 33192314239, 33205136604, 33217244488, 33228638006,
  33239317261, 33249282348, 33258533353, 33267070350, 33274893402, 33282002560, 33288397864, 33294079342, 33299047008, 33303300863,
  33306840895, 33309667078, 33311779370, 33313177712, 33313862031, 33313832235, 33313088215, 33311629844, 33309456976, 33306569446,
  33302967067, 33298649632, 33293616912, 33287868655, 33281404586, 33274224405, 33266327787, 33257714379, 33248383801, 33238335646,
  33227569475, 33216084820, 33203881182, 33190958026, 33177314783, 33162950847, 33147865573, 33132058277, 33115528232, 33098274666,
  33080296763, 33061593657, 33042164431, 33022008114, 33001123678, 32979510033, 32957166026, 32934090434, 32910281962, 32885739235,
  32860460793, 32834445086, 32807690462, 32780195160, 32751957299, 32722974861, 32693245678, 32662767405, 32631537487, 32599558048,
  32566831255, 32533359156, 32499143637, 32464186632, 32428490036, 32392056428, 32354887026, 32316983657, 32278348110, 32238982137,
  32198887453, 32158065735, 32116518624, 32074247722, 32031254548, 31987540631, 31943107461, 31897956490, 31852089133, 31805506767,
  31758210683, 31710202181, 31661482525, 31612052938, 31561914606, 31511068626, 31459516106, 31407258115, 31354295683, 31300629801,
  31246261419, 31191191447, 31135420756, 31078950122, 31021780335, 30963912144, 30905346256, 30846083337, 30786124011, 30725469534,
  30664121680, 30602080814, 30539347371, 30475921627, 30411803815, 30346994240, 30281493043, 30215300319, 30148416849, 30080842627,
  30012577602, 29943621675, 29873974696, 29803636468, 29732606744, 29660885357, 29588471955, 29515366136, 29441567443, 29367075505,
  29291889755, 29216009571, 29139434418, 29062163559, 28984196640, 28905532949, 28826171564, 28746111498, 28665351702, 28583891062,
  28501728558, 28418862939, 28335292886, 28251017008, 28166033841, 28080342020, 27993939929, 27906825872, 27818998074, 27730454939,
  27641194661, 27551214943, 27460513819, 27369089133, 27276938462, 27184059600, 27090449894, 26996106985, 26901027960, 26805210091,
  26708650449, 26611345969, 26513293485, 26414489671, 26314931028, 26214613941, 26113534640, 26011689195, 25909073524, 25805683329,
  25701514313, 25596561786, 25490820850, 25384286386, 25276953040, 25168815205, 25059867012, 24950102301, 24839514611, 24728097149,
  24615842858, 24502744182, 24388793147, 24273981324, 24158299785, 24041739049, 23924289029, 23805938955, 23686677330, 23566491736,
  23445368767, 23323293872, 23200251154, 23076223127, 22951190350, 22825130979, 22698020103, 22569828026, 22441160300, 22312024849,
  22182408292, 22052291646, 21921682852, 21790579030, 21659070874, 21526984085, 21394398948, 21261312452, 21127721543, 20993623127,
  20859014065, 20723891176, 20588251233, 20452085061, 20315395248, 20178178426, 20040431177, 19902150035, 19763331479, 19623965747,
  19484055412, 19343596793, 19202586164, 19061019717, 18918887130, 18776190962, 18632927249, 18489091935, 18344680912, 18199690005,
  18054114970, 17907951492, 17761188256, 17613827735, 17465865391, 17317296606, 17168116679, 17018320828, 16867991961, 16717198455,
  16565758971, 16413683122, 16260950629, 16107555992, 15953508998, 15798788559, 15643388881, 15487399081, 15330717967, 15173339358,
  15015256978, 14856464390, 14696955038, 14536722244, 14375776306, 14214093062, 14051665390, 13888485973, 13724565367, 13559877892,
  13394415757, 13228189671, 13061172696, 12893414025, 12724866799, 12555502762, 12385312909, 12214287963, 12042418427, 11869715411,
  11696148003, 11521705923, 11346378629, 11170155242, 10993047072, 10815020106, 10636062488, 10456162029, 10275340471, 10093568663,
  9910781223, 9727018700, 9542254620, 9356451869, 9169636307, 8981747772, 8792821690, 8602783664, 8411654896, 8219406594,
  8026017935, 7831473010, 7635747545, 7438816062, 7240659665, 7041254719, 6840576724, 6638601956, 6435298105, 6230661133,
  6024635710, 5817190007, 5608290466, 5397901353, 5185984473, 4972500046, 4757404518, 4540652463, 4322194542, 4101989308,
  3879964899, 3656059515, 3430206128, 3202331217, 2972354092, 2740186327, 2505729361, 2268877634, 2029500051, 1787455648,
  1542582321, 1294690486, 1043557621, 788912066, 530422042, 267667084, 0]

private def eVec130 : List Nat :=
[0, 7219117, 14420876, 21605116, 28771678, 35920400, 43051126, 50163697, 57257957, 64333749,
  71390918, 78429311, 85448774, 92449155, 99430303, 106392066, 113334296, 120256844, 127159562, 134042303,
  140904921, 147747272, 154569210, 161370594, 168151281, 174911129, 181649999, 188367750, 195064245, 201739345,
  208392914, 215024817, 221634919, 228223085, 234789183, 241333082, 247854649, 254353755, 260830272, 267284070,
  273715023, 280123004, 286507889, 292869552, 299207871, 305522722, 311813985, 318081539, 324325265, 330545043,
  336740756, 342912288, 349059522, 355182345, 361280641, 367354299, 373403206, 379427251, 385426324, 391400317,
  397349121, 403272629, 409170735, 415043333, 420890320, 426711592, 432507047, 438276584, 444020101, 449737500,
  455428681, 461093548, 466732004, 472343953, 477929300, 483487952, 489019816, 494524800, 500002812, 505453764,
  510877566, 516274130, 521643369, 526985196, 532299527, 537586277, 542845362, 548076701, 553280212, 558455814,
  563603427, 568722973, 573814375, 578877555, 583912438, 588918948, 593897012, 598846556, 603767510, 608659801,
  613523360, 618358118, 623164006, 627940958, 632688908, 637407790, 642097539, 646758094, 651389392, 655991372,
  660563974, 665107138, 669620807, 674104922, 678559430, 682984273, 687379398, 691744752, 696080282, 700385939,
  704661670, 708907428, 713123165, 717308832, 721464385, 725589777, 729684965, 733749906, 737784558, 741788879,
  745762829, 749706370, 753619462, 757502069, 761354155, 765175685, 768966623, 772726938, 776456596, 780155566,
  783823819, 787461324, 791068053, 794643979, 798189075, 801703316, 805186677, 808639135, 812060666, 815451250,
  818810864, 822139490, 825437108, 828703701, 831939250, 835143741, 838317157, 841459484, 844570709, 847650820,
  850699804, 853717651, 856704350, 859659894, 862584273, 865477481, 868339510, 871170357, 873970015, 876738481,
  879475752, 882181827, 884856703, 887500380, 890112859, 892694141, 895244228, 897763123, 900250829, 902707352,
  905132695, 907526866, 909889872, 912221719, 914522416, 916791973, 919030400, 921237707, 923413906, 925559009,
  927673029, 929755980, 931807876, 933828733, 935818567, 937777394, 939705232, 941602098, 943468012, 945302994,
  947107062, 948880240, 950622547, 952334006, 954014640, 955664474, 957283530, 958871834, 960429412, 961956290,
  963452495, 964918054, 966352995, 967757348, 969131141, 970474404, 971787169, 973069467, 974321328, 975542787,
  976733875, 977894630, 979025085, 980125280, 981195253, 982235043, 983244693, 984224243, 985173738, 986093222,
  986982740, 987842339, 988672067, 989471972, 990242105, 990982516, 991693257, 992374380, 993025939, 993647989,
  994240586, 994803784, 995337643, 995842219, 996317573, 996763763, 997180850, 997568896, 997927962, 998258112,
  998559410, 998831919, 999075706, 999290834, 999477372, 999635387, 999764945, 999866116, 999938969, 999983574,
  1000000000, 999988319, 999948602, 999880922, 999785350, 999661960, 999510826, 999332022, 999125623, 998891703,
  998630339, 998341606, 998025581, 997682341, 997311964, 996914527, 996490109, 996038788, 995560643, 995055754,
  994524201, 993966063, 993381421, 992770357, 992132950, 991469283, 990779438, 990063496, 989321539, 988553652,
  987759915, 986940413, 986095229, 985224446, 984328148, 983406420, 982459346, 981487011, 980489498, 979466893,
  978419282, 977346748, 976249379, 975127259, 973980474, 972809110, 971613253, 970392990, 969148406, 967879588,
  966586622, 965269596, 963928596, 962563708, 961175020, 959762618, 958326590, 956867022, 955384002, 953877617,
  952347955, 950795102, 949219146, 947620175, 945998275, 944353534, 942686039, 940995879, 939283139, 937547909,
  935790275, 934010324, 932208144, 930383822, 928537447, 926669103, 924778881, 922866865, 920933144, 918977805,
  917000934, 915002619, 912982947, 910942004, 908879877, 906796654, 904692420, 902567262, 900421267, 898254595,
  896067404, 893859854, 891632100, 889384298, 887116602, 884829165, 882522139, 880195674, 877849921, 875485027,
  873101140, 870698406, 868276970, 865836975, 863378565, 860901881, 858407064, 855894253, 853363586, 850815201,
  848249235, 845665822, 843065097, 840447192, 837812241, 835160374, 832491721, 829806411, 827104573, 824386334,
  821651819, 818901154, 816134464, 813351871, 810553498, 807739466, 804909896, 802064906, 799204617, 796329146,
  793438608, 790533121, 787612799, 784677756, 781728106, 778763960, 775785431, 772792629, 769785664, 766764645,
  763729679, 760680875, 757618338, 754542175, 751452489, 748349386, 745232968, 742103338, 738960597, 735804846,
  732636185, 729454715, 726260532, 723053735, 719834421, 716602686, 713358626, 710102336, 706833909, 703553440,
  700261020, 696956741, 693640696, 690312973, 686973664, 683622857, 680260641, 676887103, 673502331, 670106411,
  666699428, 663281469, 659852616, 656412955, 652962568, 649501537, 646029946, 642547874, 639055402, 635552611,
  632039580, 628516387, 624983111, 621439829, 617886619, 614323556, 610750717, 607168177, 603576009, 599974289,
  596363090, 592742485, 589112545, 585473344, 581824951, 578167439, 574500876, 570825333, 567140879, 563447582,
  559745510, 556034731, 552315312, 548587319, 544850818, 541105874, 537352554, 533590920, 529821037, 526042968,
  522256777, 518462525, 514660276, 510850089, 507032028, 503206151, 499372519, 495531192, 491689865, 487848538,
  484007211, 480165884, 476324557, 472483230, 468641903, 464800576, 460959249, 457117922, 453276595, 449435268,
  445593941, 441752614, 437911287, 434069960, 430228633, 426387306, 422545979, 418704652, 414863325, 411021998,
  407180671, 403339344, 399498017, 395656690, 391815363, 387974036, 384132709, 380291382, 376450055, 372608728,
  368767401, 364926074, 361084747, 357243420, 353402093, 349560766, 345719439, 341878112, 338036785, 334195458,
  330354131, 326512804, 322671477, 318830150, 314988823, 311147496, 307306169, 303464842, 299623515, 295782188,
  291940861, 288099534, 284258207, 280416880, 276575553, 272734226, 268892899, 265051572, 261210245, 257368918,
  253527591, 249686264, 245844937, 242003610, 238162283, 234320956, 230479629, 226638302, 222796975, 218955648,
  215114321, 211272994, 207431667, 203590340, 199749013, 195907686, 192066359, 188225032, 184383705, 180542378,
  176701051, 172859724, 169018397, 165177070, 161335743, 157494416, 153653089, 149811762, 145970435, 142129108,
  138287781, 134446454, 130605127, 126763800, 122922473, 119081146, 115239819, 111398492, 107557165, 103715838,
  99874511, 96033184, 92191857, 88350530, 84509203, 80667876, 76826549, 72985222, 69143895, 65302568,
  61461241, 57619914, 53778587, 49937260, 46095933, 42254606, 38413279, 34571952, 30730624, 26889296,
  23047968, 19206640, 15365312, 11523984, 7682656, 3841328, 0]

private def u130 : List Nat :=
[0, 218592440, 436465335, 653618682, 870052479, 1085766721, 1300761406, 1515036531, 1728592095, 1941428093,
  2153544524, 2364941385, 2575618674, 2785576391, 2994814531, 3203333094, 3411132079, 3618211485, 3824571309, 4030211552,
  4235132213, 4439333293, 4642814789, 4845576703, 5047619035, 5248941786, 5449544956, 5649428547, 5848592560, 6047036998,
  6244761861, 6441767152, 6638052874, 6833619030, 7028465623, 7222592655, 7416000131, 7608688055, 7800656432, 7991905264,
  8182434557, 8372244317, 8561334549, 8749705257, 8937356448, 9124288128, 9310500303, 9495992981, 9680766166, 9864819867,
  10048154090, 10230768844, 10412664134, 10593839969, 10774296356, 10954033303, 11133050819, 11311348911, 11488927587, 11665786855,
  11841926724, 12017347202, 12192048296, 12366030014, 12539292364, 12711835354, 12883658993, 13054763286, 13225148241, 13394813865,
  13563760165, 13731987148, 13899494817, 14066283179, 14232352239, 14397702002, 14562332472, 14726243650, 14889435540, 15051908143,
  15213661460, 15374695492, 15535010237, 15694605693, 15853481856, 16011638723, 16169076287, 16325794543, 16481793480, 16637073088,
  16791633356, 16945474270, 17098595816, 17250997975, 17402680731, 17553644065, 17703887958, 17853412389, 18002217339, 18150302784,
  18297668703, 18444315074, 18590241875, 18735449083, 18879936677, 19023704632, 19166752928, 19309081542, 19450690453, 19591579639,
  19731749081, 19871198758, 20009928650, 20147938739, 20285229008, 20421799439, 20557650017, 20692780726, 20827191552, 20960882482,
  21093853505, 21226104610, 21357635787, 21488447029, 21618538327, 21747909676, 21876561072, 22004492512, 22131703994, 22258195517,
  22383967084, 22509018696, 22633350357, 22756962073, 22879853851, 23002025700, 23123477630, 23244209654, 23364221783, 23483514032,
  23602086418, 23719938958, 23837071672, 23953484580, 24069177704, 24184151068, 24298404694, 24411938610, 24524752842, 24636847419,
  24748222370, 24858877726, 24968813518, 25078029780, 25186526544, 25294303845, 25401361718, 25507700200, 25613319327, 25718219137,
  25822399668, 25925860958, 26028603046, 26130625973, 26231929777, 26332514498, 26432380176, 26531526851, 26629954563, 26727663352,
  26824653257, 26920924317, 27016476570, 27111310055, 27205424807, 27298820863, 27391498259, 27483457029, 27574697205, 27665218819,
  27755021902, 27844106481, 27932472583, 28020120232, 28107049452, 28193260262, 28278752679, 28363526719, 28447582394, 28530919713,
  28613538683, 28695439305, 28776621579, 28857085500, 28936831059, 29015858242, 29094167032, 29171757406, 29248629338, 29324782792,
  29400217730, 29474934108, 29548931875, 29622210972, 29694771335, 29766612892, 29837735563, 29908139260, 29977823885, 30046789333,
  30115035487, 30182562221, 30249369398, 30315456869, 30380824472, 30445472033, 30509399364, 30572606260, 30635092500, 30696857847,
  30757902080, 30818224998, 30877826415, 30936706164, 30994864092, 31052300062, 31109013958, 31165005675, 31220275122, 31274822223,
  31328646915, 31381749151, 31434128895, 31485786125, 31536720830, 31586933013, 31636422688, 31685189879, 31733234623, 31780556966,
  31827156965, 31873034687, 31918190207, 31962623610, 32006334990, 32049324449, 32091592097, 32133138052, 32173962438, 32214065387,
  32253447037, 32292107533, 32330047025, 32367265670, 32403763628, 32439541065, 32474598151, 32508935060, 32542551971, 32575449064,
  32607626530, 32639084570, 32669823388, 32699843189, 32729144178, 32757726561, 32785590544, 32812736333, 32839164134, 32864874156,
  32889866607, 32914141692, 32937699616, 32960540579, 32982664779, 33004072410, 33024763664, 33044738729, 33063997787, 33082541016,
  33100368590, 33117480677, 33133877439, 33149559032, 33164525606, 33178777307, 33192314274, 33205136639, 33217244523, 33228638041,
  33239317296, 33249282383, 33258533388, 33267070385, 33274893437, 33282002595, 33288397899, 33294079377, 33299047043, 33303300898,
  33306840930, 33309667113, 33311779405, 33313177747, 33313862066, 33313832270, 33313088250, 33311629878, 33309457010, 33306569480,
  33302967101, 33298649666, 33293616946, 33287868689, 33281404620, 33274224439, 33266327821, 33257714413, 33248383835, 33238335680,
  33227569509, 33216084854, 33203881216, 33190958060, 33177314817, 33162950881, 33147865606, 33132058310, 33115528265, 33098274699,
  33080296796, 33061593690, 33042164464, 33022008147, 33001123711, 32979510066, 32957166059, 32934090467, 32910281995, 32885739268,
  32860460826, 32834445119, 32807690494, 32780195192, 32751957331, 32722974893, 32693245710, 32662767437, 32631537519, 32599558080,
  32566831287, 32533359188, 32499143669, 32464186664, 32428490068, 32392056459, 32354887057, 32316983688, 32278348141, 32238982168,
  32198887484, 32158065766, 32116518655, 32074247753, 32031254579, 31987540662, 31943107492, 31897956520, 31852089163, 31805506797,
  31758210713, 31710202211, 31661482555, 31612052968, 31561914636, 31511068656, 31459516136, 31407258145, 31354295712, 31300629830,
  31246261448, 31191191476, 31135420785, 31078950151, 31021780364, 30963912173, 30905346285, 30846083366, 30786124039, 30725469562,
  30664121708, 30602080842, 30539347399, 30475921655, 30411803843, 30346994268, 30281493071, 30215300347, 30148416876, 30080842654,
  30012577629, 29943621702, 29873974723, 29803636495, 29732606771, 29660885384, 29588471982, 29515366162, 29441567469, 29367075531,
  29291889781, 29216009597, 29139434444, 29062163585, 28984196666, 28905532975, 28826171589, 28746111523, 28665351727, 28583891087,
  28501728583, 28418862964, 28335292911, 28251017033, 28166033866, 28080342044, 27993939953, 27906825896, 27818998098, 27730454963,
  27641194685, 27551214967, 27460513843, 27369089156, 27276938485, 27184059623, 27090449917, 26996107008, 26901027983, 26805210114,
  26708650472, 26611345991, 26513293507, 26414489693, 26314931050, 26214613963, 26113534662, 26011689217, 25909073546, 25805683350,
  25701514334, 25596561807, 25490820871, 25384286407, 25276953061, 25168815226, 25059867033, 24950102321, 24839514631, 24728097169,
  24615842878, 24502744202, 24388793167, 24273981344, 24158299805, 24041739068, 23924289048, 23805938974, 23686677349, 23566491755,
  23445368786, 23323293891, 23200251173, 23076223145, 22951190368, 22825130997, 22698020121, 22569828044, 22441160318, 22312024867,
  22182408309, 22052291663, 21921682869, 21790579047, 21659070891, 21526984102, 21394398965, 21261312468, 21127721559, 20993623143,
  20859014081, 20723891192, 20588251249, 20452085077, 20315395264, 20178178441, 20040431192, 19902150050, 19763331494, 19623965762,
  19484055427, 19343596808, 19202586178, 19061019731, 18918887144, 18776190976, 18632927263, 18489091949, 18344680926, 18199690019,
  18054114983, 17907951505, 17761188269, 17613827748, 17465865404, 17317296619, 17168116692, 17018320840, 16867991973, 16717198467,
  16565758983, 16413683134, 16260950641, 16107556004, 15953509010, 15798788570, 15643388892, 15487399092, 15330717978, 15173339369,
  15015256989, 14856464401, 14696955048, 14536722254, 14375776316, 14214093072, 14051665400, 13888485983, 13724565377, 13559877902,
  13394415766, 13228189680, 13061172705, 12893414034, 12724866808, 12555502771, 12385312918, 12214287971, 12042418435, 11869715419,
  11696148011, 11521705931, 11346378637, 11170155250, 10993047079, 10815020113, 10636062495, 10456162036, 10275340478, 10093568670,
  9910781230, 9727018707, 9542254626, 9356451875, 9169636313, 8981747778, 8792821696, 8602783670, 8411654902, 8219406599,
  8026017940, 7831473015, 7635747550, 7438816067, 7240659670, 7041254724, 6840576729, 6638601960, 6435298109, 6230661137,
  6024635714, 5817190011, 5608290470, 5397901357, 5185984476, 4972500049, 4757404521, 4540652466, 4322194545, 4101989311,
  3879964902, 3656059518, 3430206130, 3202331219, 2972354094, 2740186329, 2505729363, 2268877636, 2029500053, 1787455649,
  1542582322, 1294690487, 1043557622, 788912067, 530422043, 267667085, 0]

private def c169_out : List Nat :=
[0, 197043697, 393451280, 589222461, 784356952, 978854467, 1172714722, 1365937433, 1558522318, 1750469095,
  1941777485, 2132447210, 2322477992, 2511869556, 2700621628, 2888733934, 3076206203, 3263038165, 3449229551, 3634780093,
  3819689526, 4003957585, 4187584007, 4370568531, 4552910896, 4734610843, 4915668115, 5096082455, 5275853609, 5454981323,
  5633465345, 5811305424, 5988501311, 6165052758, 6340959518, 6516221345, 6690837994, 6864809223, 7038134789, 7210814451,
  7382847970, 7554235106, 7724975623, 7895069283, 8064515851, 8233315093, 8401466774, 8568970662, 8735826525, 8902034132,
  9067593253, 9232503658, 9396765118, 9560377405, 9723340291, 9885653549, 10047316953, 10208330276, 10368693292, 10528405775,
  10687467501, 10845878244, 11003637779, 11160745881, 11317202325, 11473006886, 11628159339, 11782659458, 11936507018, 12089701792,
  12242243554, 12394132076, 12545367130, 12695948487, 12845875918, 12995149192, 13143768077, 13291732340, 13439041747, 13585696061,
  13731695046, 13877038463, 14021726070, 14165757625, 14309132882, 14451851594, 14593913511, 14735318380, 14876065945, 15016155948,
  15155588127, 15294362217, 15432477948, 15569935047, 15706733236, 15842872233, 15978351750, 16113171495, 16247331169, 16380830468,
  16513669080, 16645846686, 16777362960, 16908217588, 17038410272, 17167940730, 17296808693, 17425013903, 17552556116, 17679435099,
  17805650630, 17931202501, 18056090513, 18180314479, 18303874223, 18426769580, 18549000396, 18670566527, 18791467839, 18911704208,
  19031275519, 19150181669, 19268422563, 19385998114, 19502908246, 19619152891, 19734731990, 19849645494, 19963893362, 20077475561,
  20190392066, 20302642860, 20414227934, 20525147285, 20635400919, 20744988848, 20853911091, 20962167674, 21069758629, 21176683996,
  21282943820, 21388538152, 21493467049, 21597730575, 21701328800, 21804261797, 21906529647, 22008132433, 22109070249, 22209343188,
  22308951350, 22407894839, 22506173763, 22603788234, 22700738368, 22797024286, 22892646112, 22987603973, 23081897999, 23175528325,
  23268495088, 23360798427, 23452438486, 23543415409, 23633729344, 23723380441, 23812368851, 23900694728, 23988358228, 24075359507,
  24161698724, 24247376039, 24332391612, 24416745605, 24500438181, 24583469503, 24665839734, 24747549037, 24828597577, 24908985517,
  24988713021, 25067780252, 25146187375, 25223934561, 25301021979, 25377449797, 25453218181, 25528327294, 25602777299, 25676568355,
  25749700619, 25822174249, 25893989399, 25965146221, 26035644863, 26105485469, 26174668180, 26243193132, 26311060458, 26378270287,
  26444822744, 26510717947, 26575956011, 26640537046, 26704461157, 26767728442, 26830338995, 26892292905, 26953590256, 27014231125,
  27074215582, 27133543690, 27192215504, 27250231074, 27307590440, 27364293635, 27420340683, 27475731599, 27530466391, 27584545057,
  27637967586, 27690733956, 27742844136, 27794298086, 27845095753, 27895237073, 27944721973, 27993550365, 28041722150, 28089237216,
  28136095439, 28182296681, 28227840789, 28272727597, 28316956922, 28360528568, 28403442322, 28445697954, 28487295217, 28528233846,
  28568513559, 28608134052, 28647095004, 28685396073, 28723036895, 28760017084, 28796336231, 28831993903, 28866989641, 28901322960,
  28934993347, 28968000261, 29000343130, 29032021351, 29063034288, 29093381269, 29123061586, 29152074491, 29180419195, 29208094865,
  29235100620, 29261435530, 29287098609, 29312088815, 29336405042, 29360046113, 29383010777, 29405297696, 29426905438, 29447832461,
  29468077090, 29487641058, 29506526442, 29524735467, 29542269787, 29559131035, 29575320799, 29590840672, 29605692225, 29619877010,
  29633396559, 29646252356, 29658445892, 29669978637, 29680852041, 29691067533, 29700626496, 29709530264, 29717780206, 29725377724,
  29732324090, 29738620529, 29744268356, 29749268837, 29753623245, 29757332976, 29760399204, 29762823055, 29764605662, 29765748196,
  29766251749, 29766117391, 29765346172, 29763939122, 29761897248, 29759221568, 29755913078, 29751972722, 29747401423, 29742200113,
  29736369705, 29729911151, 29722825319, 29715112960, 29706774866, 29697811810, 29688225094, 29678014983, 29667182215, 29655727506,
  29643651548, 29630955013, 29617638549, 29603702781, 29589148313, 29573975689, 29558185466, 29541778178, 29524754336, 29507114426,
  29488858911, 29469988194, 29450502690, 29430402791, 29409688863, 29388361248, 29366420225, 29343866086, 29320699098, 29296919503,
  29272527517, 29247523329, 29221907103, 29195678976, 29168839017, 29141387310, 29113323910, 29084648846, 29055362118, 29025463698,
  28994954049, 28963834035, 28932103442, 28899762116, 28866809781, 28833246132, 28799070922, 28764283783, 28728884313, 28692872641,
  28656248295, 28619010770, 28581159526, 28542693989, 28503613550, 28463917563, 28423605446, 28382676480, 28341129906, 28298964926,
  28256180810, 28212776681, 28168751619, 28124104775, 28078835143, 28032942017, 27986424415, 27939281196, 27891511170, 27843113101,
  27794085703, 27744427764, 27694137896, 27643214658, 27591656555, 27539462036, 27486629627, 27433157661, 27379044411, 27324288087,
  27268887039, 27212839453, 27156143141, 27098796165, 27040796444, 26982141688, 26922829775, 26862858238, 26802224834, 26740926894,
  26678961890, 26616327137, 26553019844, 26489037142, 26424376034, 26359033391, 26293005990, 26226290487, 26158883412, 26090781176,
  26021980020, 25952476181, 25882265592, 25811344022, 25739707064, 25667350127, 25594268421, 25520456946, 25445910476, 25370623545,
  25294590428, 25217805186, 25140261490, 25061952683, 24982871748, 24903011274, 24822363415, 24740919847, 24658671709, 24575609566,
  24491723261, 24407001859, 24321433525, 24235005368, 24147703247, 24059511484, 23970412511, 23880386332, 23789408859, 23698041845,
  23606345129, 23514345957, 23421949908, 23329155179, 23235955681, 23142353839, 23048347794, 22953935666, 22859115554, 22763881151,
  22668234908, 22572174864, 22475699038, 22378805428, 22281487488, 22183738589, 22085565773, 21986976167, 21887949160, 21788477893,
  21688578913, 21588245329, 21487479680, 21386303656, 21284681480, 21182606009, 21080079735, 20977110085, 20873684854, 20769801613,
  20665457892, 20560651214, 20455379059, 20349643982, 20243443434, 20136769661, 20029620007, 19921997059, 19813898130, 19705331139,
  19596282705, 19486733840, 19376692484, 19266155752, 19155214338, 19043693938, 18931674835, 18819154015, 18706128421, 18592594955,
  18478550477, 18363991801, 18248915697, 18133312988, 18017186257, 17900532133, 17783347195, 17665627973, 17547370943, 17428566340,
  17309216732, 17189318434, 17068867717, 16947860768, 16826287262, 16704149754, 16581444275, 16458166766, 16334313114, 16209879139,
  16084860593, 15959253156, 15833045509, 15706240120, 15578832446, 15450817863, 15322191666, 15192949068, 15063172971, 14932931746,
  14802044050, 14670519489, 14538337779, 14405493413, 14271996172, 14137824962, 14002973983, 13867532345, 13731398848, 13594567306,
  13457031434, 13318784788, 13179820805, 13040132800, 12899731062, 12758591421, 12616706747, 12474069715, 12330690870, 12186544524,
  12041622877, 11895936628, 11749458829, 11602238662, 11454229258, 11305402350, 11155748922, 11005259684, 10853925127, 10701756349,
  10548722426, 10394813063, 10240017705, 10084325458, 9927747618, 9770250155, 9611821197, 9452448539, 9292153904, 9130908125,
  8968645800, 8805407457, 8641166602, 8475886099, 8309591785, 8142223476, 7973816571, 7804296648, 7633684881, 7461952449,
  7289078499, 7115047089, 6939833911, 6763413451, 6585766775, 6406870207, 6226699204, 6045229995, 5862430221, 5678295792,
  5492771320, 5305824915, 5117422953, 4927529628, 4736106668, 4543114208, 4348508600, 4152244315, 3954271903, 3754549791,
  3553005975, 3349578499, 3144200155, 2936797217, 2727288759, 2515586080, 2301590294, 2085195449, 1866269973, 1644672305,
  1420239574, 1192781172, 962073145, 727841684, 489751430, 247374753, 0]

private def c170_out : List Nat :=
[0, 185199323, 369791234, 553775687, 737152635, 919922033, 1102083837, 1283638005, 1464584494, 1644923264,
  1824654276, 2003777490, 2182292869, 2360200377, 2537499978, 2714191638, 2890275323, 3065751000, 3240618638, 3414878206,
  3588529675, 3761573015, 3934008198, 4105835197, 4277053985, 4447664536, 4617666825, 4787060828, 4955846520, 5124023878,
  5291592880, 5458553503, 5624905726, 5790649527, 5955784886, 6120311781, 6284230193, 6447540102, 6610241488, 6772334331,
  6933818613, 7094694314, 7254961415, 7414619896, 7573669739, 7732110924, 7889943432, 8047167243, 8203782337, 8359788694,
  8515186293, 8669975113, 8824155133, 8977726330, 9130688682, 9283042165, 9434786755, 9585922427, 9736449154, 9886366910,
  10035675667, 10184375395, 10332466064, 10479947643, 10626820098, 10773083394, 10918737495, 11063782364, 11208217961, 11352044244,
  11495261170, 11637868693, 11779866765, 11921255337, 12062034356, 12202203766, 12341763511, 12480713529, 12619053758, 12756784130,
  12893904576, 13030415023, 13166315394, 13301605609, 13436285583, 13570355227, 13703814449, 13836663151, 13968901231, 14100528582,
  14231545091, 14361950640, 14491745105, 14620928356, 14749500256, 14877460661, 15004809419, 15131546372, 15257671351, 15383184180,
  15508084691, 15632372726, 15756048139, 15879110797, 16001560575, 16123397358, 16244621039, 16365231519, 16485228707, 16604612522,
  16723382890, 16841539745, 16959083029, 17076012691, 17192328687, 17308030982, 17423119546, 17537594357, 17651455400, 17764702666,
  17877336153, 17989355864, 18100761809, 18211554004, 18321732471, 18431297239, 18540248343, 18648585822, 18756309720, 18863420088,
  18969916981, 19075800458, 19181070584, 19285727427, 19389771060, 19493201560, 19596019010, 19698223494, 19799815102, 19900793926,
  20001160064, 20100913615, 20200054684, 20298583377, 20396499803, 20493804075, 20590496311, 20686576628, 20782045147, 20876901990,
  20971147282, 21064781151, 21157803725, 21250215136, 21342015516, 21433204999, 21523783720, 21613751816, 21703109425, 21791856686,
  21879993739, 21967520724, 22054437782, 22140745054, 22226442682, 22311530808, 22396009574, 22479879121, 22563139591, 22645791124,
  22727833861, 22809267942, 22890093506, 22970310691, 23049919634, 23128920470, 23207313334, 23285098358, 23362275672, 23438845406,
  23514807690, 23590162658, 23664910440, 23739051164, 23812584955, 23885511934, 23957832219, 24029545925, 24100653163, 24171154043,
  24241048671, 24310337148, 24379019571, 24447096032, 24514566618, 24581431411, 24647690488, 24713343922, 24778391778, 24842834116,
  24906670991, 24969902452, 25032528541, 25094549294, 25155964741, 25216774906, 25276979806, 25336579451, 25395573843, 25453962977,
  25511746839, 25568925407, 25625498650, 25681466529, 25736828995, 25791585989, 25845737445, 25899283285, 25952223422, 26004557757,
  26056286182, 26107408578, 26157924813, 26207834744, 26257138217, 26305835063, 26353925103, 26401408141, 26448283971, 26494552371,
  26540213105, 26585265922, 26629710554, 26673546720, 26716774120, 26759392438, 26801401340, 26842800474, 26883589469, 26923767934,
  26963335459, 27002291612, 27040635941, 27078367970, 27115487200, 27151993106, 27187885140, 27223162726, 27257825259, 27291872107,
  27325302607, 27358116064, 27390311750, 27421888902, 27452846719, 27483184361, 27512900947, 27541995551, 27570467201, 27598314875,
  27625537496, 27652133929, 27678102977, 27703443373, 27728153774, 27752232753, 27775678789, 27798490251, 27820665377, 27842205629,
  27863112450, 27883387627, 27903033096, 27922050227, 27940440370, 27958204833, 27975344930, 27991861955, 28007757185, 28023031878,
  28037687247, 28051724512, 28065144875, 28077949520, 28090139610, 28101716265, 28112680558, 28123033597, 28132776526, 28141910362,
  28150436074, 28158354723, 28165667323, 28172374898, 28178478593, 28183979336, 28188878007, 28193175496, 28196872732, 28199970565,
  28202469827, 28204371330, 28205675867, 28206384212, 28206497149, 28206015442, 28204939805, 28203270933, 28201009531, 28198156284,
  28194711921, 28190677087, 28186052312, 28180838169, 28175035211, 28168644521, 28161666150, 28154100622, 28145948439, 28137210083,
  28127886015, 28117976674, 28107482478, 28096403824, 28084741052, 28072494515, 28059664545, 28046251452, 28032255523, 28017677023,
  28002516157, 27986773146, 27970448186, 27953541451, 27936053091, 27917983195, 27899331866, 27880099183, 27860285201, 27839889951,
  27818913438, 27797355642, 27775216519, 27752495958, 27729193862, 27705310110, 27680844553, 27655797016, 27630167296, 27603955680,
  27577162854, 27549788435, 27521832098, 27493293400, 27464171868, 27434467091, 27404178535, 27373305635, 27341848355, 27309806062,
  27277178091, 27243963744, 27210162289, 27175772960, 27140794957, 27105227544, 27069069847, 27032320956, 26994979923, 26957045868,
  26918517764, 26879394545, 26839675214, 26799358621, 26758443913, 26716929966, 26674815496, 26632099173, 26588779621, 26544855416,
  26500325208, 26455187472, 26409440632, 26363083060, 26316113072, 26268529062, 26220329231, 26171511723, 26122074620, 26072016143,
  26021334353, 25970026936, 25918091831, 25865526834, 25812329534, 25758497687, 25704028708, 25648920235, 25593169483, 25536773807,
  25479730409, 25422036384, 25363688751, 25304684403, 25245020102, 25184692516, 25123698195, 25062033564, 24999694930, 24936678430,
  24872980201, 24808596077, 24743521728, 24677752651, 24611284161, 24544111374, 24476229201, 24407632325, 24338315194, 24268271997,
  24197496712, 24125982930, 24053723914, 23980712573, 23906941423, 23832402547, 23757087555, 23680987523, 23604092957, 23526393644,
  23447878600, 23368535946, 23288352752, 23207314847, 23125406533, 23042610231, 22958905951, 22874269633, 22789245514, 22703831854,
  22618088492, 22532042673, 22445599977, 22358758601, 22271512456, 22183863968, 22095811277, 22007352502, 21918485743, 21829204693,
  21739511803, 21649405113, 21558882640, 21467942383, 21376577797, 21284782251, 21192562789, 21099926537, 21006852883, 20913334969,
  20819389343, 20725009112, 20630196816, 20534974145, 20439305323, 20343183206, 20246610285, 20149593989, 20052122112, 19954192224,
  19855801856, 19756948531, 19657629730, 19557848006, 19457600811, 19356880391, 19255684090, 19154014496, 19051868920, 18949255283,
  18846160202, 18742564690, 18638476687, 18533893309, 18428905248, 18323338201, 18217272451, 18110704984, 18003632743, 17896052631,
  17787961506, 17679356183, 17570233432, 17460584076, 17350410698, 17239709927, 17128478342, 17016712473, 16904408796, 16791557546,
  16678161291, 16564216346, 16449718982, 16334665387, 16219045234, 16102861079, 15986108953, 15868784797, 15750884498, 15632403876,
  15513338684, 15393684601, 15273430307, 15152578271, 15031123950, 14909062720, 14786389876, 14663100632, 14539277888, 14414990017,
  14290055674, 14164484466, 14038256109, 13911365096, 13783821208, 13655603351, 13526705725, 13397217440, 13267037297, 13136159108,
  13004576590, 12872283298, 12739272669, 12605538017, 12471089633, 12335903345, 12199972024, 12063288345, 11925862854, 11787669861,
  11648701567, 11508968671, 11368444225, 11227177411, 11085121360, 10942247805, 10798547730, 10654011845, 10508630642, 10362415218,
  10215334648, 10067378638, 9918536634, 9768797740, 9618173253, 9466629143, 9314153538, 9160734233, 9006392952, 8851100526,
  8694791554, 8537506564, 8379219062, 8219891913, 8059550952, 7898135996, 7735682444, 7572115874, 7407457460, 7241678381,
  7074757784, 6906679727, 6737419902, 6566952796, 6395259473, 6222316258, 6048098608, 5872582753, 5695736332, 5517555256,
  5337984137, 5156991085, 4974542476, 4790602504, 4605132897, 4418093790, 4229441535, 4039130604, 3847111545, 3653342786,
  3457752324, 3260278201, 3060853210, 2859403625, 2655848520, 2450099194, 2242056761, 2031615269, 1818643147, 1602998832,
  1384519454, 1163014405, 938259731, 709981624, 477844723, 241421400, 0]

private def c171_out : List Nat :=
[0, 182424997, 364251702, 545480108, 726110207, 906141994, 1085575462, 1264410607, 1442647425, 1620285913,
  1797326068, 1973767888, 2149611371, 2324856517, 2499503326, 2673551798, 2847001934, 3019853736, 3192107205, 3363762345,
  3534819158, 3705277648, 3875137818, 4044399673, 4213063217, 4381128455, 4548595393, 4715464035, 4881734387, 5047406455,
  5212480244, 5376955761, 5540833011, 5704112000, 5866792734, 6028875219, 6190359461, 6351245465, 6511533237, 6671222781,
  6830314102, 6988807205, 7146702094, 7303998772, 7460697243, 7616797508, 7772299570, 7927203430, 8081509088, 8235216544,
  8388325797, 8540836845, 8692749684, 8844064310, 8994780718, 9144898902, 9294418854, 9443340564, 9591664023, 9739389218,
  9886516135, 10033044760, 10178975075, 10324307062, 10469040699, 10613175964, 10756712833, 10899651277, 11041991268, 11183732774,
  11324875760, 11465420189, 11605366022, 11744713215, 11883461723, 12021611497, 12159162484, 12296114629, 12432467873, 12568222152,
  12703377399, 12837933543, 12971890508, 13105248215, 13238006578, 13370165508, 13501724910, 13632684683, 13763044721, 13892804912,
  14021965137, 14150525270, 14278485179, 14405844724, 14532603757, 14658762121, 14784319649, 14909276184, 15033631579, 15157385694,
  15280538402, 15403089586, 15525039138, 15646386959, 15767132956, 15887277046, 16006819152, 16125759206, 16244097146, 16361832918,
  16478966476, 16595497779, 16711426795, 16826753497, 16941477865, 17055599885, 17169119549, 17282036856, 17394351811, 17506064424,
  17617174710, 17727682690, 17837588391, 17946891846, 18055593093, 18163692175, 18271189139, 18378084037, 18484376926, 18590067867,
  18695156924, 18799644167, 18903529668, 19006813504, 19109495756, 19211576508, 19313055847, 19413933863, 19514210650, 19613886306,
  19712960931, 19811434628, 19909307501, 20006579658, 20103251212, 20199322275, 20294792962, 20389663389, 20483933675, 20577603940,
  20670674305, 20763144894, 20855015832, 20946287245, 21036959259, 21127032002, 21216505603, 21305380192, 21393655898, 21481332852,
  21568411185, 21654891027, 21740772509, 21826055761, 21910740914, 21994828098, 22078317442, 22161209076, 22243503127, 22325199722,
  22406298988, 22486801049, 22566706029, 22646014050, 22724725232, 22802839693, 22880357551, 22957278919, 23033603914, 23109332654,
  23184465254, 23259001827, 23332942483, 23406287327, 23479036462, 23551189986, 23622747995, 23693710582, 23764077836, 23833849842,
  23903026681, 23971608427, 24039595151, 24106986918, 24173783787, 24239985814, 24305593046, 24370605527, 24435023294, 24498846378,
  24562074803, 24624708588, 24686747744, 24748192277, 24809042186, 24869297463, 24928958093, 24988024051, 25046495304, 25104371813,
  25161653529, 25218340393, 25274432338, 25329929288, 25384831156, 25439137847, 25492849254, 25545965260, 25598485739, 25650410553,
  25701739551, 25752472572, 25802609443, 25852149976, 25901093973, 25949441222, 25997191496, 26044344555, 26090900145, 26136857996,
  26182217823, 26226979326, 26271142187, 26314706072, 26357670629, 26400035488, 26441800260, 26482964537, 26523527891, 26563489873,
  26602850013, 26641607819, 26679762774, 26717314337, 26754261943, 26790605000, 26826342887, 26861474956, 26896000528, 26929918893,
  26963229308, 26995930994, 27028023137, 27059504882, 27090375334, 27120633555, 27150278559, 27179309311, 27207724723, 27235523649,
  27262704880, 27289267139, 27315209075, 27340529252, 27365226141, 27389298105, 27412743376, 27435563362, 27457759452, 27479333016,
  27500285767, 27520619566, 27540335712, 27559435485, 27577920123, 27595790871, 27613048954, 27629695581, 27645731941, 27661159181,
  27675978454, 27690190896, 27703797624, 27716799737, 27729198289, 27740994290, 27752188784, 27762782852, 27772777447, 27782173476,
  27790971939, 27799173789, 27806779988, 27813791619, 27820209551, 27826034604, 27831267610, 27835909437, 27839960879, 27843422710,
  27846295685, 27848580540, 27850277993, 27851388771, 27851913583, 27851853089, 27851207928, 27849978752, 27848166193, 27845770925,
  27842793540, 27839234515, 27835094373, 27830373614, 27825073268, 27819193337, 27812734295, 27805696595, 27798080668, 27789886926,
  27781115760, 27771767540, 27761842614, 27751341275, 27740263829, 27728610562, 27716381736, 27703577593, 27690198352, 27676244175,
  27661715236, 27646611688, 27630933660, 27614681259, 27597854531, 27580453537, 27562478313, 27543928872, 27524805203, 27505107270,
  27484835012, 27463988345, 27442567118, 27420571195, 27398000415, 27374854590, 27351133507, 27326836925, 27301965089, 27276518644,
  27250497169, 27223900303, 27196727568, 27168978456, 27140652519, 27111749190, 27082267870, 27052208485, 27021570369, 26990352825,
  26958555122, 26926176496, 26893216150, 26859673252, 26825547034, 26790836592, 26755540986, 26719659238, 26683190438, 26646133531,
  26608487422, 26570251085, 26531423343, 26492003313, 26451989843, 26411381623, 26370177297, 26328375464, 26285974675, 26242973553,
  26199370551, 26155164068, 26110352452, 26064933997, 26018907073, 25972269861, 25925020482, 25877156997, 25828677605, 25779580347,
  25729862891, 25679523156, 25628558918, 25576967750, 25524747389, 25471895234, 25418408906, 25364285605, 25309522670, 25254117289,
  25198066543, 25141367438, 25084016854, 25026011540, 24967348155, 24908023238, 24848033205, 24787374353, 24726042812, 24664034712,
  24601345879, 24537971980, 24473908508, 24409150775, 24343693896, 24277532780, 24210662113, 24143076344, 24074769666, 24005736062,
  23935969131, 23865462145, 23794208023, 23722199295, 23649428061, 23575885948, 23501564054, 23426452910, 23350542333, 23273821370,
  23196278182, 23117899882, 23038672351, 22958579950, 22877605171, 22795728107, 22712924806, 22629735435, 22546158264, 22462191551,
  22377895136, 22293296265, 22208300517, 22122906089, 22037106892, 21950905351, 21864299607, 21777287780, 21689867969, 21602033867,
  21513787925, 21425128183, 21336052658, 21246559349, 21156641711, 21066293113, 20975520599, 20884331295, 20792704589, 20700633623,
  20608134945, 20515201662, 20421836314, 20328060591, 20233838717, 20139163548, 20044037575, 19948468227, 19852443298, 19755960358,
  19659016938, 19561610561, 19463738708, 19365403932, 19266603685, 19167330213, 19067580860, 18967358214, 18866659586, 18765492896,
  18663844763, 18561696199, 18459055144, 18355918714, 18252377601, 18148257502, 18043638700, 17938518181, 17832892888, 17726759724,
  17620115547, 17512957172, 17405281369, 17297078961, 17188352531, 17079098708, 16969314071, 16858995150, 16748138421, 16636734119,
  16524784812, 16412286815, 16299236399, 16185629752, 16071456547, 15956719340, 15841414162, 15725536954, 15609083603, 15492049929,
  15374431685, 15256224549, 15137417203, 15018012115, 14898004742, 14777390460, 14656164564, 14534322268, 14411946472, 14289105548,
  14165618153, 14041493893, 13916712484, 13791268419, 13665171479, 13538400570, 13410949892, 13282908555, 13154175360, 13024744119,
  12894608548, 12763762204, 12632198522, 12499910818, 12366909381, 12233170041, 12098685668, 11963448937, 11827470394, 11690724349,
  11553203003, 11414917055, 11275839557, 11136019691, 10995410588, 10853983981, 10711730854, 10568641917, 10424707661, 10279939185,
  10134305563, 9987796501, 9840401444, 9692109498, 9542931959, 9392834797, 9241806140, 9089833783, 8936939450, 8783093972,
  8628231948, 8472393906, 8315553352, 8157673151, 7998779138, 7838811130, 7677804526, 7515684904, 7352473438, 7188141307,
  7022667658, 6856036549, 6688223672, 6519203514, 6348957139, 6177460872, 6004690170, 5830621262, 5655221789, 5478487661,
  5300363490, 5120817386, 4939815725, 4757322701, 4573300042, 4387707883, 4200502576, 4011638593, 3821066482, 3628744671,
  3434601157, 3238573982, 3040595939, 2840593302, 2638485145, 2434182767, 2227587282, 2018592738, 1807067563, 1592870196,
  1375837766, 1155779665, 932471939, 705640780, 474950827, 239974452, 0]

private def c172_m0 : List Nat :=
[0, 180422774, 360253683, 539492746, 718139981, 896195408, 1073659048, 1250530921, 1426811048, 1602499451,
  1777596151, 1952101172, 2126014536, 2299336266, 2472066385, 2644204918, 2815751889, 2986707322, 3157071242, 3326843673,
  3496024641, 3664614171, 3832612288, 4000019017, 4166834384, 4333058414, 4498691133, 4663732566, 4828182738, 4992041674,
  5155309399, 5317985938, 5480071314, 5641565553, 5802468677, 5962780710, 6122501675, 6281631595, 6440170491, 6598118385,
  6755475297, 6912241247, 7068416255, 7224000339, 7378993516, 7533395804, 7687207217, 7840427771, 7993057479, 8145096354,
  8296544407, 8447401647, 8597668084, 8747343724, 8896428573, 9044922635, 9192825913, 9340138407, 9486860116, 9632991037,
  9778531165, 9923480493, 10067839011, 10211606708, 10354783570, 10497369581, 10639364721, 10780768969, 10921582301, 11061804689,
  11201436103, 11340476509, 11478925870, 11616784146, 11754051294, 11890727265, 12026812008, 12162305468, 12297207584, 12431518293,
  12565237525, 12698365207, 12830901260, 12962845599, 13094198135, 13224958773, 13355127411, 13484703941, 13613688248, 13742080210,
  13869879697, 13997086571, 14123700686, 14249721886, 14375150023, 14499984959, 14624226565, 14747874718, 14870929308, 14993390235,
  15115257406, 15236530737, 15357210150, 15477295576, 15596786952, 15715684223, 15833987340, 15951696261, 16068810950, 16185331379,
  16301257526, 16416589374, 16531326914, 16645470140, 16759019054, 16871973663, 16984333979, 17096100020, 17207271808, 17317849371,
  17427832743, 17537221962, 17646017072, 17754218120, 17861825158, 17968838243, 18075257435, 18181082799, 18286314403, 18390952318,
  18494996620, 18598447388, 18701304704, 18803568653, 18905239323, 19006316806, 19106801197, 19206692592, 19305991092, 19404696798,
  19502809815, 19600330249, 19697258212, 19793593814, 19889337168, 19984488387, 20079047588, 20173014888, 20266390406, 20359174261,
  20451366575, 20542967470, 20633977068, 20724395493, 20814222869, 20903459320, 20992104972, 21080159949, 21167624376, 21254498379,
  21340782082, 21426475610, 21511579086, 21596092634, 21680016377, 21763350436, 21846094932, 21928249985, 22009815714, 22090792235,
  22171179665, 22250978117, 22330187703, 22408808533, 22486840715, 22564284356, 22641139562, 22717406442, 22793085102, 22868175646,
  22942678174, 23016592782, 23089919563, 23162658605, 23234809993, 23306373811, 23377350138, 23447739049, 23517540613, 23586754895,
  23655381954, 23723421845, 23790874617, 23857740314, 23924018973, 23989710626, 24054815300, 24119333014, 24183263781, 24246607608,
  24309364496, 24371534439, 24433117425, 24494113434, 24554522439, 24614344405, 24673579287, 24732227033, 24790287583, 24847760868,
  24904646808, 24960945315, 25016656292, 25071779630, 25126315212, 25180262909, 25233622583, 25286394085, 25338577253, 25390171913,
  25441177881, 25491594958, 25541422934, 25590661585, 25639310674, 25687369950, 25734839146, 25781717982, 25828006162, 25873703375,
  25918809292, 25963323568, 26007245840, 26050575728, 26093312832, 26135456735, 26177006997, 26217963160, 26258324744, 26298091247,
  26337262143, 26375836881, 26413814887, 26451195560, 26487978270, 26524162361, 26559747145, 26594731904, 26629115888, 26662898310,
  26696078349, 26728655143, 26760627792, 26791995350, 26822756826, 26852911181, 26882457321, 26911394097, 26939720296, 26967434639,
  26994535772, 27021022258, 27046892568, 27072145065, 27096777985, 27120792696, 27144190547, 27166972869, 27189140977, 27210696525,
  27231641315, 27251976591, 27271703579, 27290823463, 27309337432, 27327246660, 27344552301, 27361255493, 27377357329, 27392858911,
  27407761324, 27422065634, 27435772889, 27448884093, 27461400206, 27473322223, 27484651175, 27495387967, 27505533459, 27515088602,
  27524054302, 27532431473, 27540221152, 27547424160, 27554041272, 27560073274, 27565520990, 27570385169, 27574666540, 27578365814,
  27581483684, 27584020824, 27585977919, 27587355635, 27588154589, 27588375379, 27588018615, 27587084888, 27585574831, 27583488995,
  27580827819, 27577591784, 27573781352, 27569397510, 27564440225, 27558909933, 27552807047, 27546131962, 27538885052, 27531066670,
  27522677150, 27513716803, 27504185887, 27494084673, 27483413409, 27472172324, 27460361625, 27447981496, 27435032065, 27421513473,
  27407425839, 27392769259, 27377543808, 27361749499, 27345386360, 27328454396, 27310953588, 27292883894, 27274245248, 27255037559,
  27235260711, 27214914524, 27193998832, 27172513445, 27150458147, 27127832695, 27104636821, 27080870739, 27056535060, 27031629337,
  27006153182, 26980106090, 26953487528, 26926297023, 26898533982, 26870197781, 26841288318, 26811804904, 26781746818, 26751113305,
  26719903579, 26688116819, 26655752171, 26622808845, 26589285915, 26555182420, 26520497360, 26485229804, 26449378676, 26412942862,
  26375921316, 26338312841, 26300116533, 26261331221, 26221955577, 26181988228, 26141427754, 26100272689, 26058521640, 26016173042,
  25973225280, 25929676685, 25885525537, 25840770190, 25795408810, 25749439505, 25702860323, 25655669449, 25607864909, 25559444362,
  25510405714, 25460746730, 25410464972, 25359558167, 25308023705, 25255859197, 25203061834, 25149628948, 25095557719, 25040845221,
  24985488453, 24929484290, 24872829476, 24815520666, 24757554395, 24698927076, 24639635004, 24579674309, 24519041118, 24457731259,
  24395740400, 24333064037, 24269697485, 24205635864, 24140874089, 24075406853, 24009228613, 23942333573, 23874715727, 23806368686,
  23737285738, 23667459819, 23596883479, 23525548838, 23453447549, 23380570736, 23306908960, 23232452073, 23157189160, 23081108426,
  23004197033, 22926440918, 22847824507, 22768330367, 22687938681, 22606625607, 22524928169, 22442844661, 22360373352, 22277512502,
  22194321950, 22110828942, 22026939057, 21942650491, 21857957157, 21772861479, 21687361598, 21601455634, 21515141686, 21428413447,
  21341273368, 21253719488, 21165749826, 21077362380, 20988550604, 20899307869, 20809641217, 20719557775, 20629036932, 20538071829,
  20446679013, 20354851593, 20262592108, 20169922247, 20076806235, 19983236928, 19889216818, 19794753332, 19699834265, 19604457187,
  19508619630, 19412319116, 19315553125, 19218324212, 19120629827, 19022462217, 18923818726, 18824701942, 18725109176, 18625048349,
  18524506078, 18423463377, 18321928184, 18219897616, 18117462366, 18014448130, 17910935191, 17806920534, 17702401104, 17597373802,
  17491835487, 17385782974, 17279213034, 17172116488, 17064495921, 16956347961, 16847669187, 16738456129, 16628705263, 16518406823,
  16407563379, 16296171245, 16184226692, 16071725907, 15958658565, 15845027221, 15730827906, 15616056560, 15500709071, 15384781260,
  15268268878, 15151167605, 15033466122, 14915166897, 14796265387, 14676756968, 14556636935, 14435900501, 14314630567, 14192895506,
  14070513974, 13947495577, 13823820030, 13699481827, 13574490750, 13448825703, 13322480887, 13195545412, 13067918079, 12939592700,
  12810562992, 12680822510, 12550364691, 12419182850, 12287287276, 12154653799, 12021275288, 11887144419, 11752271738, 11616631556,
  11480216073, 11343035988, 11205064353, 11066350350, 10926847110, 10786526366, 10645379101, 10503396026, 10360567633, 10216905019,
  10072377260, 9926974061, 9780684867, 9633498784, 9485427107, 9336435808, 9186513014, 9035646519, 8883858048, 8731118432,
  8577362270, 8422630090, 8266895399, 8110121060, 7952332910, 7793470765, 7633570024, 7472556265, 7310450662, 7147224394,
  6982856608, 6817331361, 6650624346, 6482710050, 6313569537, 6143179132, 5971514293, 5798551248, 5624257637, 5448629371,
  5271611063, 5093170822, 4913275024, 4731887863, 4548971067, 4364484770, 4178385325, 3990627204, 3801160956, 3609945008,
  3416907356, 3221986044, 3025113864, 2826217090, 2625214796, 2422018281, 2216528658, 2008639977, 1798220665, 1585129160,
  1369202593, 1150250354, 928048491, 702323194, 472739103, 238868590, 0]

private def c172_out : List Nat :=
[0, 180416140, 360240436, 539472907, 718113572, 896162451, 1073619564, 1250484932, 1426758577, 1602440520,
  1777530783, 1952029388, 2125936359, 2299251719, 2471975491, 2644107700, 2815648370, 2986597525, 3156955190, 3326721390,
  3495896150, 3664479495, 3832471451, 3999872043, 4166681297, 4332899238, 4498525892, 4663561284, 4828005439, 4991858383,
  5155120140, 5317790735, 5479870193, 5641358537, 5802255792, 5962561981, 6122277127, 6281401253, 6439934380, 6597876530,
  6755227724, 6911987981, 7068157321, 7223735763, 7378723324, 7533120021, 7686925870, 7840140885, 7992765080, 8144798468,
  8296241060, 8447092866, 8597353894, 8747024152, 8896103646, 9044592379, 9192490354, 9339797572, 9486514032, 9632639731,
  9778174663, 9923118822, 10067472199, 10211234782, 10354406557, 10496987507, 10638977614, 10780376857, 10921185211, 11061402648,
  11201029138, 11340064648, 11478509141, 11616362577, 11753624912, 11890296098, 12026376084, 12161864814, 12296762229, 12431068264,
  12564782850, 12697905914, 12830437377, 12962377155, 13093725158, 13224481291, 13354645453, 13484217535, 13613197422, 13741584993,
  13869380117, 13996582657, 14123192466, 14249209389, 14374633278, 14499463995, 14623701410, 14747345401, 14870395857, 14992852679,
  15114715774, 15235985057, 15356660452, 15476741888, 15596229304, 15715122643, 15833421857, 15951126904, 16068237749, 16184754363,
  16300676724, 16416004815, 16530738626, 16644878153, 16758423397, 16871374365, 16983731069, 17095493527, 17206661762, 17317235801,
  17427215678, 17536601431, 17645393104, 17753590744, 17861194404, 17968204140, 18074620012, 18180442085, 18285670427, 18390305110,
  18494346209, 18597793803, 18700647974, 18802908807, 18904576391, 19005650817, 19106132179, 19206020575, 19305316105, 19404018870,
  19502128975, 19599646527, 19696571636, 19792904413, 19888644971, 19983793424, 20078349887, 20172314478, 20265687316, 20358468521,
  20450658213, 20542256515, 20633263549, 20723679439, 20813504308, 20902738282, 20991381485, 21079434042, 21166896078, 21253767718,
  21340049087, 21425740309, 21510841508, 21595352808, 21679274331, 21762606199, 21845348533, 21927501452, 22009065075, 22090039519,
  22170424900, 22250221331, 22329428924, 22408047790, 22486078037, 22563519770, 22640373096, 22716638124, 22792314961, 22867403710,
  22941904471, 23015817339, 23089142408, 23161879767, 23234029500, 23305591690, 23376566417, 23446953755, 23516753774, 23585966539,
  23654592109, 23722630538, 23790081875, 23856946164, 23923223443, 23988913744, 24054017092, 24118533508, 24182463004, 24245805588,
  24308561259, 24370730012, 24432311836, 24493306710, 24553714607, 24613535491, 24672769318, 24731416036, 24789475585, 24846947895,
  24903832887, 24960130473, 25015840555, 25070963025, 25125497765, 25179444647, 25232803532, 25285574271, 25337756702, 25389350651,
  25440355934, 25490772352, 25540599696, 25589837740, 25638486248, 25686544969, 25734013636, 25780891969, 25827179671, 25872876431,
  25917981921, 25962495795, 26006417691, 26049747228, 26092484007, 26134627610, 26176177597, 26217133511, 26257494871, 26297261174,
  26336431895, 26375006484, 26412984365, 26450364938, 26487147573, 26523331613, 26558916371, 26593901129, 26628285136, 26662067606,
  26695247717, 26727824608, 26759797377, 26791165080, 26821926725, 26852081273, 26881627630, 26910564647, 26938891111, 26966605742,
  26993707187, 27020194009, 27046064678, 27071317559, 27095950886, 27119966027, 27143364331, 27166147130, 27188315737, 27209871807,
  27230817142, 27251152986, 27270880565, 27290001061, 27308515665, 27326425549, 27343731869, 27360435761, 27376538319, 27392040645,
  27406943823, 27421248919, 27434956981, 27448069013, 27460585975, 27472508863, 27483838706, 27494576410, 27504722834, 27514278930,
  27523245603, 27531623767, 27539414459, 27546618500, 27553236665, 27559269739, 27564718547, 27569583837, 27573866338, 27577566761,
  27580685800, 27583224127, 27585182428, 27586561369, 27587361567, 27587583620, 27587228137, 27586295709, 27584786969, 27582702468,
  27580042645, 27576807981, 27572998938, 27568616503, 27563660643, 27558131792, 27552030365, 27545356756, 27538111339, 27530294468,
  27521906475, 27512947673, 27503418318, 27493318682, 27482649013, 27471409539, 27459600467, 27447221982, 27434274211, 27420757295,
  27406671353, 27392016481, 27376792753, 27361000183, 27344638799, 27327708605, 27310209583, 27292141691, 27273504862, 27254299005,
  27234524004, 27214179679, 27193265864, 27171782369, 27149728978, 27127105448, 27103911510, 27080147378, 27055813664, 27030909920,
  27005435758, 26979390673, 26952774133, 26925585664, 26897824672, 26869490534, 26840583148, 26811101825, 26781045843, 26750414448,
  26719206854, 26687422239, 26655059749, 26622118594, 26588597849, 26554496551, 26519813702, 26484548369, 26448699478, 26412265913,
  26375246628, 26337640427, 26299446406, 26260663393, 26221290061, 26181325035, 26140766897, 26099614180, 26057865491, 26015519266,
  25972573888, 25929027690, 25884878950, 25840126023, 25794767075, 25748800213, 25702223485, 25655035077, 25607233015, 25558814957,
  25509778809, 25460122337, 25409843102, 25358938831, 25307406914, 25255244961, 25202450165, 25149019857, 25094951216, 25040241317,
  24984887158, 24928885615, 24872233432, 24814927263, 24756963643, 24698338986, 24639049586, 24579091573, 24518461074, 24457153918,
  24395165772, 24332492132, 24269128313, 24205069434, 24140310412, 24074845938, 24008670470, 23941778211, 23874163156, 23805818915,
  23736738777, 23666915678, 23596342166, 23525010363, 23452911921, 23380037965, 23306379055, 23231925042, 23156665013, 23080587171,
  23003678680, 22925925476, 22847311985, 22767820774, 22687432025, 22606121897, 22524427404, 22442346842, 22359878479, 22277020575,
  22193832969, 22110342907, 22026455967, 21942170347, 21857479958, 21772387226, 21686890291, 21600987272, 21514676270, 21427950976,
  21340813842, 21253262908, 21165296191, 21076911690, 20988102860, 20898863070, 20809199364, 20719118868, 20628600970, 20537638813,
  20446248943, 20354424469, 20262167929, 20169501014, 20076387948, 19982821587, 19888804423, 19794343883, 19699427762, 19604053630,
  19508219019, 19411921451, 19315158406, 19217932438, 19120240999, 19022076335, 18923435790, 18824321952, 18724732132, 18624674251,
  18524134926, 18423095171, 18321562924, 18219535302, 18117102997, 18014091706, 17910581713, 17806570002, 17702053517, 17597029161,
  17491493792, 17385444225, 17278877231, 17171783631, 17064166009, 16956020994, 16847345166, 16738135053, 16628387132, 16518091638,
  16407251139, 16295861950, 16183920342, 16071422503, 15958358106, 15844729707, 15730533338, 15615764938, 15500420395, 15384495529,
  15267986093, 15150887766, 15033189228, 14914892949, 14795994384, 14676488911, 14556371824, 14435638336, 14314371348, 14192639233,
  14070260646, 13947245195, 13823572594, 13699237337, 13574249205, 13448587104, 13322245234, 13195312705, 13067688318, 12939365885,
  12810339123, 12680601587, 12550146714, 12418967818, 12287075190, 12154444658, 12021069093, 11886941170, 11752071435, 11616434199,
  11480021662, 11342844522, 11204875832, 11066164775, 10926664480, 10786346682, 10645202363, 10503222234, 10360396787, 10216737119,
  10072212305, 9926812051, 9780525803, 9633342665, 9485273934, 9336285580, 9186365731, 9035502182, 8883716657, 8730979987,
  8577226771, 8422497537, 8266765792, 8109994399, 7952209195, 7793349995, 7633452199, 7472441386, 7310338728, 7147115406,
  6982750565, 6817228264, 6650524195, 6482612845, 6313475278, 6143087819, 5971425925, 5798465826, 5624175161, 5448549841,
  5271534478, 5093097182, 4913204329, 4731820113, 4548906262, 4364422911, 4178326412, 3990571237, 3801107934, 3609894931,
  3416860225, 3221941858, 3025072624, 2826178795, 2625179447, 2421985878, 2216499201, 2008613465, 1798197099, 1585108540,
  1369184918, 1150235625, 928036707, 702314356, 472733211, 238865644, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 606 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 476 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102512559 103307230 1000000 tailC_130_1024 476 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 328140464965 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    328140464965 * 794671 ^ 100 ≤ 35 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 35 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 606, (runPrimalTours 606 130 1024 100 (gsInitList180 606)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 606) (b := 130) (epsP := 1024) (s_sub_b := 476) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102512559) (bp := 103307230) (p := 794671) (q := 1000000)
    (D := 1000000000) (A := 328140464965) (B := 35) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 606 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 437) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 606 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 436) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 606 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 435) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 606 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 434) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 606 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 434) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 606 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 606 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 606 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 606 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 606 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 606 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 606 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 606 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 180415440 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 606 W14_D_FIN W14_EPS_172 (runCone 606 w14OuterCone c172_out) = 180415440 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 180415440 D24 (2163300 * 2163300) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 606 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 606 606 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 606 606 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 606, (gsSchedUQ24_180 606 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 606 w14OuterStages = (runPrimalTours 606 172 W14_EPS_172 19 (runPrimalTours 606 171 W14_EPS_172 3 (runPrimalTours 606 170 W14_EPS_172 4 (runPrimalTours 606 169 W14_EPS_172 3 (runPrimalTours 606 130 W14_EPS_PRE 100 (gsInitList180 606)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 606 w14OuterStages = (runPrimalTours 606 172 44000 19 (runPrimalTours 606 171 44000 3 (runPrimalTours 606 170 44000 4 (runPrimalTours 606 169 44000 3 (runPrimalTours 606 130 1024 100 (gsInitList180 606)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 606, (runPrimalTours 606 169 44000 3 (runPrimalTours 606 130 1024 100 (gsInitList180 606))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 606, (runPrimalTours 606 170 44000 4 (runPrimalTours 606 169 44000 3 (runPrimalTours 606 130 1024 100 (gsInitList180 606)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 606, (runPrimalTours 606 171 44000 3 (runPrimalTours 606 170 44000 4 (runPrimalTours 606 169 44000 3 (runPrimalTours 606 130 1024 100 (gsInitList180 606))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 606 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 606) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 606) (le_refl 606)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 606) (le_refl 606)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 180415440 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 606 W14_D_FIN W14_EPS_172
            (runCone 606 w14OuterCone (gsSchedUQ24_180 606 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 606 W14_D_FIN W14_EPS_172 (runCone 606 w14OuterCone c172_out) := hmono_n
      _ = 180415440 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((180415440 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2163300 * 2163300 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
