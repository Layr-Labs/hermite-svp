import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 981` Hermite Multiplier (`gamma = 60554636 / 10000 = 6055.463600`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x18 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `292216021` (`gamma_exact = 6055.462672 <= 6055.463600`).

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
def W14_GAMMA_NUM : Nat := 60554636
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 18 W14_EPS_172
  , .primal 171 6 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2475370240, 4945688704, 7410955392, 9871170304, 12326333440, 14776444800, 17221504384, 19661512192, 22096468224,
  24526372480, 26951224960, 29371025664, 31785774592, 34195471744, 36600117120, 38999710720, 41394252544, 43783742592, 46168180864,
  48547567360, 50921902080, 53291185024, 55655416192, 58014595584, 60368723200, 62717799040, 65061823104, 67400795392, 69734715904,
  72063584640, 74387401600, 76706166784, 79019880192, 81328541824, 83632151680, 85930709760, 88224216064, 90512670592, 92796073344,
  95074424320, 97347723520, 99615970944, 101879166592, 104137310464, 106390402560, 108638442880, 110881431424, 113119368192, 115352253184,
  117580086400, 119802867840, 122020597504, 124233275392, 126440901504, 128643475840, 130840998400, 133033469184, 135220888192, 137403255424,
  139580570880, 141752834560, 143920046464, 146082206592, 148239314944, 150391371520, 152538376320, 154680329344, 156817230592, 158949080064,
  161075877760, 163197623680, 165314317824, 167425960192, 169532550784, 171634089600, 173730576640, 175822011904, 177908395392, 179989727104,
  182066007040, 184137235200, 186203411584, 188264536192, 190320609024, 192371630080, 194417599360, 196458516864, 198494382592, 200525196544,
  202550958720, 204571669120, 206587327744, 208597934592, 210603489664, 212603992960, 214599444480, 216589844224, 218575192192, 220555488384,
  222530732800, 224500925440, 226466066304, 228426155392, 230381192704, 232331178240, 234276112000, 236215993984, 238150824192, 240080602624,
  242005329280, 243925004160, 245839627264, 247749198592, 249653718144, 251553185920, 253447601920, 255336966144, 257221278592, 259100539264,
  260974748160, 262843905280, 264708010624, 266567064192, 268421065984, 270270016000, 272113914240, 273952760704, 275786555392, 277615298304,
  279438989440, 281257628800, 283071216384, 284879752192, 286683236224, 288481668480, 290275048960, 292063377664, 293846654592, 295624879744,
  297398053120, 299166174720, 300929244544, 302687262592, 304440228864, 306188143360, 307931006080, 309668817024, 311401576192, 313129283584,
  314851939200, 316569543040, 318282095104, 319989595392, 321692043904, 323389440640, 325081785600, 326769078784, 328451320192, 330128509824,
  331800647680, 333467733760, 335129768064, 336786750592, 338438681344, 340085560320, 341727387520, 343364162944, 344995886592, 346622558464,
  348244178560, 349860746880, 351472263424, 353078728192, 354680141184, 356276502400, 357867811840, 359454069504, 361035275392, 362611429504,
  364182531840, 365748582400, 367309581184, 368865528192, 370416423424, 371962266880, 373503058560, 375038798464, 376569486592, 378095122944,
  379615707520, 381131240320, 382641721344, 384147150592, 385647528064, 387142853760, 388633127680, 390118349824, 391598520192, 393073638784,
  394543705600, 396008720640, 397468683904, 398923595392, 400373455104, 401818263040, 403258019200, 404692723584, 406122376192, 407546977024,
  408966526080, 410381023360, 411790468864, 413194862592, 414594204544, 415988494720, 417377733120, 418761919744, 420141054592, 421515137664,
  422884168960, 424248148480, 425607076224, 426960952192, 428309776384, 429653548800, 430992269440, 432325938304, 433654555392, 434978120704,
  436296634240, 437610096000, 438918505984, 440221864192, 441520170624, 442813425280, 444101628160, 445384779264, 446662878592, 447935926144,
  449203921920, 450466865920, 451724758144, 452977598592, 454225387264, 455468124160, 456705809280, 457938442624, 459166024192, 460388553984,
  461606032000, 462818458240, 464025832704, 465228155392, 466425426304, 467617645440, 468804812800, 469986928384, 471163992192, 472336004224,
  473502964480, 474664872960, 475821729664, 476973534592, 478120287744, 479261989120, 480398638720, 481530236544, 482656782592, 483778276864,
  484894719360, 486006110080, 487112449024, 488213736192, 489309971584, 490401155200, 491487287040, 492568367104, 493644395392, 494715371904,
  495781296640, 496842169600, 497897990784, 498948760192, 499994477824, 501035143680, 502070757760, 503101320064, 504126830592, 505147289344,
  506162696320, 507173051520, 508178354944, 509178606592, 510173806464, 511163954560, 512149050880, 513129095424, 514104088192, 515074029184,
  516038918400, 516998755840, 517953541504, 518903275392, 519847957504, 520787587840, 521722166400, 522651693184, 523576168192, 524495591424,
  525409962880, 526319282560, 527223550464, 528122766592, 529016930944, 529906043520, 530790104320, 531669113344, 532543070592, 533411976064,
  534275829760, 535134631680, 535988381824, 536837080192, 537680726784, 538519321600, 539352864640, 540181355904, 541004795392, 541823183104,
  542636519040, 543444803200, 544248035584, 545046216192, 545839345024, 546627422080, 547410447360, 548188420864, 548961342592, 549729212544,
  550492030720, 551249797120, 552002511744, 552750174592, 553492785664, 554230344960, 554962852480, 555690308224, 556412712192, 557130064384,
  557842364800, 558549613440, 559251810304, 559948955392, 560641048704, 561328090240, 562010080000, 562687017984, 563358904192, 564025738624,
  564687521280, 565344252160, 565995931264, 566642558592, 567284134144, 567920657920, 568552129920, 569178550144, 569799918592, 570416235264,
  571027500160, 571633713280, 572234874624, 572830984192, 573422041984, 574008048000, 574589002240, 575164904704, 575735755392, 576301554304,
  576862301440, 577417996800, 577968640384, 578514232192, 579054772224, 579590260480, 580120696960, 580646081664, 581166414592, 581681695744,
  582191925120, 582697102720, 583197228544, 583692302592, 584182324864, 584667295360, 585147214080, 585622081024, 586091896192, 586556659584,
  587016371200, 587471031040, 587920639104, 588365195392, 588804699904, 589239152640, 589668553600, 590092902784, 590512200192, 590926445824,
  591335639680, 591739781760, 592138872064, 592532910592, 592921897344, 593305832320, 593684715520, 594058546944, 594427326592, 594791054464,
  595149730560, 595503354880, 595851927424, 596195448192, 596533917184, 596867334400, 597195699840, 597519013504, 597837275392, 598150485504,
  598458643840, 598761750400, 599059805184, 599352808192, 599640759424, 599923658880, 600201506560, 600474302464, 600742046592, 601004738944,
  601262379520, 601514968320, 601762505344, 602004990592, 602242424064, 602474805760, 602702135680, 602924413824, 603141640192, 603353814784,
  603560937600, 603763008640, 603960027904, 604151995392, 604338911104, 604520775040, 604697587200, 604869347584, 605036056192, 605197713024,
  605354318080, 605505871360, 605652372864, 605793822592, 605930220544, 606061566720, 606187861120, 606309103744, 606425294592, 606536433664,
  606642520960, 606743556480, 606839540224, 606930472192, 607016352384, 607097180800, 607172957440, 607243682304, 607309355392, 607369976704,
  607425546240, 607476064000, 607521529984, 607561944192, 607597306624, 607627617280, 607652876160, 607673083264, 607688238592, 607698342144,
  607703393920, 607703393920, 607698342144, 607688238592, 607673083264, 607652876160, 607627617280, 607597306624, 607561944192, 607521529984,
  607476064000, 607425546240, 607369976704, 607309355392, 607243682304, 607172957440, 607097180800, 607016352384, 606930472192, 606839540224,
  606743556480, 606642520960, 606536433664, 606425294592, 606309103744, 606187861120, 606061566720, 605930220544, 605793822592, 605652372864,
  605505871360, 605354318080, 605197713024, 605036056192, 604869347584, 604697587200, 604520775040, 604338911104, 604151995392, 603960027904,
  603763008640, 603560937600, 603353814784, 603141640192, 602924413824, 602702135680, 602474805760, 602242424064, 602004990592, 601762505344,
  601514968320, 601262379520, 601004738944, 600742046592, 600474302464, 600201506560, 599923658880, 599640759424, 599352808192, 599059805184,
  598761750400, 598458643840, 598150485504, 597837275392, 597519013504, 597195699840, 596867334400, 596533917184, 596195448192, 595851927424,
  595503354880, 595149730560, 594791054464, 594427326592, 594058546944, 593684715520, 593305832320, 592921897344, 592532910592, 592138872064,
  591739781760, 591335639680, 590926445824, 590512200192, 590092902784, 589668553600, 589239152640, 588804699904, 588365195392, 587920639104,
  587471031040, 587016371200, 586556659584, 586091896192, 585622081024, 585147214080, 584667295360, 584182324864, 583692302592, 583197228544,
  582697102720, 582191925120, 581681695744, 581166414592, 580646081664, 580120696960, 579590260480, 579054772224, 578514232192, 577968640384,
  577417996800, 576862301440, 576301554304, 575735755392, 575164904704, 574589002240, 574008048000, 573422041984, 572830984192, 572234874624,
  571633713280, 571027500160, 570416235264, 569799918592, 569178550144, 568552129920, 567920657920, 567284134144, 566642558592, 565995931264,
  565344252160, 564687521280, 564025738624, 563358904192, 562687017984, 562010080000, 561328090240, 560641048704, 559948955392, 559251810304,
  558549613440, 557842364800, 557130064384, 556412712192, 555690308224, 554962852480, 554230344960, 553492785664, 552750174592, 552002511744,
  551249797120, 550492030720, 549729212544, 548961342592, 548188420864, 547410447360, 546627422080, 545839345024, 545046216192, 544248035584,
  543444803200, 542636519040, 541823183104, 541004795392, 540181355904, 539352864640, 538519321600, 537680726784, 536837080192, 535988381824,
  535134631680, 534275829760, 533411976064, 532543070592, 531669113344, 530790104320, 529906043520, 529016930944, 528122766592, 527223550464,
  526319282560, 525409962880, 524495591424, 523576168192, 522651693184, 521722166400, 520787587840, 519847957504, 518903275392, 517953541504,
  516998755840, 516038918400, 515074029184, 514104088192, 513129095424, 512149050880, 511163954560, 510173806464, 509178606592, 508178354944,
  507173051520, 506162696320, 505147289344, 504126830592, 503101320064, 502070757760, 501035143680, 499994477824, 498948760192, 497897990784,
  496842169600, 495781296640, 494715371904, 493644395392, 492568367104, 491487287040, 490401155200, 489309971584, 488213736192, 487112449024,
  486006110080, 484894719360, 483778276864, 482656782592, 481530236544, 480398638720, 479261989120, 478120287744, 476973534592, 475821729664,
  474664872960, 473502964480, 472336004224, 471163992192, 469986928384, 468804812800, 467617645440, 466425426304, 465228155392, 464025832704,
  462818458240, 461606032000, 460388553984, 459166024192, 457938442624, 456705809280, 455468124160, 454225387264, 452977598592, 451724758144,
  450466865920, 449203921920, 447935926144, 446662878592, 445384779264, 444101628160, 442813425280, 441520170624, 440221864192, 438918505984,
  437610096000, 436296634240, 434978120704, 433654555392, 432325938304, 430992269440, 429653548800, 428309776384, 426960952192, 425607076224,
  424248148480, 422884168960, 421515137664, 420141054592, 418761919744, 417377733120, 415988494720, 414594204544, 413194862592, 411790468864,
  410381023360, 408966526080, 407546977024, 406122376192, 404692723584, 403258019200, 401818263040, 400373455104, 398923595392, 397468683904,
  396008720640, 394543705600, 393073638784, 391598520192, 390118349824, 388633127680, 387142853760, 385647528064, 384147150592, 382641721344,
  381131240320, 379615707520, 378095122944, 376569486592, 375038798464, 373503058560, 371962266880, 370416423424, 368865528192, 367309581184,
  365748582400, 364182531840, 362611429504, 361035275392, 359454069504, 357867811840, 356276502400, 354680141184, 353078728192, 351472263424,
  349860746880, 348244178560, 346622558464, 344995886592, 343364162944, 341727387520, 340085560320, 338438681344, 336786750592, 335129768064,
  333467733760, 331800647680, 330128509824, 328451320192, 326769078784, 325081785600, 323389440640, 321692043904, 319989595392, 318282095104,
  316569543040, 314851939200, 313129283584, 311401576192, 309668817024, 307931006080, 306188143360, 304440228864, 302687262592, 300929244544,
  299166174720, 297398053120, 295624879744, 293846654592, 292063377664, 290275048960, 288481668480, 286683236224, 284879752192, 283071216384,
  281257628800, 279438989440, 277615298304, 275786555392, 273952760704, 272113914240, 270270016000, 268421065984, 266567064192, 264708010624,
  262843905280, 260974748160, 259100539264, 257221278592, 255336966144, 253447601920, 251553185920, 249653718144, 247749198592, 245839627264,
  243925004160, 242005329280, 240080602624, 238150824192, 236215993984, 234276112000, 232331178240, 230381192704, 228426155392, 226466066304,
  224500925440, 222530732800, 220555488384, 218575192192, 216589844224, 214599444480, 212603992960, 210603489664, 208597934592, 206587327744,
  204571669120, 202550958720, 200525196544, 198494382592, 196458516864, 194417599360, 192371630080, 190320609024, 188264536192, 186203411584,
  184137235200, 182066007040, 179989727104, 177908395392, 175822011904, 173730576640, 171634089600, 169532550784, 167425960192, 165314317824,
  163197623680, 161075877760, 158949080064, 156817230592, 154680329344, 152538376320, 150391371520, 148239314944, 146082206592, 143920046464,
  141752834560, 139580570880, 137403255424, 135220888192, 133033469184, 130840998400, 128643475840, 126440901504, 124233275392, 122020597504,
  119802867840, 117580086400, 115352253184, 113119368192, 110881431424, 108638442880, 106390402560, 104137310464, 101879166592, 99615970944,
  97347723520, 95074424320, 92796073344, 90512670592, 88224216064, 85930709760, 83632151680, 81328541824, 79019880192, 76706166784,
  74387401600, 72063584640, 69734715904, 67400795392, 65061823104, 62717799040, 60368723200, 58014595584, 55655416192, 53291185024,
  50921902080, 48547567360, 46168180864, 43783742592, 41394252544, 38999710720, 36600117120, 34195471744, 31785774592, 29371025664,
  26951224960, 24526372480, 22096468224, 19661512192, 17221504384, 14776444800, 12326333440, 9871170304, 7410955392, 4945688704,
  2475370240, 0]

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

private def sStar130 : List Nat :=
[0, 353139098, 705558691, 1057258779, 1408239362, 1758500441, 2108042015, 2456864084, 2804966648, 3152349707,
  3499013261, 3844957310, 4190181854, 4534686893, 4878472427, 5221538456, 5563884981, 5905512001, 6246419516, 6586607526,
  6926076031, 7264825031, 7602854526, 7940164516, 8276755001, 8612625981, 8947777456, 9282209426, 9615921891, 9948914852,
  10281188308, 10612742259, 10943576705, 11273691646, 11603087082, 11931763012, 12259719437, 12586956357, 12913473772, 13239271682,
  13564350087, 13888708987, 14212348382, 14535268272, 14857468657, 15178949536, 15499710910, 15819752779, 16139075143, 16457678002,
  16775561355, 17092725203, 17409169546, 17724894383, 18039899715, 18354185542, 18667751863, 18980598679, 19292725990, 19604133795,
  19914822095, 20224790889, 20534040178, 20842569961, 21150380239, 21457471011, 21763842278, 22069494039, 22374426295, 22678639045,
  22982132290, 23284906029, 23586960263, 23888294991, 24188910214, 24488805931, 24787982143, 25086438849, 25384176050, 25681193746,
  25977491936, 26273070621, 26567929800, 26862069474, 27155489643, 27448190306, 27740171464, 28031433117, 28321975264, 28611797906,
  28900901043, 29189284675, 29476948802, 29763893424, 30050118541, 30335624153, 30620410260, 30904476862, 31187823959, 31470451551,
  31752359638, 32033548220, 32314017298, 32593766871, 32872796939, 33151107503, 33428698562, 33705570117, 33981722167, 34257154713,
  34531867755, 34805861292, 35079135325, 35351689854, 35623524878, 35894640398, 36165036414, 36434712926, 36703669934, 36971907438,
  37239425438, 37506223933, 37772302924, 38037662411, 38302302394, 38566222873, 38829423848, 39091905319, 39353667286, 39614709749,
  39875032708, 40134636163, 40393520113, 40651684559, 40909129501, 41165854939, 41421860872, 41677147301, 41931714226, 42185561646,
  42438689562, 42691097973, 42942786879, 43193756281, 43444006178, 43693536570, 43942347457, 44190438839, 44437810716, 44684463088,
  44930395954, 45175609315, 45420103170, 45663877520, 45906932364, 46149267702, 46390883535, 46631779862, 46871956683, 47111413997,
  47350151805, 47588170107, 47825468902, 48062048191, 48297907973, 48533048248, 48767469017, 49001170279, 49234152034, 49466414282,
  49697957023, 49928780256, 50158883982, 50388268201, 50616932912, 50844878116, 51072103813, 51298610002, 51524396684, 51749463858,
  51973811525, 52197439684, 52420348336, 52642537480, 52864007117, 53084757246, 53304787868, 53524098982, 53742690589, 53960562689,
  54177715282, 54394148368, 54609861947, 54824856019, 55039130584, 55252685643, 55465521196, 55677637242, 55889033782, 56099710817,
  56309668346, 56518906370, 56727424888, 56935223901, 57142303410, 57348663414, 57554303914, 57759224910, 57963426402, 58166908391,
  58369670876, 58571713858, 58773037338, 58973641315, 59173525790, 59372690763, 59571136234, 59768862204, 59965868673, 60162155641,
  60357723108, 60552571075, 60746699541, 60940108507, 61132797973, 61324767940, 61516018407, 61706549375, 61896360843, 62085452812,
  62273825282, 62461478253, 62648411725, 62834625698, 63020120171, 63204895145, 63388950620, 63572286596, 63754903073, 63936800050,
  64117977528, 64298435506, 64478173984, 64657192962, 64835492439, 65013072415, 65189932890, 65366073864, 65541495336, 65716197306,
  65890179774, 66063442739, 66235986201, 66407810159, 66578914613, 66749299563, 66918965008, 67087910947, 67256137380, 67423644307,
  67590431726, 67756499638, 67921848042, 68086476937, 68250386323, 68413576199, 68576046564, 68737797419, 68898828762, 69059140593,
  69218732911, 69377605716, 69535759008, 69693192786, 69849907049, 70005901797, 70161177029, 70315732745, 70469568945, 70622685628,
  70775082794, 70926760443, 71077718574, 71227957187, 71377476282, 71526275858, 71674355916, 71821716455, 71968357475, 72114278976,
  72259480958, 72403963422, 72547726367, 72690769793, 72833093701, 72974698091, 73115582963, 73255748318, 73395194156, 73533920478,
  73671927284, 73809214574, 73945782350, 74081630612, 74216759361, 74351168597, 74484858322, 74617828536, 74750079240, 74881610436,
  75012422124, 75142514306, 75271886982, 75400540154, 75528473824, 75655687992, 75782182660, 75907957830, 76033013502, 76157349679,
  76280966362, 76403863552, 76526041251, 76647499460, 76768238181, 76888257415, 77007557164, 77126137430, 77243998214, 77361139517,
  77477561341, 77593263688, 77708246558, 77822509953, 77936053874, 78048878323, 78160983300, 78272368806, 78383034842, 78492981409,
  78602208507, 78710716137, 78818504299, 78925572992, 79031922217, 79137551973, 79242462260, 79346653078, 79450124425, 79552876301,
  79654908705, 79756221635, 79856815090, 79956689068, 80055843567, 80154278586, 80251994123, 80348990175, 80445266740, 80540823816,
  80635661400, 80729779490, 80823178082, 80915857174, 81007816763, 81099056846, 81189577420, 81279378481, 81368460027, 81456822054,
  81544464559, 81631387539, 81717590990, 81803074909, 81887839293, 81971884139, 82055209443, 82137815202, 82219701413, 82300868073,
  82381315179, 82461042728, 82540050718, 82618339145, 82695908007, 82772757302, 82848887028, 82924297182, 82998987762, 83072958767,
  83146210195, 83218742044, 83290554314, 83361647003, 83432020110, 83501673635, 83570607578, 83638821938, 83706316716, 83773091912,
  83839147527, 83904483562, 83969100017, 84032996895, 84096174197, 84158631924, 84220370080, 84281388666, 84341687686, 84401267143,
  84460127040, 84518267381, 84575688169, 84632389409, 84688371106, 84743633264, 84798175888, 84851998984, 84905102557, 84957486613,
  85009151157, 85060096197, 85110321738, 85159827788, 85208614353, 85256681441, 85304029058, 85350657212, 85396565911, 85441755162,
  85486224974, 85529975354, 85573006310, 85615317850, 85656909983, 85697782716, 85737936057, 85777370015, 85816084597, 85854079812,
  85891355667, 85927912169, 85963749326, 85998867146, 86033265635, 86066944799, 86099904645, 86132145179, 86163666406, 86194468331,
  86224550958, 86253914291, 86282558334, 86310483088, 86337688556, 86364174738, 86389941634, 86414989243, 86439317563, 86462926591,
  86485816322, 86507986751, 86529437870, 86550169671, 86570182144, 86589475276, 86608049054, 86625903463, 86643038486, 86659454106,
  86675150304, 86690127061, 86704384357, 86717922170, 86730740479, 86742839263, 86754218499, 86764878164, 86774818237, 86784038695,
  86792539515, 86800320675, 86807382153, 86813723928, 86819345979, 86824248285, 86828430826, 86831893583, 86834636537, 86836659670,
  86837962966, 86838546408, 86838409981, 86837553671, 86835977466, 86833681353, 86830665322, 86826929363, 86822473468, 86817297630,
  86811401843, 86804786103, 86797450407, 86789394753, 86780619141, 86771123572, 86760908048, 86749972574, 86738317155, 86725941798,
  86712846512, 86699031307, 86684496194, 86669241187, 86653266301, 86636571551, 86619156956, 86601022534, 86582168306, 86562594294,
  86542300521, 86521287012, 86499553792, 86477100889, 86453928330, 86430036146, 86405424366, 86380093023, 86354042149, 86327271777,
  86299781942, 86271572680, 86242644026, 86212996017, 86182628691, 86151542086, 86119736240, 86087211193, 86053966984, 86020003652,
  85985321237, 85949919780, 85913799320, 85876959897, 85839401550, 85801124319, 85762128243, 85722413360, 85681979708, 85640827324,
  85598956245, 85556366505, 85513058139, 85469031180, 85424285659, 85378821606, 85332639049, 85285738015, 85238118529, 85189780613,
  85140724287, 85090949569, 85040456474, 84989245014, 84937315198, 84884667032, 84831300519, 84777215657, 84722412442, 84666890865,
  84610650913, 84553692568, 84496015807, 84437620602, 84378506920, 84318674723, 84258123965, 84196854596, 84134866558, 84072159786,
  84008734208, 83944589744, 83879726305, 83814143795, 83747842107, 83680821125, 83613080723, 83544620764, 83475441099, 83405541566,
  83334921991, 83263582186, 83191521946, 83118741051, 83045239262, 82971016360, 82896072142, 82820406424, 82744019037, 82666909829,
  82589078663, 82510525423, 82431250004, 82351252315, 82270532280, 82189089837, 82106924937, 82024037545, 81940427639, 81856095209,
  81771040257, 81685262796, 81598762852, 81511540460, 81423595668, 81334928532, 81245539118, 81155427502, 81064593770, 80973038015,
  80880760339, 80787760852, 80694039671, 80599596921, 80504432734, 80408547249, 80311940610, 80214612967, 80116564476, 80017795299,
  79918305600, 79818095550, 79717165324, 79615515099, 79513145057, 79410055387, 79306246292, 79201717975, 79096470640, 78990504493,
  78883819740, 78776416587, 78668295241, 78559455906, 78449898792, 78339624107, 78228632057, 78116922845, 78004496672, 77891353736,
  77777494232, 77662918351, 77547626280, 77431618202, 77314894295, 77197454733, 77079299684, 76960429310, 76840843767, 76720543206,
  76599527772, 76477797604, 76355352833, 76232193582, 76108319964, 75983732083, 75858430035, 75732413905, 75605683766, 75478239682,
  75350081704, 75221209873, 75091624215, 74961324746, 74830311465, 74698584361, 74566143409, 74432988565, 74299119772, 74164536956,
  74029240024, 73893228869, 73756503362, 73619063359, 73480908693, 73342039178, 73202454608, 73062154753, 72921139361, 72779408157,
  72636960841, 72493797087, 72349916543, 72205318830, 72060003539, 71913970232, 71767218442, 71619747668, 71471557377, 71322646999,
  71173015928, 71022663519, 70871589087, 70719791906, 70567271205, 70414026166, 70260055924, 70105359562, 69949936109, 69793784537,
  69636903757, 69479292615, 69320949888, 69161874280, 69002064417, 68841518840, 68680235997, 68518214237, 68355451800, 68191946803,
  68027697230, 67862700911, 67696955502, 67530458449, 67363211874, 67195217945, 67026478710, 66856996056, 66686771915, 66515808183,
  66344107439, 66171670901, 65998500396, 65824597713, 65649964605, 65474602785, 65298513932, 65121699685, 64944161647, 64765901338,
  64586920285, 64407219979, 64226801873, 64045667381, 63863817880, 63681254660, 63497979023, 63313992231, 63129295509, 62943890042,
  62757776927, 62570957272, 62383432146, 62195202579, 62006269561, 61816634043, 61626296935, 61435259108, 61243521338, 61051084416,
  60857949089, 60664116065, 60469586010, 60274359548, 60078437936, 59881822947, 59684514945, 59486514366, 59287821487, 59088436540,
  58888359830, 58687591498, 58486131639, 58283981033, 58081139676, 57877607516, 57673384453, 57468470339, 57262864976, 57056568116,
  56849579593, 56641899056, 56433526101, 56224460273, 56014701199, 55804248313, 55593100993, 55381258705, 55168720711, 54955486657,
  54741555831, 54526927310, 54311600109, 54095573178, 53878845403, 53661415763, 53443283008, 53224445819, 53004902805, 52784652503,
  52563693547, 52342024320, 52119643128, 51896548194, 51672737924, 51448210510, 51222963656, 50996995396, 50770303575, 50542885769,
  50314739771, 50085862930, 49856252886, 49625906726, 49394821721, 49162994944, 48930423328, 48697103709, 48463032759, 48228206981,
  47992622759, 47756276322, 47519163742, 47281280936, 47042623606, 46803187454, 46562967791, 46321959719, 46080158120, 45837557639,
  45594152669, 45349937341, 45104905495, 44859050669, 44612366072, 44364844646, 44116478834, 43867260663, 43617181705, 43366233031,
  43114405160, 42861688004, 42608070795, 42353542034, 42098089305, 41841699200, 41584357169, 41326047316, 41066752154, 40806452242,
  40545125735, 40282747724, 40019288511, 39755353650, 39490951063, 39226067371, 38960683589, 38694807660, 38428436702, 38161661411,
  37894307486, 37626455214, 37358101582, 37089243538, 36819877986, 36550001789, 36279611764, 36008704686, 35737271379, 35465314431,
  35192830473, 34919816089, 34646267811, 34372182119, 34097549252, 33822371782, 33546646027, 33270368263, 32993534680, 32716134957,
  32438171653, 32159640804, 31880538354, 31600860196, 31320602153, 31039759983, 30758329369, 30476298997, 30193671341, 29910441862,
  29626605941, 29342158878, 29057095892, 28771499889, 28485439247, 28198732628, 27911389644, 27623390016, 27334728243, 27045414113,
  26755426538, 26464759725, 26173502790, 25881554541, 25588908797, 25295559282, 25001499558, 24706723070, 24411223140, 24115010066,
  23818059686, 23520364878, 23221918326, 22922730585, 22622775974, 22322046704, 22020553483, 21718269373, 21415243567, 21111429205,
  20806798033, 20501341045, 20195048963, 19887912291, 19579942139, 19271107596, 18961398380, 18650803951, 18339313428, 18026938123,
  17713644021, 17399419267, 17084251672, 16768162978, 16451124035, 16133069460, 15814039801, 15494008586, 15172938700, 14850856002,
  14527700332, 14203507114, 13878201953, 13551806049, 13224290611, 12895634817, 12565822756, 12234830155, 11902631537, 11569208004,
  11234535922, 10898590792, 10561348889, 10222777902, 9882873795, 9541581237, 9198868399, 8854701722, 8509045473, 8161861458,
  7813109896, 7462747232, 7110728041, 6757002984, 6401530615, 6044239070, 5685066551, 5323946029, 4960803982, 4595559721,
  4228124820, 3858400719, 3486281856, 3111637138, 2734325599, 2354185137, 1971026166, 1584626165, 1194713474, 800956314,
  402934220, 0]

private def eVec130 : List Nat :=
[0, 3945508, 7887448, 11825781, 15760469, 19691475, 23618760, 27542288, 31462020, 35377919,
  39289947, 43198068, 47102244, 51002437, 54898611, 58790729, 62678753, 66562646, 70442372, 74317894,
  78189176, 82056180, 85918870, 89777209, 93631162, 97480692, 101325763, 105166338, 109002382, 112833858,
  116660731, 120482965, 124300524, 128113372, 131921474, 135724794, 139523297, 143316948, 147105711, 150889551,
  154668434, 158442323, 162211184, 165974983, 169733684, 173487253, 177235655, 180978856, 184716821, 188449516,
  192176907, 195898960, 199615640, 203326914, 207032747, 210733106, 214427957, 218117266, 221801001, 225479127,
  229151611, 232818419, 236479519, 240134878, 243784462, 247428239, 251066175, 254698238, 258324396, 261944615,
  265558864, 269167109, 272769319, 276365461, 279955504, 283539414, 287117161, 290688713, 294254037, 297813102,
  301365877, 304912330, 308452430, 311986145, 315513445, 319034297, 322548672, 326056538, 329557865, 333052622,
  336540778, 340022302, 343497165, 346965336, 350426785, 353881481, 357329396, 360770498, 364204757, 367632146,
  371052632, 374466188, 377872783, 381272389, 384664975, 388050514, 391428975, 394800331, 398164551, 401521608,
  404871473, 408214117, 411549511, 414877629, 418198440, 421511917, 424818033, 428116759, 431408067, 434691929,
  437968319, 441237208, 444498569, 447752375, 450998599, 454237213, 457468190, 460691504, 463907128, 467115035,
  470315198, 473507591, 476692188, 479868963, 483037888, 486198939, 489352089, 492497312, 495634583, 498763876,
  501885166, 504998426, 508103633, 511200759, 514289782, 517370674, 520443412, 523507971, 526564326, 529612453,
  532652326, 535683922, 538707217, 541722186, 544728806, 547727051, 550716900, 553698327, 556671310, 559635824,
  562591847, 565539355, 568478325, 571408734, 574330559, 577243778, 580148367, 583044304, 585931566, 588810131,
  591679978, 594541083, 597393424, 600236980, 603071729, 605897649, 608714719, 611522917, 614322221, 617112611,
  619894065, 622666562, 625430082, 628184603, 630930105, 633666567, 636393968, 639112289, 641821509, 644521608,
  647212566, 649894363, 652566979, 655230395, 657884590, 660529547, 663165244, 665791663, 668408785, 671016590,
  673615061, 676204178, 678783922, 681354275, 683915219, 686466735, 689008805, 691541411, 694064534, 696578158,
  699082264, 701576835, 704061854, 706537301, 709003162, 711459418, 713906052, 716343047, 718770388, 721188056,
  723596035, 725994309, 728382862, 730761677, 733130738, 735490029, 737839534, 740179238, 742509124, 744829178,
  747139384, 749439726, 751730189, 754010759, 756281420, 758542157, 760792956, 763033803, 765264682, 767485579,
  769696480, 771897371, 774088238, 776269067, 778439844, 780600556, 782751188, 784891728, 787022162, 789142477,
  791252660, 793352698, 795442577, 797522287, 799591813, 801651143, 803700265, 805739166, 807767835, 809786259,
  811794427, 813792327, 815779946, 817757274, 819724299, 821681010, 823627396, 825563444, 827489145, 829404488,
  831309462, 833204056, 835088259, 836962062, 838825455, 840678426, 842520966, 844353065, 846174713, 847985901,
  849786620, 851576858, 853356608, 855125860, 856884606, 858632835, 860370539, 862097710, 863814339, 865520417,
  867215937, 868900889, 870575265, 872239059, 873892261, 875534864, 877166860, 878788242, 880399002, 881999133,
  883588628, 885167480, 886735682, 888293226, 889840107, 891376317, 892901851, 894416701, 895920861, 897414326,
  898897090, 900369145, 901830488, 903281111, 904721010, 906150179, 907568612, 908976305, 910373253, 911759450,
  913134891, 914499572, 915853489, 917196636, 918529010, 919850605, 921161419, 922461447, 923750684, 925029128,
  926296774, 927553619, 928799660, 930034892, 931259314, 932472921, 933675711, 934867682, 936048829, 937219150,
  938378644, 939527307, 940665137, 941792133, 942908291, 944013610, 945108088, 946191724, 947264516, 948326461,
  949377560, 950417810, 951447210, 952465760, 953473458, 954470304, 955456297, 956431436, 957395720, 958349150,
  959291726, 960223446, 961144311, 962054321, 962953476, 963841777, 964719224, 965585817, 966441557, 967286446,
  968120483, 968943669, 969756007, 970557496, 971348139, 972127937, 972896891, 973655003, 974402275, 975138708,
  975864305, 976579068, 977282999, 977976100, 978658373, 979329822, 979990450, 980640257, 981279249, 981907427,
  982524794, 983131355, 983727112, 984312069, 984886229, 985449596, 986002174, 986543966, 987074977, 987595211,
  988104672, 988603364, 989091292, 989568460, 990034873, 990490536, 990935454, 991369630, 991793072, 992205784,
  992607770, 992999038, 993379591, 993749436, 994108579, 994457025, 994794780, 995121851, 995438243, 995743963,
  996039017, 996323412, 996597154, 996860251, 997112708, 997354532, 997585732, 997806313, 998016283, 998215650,
  998404421, 998582602, 998750203, 998907231, 999053693, 999189598, 999314953, 999429767, 999534048, 999627804,
  999711044, 999783776, 999846009, 999897752, 999939014, 999969803, 999990129, 1000000000, 999999426, 999988417,
  999966981, 999935129, 999892869, 999840212, 999777168, 999703746, 999619956, 999525809, 999421315, 999306483,
  999181325, 999045851, 998900072, 998743997, 998577638, 998401006, 998214112, 998016967, 997809581, 997591966,
  997364134, 997126095, 996877862, 996619446, 996350858, 996072111, 995783216, 995484185, 995175031, 994855765,
  994526400, 994186949, 993837423, 993477835, 993108198, 992728525, 992338829, 991939122, 991529418, 991109730,
  990680070, 990240454, 989790893, 989331401, 988861993, 988382682, 987893481, 987394405, 986885468, 986366684,
  985838067, 985299631, 984751391, 984193362, 983625558, 983047994, 982460684, 981863644, 981256889, 980640433,
  980014292, 979378481, 978733016, 978077912, 977413185, 976738850, 976054923, 975361419, 974658356, 973945748,
  973223612, 972491965, 971750822, 971000199, 970240114, 969470583, 968691622, 967903248, 967105478, 966298329,
  965481818, 964655962, 963820777, 962976282, 962122493, 961259428, 960387105, 959505540, 958614752, 957714758,
  956805575, 955887223, 954959718, 954023079, 953077323, 952122470, 951158536, 950185540, 949203502, 948212438,
  947212368, 946203310, 945185282, 944158304, 943122394, 942077571, 941023854, 939961262, 938889814, 937809528,
  936720425, 935622523, 934515841, 933400399, 932276216, 931143312, 930001706, 928851417, 927692466, 926524871,
  925348654, 924163832, 922970427, 921768457, 920557944, 919338906, 918111364, 916875339, 915630849, 914377915,
  913116558, 911846798, 910568654, 909282148, 907987300, 906684129, 905372657, 904052904, 902724891, 901388637,
  900044165, 898691494, 897330645, 895961639, 894584496, 893199238, 891805886, 890404460, 888994982, 887577475,
  886151959, 884718456, 883276988, 881827577, 880370246, 878905017, 877431913, 875950955, 874462167, 872965572,
  871461192, 869949051, 868429172, 866901577, 865366291, 863823337, 862272738, 860714518, 859148701, 857575310,
  855994370, 854405904, 852809938, 851206493, 849595596, 847977270, 846351539, 844718428, 843077962, 841430165,
  839775061, 838112675, 836443033, 834766158, 833082075, 831390810, 829692387, 827986832, 826274168, 824554421,
  822827617, 821093780, 819352935, 817605108, 815850324, 814088607, 812319984, 810544479, 808762117, 806972925,
  805176927, 803374148, 801564614, 799748350, 797925382, 796095735, 794259434, 792416504, 790566972, 788710862,
  786848200, 784979011, 783103320, 781221153, 779332536, 777437493, 775536050, 773628232, 771714065, 769793574,
  767866784, 765933720, 763994408, 762048874, 760097141, 758139236, 756175184, 754205009, 752228737, 750246393,
  748258003, 746263591, 744263182, 742256801, 740244474, 738226224, 736202078, 734172060, 732136195, 730094507,
  728047022, 725993765, 723934759, 721870029, 719799601, 717723499, 715641747, 713554369, 711461392, 709362837,
  707258731, 705149098, 703033961, 700913345, 698787274, 696655773, 694518864, 692376574, 690228924, 688075940,
  685917646, 683754064, 681585219, 679411135, 677231836, 675047344, 672857683, 670662878, 668462951, 666257926,
  664047826, 661832675, 659612495, 657387310, 655157159, 652922080, 650682109, 648437286, 646187648, 643933231,
  641674072, 639410208, 637141675, 634868509, 632590746, 630308420, 628021567, 625730222, 623434419, 621134193,
  618829578, 616520607, 614207314, 611889732, 609567894, 607241833, 604911582, 602577172, 600238636, 597896005,
  595549311, 593198585, 590843858, 588485161, 586122525, 583755979, 581385554, 579011280, 576633186, 574251301,
  571865656, 569476278, 567083196, 564686440, 562286036, 559882014, 557474401, 555063225, 552648513, 550230292,
  547808590, 545383432, 542954846, 540522859, 538087495, 535648782, 533206744, 530761408, 528312799, 525860942,
  523405862, 520947584, 518486133, 516021532, 513553806, 511082979, 508609076, 506132119, 503652132, 501169138,
  498683162, 496194224, 493702349, 491207559, 488709876, 486209322, 483705921, 481199693, 478690660, 476178844,
  473664266, 471146947, 468626910, 466104174, 463578760, 461050689, 458519981, 455986657, 453450736, 450912240,
  448371187, 445827596, 443281489, 440732884, 438181800, 435628256, 433072272, 430513865, 427953055, 425389861,
  422824300, 420256390, 417686150, 415113598, 412538752, 409961628, 407382246, 404800621, 402216771, 399630714,
  397042466, 394452045, 391859466, 389264747, 386667904, 384068953, 381467911, 378864793, 376259616, 373652395,
  371043147, 368431886, 365818629, 363203390, 360586185, 357967029, 355345936, 352722923, 350098003, 347471192,
  344842503, 342211952, 339579553, 336947154, 334314755, 331682356, 329049957, 326417558, 323785159, 321152760,
  318520361, 315887962, 313255563, 310623164, 307990765, 305358366, 302725967, 300093568, 297461169, 294828770,
  292196371, 289563972, 286931573, 284299174, 281666775, 279034376, 276401977, 273769578, 271137179, 268504780,
  265872381, 263239982, 260607583, 257975184, 255342785, 252710386, 250077987, 247445588, 244813189, 242180790,
  239548391, 236915992, 234283593, 231651194, 229018795, 226386396, 223753997, 221121598, 218489199, 215856800,
  213224400, 210592000, 207959600, 205327200, 202694800, 200062400, 197430000, 194797600, 192165200, 189532800,
  186900400, 184268000, 181635600, 179003200, 176370800, 173738400, 171106000, 168473600, 165841200, 163208800,
  160576400, 157944000, 155311600, 152679200, 150046800, 147414400, 144782000, 142149600, 139517200, 136884800,
  134252400, 131620000, 128987600, 126355200, 123722800, 121090400, 118458000, 115825600, 113193200, 110560800,
  107928400, 105296000, 102663600, 100031200, 97398800, 94766400, 92134000, 89501600, 86869200, 84236800,
  81604400, 78972000, 76339600, 73707200, 71074800, 68442400, 65810000, 63177600, 60545200, 57912800,
  55280400, 52648000, 50015600, 47383200, 44750800, 42118400, 39486000, 36853600, 34221200, 31588800,
  28956400, 26324000, 23691600, 21059200, 18426800, 15794400, 13162000, 10529600, 7897200, 5264800,
  2632400, 0]

private def u130 : List Nat :=
[0, 353139099, 705558692, 1057258780, 1408239363, 1758500442, 2108042016, 2456864085, 2804966649, 3152349708,
  3499013262, 3844957311, 4190181855, 4534686894, 4878472428, 5221538457, 5563884982, 5905512002, 6246419517, 6586607527,
  6926076032, 7264825032, 7602854527, 7940164517, 8276755002, 8612625982, 8947777457, 9282209427, 9615921892, 9948914853,
  10281188309, 10612742260, 10943576706, 11273691647, 11603087083, 11931763013, 12259719438, 12586956358, 12913473773, 13239271683,
  13564350088, 13888708988, 14212348383, 14535268273, 14857468658, 15178949537, 15499710911, 15819752780, 16139075144, 16457678003,
  16775561356, 17092725204, 17409169547, 17724894385, 18039899717, 18354185544, 18667751865, 18980598681, 19292725992, 19604133797,
  19914822097, 20224790891, 20534040180, 20842569963, 21150380241, 21457471013, 21763842280, 22069494041, 22374426297, 22678639047,
  22982132292, 23284906031, 23586960265, 23888294993, 24188910216, 24488805933, 24787982145, 25086438851, 25384176052, 25681193748,
  25977491938, 26273070623, 26567929802, 26862069476, 27155489645, 27448190308, 27740171466, 28031433119, 28321975266, 28611797908,
  28900901045, 29189284677, 29476948804, 29763893426, 30050118543, 30335624155, 30620410262, 30904476864, 31187823961, 31470451553,
  31752359640, 32033548222, 32314017300, 32593766873, 32872796941, 33151107505, 33428698564, 33705570119, 33981722169, 34257154716,
  34531867758, 34805861295, 35079135328, 35351689857, 35623524881, 35894640401, 36165036417, 36434712929, 36703669937, 36971907441,
  37239425441, 37506223936, 37772302927, 38037662414, 38302302397, 38566222876, 38829423851, 39091905322, 39353667289, 39614709752,
  39875032711, 40134636166, 40393520116, 40651684562, 40909129504, 41165854942, 41421860875, 41677147304, 41931714229, 42185561649,
  42438689565, 42691097976, 42942786882, 43193756284, 43444006181, 43693536573, 43942347460, 44190438842, 44437810719, 44684463091,
  44930395957, 45175609318, 45420103173, 45663877523, 45906932367, 46149267705, 46390883538, 46631779865, 46871956686, 47111414000,
  47350151808, 47588170110, 47825468905, 48062048194, 48297907976, 48533048251, 48767469020, 49001170282, 49234152037, 49466414285,
  49697957026, 49928780259, 50158883985, 50388268205, 50616932916, 50844878120, 51072103817, 51298610006, 51524396688, 51749463862,
  51973811529, 52197439688, 52420348340, 52642537484, 52864007121, 53084757250, 53304787872, 53524098986, 53742690593, 53960562693,
  54177715286, 54394148372, 54609861951, 54824856023, 55039130588, 55252685647, 55465521200, 55677637246, 55889033786, 56099710821,
  56309668350, 56518906374, 56727424892, 56935223905, 57142303414, 57348663418, 57554303918, 57759224914, 57963426406, 58166908395,
  58369670880, 58571713862, 58773037342, 58973641319, 59173525794, 59372690767, 59571136238, 59768862208, 59965868677, 60162155645,
  60357723112, 60552571079, 60746699545, 60940108511, 61132797977, 61324767944, 61516018411, 61706549379, 61896360847, 62085452816,
  62273825286, 62461478257, 62648411729, 62834625702, 63020120175, 63204895149, 63388950624, 63572286600, 63754903077, 63936800054,
  64117977532, 64298435510, 64478173988, 64657192966, 64835492443, 65013072419, 65189932894, 65366073868, 65541495340, 65716197310,
  65890179778, 66063442743, 66235986205, 66407810163, 66578914617, 66749299568, 66918965013, 67087910952, 67256137385, 67423644312,
  67590431731, 67756499643, 67921848047, 68086476942, 68250386328, 68413576204, 68576046569, 68737797424, 68898828767, 69059140598,
  69218732916, 69377605721, 69535759013, 69693192791, 69849907054, 70005901802, 70161177034, 70315732750, 70469568950, 70622685633,
  70775082799, 70926760448, 71077718579, 71227957192, 71377476287, 71526275863, 71674355921, 71821716460, 71968357480, 72114278981,
  72259480963, 72403963427, 72547726372, 72690769798, 72833093706, 72974698096, 73115582968, 73255748323, 73395194161, 73533920483,
  73671927289, 73809214579, 73945782355, 74081630617, 74216759366, 74351168602, 74484858327, 74617828541, 74750079245, 74881610441,
  75012422129, 75142514311, 75271886987, 75400540159, 75528473829, 75655687997, 75782182665, 75907957835, 76033013507, 76157349684,
  76280966367, 76403863557, 76526041256, 76647499465, 76768238186, 76888257420, 77007557169, 77126137435, 77243998219, 77361139522,
  77477561346, 77593263693, 77708246563, 77822509958, 77936053879, 78048878328, 78160983305, 78272368811, 78383034847, 78492981414,
  78602208512, 78710716142, 78818504304, 78925572997, 79031922222, 79137551978, 79242462265, 79346653083, 79450124430, 79552876306,
  79654908710, 79756221640, 79856815095, 79956689073, 80055843572, 80154278591, 80251994128, 80348990180, 80445266745, 80540823821,
  80635661405, 80729779495, 80823178087, 80915857179, 81007816768, 81099056851, 81189577425, 81279378486, 81368460032, 81456822059,
  81544464564, 81631387544, 81717590995, 81803074914, 81887839298, 81971884144, 82055209448, 82137815207, 82219701418, 82300868078,
  82381315184, 82461042733, 82540050723, 82618339150, 82695908012, 82772757307, 82848887033, 82924297187, 82998987767, 83072958772,
  83146210200, 83218742049, 83290554319, 83361647008, 83432020115, 83501673640, 83570607583, 83638821943, 83706316721, 83773091917,
  83839147532, 83904483567, 83969100022, 84032996900, 84096174202, 84158631929, 84220370085, 84281388671, 84341687691, 84401267148,
  84460127045, 84518267386, 84575688174, 84632389414, 84688371111, 84743633269, 84798175893, 84851998989, 84905102562, 84957486618,
  85009151162, 85060096202, 85110321743, 85159827793, 85208614358, 85256681446, 85304029063, 85350657217, 85396565916, 85441755167,
  85486224979, 85529975359, 85573006315, 85615317855, 85656909988, 85697782721, 85737936062, 85777370020, 85816084602, 85854079817,
  85891355672, 85927912174, 85963749331, 85998867151, 86033265640, 86066944804, 86099904650, 86132145184, 86163666411, 86194468336,
  86224550963, 86253914296, 86282558339, 86310483093, 86337688561, 86364174743, 86389941639, 86414989248, 86439317568, 86462926596,
  86485816327, 86507986756, 86529437875, 86550169676, 86570182149, 86589475281, 86608049059, 86625903468, 86643038491, 86659454111,
  86675150309, 86690127066, 86704384362, 86717922175, 86730740484, 86742839268, 86754218504, 86764878169, 86774818242, 86784038700,
  86792539520, 86800320680, 86807382158, 86813723933, 86819345984, 86824248290, 86828430831, 86831893588, 86834636542, 86836659675,
  86837962971, 86838546413, 86838409986, 86837553676, 86835977471, 86833681358, 86830665327, 86826929368, 86822473473, 86817297635,
  86811401848, 86804786108, 86797450412, 86789394758, 86780619146, 86771123577, 86760908053, 86749972579, 86738317160, 86725941803,
  86712846517, 86699031312, 86684496199, 86669241192, 86653266306, 86636571556, 86619156961, 86601022539, 86582168311, 86562594299,
  86542300526, 86521287017, 86499553797, 86477100894, 86453928335, 86430036151, 86405424371, 86380093028, 86354042154, 86327271782,
  86299781947, 86271572685, 86242644031, 86212996022, 86182628696, 86151542091, 86119736245, 86087211198, 86053966989, 86020003657,
  85985321242, 85949919785, 85913799325, 85876959902, 85839401555, 85801124324, 85762128248, 85722413365, 85681979713, 85640827329,
  85598956250, 85556366510, 85513058144, 85469031185, 85424285664, 85378821611, 85332639054, 85285738020, 85238118534, 85189780618,
  85140724292, 85090949574, 85040456479, 84989245019, 84937315203, 84884667037, 84831300524, 84777215662, 84722412447, 84666890870,
  84610650918, 84553692573, 84496015812, 84437620607, 84378506925, 84318674728, 84258123970, 84196854601, 84134866563, 84072159791,
  84008734213, 83944589749, 83879726310, 83814143800, 83747842112, 83680821130, 83613080728, 83544620769, 83475441104, 83405541571,
  83334921996, 83263582191, 83191521951, 83118741056, 83045239267, 82971016365, 82896072147, 82820406429, 82744019042, 82666909834,
  82589078668, 82510525428, 82431250009, 82351252320, 82270532285, 82189089842, 82106924942, 82024037550, 81940427644, 81856095214,
  81771040262, 81685262801, 81598762857, 81511540465, 81423595673, 81334928537, 81245539123, 81155427507, 81064593775, 80973038020,
  80880760344, 80787760857, 80694039676, 80599596926, 80504432739, 80408547254, 80311940615, 80214612972, 80116564481, 80017795304,
  79918305605, 79818095555, 79717165329, 79615515104, 79513145062, 79410055392, 79306246297, 79201717980, 79096470645, 78990504498,
  78883819745, 78776416592, 78668295246, 78559455911, 78449898797, 78339624112, 78228632062, 78116922850, 78004496677, 77891353741,
  77777494237, 77662918356, 77547626285, 77431618206, 77314894299, 77197454737, 77079299688, 76960429314, 76840843771, 76720543210,
  76599527776, 76477797608, 76355352837, 76232193586, 76108319968, 75983732087, 75858430039, 75732413909, 75605683770, 75478239686,
  75350081708, 75221209877, 75091624219, 74961324750, 74830311469, 74698584365, 74566143413, 74432988569, 74299119776, 74164536960,
  74029240028, 73893228873, 73756503366, 73619063363, 73480908697, 73342039182, 73202454612, 73062154757, 72921139365, 72779408161,
  72636960845, 72493797091, 72349916547, 72205318834, 72060003543, 71913970236, 71767218446, 71619747672, 71471557381, 71322647003,
  71173015932, 71022663523, 70871589091, 70719791910, 70567271209, 70414026170, 70260055928, 70105359566, 69949936113, 69793784541,
  69636903761, 69479292619, 69320949892, 69161874284, 69002064421, 68841518844, 68680236001, 68518214241, 68355451804, 68191946807,
  68027697234, 67862700915, 67696955506, 67530458453, 67363211878, 67195217949, 67026478714, 66856996060, 66686771919, 66515808187,
  66344107443, 66171670905, 65998500400, 65824597717, 65649964609, 65474602789, 65298513936, 65121699689, 64944161651, 64765901342,
  64586920289, 64407219983, 64226801877, 64045667385, 63863817884, 63681254664, 63497979027, 63313992235, 63129295513, 62943890045,
  62757776930, 62570957275, 62383432149, 62195202582, 62006269564, 61816634046, 61626296938, 61435259111, 61243521341, 61051084419,
  60857949092, 60664116068, 60469586013, 60274359551, 60078437939, 59881822950, 59684514948, 59486514369, 59287821490, 59088436543,
  58888359833, 58687591501, 58486131642, 58283981036, 58081139679, 57877607519, 57673384456, 57468470342, 57262864979, 57056568119,
  56849579596, 56641899059, 56433526104, 56224460276, 56014701202, 55804248316, 55593100996, 55381258708, 55168720714, 54955486660,
  54741555834, 54526927313, 54311600112, 54095573181, 53878845406, 53661415766, 53443283011, 53224445822, 53004902808, 52784652506,
  52563693550, 52342024323, 52119643131, 51896548197, 51672737927, 51448210513, 51222963659, 50996995399, 50770303578, 50542885772,
  50314739774, 50085862933, 49856252889, 49625906729, 49394821724, 49162994947, 48930423331, 48697103712, 48463032762, 48228206984,
  47992622762, 47756276325, 47519163745, 47281280939, 47042623609, 46803187457, 46562967794, 46321959722, 46080158123, 45837557641,
  45594152671, 45349937343, 45104905497, 44859050671, 44612366074, 44364844648, 44116478836, 43867260665, 43617181707, 43366233033,
  43114405162, 42861688006, 42608070797, 42353542036, 42098089307, 41841699202, 41584357171, 41326047318, 41066752156, 40806452244,
  40545125737, 40282747726, 40019288513, 39755353652, 39490951065, 39226067373, 38960683591, 38694807662, 38428436704, 38161661413,
  37894307488, 37626455216, 37358101584, 37089243540, 36819877988, 36550001791, 36279611766, 36008704688, 35737271381, 35465314433,
  35192830475, 34919816091, 34646267813, 34372182121, 34097549254, 33822371784, 33546646029, 33270368265, 32993534682, 32716134959,
  32438171655, 32159640806, 31880538356, 31600860198, 31320602155, 31039759985, 30758329371, 30476298999, 30193671343, 29910441864,
  29626605943, 29342158880, 29057095894, 28771499891, 28485439249, 28198732630, 27911389646, 27623390018, 27334728245, 27045414115,
  26755426540, 26464759727, 26173502792, 25881554543, 25588908799, 25295559284, 25001499559, 24706723071, 24411223141, 24115010067,
  23818059687, 23520364879, 23221918327, 22922730586, 22622775975, 22322046705, 22020553484, 21718269374, 21415243568, 21111429206,
  20806798034, 20501341046, 20195048964, 19887912292, 19579942140, 19271107597, 18961398381, 18650803952, 18339313429, 18026938124,
  17713644022, 17399419268, 17084251673, 16768162979, 16451124036, 16133069461, 15814039802, 15494008587, 15172938701, 14850856003,
  14527700333, 14203507115, 13878201954, 13551806050, 13224290612, 12895634818, 12565822757, 12234830156, 11902631538, 11569208005,
  11234535923, 10898590793, 10561348890, 10222777903, 9882873796, 9541581238, 9198868400, 8854701723, 8509045474, 8161861459,
  7813109897, 7462747233, 7110728042, 6757002985, 6401530616, 6044239071, 5685066552, 5323946030, 4960803983, 4595559722,
  4228124821, 3858400720, 3486281857, 3111637139, 2734325600, 2354185138, 1971026167, 1584626166, 1194713475, 800956315,
  402934221, 0]

private def c169_out : List Nat :=
[0, 331589874, 662543814, 992861537, 1322542761, 1651587207, 1979994594, 2307764642, 2634897073, 2961391609,
  3287247973, 3612465888, 3937045079, 4260985270, 4584286186, 4906947554, 5228969101, 5550350554, 5871091642, 6191192093,
  6510651637, 6829470005, 7147646928, 7465182137, 7782075365, 8098326344, 8413934809, 8728900494, 9043223134, 9356902465,
  9669938224, 9982330148, 10294077975, 10605181443, 10915640292, 11225454262, 11534623093, 11843146527, 12151024306, 12458256172,
  12764841869, 13070781141, 13376073733, 13680719390, 13984717859, 14288068886, 14590772219, 14892827606, 15194234796, 15494993538,
  15795103583, 16094564681, 16393376585, 16691539046, 16989051818, 17285914654, 17582127309, 17877689537, 18172601094, 18466861737,
  18760471223, 19053429309, 19345735754, 19637390317, 19928392758, 20218742837, 20508440315, 20797484954, 21085876517, 21373614766,
  21660699466, 21947130380, 22232907274, 22518029914, 22802498067, 23086311499, 23369469978, 23651973273, 23933821153, 24215013388,
  24495549748, 24775430005, 25054653930, 25333221296, 25611131876, 25888385444, 26164981774, 26440920641, 26716201821, 26990825091,
  27264790227, 27538097008, 27810745212, 28082734618, 28354065005, 28624736154, 28894747846, 29164099862, 29432791985, 29700823998,
  29968195684, 30234906828, 30500957214, 30766346628, 31031074856, 31295141685, 31558546902, 31821290295, 32083371653, 32344790765,
  32605547421, 32865641411, 33125072527, 33383840560, 33641945303, 33899386549, 34156164091, 34412277724, 34667727242, 34922512441,
  35176633117, 35430089067, 35682880088, 35935005977, 36186466534, 36437261557, 36687390846, 36936854202, 37185651425, 37433782317,
  37681246680, 37928044317, 38174175031, 38419638627, 38664434908, 38908563680, 39152024748, 39394817919, 39636943000, 39878399798,
  40119188121, 40359307778, 40598758579, 40837540333, 41075652850, 41313095942, 41549869420, 41785973097, 42021406785, 42256170298,
  42490263450, 42723686055, 42956437929, 43188518887, 43419928746, 43650667322, 43880734434, 44110129899, 44338853536, 44566905164,
  44794284603, 45020991674, 45247026198, 45472387996, 45697076891, 45921092705, 46144435262, 46367104386, 46589099901, 46810421633,
  47031069407, 47251043049, 47470342387, 47688967248, 47906917460, 48124192851, 48340793251, 48556718490, 48771968398, 48986542806,
  49200441546, 49413664449, 49626211349, 49838082078, 50049276471, 50259794362, 50469635586, 50678799979, 50887287376, 51095097615,
  51302230533, 51508685967, 51714463756, 51919563740, 52123985757, 52327729648, 52530795253, 52733182414, 52934890972, 53135920770,
  53336271651, 53535943458, 53734936035, 53933249226, 54130882877, 54327836833, 54524110941, 54719705047, 54914618998, 55108852642,
  55302405827, 55495278402, 55687470216, 55878981118, 56069810959, 56259959590, 56449426862, 56638212626, 56826316735, 57013739041,
  57200479397, 57386537657, 57571913675, 57756607305, 57940618402, 58123946821, 58306592418, 58488555049, 58669834570, 58850430839,
  59030343712, 59209573048, 59388118704, 59565980539, 59743158413, 59919652184, 60095461713, 60270586859, 60445027483, 60618783447,
  60791854611, 60964240838, 61135941990, 61306957929, 61477288519, 61646933623, 61815893105, 61984166829, 62151754660, 62318656464,
  62484872106, 62650401452, 62815244369, 62979400723, 63142870382, 63305653214, 63467749088, 63629157872, 63789879435, 63949913647,
  64109260378, 64267919499, 64425890881, 64583174396, 64739769915, 64895677311, 65050896458, 65205427228, 65359269496, 65512423136,
  65664888024, 65816664035, 65967751045, 66118148931, 66267857570, 66416876839, 66565206617, 66712846782, 66859797214, 67006057792,
  67151628397, 67296508909, 67440699210, 67584199182, 67727008707, 67869127669, 68010555951, 68151293437, 68291340012, 68430695561,
  68569359969, 68707333124, 68844614912, 68981205220, 69117103936, 69252310949, 69386826148, 69520649423, 69653780664, 69786219762,
  69917966607, 70049021092, 70179383109, 70309052551, 70438029311, 70566313283, 70693904361, 70820802440, 70947007416, 71072519184,
  71197337641, 71321462684, 71444894210, 71567632116, 71689676301, 71811026664, 71931683104, 72051645520, 72170913812, 72289487881,
  72407367627, 72524552951, 72641043755, 72756839941, 72871941410, 72986348065, 73100059809, 73213076544, 73325398174, 73437024602,
  73547955732, 73658191467, 73767731712, 73876576370, 73984725346, 74092178544, 74198935868, 74304997223, 74410362513, 74515031643,
  74619004516, 74722281037, 74824861109, 74926744637, 75027931523, 75128421671, 75228214984, 75327311364, 75425710713, 75523412933,
  75620417924, 75716725588, 75812335825, 75907248535, 76001463619, 76094980978, 76187800511, 76279922119, 76371345703, 76462071163,
  76552098400, 76641427314, 76730057808, 76817989782, 76905223139, 76991757781, 77077593611, 77162730533, 77247168450, 77330907267,
  77413946888, 77496287220, 77577928168, 77658869639, 77739111542, 77818653784, 77897496274, 77975638923, 78053081641, 78129824339,
  78205866930, 78281209327, 78355851444, 78429793196, 78503034499, 78575575270, 78647415427, 78718554888, 78788993572, 78858731400,
  78927768294, 78996104177, 79063738972, 79130672603, 79196904996, 79262436078, 79327265777, 79391394021, 79454820740, 79517545865,
  79579569328, 79640891061, 79701510998, 79761429073, 79820645223, 79879159383, 79936971491, 79994081486, 80050489307, 80106194894,
  80161198188, 80215499130, 80269097664, 80321993732, 80374187279, 80425678249, 80476466588, 80526552243, 80575935160, 80624615286,
  80672592570, 80719866960, 80766438405, 80812306855, 80857472259, 80901934568, 80945693732, 80988749702, 81031102429, 81072751865,
  81113697961, 81153940668, 81193479937, 81232315720, 81270447969, 81307876634, 81344601667, 81380623018, 81415940637, 81450554474,
  81484464479, 81517670600, 81550172785, 81581970982, 81613065137, 81643455195, 81673141102, 81702122800, 81730400232, 81757973339,
  81784842061, 81811006335, 81836466098, 81861221285, 81885271829, 81908617660, 81931258707, 81953194897, 81974426153, 81994952397,
  82014773547, 82033889519, 82052300226, 82070005577, 82087005478, 82103299831, 82118888534, 82133771481, 82147948561, 82161419659,
  82174184655, 82186243423, 82197595831, 82208241742, 82218181011, 82227413487, 82235939010, 82243757413, 82250868541, 82257272255,
  82262968430, 82267956956, 82272237733, 82275810673, 82278675701, 82280832752, 82282281774, 82283022725, 82283055573, 82282380299,
  82280996892, 82278905353, 82276105693, 82272597933, 82268382103, 82263458242, 82257826399, 82251486633, 82244439011, 82236683608,
  82228220509, 82219049807, 82209171605, 82198586013, 82187293149, 82175293138, 82162586114, 82149172218, 82135051596, 82120224404,
  82104690803, 82088450960, 82071505050, 82053853253, 82035495756, 82016432751, 81996664437, 81976191018, 81955012704, 81933129710,
  81910542256, 81887250566, 81863254871, 81838555407, 81813152413, 81787046132, 81760236811, 81732724702, 81704510059, 81675593142,
  81645974213, 81615653538, 81584631385, 81552908026, 81520483736, 81487358793, 81453533476, 81419008067, 81383782851, 81347858115,
  81311234146, 81273911235, 81235889673, 81197169753, 81157751769, 81117636016, 81076822791, 81035312390, 80993105110, 80950201249,
  80906601106, 80862304978, 80817313163, 80771625959, 80725243663, 80678166571, 80630394980, 80581929187, 80532769495, 80482916204,
  80432369614, 80381130021, 80329197719, 80276573001, 80223256156, 80169247471, 80114547233, 80059155724, 80003073224, 79946300009,
  79888836352, 79830682519, 79771838775, 79712305378, 79652082584, 79591170642, 79529569797, 79467280289, 79404302352, 79340636215,
  79276282100, 79211240225, 79145510802, 79079094037, 79011990130, 78944199273, 78875721650, 78806557438, 78736706807, 78666169918,
  78594946925, 78523037971, 78450443191, 78377162711, 78303196649, 78228545110, 78153208192, 78077185981, 78000478554, 77923085975,
  77845008297, 77766245562, 77686797798, 77606665022, 77525847237, 77444344434, 77362156588, 77279283660, 77195725598, 77111482333,
  77026553781, 76940939841, 76854640395, 76767655309, 76679984428, 76591627581, 76502584576, 76412855201, 76322439224, 76231336391,
  76139546425, 76047069026, 75953903869, 75860050603, 75765508851, 75670278208, 75574358239, 75477748479, 75380448432, 75282457567,
  75183775319, 75084401084, 74984334219, 74883574039, 74782119816, 74679970773, 74577126082, 74473584862, 74369346173, 74264409011,
  74158772302, 74052434895, 73945395555, 73837652951, 73729205641, 73620052051, 73510194054, 73399633868, 73288373859, 73176415818,
  73063761518, 72950412683, 72836371041, 72721638301, 72606216149, 72490106250, 72373310223, 72255829690, 72137666253, 72018821493,
  71899296969, 71779094193, 71658214628, 71536659770, 71414431149, 71291530163, 71167958163, 71043716587, 70918806827, 70793230279,
  70666988460, 70540082668, 70412514148, 70284284155, 70155393979, 70025844831, 69895637900, 69764774354, 69633255338, 69501081977,
  69368255403, 69234776727, 69100647008, 68965867282, 68830438595, 68694361970, 68557638472, 68420269079, 68282254652, 68143596094,
  68004294285, 67864350637, 67723765522, 67582539784, 67440674246, 67298169706, 67155026940, 67011246701, 66866829718, 66721776698,
  66576088288, 66429765147, 66282807910, 66135217188, 65986993568, 65838137613, 65688649825, 65538530717, 65387780778, 65236400472,
  65084390238, 64931750450, 64778481497, 64624583741, 64470057517, 64314903136, 64159120880, 64002711005, 63845673741, 63688009249,
  63529717703, 63370799249, 63211254006, 63051082064, 62890283483, 62728858815, 62566809012, 62404133948, 62240833555, 62076907644,
  61912355995, 61747178447, 61581374717, 61414944487, 61247887969, 61080204775, 60911894483, 60742956636, 60573390741, 60403196271,
  60232372660, 60060919408, 59888835874, 59716121379, 59542775205, 59368796700, 59194185065, 59018939458, 58843059106, 58666543082,
  58489390754, 58311601217, 58133173404, 57954106201, 57774398446, 57594048928, 57413056508, 57231419870, 57049137647, 56866208416,
  56682630698, 56498403090, 56313523997, 56127991761, 55941804663, 55754961123, 55567459397, 55379297364, 55190473156, 55000984760,
  54810829953, 54620006680, 54428512542, 54236345363, 54043502539, 53849981607, 53655779949, 53460894838, 53265323470, 53069062912,
  52872110099, 52674461871, 52476114947, 52277065921, 52077311265, 51876847282, 51675670271, 51473776226, 51271160977, 51067820178,
  50863749297, 50658943604, 50453398160, 50247107796, 50040067106, 49832270422, 49623711864, 49414385161, 49204283713, 48993400560,
  48781728348, 48569259287, 48355985108, 48141897007, 47926985604, 47711240797, 47494651706, 47277206550, 47058892492, 46839695445,
  46619599785, 46398587995, 46176640134, 45953732165, 45730434655, 45506807443, 45282877775, 45058551230, 44833826005, 44608696011,
  44383163673, 44157227132, 43930884508, 43704133900, 43476969001, 43249392262, 43021401723, 42792995401, 42564171295, 42334922859,
  42105243464, 41875140153, 41644620051, 41413662548, 41182260785, 40950431310, 40718167230, 40485471085, 40252364565, 40018811894,
  39784805928, 39550349158, 39315449013, 39080093287, 38844279550, 38608005333, 38371268159, 38134065509, 37896399936, 37658268892,
  37419664623, 37180584473, 36941031030, 36701001605, 36460504118, 36219525188, 35978045827, 35736073975, 35493606748, 35250734838,
  35007283942, 34763334343, 34518883027, 34273926937, 34028462976, 33782488002, 33535998830, 33288992230, 33041459025, 32793401798,
  32544817178, 32295701744, 32046052026, 31795864500, 31545129401, 31293849297, 31042020503, 30789639290, 30536701846, 30283197844,
  30029129840, 29774493865, 29519285860, 29263501712, 29007137241, 28750188200, 28492650267, 28234512124, 27975776239, 27716438069,
  27456492990, 27195936297, 26934763204, 26673056611, 26410884890, 26148066698, 25884611641, 25620499435, 25355724573, 25090296836,
  24824195130, 24557413655, 24290041521, 24021977528, 23753215490, 23483749122, 23213571981, 22942677502, 22671059001, 22398726767,
  22125656630, 21851841460, 21577273932, 21301964592, 21025887750, 20749035607, 20471418862, 20193010567, 19913859904, 19633920004,
  19353162600, 19071578676, 18789158942, 18505893889, 18221794615, 17936830196, 17650990337, 17364264483, 17076641740, 16788133404,
  16498705445, 16208345991, 15917042837, 15624817707, 15331641432, 15037448611, 14742279772, 14446108421, 14148897423, 13850672613,
  13551373808, 13251036407, 12949585988, 12647043725, 12343380797, 12038576351, 11732614445, 11425470771, 11117119816, 10807542644,
  10496715580, 10184614081, 9871214376, 9556484106, 9240419181, 8922964213, 8604087312, 8283754854, 7961931033, 7638577577,
  7313654621, 6987118517, 6658923737, 6329020829, 5997368221, 5663893910, 5328535938, 4991227098, 4651893664, 4310454710,
  3966821535, 3620895253, 3272569912, 2921713940, 2568185776, 2211822549, 1852433651, 1489795128, 1123633171, 753612421,
  379305249, 0]

private def c170_m0 : List Nat :=
[0, 298573174, 596543357, 893910500, 1190674555, 1486835473, 1782393205, 2077347702, 2371698916, 2665446799,
  2958591303, 3251132379, 3543069980, 3834404058, 4125134565, 4415261453, 4704784675, 4993704184, 5282019932, 5569731873,
  5856839959, 6143344143, 6429244379, 6714540620, 6999232819, 7283320930, 7566804907, 7849684704, 8131960274, 8413631572,
  8694698552, 8975161168, 9255019375, 9534273127, 9812922379, 10090967086, 10368407203, 10645242685, 10921473487, 11197099565,
  11472120874, 11746537370, 12020349008, 12293555745, 12566157537, 12838154339, 13109546109, 13380332802, 13650514376, 13920090787,
  14189061992, 14457427948, 14725188612, 14992343942, 15258893895, 15524838429, 15790177501, 16054911070, 16319039094, 16582561531,
  16845478339, 17107789477, 17369494903, 17630594577, 17891088457, 18150976503, 18410258674, 18668934930, 18927005230, 19184469534,
  19441327803, 19697579996, 19953226073, 20208265996, 20462699724, 20716527219, 20969748442, 21222363354, 21474371916, 21725774090,
  21976569837, 22226759119, 22476341899, 22725318138, 22973687799, 23221450845, 23468607238, 23715156941, 23961099917, 24206436130,
  24451165543, 24695288119, 24938803823, 25181712618, 25424014469, 25665709340, 25906797195, 26147278000, 26387151719, 26626418317,
  26865077759, 27103130011, 27340575038, 27577412807, 27813643283, 28049266432, 28284282221, 28518690616, 28752491584, 28985685091,
  29218271105, 29450249593, 29681620522, 29912383860, 30142539575, 30372087634, 30601028006, 30829360658, 31057085559, 31284202678,
  31510711983, 31736613444, 31961907029, 32186592707, 32410670448, 32634140221, 32857001996, 33079255742, 33300901430, 33521939029,
  33742368510, 33962189843, 34181402999, 34400007947, 34618004659, 34835393106, 35052173258, 35268345086, 35483908562, 35698863656,
  35913210340, 36126948585, 36340078363, 36552599645, 36764512403, 36975816609, 37186512234, 37396599250, 37606077629, 37814947343,
  38023208365, 38230860666, 38437904219, 38644338996, 38850164969, 39055382111, 39259990394, 39463989791, 39667380275, 39870161818,
  40072334394, 40273897975, 40474852535, 40675198046, 40874934482, 41074061816, 41272580022, 41470489073, 41667788943, 41864479605,
  42060561033, 42256033202, 42450896085, 42645149657, 42838793892, 43031828764, 43224254248, 43416070319, 43607276952, 43797874121,
  43987861802, 44177239970, 44366008601, 44554167670, 44741717153, 44928657026, 45114987265, 45300707846, 45485818746, 45670319941,
  45854211409, 46037493126, 46220165069, 46402227216, 46583679545, 46764522033, 46944754659, 47124377400, 47303390236, 47481793144,
  47659586104, 47836769095, 48013342097, 48189305089, 48364658050, 48539400961, 48713533803, 48887056556, 49059969201, 49232271719,
  49403964091, 49575046299, 49745518325, 49915380151, 50084631760, 50253273134, 50421304256, 50588725110, 50755535679, 50921735947,
  51087325898, 51252305517, 51416674789, 51580433698, 51743582230, 51906120370, 52068048104, 52229365419, 52390072301, 52550168737,
  52709654714, 52868530219, 53026795241, 53184449767, 53341493785, 53497927284, 53653750254, 53808962683, 53963564561, 54117555878,
  54270936623, 54423706788, 54575866363, 54727415339, 54878353707, 55028681459, 55178398587, 55327505083, 55476000939, 55623886149,
  55771160705, 55917824600, 56063877828, 56209320383, 56354152259, 56498373450, 56641983950, 56784983754, 56927372858, 57069151256,
  57210318944, 57350875918, 57490822173, 57630157705, 57768882511, 57906996587, 58044499930, 58181392536, 58317674402, 58453345525,
  58588405902, 58722855530, 58856694407, 58989922530, 59122539897, 59254546505, 59385942352, 59516727435, 59646901752, 59776465301,
  59905418080, 60033760086, 60161491316, 60288611768, 60415121440, 60541020329, 60666308432, 60790985746, 60915052268, 61038507995,
  61161352923, 61283587049, 61405210368, 61526222876, 61646624569, 61766415442, 61885595489, 62004164705, 62122123083, 62239470617,
  62356207299, 62472333122, 62587848078, 62702752157, 62817045350, 62930727646, 63043799035, 63156259504, 63268109041, 63379347634,
  63489975269, 63599991932, 63709397610, 63818192288, 63926375952, 64033948588, 64140910180, 64247260714, 64353000175, 64458128548,
  64562645818, 64666551970, 64769846990, 64872530863, 64974603574, 65076065110, 65176915456, 65277154599, 65376782526, 65475799224,
  65574204680, 65671998882, 65769181819, 65865753479, 65961713851, 66057062926, 66151800693, 66245927144, 66339442270, 66432346064,
  66524638518, 66616319626, 66707389381, 66797847779, 66887694815, 66976930485, 67065554786, 67153567716, 67240969273, 67327759457,
  67413938268, 67499505706, 67584461773, 67668806472, 67752539806, 67835661779, 67918172396, 68000071663, 68081359586, 68162036173,
  68242101433, 68321555374, 68400398007, 68478629343, 68556249393, 68633258170, 68709655688, 68785441961, 68860617004, 68935180834,
  69009133467, 69082474921, 69155205215, 69227324368, 69298832400, 69369729333, 69440015188, 69509689988, 69578753756, 69647206517,
  69715048295, 69782279116, 69848899007, 69914907994, 69980306106, 70045093371, 70109269818, 70172835477, 70235790378, 70298134553,
  70359868033, 70420990851, 70481503040, 70541404634, 70600695666, 70659376171, 70717446185, 70774905743, 70831754880, 70887993634,
  70943622040, 70998640136, 71053047960, 71106845549, 71160032941, 71212610174, 71264577286, 71315934315, 71366681300, 71416818279,
  71466345291, 71515262374, 71563569567, 71611266908, 71658354435, 71704832185, 71750700197, 71795958507, 71840607153, 71884646171,
  71928075598, 71970895469, 72013105818, 72054706681, 72095698091, 72136080081, 72175852683, 72215015929, 72253569849, 72291514473,
  72328849829, 72365575944, 72401692844, 72437200555, 72472099099, 72506388499, 72540068775, 72573139947, 72605602032, 72637455045,
  72668699001, 72699333911, 72729359785, 72758776631, 72787584455, 72815783260, 72843373046, 72870353813, 72896725555, 72922488266,
  72947641936, 72972186552, 72996122099, 73019448556, 73042165901, 73064274108, 73085773147, 73106662984, 73126943581, 73146614895,
  73165676880, 73184129485, 73201972653, 73219206324, 73235830430, 73251844899, 73267249653, 73282044608, 73296229673, 73309804750,
  73322769734, 73335124512, 73346868963, 73358002957, 73368526354, 73378439024, 73387740846, 73396431710, 73404511518, 73411980181,
  73418837617, 73425083754, 73430718526, 73435741877, 73440153758, 73443954127, 73447142950, 73449720200, 73451685858, 73453039910,
  73453782351, 73453913181, 73453432408, 73452340044, 73450636110, 73448320631, 73445393639, 73441855170, 73437705268, 73432943981,
  73427571364, 73421587477, 73414992385, 73407786157, 73399968869, 73391540599, 73382501430, 73372851450, 73362590751, 73351719429,
  73340237583, 73328145317, 73315442738, 73302129957, 73288207087, 73273674246, 73258531554, 73242779135, 73226417116, 73209445625,
  73191864793, 73173674756, 73154875651, 73135467616, 73115450792, 73094825321, 73073591347, 73051749016, 73029298475, 73006239873,
  72982573361, 72958299089, 72933417209, 72907927874, 72881831238, 72855127455, 72827816680, 72799899067, 72771374772, 72742243949,
  72712506754, 72682163341, 72651213864, 72619658478, 72587497335, 72554730588, 72521358388, 72487380885, 72452798229, 72417610567,
  72381818045, 72345420808, 72308418999, 72270812758, 72232602224, 72193787537, 72154368839, 72114346270, 72073719967, 72032490063,
  71990656688, 71948219968, 71905180026, 71861536981, 71817290950, 71772442046, 71726990378, 71680936049, 71634279158, 71587019799,
  71539158060, 71490694024, 71441627769, 71391959367, 71341688884, 71290816380, 71239341909, 71187265518, 71134587248, 71081307133,
  71027425202, 70972941476, 70917855970, 70862168690, 70805879634, 70748988791, 70691496143, 70633401663, 70574705315, 70515407053,
  70455506821, 70395004555, 70333900180, 70272193611, 70209884752, 70146973496, 70083459727, 70019343315, 69954624119, 69889301985,
  69823376746, 69756848223, 69689716224, 69621980542, 69553640956, 69484697230, 69415149114, 69344996342, 69274238632, 69202875684,
  69130907183, 69058332794, 68985152165, 68911364925, 68836970683, 68761969027, 68686359526, 68610141726, 68533315151, 68455879300,
  68377833649, 68299177647, 68219910716, 68140032252, 68059541620, 67978438155, 67896721161, 67814389908, 67731443630, 67647881525,
  67563702751, 67478906425, 67393491618, 67307457356, 67220802614, 67133526313, 67045627315, 66957104420, 66867956359, 66778181786,
  66687779270, 66596747287, 66505084204, 66412788254, 66319860880, 66226303504, 66132117892, 66037305961, 65941869061, 65845808523,
  65749125634, 65651821688, 65553897961, 65455355710, 65356196174, 65256420546, 65156030028, 65055025803, 64953409035, 64851180870,
  64748342408, 64644894705, 64540838850, 64436175969, 64330907060, 64225033074, 64118555054, 64011473998, 63903790911, 63795506920,
  63686622936, 63577139821, 63467058449, 63356379730, 63245104498, 63133233568, 63020767735, 62907707775, 62794054446, 62679808514,
  62564970727, 62449541783, 62333522361, 62216913149, 62099714817, 61981928077, 61863553559, 61744591776, 61625043286, 61504908625,
  61384188862, 61262884032, 61140994644, 61018521185, 60895464121, 60771823898, 60647600940, 60522795650, 60397408410, 60271439546,
  60144889396, 60017758277, 59890046485, 59761754292, 59632881949, 59503429648, 59373397594, 59242785970, 59111594935, 58979824626,
  58847475118, 58714546500, 58581038838, 58446952173, 58312286521, 58177041875, 58041218202, 57904815444, 57767833477, 57630272192,
  57492131454, 57353411101, 57214110945, 57074230770, 56933770851, 56792731861, 56651113404, 56508915143, 56366136622, 56222777357,
  56078836923, 55934314775, 55789210335, 55643523555, 55497253790, 55350400364, 55202962567, 55054939655, 54906330850, 54757135340,
  54607352377, 54456981077, 54306020518, 54154469740, 54002327852, 53849593816, 53696266555, 53542345061, 53387828173, 53232715026,
  53077004485, 52920695256, 52763785998, 52606275325, 52448161801, 52289444066, 52130120585, 51970189771, 51809649985, 51648499533,
  51486736799, 51324359974, 51161367191, 50997756523, 50833526180, 50668674213, 50503198299, 50337096367, 50170366202, 50003005384,
  49835011659, 49666382432, 49497115333, 49327207566, 49156656477, 48985459259, 48813612997, 48641114701, 48467961254, 48294149409,
  48119675826, 47944537045, 47768729482, 47592249435, 47415093033, 47237256403, 47058735370, 46879525595, 46699622568, 46519021594,
  46337717781, 46155706031, 45972981019, 45789537184, 45605368706, 45420469556, 45234833315, 45048453240, 44861322230, 44673432792,
  44484777003, 44295346464, 44105132243, 43914124838, 43722314028, 43529688821, 43336237331, 43141946620, 42946802509, 42750789292,
  42553889382, 42356082781, 42157345422, 41958220262, 41758705561, 41558861158, 41358714299, 41158170563, 40957228147, 40755880962,
  40554131433, 40351977701, 40149417886, 39946450087, 39743067997, 39539274067, 39335066336, 39130442823, 38925401526, 38719935899,
  38514039313, 38307718810, 38100981517, 37893806823, 37686187869, 37478141203, 37269659932, 37060746596, 36851422885, 36641653023,
  36431429865, 36220755904, 36009638567, 35798065650, 35586034722, 35373543314, 35160588949, 34947169107, 34733286343, 34518938108,
  34304116648, 34088819307, 33873048673, 33656802057, 33440087379, 33222891258, 33005194706, 32787005663, 32568321245, 32349232144,
  32129564057, 31909397267, 31688728760, 31467555479, 31245874327, 31023682162, 30800975799, 30577752008, 30354001612, 30129727194,
  29904925383, 29679592758, 29453725849, 29227321132, 29000368842, 28772871547, 28544825562, 28316227158, 28087072523, 27857351330,
  27627066135, 27396212969, 27164787773, 26932786434, 26700204772, 26467038539, 26233283415, 25998928081, 25763975005, 25528419644,
  25292257374, 25055483490, 24818093205, 24580169421, 24341780509, 24102745126, 23863072878, 23622743481, 23381751428, 23140106500,
  22897787603, 22654788937, 22411199612, 22166918428, 21921939199, 21676255640, 21429861307, 21182749637, 20934913945, 20686364520,
  20437077192, 20187044831, 19936260112, 19684733581, 19432439548, 19179370214, 18925536278, 18670910792, 18415542938, 18159385847,
  17902411252, 17644610137, 17385973212, 17126490968, 16866174503, 16604992893, 16342935843, 16079992798, 15816152864, 15551427337,
  15285782187, 15019205542, 14751685197, 14483242876, 14213849410, 13943439398, 13672053368, 13399664826, 13126236637, 12851794636,
  12576278640, 12299724048, 12022056438, 11743296984, 11463416865, 11182395228, 10900216131, 10616855266, 10332287119, 10046492756,
  9759448501, 9471129811, 9181512915, 8890565454, 8598283338, 8304611179, 8009517087, 7712967438, 7414926426, 7115355779,
  6814215632, 6511462337, 6207050366, 5900930267, 5593060468, 5283368966, 4971793803, 4658267772, 4342717147, 4025061002,
  3705210636, 3383067163, 3058524631, 2731451468, 2401706113, 2069125695, 1733519606, 1394663892, 1052284744, 706046803,
  355522440, 0]

private def c170_out : List Nat :=
[0, 296166570, 591733004, 886699275, 1181065356, 1474831221, 1767996842, 2060562193, 2352527247, 2643891978,
  2934656358, 3224820362, 3514383963, 3803347134, 4091709849, 4379472082, 4666633807, 4953194998, 5239155628, 5524515672,
  5809275103, 6093433896, 6376992024, 6659949462, 6942306185, 7224062166, 7505217380, 7785771802, 8065725406, 8345078166,
  8623830057, 8901981054, 9179531132, 9456480266, 9732828430, 10008575600, 10283721751, 10558266857, 10832210894, 11105553838,
  11378295663, 11650436345, 11921975860, 12192914183, 12463251290, 12732987157, 13002121759, 13270655073, 13538587074, 13805917738,
  14072647042, 14338774961, 14604301472, 14869226552, 15133550176, 15397272322, 15660392966, 15922912085, 16184829655, 16446145654,
  16706860058, 16966972844, 17226483990, 17485393473, 17743701270, 18001407359, 18258511718, 18515014323, 18770915153, 19026214186,
  19280911399, 19535006771, 19788500279, 20041391902, 20293681618, 20545369406, 20796455244, 21046939111, 21296820986, 21546100847,
  21794778674, 22042854445, 22290328140, 22537199738, 22783469218, 23029136560, 23274201743, 23518664748, 23762525554, 24005784141,
  24248440489, 24490494578, 24731946388, 24972795900, 25213043094, 25452687951, 25691730452, 25930170577, 26168008308, 26405243625,
  26641876510, 26877906944, 27113334908, 27348160384, 27582383354, 27816003799, 28049021701, 28281437042, 28513249804, 28744459969,
  28975067519, 29205072437, 29434474705, 29663274306, 29891471223, 30119065438, 30346056934, 30572445694, 30798231701, 31023414938,
  31247995389, 31471973037, 31695347865, 31918119857, 32140288996, 32361855266, 32582818651, 32803179134, 33022936700, 33242091332,
  33460643014, 33678591731, 33895937466, 34112680204, 34328819929, 34544356625, 34759290277, 34973620869, 35187348385, 35400472809,
  35612994126, 35824912321, 36036227378, 36246939281, 36457048015, 36666553564, 36875455913, 37083755046, 37291450948, 37498543603,
  37705032996, 37910919111, 38116201933, 38320881446, 38524957635, 38728430484, 38931299978, 39133566101, 39335228838, 39536288174,
  39736744093, 39936596580, 40135845619, 40334491195, 40532533293, 40729971897, 40926806992, 41123038563, 41318666594, 41513691070,
  41708111976, 41901929297, 42095143018, 42287753124, 42479759600, 42671162431, 42861961602, 43052157099, 43241748906, 43430737009,
  43619121393, 43806902044, 43994078948, 44180652090, 44366621455, 44551987030, 44736748800, 44920906752, 45104460872, 45287411146,
  45469757560, 45651500101, 45832638755, 46013173509, 46193104350, 46372431265, 46551154241, 46729273265, 46906788325, 47083699408,
  47260006502, 47435709595, 47610808674, 47785303728, 47959194746, 48132481716, 48305164626, 48477243466, 48648718224, 48819588890,
  48989855453, 49159517903, 49328576230, 49497030424, 49664880475, 49832126373, 49998768109, 50164805674, 50330239058, 50495068253,
  50659293251, 50822914043, 50985930621, 51148342977, 51310151104, 51471354994, 51631954640, 51791950034, 51951341170, 52110128042,
  52268310643, 52425888967, 52582863009, 52739232762, 52894998222, 53050159383, 53204716240, 53358668788, 53512017023, 53664760941,
  53816900538, 53968435810, 54119366753, 54269693364, 54419415640, 54568533578, 54717047175, 54864956428, 55012261336, 55158961896,
  55305058106, 55450549965, 55595437471, 55739720622, 55883399418, 56026473858, 56168943940, 56310809664, 56452071030, 56592728037,
  56732780685, 56872228974, 57011072904, 57149312475, 57286947688, 57423978543, 57560405040, 57696227180, 57831444964, 57966058392,
  58100067465, 58233472184, 58366272550, 58498468564, 58630060226, 58761047538, 58891430500, 59021209113, 59150383378, 59278953295,
  59406918865, 59534280089, 59661036967, 59787189499, 59912737686, 60037681527, 60162021022, 60285756170, 60408886971, 60531413424,
  60653335528, 60774653281, 60895366681, 61015475726, 61134980414, 61253880741, 61372176704, 61489868299, 61606955522, 61723438367,
  61839316829, 61954590902, 62069260578, 62183325850, 62296786710, 62409643149, 62521895156, 62633542721, 62744585833, 62855024480,
  62964858650, 63074088329, 63182713505, 63290734164, 63398150293, 63504961877, 63611168902, 63716771354, 63821769218, 63926162479,
  64029951123, 64133135135, 64235714500, 64337689204, 64439059233, 64539824572, 64639985207, 64739541125, 64838492311, 64936838753,
  65034580437, 65131717351, 65228249482, 65324176819, 65419499350, 65514217064, 65608329950, 65701837999, 65794741201, 65887039547,
  65978733028, 66069821637, 66160305367, 66250184211, 66339458162, 66428127216, 66516191368, 66603650614, 66690504951, 66776754376,
  66862398888, 66947438485, 67031873167, 67115702934, 67198927787, 67281547728, 67363562760, 67444972887, 67525778112, 67605978441,
  67685573879, 67764564433, 67842950111, 67920730920, 67997906870, 68074477970, 68150444231, 68225805664, 68300562281, 68374714095,
  68448261120, 68521203370, 68593540861, 68665273608, 68736401628, 68806924939, 68876843559, 68946157507, 69014866802, 69082971465,
  69150471517, 69217366979, 69283657874, 69349344225, 69414426055, 69478903389, 69542776252, 69606044669, 69668708666, 69730768270,
  69792223508, 69853074409, 69913321000, 69972963310, 70032001369, 70090435206, 70148264852, 70205490337, 70262111692, 70318128948,
  70373542137, 70428351291, 70482556442, 70536157622, 70589154864, 70641548200, 70693337663, 70744523286, 70795105102, 70845083143,
  70894457442, 70943228032, 70991394945, 71038958214, 71085917871, 71132273948, 71178026476, 71223175486, 71267721010, 71311663077,
  71355001718, 71397736962, 71439868837, 71481397372, 71522322593, 71562644527, 71602363200, 71641478637, 71679990861, 71717899895,
  71755205761, 71791908479, 71828008068, 71863504546, 71898397930, 71932688235, 71966375475, 71999459661, 72031940804, 72063818912,
  72095093991, 72125766046, 72155835080, 72185301093, 72214164084, 72242424048, 72270080979, 72297134867, 72323585700, 72349433464,
  72374678141, 72399319711, 72423358150, 72446793430, 72469625522, 72491854390, 72513479997, 72534502301, 72554921256, 72574736812,
  72593948914, 72612557502, 72630562512, 72647963875, 72664761516, 72680955354, 72696545302, 72711531268, 72725913152, 72739690849,
  72752864244, 72765433217, 72777397637, 72788757366, 72799512256, 72809662167, 72819206970, 72828146546, 72836480788, 72844209597,
  72851332883, 72857850564, 72863762566, 72869068822, 72873769274, 72877863870, 72881352567, 72884235328, 72886512123, 72888182930,
  72889247732, 72889706521, 72889559292, 72888806049, 72887446802, 72885481566, 72882910362, 72879733216, 72875950160, 72871561233,
  72866566479, 72860965946, 72854759689, 72847947767, 72840530243, 72832507185, 72823878665, 72814644760, 72804805550, 72794361120,
  72783311558, 72771656957, 72759397412, 72746533022, 72733063889, 72718990119, 72704311821, 72689029107, 72673142092, 72656650892,
  72639555627, 72621856422, 72603553400, 72584646688, 72565136415, 72545022711, 72524305708, 72502985539, 72481062340, 72458536248,
  72435407400, 72411675935, 72387341993, 72362405715, 72336867241, 72310726714, 72283984276, 72256640069, 72228694235, 72200146918,
  72170998259, 72141248401, 72110897486, 72079945654, 72048393046, 72016239802, 71983486060, 71950131958, 71916177633, 71881623219,
  71846468850, 71810714657, 71774360771, 71737407319, 71699854427, 71661702222, 71622950834, 71583600389, 71543651012, 71503102822,
  71461955937, 71420210470, 71377866531, 71334924225, 71291383657, 71247244927, 71202508130, 71157173357, 71111240694, 71064710221,
  71017582014, 70969856142, 70921532671, 70872611659, 70823093159, 70772977219, 70722263879, 70670953173, 70619045129, 70566539767,
  70513437104, 70459737148, 70405439900, 70350545353, 70295053492, 70238964294, 70182277727, 70124993751, 70067112317, 70008633366,
  69949556829, 69889882628, 69829610676, 69768740874, 69707273113, 69645207273, 69582543225, 69519280826, 69455419921, 69390960344,
  69325901915, 69260244442, 69193987719, 69127131527, 69059675631, 68991619783, 68922963720, 68853707162, 68783849814, 68713391364,
  68642331483, 68570669824, 68498406021, 68425539690, 68352070428, 68277997810, 68203321391, 68128040705, 68052155263, 67975664551,
  67898568032, 67820865142, 67742555291, 67663637861, 67584112205, 67503977645, 67423233472, 67341878943, 67259913280, 67177335668,
  67094145252, 67010341136, 66925922379, 66840887994, 66755236943, 66668968134, 66582080418, 66494572581, 66406443341, 66317691340,
  66228315136, 66138313191, 66047683858, 65956425360, 65864539117, 65772026529, 65678889342, 65585129451, 65490748184, 65395746851,
  65300126718, 65203889059, 65107035128, 65009566162, 64911483379, 64812787953, 64713481065, 64613563877, 64513037534, 64411903161,
  64310161839, 64207814604, 64104862525, 64001306710, 63897148136, 63792387736, 63687026534, 63581065507, 63474505643, 63367348050,
  63259593620, 63151243197, 63042297635, 62932757827, 62822624588, 62711898715, 62600580986, 62488672159, 62376172972, 62263084176,
  62149406500, 62035140625, 61920287212, 61804846932, 61688820438, 61572208425, 61455011505, 61337230175, 61218864976, 61099916428,
  60980385582, 60860272458, 60739577547, 60618301320, 60496444228, 60374006700, 60250989144, 60127391948, 60003215477, 59878460041,
  59753125964, 59627213547, 59500723069, 59373654789, 59246008941, 59117785702, 58988985262, 58859607789, 58729653428, 58599122300,
  58468014465, 58336329998, 58204068950, 58071231348, 57937817194, 57803826466, 57669259117, 57534115075, 57398394201, 57262096373,
  57125221441, 56987769230, 56849739539, 56711132138, 56571947287, 56432185647, 56291846808, 56150930419, 56009436012, 55867363089,
  55724711213, 55581479824, 55437668333, 55293276678, 55148304202, 55002750215, 54856613995, 54709894786, 54562591797, 54414704204,
  54266231247, 54117172028, 53967525614, 53817291033, 53666467381, 53515053609, 53363048627, 53210451416, 53057260803, 52903475911,
  52749095594, 52594118546, 52438543415, 52282368802, 52125593261, 51968215420, 51810233733, 51651646603, 51492452379, 51332649356,
  51172235906, 51011210210, 50849570391, 50687314509, 50524440765, 50360947199, 50196831477, 50032091518, 49866725096, 49700729781,
  49534103308, 49366843073, 49198946694, 49030411366, 48861234426, 48691413055, 48520944329, 48349825247, 48178052684, 48005623382,
  47832533991, 47658781041, 47484360939, 47309269973, 47133504263, 46957059927, 46779932779, 46602118473, 46423612488, 46244410120,
  46064506467, 45883896423, 45702574653, 45520535588, 45337773398, 45154282046, 44970055104, 44785085819, 44599367082, 44412891393,
  44225650818, 44037636950, 43848840848, 43659253002, 43468863183, 43277660390, 43085632728, 42892767252, 42699049774, 42504464580,
  42308994075, 42112618253, 41915313039, 41717620024, 41519537468, 41321125210, 41122410495, 40923298903, 40723788631, 40523873590,
  40323556206, 40122834619, 39921706948, 39720171294, 39518221348, 39315859562, 39113083976, 38909892607, 38706283454, 38502249972,
  38297785530, 38092897172, 37887592024, 37681849474, 37475662664, 37269048142, 37061999015, 36854517823, 36646626256, 36438288538,
  36229497525, 36020255709, 35810570517, 35600429744, 35389830960, 35178771696, 34967249476, 34755261779, 34542811159, 34329895068,
  34116505752, 33902640555, 33688302065, 33473487593, 33258205060, 33042441083, 32826176676, 32609419777, 32392167503, 32174510546,
  31956274603, 31737539957, 31518303594, 31298562457, 31078313449, 30857553428, 30636279209, 30414487563, 30192169311, 29969327037,
  29745957370, 29522056890, 29297622125, 29072649552, 28847129406, 28621064255, 28394450414, 28167284154, 27939561663, 27711272614,
  27482419563, 27252998542, 27023005490, 26792436295, 26561286777, 26329552689, 26097229710, 25864306520, 25630785588, 25396662371,
  25161932246, 24926590507, 24690632367, 24454140727, 24217183960, 23979580721, 23741340618, 23502443365, 23262883456, 23022670672,
  22781783919, 22540217397, 22298060216, 22055211177, 21811664092, 21567412678, 21322450490, 21076770965, 20830367417, 20583250137,
  20335394953, 20086794736, 19837442161, 19587347774, 19336485886, 19084848697, 18832446905, 18579253563, 18325317854, 18070592907,
  17815050457, 17558681486, 17301476705, 17043426606, 16784542286, 16524792820, 16264167914, 16002657014, 15740249224, 15476955841,
  15212742835, 14947598334, 14681510133, 14414499956, 14146538634, 13877560766, 13607606880, 13336650482, 13064654437, 12791644581,
  12517560729, 12242438281, 11966202815, 11688875505, 11410427531, 11130838038, 10850091085, 10568162364, 10285026362, 10000664143,
  9715052032, 9428165486, 9139980735, 8850465418, 8559615446, 8267375431, 7973713483, 7678595978, 7381987110, 7083848607,
  6784140604, 6482819453, 6179839626, 5875151671, 5568714016, 5260454658, 4950311639, 4638217753, 4324099272, 4007875272,
  3689457050, 3368745721, 3045635333, 2719994315, 2391681104, 2060532830, 1726358885, 1388935315, 1047988312, 703182515,
  354090296, 0]

private def c171_out : List Nat :=
[0, 293728214, 586860295, 879396227, 1171335995, 1462679584, 1753426978, 2043578163, 2333133123, 2622091842,
  2910454306, 3198220499, 3485390407, 3771964014, 4057941305, 4343322266, 4628106881, 4912295135, 5195887013, 5478882500,
  5761281581, 6043084242, 6324290467, 6604900242, 6884913552, 7164330382, 7443150718, 7721374544, 7999001846, 8276032609,
  8552466819, 8828304461, 9103545521, 9378189984, 9652237835, 9925689060, 10198543645, 10470801575, 10742462836, 11013527413,
  11283995292, 11553866459, 11823140900, 12091818601, 12359899547, 12627383725, 12894271120, 13160561719, 13426255507, 13691352471,
  13955852596, 14219755869, 14483062276, 14745771804, 15007884439, 15269400167, 15530318974, 15790640848, 16050365774, 16309493739,
  16568024730, 16825958734, 17083295737, 17340035727, 17596178690, 17851724613, 18106673483, 18361025287, 18614780012, 18867937646,
  19120498175, 19372461587, 19623827870, 19874597010, 20124768996, 20374343814, 20623321453, 20871701900, 21119485143, 21366671170,
  21613259968, 21859251526, 22104645832, 22349442874, 22593642640, 22837245118, 23080250296, 23322658163, 23564468708, 23805681918,
  24046297783, 24286316291, 24525737431, 24764561192, 25002787562, 25240416531, 25477448087, 25713882220, 25949718919, 26184958173,
  26419599971, 26653644303, 26887091158, 27119940526, 27352192396, 27583846758, 27814903601, 28045362916, 28275224692, 28504488919,
  28733155587, 28961224686, 29188696205, 29415570135, 29641846467, 29867525190, 30092606295, 30317089771, 30540975610, 30764263801,
  30986954335, 31209047203, 31430542395, 31651439901, 31871739712, 32091441819, 32310546212, 32529052881, 32746961818, 32964273013,
  33180986456, 33397102138, 33612620050, 33827540182, 34041862525, 34255587069, 34468713805, 34681242724, 34893173816, 35104507071,
  35315242480, 35525380033, 35734919721, 35943861533, 36152205461, 36359951494, 36567099623, 36773649837, 36979602127, 37184956484,
  37389712897, 37593871356, 37797431851, 38000394372, 38202758909, 38404525453, 38605693993, 38806264519, 39006237020, 39205611487,
  39404387909, 39602566277, 39800146580, 39997128807, 40193512949, 40389298996, 40584486937, 40779076762, 40973068461, 41166462023,
  41359257439, 41551454698, 41743053790, 41934054705, 42124457433, 42314261964, 42503468288, 42692076395, 42880086275, 43067497918,
  43254311314, 43440526453, 43626143326, 43811161923, 43995582235, 44179404252, 44362627964, 44545253363, 44727280438, 44908709181,
  45089539583, 45269771634, 45449405326, 45628440650, 45806877597, 45984716159, 46161956327, 46338598093, 46514641448, 46690086385,
  46864932895, 47039180971, 47212830605, 47385881789, 47558334516, 47730188779, 47901444570, 48072101883, 48242160710, 48411621045,
  48580482882, 48748746214, 48916411035, 49083477339, 49249945120, 49415814372, 49581085090, 49745757269, 49909830903, 50073305988,
  50236182518, 50398460489, 50560139897, 50721220737, 50881703005, 51041586698, 51200871812, 51359558343, 51517646288, 51675135644,
  51832026407, 51988318576, 52144012147, 52299107118, 52453603488, 52607501254, 52760800414, 52913500966, 53065602910, 53217106244,
  53368010966, 53518317076, 53668024573, 53817133457, 53965643727, 54113555383, 54260868425, 54407582853, 54553698667, 54699215867,
  54844134454, 54988454429, 55132175792, 55275298544, 55417822687, 55559748221, 55701075147, 55841803467, 55981933183, 56121464295,
  56260396806, 56398730716, 56536466028, 56673602743, 56810140863, 56946080390, 57081421326, 57216163672, 57350307431, 57483852604,
  57616799192, 57749147198, 57880896623, 58012047469, 58142599737, 58272553429, 58401908546, 58530665089, 58658823059, 58786382457,
  58913343283, 59039705538, 59165469222, 59290634336, 59415200878, 59539168849, 59662538247, 59785309071, 59907481320, 60029054991,
  60150030083, 60270406592, 60390184515, 60509363848, 60627944587, 60745926727, 60863310262, 60980095186, 61096281493, 61211869175,
  61326858223, 61441248628, 61555040380, 61668233468, 61780827881, 61892823607, 62004220634, 62115018948, 62225218536, 62334819385,
  62443821480, 62552224807, 62660029351, 62767235098, 62873842032, 62979850138, 63085259401, 63190069806, 63294281338, 63397893982,
  63500907722, 63603322544, 63705138433, 63806355374, 63906973353, 64006992355, 64106412367, 64205233375, 64303455366, 64401078327,
  64498102246, 64594527110, 64690352907, 64785579627, 64880207259, 64974235792, 65067665217, 65160495524, 65252726705, 65344358752,
  65435391657, 65525825414, 65615660016, 65704895458, 65793531735, 65881568842, 65969006776, 66055845534, 66142085114, 66227725514,
  66312766733, 66397208771, 66481051629, 66564295309, 66646939812, 66728985141, 66810431300, 66891278293, 66971526125, 67051174802,
  67130224331, 67208674718, 67286525972, 67363778102, 67440431117, 67516485028, 67591939846, 67666795582, 67741052249, 67814709861,
  67887768431, 67960227973, 68032088504, 68103350039, 68174012595, 68244076189, 68313540839, 68382406564, 68450673384, 68518341318,
  68585410386, 68651880610, 68717752012, 68783024614, 68847698438, 68911773508, 68975249848, 69038127483, 69100406437, 69162086736,
  69223168405, 69283651471, 69343535961, 69402821902, 69461509321, 69519598246, 69577088705, 69633980727, 69690274340, 69745969572,
  69801066453, 69855565012, 69909465278, 69962767280, 70015471047, 70067576609, 70119083994, 70169993232, 70220304352, 70270017382,
  70319132352, 70367649289, 70415568221, 70462889177, 70509612183, 70555737266, 70601264453, 70646193770, 70690525241, 70734258892,
  70777394746, 70819932827, 70861873156, 70903215756, 70943960646, 70984107847, 71023657376, 71062609252, 71100963490, 71138720105,
  71175879111, 71212440520, 71248404343, 71283770589, 71318539265, 71352710378, 71386283931, 71419259927, 71451638366, 71483419246,
  71514602562, 71545188309, 71575176478, 71604567058, 71633360035, 71661555394, 71689153114, 71716153174, 71742555549, 71768360211,
  71793567128, 71818176266, 71842187586, 71865601045, 71888416597, 71910634192, 71932253776, 71953275289, 71973698668, 71993523845,
  72012750745, 72031379290, 72049409395, 72066840970, 72083673919, 72099908138, 72115543517, 72130579939, 72145017279, 72158855404,
  72172094172, 72184733431, 72196773039, 72208212863, 72219052777, 72229292668, 72238932433, 72247971977, 72256411215, 72264250067,
  72271488462, 72278126337, 72284163636, 72289600310, 72294436317, 72298671622, 72302306197, 72305340020, 72307773076, 72309605357,
  72310836859, 72311467586, 72311497547, 72310926757, 72309755237, 72307983012, 72305610113, 72302636576, 72299062445, 72294887766,
  72290112592, 72284736979, 72278760988, 72272184685, 72265008139, 72257231423, 72248854615, 72239877796, 72230301050, 72220124466,
  72209348135, 72197972153, 72185996617, 72173421628, 72160247291, 72146473713, 72132101003, 72117129273, 72101558638, 72085389216,
  72068621126, 72051254488, 72033289425, 72014726062, 71995564524, 71975804939, 71955447435, 71934492143, 71912939193, 71890788718,
  71868040850, 71844695723, 71820753471, 71796214229, 71771078132, 71745345314, 71719015911, 71692090057, 71664567887, 71636449536,
  71607735137, 71578424823, 71548518727, 71518016980, 71486919713, 71455227055, 71422939134, 71390056077, 71356578008, 71322505051,
  71287837327, 71252574955, 71216718052, 71180266737, 71143221130, 71105581349, 71067347509, 71028519722, 70989098095, 70949082732,
  70908473735, 70867271199, 70825475220, 70783085889, 70740103292, 70696527511, 70652358622, 70607596697, 70562241801, 70516293996,
  70469753337, 70422619874, 70374893651, 70326574705, 70277663068, 70228158765, 70178061815, 70127372229, 70076090014, 70024215170,
  69971747688, 69918687553, 69865034741, 69810789219, 69755950947, 69700519876, 69644495948, 69587879095, 69530669240, 69472866297,
  69414470169, 69355480750, 69295897922, 69235721557, 69174951517, 69113587652, 69051629798, 68989077782, 68925931415, 68862190498,
  68797854817, 68732924146, 68667398242, 68601276850, 68534559700, 68467246505, 68399336962, 68330830754, 68261727544, 68192026979,
  68121728687, 68050832278, 67979337342, 67907243449, 67834550149, 67761256970, 67687363417, 67612868973, 67537773094, 67462075213,
  67385774735, 67308871039, 67231363474, 67153251358, 67074533979, 66995210592, 66915280417, 66834742636, 66753596392, 66671840788,
  66589474883, 66506497689, 66422908168, 66338705230, 66253887726, 66168454445, 66082404107, 65995735358, 65908446759, 65820536779,
  65732003777, 65642845984, 65553064796, 65462661590, 65371637726, 65279994906, 65187734980, 65094859236, 65001368944, 64907265331,
  64812549631, 64717223059, 64621286813, 64524742072, 64427589972, 64329831657, 64231468251, 64132500862, 64032930579, 63932758446,
  63831985462, 63730612662, 63628641116, 63526071768, 63422905516, 63319143349, 63214786210, 63109835052, 63004290949, 62898154760,
  62791427296, 62684109379, 62576201869, 62467705549, 62358621184, 62248949521, 62138691286, 62027847188, 61916417945, 61804404258,
  61691806777, 61578626133, 61464862968, 61350517905, 61235591611, 61120084668, 61003997546, 60887330758, 60770084796, 60652260681,
  60533858408, 60414878442, 60295321227, 60175187187, 60054476725, 59933190224, 59811328045, 59688890529, 59565877961, 59442290639,
  59318128841, 59193392821, 59068082813, 58942199029, 58815741622, 58688710760, 58561106587, 58432929225, 58304178774, 58174855271,
  58044958770, 57914489300, 57783446867, 57651831451, 57519643010, 57386881477, 57253546759, 57119638698, 56985157151, 56850101950,
  56714472901, 56578269783, 56441492348, 56304140834, 56166215879, 56027717056, 55888643997, 55748996216, 55608773199, 55467974493,
  55326599522, 55184647682, 55042118891, 54899012478, 54755327738, 54611063935, 54466220298, 54320796023, 54174790272, 54028202271,
  53881031110, 53733275843, 53584935485, 53436009120, 53286495687, 53136394085, 52985703282, 52834422094, 52682549633, 52530084742,
  52377026104, 52223372357, 52069122095, 51914273862, 51758826276, 51602777784, 51446126780, 51288871606, 51131010550, 50972541976,
  50813464059, 50653774916, 50493472602, 50332555311, 50171021077, 50008867564, 49846092685, 49682694211, 49518669710, 49354016913,
  49188733214, 49022816229, 48856263153, 48689071320, 48521237912, 48352760005, 48183634600, 48013858572, 47843428666, 47672341535,
  47500593713, 47328181611, 47155101522, 46981349571, 46806921882, 46631814278, 46456022419, 46279541795, 46102367713, 45924495282,
  45745919408, 45566634771, 45386635816, 45205916732, 45024471497, 44842293705, 44659376624, 44475713169, 44291295865, 44106116807,
  43920167619, 43733439394, 43545922658, 43357607223, 43168482134, 42978535545, 42787754567, 42596125076, 42403631429, 42210256114,
  42015979219, 41820776789, 41625188289, 41429211988, 41232846146, 41036150602, 40839152602, 40641757725, 40443964168, 40245765842,
  40047165172, 39848160299, 39648749343, 39448930403, 39248697172, 39048052101, 38846993229, 38645518575, 38443626137, 38241309369,
  38038561642, 37835389998, 37631801564, 37427775729, 37223305634, 37018407826, 36813075414, 36607310937, 36401136084, 36194515080,
  35987440781, 35779915679, 35571947201, 35363523142, 35154641072, 34945298523, 34735493017, 34525222034, 34314488129, 34103288752,
  33891616150, 33679467667, 33466845891, 33253748134, 33040182315, 32826135053, 32611587360, 32396547176, 32181011616, 31965071374,
  31748552146, 31531534215, 31314014566, 31095990144, 30877457850, 30658414543, 30438857038, 30218782106, 29998180568, 29777055009,
  29555402057, 29333218291, 29110500241, 28887244383, 28663440951, 28439092515, 28214195389, 27988745844, 27762740067, 27536167733,
  27309031397, 27081327090, 26853050753, 26624198273, 26394765470, 26164748096, 25934141831, 25702935356, 25471131139, 25238724637,
  25005711226, 24772086201, 24537844775, 24303069849, 24067829796, 23831943272, 23595419883, 23358239344, 23120396150, 22881900081,
  22642730043, 22402880235, 22162439769, 21921307444, 21679477073, 21436942373, 21193696899, 20949734088, 20705047255, 20459646689,
  20213508220, 19966624718, 19718988858, 19470611185, 19221466011, 18971545536, 18720860459, 18469383832, 18217164837, 17964156605,
  17710330869, 17455678613, 17200190547, 16943857162, 16686689556, 16428656805, 16169748614, 15909954428, 15649263353, 15387686685,
  15125190394, 14861762608, 14597391121, 14332097658, 14065853051, 13798591897, 13530354725, 13261115042, 12990835711, 12719542569,
  12447175432, 12173769699, 11899250948, 11623640353, 11346909093, 11069036315, 10790006077, 10509794071, 10228374783, 9945729278,
  9661833882, 9376664051, 9090196014, 8802397412, 8513264154, 8222740854, 7930795621, 7637394831, 7342502678, 7046080890,
  6748089601, 6448485164, 6147222051, 5844250811, 5539529871, 5232987227, 4924560923, 4614183751, 4301781985, 3987274699,
  3670573192, 3351578577, 3030184904, 2706260600, 2379664103, 2050232544, 1717775313, 1382068458, 1042838169, 699749086,
  352373581, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 981 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 851 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118289001 119205970 1000000 tailC_130_1024 851 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 787280056223 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    787280056223 * 916969 ^ 300 ≤ 5 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 981, (runPrimalTours 981 130 1024 300 (gsInitList180 981)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 981) (b := 130) (epsP := 1024) (s_sub_b := 851) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118289001) (bp := 119205970) (p := 916969) (q := 1000000)
    (D := 1000000000) (A := 787280056223) (B := 5) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 981 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 812) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 981 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 811) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 981 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 811) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 981 170 44000 18 c169_out = c170_out := by
  have ha0 : runPrimalTours 981 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 981 170 44000 18 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 981 170 44000 t c169_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 981 170 44000 14 4 c169_out).trans
        ((congrArg (runPrimalTours 981 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 981 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 810) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 981 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 981 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 292216021 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 981 W14_D_FIN W14_EPS_172 (runCone 981 w14OuterCone c171_out) = 292216021 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 292216021 D24 (60554636 * 60554636) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 981 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 981 981 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 981 981 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 981, (gsSchedUQ24_180 981 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 981 w14OuterStages = (runPrimalTours 981 171 W14_EPS_172 6 (runPrimalTours 981 170 W14_EPS_172 18 (runPrimalTours 981 169 W14_EPS_172 3 (runPrimalTours 981 130 W14_EPS_PRE 300 (gsInitList180 981))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 981 w14OuterStages = (runPrimalTours 981 171 44000 6 (runPrimalTours 981 170 44000 18 (runPrimalTours 981 169 44000 3 (runPrimalTours 981 130 1024 300 (gsInitList180 981))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 981, (runPrimalTours 981 169 44000 3 (runPrimalTours 981 130 1024 300 (gsInitList180 981))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 981, (runPrimalTours 981 170 44000 18 (runPrimalTours 981 169 44000 3 (runPrimalTours 981 130 1024 300 (gsInitList180 981)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 981 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 981) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 981) (le_refl 981)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 981) (le_refl 981)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 292216021 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 981 W14_D_FIN W14_EPS_172
            (runCone 981 w14OuterCone (gsSchedUQ24_180 981 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 981 W14_D_FIN W14_EPS_172 (runCone 981 w14OuterCone c171_out) := hmono_n
      _ = 292216021 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((292216021 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((60554636 * 60554636 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
