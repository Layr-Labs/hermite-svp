import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 972` Hermite Multiplier (`gamma = 55814938 / 10000 = 5581.493800`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x14 -> 171x9` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `289481189` (`gamma_exact = 5581.493767 <= 5581.493800`).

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
def W14_GAMMA_NUM : Nat := 55814938
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 14 W14_EPS_172
  , .primal 171 9 W14_EPS_172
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
[0, 2452637248, 4900222720, 7342756416, 9780238336, 12212668480, 14640046848, 17062373440, 19479648256, 21891871296,
  24299042560, 26701162048, 29098229760, 31490245696, 33877209856, 36259122240, 38635982848, 41007791680, 43374548736, 45736254016,
  48092907520, 50444509248, 52791059200, 55132557376, 57469003776, 59800398400, 62126741248, 64448032320, 66764271616, 69075459136,
  71381594880, 73682678848, 75978711040, 78269691456, 80555620096, 82836496960, 85112322048, 87383095360, 89648816896, 91909486656,
  94165104640, 96415670848, 98661185280, 100901647936, 103137058816, 105367417920, 107592725248, 109812980800, 112028184576, 114238336576,
  116443436800, 118643485248, 120838481920, 123028426816, 125213319936, 127393161280, 129567950848, 131737688640, 133902374656, 136062008896,
  138216591360, 140366122048, 142510600960, 144650028096, 146784403456, 148913727040, 151037998848, 153157218880, 155271387136, 157380503616,
  159484568320, 161583581248, 163677542400, 165766451776, 167850309376, 169929115200, 172002869248, 174071571520, 176135222016, 178193820736,
  180247367680, 182295862848, 184339306240, 186377697856, 188411037696, 190439325760, 192462562048, 194480746560, 196493879296, 198501960256,
  200504989440, 202502966848, 204495892480, 206483766336, 208466588416, 210444358720, 212417077248, 214384744000, 216347358976, 218304922176,
  220257433600, 222204893248, 224147301120, 226084657216, 228016961536, 229944214080, 231866414848, 233783563840, 235695661056, 237602706496,
  239504700160, 241401642048, 243293532160, 245180370496, 247062157056, 248938891840, 250810574848, 252677206080, 254538785536, 256395313216,
  258246789120, 260093213248, 261934585600, 263770906176, 265602174976, 267428392000, 269249557248, 271065670720, 272876732416, 274682742336,
  276483700480, 278279606848, 280070461440, 281856264256, 283637015296, 285412714560, 287183362048, 288948957760, 290709501696, 292464993856,
  294215434240, 295960822848, 297701159680, 299436444736, 301166678016, 302891859520, 304611989248, 306327067200, 308037093376, 309742067776,
  311441990400, 313136861248, 314826680320, 316511447616, 318191163136, 319865826880, 321535438848, 323199999040, 324859507456, 326513964096,
  328163368960, 329807722048, 331447023360, 333081272896, 334710470656, 336334616640, 337953710848, 339567753280, 341176743936, 342780682816,
  344379569920, 345973405248, 347562188800, 349145920576, 350724600576, 352298228800, 353866805248, 355430329920, 356988802816, 358542223936,
  360090593280, 361633910848, 363172176640, 364705390656, 366233552896, 367756663360, 369274722048, 370787728960, 372295684096, 373798587456,
  375296439040, 376789238848, 378276986880, 379759683136, 381237327616, 382709920320, 384177461248, 385639950400, 387097387776, 388549773376,
  389997107200, 391439389248, 392876619520, 394308798016, 395735924736, 397157999680, 398575022848, 399986994240, 401393913856, 402795781696,
  404192597760, 405584362048, 406971074560, 408352735296, 409729344256, 411100901440, 412467406848, 413828860480, 415185262336, 416536612416,
  417882910720, 419224157248, 420560352000, 421891494976, 423217586176, 424538625600, 425854613248, 427165549120, 428471433216, 429772265536,
  431068046080, 432358774848, 433644451840, 434925077056, 436200650496, 437471172160, 438736642048, 439997060160, 441252426496, 442502741056,
  443748003840, 444988214848, 446223374080, 447453481536, 448678537216, 449898541120, 451113493248, 452323393600, 453528242176, 454728038976,
  455922784000, 457112477248, 458297118720, 459476708416, 460651246336, 461820732480, 462985166848, 464144549440, 465298880256, 466448159296,
  467592386560, 468731562048, 469865685760, 470994757696, 472118777856, 473237746240, 474351662848, 475460527680, 476564340736, 477663102016,
  478756811520, 479845469248, 480929075200, 482007629376, 483081131776, 484149582400, 485212981248, 486271328320, 487324623616, 488372867136,
  489416058880, 490454198848, 491487287040, 492515323456, 493538308096, 494556240960, 495569122048, 496576951360, 497579728896, 498577454656,
  499570128640, 500557750848, 501540321280, 502517839936, 503490306816, 504457721920, 505420085248, 506377396800, 507329656576, 508276864576,
  509219020800, 510156125248, 511088177920, 512015178816, 512937127936, 513854025280, 514765870848, 515672664640, 516574406656, 517471096896,
  518362735360, 519249322048, 520130856960, 521007340096, 521878771456, 522745151040, 523606478848, 524462754880, 525313979136, 526160151616,
  527001272320, 527837341248, 528668358400, 529494323776, 530315237376, 531131099200, 531941909248, 532747667520, 533548374016, 534344028736,
  535134631680, 535920182848, 536700682240, 537476129856, 538246525696, 539011869760, 539772162048, 540527402560, 541277591296, 542022728256,
  542762813440, 543497846848, 544227828480, 544952758336, 545672636416, 546387462720, 547097237248, 547801960000, 548501630976, 549196250176,
  549885817600, 550570333248, 551249797120, 551924209216, 552593569536, 553257878080, 553917134848, 554571339840, 555220493056, 555864594496,
  556503644160, 557137642048, 557766588160, 558390482496, 559009325056, 559623115840, 560231854848, 560835542080, 561434177536, 562027761216,
  562616293120, 563199773248, 563778201600, 564351578176, 564919902976, 565483176000, 566041397248, 566594566720, 567142684416, 567685750336,
  568223764480, 568756726848, 569284637440, 569807496256, 570325303296, 570838058560, 571345762048, 571848413760, 572346013696, 572838561856,
  573326058240, 573808502848, 574285895680, 574758236736, 575225526016, 575687763520, 576144949248, 576597083200, 577044165376, 577486195776,
  577923174400, 578355101248, 578781976320, 579203799616, 579620571136, 580032290880, 580438958848, 580840575040, 581237139456, 581628652096,
  582015112960, 582396522048, 582772879360, 583144184896, 583510438656, 583871640640, 584227790848, 584578889280, 584924935936, 585265930816,
  585601873920, 585932765248, 586258604800, 586579392576, 586895128576, 587205812800, 587511445248, 587812025920, 588107554816, 588398031936,
  588683457280, 588963830848, 589239152640, 589509422656, 589774640896, 590034807360, 590289922048, 590539984960, 590784996096, 591024955456,
  591259863040, 591489718848, 591714522880, 591934275136, 592148975616, 592358624320, 592563221248, 592762766400, 592957259776, 593146701376,
  593331091200, 593510429248, 593684715520, 593853950016, 594018132736, 594177263680, 594331342848, 594480370240, 594624345856, 594763269696,
  594897141760, 595025962048, 595149730560, 595268447296, 595382112256, 595490725440, 595594286848, 595692796480, 595786254336, 595874660416,
  595958014720, 596036317248, 596109568000, 596177766976, 596240914176, 596299009600, 596352053248, 596400045120, 596442985216, 596480873536,
  596513710080, 596541494848, 596564227840, 596581909056, 596594538496, 596602116160, 596604642048, 596602116160, 596594538496, 596581909056,
  596564227840, 596541494848, 596513710080, 596480873536, 596442985216, 596400045120, 596352053248, 596299009600, 596240914176, 596177766976,
  596109568000, 596036317248, 595958014720, 595874660416, 595786254336, 595692796480, 595594286848, 595490725440, 595382112256, 595268447296,
  595149730560, 595025962048, 594897141760, 594763269696, 594624345856, 594480370240, 594331342848, 594177263680, 594018132736, 593853950016,
  593684715520, 593510429248, 593331091200, 593146701376, 592957259776, 592762766400, 592563221248, 592358624320, 592148975616, 591934275136,
  591714522880, 591489718848, 591259863040, 591024955456, 590784996096, 590539984960, 590289922048, 590034807360, 589774640896, 589509422656,
  589239152640, 588963830848, 588683457280, 588398031936, 588107554816, 587812025920, 587511445248, 587205812800, 586895128576, 586579392576,
  586258604800, 585932765248, 585601873920, 585265930816, 584924935936, 584578889280, 584227790848, 583871640640, 583510438656, 583144184896,
  582772879360, 582396522048, 582015112960, 581628652096, 581237139456, 580840575040, 580438958848, 580032290880, 579620571136, 579203799616,
  578781976320, 578355101248, 577923174400, 577486195776, 577044165376, 576597083200, 576144949248, 575687763520, 575225526016, 574758236736,
  574285895680, 573808502848, 573326058240, 572838561856, 572346013696, 571848413760, 571345762048, 570838058560, 570325303296, 569807496256,
  569284637440, 568756726848, 568223764480, 567685750336, 567142684416, 566594566720, 566041397248, 565483176000, 564919902976, 564351578176,
  563778201600, 563199773248, 562616293120, 562027761216, 561434177536, 560835542080, 560231854848, 559623115840, 559009325056, 558390482496,
  557766588160, 557137642048, 556503644160, 555864594496, 555220493056, 554571339840, 553917134848, 553257878080, 552593569536, 551924209216,
  551249797120, 550570333248, 549885817600, 549196250176, 548501630976, 547801960000, 547097237248, 546387462720, 545672636416, 544952758336,
  544227828480, 543497846848, 542762813440, 542022728256, 541277591296, 540527402560, 539772162048, 539011869760, 538246525696, 537476129856,
  536700682240, 535920182848, 535134631680, 534344028736, 533548374016, 532747667520, 531941909248, 531131099200, 530315237376, 529494323776,
  528668358400, 527837341248, 527001272320, 526160151616, 525313979136, 524462754880, 523606478848, 522745151040, 521878771456, 521007340096,
  520130856960, 519249322048, 518362735360, 517471096896, 516574406656, 515672664640, 514765870848, 513854025280, 512937127936, 512015178816,
  511088177920, 510156125248, 509219020800, 508276864576, 507329656576, 506377396800, 505420085248, 504457721920, 503490306816, 502517839936,
  501540321280, 500557750848, 499570128640, 498577454656, 497579728896, 496576951360, 495569122048, 494556240960, 493538308096, 492515323456,
  491487287040, 490454198848, 489416058880, 488372867136, 487324623616, 486271328320, 485212981248, 484149582400, 483081131776, 482007629376,
  480929075200, 479845469248, 478756811520, 477663102016, 476564340736, 475460527680, 474351662848, 473237746240, 472118777856, 470994757696,
  469865685760, 468731562048, 467592386560, 466448159296, 465298880256, 464144549440, 462985166848, 461820732480, 460651246336, 459476708416,
  458297118720, 457112477248, 455922784000, 454728038976, 453528242176, 452323393600, 451113493248, 449898541120, 448678537216, 447453481536,
  446223374080, 444988214848, 443748003840, 442502741056, 441252426496, 439997060160, 438736642048, 437471172160, 436200650496, 434925077056,
  433644451840, 432358774848, 431068046080, 429772265536, 428471433216, 427165549120, 425854613248, 424538625600, 423217586176, 421891494976,
  420560352000, 419224157248, 417882910720, 416536612416, 415185262336, 413828860480, 412467406848, 411100901440, 409729344256, 408352735296,
  406971074560, 405584362048, 404192597760, 402795781696, 401393913856, 399986994240, 398575022848, 397157999680, 395735924736, 394308798016,
  392876619520, 391439389248, 389997107200, 388549773376, 387097387776, 385639950400, 384177461248, 382709920320, 381237327616, 379759683136,
  378276986880, 376789238848, 375296439040, 373798587456, 372295684096, 370787728960, 369274722048, 367756663360, 366233552896, 364705390656,
  363172176640, 361633910848, 360090593280, 358542223936, 356988802816, 355430329920, 353866805248, 352298228800, 350724600576, 349145920576,
  347562188800, 345973405248, 344379569920, 342780682816, 341176743936, 339567753280, 337953710848, 336334616640, 334710470656, 333081272896,
  331447023360, 329807722048, 328163368960, 326513964096, 324859507456, 323199999040, 321535438848, 319865826880, 318191163136, 316511447616,
  314826680320, 313136861248, 311441990400, 309742067776, 308037093376, 306327067200, 304611989248, 302891859520, 301166678016, 299436444736,
  297701159680, 295960822848, 294215434240, 292464993856, 290709501696, 288948957760, 287183362048, 285412714560, 283637015296, 281856264256,
  280070461440, 278279606848, 276483700480, 274682742336, 272876732416, 271065670720, 269249557248, 267428392000, 265602174976, 263770906176,
  261934585600, 260093213248, 258246789120, 256395313216, 254538785536, 252677206080, 250810574848, 248938891840, 247062157056, 245180370496,
  243293532160, 241401642048, 239504700160, 237602706496, 235695661056, 233783563840, 231866414848, 229944214080, 228016961536, 226084657216,
  224147301120, 222204893248, 220257433600, 218304922176, 216347358976, 214384744000, 212417077248, 210444358720, 208466588416, 206483766336,
  204495892480, 202502966848, 200504989440, 198501960256, 196493879296, 194480746560, 192462562048, 190439325760, 188411037696, 186377697856,
  184339306240, 182295862848, 180247367680, 178193820736, 176135222016, 174071571520, 172002869248, 169929115200, 167850309376, 165766451776,
  163677542400, 161583581248, 159484568320, 157380503616, 155271387136, 153157218880, 151037998848, 148913727040, 146784403456, 144650028096,
  142510600960, 140366122048, 138216591360, 136062008896, 133902374656, 131737688640, 129567950848, 127393161280, 125213319936, 123028426816,
  120838481920, 118643485248, 116443436800, 114238336576, 112028184576, 109812980800, 107592725248, 105367417920, 103137058816, 100901647936,
  98661185280, 96415670848, 94165104640, 91909486656, 89648816896, 87383095360, 85112322048, 82836496960, 80555620096, 78269691456,
  75978711040, 73682678848, 71381594880, 69075459136, 66764271616, 64448032320, 62126741248, 59800398400, 57469003776, 55132557376,
  52791059200, 50444509248, 48092907520, 45736254016, 43374548736, 41007791680, 38635982848, 36259122240, 33877209856, 31490245696,
  29098229760, 26701162048, 24299042560, 21891871296, 19479648256, 17062373440, 14640046848, 12212668480, 9780238336, 7342756416,
  4900222720, 2452637248, 0]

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
[0, 349906712, 699093919, 1047561621, 1395309818, 1742338511, 2088647699, 2434237382, 2779107560, 3123258233,
  3466689401, 3809401064, 4151393222, 4492665875, 4833219023, 5173052666, 5512166805, 5850561439, 6188236568, 6525192192,
  6861428311, 7196944925, 7531742034, 7865819638, 8199177737, 8531816331, 8863735420, 9194935004, 9525415083, 9855175657,
  10184216725, 10512538288, 10840140346, 11167022899, 11493185947, 11818629490, 12143353528, 12467358060, 12790643087, 13113208609,
  13435054626, 13756181138, 14076588144, 14396275645, 14715243641, 15033492131, 15351021116, 15667830596, 15983920570, 16299291039,
  16613942002, 16927873460, 17241085413, 17553577860, 17865350802, 18176404238, 18486738169, 18796352594, 19105247514, 19413422928,
  19720878837, 20027615240, 20333632138, 20638929530, 20943507417, 21247365798, 21550504674, 21852924044, 22154623909, 22455604268,
  22755865122, 23055406470, 23354228313, 23652330650, 23949713482, 24246376809, 24542320630, 24837544946, 25132049757, 25425835063,
  25718900863, 26011247158, 26302873948, 26593781233, 26883969013, 27173437288, 27462186058, 27750215323, 28037525083, 28324115338,
  28609986088, 28895137333, 29179569074, 29463281310, 29746274041, 30028547268, 30310100990, 30590935208, 30871049921, 31150445130,
  31429120834, 31707077034, 31984313729, 32260830920, 32536628607, 32811706790, 33086065468, 33359704642, 33632624312, 33904824478,
  34176305140, 34447066298, 34717107952, 34986430102, 35255032747, 35522915888, 35790079525, 36056523658, 36322248287, 36587253412,
  36851539033, 37115105150, 37377951763, 37640078872, 37901486476, 38162174576, 38422143172, 38681392264, 38939921851, 39197731934,
  39454822512, 39711193586, 39966845155, 40221777219, 40475989779, 40729482834, 40982256384, 41234310429, 41485644969, 41736260004,
  41986155534, 42235331558, 42483788077, 42731525091, 42978542599, 43224840601, 43470419098, 43715278089, 43959417574, 44202837553,
  44445538026, 44687518992, 44928780452, 45169322405, 45409144852, 45648247792, 45886631226, 46124295153, 46361239573, 46597464486,
  46832969892, 47067755791, 47301822183, 47535169067, 47767796444, 47999704314, 48230892676, 48461361531, 48691110878, 48920140718,
  49148451050, 49376041875, 49602913192, 49829065002, 50054497304, 50279210099, 50503203386, 50726477166, 50949031439, 51170866204,
  51391981462, 51612377213, 51832053457, 52051010194, 52269247424, 52486765148, 52703563365, 52919642076, 53135001281, 53349640980,
  53563561173, 53776761860, 53989243042, 54201004719, 54412046891, 54622369558, 54831972720, 55040856378, 55249020532, 55456465182,
  55663190329, 55869195972, 56074482113, 56279048751, 56482895886, 56686023519, 56888431650, 57090120280, 57291089408, 57491339035,
  57690869161, 57889679786, 58087770911, 58285142536, 58481794660, 58677727285, 58872940410, 59067434035, 59261208161, 59454262787,
  59646597914, 59838213542, 60029109671, 60219286301, 60408743432, 60597481064, 60785499197, 60972797830, 61159376964, 61345236599,
  61530376734, 61714797370, 61898498506, 62081480142, 62263742278, 62445284913, 62626108048, 62806211682, 62985595814, 63164260445,
  63342205574, 63519431200, 63695937323, 63871723943, 64046791060, 64221138672, 64394766780, 64567675383, 64739864480, 64911334071,
  65082084156, 65252114734, 65421425804, 65590017366, 65757889419, 65925041963, 66091474997, 66257188521, 66422182534, 66586457035,
  66750012024, 66912847501, 67074963464, 67236359914, 67397036850, 67556994271, 67716232177, 67874750567, 68032549441, 68189628799,
  68345988640, 68501628964, 68656549771, 68810751060, 68964232831, 69116995084, 69269037818, 69420361034, 69570964731, 69720848909,
  69870013568, 70018458709, 70166184331, 70313190434, 70459477019, 70605044085, 70749891633, 70894019664, 71037428177, 71180117173,
  71322086653, 71463336617, 71603867066, 71743678000, 71882769420, 72021141327, 72158793721, 72295726604, 72431939976, 72567433838,
  72702208192, 72836263038, 72969598378, 73102214213, 73234110544, 73365287372, 73495744698, 73625482524, 73754500852, 73882799683,
  74010379018, 74137238859, 74263379207, 74388800064, 74513501431, 74637483310, 74760745702, 74883288609, 75005112033, 75126215975,
  75246600436, 75366265418, 75485210923, 75603436951, 75720943504, 75837730584, 75953798191, 76069146326, 76183774990, 76297684185,
  76410873910, 76523344166, 76635094954, 76746126274, 76856438125, 76966030508, 77074903423, 77183056869, 77290490845, 77397205350,
  77503200384, 77608475946, 77713032034, 77816868647, 77919985783, 78022383441, 78124061618, 78225020313, 78325259523, 78424779246,
  78523579480, 78621660222, 78719021470, 78815663220, 78911585470, 79006788217, 79101271458, 79195035190, 79288079409, 79380404113,
  79472009298, 79562894961, 79653061099, 79742507708, 79831234785, 79919242327, 80006530331, 80093098793, 80178947710, 80264077079,
  80348486897, 80432177161, 80515147868, 80597399016, 80678930601, 80759742622, 80839835075, 80919207959, 80997861271, 81075795009,
  81153009172, 81229503758, 81305278765, 81380334193, 81454670040, 81528286306, 81601182989, 81673360090, 81744817609, 81815555545,
  81885573899, 81954872672, 82023451865, 82091311478, 82158451514, 82224871974, 82290572860, 82355554174, 82419815919, 82483358097,
  82546180712, 82608283767, 82669667266, 82730331212, 82790275610, 82849500465, 82908005781, 82965791563, 83022857817, 83079204548,
  83134831762, 83189739465, 83243927663, 83297396363, 83350145571, 83402175294, 83453485540, 83504076315, 83553947627, 83603099484,
  83651531894, 83699244864, 83746238402, 83792512516, 83838067214, 83882902505, 83927018396, 83970414896, 84013092012, 84055049753,
  84096288126, 84136807139, 84176606800, 84215687116, 84254048094, 84291689741, 84328612063, 84364815067, 84400298759, 84435063144,
  84469108227, 84502434012, 84535040503, 84566927704, 84598095616, 84628544242, 84658273582, 84687283636, 84715574403, 84743145881,
  84769998067, 84796130956, 84821544543, 84846238820, 84870213779, 84893469410, 84916005700, 84937822636, 84958920203, 84979298384,
  84998957162, 85017896519, 85036116434, 85053616888, 85070397859, 85086459326, 85101801268, 85116423662, 85130326486, 85143509717,
  85155973333, 85167717311, 85178741629, 85189046266, 85198631199, 85207496408, 85215641872, 85223067571, 85229773486, 85235759598,
  85241025889, 85245572343, 85249398943, 85252505674, 85254892523, 85256559476, 85257506521, 85257733648, 85257240847, 85256028110,
  85254095430, 85251442802, 85248070220, 85243977682, 85239165186, 85233632732, 85227380321, 85220407955, 85212715639, 85204303378,
  85195171179, 85185319051, 85174747004, 85163455049, 85151443200, 85138711472, 85125259881, 85111088444, 85096197180, 85080586110,
  85064255256, 85047204641, 85029434290, 85010944228, 84991734483, 84971805083, 84951156057, 84929787436, 84907699251, 84884891535,
  84861364321, 84837117645, 84812151541, 84786466045, 84760061194, 84732937026, 84705093579, 84676530891, 84647249002, 84617247951,
  84586527777, 84555088521, 84522930222, 84490052920, 84456456655, 84422141466, 84387107393, 84351354475, 84314882750, 84277692256,
  84239783031, 84201155110, 84161808528, 84121743320, 84080959519, 84039457156, 83997236261, 83954296863, 83910638987, 83866262659,
  83821167901, 83775354733, 83728823173, 83681573236, 83633604934, 83584918276, 83535513268, 83485389913, 83434548210, 83382988153,
  83330709734, 83277712940, 83223997753, 83169564150, 83114412103, 83058541579, 83001952540, 82944644941, 82886618730, 82827873850,
  82768410236, 82708227816, 82647326510, 82585706229, 82523366877, 82460308347, 82396530523, 82332033279, 82266816478, 82200879971,
  82134223597, 82066847181, 81998750534, 81929933452, 81860395715, 81790137084, 81719157340, 81647456280, 81575033720, 81501889491,
  81428023441, 81353435433, 81278125351, 81202093090, 81125338559, 81047861682, 80969662397, 80890740655, 80811096421, 80730729673,
  80649640401, 80567828607, 80485294304, 80402037518, 80318058284, 80233356650, 80147932672, 80061786416, 79974917959, 79887327385,
  79799014788, 79709980270, 79620223941, 79529745918, 79438546326, 79346625297, 79253982970, 79160619489, 79066535004, 78971729671,
  78876203652, 78779957112, 78682990221, 78585303153, 78486896086, 78387769202, 78287922690, 78187356753, 78086071594, 77984067417,
  77881344428, 77777902833, 77673742838, 77568864650, 77463268473, 77356954517, 77249922990, 77142174098, 77033708044, 76924525030,
  76814625252, 76704008906, 76592676183, 76480627270, 76367862350, 76254381601, 76140185197, 76025273306, 75909646090, 75793303706,
  75676246303, 75558474027, 75439987017, 75320785404, 75200869311, 75080238851, 74958894128, 74836835238, 74714062266, 74590575286,
  74466374360, 74341459540, 74215830867, 74089488368, 73962432057, 73834661934, 73706177988, 73576980194, 73447068508, 73316442873,
  73185103215, 73053049441, 72920281444, 72786799095, 72652602250, 72517690742, 72382064385, 72245722973, 72108666276, 71970894042,
  71832405996, 71693201838, 71553281242, 71412643856, 71271289301, 71129217168, 70986427019, 70842918387, 70698690771, 70553743638,
  70408076418, 70261688505, 70114579254, 69966747980, 69818193957, 69668916414, 69518914533, 69368187449, 69216734245, 69064553951,
  68911645537, 68758007915, 68603639931, 68448540362, 68292707912, 68136141207, 67978838788, 67820799103, 67662020501, 67502501222,
  67342239383, 67181232968, 67019479807, 66856977557, 66693723662, 66529720245, 66364969474, 66199473397, 66033233901, 65866252918,
  65698532344, 65530074758, 65360881379, 65190954032, 65020294507, 64848904557, 64676785895, 64503940200, 64330369111, 64156074231,
  63981057080, 63805319185, 63628862037, 63451687089, 63273795755, 63095189412, 62915869350, 62735836871, 62555093237, 62373639673,
  62191477364, 62008607407, 61825030910, 61640748942, 61455762533, 61270072673, 61083680313, 60896586363, 60708791694, 60520297083,
  60331103319, 60141211150, 59950621284, 59759334387, 59567351083, 59374672629, 59181300798, 58987235954, 58792478533, 58597028812,
  58400887023, 58204053471, 58006528297, 57808311596, 57609404148, 57409805949, 57209516947, 57008537042, 56806866086, 56604503881,
  56401450179, 56197704814, 55993267435, 55788137638, 55582314968, 55375799052, 55168589324, 54960685163, 54752086033, 54542791197,
  54332800301, 54122112633, 53910727270, 53698643227, 53485859454, 53272374837, 53058188355, 52843298759, 52627704728, 52411404872,
  52194397728, 51976681930, 51758255862, 51539117828, 51319266052, 51098698940, 50877414684, 50655410988, 50432685886, 50209237223,
  49985062575, 49760159735, 49534526052, 49308159166, 49081056164, 48853214317, 48624630698, 48395302240, 48165225779, 47934397987,
  47702815367, 47470474303, 47237371024, 47003501602, 46768861954, 46533447782, 46297254788, 46060278283, 45822513369, 45583954928,
  45344597605, 45104435793, 44863463623, 44621674935, 44379063267, 44135621828, 43891343560, 43646220907, 43400245894, 43153410094,
  42905704578, 42657119865, 42407645867, 42157271816, 41905986214, 41653776643, 41400629696, 41146530823, 40891464128, 40635412124,
  40378355370, 40120272022, 39861137169, 39600921114, 39340229411, 39079069982, 38817429448, 38555288825, 38292656054, 38029528254,
  37765996121, 37501885354, 37237276240, 36972165766, 36706550880, 36440428486, 36173795447, 35906648580, 35638984660, 35370794511,
  35102080721, 34832839921, 34563068695, 34292763575, 34021921042, 33750531333, 33478597021, 33206114425, 32933079819, 32659489394,
  32385332829, 32110612683, 31835324992, 31559465701, 31283030701, 31006015816, 30728416804, 30450229348, 30171442135, 29892057637,
  29612071316, 29331478553, 29050274648, 28768454820, 28486101975, 28203284491, 27919821030, 27635721204, 27350964734, 27065546119,
  26779475147, 26492730730, 26205307075, 25917293298, 25628588207, 25339185621, 25049079264, 24758262698, 24466729368, 24174472597,
  23881502682, 23587795460, 23293343810, 22998140416, 22702195833, 22405484380, 22107998268, 21809748205, 21510707253, 21210924605,
  20910353402, 20608965388, 20306751558, 20003702634, 19699809120, 19395082126, 19089490741, 18783024683, 18475673412, 18167426047,
  17858293900, 17548242957, 17237261361, 16925336924, 16612491388, 16298695603, 15983884186, 15668097685, 15351309628, 15033482900,
  14714643360, 14394730848, 14073780788, 13751718785, 13428566039, 13104293760, 12778881124, 12452312221, 12124562778, 11795607318,
  11465426943, 11133998019, 10801296047, 10467297302, 10131969473, 9795308524, 9457259124, 9117789444, 8776865926, 8434452836,
  8090511979, 7745003575, 7397884069, 7049108036, 6698626137, 6346396926, 5992348539, 5636419178, 5278541814, 4918642925,
  4556641822, 4192450080, 3825969137, 3457093433, 3085691873, 2711623492, 2334726188, 1954810375, 1571653532, 1184983999,
  794469998, 399691062, 0]

private def eVec130 : List Nat :=
[0, 3989469, 7975261, 11957338, 15935660, 19910189, 23880887, 27847713, 31810630, 35769599,
  39724581, 43675538, 47622432, 51565224, 55503877, 59438351, 63368610, 67294614, 71216327, 75133710,
  79046726, 82955337, 86859506, 90759194, 94654365, 98544982, 102431006, 106312402, 110189131, 114061158,
  117928444, 121790954, 125648650, 129501496, 133349455, 137192491, 141030567, 144863648, 148691697, 152514677,
  156332553, 160145289, 163952849, 167755197, 171552297, 175344115, 179130613, 182911758, 186687513, 190457844,
  194222715, 197982091, 201735937, 205484218, 209226900, 212963948, 216695327, 220421002, 224140940, 227855106,
  231563465, 235265984, 238962628, 242653364, 246338157, 250016975, 253689782, 257356546, 261017233, 264671810,
  268320243, 271962500, 275598546, 279228350, 282851878, 286469097, 290079974, 293684478, 297282575, 300874234,
  304459421, 308038104, 311610252, 315175832, 318734813, 322287162, 325832848, 329371839, 332904103, 336429610,
  339948328, 343460225, 346965271, 350463435, 353954684, 357438990, 360916321, 364386645, 367849934, 371306156,
  374755281, 378197279, 381632120, 385059773, 388480209, 391893399, 395299311, 398697918, 402089188, 405473094,
  408849605, 412218693, 415580327, 418934481, 422281123, 425620227, 428951763, 432275702, 435592016, 438900678,
  442201658, 445494928, 448780461, 452058229, 455328204, 458590357, 461844663, 465091092, 468329618, 471560214,
  474782852, 477997506, 481204148, 484402752, 487593291, 490775738, 493950067, 497116252, 500274266, 503424083,
  506565677, 509699023, 512824094, 515940864, 519049309, 522149402, 525241119, 528324434, 531399321, 534465757,
  537523715, 540573172, 543614102, 546646481, 549670284, 552685488, 555692067, 558689999, 561679257, 564659820,
  567631663, 570594762, 573549095, 576494636, 579431364, 582359254, 585278285, 588188432, 591089673, 593981986,
  596865347, 599739735, 602605126, 605461498, 608308830, 611147099, 613976283, 616796361, 619607311, 622409111,
  625201740, 627985176, 630759398, 633524385, 636280117, 639026572, 641763729, 644491568, 647210068, 649919210,
  652618972, 655309334, 657990277, 660661780, 663323824, 665976389, 668619455, 671253004, 673877014, 676491469,
  679096347, 681691631, 684277302, 686853340, 689419727, 691976445, 694523475, 697060799, 699588399, 702106256,
  704614354, 707112674, 709601198, 712079909, 714548789, 717007822, 719456990, 721896275, 724325662, 726745133,
  729154671, 731554261, 733943884, 736323526, 738693170, 741052799, 743402399, 745741952, 748071444, 750390858,
  752700180, 754999393, 757288483, 759567434, 761836232, 764094861, 766343307, 768581555, 770809591, 773027400,
  775234968, 777432280, 779619324, 781796084, 783962548, 786118701, 788264530, 790400021, 792525161, 794639938,
  796744337, 798838346, 800921953, 802995144, 805057907, 807110229, 809152099, 811183504, 813204432, 815214870,
  817214808, 819204233, 821183134, 823151500, 825109318, 827056579, 828993270, 830919381, 832834901, 834739819,
  836634124, 838517807, 840390857, 842253263, 844105015, 845946104, 847776520, 849596252, 851405292, 853203629,
  854991255, 856768160, 858534334, 860289770, 862034458, 863768389, 865491555, 867203947, 868905556, 870596375,
  872276396, 873945610, 875604009, 877251586, 878888333, 880514242, 882129307, 883733519, 885326871, 886909357,
  888480970, 890041703, 891591549, 893130501, 894658553, 896175699, 897681933, 899177248, 900661639, 902135100,
  903597625, 905049208, 906489844, 907919528, 909338255, 910746018, 912142814, 913528638, 914903484, 916267349,
  917620227, 918962114, 920293007, 921612900, 922921790, 924219673, 925506546, 926782404, 928047243, 929301062,
  930543856, 931775622, 932996357, 934206058, 935404722, 936592347, 937768931, 938934469, 940088961, 941232404,
  942364796, 943486134, 944596418, 945695645, 946783814, 947860923, 948926970, 949981955, 951025877, 952058733,
  953080524, 954091249, 955090906, 956079496, 957057018, 958023471, 958978855, 959923171, 960856418, 961778596,
  962689706, 963589748, 964478722, 965356630, 966223472, 967079248, 967923960, 968757608, 969580195, 970391721,
  971192187, 971981596, 972759949, 973527248, 974283494, 975028689, 975762837, 976485939, 977197997, 977899013,
  978588992, 979267934, 979935844, 980592724, 981238576, 981873405, 982497213, 983110005, 983711783, 984302551,
  984882313, 985451072, 986008833, 986555601, 987091378, 987616170, 988129980, 988632814, 989124676, 989605571,
  990075503, 990534479, 990982502, 991419578, 991845713, 992260912, 992665180, 993058524, 993440948, 993812460,
  994173064, 994522767, 994861576, 995189497, 995506535, 995812699, 996107993, 996392426, 996666004, 996928735,
  997180624, 997421680, 997651909, 997871320, 998079920, 998277716, 998464716, 998640928, 998806361, 998961021,
  999104918, 999238060, 999360454, 999472110, 999573037, 999663242, 999742734, 999811524, 999869618, 999917028,
  999953762, 999979829, 999995238, 1000000000, 999994124, 999977619, 999950496, 999912764, 999864433, 999805514,
  999736017, 999655952, 999565329, 999464159, 999352453, 999230222, 999097475, 998954224, 998800481, 998636255,
  998461559, 998276404, 998080800, 997874760, 997658295, 997431417, 997194138, 996946469, 996688422, 996420010,
  996141245, 995852138, 995552704, 995242953, 994922899, 994592554, 994251931, 993901043, 993539904, 993168525,
  992786921, 992395105, 991993090, 991580890, 991158518, 990725988, 990283314, 989830510, 989367590, 988894568,
  988411458, 987918275, 987415033, 986901747, 986378432, 985845101, 985301771, 984748455, 984185169, 983611929,
  983028749, 982435645, 981832631, 981219725, 980596941, 979964295, 979321804, 978669482, 978007346, 977335412,
  976653696, 975962215, 975260985, 974550022, 973829343, 973098965, 972358904, 971609178, 970849803, 970080796,
  969302174, 968513955, 967716156, 966908795, 966091887, 965265452, 964429507, 963584070, 962729158, 961864789,
  960990981, 960107752, 959215121, 958313105, 957401723, 956480993, 955550934, 954611564, 953662901, 952704964,
  951737773, 950761345, 949775700, 948780856, 947776833, 946763650, 945741325, 944709878, 943669329, 942619696,
  941560999, 940493258, 939416491, 938330720, 937235962, 936132238, 935019569, 933897972, 932767470, 931628081,
  930479825, 929322723, 928156794, 926982060, 925798539, 924606253, 923405222, 922195465, 920977005, 919749860,
  918514052, 917269602, 916016529, 914754855, 913484600, 912205785, 910918431, 909622558, 908318189, 907005343,
  905684041, 904354305, 903016156, 901669615, 900314703, 898951441, 897579850, 896199953, 894811770, 893415323,
  892010636, 890597729, 889176625, 887747346, 886309915, 884864355, 883410689, 881948939, 880479129, 879001282,
  877515421, 876021569, 874519751, 873009990, 871492309, 869966733, 868433286, 866891991, 865342873, 863785957,
  862221266, 860648824, 859068658, 857480790, 855885247, 854282052, 852671230, 851052807, 849426807, 847793256,
  846152178, 844503599, 842847544, 841184039, 839513107, 837834776, 836149070, 834456015, 832755637, 831047960,
  829333012, 827610816, 825881399, 824144788, 822401006, 820650081, 818892038, 817126903, 815354701, 813575459,
  811789203, 809995958, 808195751, 806388606, 804574551, 802753612, 800925813, 799091182, 797249744, 795401526,
  793546552, 791684850, 789816445, 787941364, 786059631, 784171274, 782276318, 780374790, 778466714, 776552118,
  774631027, 772703467, 770769463, 768829043, 766882231, 764929055, 762969538, 761003708, 759031590, 757053210,
  755068593, 753077766, 751080754, 749077582, 747068277, 745052865, 743031369, 741003817, 738970234, 736930644,
  734885075, 732833550, 730776096, 728712738, 726643500, 724568409, 722487490, 720400767, 718308266, 716210012,
  714106030, 711996345, 709880982, 707759966, 705633322, 703501074, 701363247, 699219867, 697070957, 694916543,
  692756648, 690591298, 688420517, 686244329, 684062759, 681875831, 679683568, 677485997, 675283139, 673075020,
  670861664, 668643095, 666419335, 664190410, 661956343, 659717174, 657472942, 655223685, 652969443, 650710254,
  648446155, 646177185, 643903381, 641624781, 639341421, 637053337, 634760567, 632463145, 630161109, 627854493,
  625543333, 623227663, 620907519, 618582935, 616253944, 613920581, 611582880, 609240874, 606894595, 604544077,
  602189353, 599830454, 597467413, 595100262, 592729032, 590353755, 587974462, 585591183, 583203950, 580812793,
  578417741, 576018826, 573616076, 571209522, 568799192, 566385115, 563967321, 561545837, 559120693, 556691916,
  554259535, 551823577, 549384069, 546941039, 544494515, 542044522, 539591088, 537134239, 534674001, 532210400,
  529743463, 527273215, 524799681, 522322887, 519842857, 517359618, 514873192, 512383605, 509890882, 507395046,
  504896121, 502394131, 499889099, 497381049, 494870005, 492355989, 489839024, 487319132, 484796337, 482270661,
  479742125, 477210752, 474676564, 472139582, 469599827, 467057322, 464512086, 461964143, 459413511, 456860211,
  454304265, 451745693, 449184515, 446620750, 444054419, 441485541, 438914137, 436340225, 433763825, 431184956,
  428603637, 426019886, 423433724, 420845167, 418254234, 415660945, 413065316, 410467366, 407867112, 405264574,
  402659767, 400052709, 397443419, 394831912, 392218206, 389602319, 386984266, 384364064, 381741730, 379117280,
  376490731, 373862099, 371231400, 368598649, 365963862, 363327056, 360688245, 358047445, 355404671, 352759939,
  350113264, 347464660, 344814143, 342161727, 339509311, 336856895, 334204479, 331552063, 328899647, 326247231,
  323594815, 320942399, 318289983, 315637567, 312985151, 310332735, 307680319, 305027903, 302375487, 299723071,
  297070655, 294418239, 291765823, 289113407, 286460991, 283808575, 281156159, 278503743, 275851327, 273198911,
  270546495, 267894079, 265241663, 262589247, 259936831, 257284415, 254631999, 251979583, 249327167, 246674751,
  244022335, 241369919, 238717503, 236065087, 233412671, 230760255, 228107839, 225455423, 222803007, 220150591,
  217498175, 214845759, 212193343, 209540927, 206888511, 204236095, 201583679, 198931263, 196278847, 193626431,
  190974015, 188321599, 185669183, 183016767, 180364351, 177711935, 175059519, 172407103, 169754687, 167102271,
  164449854, 161797437, 159145020, 156492603, 153840186, 151187769, 148535352, 145882935, 143230518, 140578101,
  137925684, 135273267, 132620850, 129968433, 127316016, 124663599, 122011182, 119358765, 116706348, 114053931,
  111401514, 108749097, 106096680, 103444263, 100791846, 98139429, 95487012, 92834595, 90182178, 87529761,
  84877344, 82224927, 79572510, 76920093, 74267676, 71615259, 68962842, 66310425, 63658008, 61005591,
  58353174, 55700757, 53048340, 50395923, 47743506, 45091089, 42438672, 39786255, 37133838, 34481421,
  31829004, 29176587, 26524170, 23871753, 21219336, 18566919, 15914502, 13262085, 10609668, 7957251,
  5304834, 2652417, 0]

private def u130 : List Nat :=
[0, 349906713, 699093920, 1047561622, 1395309819, 1742338512, 2088647700, 2434237383, 2779107561, 3123258234,
  3466689402, 3809401065, 4151393223, 4492665876, 4833219024, 5173052667, 5512166806, 5850561440, 6188236569, 6525192193,
  6861428312, 7196944926, 7531742035, 7865819639, 8199177738, 8531816332, 8863735421, 9194935005, 9525415084, 9855175658,
  10184216726, 10512538289, 10840140347, 11167022900, 11493185948, 11818629491, 12143353529, 12467358061, 12790643088, 13113208610,
  13435054627, 13756181139, 14076588145, 14396275646, 14715243642, 15033492132, 15351021117, 15667830597, 15983920571, 16299291040,
  16613942003, 16927873461, 17241085414, 17553577861, 17865350803, 18176404239, 18486738170, 18796352595, 19105247515, 19413422929,
  19720878838, 20027615241, 20333632139, 20638929531, 20943507418, 21247365799, 21550504675, 21852924045, 22154623910, 22455604269,
  22755865123, 23055406471, 23354228314, 23652330651, 23949713483, 24246376810, 24542320631, 24837544947, 25132049758, 25425835064,
  25718900864, 26011247159, 26302873949, 26593781234, 26883969014, 27173437289, 27462186059, 27750215324, 28037525084, 28324115340,
  28609986090, 28895137335, 29179569076, 29463281312, 29746274043, 30028547270, 30310100992, 30590935210, 30871049923, 31150445132,
  31429120836, 31707077036, 31984313731, 32260830922, 32536628609, 32811706792, 33086065470, 33359704644, 33632624314, 33904824480,
  34176305142, 34447066300, 34717107954, 34986430104, 35255032749, 35522915890, 35790079527, 36056523660, 36322248289, 36587253414,
  36851539035, 37115105152, 37377951765, 37640078874, 37901486478, 38162174578, 38422143174, 38681392266, 38939921853, 39197731936,
  39454822514, 39711193588, 39966845157, 40221777221, 40475989781, 40729482836, 40982256386, 41234310431, 41485644971, 41736260006,
  41986155536, 42235331560, 42483788079, 42731525093, 42978542601, 43224840603, 43470419100, 43715278091, 43959417576, 44202837555,
  44445538028, 44687518994, 44928780454, 45169322407, 45409144854, 45648247794, 45886631228, 46124295155, 46361239575, 46597464488,
  46832969894, 47067755793, 47301822185, 47535169069, 47767796446, 47999704316, 48230892678, 48461361533, 48691110880, 48920140720,
  49148451052, 49376041877, 49602913194, 49829065004, 50054497306, 50279210101, 50503203388, 50726477168, 50949031441, 51170866206,
  51391981464, 51612377215, 51832053459, 52051010196, 52269247426, 52486765150, 52703563367, 52919642078, 53135001283, 53349640982,
  53563561175, 53776761862, 53989243044, 54201004721, 54412046893, 54622369560, 54831972723, 55040856381, 55249020535, 55456465185,
  55663190332, 55869195975, 56074482116, 56279048754, 56482895889, 56686023522, 56888431653, 57090120283, 57291089411, 57491339038,
  57690869164, 57889679789, 58087770914, 58285142539, 58481794663, 58677727288, 58872940413, 59067434038, 59261208164, 59454262790,
  59646597917, 59838213545, 60029109674, 60219286304, 60408743435, 60597481067, 60785499200, 60972797833, 61159376967, 61345236602,
  61530376737, 61714797373, 61898498509, 62081480145, 62263742281, 62445284916, 62626108051, 62806211685, 62985595817, 63164260448,
  63342205577, 63519431203, 63695937326, 63871723946, 64046791063, 64221138675, 64394766783, 64567675386, 64739864483, 64911334074,
  65082084159, 65252114737, 65421425807, 65590017369, 65757889422, 65925041966, 66091475000, 66257188524, 66422182537, 66586457038,
  66750012027, 66912847504, 67074963467, 67236359917, 67397036853, 67556994274, 67716232180, 67874750570, 68032549444, 68189628802,
  68345988643, 68501628967, 68656549774, 68810751063, 68964232834, 69116995087, 69269037821, 69420361037, 69570964734, 69720848912,
  69870013571, 70018458712, 70166184334, 70313190437, 70459477022, 70605044088, 70749891636, 70894019667, 71037428180, 71180117176,
  71322086656, 71463336620, 71603867069, 71743678003, 71882769423, 72021141330, 72158793724, 72295726607, 72431939979, 72567433841,
  72702208195, 72836263041, 72969598381, 73102214216, 73234110547, 73365287375, 73495744701, 73625482527, 73754500855, 73882799686,
  74010379021, 74137238862, 74263379210, 74388800067, 74513501434, 74637483313, 74760745705, 74883288612, 75005112036, 75126215978,
  75246600439, 75366265421, 75485210926, 75603436954, 75720943507, 75837730587, 75953798194, 76069146329, 76183774993, 76297684188,
  76410873913, 76523344169, 76635094957, 76746126277, 76856438128, 76966030511, 77074903426, 77183056872, 77290490848, 77397205353,
  77503200387, 77608475949, 77713032037, 77816868650, 77919985786, 78022383444, 78124061621, 78225020316, 78325259526, 78424779249,
  78523579483, 78621660225, 78719021473, 78815663223, 78911585473, 79006788220, 79101271461, 79195035193, 79288079412, 79380404116,
  79472009301, 79562894964, 79653061102, 79742507711, 79831234788, 79919242330, 80006530334, 80093098796, 80178947713, 80264077082,
  80348486900, 80432177164, 80515147871, 80597399019, 80678930604, 80759742625, 80839835078, 80919207962, 80997861274, 81075795012,
  81153009175, 81229503761, 81305278768, 81380334196, 81454670043, 81528286309, 81601182992, 81673360093, 81744817612, 81815555548,
  81885573902, 81954872675, 82023451868, 82091311481, 82158451517, 82224871977, 82290572863, 82355554177, 82419815922, 82483358100,
  82546180715, 82608283770, 82669667269, 82730331215, 82790275613, 82849500468, 82908005784, 82965791566, 83022857820, 83079204551,
  83134831765, 83189739468, 83243927666, 83297396366, 83350145574, 83402175297, 83453485543, 83504076318, 83553947630, 83603099487,
  83651531897, 83699244867, 83746238405, 83792512519, 83838067217, 83882902508, 83927018399, 83970414899, 84013092015, 84055049756,
  84096288129, 84136807142, 84176606803, 84215687119, 84254048097, 84291689744, 84328612066, 84364815070, 84400298762, 84435063147,
  84469108230, 84502434015, 84535040506, 84566927707, 84598095619, 84628544245, 84658273585, 84687283639, 84715574406, 84743145884,
  84769998070, 84796130959, 84821544546, 84846238823, 84870213782, 84893469413, 84916005703, 84937822639, 84958920206, 84979298387,
  84998957165, 85017896522, 85036116437, 85053616891, 85070397862, 85086459329, 85101801271, 85116423665, 85130326489, 85143509720,
  85155973336, 85167717314, 85178741632, 85189046269, 85198631202, 85207496411, 85215641875, 85223067574, 85229773489, 85235759601,
  85241025892, 85245572346, 85249398946, 85252505677, 85254892526, 85256559479, 85257506524, 85257733651, 85257240850, 85256028113,
  85254095433, 85251442805, 85248070223, 85243977685, 85239165189, 85233632735, 85227380324, 85220407958, 85212715642, 85204303381,
  85195171182, 85185319054, 85174747007, 85163455052, 85151443203, 85138711475, 85125259884, 85111088447, 85096197183, 85080586113,
  85064255259, 85047204644, 85029434293, 85010944231, 84991734486, 84971805086, 84951156060, 84929787439, 84907699254, 84884891538,
  84861364324, 84837117648, 84812151544, 84786466048, 84760061197, 84732937029, 84705093582, 84676530894, 84647249005, 84617247954,
  84586527780, 84555088524, 84522930225, 84490052923, 84456456658, 84422141469, 84387107396, 84351354478, 84314882753, 84277692259,
  84239783034, 84201155113, 84161808531, 84121743323, 84080959522, 84039457159, 83997236264, 83954296866, 83910638990, 83866262662,
  83821167904, 83775354736, 83728823176, 83681573239, 83633604937, 83584918279, 83535513271, 83485389916, 83434548213, 83382988156,
  83330709737, 83277712943, 83223997756, 83169564153, 83114412106, 83058541582, 83001952543, 82944644944, 82886618733, 82827873853,
  82768410239, 82708227819, 82647326513, 82585706232, 82523366880, 82460308350, 82396530526, 82332033282, 82266816481, 82200879974,
  82134223600, 82066847184, 81998750537, 81929933455, 81860395718, 81790137087, 81719157343, 81647456283, 81575033723, 81501889494,
  81428023444, 81353435436, 81278125354, 81202093093, 81125338562, 81047861685, 80969662400, 80890740658, 80811096424, 80730729676,
  80649640404, 80567828610, 80485294307, 80402037521, 80318058287, 80233356653, 80147932675, 80061786419, 79974917962, 79887327388,
  79799014791, 79709980273, 79620223944, 79529745921, 79438546329, 79346625300, 79253982973, 79160619492, 79066535007, 78971729674,
  78876203655, 78779957115, 78682990224, 78585303156, 78486896089, 78387769205, 78287922693, 78187356756, 78086071597, 77984067420,
  77881344431, 77777902836, 77673742841, 77568864653, 77463268476, 77356954520, 77249922993, 77142174101, 77033708047, 76924525033,
  76814625255, 76704008909, 76592676186, 76480627273, 76367862353, 76254381604, 76140185200, 76025273309, 75909646093, 75793303709,
  75676246306, 75558474030, 75439987020, 75320785407, 75200869314, 75080238854, 74958894131, 74836835241, 74714062269, 74590575289,
  74466374363, 74341459543, 74215830870, 74089488371, 73962432060, 73834661937, 73706177991, 73576980197, 73447068511, 73316442876,
  73185103218, 73053049444, 72920281447, 72786799098, 72652602253, 72517690745, 72382064388, 72245722976, 72108666279, 71970894045,
  71832405999, 71693201841, 71553281245, 71412643859, 71271289304, 71129217171, 70986427022, 70842918390, 70698690774, 70553743641,
  70408076421, 70261688508, 70114579257, 69966747983, 69818193960, 69668916417, 69518914536, 69368187452, 69216734248, 69064553954,
  68911645540, 68758007918, 68603639934, 68448540365, 68292707915, 68136141210, 67978838791, 67820799106, 67662020504, 67502501225,
  67342239386, 67181232971, 67019479809, 66856977559, 66693723664, 66529720247, 66364969476, 66199473399, 66033233903, 65866252920,
  65698532346, 65530074760, 65360881381, 65190954034, 65020294509, 64848904559, 64676785897, 64503940202, 64330369113, 64156074233,
  63981057082, 63805319187, 63628862039, 63451687091, 63273795757, 63095189414, 62915869352, 62735836873, 62555093239, 62373639675,
  62191477366, 62008607409, 61825030912, 61640748944, 61455762535, 61270072675, 61083680315, 60896586365, 60708791696, 60520297085,
  60331103321, 60141211152, 59950621286, 59759334389, 59567351085, 59374672631, 59181300800, 58987235956, 58792478535, 58597028814,
  58400887025, 58204053473, 58006528299, 57808311598, 57609404150, 57409805951, 57209516949, 57008537044, 56806866088, 56604503883,
  56401450181, 56197704816, 55993267437, 55788137640, 55582314970, 55375799054, 55168589326, 54960685165, 54752086035, 54542791199,
  54332800303, 54122112635, 53910727272, 53698643229, 53485859456, 53272374839, 53058188357, 52843298761, 52627704730, 52411404874,
  52194397730, 51976681932, 51758255864, 51539117830, 51319266054, 51098698942, 50877414686, 50655410990, 50432685888, 50209237225,
  49985062577, 49760159737, 49534526054, 49308159168, 49081056166, 48853214319, 48624630700, 48395302242, 48165225781, 47934397989,
  47702815369, 47470474305, 47237371026, 47003501604, 46768861956, 46533447784, 46297254790, 46060278285, 45822513371, 45583954930,
  45344597607, 45104435795, 44863463625, 44621674937, 44379063269, 44135621830, 43891343562, 43646220909, 43400245896, 43153410096,
  42905704580, 42657119867, 42407645869, 42157271818, 41905986216, 41653776645, 41400629698, 41146530825, 40891464130, 40635412126,
  40378355372, 40120272024, 39861137171, 39600921116, 39340229413, 39079069984, 38817429450, 38555288826, 38292656055, 38029528255,
  37765996122, 37501885355, 37237276241, 36972165767, 36706550881, 36440428487, 36173795448, 35906648581, 35638984661, 35370794512,
  35102080722, 34832839922, 34563068696, 34292763576, 34021921043, 33750531334, 33478597022, 33206114426, 32933079820, 32659489395,
  32385332830, 32110612684, 31835324993, 31559465702, 31283030702, 31006015817, 30728416805, 30450229349, 30171442136, 29892057638,
  29612071317, 29331478554, 29050274649, 28768454821, 28486101976, 28203284492, 27919821031, 27635721205, 27350964735, 27065546120,
  26779475148, 26492730731, 26205307076, 25917293299, 25628588208, 25339185622, 25049079265, 24758262699, 24466729369, 24174472598,
  23881502683, 23587795461, 23293343811, 22998140417, 22702195834, 22405484381, 22107998269, 21809748206, 21510707254, 21210924606,
  20910353403, 20608965389, 20306751559, 20003702635, 19699809121, 19395082127, 19089490742, 18783024684, 18475673413, 18167426048,
  17858293901, 17548242958, 17237261362, 16925336925, 16612491389, 16298695604, 15983884187, 15668097686, 15351309629, 15033482901,
  14714643361, 14394730849, 14073780789, 13751718786, 13428566040, 13104293761, 12778881125, 12452312222, 12124562779, 11795607319,
  11465426944, 11133998020, 10801296048, 10467297303, 10131969474, 9795308525, 9457259125, 9117789445, 8776865927, 8434452837,
  8090511980, 7745003576, 7397884070, 7049108037, 6698626138, 6346396927, 5992348540, 5636419179, 5278541815, 4918642926,
  4556641823, 4192450081, 3825969138, 3457093434, 3085691874, 2711623493, 2334726189, 1954810376, 1571653533, 1184984000,
  794469999, 399691063, 0]

private def c169_out : List Nat :=
[0, 328357491, 656079048, 983164388, 1309613229, 1635425292, 1960600295, 2285137960, 2609038008, 2932300161,
  3254924142, 3576909674, 3898256481, 4218964288, 4539032820, 4858461804, 5177250967, 5495400036, 5812908739, 6129776805,
  6446003964, 6761589947, 7076534484, 7390837307, 7704498148, 8017516741, 8329892819, 8641626117, 8952716370, 9263163313,
  9572966684, 9882126219, 10190641656, 10498512734, 10805739193, 11112320772, 11418257212, 11723548254, 12028193641, 12332193115,
  12635546419, 12938253298, 13240313496, 13541726759, 13842492833, 14142611465, 14442082403, 14740905394, 15039080188, 15336606534,
  15633484182, 15929712884, 16225292391, 16520222455, 16814502830, 17108133269, 17401113526, 17693443357, 17985122517, 18276150762,
  18566527850, 18856253538, 19145327585, 19433749750, 19721519793, 20008637475, 20295102556, 20580914798, 20866073964, 21150579817,
  21434432121, 21717630640, 22000175140, 22282065386, 22563301145, 22843882184, 23123808271, 23403079175, 23681694665, 23959654510,
  24236958481, 24513606350, 24789597888, 25064932868, 25339611063, 25613632246, 25886996193, 26159702678, 26431751477, 26703142367,
  26973875125, 27243949528, 27513365355, 27782122385, 28050220398, 28317659174, 28584438494, 28850558139, 29116017892, 29380817536,
  29644956854, 29908435631, 30171253651, 30433410699, 30694906562, 30955741027, 31215913880, 31475424910, 31734273905, 31992460654,
  32249984948, 32506846576, 32763045330, 33018581001, 33273453382, 33527662265, 33781207445, 34034088715, 34286305870, 34537858705,
  34788747016, 35038970600, 35288529254, 35537422776, 35785650964, 36033213617, 36280110535, 36526341519, 36771906368, 37016804885,
  37261036871, 37504602129, 37747500463, 37989731676, 38231295573, 38472191958, 38712420638, 38951981418, 39190874106, 39429098509,
  39666654435, 39903541692, 40139760090, 40375309439, 40610189549, 40844400232, 41077941299, 41310812562, 41543013834, 41774544928,
  42005405659, 42235595841, 42465115289, 42693963820, 42922141249, 43149647394, 43376482072, 43602645102, 43828136302, 44052955492,
  44277102491, 44500577121, 44723379202, 44945508557, 45166965007, 45387748376, 45607858487, 45827295165, 46046058234, 46264147519,
  46481562847, 46698304044, 46914370937, 47129763353, 47344481121, 47558524070, 47771892030, 47984584830, 48196602301, 48407944274,
  48618610581, 48828601055, 49037915528, 49246553834, 49454515807, 49661801282, 49868410094, 50074342078, 50279597071, 50484174911,
  50688075434, 50891298479, 51093843884, 51295711489, 51496901133, 51697412657, 51897245901, 52096400707, 52294876916, 52492674372,
  52689792917, 52886232394, 53081992648, 53277073523, 53471474865, 53665196518, 53858238329, 54050600145, 54242281812, 54433283178,
  54623604091, 54813244400, 55002203953, 55190482600, 55378080191, 55564996576, 55751231605, 55936785130, 56121657003, 56305847075,
  56489355199, 56672181227, 56854325013, 57035786411, 57216565275, 57396661459, 57576074819, 57754805210, 57932852487, 58110216507,
  58286897127, 58462894203, 58638207593, 58812837155, 58986782748, 59160044230, 59332621460, 59504514298, 59675722604, 59846246239,
  60016085064, 60185238940, 60353707729, 60521491293, 60688589495, 60855002198, 61020729266, 61185770563, 61350125953, 61513795302,
  61676778475, 61839075338, 62000685758, 62161609602, 62321846737, 62481397032, 62640260354, 62798436573, 62955925558, 63112727179,
  63268841307, 63424267813, 63579006568, 63733057445, 63886420316, 64039095054, 64191081533, 64342379627, 64492989211, 64642910160,
  64792142350, 64940685657, 65088539959, 65235705133, 65382181057, 65527967609, 65673064669, 65817472116, 65961189831, 66104217695,
  66246555589, 66388203395, 66529160995, 66669428273, 66809005112, 66947891397, 67086087012, 67223591843, 67360405775, 67496528695,
  67631960490, 67766701048, 67900750256, 68034108004, 68166774180, 68298748674, 68430031377, 68560622179, 68690520971, 68819727645,
  68948242094, 69076064210, 69203193886, 69329631017, 69455375496, 69580427218, 69704786079, 69828451973, 69951424797, 70073704447,
  70195290820, 70316183814, 70436383326, 70555889253, 70674701495, 70792819949, 70910244515, 71026975092, 71143011579, 71258353877,
  71373001885, 71486955504, 71600214633, 71712779174, 71824649027, 71935824094, 72046304275, 72156089471, 72265179583, 72373574512,
  72481274159, 72588278425, 72694587211, 72800200418, 72905117946, 73009339695, 73112865566, 73215695457, 73317829268, 73419266898,
  73520008245, 73620053207, 73719401682, 73818053567, 73916008759, 74013267156, 74109828655, 74205693153, 74300860547, 74395330735,
  74489103614, 74582179082, 74674557037, 74766237377, 74857220001, 74947504807, 75037091695, 75125980565, 75214171318, 75301663854,
  75388458074, 75474553880, 75559951176, 75644649864, 75728649848, 75811951033, 75894553325, 75976456629, 76057660853, 76138165904,
  76217971691, 76297078124, 76375485112, 76453192567, 76530200401, 76606508527, 76682116859, 76757025312, 76831233802, 76904742245,
  76977550559, 77049658663, 77121066477, 77191773922, 77261780919, 77331087392, 77399693264, 77467598460, 77534802906, 77601306529,
  77667109258, 77732211021, 77796611748, 77860311370, 77923309820, 77985607030, 78047202934, 78108097467, 78168290564, 78227782162,
  78286572199, 78344660613, 78402047343, 78458732330, 78514715514, 78569996836, 78624576239, 78678453666, 78731629060, 78784102366,
  78835873528, 78886942492, 78937309204, 78986973611, 79035935660, 79084195298, 79131752472, 79178607131, 79224759223, 79270208697,
  79314955501, 79358999585, 79402340897, 79444979387, 79486915003, 79528147695, 79568677411, 79608504099, 79647627708, 79686048186,
  79723765480, 79760779537, 79797090304, 79832697726, 79867601748, 79901802315, 79935299369, 79968092853, 80000182708, 80031568874,
  80062251290, 80092229893, 80121504619, 80150075402, 80177942175, 80205104868, 80231563409, 80257317726, 80282367742, 80306713379,
  80330354556, 80353291190, 80375523194, 80397050478, 80417872950, 80437990513, 80457403067, 80476110508, 80494112728, 80511409614,
  80528001049, 80543886911, 80559067071, 80573541396, 80587309746, 80600371974, 80612727927, 80624377443, 80635320353, 80645556500,
  80655085742, 80663907954, 80672023022, 80679430844, 80686131332, 80692124407, 80697410003, 80701988065, 80705858549, 80709021422,
  80711476662, 80713224257, 80714264206, 80714596518, 80714221211, 80713138313, 80711347862, 80708849906, 80705644500, 80701731710,
  80697111609, 80691784280, 80685749814, 80679008312, 80671559882, 80663404641, 80654542711, 80644974225, 80634699321, 80623718145,
  80612030849, 80599637593, 80586538543, 80572733871, 80558223756, 80543008382, 80527087941, 80510462628, 80493132646, 80475098204,
  80456359514, 80436916795, 80416770270, 80395920166, 80374366719, 80352110165, 80329150746, 80305488708, 80281124300, 80256057775,
  80230289391, 80203819408, 80176648090, 80148775704, 80120202520, 80090928812, 80060954855, 80030280927, 79998907308, 79966834282,
  79934062133, 79900591147, 79866421613, 79831553821, 79795988063, 79759724630, 79722763816, 79685105916, 79646751224, 79607700036,
  79567952649, 79527509359, 79486370462, 79444536255, 79402007033, 79358783092, 79314864727, 79270252233, 79224945906, 79178946046,
  79132252953, 79084866924, 79036788255, 78988017238, 78938554164, 78888399321, 78837552993, 78786015466, 78733787022, 78680867938,
  78627258489, 78572958946, 78517969575, 78462290637, 78405922391, 78348865090, 78291118982, 78232684311, 78173561315, 78113750226,
  78053251272, 77992064674, 77930190648, 77867629405, 77804381150, 77740446080, 77675824386, 77610516252, 77544521853, 77477841357,
  77410474924, 77342422706, 77273684845, 77204261475, 77134152721, 77063358698, 76991879511, 76919715256, 76846866018, 76773331872,
  76699112881, 76624209097, 76548620561, 76472347299, 76395389327, 76317746646, 76239419246, 76160407101, 76080710171, 76000328401,
  75919261722, 75837510049, 75755073279, 75671951294, 75588143957, 75503651113, 75418472589, 75332608192, 75246057709, 75158820906,
  75070897528, 74982287297, 74892989912, 74803005046, 74712332348, 74620971439, 74528921912, 74436183332, 74342755233, 74248637116,
  74153828451, 74058328670, 73962137168, 73865253302, 73767676386, 73669405689, 73570440434, 73470779792, 73370422881, 73269368759,
  73167616421, 73065164792, 72962012720, 72858158969, 72753602206, 72648340989, 72542373742, 72435702338, 72328328992, 72220256068,
  72111485358, 72002018631, 71891857610, 71781004023, 71669459577, 71557225956, 71444304824, 71330697798, 71216406500, 71101432530,
  70985777467, 70869442870, 70752430248, 70634741063, 70516376810, 70397339018, 70277629084, 70157248356, 70036198272, 69914480222,
  69792095602, 69669045927, 69545332493, 69420956545, 69295919335, 69170222153, 69043866209, 68916852690, 68789182763, 68660857572,
  68531878240, 68402245899, 68271961659, 68141026576, 68009441686, 67877208034, 67744326641, 67610798571, 67476624802, 67341806193,
  67206343646, 67070238040, 66933490785, 66796102252, 66658073285, 66519404704, 66380097308, 66240151871, 66099569145, 65958349858,
  65816494715, 65674004363, 65530879459, 65387120638, 65242728510, 65097703660, 64952046651, 64805757982, 64658838167, 64511287693,
  64363107024, 64214296597, 64064856786, 63914787977, 63764090532, 63612764786, 63460811048, 63308229599, 63155020695, 63001184564,
  62846721366, 62691631275, 62535914436, 62379570966, 62222600954, 62065004461, 61906782036, 61747934631, 61588462119, 61428364430,
  61267641375, 61106292734, 60944318345, 60781717922, 60618491148, 60454638234, 60290158791, 60125052396, 59959318591, 59792956882,
  59625966741, 59458347602, 59290098963, 59121220183, 58951710582, 58781569441, 58610796108, 58439389782, 58267349621, 58094674851,
  57921364543, 57747418065, 57572834512, 57397612816, 57221751862, 57045250488, 56868107480, 56690321700, 56511891831, 56332816505,
  56153094298, 55972723731, 55791703400, 55610031708, 55427706998, 55244727550, 55061091782, 54876797950, 54691843933, 54506227862,
  54319947722, 54133001291, 53945386512, 53757100986, 53568142536, 53378508557, 53188196586, 52997204004, 52805528084, 52613166020,
  52420114880, 52226371597, 52031933011, 51836795840, 51640956677, 51444411994, 51247158093, 51049191272, 50850507526, 50651102682,
  50450972395, 50250112132, 50048517162, 49846182545, 49643103113, 49439273458, 49234687912, 49029340594, 48823225233, 48616335227,
  48408663617, 48200203047, 47990945728, 47780883390, 47570007228, 47358307862, 47145775188, 46932398326, 46718165495, 46503063857,
  46287079325, 46070196273, 45852397186, 45633662120, 45413967039, 45193882417, 44973468093, 44752751313, 44531637656, 44310125319,
  44088208213, 43865888763, 43643165110, 43420035374, 43196497654, 42972545643, 42748181792, 42523404140, 42298210706, 42072599488,
  41846563940, 41620097433, 41393207009, 41165899795, 40938155180, 40709966305, 40481349717, 40252298525, 40022815268, 39792921635,
  39562581851, 39331788772, 39100544890, 38868857632, 38636714793, 38404113943, 38171052614, 37937528328, 37703538565, 37469085880,
  37234167723, 36998776341, 36762909078, 36526568522, 36289751985, 36052467386, 35814701344, 35576434871, 35337675907, 35098421567,
  34858762545, 34618524537, 34377787826, 34136549397, 33894806195, 33652555121, 33409793034, 33166516749, 32922723037, 32678402719,
  32433558380, 32188186648, 31942284102, 31695847272, 31448872634, 31201350422, 30953283206, 30704667300, 30455498975, 30205774418,
  29955483304, 29704628188, 29453205101, 29201209983, 28948638722, 28695487139, 28441750985, 28187425940, 27932500685, 27676977688,
  27420852406, 27164120215, 26906776410, 26648816204, 26390322498, 26131363665, 25871758361, 25611516192, 25350616873, 25089054898,
  24826840049, 24563951230, 24300382642, 24036223395, 23771372290, 23505823139, 23239569659, 22972605405, 22704923814, 22436518201,
  22167398855, 21897541606, 21626939324, 21355584683, 21083488230, 20810624276, 20536985021, 20262581164, 19987385757, 19711447982,
  19434720970, 19157176454, 18878805417, 18599598571, 18319546406, 18038660020, 17756908489, 17474281518, 17190768552, 16906358697,
  16621063249, 16334848178, 16047701612, 15759611345, 15470599102, 15180635715, 14889655781, 14597699829, 14304741366, 14010743255,
  13715731333, 13419645416, 13122520903, 12824283372, 12524953997, 12224503957, 11922912399, 11620163380, 11316232593, 11011094525,
  10704730240, 10397116063, 10088227452, 9778040635, 9466523252, 9153671214, 8839429134, 8523765121, 8206645551, 7888034618,
  7567894050, 7246183981, 6922860764, 6597878871, 6271188851, 5942749131, 5612487707, 5280342623, 4946246671, 4610126125,
  4271900059, 3931479772, 3588766377, 3243653924, 2896010840, 2545695563, 2192545224, 1836369213, 1476943578, 1113994509,
  747186646, 376092361, 0]

private def c170_out : List Nat :=
[0, 295617374, 590631974, 885043752, 1178852661, 1472058654, 1764661684, 2056661704, 2348058668, 2638852529,
  2929043240, 3218630755, 3507615028, 3795996012, 4083773662, 4370947931, 4657518774, 4943486145, 5228849998, 5513610288,
  5797766970, 6081319999, 6364269329, 6646614915, 6928356713, 7209494678, 7490028765, 7769958930, 8049285128, 8328007315,
  8606125448, 8883639482, 9160549373, 9436855078, 9712556553, 9987653754, 10262146639, 10536035164, 10809319286, 11081998962,
  11354074149, 11625544805, 11896410888, 12166672355, 12436329163, 12705381271, 12973828637, 13241671219, 13508908976, 13775541866,
  14041569847, 14306992879, 14571810920, 14836023930, 15099631867, 15362634692, 15625032364, 15886824842, 16148012087, 16408594058,
  16668570716, 16927942021, 17186707934, 17444868415, 17702423425, 17959372925, 18215716877, 18471455241, 18726587979, 18981115053,
  19235036425, 19488352057, 19741061911, 19993165949, 20244664134, 20495556428, 20745842794, 20995523195, 21244597595, 21493065957,
  21740928244, 21988184420, 22234834449, 22480878295, 22726315923, 22971147296, 23215372380, 23458991139, 23702003538, 23944409542,
  24186209116, 24427402226, 24667988838, 24907968917, 25147342429, 25386109341, 25624269619, 25861823229, 26098770138, 26335110313,
  26570843721, 26805970329, 27040490104, 27274403014, 27507709027, 27740408110, 27972500232, 28203985361, 28434863465, 28665134512,
  28894798472, 29123855313, 29352305004, 29580147514, 29807382812, 30034010868, 30260031652, 30485445133, 30710251281, 30934450066,
  31158041458, 31381025428, 31603401945, 31825170981, 32046332506, 32266886490, 32486832905, 32706171721, 32924902909, 33143026441,
  33360542288, 33577450421, 33793750811, 34009443430, 34224528250, 34439005242, 34652874378, 34866135629, 35078788968, 35290834366,
  35502271796, 35713101229, 35923322638, 36132935995, 36341941272, 36550338441, 36758127475, 36965308347, 37171881029, 37377845494,
  37583201714, 37787949662, 37992089311, 38195620635, 38398543606, 38600858197, 38802564382, 39003662134, 39204151426, 39404032232,
  39603304526, 39801968282, 40000023473, 40197470073, 40394308056, 40590537397, 40786158070, 40981170049, 41175573309, 41369367825,
  41562553572, 41755130524, 41947098657, 42138457946, 42329208367, 42519349895, 42708882506, 42897806176, 43086120881, 43273826597,
  43460923301, 43647410969, 43833289578, 44018559106, 44203219529, 44387270825, 44570712972, 44753545947, 44935769728, 45117384294,
  45298389623, 45478785694, 45658572486, 45837749978, 46016318149, 46194276979, 46371626448, 46548366536, 46724497224, 46900018491,
  47074930319, 47249232689, 47422925583, 47596008982, 47768482867, 47940347222, 48111602028, 48282247268, 48452282926, 48621708984,
  48790525426, 48958732236, 49126329398, 49293316897, 49459694717, 49625462843, 49790621261, 49955169956, 50119108914, 50282438121,
  50445157564, 50607267229, 50768767104, 50929657175, 51089937431, 51249607860, 51408668449, 51567119188, 51724960065, 51882191069,
  52038812190, 52194823418, 52350224743, 52505016155, 52659197644, 52812769202, 52965730820, 53118082489, 53269824201, 53420955948,
  53571477722, 53721389516, 53870691323, 54019383136, 54167464948, 54314936753, 54461798544, 54608050316, 54753692063, 54898723779,
  55043145460, 55186957100, 55330158694, 55472750238, 55614731727, 55756103158, 55896864525, 56037015826, 56176557056, 56315488211,
  56453809288, 56591520284, 56728621196, 56865112020, 57000992753, 57136263392, 57270923935, 57404974378, 57538414718, 57671244953,
  57803465080, 57935075096, 58066074998, 58196464783, 58326244448, 58455413989, 58583973404, 58711922689, 58839261841, 58965990856,
  59092109731, 59217618461, 59342517042, 59466805470, 59590483739, 59713551845, 59836009781, 59957857542, 60079095122, 60199722514,
  60319739710, 60439146703, 60557943485, 60676130046, 60793706377, 60910672468, 61027028307, 61142773883, 61257909184, 61372434196,
  61486348907, 61599653302, 61712347367, 61824431088, 61935904449, 62046767436, 62157020033, 62266662225, 62375693997, 62484115333,
  62591926217, 62699126634, 62805716568, 62911696004, 63017064927, 63121823322, 63225971174, 63329508468, 63432435190, 63534751326,
  63636456863, 63737551787, 63838036086, 63937909747, 64037172758, 64135825108, 64233866786, 64331297782, 64428118086, 64524327688,
  64619926580, 64714914755, 64809292205, 64903058923, 64996214903, 65088760140, 65180694630, 65272018369, 65362731354, 65452833582,
  65542325052, 65631205764, 65719475717, 65807134912, 65894183351, 65980621037, 66066447973, 66151664163, 66236269612, 66320264326,
  66403648312, 66486421578, 66568584131, 66650135982, 66731077140, 66811407616, 66891127422, 66970236571, 67048735077, 67126622954,
  67203900217, 67280566882, 67356622967, 67432068489, 67506903467, 67581127920, 67654741868, 67727745332, 67800138335, 67871920898,
  67943093045, 68013654801, 68083606190, 68152947237, 68221677969, 68289798413, 68357308597, 68424208548, 68490498296, 68556177871,
  68621247302, 68685706621, 68749555859, 68812795049, 68875424223, 68937443414, 68998852656, 69059651983, 69119841430, 69179421032,
  69238390825, 69296750844, 69354501126, 69411641707, 69468172623, 69524093912, 69579405611, 69634107757, 69688200388, 69741683541,
  69794557253, 69846821562, 69898476506, 69949522122, 69999958448, 70049785520, 70099003376, 70147612052, 70195611584, 70243002009,
  70289783362, 70335955679, 70381518994, 70426473341, 70470818754, 70514555265, 70557682906, 70600201709, 70642111704, 70683412921,
  70724105388, 70764189133, 70803664182, 70842530560, 70880788291, 70918437397, 70955477900, 70991909819, 71027733172, 71062947976,
  71097554245, 71131551993, 71164941230, 71197721965, 71229894205, 71261457955, 71292413217, 71322759990, 71352498273, 71381628060,
  71410149343, 71438062111, 71465366350, 71492062043, 71518149170, 71543627707, 71568497627, 71592758899, 71616411488, 71639455355,
  71661890457, 71683716746, 71704934170, 71725542671, 71745542188, 71764932652, 71783713991, 71801886125, 71819448969, 71836402431,
  71852746412, 71868480806, 71883605499, 71898120369, 71912025285, 71925320106, 71938004701, 71950078948, 71961542735, 71972395964,
  71982638545, 71992270395, 72001291440, 72009701615, 72017500861, 72024689128, 72031266374, 72037232563, 72042587667, 72047331666,
  72051464546, 72054986299, 72057896926, 72060196432, 72061884829, 72062962136, 72063428378, 72063283585, 72062527793, 72061161044,
  72059183385, 72056594870, 72053395557, 72049585511, 72045164800, 72040133497, 72034491680, 72028239432, 72021376839, 72013903992,
  72005820985, 71997127917, 71987824890, 71977912010, 71967389386, 71956257132, 71944515363, 71932164198, 71919203761, 71905634176,
  71891455571, 71876668076, 71861271826, 71845266956, 71828653603, 71811431907, 71793602009, 71775164051, 71756118179, 71736464538,
  71716203277, 71695334544, 71673858488, 71651775261, 71629085014, 71605787900, 71581884072, 71557373683, 71532256887, 71506533838,
  71480204690, 71453269596, 71425728710, 71397582185, 71368830173, 71339472827, 71309510297, 71278942734, 71247770287, 71215993103,
  71183611330, 71150625112, 71117034592, 71082839912, 71048041211, 71012638627, 70976632299, 70940022368, 70902808972, 70864992247,
  70826572325, 70787549335, 70747923402, 70707694647, 70666863187, 70625429139, 70583392615, 70540753722, 70497512563, 70453669235,
  70409223830, 70364176436, 70318527135, 70272276003, 70225423111, 70177968524, 70129912300, 70081254493, 70031995148, 69982134305,
  69931671997, 69880608251, 69828943088, 69776676521, 69723808555, 69670339187, 69616268405, 69561596189, 69506322512, 69450447335,
  69393970612, 69336892287, 69279212293, 69220930555, 69162046986, 69102561488, 69042473955, 68981784268, 68920492296, 68858597897,
  68796100916, 68733001186, 68669298526, 68604992742, 68540083626, 68474570956, 68408454496, 68341733994, 68274409183, 68206479779,
  68137945482, 68068805975, 67999060922, 67928709970, 67857752747, 67786188861, 67714017899, 67641239428, 67567852993, 67493858117,
  67419254298, 67344041011, 67268217703, 67191783796, 67114738684, 67037081732, 66958812273, 66879929610, 66800433012, 66720321712,
  66639594907, 66558251753, 66476291366, 66393712817, 66310515130, 66226697279, 66142258184, 66057196706, 65971511644, 65885201727,
  65798265608, 65710701857, 65622508947, 65533685244, 65444228981, 65354141597, 65263424514, 65172079496, 65080108458, 64987512748,
  64894293696, 64800452587, 64705990713, 64610909348, 64515209748, 64418893149, 64321960744, 64224413733, 64126253297, 64027480598,
  63928096781, 63828102944, 63727500140, 63626289458, 63524472022, 63422048829, 63319020828, 63215389061, 63111154523, 63006318218,
  62900881272, 62794844594, 62688209045, 62580975496, 62473144857, 62364717960, 62255695619, 62146078627, 62035867759, 61925063770,
  61813667426, 61701679474, 61589100609, 61475931509, 61362172861, 61247825334, 61132889638, 61017366401, 60901256135, 60784559397,
  60667276722, 60549409176, 60430956795, 60311920084, 60192299530, 60072095598, 59951308732, 59829939355, 59707987869, 59585454654,
  59462340035, 59338644349, 59214367912, 59089511018, 58964073938, 58838056922, 58711460160, 58584283856, 58456528192, 58328193326,
  58199279393, 58069786467, 57939714636, 57809063965, 57677834493, 57546026237, 57413639187, 57280673309, 57147128544, 57013004766,
  56878301865, 56743019706, 56607158125, 56470716933, 56333695914, 56196095340, 56057915884, 55919157149, 55779818796, 55639900369,
  55499401382, 55358321409, 55216659904, 55074416289, 54931590514, 54788181933, 54644189868, 54499613609, 54354452411, 54208705495,
  54062372048, 53915451321, 53767942429, 53619844448, 53471156418, 53321877447, 53172006496, 53021542486, 52870484409, 52718831102,
  52566581701, 52413735069, 52260289910, 52106244884, 51951598602, 51796349629, 51640496602, 51484037986, 51326972194, 51169297585,
  51011012465, 50852115216, 50692604029, 50532477036, 50371732308, 50210368056, 50048382329, 49885772803, 49722537406, 49558673922,
  49394179931, 49229053178, 49063291067, 48896891226, 48729850860, 48562167314, 48393837779, 48224859340, 48055229005, 47884943658,
  47714000050, 47542394840, 47370124568, 47197185649, 47023574380, 46849286889, 46674319303, 46498667445, 46322326977, 46145293387,
  45967561979, 45789127861, 45609985933, 45430130870, 45249557111, 45068258835, 44886230011, 44703464221, 44519954720, 44335694406,
  44150675787, 43964890938, 43778331459, 43590988418, 43402852312, 43213912920, 43024159249, 42833579411, 42642160469, 42449888242,
  42256747024, 42062719228, 41867784855, 41671919837, 41475667018, 41279024658, 41082052596, 40884778078, 40687106683, 40489036608,
  40290561764, 40091684576, 39892403185, 39692715711, 39492620253, 39292110504, 39091188915, 38889853525, 38688102353, 38485933397,
  38283340111, 38080315866, 37876867704, 37673002752, 37468700399, 37263953786, 37058779460, 36853170530, 36647129535, 36440678164,
  36233780642, 36026429825, 35818628205, 35610383209, 35401682632, 35192524044, 34982904977, 34772822953, 34562275452, 34351265029,
  34139789134, 33927840014, 33715415013, 33502516719, 33289142444, 33075300107, 32860976327, 32646152116, 32430835414, 32215023336,
  31998806576, 31782010830, 31564716381, 31346920214, 31128619274, 30909810462, 30690490637, 30470656614, 30250305164, 30029427108,
  29808025031, 29586095561, 29363635277, 29140640709, 28917108333, 28693028383, 28468403429, 28243229785, 28017503722, 27791221427,
  27564372575, 27336959721, 27108978896, 26880426041, 26651297043, 26421587722, 26191293830, 25960411047, 25728928054, 25496847319,
  25264164299, 25030874370, 24796972827, 24562454883, 24327403439, 24091886868, 23855723826, 23618923919, 23381466862, 23143347150,
  22904574563, 22665128006, 22425001680, 22184284695, 21942875852, 21700768963, 21457957745, 21214435753, 20970196424, 20725233073,
  20479555989, 20233141002, 19985980982, 19738068603, 19489414412, 19239992720, 18989795727, 18738834132, 18487080987, 18234585474,
  17981300724, 17727198470, 17472269696, 17216505112, 16959895209, 16702451085, 16444141816, 16184957107, 15924886403, 15663918810,
  15402065624, 15139292815, 14875588511, 14610940506, 14345370525, 14078849400, 13811311728, 13542798038, 13273281837, 13002725988,
  12731156328, 12458512673, 12184830422, 11910035153, 11634148040, 11357140262, 11078990966, 10799684209, 10519195685, 10237499879,
  9954577856, 9670405941, 9384959592, 9098215037, 8810139916, 8520730140, 8229930322, 7937708571, 7644031263, 7348862592,
  7052164286, 6753896479, 6454015524, 6152475893, 5849228135, 5544230677, 5237411515, 4928708693, 4618055003, 4305376719,
  3990592915, 3673614890, 3354343757, 3032673566, 2708472744, 2381599729, 2051891652, 1719157903, 1383174530, 1043667723,
  700302122, 352650099, 0]

private def c171_out : List Nat :=
[0, 290955353, 581314596, 871077715, 1160244694, 1448815519, 1736790175, 2024168647, 2310950920, 2597136979,
  2882726809, 3167720396, 3452117724, 3735918780, 4019123548, 4301732014, 4583744163, 4865159981, 5145979453, 5426202564,
  5705829300, 5984859647, 6263293590, 6541131115, 6818372207, 7095016852, 7371065036, 7646516745, 7921371964, 8195630680,
  8469292878, 8742358544, 9014827664, 9286700224, 9557976210, 9828655608, 10098738405, 10368224586, 10637114138, 10905407047,
  11173103300, 11440202883, 11706705782, 11972611984, 12237921475, 12502634242, 12766750271, 13030269550, 13293192065, 13555517802,
  13817246749, 14078378893, 14338914220, 14598852718, 14858194374, 15116939175, 15375087108, 15632638160, 15889592319, 16145949572,
  16401709907, 16656873311, 16911439771, 17165409276, 17418781813, 17671557370, 17923735935, 18175317496, 18426302041, 18676689557,
  18926480034, 19175673459, 19424269820, 19672269106, 19919671306, 20166476408, 20412684400, 20658295271, 20903309010, 21147725606,
  21391545047, 21634767323, 21877392423, 22119420335, 22360851049, 22601684554, 22841920839, 23081559894, 23320601708, 23559046271,
  23796893572, 24034143601, 24270796348, 24506851803, 24742309955, 24977170794, 25211434311, 25445100495, 25678169337, 25910640827,
  26142514955, 26373791711, 26604471086, 26834553070, 27064037654, 27292924828, 27521214583, 27748906910, 27976001799, 28202499241,
  28428399227, 28653701747, 28878406793, 29102514355, 29326024424, 29548936991, 29771252048, 29992969585, 30214089593, 30434612063,
  30654536987, 30873864355, 31092594159, 31310726389, 31528261037, 31745198093, 31961537549, 32177279395, 32392423622, 32606970222,
  32820919185, 33034270502, 33247024164, 33459180162, 33670738487, 33881699129, 34092062079, 34301827328, 34510994866, 34719564684,
  34927536772, 35134911122, 35341687723, 35547866566, 35753447642, 35958430941, 36162816453, 36366604169, 36569794079, 36772386174,
  36974380443, 37175776878, 37376575468, 37576776204, 37776379076, 37975384074, 38173791188, 38371600409, 38568811727, 38765425133,
  38961440616, 39156858167, 39351677776, 39545899434, 39739523131, 39932548857, 40124976603, 40316806359, 40508038116, 40698671865,
  40888707596, 41078145299, 41266984966, 41455226587, 41642870153, 41829915655, 42016363083, 42202212429, 42387463684, 42572116840,
  42756171887, 42939628817, 43122487621, 43304748291, 43486410819, 43667475197, 43847941416, 44027809468, 44207079346, 44385751042,
  44563824548, 44741299857, 44918176961, 45094455853, 45270136526, 45445218974, 45619703189, 45793589165, 45966876895, 46139566373,
  46311657592, 46483150547, 46654045232, 46824341641, 46994039768, 47163139608, 47331641156, 47499544407, 47666849356, 47833555999,
  47999664331, 48165174347, 48330086044, 48494399417, 48658114463, 48821231178, 48983749559, 49145669603, 49306991306, 49467714666,
  49627839680, 49787366346, 49946294661, 50104624623, 50262356231, 50419489482, 50576024376, 50731960910, 50887299084, 51042038897,
  51196180347, 51349723435, 51502668159, 51655014520, 51806762517, 51957912151, 52108463421, 52258416328, 52407770873, 52556527056,
  52704684878, 52852244339, 52999205441, 53145568185, 53291332573, 53436498606, 53581066285, 53725035612, 53868406589, 54011179218,
  54153353500, 54294929438, 54435907033, 54576286288, 54716067205, 54855249786, 54993834033, 55131819948, 55269207534, 55405996793,
  55542187727, 55677780338, 55812774629, 55947170601, 56080968256, 56214167597, 56346768625, 56478771341, 56610175748, 56740981846,
  56871189637, 57000799122, 57129810302, 57258223177, 57386037748, 57513254015, 57639871977, 57765891634, 57891312985, 58016136029,
  58140360765, 58263987190, 58387015302, 58509445098, 58631276574, 58752509727, 58873144551, 58993181042, 59112619194, 59231459000,
  59349700453, 59467343545, 59584388267, 59700834610, 59816682563, 59931932114, 60046583253, 60160635967, 60274090243, 60386946069,
  60499203431, 60610862315, 60721922707, 60832384593, 60942247958, 61051512788, 61160179067, 61268246781, 61375715915, 61482586454,
  61588858383, 61694531688, 61799606354, 61904082366, 62007959710, 62111238372, 62213918338, 62315999594, 62417482127, 62518365924,
  62618650972, 62718337259, 62817424773, 62915913503, 63013803437, 63111094565, 63207786878, 63303880365, 63399375018, 63494270828,
  63588567788, 63682265890, 63775365128, 63867865495, 63959766987, 64051069598, 64141773324, 64231878162, 64321384109, 64410291164,
  64498599324, 64586308589, 64673418960, 64759930437, 64845843021, 64931156715, 65015871522, 65099987445, 65183504489, 65266422660,
  65348741963, 65430462405, 65511583993, 65592106736, 65672030642, 65751355721, 65830081984, 65908209442, 65985738107, 66062667991,
  66138999108, 66214731471, 66289865096, 66364399998, 66438336193, 66511673698, 66584412530, 66656552707, 66728094248, 66799037173,
  66869381501, 66939127253, 67008274451, 67076823116, 67144773270, 67212124936, 67278878138, 67345032899, 67410589244, 67475547198,
  67539906787, 67603668036, 67666830972, 67729395622, 67791362012, 67852730170, 67913500124, 67973671902, 68033245532, 68092221043,
  68150598464, 68208377823, 68265559150, 68322142474, 68378127823, 68433515227, 68488304716, 68542496318, 68596090062, 68649085978,
  68701484094, 68753284438, 68804487039, 68855091925, 68905099124, 68954508662, 69003320567, 69051534865, 69099151581, 69146170741,
  69192592369, 69238416489, 69283643124, 69328272297, 69372304028, 69415738339, 69458575248, 69500814774, 69542456934, 69583501745,
  69623949221, 69663799375, 69703052220, 69741707766, 69779766023, 69817226997, 69854090695, 69890357120, 69926026274, 69961098158,
  69995572769, 70029450103, 70062730154, 70095412913, 70127498369, 70158986508, 70189877314, 70220170767, 70249866845, 70278965523,
  70307466773, 70335370563, 70362676857, 70389385617, 70415496801, 70441010362, 70465926250, 70490244410, 70513964782, 70537087303,
  70559611904, 70581538512, 70602867047, 70623597425, 70643729554, 70663263338, 70682198674, 70700535451, 70718273552, 70735412852,
  70751953218, 70767894507, 70783236567, 70797979256, 70812122440, 70825665994, 70838609803, 70850953765, 70862697785, 70873841776,
  70884385660, 70894329365, 70903672827, 70912415989, 70920558803, 70928101226, 70935043223, 70941384766, 70947125832, 70952266406,
  70956806479, 70960746048, 70964085116, 70966823691, 70968961788, 70970499427, 70971436633, 70971773437, 70971509876, 70970645991,
  70969181830, 70967117443, 70964452887, 70961188223, 70957323516, 70952858834, 70947794251, 70942129843, 70935865692, 70929001881,
  70921538498, 70913475635, 70904813385, 70895551847, 70885691121, 70875231310, 70864172522, 70852514866, 70840258453, 70827403396,
  70813949814, 70799897825, 70785247549, 70769999109, 70754152628, 70737708231, 70720666046, 70703026201, 70684788825, 70665954049,
  70646522004, 70626492823, 70605866639, 70584643585, 70562823796, 70540407405, 70517394547, 70493785357, 70469579969, 70444778517,
  70419381135, 70393387956, 70366799113, 70339614737, 70311834960, 70283459911, 70254489720, 70224924514, 70194764418, 70164009557,
  70132660054, 70100716029, 70068177601, 70035044887, 70001318004, 69966997073, 69932082210, 69896573530, 69860471144, 69823775159,
  69786485679, 69748602804, 69710126630, 69671057251, 69631394758, 69591139237, 69550290768, 69508849428, 69466815287, 69424188410,
  69380968859, 69337156688, 69292751946, 69247754676, 69202164915, 69155982695, 69109208039, 69061840966, 69013881487, 68965329608,
  68916185328, 68866448639, 68816119524, 68765197958, 68713683909, 68661577335, 68608878187, 68555586406, 68501701924, 68447224663,
  68392154536, 68336491447, 68280235287, 68223385939, 68165943274, 68107907154, 68049277427, 67990053930, 67930236487, 67869824911,
  67808819001, 67747218543, 67685023309, 67622233058, 67558847533, 67494866462, 67430289559, 67365116520, 67299347027, 67232980743,
  67166017314, 67098456368, 67030297514, 66961540342, 66892184421, 66822229300, 66751674506, 66680519544, 66608763896, 66536407018,
  66463448342, 66389887273, 66315723188, 66240955436, 66165583335, 66089606172, 66013023202, 65935833643, 65858036677, 65779631447,
  65700617055, 65620992559, 65540756971, 65459909253, 65378448313, 65296373001, 65213682107, 65130374349, 65046448373, 64961902740,
  64876735918, 64790946266, 64704532013, 64617494554, 64529835266, 64441555507, 64352656978, 64263141529, 64173010446, 64082264998,
  63990906411, 63898935917, 63806354731, 63713164050, 63619365052, 63524958872, 63429946652, 63334329516, 63238108571, 63141284904,
  63043859558, 62945833532, 62847207860, 62747983610, 62648161726, 62547743104, 62446728733, 62345119555, 62242916522, 62140120707,
  62036732967, 61932754113, 61828184966, 61723026384, 61617279151, 61510944030, 61404021767, 61296513087, 61188418699, 61079739320,
  60970475649, 60860628335, 60750198009, 60639185312, 60527590867, 60415415338, 60302659308, 60189323245, 60075407662, 59960913050,
  59845840429, 59730189793, 59613961606, 59497156311, 59379774332, 59261816071, 59143281909, 59024172207, 58904487306, 58784227489,
  58663393054, 58541984277, 58420001413, 58297444694, 58174314332, 58050610479, 57926333301, 57801482942, 57676059524, 57550063145,
  57423493843, 57296351670, 57168636654, 57040348801, 56911488091, 56782054480, 56652047900, 56521468258, 56390315395, 56258589168,
  56126289407, 55993415918, 55859968479, 55725946841, 55591351243, 55456182321, 55320439647, 55184122853, 55047231452, 54909764930,
  54771722832, 54633104583, 54493909577, 54354137732, 54213788376, 54072860804, 53931354278, 53789268028, 53646601249, 53503353101,
  53359522811, 53215109468, 53070112124, 52924529795, 52778361564, 52631606369, 52484263108, 52336330749, 52187808108, 52038694296,
  51888988154, 51738688366, 51587793570, 51436302357, 51284213272, 51131524933, 50978235785, 50824344222, 50669848586, 50514747164,
  50359038320, 50202720228, 50045791004, 49888248703, 49730091518, 49571317483, 49411924261, 49251909764, 49091271764, 48930007827,
  48768115684, 48605592729, 48442436576, 48278644420, 48114213595, 47949141283, 47783424559, 47617060423, 47450045750, 47282377285,
  47114051680, 46945065468, 46775415060, 46605096748, 46434106657, 46262440910, 46090095330, 45917065577, 45743347140, 45568935325,
  45393825241, 45218011794, 45041489663, 44864253293, 44686296872, 44507614378, 44328199404, 44148045218, 43967144734, 43785490477,
  43603074542, 43419888551, 43235923598, 43051170208, 42865618193, 42679256597, 42492073575, 42304056236, 42115190456, 41925460591,
  41734849129, 41543336158, 41350897722, 41158073217, 40964860911, 40771259064, 40577327515, 40383093509, 40188462626, 39993433063,
  39797998731, 39602162056, 39405921178, 39209274216, 39012219271, 38814750034, 38616868957, 38418574080, 38219863420, 38020734976,
  37821182203, 37621198470, 37420790821, 37219966382, 37018704541, 36816998440, 36614864627, 36412296209, 36209295726, 36005884868,
  35802027859, 35597717555, 35392956448, 35187751965, 34982091901, 34775973826, 34569395271, 34362353760, 34154846772, 33946876861,
  33738441479, 33529532872, 33320148384, 33110290603, 32899956840, 32689155016, 32477871748, 32266088050, 32053811860, 31841040295,
  31627864047, 31414108813, 31199854877, 30985099223, 30769838795, 30554070496, 30337791184, 30120997674, 29903686737, 29685849194,
  29467487629, 29248598671, 29029178900, 28809224844, 28588732980, 28367693543, 28146109101, 27923975969, 27701290418, 27478048636,
  27254240296, 27029867954, 26804927642, 26579415299, 26353326813, 26126658004, 25899404625, 25671562355, 25443119874, 25214079651,
  24984437143, 24754187727, 24523326697, 24291849266, 24059838335, 23827362277, 23594239747, 23360480353, 23126063809, 22890984609,
  22655252534, 22418846490, 22181760677, 21944084205, 21705715875, 21466649499, 21226878794, 20986397315, 20745198499, 20503275660,
  20260639089, 20017264614, 19773145106, 19528273240, 19282659562, 19036278383, 18789121903, 18541200820, 18292488187, 18043033187,
  17792788949, 17541727208, 17289838946, 17037114874, 16783545484, 16529141873, 16273873116, 16017728919, 15760698728, 15502771647,
  15243958973, 14984226676, 14723562884, 14461955392, 14199425924, 13935945311, 13671448152, 13405974975, 13139499286, 12871983950,
  12603454803, 12333851660, 12063209921, 11791455164, 11518608563, 11244641298, 10969532514, 10693266270, 10415818258, 10137162965,
  9857281455, 9576150053, 9293744216, 9010040174, 8725005566, 8438636303, 8150876997, 7861695758, 7571058962, 7278930803,
  6985273009, 6690045715, 6393205273, 6094706155, 5794498909, 5492541963, 5188763314, 4883101004, 4575487827, 4265850055,
  3954106764, 3640169251, 3323938631, 3005308952, 2684148643, 2360316141, 2033648576, 1703955340, 1371012479, 1034546185,
  694221097, 349609587, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 972 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 842 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118096920 119012400 1000000 tailC_130_1024 842 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 773990735997 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    773990735997 * 915480 ^ 300 ≤ 3 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 972, (runPrimalTours 972 130 1024 300 (gsInitList180 972)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 972) (b := 130) (epsP := 1024) (s_sub_b := 842) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118096920) (bp := 119012400) (p := 915480) (q := 1000000)
    (D := 1000000000) (A := 773990735997) (B := 3) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 972 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 803) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 972 170 44000 14 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 802) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 972 171 44000 9 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 801) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 972 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 972 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 289481189 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 972 W14_D_FIN W14_EPS_172 (runCone 972 w14OuterCone c171_out) = 289481189 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 289481189 D24 (55814938 * 55814938) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 972 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 972 972 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 972 972 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 972, (gsSchedUQ24_180 972 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 972 w14OuterStages = (runPrimalTours 972 171 W14_EPS_172 9 (runPrimalTours 972 170 W14_EPS_172 14 (runPrimalTours 972 169 W14_EPS_172 3 (runPrimalTours 972 130 W14_EPS_PRE 300 (gsInitList180 972))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 972 w14OuterStages = (runPrimalTours 972 171 44000 9 (runPrimalTours 972 170 44000 14 (runPrimalTours 972 169 44000 3 (runPrimalTours 972 130 1024 300 (gsInitList180 972))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 972, (runPrimalTours 972 169 44000 3 (runPrimalTours 972 130 1024 300 (gsInitList180 972))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 972, (runPrimalTours 972 170 44000 14 (runPrimalTours 972 169 44000 3 (runPrimalTours 972 130 1024 300 (gsInitList180 972)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 972 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 972) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 972) (le_refl 972)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 972) (le_refl 972)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 289481189 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 972 W14_D_FIN W14_EPS_172
            (runCone 972 w14OuterCone (gsSchedUQ24_180 972 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 972 W14_D_FIN W14_EPS_172 (runCone 972 w14OuterCone c171_out) := hmono_n
      _ = 289481189 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((289481189 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((55814938 * 55814938 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
