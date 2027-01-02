import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 943` Hermite Multiplier (`gamma = 42887873 / 10000 = 4288.787300`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 170x18 -> 171x9` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `280641036` (`gamma_exact = 4288.767309 <= 4288.787300`).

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
def W14_GAMMA_NUM : Nat := 42887873
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 170 18 W14_EPS_172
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
[0, 2379386496, 4753721216, 7123004160, 9487235328, 11846414720, 14200542336, 16549618176, 18893642240, 21232614528,
  23566535040, 25895403776, 28219220736, 30537985920, 32851699328, 35160360960, 37463970816, 39762528896, 42056035200, 44344489728,
  46627892480, 48906243456, 51179542656, 53447790080, 55710985728, 57969129600, 60222221696, 62470262016, 64713250560, 66951187328,
  69184072320, 71411905536, 73634686976, 75852416640, 78065094528, 80272720640, 82475294976, 84672817536, 86865288320, 89052707328,
  91235074560, 93412390016, 95584653696, 97751865600, 99914025728, 102071134080, 104223190656, 106370195456, 108512148480, 110649049728,
  112780899200, 114907696896, 117029442816, 119146136960, 121257779328, 123364369920, 125465908736, 127562395776, 129653831040, 131740214528,
  133821546240, 135897826176, 137969054336, 140035230720, 142096355328, 144152428160, 146203449216, 148249418496, 150290336000, 152326201728,
  154357015680, 156382777856, 158403488256, 160419146880, 162429753728, 164435308800, 166435812096, 168431263616, 170421663360, 172407011328,
  174387307520, 176362551936, 178332744576, 180297885440, 182257974528, 184213011840, 186162997376, 188107931136, 190047813120, 191982643328,
  193912421760, 195837148416, 197756823296, 199671446400, 201581017728, 203485537280, 205385005056, 207279421056, 209168785280, 211053097728,
  212932358400, 214806567296, 216675724416, 218539829760, 220398883328, 222252885120, 224101835136, 225945733376, 227784579840, 229618374528,
  231447117440, 233270808576, 235089447936, 236903035520, 238711571328, 240515055360, 242313487616, 244106868096, 245895196800, 247678473728,
  249456698880, 251229872256, 252997993856, 254761063680, 256519081728, 258272048000, 260019962496, 261762825216, 263500636160, 265233395328,
  266961102720, 268683758336, 270401362176, 272113914240, 273821414528, 275523863040, 277221259776, 278913604736, 280600897920, 282283139328,
  283960328960, 285632466816, 287299552896, 288961587200, 290618569728, 292270500480, 293917379456, 295559206656, 297195982080, 298827705728,
  300454377600, 302075997696, 303692566016, 305304082560, 306910547328, 308511960320, 310108321536, 311699630976, 313285888640, 314867094528,
  316443248640, 318014350976, 319580401536, 321141400320, 322697347328, 324248242560, 325794086016, 327334877696, 328870617600, 330401305728,
  331926942080, 333447526656, 334963059456, 336473540480, 337978969728, 339479347200, 340974672896, 342464946816, 343950168960, 345430339328,
  346905457920, 348375524736, 349840539776, 351300503040, 352755414528, 354205274240, 355650082176, 357089838336, 358524542720, 359954195328,
  361378796160, 362798345216, 364212842496, 365622288000, 367026681728, 368426023680, 369820313856, 371209552256, 372593738880, 373972873728,
  375346956800, 376715988096, 378079967616, 379438895360, 380792771328, 382141595520, 383485367936, 384824088576, 386157757440, 387486374528,
  388809939840, 390128453376, 391441915136, 392750325120, 394053683328, 395351989760, 396645244416, 397933447296, 399216598400, 400494697728,
  401767745280, 403035741056, 404298685056, 405556577280, 406809417728, 408057206400, 409299943296, 410537628416, 411770261760, 412997843328,
  414220373120, 415437851136, 416650277376, 417857651840, 419059974528, 420257245440, 421449464576, 422636631936, 423818747520, 424995811328,
  426167823360, 427334783616, 428496692096, 429653548800, 430805353728, 431952106880, 433093808256, 434230457856, 435362055680, 436488601728,
  437610096000, 438726538496, 439837929216, 440944268160, 442045555328, 443141790720, 444232974336, 445319106176, 446400186240, 447476214528,
  448547191040, 449613115776, 450673988736, 451729809920, 452780579328, 453826296960, 454866962816, 455902576896, 456933139200, 457958649728,
  458979108480, 459994515456, 461004870656, 462010174080, 463010425728, 464005625600, 464995773696, 465980870016, 466960914560, 467935907328,
  468905848320, 469870737536, 470830574976, 471785360640, 472735094528, 473679776640, 474619406976, 475553985536, 476483512320, 477407987328,
  478327410560, 479241782016, 480151101696, 481055369600, 481954585728, 482848750080, 483737862656, 484621923456, 485500932480, 486374889728,
  487243795200, 488107648896, 488966450816, 489820200960, 490668899328, 491512545920, 492351140736, 493184683776, 494013175040, 494836614528,
  495655002240, 496468338176, 497276622336, 498079854720, 498878035328, 499671164160, 500459241216, 501242266496, 502020240000, 502793161728,
  503561031680, 504323849856, 505081616256, 505834330880, 506581993728, 507324604800, 508062164096, 508794671616, 509522127360, 510244531328,
  510961883520, 511674183936, 512381432576, 513083629440, 513780774528, 514472867840, 515159909376, 515841899136, 516518837120, 517190723328,
  517857557760, 518519340416, 519176071296, 519827750400, 520474377728, 521115953280, 521752477056, 522383949056, 523010369280, 523631737728,
  524248054400, 524859319296, 525465532416, 526066693760, 526662803328, 527253861120, 527839867136, 528420821376, 528996723840, 529567574528,
  530133373440, 530694120576, 531249815936, 531800459520, 532346051328, 532886591360, 533422079616, 533952516096, 534477900800, 534998233728,
  535513514880, 536023744256, 536528921856, 537029047680, 537524121728, 538014144000, 538499114496, 538979033216, 539453900160, 539923715328,
  540388478720, 540848190336, 541302850176, 541752458240, 542197014528, 542636519040, 543070971776, 543500372736, 543924721920, 544344019328,
  544758264960, 545167458816, 545571600896, 545970691200, 546364729728, 546753716480, 547137651456, 547516534656, 547890366080, 548259145728,
  548622873600, 548981549696, 549335174016, 549683746560, 550027267328, 550365736320, 550699153536, 551027518976, 551350832640, 551669094528,
  551982304640, 552290462976, 552593569536, 552891624320, 553184627328, 553472578560, 553755478016, 554033325696, 554306121600, 554573865728,
  554836558080, 555094198656, 555346787456, 555594324480, 555836809728, 556074243200, 556306624896, 556533954816, 556756232960, 556973459328,
  557185633920, 557392756736, 557594827776, 557791847040, 557983814528, 558170730240, 558352594176, 558529406336, 558701166720, 558867875328,
  559029532160, 559186137216, 559337690496, 559484192000, 559625641728, 559762039680, 559893385856, 560019680256, 560140922880, 560257113728,
  560368252800, 560474340096, 560575375616, 560671359360, 560762291328, 560848171520, 560928999936, 561004776576, 561075501440, 561141174528,
  561201795840, 561257365376, 561307883136, 561353349120, 561393763328, 561429125760, 561459436416, 561484695296, 561504902400, 561520057728,
  561530161280, 561535213056, 561535213056, 561530161280, 561520057728, 561504902400, 561484695296, 561459436416, 561429125760, 561393763328,
  561353349120, 561307883136, 561257365376, 561201795840, 561141174528, 561075501440, 561004776576, 560928999936, 560848171520, 560762291328,
  560671359360, 560575375616, 560474340096, 560368252800, 560257113728, 560140922880, 560019680256, 559893385856, 559762039680, 559625641728,
  559484192000, 559337690496, 559186137216, 559029532160, 558867875328, 558701166720, 558529406336, 558352594176, 558170730240, 557983814528,
  557791847040, 557594827776, 557392756736, 557185633920, 556973459328, 556756232960, 556533954816, 556306624896, 556074243200, 555836809728,
  555594324480, 555346787456, 555094198656, 554836558080, 554573865728, 554306121600, 554033325696, 553755478016, 553472578560, 553184627328,
  552891624320, 552593569536, 552290462976, 551982304640, 551669094528, 551350832640, 551027518976, 550699153536, 550365736320, 550027267328,
  549683746560, 549335174016, 548981549696, 548622873600, 548259145728, 547890366080, 547516534656, 547137651456, 546753716480, 546364729728,
  545970691200, 545571600896, 545167458816, 544758264960, 544344019328, 543924721920, 543500372736, 543070971776, 542636519040, 542197014528,
  541752458240, 541302850176, 540848190336, 540388478720, 539923715328, 539453900160, 538979033216, 538499114496, 538014144000, 537524121728,
  537029047680, 536528921856, 536023744256, 535513514880, 534998233728, 534477900800, 533952516096, 533422079616, 532886591360, 532346051328,
  531800459520, 531249815936, 530694120576, 530133373440, 529567574528, 528996723840, 528420821376, 527839867136, 527253861120, 526662803328,
  526066693760, 525465532416, 524859319296, 524248054400, 523631737728, 523010369280, 522383949056, 521752477056, 521115953280, 520474377728,
  519827750400, 519176071296, 518519340416, 517857557760, 517190723328, 516518837120, 515841899136, 515159909376, 514472867840, 513780774528,
  513083629440, 512381432576, 511674183936, 510961883520, 510244531328, 509522127360, 508794671616, 508062164096, 507324604800, 506581993728,
  505834330880, 505081616256, 504323849856, 503561031680, 502793161728, 502020240000, 501242266496, 500459241216, 499671164160, 498878035328,
  498079854720, 497276622336, 496468338176, 495655002240, 494836614528, 494013175040, 493184683776, 492351140736, 491512545920, 490668899328,
  489820200960, 488966450816, 488107648896, 487243795200, 486374889728, 485500932480, 484621923456, 483737862656, 482848750080, 481954585728,
  481055369600, 480151101696, 479241782016, 478327410560, 477407987328, 476483512320, 475553985536, 474619406976, 473679776640, 472735094528,
  471785360640, 470830574976, 469870737536, 468905848320, 467935907328, 466960914560, 465980870016, 464995773696, 464005625600, 463010425728,
  462010174080, 461004870656, 459994515456, 458979108480, 457958649728, 456933139200, 455902576896, 454866962816, 453826296960, 452780579328,
  451729809920, 450673988736, 449613115776, 448547191040, 447476214528, 446400186240, 445319106176, 444232974336, 443141790720, 442045555328,
  440944268160, 439837929216, 438726538496, 437610096000, 436488601728, 435362055680, 434230457856, 433093808256, 431952106880, 430805353728,
  429653548800, 428496692096, 427334783616, 426167823360, 424995811328, 423818747520, 422636631936, 421449464576, 420257245440, 419059974528,
  417857651840, 416650277376, 415437851136, 414220373120, 412997843328, 411770261760, 410537628416, 409299943296, 408057206400, 406809417728,
  405556577280, 404298685056, 403035741056, 401767745280, 400494697728, 399216598400, 397933447296, 396645244416, 395351989760, 394053683328,
  392750325120, 391441915136, 390128453376, 388809939840, 387486374528, 386157757440, 384824088576, 383485367936, 382141595520, 380792771328,
  379438895360, 378079967616, 376715988096, 375346956800, 373972873728, 372593738880, 371209552256, 369820313856, 368426023680, 367026681728,
  365622288000, 364212842496, 362798345216, 361378796160, 359954195328, 358524542720, 357089838336, 355650082176, 354205274240, 352755414528,
  351300503040, 349840539776, 348375524736, 346905457920, 345430339328, 343950168960, 342464946816, 340974672896, 339479347200, 337978969728,
  336473540480, 334963059456, 333447526656, 331926942080, 330401305728, 328870617600, 327334877696, 325794086016, 324248242560, 322697347328,
  321141400320, 319580401536, 318014350976, 316443248640, 314867094528, 313285888640, 311699630976, 310108321536, 308511960320, 306910547328,
  305304082560, 303692566016, 302075997696, 300454377600, 298827705728, 297195982080, 295559206656, 293917379456, 292270500480, 290618569728,
  288961587200, 287299552896, 285632466816, 283960328960, 282283139328, 280600897920, 278913604736, 277221259776, 275523863040, 273821414528,
  272113914240, 270401362176, 268683758336, 266961102720, 265233395328, 263500636160, 261762825216, 260019962496, 258272048000, 256519081728,
  254761063680, 252997993856, 251229872256, 249456698880, 247678473728, 245895196800, 244106868096, 242313487616, 240515055360, 238711571328,
  236903035520, 235089447936, 233270808576, 231447117440, 229618374528, 227784579840, 225945733376, 224101835136, 222252885120, 220398883328,
  218539829760, 216675724416, 214806567296, 212932358400, 211053097728, 209168785280, 207279421056, 205385005056, 203485537280, 201581017728,
  199671446400, 197756823296, 195837148416, 193912421760, 191982643328, 190047813120, 188107931136, 186162997376, 184213011840, 182257974528,
  180297885440, 178332744576, 176362551936, 174387307520, 172407011328, 170421663360, 168431263616, 166435812096, 164435308800, 162429753728,
  160419146880, 158403488256, 156382777856, 154357015680, 152326201728, 150290336000, 148249418496, 146203449216, 144152428160, 142096355328,
  140035230720, 137969054336, 135897826176, 133821546240, 131740214528, 129653831040, 127562395776, 125465908736, 123364369920, 121257779328,
  119146136960, 117029442816, 114907696896, 112780899200, 110649049728, 108512148480, 106370195456, 104223190656, 102071134080, 99914025728,
  97751865600, 95584653696, 93412390016, 91235074560, 89052707328, 86865288320, 84672817536, 82475294976, 80272720640, 78065094528,
  75852416640, 73634686976, 71411905536, 69184072320, 66951187328, 64713250560, 62470262016, 60222221696, 57969129600, 55710985728,
  53447790080, 51179542656, 48906243456, 46627892480, 44344489728, 42056035200, 39762528896, 37463970816, 35160360960, 32851699328,
  30537985920, 28219220736, 25895403776, 23566535040, 21232614528, 18893642240, 16549618176, 14200542336, 11846414720, 9487235328,
  7123004160, 4753721216, 2379386496, 0]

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

private def sStar130 : List Nat :=
[0, 339491944, 678264383, 1016317317, 1353650746, 1690264669, 2026159087, 2361334000, 2695789408, 3029525311,
  3362541708, 3694838600, 4026415987, 4357273869, 4687412245, 5016831116, 5345530482, 5673510342, 6000770697, 6327311547,
  6653132891, 6978234730, 7302617063, 7626279891, 7949223213, 8271447030, 8592951342, 8913736148, 9233801449, 9553147244,
  9871773534, 10189680318, 10506867597, 10823335370, 11139083638, 11454112400, 11768421656, 12082011407, 12394881653, 12707032393,
  13018463628, 13329175357, 13639167581, 13948440299, 14256993512, 14564827219, 14871941421, 15178336118, 15484011309, 15788966995,
  16093203176, 16396719852, 16699517023, 17001594688, 17302952848, 17603591503, 17903510653, 18202710298, 18501190438, 18798951073,
  19095992203, 19392313829, 19687915950, 19982798566, 20276961677, 20570405284, 20863129386, 21155133983, 21446419076, 21736984664,
  22026830748, 22315957328, 22604364403, 22892051974, 23179020041, 23465268603, 23750797661, 24035607215, 24319697265, 24603067810,
  24885718851, 25167650388, 25448862421, 25729354950, 26009127975, 26288181496, 26566515513, 26844130026, 27121025035, 27397200540,
  27672656541, 27947393037, 28221410029, 28494707517, 28767285501, 29039143981, 29310282957, 29580702428, 29850402395, 30119382858,
  30387643816, 30655185270, 30922007219, 31188109664, 31453492604, 31718156039, 31982099969, 32245324394, 32507829315, 32769614730,
  33030680640, 33291027045, 33550653945, 33809561340, 34067749229, 34325217612, 34581966490, 34837995862, 35093305728, 35347896088,
  35601766942, 35854918290, 36107350132, 36359062467, 36610055296, 36860328618, 37109882434, 37358716743, 37606831545, 37854226840,
  38100902628, 38346858909, 38592095683, 38836612950, 39080410710, 39323488962, 39565847707, 39807486945, 40048406675, 40288606898,
  40528087613, 40766848821, 41004890521, 41242212714, 41478815399, 41714698577, 41949862247, 42184306410, 42418031065, 42651036213,
  42883321854, 43114887988, 43345734614, 43575861733, 43805269346, 44033957452, 44261926051, 44489175144, 44715704730, 44941514810,
  45166605384, 45390976452, 45614628015, 45837560072, 46059772624, 46281265671, 46502039213, 46722093251, 46941427785, 47160042814,
  47377938340, 47595114362, 47811570881, 48027307897, 48242325410, 48456623421, 48670201930, 48883060937, 49095200442, 49306620446,
  49517320948, 49727301950, 49936563451, 50145105451, 50352927951, 50560030951, 50766414451, 50972078451, 51177022952, 51381247953,
  51584753455, 51787539458, 51989605961, 52190952965, 52391580470, 52591488476, 52790676983, 52989145991, 53186895500, 53383925510,
  53580236020, 53775827031, 53970698542, 54164850553, 54358283064, 54550996075, 54742989586, 54934263596, 55124818105, 55314653113,
  55503768619, 55692164623, 55879841125, 56066798124, 56253035620, 56438553612, 56623352100, 56807431083, 56990790561, 57173430534,
  57355351001, 57536551961, 57717033414, 57896795360, 58075837797, 58254160726, 58431764145, 58608648055, 58784812454, 58960257342,
  59134982719, 59308988584, 59482274936, 59654841775, 59826689100, 59997816911, 60168225208, 60337913990, 60506883256, 60675133006,
  60842663240, 61009473957, 61175565157, 61340936839, 61505589004, 61669521651, 61832734779, 61995228389, 62157002480, 62318057053,
  62478392107, 62638007642, 62796903658, 62955080155, 63112537134, 63269274594, 63425292536, 63580590960, 63735169866, 63889029255,
  64042169127, 64194589482, 64346290321, 64497271645, 64647533454, 64797075749, 64945898531, 65094001801, 65241385559, 65388049807,
  65533994545, 65679219774, 65823725496, 65967511711, 66110578421, 66252925627, 66394553330, 66535461532, 66675650234, 66815119437,
  66953869143, 67091899353, 67229210069, 67365801292, 67501673024, 67636825267, 67771258022, 67904971290, 68037965073, 68170239372,
  68301794189, 68432629526, 68562745384, 68692141764, 68820818668, 68948776097, 69076014052, 69202532535, 69328331546, 69453411086,
  69577771156, 69701411757, 69824332889, 69946534552, 70068016747, 70188779474, 70308822733, 70428146523, 70546750844, 70664635695,
  70781801076, 70898246986, 71013973423, 71128980387, 71243267875, 71356835887, 71469684420, 71581813473, 71693223043, 71803913129,
  71913883728, 72023134838, 72131666456, 72239478579, 72346571205, 72452944331, 72558597954, 72663532071, 72767746678, 72871241773,
  72974017353, 73076073414, 73177409953, 73278026966, 73377924451, 73477102404, 73575560822, 73673299701, 73770319039, 73866618832,
  73962199077, 74057059771, 74151200911, 74244622494, 74337324517, 74429306978, 74520569874, 74611113203, 74700936962, 74790041150,
  74878425764, 74966090802, 75053036263, 75139262146, 75224768449, 75309555172, 75393622313, 75476969872, 75559597849, 75641506243,
  75722695055, 75803164285, 75882913934, 75961944002, 76040254491, 76117845402, 76194716737, 76270868498, 76346300687, 76421013307,
  76495006361, 76568279851, 76640833782, 76712668156, 76783782978, 76854178252, 76923853982, 76992810174, 77061046832, 77128563961,
  77195361567, 77261439656, 77326798234, 77391437307, 77455356882, 77518556966, 77581037565, 77642798686, 77703840337, 77764162525,
  77823765258, 77882648543, 77940812388, 77998256802, 78054981792, 78110987366, 78166273532, 78220840299, 78274687674, 78327815666,
  78380224282, 78431913530, 78482883419, 78533133955, 78582665146, 78631476999, 78679569521, 78726942719, 78773596599, 78819531167,
  78864746428, 78909242387, 78953019048, 78996076415, 79038414491, 79080033279, 79120932780, 79161112995, 79200573925, 79239315568,
  79277337922, 79314640983, 79351224748, 79387089211, 79422234364, 79456660199, 79490366705, 79523353871, 79555621683, 79587170126,
  79617999183, 79648108837, 79677499069, 79706169860, 79734121189, 79761353036, 79787865379, 79813658196, 79838731465, 79863085164,
  79886719270, 79909633761, 79931828615, 79953303809, 79974059321, 79994095130, 80013411215, 80032007555, 80049884130, 80067040920,
  80083477908, 80099195075, 80114192404, 80128469880, 80142027487, 80154865211, 80166983040, 80178380961, 80189058964, 80199017039,
  80208255178, 80216773374, 80224571621, 80231649915, 80238008253, 80243646633, 80248565055, 80252763519, 80256242029, 80259000588,
  80261039202, 80262357878, 80262956625, 80262835453, 80261994374, 80260433401, 80258152549, 80255151833, 80251431272, 80246990884,
  80241830690, 80235950712, 80229350973, 80222031497, 80213992311, 80205233441, 80195754916, 80185556765, 80174639019, 80163001710,
  80150644870, 80137568532, 80123772731, 80109257502, 80094022882, 80078068907, 80061395615, 80044003044, 80025891232, 80007060219,
  79987510043, 79967240745, 79946252364, 79924544940, 79902118513, 79878973123, 79855108810, 79830525613, 79805223571, 79779202722,
  79752463104, 79725004754, 79696827709, 79667932003, 79638317671, 79607984745, 79576933258, 79545163239, 79512674716, 79479467716,
  79445542264, 79410898382, 79375536090, 79339455405, 79302656343, 79265138916, 79226903134, 79187949002, 79148276522, 79107885694,
  79066776513, 79024948970, 78982403051, 78939138739, 78895156011, 78850454840, 78805035192, 78758897028, 78712040304, 78664464969,
  78616170965, 78567158227, 78517426682, 78466976251, 78415806846, 78363918369, 78311310715, 78257983767, 78203937399, 78149171474,
  78093685843, 78037480344, 77980554803, 77922909031, 77864542825, 77805455964, 77745648209, 77685119340, 77623869156, 77561897472,
  77499204119, 77435788945, 77371651813, 77306792607, 77241211222, 77174907567, 77107881566, 77040133157, 76971662291, 76902468933,
  76832553061, 76761914665, 76690553746, 76618470319, 76545664409, 76472136051, 76397885292, 76322912189, 76247216809, 76170799227,
  76093659528, 76015797806, 75937214164, 75857908710, 75777881563, 75697132847, 75615662694, 75533471242, 75450558636, 75366925027,
  75282570570, 75197495426, 75111699761, 75025183745, 74937947552, 74849991361, 74761315353, 74671919717, 74581804656, 74490970372,
  74399417071, 74307144958, 74214154239, 74120445120, 74026017807, 73930872506, 73835009426, 73738428775, 73641130759, 73543115581,
  73444383442, 73344934540, 73244769070, 73143887222, 73042289185, 72939975141, 72836945268, 72733199740, 72628738725, 72523562385,
  72417670876, 72311064348, 72203742947, 72095706812, 71986956075, 71877490858, 71767311274, 71656417427, 71544809413, 71432487316,
  71319451211, 71205701161, 71091237217, 70976059419, 70860167795, 70743562359, 70626243112, 70508210042, 70389463124, 70270002314,
  70149827555, 70028938772, 69907335874, 69785018752, 69661987279, 69538241310, 69413780678, 69288605197, 69162714660, 69036108838,
  68908787480, 68780750310, 68651997028, 68522527308, 68392340798, 68261437118, 68129815861, 67997476588, 67864418832, 67730642092,
  67596145834, 67460929489, 67324992451, 67188334076, 67050953678, 66912850531, 66774023863, 66634472858, 66494196650, 66353194322,
  66211464903, 66069007365, 65925820618, 65781903509, 65637254815, 65491873241, 65345757412, 65198905868, 65051317059, 64902989333,
  64753920929, 64604109966, 64453554427, 64302252142, 64150200767, 63997397747, 63843845206, 63689545311, 63534500110, 63378711489,
  63222181382, 63064911684, 62906904974, 62748162470, 62588685999, 62428477350, 62267538275, 62105870489, 61943475669, 61780355456,
  61616511452, 61451945177, 61286658158, 61120651886, 60953927813, 60786487354, 60618331886, 60449462700, 60279881097, 60109588339,
  59938585650, 59766874216, 59594455134, 59421329512, 59247498420, 59072962887, 58897723903, 58721782419, 58545139345, 58367795552,
  58189751816, 58011008927, 57831567634, 57651428644, 57470592623, 57289060195, 57106832617, 56923911661, 56740297693, 56555991148,
  56370992303, 56185301389, 55998918712, 55811844413, 55624078587, 55435622015, 55246474692, 55056636566, 54866107537, 54674887457,
  54482976128, 54290373302, 54097078813, 53903092310, 53708413389, 53513041594, 53316976554, 53120217702, 52922764416, 52724616162,
  52525772201, 52326232180, 52125995388, 51925060901, 51723427733, 51521094835, 51318061093, 51114325487, 50909886766, 50704743611,
  50498894631, 50292338362, 50085073440, 49877098247, 49668411089, 49459010189, 49248893952, 49038060572, 48826507752, 48614233526,
  48401235739, 48187511967, 47973060003, 47757877195, 47541961185, 47325309058, 47107918087, 46889785344, 46670907762, 46451282176,
  46230905260, 46009773516, 45787883327, 45565230924, 45341812377, 45117623605, 44892660308, 44666918190, 44440392561, 44213078523,
  43984970957, 43756064509, 43526353573, 43295832278, 43064494465, 42832333673, 42599343110, 42365515718, 42130843940, 41895319803,
  41658934879, 41421680239, 41183546402, 40944523280, 40704600104, 40463765377, 40222006681, 39979310610, 39735662613, 39491046793,
  39245445665, 38998839786, 38751207313, 38502523336, 38252758157, 38002517330, 37751808777, 37500619119, 37248929371, 36996747476,
  36744070552, 36490989295, 36237329404, 35983171165, 35728511567, 35473347556, 35217676038, 34961493874, 34704797883, 34447584838,
  34189845565, 33931582650, 33672792726, 33413472375, 33153618131, 32893226473, 32632287640, 32370804204, 32108772483, 31846188752,
  31583049203, 31319343514, 31055074244, 30790237429, 30524829013, 30258844888, 29992280879, 29725132743, 29457396163, 29189059825,
  28920126202, 28650590757, 28380448870, 28109695841, 27838326889, 27566424920, 27294058312, 27021045726, 26747396775, 26473091180,
  26198123441, 25922503345, 25646209804, 25369237024, 25091674123, 24813419907, 24534468196, 24254812714, 23974447024, 23693364570,
  23411558674, 23129039634, 22845783288, 22561782514, 22277029996, 21991536288, 21705275711, 21418240475, 21130441287, 20841851210,
  20552519437, 20262399109, 19971461971, 19679699017, 19387100969, 19093658331, 18799382213, 18504241703, 18208226521, 17911326125,
  17613529636, 17314848365, 17015248297, 16714717577, 16413244016, 16110849356, 15807504447, 15503143906, 15197808281, 14891471100,
  14584095247, 14275706583, 13966244947, 13655745763, 13344134635, 13031432765, 12717611361, 12402649600, 12086531573, 11769233006,
  11450728422, 11130998923, 10810020875, 10487769779, 10164221909, 9839344956, 9513134882, 9185536357, 8856517553, 8526044910,
  8194082695, 7860592713, 7525535185, 7188866555, 6850541398, 6510510375, 6168732040, 5825134529, 5479656043, 5132229555,
  4782781542, 4431231315, 4077490448, 3721460381, 3363035552, 3002084867, 2638467362, 2272020933, 1902555996, 1529850029,
  1153631372, 773568246, 389240186, 0]

private def eVec130 : List Nat :=
[0, 4137911, 8271769, 12401530, 16527151, 20648591, 24765806, 28878755, 32987394, 37091681,
  41191574, 45287032, 49378011, 53464470, 57546368, 61623662, 65696311, 69764273, 73827507, 77885971,
  81939624, 85988425, 90032333, 94071307, 98105305, 102134288, 106158214, 110177042, 114190733, 118199246,
  122202540, 126200575, 130193312, 134180709, 138162728, 142139328, 146110469, 150076113, 154036219, 157990747,
  161939660, 165882917, 169820479, 173752307, 177678363, 181598607, 185513002, 189421507, 193324085, 197220697,
  201111306, 204995872, 208874358, 212746725, 216612937, 220472954, 224326740, 228174257, 232015467, 235850334,
  239678819, 243500886, 247316498, 251125617, 254928208, 258724232, 262513655, 266296439, 270072547, 273841945,
  277604595, 281360461, 285109508, 288851700, 292587001, 296315375, 300036787, 303751203, 307458585, 311158900,
  314852112, 318538187, 322217089, 325888785, 329553238, 333210416, 336860283, 340502806, 344137950, 347765682,
  351385967, 354998772, 358604064, 362201807, 365791971, 369374520, 372949422, 376516644, 380076153, 383627916,
  387171900, 390708074, 394236403, 397756857, 401269403, 404774009, 408270643, 411759273, 415239868, 418712395,
  422176823, 425633122, 429081259, 432521204, 435952926, 439376393, 442791576, 446198443, 449596964, 452987109,
  456368848, 459742149, 463106984, 466463323, 469811135, 473150391, 476481062, 479803118, 483116531, 486421270,
  489717307, 493004613, 496283160, 499552918, 502813860, 506065957, 509309180, 512543502, 515768895, 518985330,
  522192781, 525391219, 528580617, 531760948, 534932185, 538094300, 541247267, 544391058, 547525648, 550651009,
  553767116, 556873941, 559971459, 563059644, 566138469, 569207910, 572267940, 575318533, 578359666, 581391311,
  584413445, 587426042, 590429078, 593422527, 596406366, 599380569, 602345112, 605299971, 608245123, 611180543,
  614106207, 617022093, 619928175, 622824432, 625710839, 628587373, 631454013, 634310734, 637157514, 639994330,
  642821161, 645637983, 648444775, 651241514, 654028179, 656804748, 659571199, 662327511, 665073662, 667809631,
  670535398, 673250941, 675956238, 678651271, 681336017, 684010458, 686674571, 689328338, 691971738, 694604752,
  697227359, 699839541, 702441277, 705032548, 707613335, 710183620, 712743382, 715292605, 717831268, 720359353,
  722876842, 725383717, 727879959, 730365552, 732840476, 735304714, 737758249, 740201064, 742633140, 745054462,
  747465011, 749864772, 752253727, 754631860, 756999154, 759355594, 761701162, 764035844, 766359622, 768672482,
  770974408, 773265384, 775545396, 777814427, 780072463, 782319489, 784555490, 786780452, 788994360, 791197200,
  793388957, 795569618, 797739168, 799897594, 802044883, 804181020, 806305992, 808419786, 810522390, 812613789,
  814693972, 816762925, 818820636, 820867093, 822902283, 824926195, 826938816, 828940134, 830930139, 832908817,
  834876159, 836832152, 838776785, 840710048, 842631930, 844542419, 846441506, 848329180, 850205430, 852070247,
  853923620, 855765540, 857595997, 859414981, 861222483, 863018493, 864803002, 866576002, 868337483, 870087437,
  871825854, 873552727, 875268047, 876971807, 878663997, 880344609, 882013637, 883671073, 885316908, 886951136,
  888573750, 890184741, 891784104, 893371831, 894947916, 896512353, 898065134, 899606253, 901135705, 902653484,
  904159582, 905653996, 907136719, 908607746, 910067071, 911514689, 912950595, 914374785, 915787253, 917187996,
  918577007, 919954284, 921319821, 922673615, 924015662, 925345958, 926664499, 927971282, 929266303, 930549559,
  931821047, 933080763, 934328706, 935564872, 936789259, 938001864, 939202685, 940391720, 941568966, 942734422,
  943888086, 945029956, 946160031, 947278309, 948384790, 949479471, 950562353, 951633434, 952692714, 953740191,
  954775866, 955799739, 956811808, 957812075, 958800538, 959777199, 960742058, 961695115, 962636372, 963565827,
  964483484, 965389342, 966283403, 967165668, 968036139, 968894817, 969741704, 970576802, 971400112, 972211637,
  973011380, 973799341, 974575525, 975339934, 976092569, 976833436, 977562535, 978279871, 978985447, 979679266,
  980361332, 981031648, 981690219, 982337048, 982972139, 983595497, 984207126, 984807030, 985395214, 985971683,
  986536442, 987089495, 987630848, 988160505, 988678473, 989184757, 989679362, 990162295, 990633560, 991093165,
  991541114, 991977415, 992402074, 992815098, 993216492, 993606264, 993984421, 994350969, 994705916, 995049268,
  995381035, 995701222, 996009837, 996306889, 996592384, 996866332, 997128740, 997379616, 997618969, 997846807,
  998063138, 998267972, 998461317, 998643183, 998813577, 998972510, 999119990, 999256027, 999380631, 999493811,
  999595577, 999685939, 999764906, 999832489, 999888697, 999933543, 999967034, 999989183, 1000000000, 999999495,
  999987680, 999964565, 999930162, 999884481, 999827534, 999759333, 999679889, 999589213, 999487318, 999374215,
  999249917, 999114435, 998967782, 998809970, 998641011, 998460919, 998269706, 998067385, 997853969, 997629470,
  997393903, 997147280, 996889615, 996620921, 996341213, 996050504, 995748807, 995436138, 995112509, 994777936,
  994432433, 994076014, 993708694, 993330487, 992941410, 992541475, 992130700, 991709098, 991276685, 990833477,
  990379489, 989914737, 989439236, 988953003, 988456054, 987948404, 987430070, 986901068, 986361415, 985811128,
  985250222, 984678715, 984096623, 983503964, 982900755, 982287013, 981662755, 981027998, 980382761, 979727060,
  979060914, 978384340, 977697357, 976999982, 976292233, 975574129, 974845688, 974106928, 973357868, 972598527,
  971828923, 971049075, 970259002, 969458723, 968648257, 967827624, 966996841, 966155930, 965304908, 964443797,
  963572615, 962691382, 961800117, 960898842, 959987575, 959066337, 958135148, 957194028, 956242997, 955282076,
  954311284, 953330644, 952340174, 951339897, 950329832, 949310000, 948280423, 947241120, 946192114, 945133426,
  944065075, 942987085, 941899475, 940802268, 939695484, 938579146, 937453274, 936317891, 935173018, 934018677,
  932854889, 931681677, 930499062, 929307066, 928105712, 926895021, 925675016, 924445719, 923207151, 921959336,
  920702295, 919436052, 918160627, 916876045, 915582327, 914279496, 912967575, 911646587, 910316553, 908977499,
  907629446, 906272419, 904906441, 903531537, 902147729, 900755043, 899353502, 897943132, 896523957, 895096001,
  893659290, 892213848, 890759701, 889296874, 887825393, 886345284, 884856571, 883359280, 881853439, 880339072,
  878816205, 877284866, 875745080, 874196874, 872640274, 871075307, 869501999, 867920378, 866330470, 864732303,
  863125903, 861511297, 859888512, 858257576, 856618517, 854971360, 853316135, 851652868, 849981586, 848302318,
  846615091, 844919933, 843216871, 841505933, 839787148, 838060542, 836326144, 834583982, 832834083, 831076476,
  829311189, 827538249, 825757685, 823969525, 822173797, 820370528, 818559748, 816741484, 814915764, 813082617,
  811242071, 809394153, 807538893, 805676318, 803806456, 801929337, 800044987, 798153434, 796254709, 794348837,
  792435848, 790515770, 788588630, 786654457, 784713280, 782765125, 780810021, 778847997, 776879080, 774903299,
  772920680, 770931253, 768935045, 766932083, 764922397, 762906014, 760882961, 758853267, 756816959, 754774064,
  752724612, 750668628, 748606141, 746537179, 744461769, 742379938, 740291714, 738197124, 736096196, 733988957,
  731875435, 729755655, 727629647, 725497436, 723359050, 721214517, 719063862, 716907113, 714744297, 712575440,
  710400570, 708219713, 706032896, 703840145, 701641487, 699436949, 697226556, 695010336, 692788314, 690560517,
  688326971, 686087703, 683842737, 681592101, 679335821, 677073921, 674806445, 672533437, 670254939, 667970992,
  665681640, 663386923, 661086883, 658781561, 656470997, 654155231, 651834305, 649508256, 647177126, 644840952,
  642499774, 640153631, 637802559, 635446598, 633085785, 630720157, 628349751, 625974605, 623594753, 621210234,
  618821082, 616427333, 614029023, 611626186, 609218858, 606807073, 604390865, 601970269, 599545317, 597116044,
  594682483, 592244667, 589802629, 587356400, 584906014, 582451502, 579992896, 577530227, 575063527, 572592827,
  570118157, 567639548, 565157031, 562670635, 560180390, 557686327, 555188473, 552686859, 550181513, 547672464,
  545159740, 542643371, 540123383, 537599804, 535072663, 532541987, 530007803, 527470137, 524929017, 522384469,
  519836520, 517285195, 514730521, 512172524, 509611228, 507046660, 504478845, 501907807, 499333571, 496756163,
  494175605, 491591923, 489005141, 486415282, 483822371, 481226430, 478627482, 476025552, 473420662, 470812835,
  468202092, 465588458, 462971954, 460352601, 457730423, 455105440, 452477675, 449847148, 447213881, 444577896,
  441939212, 439297851, 436653833, 434007179, 431357909, 428706043, 426051601, 423394602, 420735068, 418073017,
  415408468, 412741440, 410071954, 407400027, 404725678, 402048926, 399369790, 396688288, 394004438, 391318258,
  388629766, 385938980, 383245917, 380550595, 377853032, 375153244, 372451249, 369747063, 367040705, 364332189,
  361621533, 358908754, 356193867, 353476889, 350757837, 348038784, 345319731, 342600678, 339881625, 337162572,
  334443519, 331724466, 329005413, 326286360, 323567307, 320848254, 318129201, 315410148, 312691095, 309972042,
  307252989, 304533936, 301814883, 299095830, 296376777, 293657724, 290938671, 288219618, 285500565, 282781512,
  280062459, 277343406, 274624353, 271905300, 269186247, 266467194, 263748141, 261029088, 258310035, 255590982,
  252871929, 250152876, 247433823, 244714770, 241995717, 239276664, 236557611, 233838558, 231119505, 228400452,
  225681399, 222962346, 220243293, 217524240, 214805187, 212086134, 209367081, 206648028, 203928975, 201209922,
  198490869, 195771816, 193052763, 190333710, 187614657, 184895604, 182176551, 179457498, 176738445, 174019392,
  171300339, 168581286, 165862233, 163143180, 160424127, 157705074, 154986021, 152266968, 149547915, 146828862,
  144109809, 141390756, 138671703, 135952650, 133233597, 130514544, 127795491, 125076438, 122357385, 119638332,
  116919279, 114200226, 111481173, 108762120, 106043067, 103324014, 100604961, 97885908, 95166855, 92447802,
  89728749, 87009696, 84290643, 81571590, 78852537, 76133484, 73414431, 70695378, 67976325, 65257272,
  62538219, 59819166, 57100113, 54381060, 51662007, 48942954, 46223901, 43504848, 40785795, 38066742,
  35347689, 32628636, 29909583, 27190530, 24471477, 21752424, 19033371, 16314318, 13595265, 10876212,
  8157159, 5438106, 2719053, 0]

private def u130 : List Nat :=
[0, 339491945, 678264384, 1016317318, 1353650747, 1690264670, 2026159089, 2361334002, 2695789410, 3029525313,
  3362541710, 3694838603, 4026415990, 4357273872, 4687412248, 5016831119, 5345530486, 5673510346, 6000770701, 6327311551,
  6653132895, 6978234735, 7302617068, 7626279896, 7949223218, 8271447035, 8592951348, 8913736154, 9233801455, 9553147250,
  9871773540, 10189680325, 10506867604, 10823335377, 11139083645, 11454112407, 11768421664, 12082011415, 12394881661, 12707032401,
  13018463636, 13329175365, 13639167590, 13948440308, 14256993521, 14564827228, 14871941430, 15178336128, 15484011319, 15788967005,
  16093203186, 16396719862, 16699517034, 17001594699, 17302952859, 17603591514, 17903510664, 18202710309, 18501190450, 18798951085,
  19095992215, 19392313841, 19687915962, 19982798579, 20276961690, 20570405297, 20863129399, 21155133996, 21446419089, 21736984678,
  22026830762, 22315957342, 22604364417, 22892051988, 23179020056, 23465268618, 23750797676, 24035607230, 24319697280, 24603067825,
  24885718867, 25167650404, 25448862437, 25729354966, 26009127991, 26288181512, 26566515530, 26844130043, 27121025052, 27397200557,
  27672656558, 27947393055, 28221410047, 28494707535, 28767285519, 29039143999, 29310282975, 29580702447, 29850402414, 30119382877,
  30387643835, 30655185289, 30922007238, 31188109684, 31453492624, 31718156059, 31982099989, 32245324414, 32507829335, 32769614751,
  33030680661, 33291027066, 33550653966, 33809561361, 34067749250, 34325217634, 34581966512, 34837995884, 35093305750, 35347896110,
  35601766964, 35854918313, 36107350155, 36359062490, 36610055319, 36860328641, 37109882457, 37358716767, 37606831569, 37854226864,
  38100902652, 38346858933, 38592095707, 38836612974, 39080410735, 39323488987, 39565847732, 39807486970, 40048406700, 40288606923,
  40528087639, 40766848847, 41004890547, 41242212740, 41478815425, 41714698603, 41949862273, 42184306437, 42418031092, 42651036240,
  42883321881, 43114888015, 43345734641, 43575861761, 43805269374, 44033957480, 44261926079, 44489175172, 44715704758, 44941514838,
  45166605413, 45390976481, 45614628044, 45837560101, 46059772653, 46281265700, 46502039242, 46722093281, 46941427815, 47160042844,
  47377938370, 47595114392, 47811570911, 48027307927, 48242325441, 48456623452, 48670201961, 48883060968, 49095200473, 49306620477,
  49517320979, 49727301981, 49936563483, 50145105483, 50352927983, 50560030983, 50766414483, 50972078483, 51177022984, 51381247986,
  51584753488, 51787539491, 51989605994, 52190952998, 52391580503, 52591488509, 52790677016, 52989146025, 53186895534, 53383925544,
  53580236054, 53775827065, 53970698576, 54164850587, 54358283098, 54550996110, 54742989621, 54934263631, 55124818140, 55314653148,
  55503768654, 55692164658, 55879841160, 56066798160, 56253035656, 56438553648, 56623352136, 56807431119, 56990790597, 57173430570,
  57355351037, 57536551997, 57717033451, 57896795397, 58075837834, 58254160763, 58431764182, 58608648092, 58784812491, 58960257379,
  59134982757, 59308988622, 59482274974, 59654841813, 59826689138, 59997816949, 60168225246, 60337914028, 60506883294, 60675133044,
  60842663279, 61009473996, 61175565196, 61340936878, 61505589043, 61669521690, 61832734818, 61995228428, 62157002519, 62318057093,
  62478392147, 62638007682, 62796903698, 62955080195, 63112537174, 63269274634, 63425292576, 63580591000, 63735169906, 63889029295,
  64042169168, 64194589523, 64346290362, 64497271686, 64647533495, 64797075790, 64945898572, 65094001842, 65241385600, 65388049848,
  65533994586, 65679219816, 65823725538, 65967511753, 66110578463, 66252925669, 66394553372, 66535461574, 66675650276, 66815119479,
  66953869185, 67091899395, 67229210112, 67365801335, 67501673067, 67636825310, 67771258065, 67904971333, 68037965116, 68170239415,
  68301794232, 68432629569, 68562745427, 68692141807, 68820818711, 68948776141, 69076014096, 69202532579, 69328331590, 69453411130,
  69577771200, 69701411801, 69824332933, 69946534596, 70068016791, 70188779518, 70308822777, 70428146567, 70546750888, 70664635740,
  70781801121, 70898247031, 71013973468, 71128980432, 71243267920, 71356835932, 71469684465, 71581813518, 71693223088, 71803913174,
  71913883773, 72023134883, 72131666501, 72239478624, 72346571250, 72452944377, 72558598000, 72663532117, 72767746724, 72871241819,
  72974017399, 73076073460, 73177409999, 73278027012, 73377924497, 73477102450, 73575560868, 73673299747, 73770319085, 73866618878,
  73962199123, 74057059817, 74151200957, 74244622540, 74337324564, 74429307025, 74520569921, 74611113250, 74700937009, 74790041197,
  74878425811, 74966090849, 75053036310, 75139262193, 75224768496, 75309555219, 75393622360, 75476969919, 75559597896, 75641506290,
  75722695102, 75803164332, 75882913981, 75961944049, 76040254538, 76117845449, 76194716784, 76270868545, 76346300734, 76421013355,
  76495006409, 76568279899, 76640833830, 76712668204, 76783783026, 76854178300, 76923854030, 76992810222, 77061046880, 77128564009,
  77195361615, 77261439704, 77326798282, 77391437355, 77455356930, 77518557014, 77581037613, 77642798734, 77703840385, 77764162573,
  77823765306, 77882648591, 77940812436, 77998256850, 78054981840, 78110987414, 78166273580, 78220840347, 78274687722, 78327815714,
  78380224330, 78431913578, 78482883467, 78533134003, 78582665194, 78631477047, 78679569569, 78726942767, 78773596647, 78819531215,
  78864746476, 78909242435, 78953019096, 78996076463, 79038414539, 79080033327, 79120932828, 79161113043, 79200573973, 79239315616,
  79277337970, 79314641031, 79351224796, 79387089259, 79422234412, 79456660247, 79490366753, 79523353919, 79555621731, 79587170174,
  79617999231, 79648108885, 79677499117, 79706169908, 79734121237, 79761353084, 79787865427, 79813658244, 79838731513, 79863085212,
  79886719318, 79909633809, 79931828663, 79953303857, 79974059369, 79994095178, 80013411263, 80032007603, 80049884178, 80067040968,
  80083477956, 80099195123, 80114192452, 80128469928, 80142027535, 80154865259, 80166983088, 80178381009, 80189059012, 80199017087,
  80208255226, 80216773422, 80224571669, 80231649963, 80238008301, 80243646681, 80248565103, 80252763567, 80256242077, 80259000636,
  80261039250, 80262357926, 80262956673, 80262835501, 80261994422, 80260433449, 80258152597, 80255151881, 80251431320, 80246990932,
  80241830738, 80235950760, 80229351021, 80222031545, 80213992359, 80205233489, 80195754964, 80185556813, 80174639067, 80163001758,
  80150644917, 80137568579, 80123772778, 80109257549, 80094022929, 80078068954, 80061395662, 80044003091, 80025891279, 80007060266,
  79987510090, 79967240792, 79946252411, 79924544987, 79902118560, 79878973170, 79855108857, 79830525660, 79805223618, 79779202769,
  79752463151, 79725004801, 79696827756, 79667932050, 79638317718, 79607984792, 79576933304, 79545163285, 79512674762, 79479467762,
  79445542310, 79410898428, 79375536136, 79339455451, 79302656389, 79265138962, 79226903180, 79187949048, 79148276568, 79107885740,
  79066776559, 79024949016, 78982403097, 78939138785, 78895156057, 78850454886, 78805035237, 78758897073, 78712040349, 78664465014,
  78616171010, 78567158272, 78517426727, 78466976296, 78415806891, 78363918414, 78311310760, 78257983812, 78203937444, 78149171519,
  78093685888, 78037480389, 77980554848, 77922909076, 77864542869, 77805456008, 77745648253, 77685119384, 77623869200, 77561897516,
  77499204163, 77435788989, 77371651857, 77306792651, 77241211266, 77174907611, 77107881610, 77040133201, 76971662335, 76902468976,
  76832553104, 76761914708, 76690553789, 76618470362, 76545664452, 76472136094, 76397885335, 76322912232, 76247216852, 76170799270,
  76093659571, 76015797849, 75937214207, 75857908752, 75777881605, 75697132889, 75615662736, 75533471284, 75450558678, 75366925069,
  75282570612, 75197495468, 75111699803, 75025183787, 74937947594, 74849991403, 74761315394, 74671919758, 74581804697, 74490970413,
  74399417112, 74307144999, 74214154280, 74120445161, 74026017848, 73930872547, 73835009467, 73738428816, 73641130799, 73543115621,
  73444383482, 73344934580, 73244769110, 73143887262, 73042289225, 72939975181, 72836945308, 72733199780, 72628738765, 72523562425,
  72417670915, 72311064387, 72203742986, 72095706851, 71986956114, 71877490897, 71767311313, 71656417466, 71544809452, 71432487355,
  71319451250, 71205701199, 71091237255, 70976059457, 70860167833, 70743562397, 70626243150, 70508210080, 70389463162, 70270002352,
  70149827593, 70028938810, 69907335911, 69785018789, 69661987316, 69538241347, 69413780715, 69288605234, 69162714697, 69036108875,
  68908787517, 68780750347, 68651997064, 68522527344, 68392340834, 68261437154, 68129815897, 67997476624, 67864418868, 67730642128,
  67596145870, 67460929525, 67324992486, 67188334111, 67050953713, 66912850566, 66774023898, 66634472893, 66494196685, 66353194357,
  66211464938, 66069007399, 65925820652, 65781903543, 65637254849, 65491873275, 65345757446, 65198905902, 65051317093, 64902989367,
  64753920963, 64604109999, 64453554460, 64302252175, 64150200800, 63997397780, 63843845239, 63689545344, 63534500143, 63378711522,
  63222181414, 63064911716, 62906905006, 62748162502, 62588686031, 62428477382, 62267538307, 62105870521, 61943475701, 61780355487,
  61616511483, 61451945208, 61286658189, 61120651917, 60953927844, 60786487385, 60618331917, 60449462731, 60279881127, 60109588369,
  59938585680, 59766874246, 59594455164, 59421329542, 59247498450, 59072962917, 58897723933, 58721782448, 58545139374, 58367795581,
  58189751845, 58011008956, 57831567663, 57651428673, 57470592652, 57289060223, 57106832645, 56923911689, 56740297721, 56555991176,
  56370992331, 56185301417, 55998918740, 55811844441, 55624078614, 55435622042, 55246474719, 55056636593, 54866107564, 54674887484,
  54482976155, 54290373329, 54097078839, 53903092336, 53708413415, 53513041620, 53316976580, 53120217728, 52922764442, 52724616188,
  52525772226, 52326232205, 52125995413, 51925060926, 51723427758, 51521094860, 51318061118, 51114325512, 50909886790, 50704743635,
  50498894655, 50292338386, 50085073464, 49877098271, 49668411113, 49459010213, 49248893975, 49038060595, 48826507775, 48614233549,
  48401235762, 48187511990, 47973060026, 47757877218, 47541961207, 47325309080, 47107918109, 46889785366, 46670907784, 46451282198,
  46230905282, 46009773538, 45787883348, 45565230945, 45341812398, 45117623626, 44892660329, 44666918211, 44440392582, 44213078544,
  43984970977, 43756064529, 43526353593, 43295832298, 43064494485, 42832333693, 42599343130, 42365515738, 42130843959, 41895319822,
  41658934898, 41421680258, 41183546421, 40944523299, 40704600123, 40463765396, 40222006699, 39979310628, 39735662631, 39491046811,
  39245445683, 38998839804, 38751207331, 38502523353, 38252758174, 38002517347, 37751808794, 37500619136, 37248929388, 36996747493,
  36744070569, 36490989311, 36237329420, 35983171181, 35728511583, 35473347572, 35217676054, 34961493890, 34704797899, 34447584853,
  34189845580, 33931582665, 33672792741, 33413472390, 33153618146, 32893226488, 32632287654, 32370804218, 32108772497, 31846188766,
  31583049217, 31319343528, 31055074258, 30790237443, 30524829026, 30258844901, 29992280892, 29725132756, 29457396176, 29189059838,
  28920126215, 28650590770, 28380448882, 28109695853, 27838326901, 27566424932, 27294058324, 27021045738, 26747396787, 26473091191,
  26198123452, 25922503356, 25646209815, 25369237035, 25091674134, 24813419918, 24534468207, 24254812724, 23974447034, 23693364580,
  23411558684, 23129039644, 22845783298, 22561782524, 22277030006, 21991536297, 21705275720, 21418240484, 21130441296, 20841851219,
  20552519446, 20262399118, 19971461979, 19679699025, 19387100977, 19093658339, 18799382221, 18504241711, 18208226529, 17911326133,
  17613529643, 17314848372, 17015248304, 16714717584, 16413244023, 16110849363, 15807504454, 15503143913, 15197808287, 14891471106,
  14584095253, 14275706589, 13966244953, 13655745769, 13344134641, 13031432770, 12717611366, 12402649605, 12086531578, 11769233011,
  11450728427, 11130998928, 10810020880, 10487769783, 10164221913, 9839344960, 9513134886, 9185536361, 8856517557, 8526044914,
  8194082699, 7860592716, 7525535188, 7188866558, 6850541401, 6510510378, 6168732043, 5825134532, 5479656045, 5132229557,
  4782781544, 4431231317, 4077490450, 3721460383, 3363035554, 3002084869, 2638467363, 2272020934, 1902555997, 1529850030,
  1153631373, 773568247, 389240187, 0]

private def c170_m0 : List Nat :=
[0, 288664576, 576723841, 864177728, 1151026172, 1437269106, 1722906465, 2007938182, 2292364193, 2576184432,
  2859398834, 3142007333, 3424009865, 3705406366, 3986196771, 4266381016, 4545959037, 4824930770, 5103296152, 5381055119,
  5658207608, 5934753556, 6210692901, 6486025580, 6760751530, 7034870689, 7308382995, 7581288387, 7853586803, 8125278181,
  8396362461, 8666839581, 8936709481, 9205972101, 9474627380, 9742675258, 10010115676, 10276948573, 10543173891, 10808791570,
  11073801551, 11338203776, 11601998186, 11865184723, 12127763329, 12389733946, 12651096517, 12911850984, 13171997290, 13431535379,
  13690465193, 13948786676, 14206499773, 14463604427, 14720100582, 14975988183, 15231267175, 15485937503, 15739999112, 15993451947,
  16246295954, 16498531080, 16750157270, 17001174471, 17251582629, 17501381691, 17750571605, 17999152318, 18247123777, 18494485930,
  18741238726, 18987382112, 19232916037, 19477840450, 19722155300, 19965860537, 20208956109, 20451441967, 20693318060, 20934584338,
  21175240752, 21415287252, 21654723790, 21893550316, 22131766781, 22369373137, 22606369336, 22842755329, 23078531069, 23313696508,
  23548251598, 23782196292, 24015530543, 24248254304, 24480367528, 24711870169, 24942762180, 25173043515, 25402714128, 25631773974,
  25860223006, 26088061179, 26315288448, 26541904767, 26767910091, 26993304375, 27218087575, 27442259646, 27665820543, 27888770222,
  28111108639, 28332835749, 28553951509, 28774455875, 28994348803, 29213630249, 29432300171, 29650358525, 29867805267, 30084640355,
  30300863746, 30516475398, 30731475268, 30945863313, 31159639491, 31372803760, 31585356079, 31797296405, 32008624697, 32219340914,
  32429445014, 32638936956, 32847816700, 33056084204, 33263739428, 33470782332, 33677212876, 33883031019, 34088236722, 34292829946,
  34496810651, 34700178797, 34902934346, 35105077259, 35306607498, 35507525025, 35707829801, 35907521788, 36106600949, 36305067247,
  36502920645, 36700161105, 36896788592, 37092803068, 37288204498, 37482992846, 37677168077, 37870730155, 38063679045, 38256014713,
  38447737124, 38638846244, 38829342040, 39019224478, 39208493524, 39397149146, 39585191311, 39772619987, 39959435142, 40145636744,
  40331224762, 40516199165, 40700559923, 40884307005, 41067440381, 41249960021, 41431865896, 41613157978, 41793836237, 41973900646,
  42153351176, 42332187800, 42510410491, 42688019222, 42865013966, 43041394698, 43217161391, 43392314020, 43566852561, 43740776988,
  43914087278, 44086783406, 44258865349, 44430333084, 44601186588, 44771425839, 44941050814, 45110061492, 45278457852, 45446239873,
  45613407534, 45779960815, 45945899697, 46111224160, 46275934184, 46440029752, 46603510844, 46766377443, 46928629531, 47090267091,
  47251290106, 47411698560, 47571492436, 47730671718, 47889236391, 48047186439, 48204521848, 48361242603, 48517348690, 48672840094,
  48827716802, 48981978801, 49135626077, 49288658618, 49441076411, 49592879444, 49744067705, 49894641182, 50044599863, 50193943737,
  50342672793, 50490787020, 50638286408, 50785170946, 50931440623, 51077095429, 51222135355, 51366560390, 51510370524, 51653565748,
  51796146052, 51938111427, 52079461863, 52220197351, 52360317881, 52499823444, 52638714031, 52776989632, 52914650237, 53051695837,
  53188126422, 53323941983, 53459142509, 53593727991, 53727698418, 53861053779, 53993794064, 54125919262, 54257429361, 54388324350,
  54518604216, 54648268947, 54777318530, 54905752952, 55033572198, 55160776254, 55287365105, 55413338735, 55538697128, 55663440266,
  55787568132, 55911080708, 56033977976, 56156259917, 56277926512, 56398977742, 56519413588, 56639234030, 56758439049, 56877028626,
  56995002741, 57112361374, 57229104506, 57345232119, 57460744193, 57575640709, 57689921649, 57803586995, 57916636729, 58029070833,
  58140889291, 58252092085, 58362679200, 58472650619, 58582006328, 58690746311, 58798870555, 58906379046, 59013271771, 59119548718,
  59225209875, 59330255231, 59434684776, 59538498501, 59641696397, 59744278456, 59846244670, 59947595034, 60048329541, 60148448187,
  60247950968, 60346837881, 60445108923, 60542764094, 60639803392, 60736226818, 60832034374, 60927226061, 61021801883, 61115761843,
  61209105947, 61301834200, 61393946610, 61485443183, 61576323929, 61666588857, 61756237978, 61845271303, 61933688844, 62021490615,
  62108676630, 62195246903, 62281201451, 62366540291, 62451263441, 62535370920, 62618862747, 62701738942, 62783999527, 62865644524,
  62946673956, 63027087847, 63106886222, 63186069106, 63264636526, 63342588508, 63419925081, 63496646273, 63572752113, 63648242631,
  63723117859, 63797377827, 63871022568, 63944052115, 64016466501, 64088265761, 64159449929, 64230019041, 64299973132, 64369312239,
  64438036399, 64506145649, 64573640027, 64640519571, 64706784319, 64772434311, 64837469585, 64901890181, 64965696139, 65028887498,
  65091464298, 65153426579, 65214774382, 65275507746, 65335626712, 65395131319, 65454021608, 65512297618, 65569959389, 65627006960,
  65683440371, 65739259660, 65794464865, 65849056024, 65903033174, 65956396353, 66009145596, 66061280939, 66112802417, 66163710063,
  66214003911, 66263683992, 66312750338, 66361202979, 66409041944, 66456267261, 66502878956, 66548877054, 66594261579, 66639032553,
  66683189997, 66726733929, 66769664366, 66811981324, 66853684816, 66894774853, 66935251444, 66975114596, 67014364314, 67053000599,
  67091023451, 67128432866, 67165228839, 67201411360, 67236980417, 67271935994, 67306278073, 67340006631, 67373121643, 67405623078,
  67437510903, 67468785079, 67499445564, 67529492311, 67558925268, 67587744378, 67615949579, 67643540803, 67670517976, 67696881018,
  67722629843, 67747764357, 67772284461, 67796190045, 67819480994, 67842157182, 67864218474, 67885664745, 67906495878, 67926711769,
  67946312325, 67965297462, 67983667104, 68001421183, 68018559640, 68035082423, 68050989490, 68066280804, 68080956337, 68095016068,
  68108459983, 68121288075, 68133500345, 68145096799, 68156077451, 68166442320, 68176191432, 68185324820, 68193842521, 68201744580,
  68209031045, 68215701972, 68221757423, 68227197465, 68232022169, 68236231612, 68239825876, 68242805046, 68245169214, 68246918474,
  68248052925, 68248572670, 68248477817, 68247768476, 68246444762, 68244506793, 68241954690, 68238788579, 68235008588, 68230614848,
  68225607493, 68219986660, 68213752488, 68206905121, 68199444703, 68191371381, 68182685303, 68173386620, 68163475484, 68152952049,
  68141816471, 68130068907, 68117709515, 68104738455, 68091155887, 68076961972, 68062156873, 68046740752, 68030713772, 68014076097,
  67996827890, 67978969315, 67960500536, 67941421716, 67921733018, 67901434604, 67880526637, 67859009277, 67836882685, 67814147020,
  67790802440, 67766849102, 67742287160, 67717116768, 67691338078, 67664951240, 67637956401, 67610353710, 67582143319, 67553325377,
  67523900029, 67493867418, 67463227683, 67431980960, 67400127380, 67367667071, 67334600160, 67300926770, 67266647018, 67231761017,
  67196268875, 67160170695, 67123466574, 67086156605, 67048240876, 67009719467, 66970592454, 66930859907, 66890521888, 66849578455,
  66808029657, 66765875538, 66723116137, 66679751484, 66635781603, 66591206510, 66546026212, 66500240709, 66453849991, 66406854041,
  66359252832, 66311046328, 66262234483, 66212817242, 66162794540, 66112166300, 66060932437, 66009092853, 65956647442, 65903596083,
  65849938644, 65795674981, 65740804937, 65685328343, 65629245015, 65572554757, 65515257357, 65457352589, 65398840212, 65339719970,
  65279991590, 65219654782, 65158709240, 65097154639, 65034990637, 64972216871, 64908832961, 64844838504, 64780233079, 64715016241,
  64649187523, 64582746435, 64515692461, 64448025060, 64379743664, 64310847678, 64241336477, 64171209405, 64100465776, 64029104869,
  63957125928, 63884528160, 63811310732, 63737472771, 63663013358, 63587931527, 63512226264, 63435896498, 63358941102, 63281358884,
  63203148584, 63124308866, 63044838310, 62964735400, 62883998511, 62802625888, 62720618989, 62637979253, 62554708464, 62470808554,
  62386280890, 62301126819, 62215347645, 62128944678, 62041919210, 61954272514, 61866005845, 61777120412, 61687617432, 61597498104,
  61506763608, 61415415105, 61323453711, 61230880496, 61137696565, 61043903059, 60949500990, 60854491325, 60758875123, 60662653394,
  60565827159, 60468397560, 60370365522, 60271731922, 60172497647, 60072663622, 59972230695, 59871199695, 59769571432, 59667346695,
  59564526255, 59461110893, 59357101371, 59252498400, 59147302671, 59041514887, 58935135731, 58828165929, 58720606122, 58612456838,
  58503718647, 58394392099, 58284478275, 58173977224, 58062889466, 57951215501, 57838955808, 57726110845, 57612681049, 57498666836,
  57384068599, 57268886677, 57153121420, 57036773157, 56919842196, 56802328821, 56684233294, 56565555819, 56446296613, 56326455871,
  56206033764, 56085030440, 55963445984, 55841280498, 55718534059, 55595206719, 55471298506, 55346809423, 55221739448, 55096088535,
  54969856570, 54843043455, 54715649065, 54587673250, 54459115832, 54329976607, 54200255858, 54069954271, 53939071459, 53807607095,
  53675560734, 53542931902, 53409720185, 53275925047, 53141545921, 53006582768, 52871034953, 52734901810, 52598182638, 52460876704,
  52322983240, 52184501443, 52045430575, 51905769761, 51765518088, 51624674607, 51483238435, 51341208543, 51198583864, 51055363399,
  50911545996, 50767130800, 50622116684, 50476502363, 50330286505, 50183467733, 50036044620, 49888015815, 49739379791, 49590134970,
  49440279722, 49289812361, 49138731279, 48987034677, 48834720696, 48681787416, 48528233057, 48374055677, 48219252962, 48063822848,
  47907763129, 47751071394, 47593745396, 47435782548, 47277180488, 47117936428, 46958047722, 46797511570, 46636325066, 46474485226,
  46311988943, 46148832976, 45985013992, 45820528539, 45655373041, 45489543803, 45323036962, 45155848652, 44987974705, 44819410790,
  44650152404, 44480194859, 44309533269, 44138162544, 43966077366, 43793272181, 43619741177, 43445478330, 43270477230, 43094731139,
  42918232964, 42740975219, 42562949987, 42384148875, 42204562959, 42024182742, 41842998012, 41660997781, 41478170170, 41294502248,
  41109979843, 40924587254, 40738306902, 40551118795, 40362998872, 40174491148, 39985593883, 39796366916, 39606837492, 39416911191,
  39226586210, 39035856460, 38844724367, 38653188071, 38461245691, 38268895328, 38076130673, 37882954178, 37689363883, 37495357805,
  37300933943, 37106085752, 36910806601, 36715103534, 36518983677, 36322426418, 36125424899, 35927995668, 35730131832, 35531835931,
  35333129655, 35133977228, 34934371506, 34734314980, 34533815079, 34332859597, 34131446104, 33929572131, 33727235201, 33524432795,
  33321167466, 33117436666, 32913232641, 32708552735, 32503399536, 32297770355, 32091673113, 31885094427, 31678015311, 31470443703,
  31262376720, 31053905054, 30844854402, 30635305047, 30425253975, 30214698129, 30003634412, 29792059682, 29579970754, 29367364399,
  29154231438, 28940574455, 28726390079, 28511674889, 28296425415, 28080638133, 27864303278, 27647423418, 27429994868, 27212013899,
  26993476699, 26774372941, 26554705181, 26334469450, 26113661689, 25892277785, 25670313558, 25447764761, 25224627073, 25000889174,
  24776553533, 24551615607, 24326070772, 24099914323, 23873141474, 23645835125, 23418063649, 23189645701, 22960590888, 22730878926,
  22500504308, 22269476815, 22037775353, 21805394122, 21572422232, 21338758484, 21104396690, 20869330567, 20633553670, 20397059436,
  20159841179, 19921909190, 19683239297, 19443824371, 19203657087, 18962747991, 18721071393, 18478619494, 18235402993, 17991394942,
  17746644524, 17501104868, 17254747709, 17007564029, 16759544539, 16510679731, 16260980702, 16010416527, 15758976912, 15506651303,
  15253428804, 14999320712, 14744292997, 14488333787, 14231430877, 13973605991, 13714829960, 13455037383, 13194268788, 12932497681,
  12669686927, 12405862361, 12140963800, 11875026643, 11607976468, 11339834449, 11070571765, 10800167563, 10528605901, 10255862471,
  9981911760, 9706734832, 9430308012, 9152606757, 8873607297, 8593277271, 8311612590, 8028557866, 7744081209, 7458148995,
  7170725418, 6881772206, 6591249494, 6299113634, 6005319098, 5709816434, 5412564070, 5113490003, 4812532275, 4509623679,
  4204690489, 3897651780, 3588418849, 3276892811, 2962967714, 2646511987, 2327384067, 2005421084, 1680432430, 1352194151,
  1020432439, 684811933, 344905005, 0]

private def c170_out : List Nat :=
[0, 285452850, 570304507, 854554937, 1138204105, 1421251976, 1703698516, 1985543690, 2266787463, 2547429801,
  2827470670, 3106910035, 3385747862, 3663984118, 3941618768, 4218651779, 4495083117, 4770912748, 5046140639, 5320766756,
  5594791067, 5868213538, 6141034136, 6413252828, 6684869581, 6955884363, 7226297141, 7496107883, 7765316556, 8033923128,
  8301927567, 8569329841, 8836129919, 9102327768, 9367923357, 9632916654, 9897307628, 10161096248, 10424282483, 10686866302,
  10948847674, 11210226568, 11471002953, 11731176800, 11990748077, 12249716755, 12508082804, 12765846193, 13023006893, 13279564874,
  13535520107, 13790872562, 14045622210, 14299769022, 14553312969, 14806254023, 15058592154, 15310327334, 15561459534, 15811988727,
  16061914884, 16311237977, 16559957978, 16808074859, 17055588593, 17302499153, 17548806511, 17794510640, 18039611512, 18284109101,
  18528003380, 18771294323, 19013981903, 19256066093, 19497546868, 19738424201, 19978698066, 20218368437, 20457435289, 20695898596,
  20933758332, 21171014472, 21407666991, 21643715864, 21879161065, 22114002570, 22348240354, 22581874392, 22814904660, 23047331133,
  23279153786, 23510372596, 23740987538, 23970998588, 24200405722, 24429208916, 24657408146, 24885003388, 25111994619, 25338381815,
  25564164952, 25789344007, 26013918956, 26237889775, 26461256442, 26684018932, 26906177223, 27127731291, 27348681113, 27569026665,
  27788767925, 28007904869, 28226437474, 28444365717, 28661689575, 28878409024, 29094524042, 29310034606, 29524940693, 29739242280,
  29952939344, 30166031862, 30378519812, 30590403171, 30801681916, 31012356024, 31222425473, 31431890241, 31640750305, 31849005642,
  32056656230, 32263702047, 32470143071, 32675979279, 32881210650, 33085837161, 33289858791, 33493275518, 33696087320, 33898294175,
  34099896062, 34300892959, 34501284845, 34701071699, 34900253500, 35098830226, 35296801857, 35494168372, 35690929751, 35887085973,
  36082637017, 36277582863, 36471923492, 36665658883, 36858789017, 37051313874, 37243233434, 37434547678, 37625256587, 37815360142,
  38004858325, 38193751117, 38382038499, 38569720453, 38756796961, 38943268005, 39129133568, 39314393632, 39499048180, 39683097195,
  39866540660, 40049378559, 40231610875, 40413237592, 40594258695, 40774674167, 40954483993, 41133688158, 41312286647, 41490279445,
  41667666538, 41844447911, 42020623550, 42196193442, 42371157573, 42545515930, 42719268499, 42892415268, 43064956225, 43236891357,
  43408220652, 43578944099, 43749061686, 43918573402, 44087479236, 44255779177, 44423473215, 44590561340, 44757043542, 44922919811,
  45088190138, 45252854514, 45416912930, 45580365377, 45743211847, 45905452332, 46067086824, 46228115316, 46388537800, 46548354269,
  46707564716, 46866169134, 47024167518, 47181559860, 47338346155, 47494526398, 47650100582, 47805068703, 47959430755, 48113186733,
  48266336633, 48418880450, 48570818180, 48722149818, 48872875361, 49022994804, 49172508144, 49321415377, 49469716500, 49617411510,
  49764500403, 49910983176, 50056859826, 50202130350, 50346794744, 50490853007, 50634305135, 50777151125, 50919390975, 51061024682,
  51202052243, 51342473655, 51482288915, 51621498020, 51760100967, 51898097753, 52035488375, 52172272829, 52308451112, 52444023220,
  52578989149, 52713348895, 52847102453, 52980249818, 53112790986, 53244725951, 53376054708, 53506777250, 53636893571, 53766403664,
  53895307522, 54023605137, 54151296500, 54278381602, 54404860433, 54530732983, 54655999241, 54780659195, 54904712832, 55028160139,
  55151001102, 55273235707, 55394863938, 55515885781, 55636301219, 55756110237, 55875312819, 55993908948, 56111898607, 56229281779,
  56346058448, 56462228597, 56577792209, 56692749267, 56807099754, 56920843653, 57033980948, 57146511623, 57258435661, 57369753047,
  57480463765, 57590567799, 57700065135, 57808955758, 57917239654, 58024916809, 58131987210, 58238450844, 58344307699, 58449557763,
  58554201025, 58658237474, 58761667101, 58864489896, 58966705850, 59068314955, 59169317204, 59269712589, 59369501105, 59468682747,
  59567257510, 59665225390, 59762586383, 59859340488, 59955487703, 60051028027, 60145961460, 60240288003, 60334007657, 60427120425,
  60519626310, 60611525316, 60702817448, 60793502712, 60883581114, 60973052661, 61061917361, 61150175224, 61237826259, 61324870477,
  61411307889, 61497138507, 61582362345, 61666979416, 61750989735, 61834393318, 61917190180, 61999380339, 62080963812, 62161940618,
  62242310776, 62322074306, 62401231229, 62479781566, 62557725340, 62635062573, 62711793288, 62787917510, 62863435263, 62938346573,
  63012651466, 63086349968, 63159442107, 63231927910, 63303807406, 63375080624, 63445747593, 63515808343, 63585262904, 63654111307,
  63722353584, 63789989765, 63857019883, 63923443970, 63989262058, 64054474180, 64119080369, 64183080657, 64246475078, 64309263665,
  64371446452, 64433023471, 64493994756, 64554360341, 64614120258, 64673274540, 64731823220, 64789766331, 64847103905, 64903835974,
  64959962569, 65015483722, 65070399463, 65124709822, 65178414829, 65231514512, 65284008900, 65335898020, 65387181899, 65437860563,
  65487934036, 65537402342, 65586265504, 65634523543, 65682176479, 65729224332, 65775667119, 65821504857, 65866737560, 65911365242,
  65955387914, 65998805585, 66041618264, 66083825956, 66125428666, 66166426395, 66206819142, 66246606905, 66285789679, 66324367456,
  66362340225, 66399707974, 66436470686, 66472628342, 66508180920, 66543128394, 66577470736, 66611207913, 66644339888, 66676866621,
  66708788068, 66740104180, 66770814905, 66800920184, 66830419955, 66859314150, 66887602696, 66915285515, 66942362521, 66968833624,
  66994698726, 67019957723, 67044610504, 67068656949, 67092096930, 67114930310, 67137156943, 67158776693, 67179789431, 67200195040,
  67219993416, 67239184463, 67257768092, 67275744224, 67293112786, 67309873715, 67326026954, 67341572455, 67356510176, 67370840083,
  67384562149, 67397676354, 67410182684, 67422081133, 67433371700, 67444054391, 67454129218, 67463596199, 67472455358, 67480706725,
  67488350334, 67495386226, 67501814449, 67507635054, 67512848099, 67517453645, 67521451758, 67524842510, 67527625977, 67529802238,
  67531371376, 67532333479, 67532688639, 67532436951, 67531578514, 67530113431, 67528041806, 67525363749, 67522079373, 67518188793,
  67513692126, 67508589493, 67502881017, 67496566826, 67489647047, 67482121811, 67473991249, 67465255495, 67455914685, 67445968956,
  67435418447, 67424263299, 67412503652, 67400139649, 67387171434, 67373599151, 67359422945, 67344642961, 67329259345, 67313272244,
  67296681803, 67279488169, 67261691489, 67243291908, 67224289572, 67204684625, 67184477212, 67163667477, 67142255562, 67120241608,
  67097625756, 67074408145, 67050588912, 67026168193, 67001146121, 66975522829, 66949298446, 66922473103, 66895046934, 66867020069,
  66838392637, 66809164762, 66779336565, 66748908163, 66717879670, 66686251195, 66654022848, 66621194732, 66587766947, 66553739588,
  66519112744, 66483886500, 66448060935, 66411636124, 66374612136, 66336989034, 66298766874, 66259945708, 66220525581, 66180506531,
  66139888590, 66098671783, 66056856129, 66014441642, 65971428327, 65927816181, 65883605193, 65838795344, 65793386607, 65747378946,
  65700772315, 65653566660, 65605761916, 65557358010, 65508354858, 65458752366, 65408550429, 65357748932, 65306347749, 65254346742,
  65201745760, 65148544641, 65094743210, 65040341278, 64985338644, 64929735093, 64873530395, 64816724305, 64759316564, 64701306898,
  64642695015, 64583480607, 64523663350, 64463242901, 64402218898, 64340590962, 64278358693, 64215521671, 64152079455, 64088031583,
  64023377570, 63958116907, 63892249061, 63825773472, 63758689554, 63690996694, 63622694248, 63553781543, 63484257875, 63414122504,
  63343374657, 63272013522, 63200038249, 63127447946, 63054241677, 62980418458, 62905977256, 62830916983, 62755236493, 62678934578,
  62602009959, 62524461283, 62446287111, 62367485910, 62288056038, 62207995720, 62127306385, 62045989440, 61964046639, 61881479883,
  61798290508, 61714479832, 61630049128, 61544999677, 61459332741, 61373049563, 61286151369, 61198639339, 61110514662, 61021778507,
  60932432025, 60842476349, 60751912566, 60660741718, 60568964883, 60476583173, 60383597574, 60290009025, 60195818556, 60101027152,
  60005635806, 59909645633, 59813057532, 59715872353, 59618090956, 59519714241, 59420743029, 59321178124, 59221020309, 59120270348,
  59018928987, 58916996981, 58814475067, 58711363931, 58607664239, 58503376670, 58398501882, 58293040576, 58186993370, 58080360767,
  57973143313, 57865341534, 57756956488, 57647988199, 57538437165, 57428303862, 57317588746, 57206292252, 57094414795, 56981956766,
  56868918538, 56755300425, 56641102756, 56526325838, 56410969956, 56295035373, 56178522329, 56061431006, 55943761600, 55825514283,
  55706689206, 55587286495, 55467306215, 55346748446, 55225613245, 55103900642, 54981610646, 54858743239, 54735298379, 54611275998,
  54486675964, 54361498158, 54235742435, 54109408626, 53982496533, 53855005932, 53726937087, 53598290664, 53469066258, 53339263522,
  53208881993, 53077921177, 52946380642, 52814259833, 52681558165, 52548275580, 52414411426, 52279965017, 52144935636, 52009322530,
  51873124914, 51736341967, 51598972934, 51461016921, 51322472999, 51183340201, 51043617627, 50903304231, 50762398929, 50620900704,
  50478808388, 50336121109, 50192837724, 50048956931, 49904477382, 49759397683, 49613716391, 49467432138, 49320543382, 49173048529,
  49024945932, 48876233891, 48726910781, 48576974788, 48426424037, 48275256593, 48123470660, 47971064282, 47818035128, 47664381121,
  47510100039, 47355189455, 47199647109, 47043470399, 46886656947, 46729203952, 46571108753, 46412368536, 46252980380, 46092941288,
  45932248137, 45770897673, 45608886550, 45446211302, 45282868338, 45118853950, 44954164260, 44788795390, 44622743159, 44456003221,
  44288571060, 44120441976, 43951611069, 43782073236, 43611823147, 43440855234, 43269163671, 43096742423, 42923585067, 42749684852,
  42575034672, 42399627030, 42223453995, 42046507163, 41868777597, 41690255789, 41510931513, 41330793770, 41149830669, 40968029267,
  40785375380, 40601853296, 40417445424, 40232131759, 40045888230, 39859256900, 39672236029, 39484885456, 39297232427, 39109182520,
  38920733933, 38731880578, 38542624879, 38352964977, 38162898991, 37972425022, 37781536762, 37590236662, 37398522761, 37206393077,
  37013845609, 36820873812, 36627471056, 36433644383, 36239400920, 36044720056, 35849594932, 35654042095, 35458054654, 35261635148,
  35064805266, 34867529233, 34669799905, 34471619774, 34272996267, 34073917179, 33874380080, 33674382502, 33473921967, 33272995955,
  33071607021, 32869752615, 32667424984, 32464621472, 32261344667, 32057591880, 31853371032, 31648668740, 31443466018, 31237770804,
  31031580215, 30824984943, 30617810685, 30410137725, 30201963047, 29993283596, 29784096273, 29574397937, 29364185403, 29153455442,
  28942198875, 28730418287, 28518110306, 28305271511, 28091898431, 27877987544, 27663529083, 27448525618, 27232973463, 27016868888,
  26800208082, 26582980719, 26365189353, 26146830017, 25927898650, 25708391140, 25488303308, 25267630905, 25046369611, 24824508107,
  24602048861, 24378987330, 24155318890, 23931038836, 23706142381, 23480712426, 23254817344, 23028275790, 22801097372, 22573261804,
  22344763580, 22115612481, 21885787413, 21655282576, 21424187080, 21192399726, 20959914326, 20726724597, 20492824094, 20258206254,
  20022864392, 19786808797, 19550015299, 19312476767, 19074185877, 18835153175, 18595352972, 18354777468, 18113437362, 17871305705,
  17628431681, 17384768420, 17140287655, 16894980369, 16648837273, 16401848859, 16154026224, 15905338444, 15655775224, 15405326009,
  15153979905, 14901748207, 14648596887, 14394514072, 14139487556, 13883539064, 13626639427, 13368723244, 13109831043, 12849936331,
  12589001971, 12327053800, 12064031634, 11799970871, 11534797091, 11268531467, 11001145178, 10732617370, 10462932102, 10192065066,
  9919990749, 9646690215, 9372139789, 9096314929, 8819191863, 8540738231, 8260949944, 7979771614, 7697171352, 7413115532,
  7127568350, 6840491532, 6551845214, 6261585748, 5969667606, 5676041337, 5380665368, 5083467695, 4784386362, 4483354161,
  4180297366, 3875135051, 3567778515, 3258128871, 2946080168, 2631500835, 2314249309, 1994162720, 1671050460, 1344688575,
  1014803257, 681059145, 343028611, 0]

private def c171_out : List Nat :=
[0, 281873449, 563151292, 843833519, 1123920118, 1403411078, 1682306388, 1960606037, 2238310014, 2515418308,
  2791930909, 3067847805, 3343168985, 3617894439, 3892024156, 4165558125, 4438496336, 4710838777, 4982585439, 5253736310,
  5524291380, 5794250639, 6063614076, 6332381681, 6600553443, 6868129353, 7135109400, 7401493573, 7667281863, 7932474260,
  8197070753, 8461071333, 8724475989, 8987284712, 9249497492, 9511114319, 9772135184, 10032560076, 10292388987, 10551621906,
  10810258825, 11068299733, 11325744622, 11582593482, 11838846304, 12094503078, 12349563796, 12604028448, 12857897026, 13111169520,
  13363845922, 13615926223, 13867410414, 14118298486, 14368590431, 14618286240, 14867385905, 15115889417, 15363796768, 15611107949,
  15857822952, 16103941769, 16349464392, 16594390813, 16838721024, 17082455016, 17325592782, 17568134314, 17810079604, 18051428644,
  18292181427, 18532337945, 18771898190, 19010862155, 19249229832, 19487001213, 19724176292, 19960755060, 20196737511, 20432123637,
  20666913431, 20901106885, 21134703992, 21367704746, 21600109138, 21831917162, 22063128811, 22293744077, 22523762953, 22753185432,
  22982011507, 23210241171, 23437874417, 23664911237, 23891351625, 24117195573, 24342443074, 24567094120, 24791148705, 25014606821,
  25237468460, 25459733616, 25681402280, 25902474446, 26122950106, 26342829252, 26562111876, 26780797971, 26998887530, 27216380544,
  27433277006, 27649576908, 27865280242, 28080387000, 28294897174, 28508810756, 28722127738, 28934848112, 29146971870, 29358499003,
  29569429504, 29779763364, 29989500575, 30198641128, 30407185016, 30615132230, 30822482762, 31029236603, 31235393745, 31440954180,
  31645917899, 31850284894, 32054055156, 32257228677, 32459805449, 32661785464, 32863168713, 33063955188, 33264144880, 33463737782,
  33662733885, 33861133180, 34058935660, 34256141317, 34452750142, 34648762128, 34844177267, 35038995550, 35233216970, 35426841519,
  35619869190, 35812299975, 36004133866, 36195370856, 36386010938, 36576054104, 36765500347, 36954349660, 37142602036, 37330257468,
  37517315949, 37703777473, 37889642033, 38074909623, 38259580237, 38443653868, 38627130510, 38810010157, 38992292804, 39173978445,
  39355067075, 39535558688, 39715453279, 39894750843, 40073451375, 40251554870, 40429061323, 40605970731, 40782283089, 40957998393,
  41133116638, 41307637822, 41481561940, 41654888989, 41827618966, 41999751868, 42171287692, 42342226435, 42512568094, 42682312667,
  42851460152, 43020010547, 43187963850, 43355320059, 43522079173, 43688241190, 43853806110, 44018773931, 44183144652, 44346918273,
  44510094793, 44672674212, 44834656530, 44996041747, 45156829863, 45317020878, 45476614793, 45635611608, 45794011324, 45951813942,
  46109019463, 46265627888, 46421639218, 46577053455, 46731870601, 46886090656, 47039713623, 47192739504, 47345168300, 47497000014,
  47648234647, 47798872202, 47948912681, 48098356086, 48247202420, 48395451684, 48543103882, 48690159015, 48836617086, 48982478098,
  49127742052, 49272408951, 49416478798, 49559951594, 49702827342, 49845106044, 49986787701, 50127872316, 50268359890, 50408250425,
  50547543922, 50686240383, 50824339808, 50961842199, 51098747555, 51235055878, 51370767167, 51505881422, 51640398643, 51774318828,
  51907641976, 52040368086, 52172497155, 52304029181, 52434964161, 52565302091, 52695042967, 52824186784, 52952733537, 53080683219,
  53208035824, 53334791345, 53460949773, 53586511100, 53711475315, 53835842408, 53959612367, 54082785181, 54205360837, 54327339322,
  54448720622, 54569504724, 54689691614, 54809281277, 54928273699, 55046668865, 55164466760, 55281667368, 55398270675, 55514276665,
  55629685322, 55744496632, 55858710579, 55972327148, 56085346325, 56197768094, 56309592441, 56420819351, 56531448810, 56641480805,
  56750915321, 56859752346, 56967991867, 57075633871, 57182678347, 57289125282, 57394974666, 57500226488, 57604880738, 57708937407,
  57812396485, 57915257964, 58017521836, 58119188094, 58220256731, 58320727741, 58420601118, 58519876858, 58618554956, 58716635409,
  58814118215, 58911003371, 59007290875, 59102980727, 59198072927, 59292567476, 59386464375, 59479763627, 59572465234, 59664569200,
  59756075529, 59846984226, 59937295298, 60027008750, 60116124590, 60204642826, 60292563467, 60379886523, 60466612003, 60552739919,
  60638270282, 60723203105, 60807538400, 60891276182, 60974416464, 61056959262, 61138904592, 61220252470, 61301002913, 61381155939,
  61460711566, 61539669813, 61618030700, 61695794247, 61772960474, 61849529402, 61925501053, 62000875450, 62075652615, 62149832572,
  62223415345, 62296400957, 62368789434, 62440580801, 62511775083, 62582372306, 62652372496, 62721775680, 62790581885, 62858791137,
  62926403465, 62993418895, 63059837455, 63125659173, 63190884077, 63255512195, 63319543554, 63382978183, 63445816109, 63508057360,
  63569701964, 63630749947, 63691201337, 63751056161, 63810314446, 63868976218, 63927041502, 63984510324, 64041382709, 64097658681,
  64153338264, 64208421481, 64262908355, 64316798907, 64370093158, 64422791127, 64474892834, 64526398297, 64577307532, 64627620555,
  64677337381, 64726458023, 64774982493, 64822910802, 64870242958, 64916978969, 64963118841, 65008662579, 65053610184, 65097961657,
  65141716996, 65184876198, 65227439257, 65269406165, 65310776912, 65351551485, 65391729868, 65431312043, 65470297989, 65508687683,
  65546481098, 65583678203, 65620278966, 65656283349, 65691691312, 65726502811, 65760717798, 65794336221, 65827358023, 65859783144,
  65891611517, 65922843073, 65953477736, 65983515425, 66012956053, 66041799528, 66070045752, 66097694619, 66124746018, 66151199829,
  66177055925, 66202314171, 66226974423, 66251036528, 66274500341, 66297365726, 66319632557, 66341300718, 66362370103, 66382840616,
  66402712169, 66421984681, 66440658078, 66458732295, 66476207273, 66493082961, 66509359315, 66525036297, 66540113877, 66554592031,
  66568470742, 66581749999, 66594429796, 66606510134, 66617991020, 66628872466, 66639154490, 66648837116, 66657920372, 66666404292,
  66674288916, 66681574289, 66688260460, 66694347483, 66699835417, 66704724324, 66709014271, 66712705330, 66715797574, 66718291082,
  66720185936, 66721482222, 66722180029, 66722279449, 66721780577, 66720683511, 66718988353, 66716695208, 66713804182, 66710315384,
  66706228925, 66701544922, 66696263491, 66690384749, 66683908816, 66676835814, 66669165865, 66660899094, 66652035628, 66642575593,
  66632519117, 66621866330, 66610617361, 66598772342, 66586331403, 66573294676, 66559662293, 66545434386, 66530611087, 66515192528,
  66499178841, 66482570157, 66465366607, 66447568321, 66429175429, 66410188059, 66390606338, 66370430393, 66349660349, 66328296330,
  66306338457, 66283786850, 66260641628, 66236902907, 66212570802, 66187645427, 66162126900, 66136015335, 66109310845, 66082013538,
  66054123519, 66025640889, 65996565746, 65966898183, 65936638292, 65905786161, 65874341874, 65842305509, 65809677139, 65776456832,
  65742644652, 65708240657, 65673244899, 65637657424, 65601478273, 65564707481, 65527345077, 65489391082, 65450845512, 65411708376,
  65371979677, 65331659412, 65290747570, 65249244131, 65207149069, 65164462348, 65121183925, 65077313748, 65032851755, 64987797876,
  64942152030, 64895914128, 64849084071, 64801661748, 64753647039, 64705039814, 64655839931, 64606047236, 64555661564, 64504682737,
  64453110564, 64400944842, 64348185355, 64294831873, 64240884151, 64186341930, 64131204937, 64075472882, 64019145460, 63962222349,
  63904703210, 63846587687, 63787875405, 63728565971, 63668658972, 63608153975, 63547050527, 63485348152, 63423046353, 63360144609,
  63296642374, 63232539078, 63167834123, 63102526884, 63036616707, 62970102908, 62902984772, 62835261550, 62766932459, 62697996678,
  62628453349, 62558301570, 62487540398, 62416168841, 62344185859, 62271590358, 62198381187, 62124557131, 62050116908, 61975059161,
  61899382448, 61823085234, 61746165877, 61668622604, 61590456805, 61511669853, 61432263103, 61352238251, 61271597143, 61190341062,
  61108471273, 61025988998, 60942895465, 60859191886, 60774879453, 60689959341, 60604432681, 60518300611, 60431564252, 60344224707,
  60256283059, 60167740348, 60078597569, 59988855752, 59898515963, 59807579141, 59716046179, 59623918062, 59531195730, 59437880130,
  59343972332, 59249473190, 59154383511, 59058704113, 58962435851, 58865579504, 58768135834, 58670105582, 58571489471, 58472288205,
  58372502499, 58272133049, 58171180500, 58069645480, 57967528628, 57864830562, 57761551944, 57657693354, 57553255257, 57448238161,
  57342642556, 57236469458, 57129718859, 57022391219, 56914486979, 56806006559, 56696950358, 56587318755, 56477112108, 56366330754,
  56254974975, 56143045065, 56030541297, 55917463923, 55803813173, 55689589255, 55574792319, 55459422528, 55343480024, 55226964925,
  55109877328, 54992217266, 54873984790, 54755179925, 54635802674, 54515853014, 54395330899, 54274236259, 54152568997, 54030328953,
  53907515980, 53784129907, 53660170536, 53535637643, 53410530977, 53284850774, 53158597667, 53031771227, 52904371082, 52776396744,
  52647847695, 52518723479, 52389023517, 52258747202, 52127894450, 51996464585, 51864456901, 51731870658, 51598705082, 51464959367,
  51330632671, 51195724217, 51060233093, 50924158349, 50787498998, 50650254121, 50512422654, 50374003494, 50234995605, 50095397802,
  49955209193, 49814428618, 49673054757, 49531086247, 49388521678, 49245359591, 49101598603, 48957237157, 48812273644, 48666706404,
  48520533723, 48373753962, 48226365294, 48078365832, 47929753630, 47780526879, 47630683610, 47480221484, 47329138413, 47177432165,
  47025100305, 46872140562, 46718550328, 46564327216, 46409468418, 46253971267, 46097832942, 45941050517, 45783620990, 45625541235,
  45466807993, 45307417916, 45147367535, 44986653259, 44825271378, 44663218016, 44500489294, 44337081033, 44172988891, 44008208356,
  43842734732, 43676563127, 43509688444, 43342105361, 43173808321, 43004791510, 42835048905, 42664574097, 42493360353, 42321400585,
  42148687317, 41975212641, 41800968179, 41625945023, 41450133696, 41273524009, 41096105004, 40917864834, 40738790607, 40558868197,
  40378081960, 40196414381, 40013845547, 39830351501, 39646471385, 39462203468, 39277546010, 39092558850, 38907269234, 38721582741,
  38535497568, 38349007626, 38162115340, 37974818851, 37787116279, 37599005723, 37410480876, 37221544189, 37032193701, 36842427431,
  36652243377, 36461634993, 36270595650, 36079132390, 35887252340, 35694934889, 35502173178, 35308983754, 35115359726, 34921303633,
  34726837164, 34531924544, 34336558629, 34140741911, 33944481817, 33747766142, 33550592456, 33352958291, 33154861169, 32956298570,
  32757273049, 32557782056, 32357817838, 32157377739, 31956464347, 31755074974, 31553217539, 31350878661, 31148039352, 30944707552,
  30740880376, 30536648518, 30331837674, 30126528127, 29920716862, 29714400824, 29507576914, 29300241991, 29092392870, 28884026322,
  28675133169, 28465715994, 28255771426, 28045296044, 27834286378, 27622738904, 27410643857, 27198003805, 26984815063, 26771073902,
  26556776509, 26341912559, 26126484607, 25910488684, 25693920731, 25476776635, 25259052216, 25040743226, 24821845345, 24602347254,
  24382251421, 24161553303, 23940248276, 23718331635, 23495798593, 23272732051, 23049200382, 22825022242, 22600207237, 22374735082,
  22148600272, 21921812587, 21694350933, 21466209509, 21237477427, 21008053486, 20777931499, 20547105183, 20315568093, 20083313666,
  19850335217, 19616643035, 19382212950, 19147037832, 18911110356, 18674441067, 18437004277, 18198792186, 17959815493, 17720047250,
  17479536639, 17238236791, 16996119439, 16753175567, 16509395885, 16264770884, 16019311662, 15772987295, 15525787488, 15277701686,
  15028718995, 14778850711, 14528062804, 14276343402, 14023680299, 13770095220, 13515558997, 13260006227, 13003477440, 12745946141,
  12487375194, 12227790436, 11967131683, 11705434334, 11442623967, 11178721756, 10913698880, 10647534486, 10380212632, 10111709010,
  9841998106, 9571060986, 9298873974, 9025412527, 8750652874, 8474562656, 8197137782, 7918322866, 7638086017, 7356393611,
  7073209842, 6788496438, 6502213534, 6214317482, 5924762753, 5633499897, 5340487341, 5045653081, 4748935161, 4450266373,
  4149572991, 3846774089, 3541780966, 3234494736, 2924809447, 2612593527, 2297705415, 1979982240, 1659233393, 1335234922,
  1007713017, 676332318, 340665197, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 943 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 813 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117441858 118352260 1000000 tailC_130_1024 813 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 731926266241 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    731926266241 * 910402 ^ 250 ≤ 48 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 48 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 943, (runPrimalTours 943 130 1024 250 (gsInitList180 943)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 943) (b := 130) (epsP := 1024) (s_sub_b := 813) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117441858) (bp := 118352260) (p := 910402) (q := 1000000)
    (D := 1000000000) (A := 731926266241) (B := 48) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 943 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 773) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 943 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 773) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 943 170 44000 18 u130 = c170_out := by
  have ha0 : runPrimalTours 943 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 943 170 44000 18 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 943 170 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 943 170 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 943 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 943 171 44000 9 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 772) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 943 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 943 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 280641036 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 943 W14_D_FIN W14_EPS_172 (runCone 943 w14OuterCone c171_out) = 280641036 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 280641036 D24 (42887873 * 42887873) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 943 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 943 943 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 943 943 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 943, (gsSchedUQ24_180 943 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 943 w14OuterStages = (runPrimalTours 943 171 W14_EPS_172 9 (runPrimalTours 943 170 W14_EPS_172 18 (runPrimalTours 943 130 W14_EPS_PRE 250 (gsInitList180 943)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 943 w14OuterStages = (runPrimalTours 943 171 44000 9 (runPrimalTours 943 170 44000 18 (runPrimalTours 943 130 1024 250 (gsInitList180 943)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 943, (runPrimalTours 943 170 44000 18 (runPrimalTours 943 130 1024 250 (gsInitList180 943))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 943 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 943) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 943) (le_refl 943)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 943) (le_refl 943)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 280641036 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 943 W14_D_FIN W14_EPS_172
            (runCone 943 w14OuterCone (gsSchedUQ24_180 943 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 943 W14_D_FIN W14_EPS_172 (runCone 943 w14OuterCone c171_out) := hmono_n
      _ = 280641036 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((280641036 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((42887873 * 42887873 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
