import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 944` Hermite Multiplier (`gamma = 43276969 / 10000 = 4327.696900`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x1 -> 170x17 -> 171x9` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `280944057` (`gamma_exact = 4327.673418 <= 4327.696900`).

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
def W14_GAMMA_NUM : Nat := 43276969
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 17 W14_EPS_172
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
[0, 2381912384, 4758772992, 7130581824, 9497338880, 11859044160, 14215697664, 16567299392, 18913849344, 21255347520,
  23591793920, 25923188544, 28249531392, 30570822464, 32887061760, 35198249280, 37504385024, 39805468992, 42101501184, 44392481600,
  46678410240, 48959287104, 51235112192, 53505885504, 55771607040, 58032276800, 60287894784, 62538460992, 64783975424, 67024438080,
  69259848960, 71490208064, 73715515392, 75935770944, 78150974720, 80361126720, 82566226944, 84766275392, 86961272064, 89151216960,
  91336110080, 93515951424, 95690740992, 97860478784, 100025164800, 102184799040, 104339381504, 106488912192, 108633391104, 110772818240,
  112907193600, 115036517184, 117160788992, 119280009024, 121394177280, 123503293760, 125607358464, 127706371392, 129800332544, 131889241920,
  133973099520, 136051905344, 138125659392, 140194361664, 142258012160, 144316610880, 146370157824, 148418652992, 150462096384, 152500488000,
  154533827840, 156562115904, 158585352192, 160603536704, 162616669440, 164624750400, 166627779584, 168625756992, 170618682624, 172606556480,
  174589378560, 176567148864, 178539867392, 180507534144, 182470149120, 184427712320, 186380223744, 188327683392, 190270091264, 192207447360,
  194139751680, 196067004224, 197989204992, 199906353984, 201818451200, 203725496640, 205627490304, 207524432192, 209416322304, 211303160640,
  213184947200, 215061681984, 216933364992, 218799996224, 220661575680, 222518103360, 224369579264, 226216003392, 228057375744, 229893696320,
  231724965120, 233551182144, 235372347392, 237188460864, 238999522560, 240805532480, 242606490624, 244402396992, 246193251584, 247979054400,
  249759805440, 251535504704, 253306152192, 255071747904, 256832291840, 258587784000, 260338224384, 262083612992, 263823949824, 265559234880,
  267289468160, 269014649664, 270734779392, 272449857344, 274159883520, 275864857920, 277564780544, 279259651392, 280949470464, 282634237760,
  284313953280, 285988617024, 287658228992, 289322789184, 290982297600, 292636754240, 294286159104, 295930512192, 297569813504, 299204063040,
  300833260800, 302457406784, 304076500992, 305690543424, 307299534080, 308903472960, 310502360064, 312096195392, 313684978944, 315268710720,
  316847390720, 318421018944, 319989595392, 321553120064, 323111592960, 324665014080, 326213383424, 327756700992, 329294966784, 330828180800,
  332356343040, 333879453504, 335397512192, 336910519104, 338418474240, 339921377600, 341419229184, 342912028992, 344399777024, 345882473280,
  347360117760, 348832710464, 350300251392, 351762740544, 353220177920, 354672563520, 356119897344, 357562179392, 358999409664, 360431588160,
  361858714880, 363280789824, 364697812992, 366109784384, 367516704000, 368918571840, 370315387904, 371707152192, 373093864704, 374475525440,
  375852134400, 377223691584, 378590196992, 379951650624, 381308052480, 382659402560, 384005700864, 385346947392, 386683142144, 388014285120,
  389340376320, 390661415744, 391977403392, 393288339264, 394594223360, 395895055680, 397190836224, 398481564992, 399767241984, 401047867200,
  402323440640, 403593962304, 404859432192, 406119850304, 407375216640, 408625531200, 409870793984, 411111004992, 412346164224, 413576271680,
  414801327360, 416021331264, 417236283392, 418446183744, 419651032320, 420850829120, 422045574144, 423235267392, 424419908864, 425599498560,
  426774036480, 427943522624, 429107956992, 430267339584, 431421670400, 432570949440, 433715176704, 434854352192, 435988475904, 437117547840,
  438241568000, 439360536384, 440474452992, 441583317824, 442687130880, 443785892160, 444879601664, 445968259392, 447051865344, 448130419520,
  449203921920, 450272372544, 451335771392, 452394118464, 453447413760, 454495657280, 455538849024, 456576988992, 457610077184, 458638113600,
  459661098240, 460679031104, 461691912192, 462699741504, 463702519040, 464700244800, 465692918784, 466680540992, 467663111424, 468640630080,
  469613096960, 470580512064, 471542875392, 472500186944, 473452446720, 474399654720, 475341810944, 476278915392, 477210968064, 478137968960,
  479059918080, 479976815424, 480888660992, 481795454784, 482697196800, 483593887040, 484485525504, 485372112192, 486253647104, 487130130240,
  488001561600, 488867941184, 489729268992, 490585545024, 491436769280, 492282941760, 493124062464, 493960131392, 494791148544, 495617113920,
  496438027520, 497253889344, 498064699392, 498870457664, 499671164160, 500466818880, 501257421824, 502042972992, 502823472384, 503598920000,
  504369315840, 505134659904, 505894952192, 506650192704, 507400381440, 508145518400, 508885603584, 509620636992, 510350618624, 511075548480,
  511795426560, 512510252864, 513220027392, 513924750144, 514624421120, 515319040320, 516008607744, 516693123392, 517372587264, 518046999360,
  518716359680, 519380668224, 520039924992, 520694129984, 521343283200, 521987384640, 522626434304, 523260432192, 523889378304, 524513272640,
  525132115200, 525745905984, 526354644992, 526958332224, 527556967680, 528150551360, 528739083264, 529322563392, 529900991744, 530474368320,
  531042693120, 531605966144, 532164187392, 532717356864, 533265474560, 533808540480, 534346554624, 534879516992, 535407427584, 535930286400,
  536448093440, 536960848704, 537468552192, 537971203904, 538468803840, 538961352000, 539448848384, 539931292992, 540408685824, 540881026880,
  541348316160, 541810553664, 542267739392, 542719873344, 543166955520, 543608985920, 544045964544, 544477891392, 544904766464, 545326589760,
  545743361280, 546155081024, 546561748992, 546963365184, 547359929600, 547751442240, 548137903104, 548519312192, 548895669504, 549266975040,
  549633228800, 549994430784, 550350580992, 550701679424, 551047726080, 551388720960, 551724664064, 552055555392, 552381394944, 552702182720,
  553017918720, 553328602944, 553634235392, 553934816064, 554230344960, 554520822080, 554806247424, 555086620992, 555361942784, 555632212800,
  555897431040, 556157597504, 556412712192, 556662775104, 556907786240, 557147745600, 557382653184, 557612508992, 557837313024, 558057065280,
  558271765760, 558481414464, 558686011392, 558885556544, 559080049920, 559269491520, 559453881344, 559633219392, 559807505664, 559976740160,
  560140922880, 560300053824, 560454132992, 560603160384, 560747136000, 560886059840, 561019931904, 561148752192, 561272520704, 561391237440,
  561504902400, 561613515584, 561717076992, 561815586624, 561909044480, 561997450560, 562080804864, 562159107392, 562232358144, 562300557120,
  562363704320, 562421799744, 562474843392, 562522835264, 562565775360, 562603663680, 562636500224, 562664284992, 562687017984, 562704699200,
  562717328640, 562724906304, 562727432192, 562724906304, 562717328640, 562704699200, 562687017984, 562664284992, 562636500224, 562603663680,
  562565775360, 562522835264, 562474843392, 562421799744, 562363704320, 562300557120, 562232358144, 562159107392, 562080804864, 561997450560,
  561909044480, 561815586624, 561717076992, 561613515584, 561504902400, 561391237440, 561272520704, 561148752192, 561019931904, 560886059840,
  560747136000, 560603160384, 560454132992, 560300053824, 560140922880, 559976740160, 559807505664, 559633219392, 559453881344, 559269491520,
  559080049920, 558885556544, 558686011392, 558481414464, 558271765760, 558057065280, 557837313024, 557612508992, 557382653184, 557147745600,
  556907786240, 556662775104, 556412712192, 556157597504, 555897431040, 555632212800, 555361942784, 555086620992, 554806247424, 554520822080,
  554230344960, 553934816064, 553634235392, 553328602944, 553017918720, 552702182720, 552381394944, 552055555392, 551724664064, 551388720960,
  551047726080, 550701679424, 550350580992, 549994430784, 549633228800, 549266975040, 548895669504, 548519312192, 548137903104, 547751442240,
  547359929600, 546963365184, 546561748992, 546155081024, 545743361280, 545326589760, 544904766464, 544477891392, 544045964544, 543608985920,
  543166955520, 542719873344, 542267739392, 541810553664, 541348316160, 540881026880, 540408685824, 539931292992, 539448848384, 538961352000,
  538468803840, 537971203904, 537468552192, 536960848704, 536448093440, 535930286400, 535407427584, 534879516992, 534346554624, 533808540480,
  533265474560, 532717356864, 532164187392, 531605966144, 531042693120, 530474368320, 529900991744, 529322563392, 528739083264, 528150551360,
  527556967680, 526958332224, 526354644992, 525745905984, 525132115200, 524513272640, 523889378304, 523260432192, 522626434304, 521987384640,
  521343283200, 520694129984, 520039924992, 519380668224, 518716359680, 518046999360, 517372587264, 516693123392, 516008607744, 515319040320,
  514624421120, 513924750144, 513220027392, 512510252864, 511795426560, 511075548480, 510350618624, 509620636992, 508885603584, 508145518400,
  507400381440, 506650192704, 505894952192, 505134659904, 504369315840, 503598920000, 502823472384, 502042972992, 501257421824, 500466818880,
  499671164160, 498870457664, 498064699392, 497253889344, 496438027520, 495617113920, 494791148544, 493960131392, 493124062464, 492282941760,
  491436769280, 490585545024, 489729268992, 488867941184, 488001561600, 487130130240, 486253647104, 485372112192, 484485525504, 483593887040,
  482697196800, 481795454784, 480888660992, 479976815424, 479059918080, 478137968960, 477210968064, 476278915392, 475341810944, 474399654720,
  473452446720, 472500186944, 471542875392, 470580512064, 469613096960, 468640630080, 467663111424, 466680540992, 465692918784, 464700244800,
  463702519040, 462699741504, 461691912192, 460679031104, 459661098240, 458638113600, 457610077184, 456576988992, 455538849024, 454495657280,
  453447413760, 452394118464, 451335771392, 450272372544, 449203921920, 448130419520, 447051865344, 445968259392, 444879601664, 443785892160,
  442687130880, 441583317824, 440474452992, 439360536384, 438241568000, 437117547840, 435988475904, 434854352192, 433715176704, 432570949440,
  431421670400, 430267339584, 429107956992, 427943522624, 426774036480, 425599498560, 424419908864, 423235267392, 422045574144, 420850829120,
  419651032320, 418446183744, 417236283392, 416021331264, 414801327360, 413576271680, 412346164224, 411111004992, 409870793984, 408625531200,
  407375216640, 406119850304, 404859432192, 403593962304, 402323440640, 401047867200, 399767241984, 398481564992, 397190836224, 395895055680,
  394594223360, 393288339264, 391977403392, 390661415744, 389340376320, 388014285120, 386683142144, 385346947392, 384005700864, 382659402560,
  381308052480, 379951650624, 378590196992, 377223691584, 375852134400, 374475525440, 373093864704, 371707152192, 370315387904, 368918571840,
  367516704000, 366109784384, 364697812992, 363280789824, 361858714880, 360431588160, 358999409664, 357562179392, 356119897344, 354672563520,
  353220177920, 351762740544, 350300251392, 348832710464, 347360117760, 345882473280, 344399777024, 342912028992, 341419229184, 339921377600,
  338418474240, 336910519104, 335397512192, 333879453504, 332356343040, 330828180800, 329294966784, 327756700992, 326213383424, 324665014080,
  323111592960, 321553120064, 319989595392, 318421018944, 316847390720, 315268710720, 313684978944, 312096195392, 310502360064, 308903472960,
  307299534080, 305690543424, 304076500992, 302457406784, 300833260800, 299204063040, 297569813504, 295930512192, 294286159104, 292636754240,
  290982297600, 289322789184, 287658228992, 285988617024, 284313953280, 282634237760, 280949470464, 279259651392, 277564780544, 275864857920,
  274159883520, 272449857344, 270734779392, 269014649664, 267289468160, 265559234880, 263823949824, 262083612992, 260338224384, 258587784000,
  256832291840, 255071747904, 253306152192, 251535504704, 249759805440, 247979054400, 246193251584, 244402396992, 242606490624, 240805532480,
  238999522560, 237188460864, 235372347392, 233551182144, 231724965120, 229893696320, 228057375744, 226216003392, 224369579264, 222518103360,
  220661575680, 218799996224, 216933364992, 215061681984, 213184947200, 211303160640, 209416322304, 207524432192, 205627490304, 203725496640,
  201818451200, 199906353984, 197989204992, 196067004224, 194139751680, 192207447360, 190270091264, 188327683392, 186380223744, 184427712320,
  182470149120, 180507534144, 178539867392, 176567148864, 174589378560, 172606556480, 170618682624, 168625756992, 166627779584, 164624750400,
  162616669440, 160603536704, 158585352192, 156562115904, 154533827840, 152500488000, 150462096384, 148418652992, 146370157824, 144316610880,
  142258012160, 140194361664, 138125659392, 136051905344, 133973099520, 131889241920, 129800332544, 127706371392, 125607358464, 123503293760,
  121394177280, 119280009024, 117160788992, 115036517184, 112907193600, 110772818240, 108633391104, 106488912192, 104339381504, 102184799040,
  100025164800, 97860478784, 95690740992, 93515951424, 91336110080, 89151216960, 86961272064, 84766275392, 82566226944, 80361126720,
  78150974720, 75935770944, 73715515392, 71490208064, 69259848960, 67024438080, 64783975424, 62538460992, 60287894784, 58032276800,
  55771607040, 53505885504, 51235112192, 48959287104, 46678410240, 44392481600, 42101501184, 39805468992, 37504385024, 35198249280,
  32887061760, 30570822464, 28249531392, 25923188544, 23591793920, 21255347520, 18913849344, 16567299392, 14215697664, 11859044160,
  9497338880, 7130581824, 4758772992, 2381912384, 0]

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
[0, 339851056, 678982607, 1017394652, 1355087192, 1692060227, 2028313757, 2363847782, 2698662302, 3032757317,
  3366132826, 3698788830, 4030725329, 4361942323, 4692439811, 5022217794, 5351276272, 5679615244, 6007234711, 6334134673,
  6660315129, 6985776080, 7310517525, 7634539465, 7957841900, 8280424829, 8602288253, 8923432171, 9243856584, 9563561491,
  9882546893, 10200812789, 10518359180, 10835186065, 11151293445, 11466681319, 11781349688, 12095298551, 12408527909, 12721037761,
  13032828108, 13343898949, 13654250285, 13963882115, 14272794440, 14580987260, 14888460574, 15195214383, 15501248686, 15806563484,
  16111158777, 16415034565, 16718190847, 17020627624, 17322344896, 17623342663, 17923620925, 18223179682, 18522018934, 18820138681,
  19117538923, 19414219660, 19710180892, 20005422619, 20299944842, 20593747560, 20886830773, 21179194482, 21470838686, 21761763386,
  22051968581, 22341454272, 22630220458, 22918267140, 23205594317, 23492201990, 23778090159, 24063258824, 24347707984, 24631437640,
  24914447792, 25196738440, 25478309584, 25759161224, 26039293360, 26318705992, 26597399120, 26875372743, 27152626862, 27429161477,
  27704976588, 27980072195, 28254448298, 28528104897, 28801041992, 29073259583, 29344757669, 29615536251, 29885595329, 30154934903,
  30423554972, 30691455537, 30958636597, 31225098153, 31490840204, 31755862751, 32020165793, 32283749330, 32546613362, 32808757889,
  33070182911, 33330888428, 33590874440, 33850140946, 34108687947, 34366515443, 34623623433, 34880011917, 35135680896, 35390630369,
  35644860336, 35898370797, 36151161752, 36403233200, 36654585142, 36905217578, 37155130507, 37404323929, 37652797845, 37900552254,
  38147587156, 38393902551, 38639498439, 38884374820, 39128531694, 39371969060, 39614686919, 39856685271, 40097964115, 40338523452,
  40578363281, 40817483603, 41055884417, 41293565724, 41530527523, 41766769815, 42002292599, 42237095876, 42471179645, 42704543907,
  42937188662, 43169113909, 43400319649, 43630805882, 43860572608, 44089619827, 44317947539, 44545555745, 44772444444, 44998613637,
  45224063324, 45448793505, 45672804180, 45896095349, 46118667013, 46340519172, 46561651826, 46782064975, 47001758619, 47220732759,
  47438987395, 47656522527, 47873338156, 48089434282, 48304810905, 48519468025, 48733405642, 48946623757, 49159122370, 49370901482,
  49581961092, 49792301201, 50001921809, 50210822916, 50419004523, 50626466630, 50833209237, 51039232344, 51244535951, 51449120058,
  51652984666, 51856129774, 52058555383, 52260261493, 52461248104, 52661515216, 52861062829, 53059890943, 53257999558, 53455388673,
  53652058289, 53848008406, 54043239023, 54237750141, 54431541759, 54624613877, 54816966495, 55008599612, 55199513229, 55389707345,
  55579181959, 55767937072, 55955972683, 56143288791, 56329885396, 56515762498, 56700920097, 56885358191, 57069076781, 57252075866,
  57434355445, 57615915518, 57796756085, 57976877145, 58156278697, 58334960741, 58512923276, 58690166302, 58866689818, 59042493824,
  59217578319, 59391943302, 59565588773, 59738514732, 59910721177, 60082208109, 60252975527, 60423023430, 60592351818, 60760960691,
  60928850048, 61096019888, 61262470211, 61428201017, 61593212306, 61757504077, 61921076330, 62083929065, 62246062281, 62407475979,
  62568170158, 62728144818, 62887399959, 63045935582, 63203751686, 63360848271, 63517225338, 63672882886, 63827820916, 63982039429,
  64135538424, 64288317902, 64440377864, 64591718310, 64742339241, 64892240657, 65041422559, 65189884948, 65337627824, 65484651189,
  65630955043, 65776539387, 65921404223, 66065549551, 66208975373, 66351681690, 66493668503, 66634935813, 66775483622, 66915311931,
  67054420741, 67192810054, 67330479871, 67467430194, 67603661024, 67739172363, 67873964212, 68008036573, 68141389447, 68274022836,
  68405936742, 68537131166, 68667606109, 68797361573, 68926397560, 69054714070, 69182311105, 69309188667, 69435346756, 69560785373,
  69685504520, 69809504197, 69932784404, 70055345142, 70177186412, 70298308214, 70418710547, 70538393412, 70657356809, 70775600737,
  70893125195, 71009930183, 71126015699, 71241381743, 71356028313, 71469955408, 71583163026, 71695651166, 71807419825, 71918469002,
  72028798694, 72138408899, 72247299615, 72355470839, 72462922569, 72569654801, 72675667533, 72780960762, 72885534485, 72989388699,
  73092523401, 73194938587, 73296634254, 73397610399, 73497867019, 73597404110, 73696221669, 73794319693, 73891698179, 73988357123,
  74084296522, 74179516373, 74274016673, 74367797419, 74460858608, 74553200238, 74644822305, 74735724808, 74825907743, 74915371109,
  75004114903, 75092139123, 75179443768, 75266028836, 75351894325, 75437040235, 75521466564, 75605173312, 75688160478, 75770428061,
  75851976062, 75932804480, 76012913316, 76092302571, 76170972246, 76248922342, 76326152860, 76402663802, 76478455170, 76553526966,
  76627879193, 76701511853, 76774424950, 76846618487, 76918092468, 76988846896, 77058881776, 77128197113, 77196792911, 77264669175,
  77331825911, 77398263124, 77463980820, 77528979005, 77593257685, 77656816867, 77719656557, 77781776762, 77843177490, 77903858747,
  77963820542, 78023062881, 78081585773, 78139389225, 78196473245, 78252837841, 78308483021, 78363408794, 78417615167, 78471102149,
  78523869747, 78575917970, 78627246825, 78677856320, 78727746463, 78776917261, 78825368721, 78873100850, 78920113654, 78966407140,
  79011981314, 79056836181, 79100971746, 79144388013, 79187084986, 79229062669, 79270321063, 79310860171, 79350679993, 79389780529,
  79428161778, 79465823738, 79502766406, 79538989777, 79574493846, 79609278606, 79643344047, 79676690160, 79709316932, 79741224350,
  79772412399, 79802881063, 79832630323, 79861660162, 79889970559, 79917561495, 79944432948, 79970584898, 79996017322, 80020730198,
  80044723504, 80067997217, 80090551315, 80112385775, 80133500575, 80153895694, 80173571109, 80192526800, 80210762746, 80228278927,
  80245075324, 80261151918, 80276508691, 80291145627, 80305062709, 80318259922, 80330737253, 80342494688, 80353532215, 80363849824,
  80373447505, 80382325250, 80390483052, 80397920906, 80404638806, 80410636750, 80415914736, 80420472764, 80424310835, 80427428951,
  80429827117, 80431505338, 80432463621, 80432701975, 80432220410, 80431018938, 80429097571, 80426456325, 80423095216, 80419014261,
  80414213480, 80408692892, 80402452520, 80395492387, 80387812518, 80379412938, 80370293675, 80360454757, 80349896213, 80338618074,
  80326620371, 80313903137, 80300466406, 80286310212, 80271434590, 80255839576, 80239525208, 80222491522, 80204738557, 80186266352,
  80167074945, 80147164376, 80126534684, 80105185910, 80083118093, 80060331273, 80036825490, 80012600783, 79987657192, 79961994756,
  79935613513, 79908513502, 79880694759, 79852157320, 79822901221, 79792926495, 79762233176, 79730821295, 79698690882, 79665841966,
  79632274573, 79597988727, 79562984451, 79527261765, 79490820687, 79453661232, 79415783412, 79377187236, 79337872710, 79297839837,
  79257088616, 79215619042, 79173431105, 79130524793, 79086900088, 79042556967, 78997495402, 78951715361, 78905216804, 78857999687,
  78810063958, 78761409560, 78712036428, 78661944490, 78611133666, 78559603867, 78507354997, 78454386949, 78400699608, 78346292847,
  78291166528, 78235320503, 78178754611, 78121468677, 78063462512, 78004735912, 77945288657, 77885120509, 77824231247, 77762620669,
  77700288591, 77637234844, 77573459276, 77508961750, 77443742151, 77377800372, 77311136324, 77243749929, 77175641126, 77106809866,
  77037256114, 76966979848, 76895981058, 76824259746, 76751815925, 76678649621, 76604760870, 76530149718, 76454816222, 76378760448,
  76301982473, 76224482381, 76146260266, 76067316230, 75987650383, 75907262842, 75826153733, 75744323187, 75661771342, 75578498343,
  75494504340, 75409789490, 75324353953, 75238197895, 75151321486, 75063724900, 74975408315, 74886371913, 74796615884, 74706140429,
  74614945752, 74523032057, 74430399550, 74337048437, 74242978925, 74148191219, 74052685524, 73956462050, 73859521005, 73761862595,
  73663487023, 73564394491, 73464585196, 73364059332, 73262817091, 73160858660, 73058184222, 72954793956, 72850688034, 72745866625,
  72640329891, 72534077989, 72427111068, 72319429274, 72211032746, 72101921615, 71992096004, 71881556026, 71770301786, 71658333378,
  71545650888, 71432254390, 71318143946, 71203319608, 71087781417, 70971529400, 70854563571, 70736883931, 70618490468, 70499383156,
  70379561952, 70259026799, 70137777623, 70015814332, 69893136817, 69769744951, 69645638588, 69520817562, 69395281688, 69269030758,
  69142064543, 69014382791, 68885985227, 68756871551, 68627041437, 68496494533, 68365230460, 68233248809, 68100549143, 67967130993,
  67832993859, 67698137208, 67562560470, 67426263039, 67289244270, 67151503479, 67013039938, 66873852877, 66733941478, 66593304876,
  66451942155, 66309852343, 66167034411, 66023487271, 65879209769, 65734200682, 65588458714, 65441982491, 65294770554, 65146821351,
  64998133232, 64848704435, 64698533078, 64547617145, 64395954467, 64243542699, 64090379286, 63936466351, 63781806062, 63626400468,
  63470251454, 63313360953, 63155730861, 62997363757, 62838260860, 62678423995, 62517854953, 62356555485, 62194527306, 62031772093,
  61868291486, 61704087088, 61539160419, 61373513007, 61207146341, 61040061875, 60872261023, 60703745162, 60534515582, 60364573585,
  60193920433, 60022557351, 59850485524, 59677706049, 59504220034, 59330028548, 59155132621, 58979533243, 58803231365, 58626227898,
  58448523711, 58270119582, 58091016300, 57911214613, 57730715230, 57549518815, 57367625993, 57185038021, 57001756672, 56817782310,
  56633115371, 56447756132, 56261704825, 56074961755, 55887527063, 55699400844, 55510583878, 55321076161, 55130877641, 54939988218,
  54748407744, 54556136021, 54363172801, 54169517918, 53975171021, 53780131707, 53584399519, 53387974085, 53190854839, 52993041160,
  52794532512, 52595328158, 52395427744, 52194830558, 51993535677, 51791542116, 51588848825, 51385454690, 51181358690, 50976559576,
  50771056027, 50564846653, 50357929991, 50150304675, 49941969089, 49732921537, 49523160243, 49312683613, 49101489839, 48889576625,
  48676942005, 48463583824, 48249499658, 48034687301, 47819144100, 47602867696, 47385855176, 47168103812, 46949610675, 46730372699,
  46510386720, 46289649410, 46068157272, 45845906690, 45622893894, 45399114954, 45174565788, 44949242098, 44723139586, 44496253564,
  44268579132, 44040111173, 43810844332, 43580773002, 43349891314, 43118193108, 42885671922, 42652320965, 42418133179, 42183101008,
  41947216477, 41710471159, 41472856125, 41234361894, 40994978378, 40754694809, 40513499689, 40271380600, 40028324135, 39784315744,
  39539339531, 39293378009, 39046411737, 38798418871, 38549374500, 38299248927, 38048647706, 37797578759, 37546028707, 37293978566,
  37041436277, 36788398959, 36534957308, 36280937023, 36026418391, 35771398399, 35515873995, 35259842083, 35003299526, 34746243141,
  34488669703, 34230570036, 33971946728, 33712796411, 33453115667, 33192901029, 32932148978, 32670849751, 32409005921, 32146613807,
  31883669683, 31620169741, 31356103658, 31091473995, 30826276786, 30560507977, 30294163459, 30027239057, 29759730527, 29491633553,
  29222936822, 28953642806, 28683746967, 28413244686, 28142131263, 27870401917, 27598139554, 27325412552, 27052039573, 26778030229,
  26503364241, 26228036109, 25952055619, 25675401684, 25398068511, 25120145216, 24841530607, 24562218503, 24282202628, 24001476544,
  23720033696, 23437867407, 23154987974, 22871371234, 22587010066, 22301897154, 22016043053, 21729422082, 21442026452, 21153866871,
  20864916401, 20575224235, 20284743514, 19993445982, 19701322634, 19408364192, 19114561160, 18819924648, 18524423745, 18228048169,
  17930787380, 17632630497, 17333588832, 17033628371, 16732737257, 16430903302, 16128148248, 15824442945, 15519722010, 15214025991,
  14907328416, 14599592170, 14290843112, 13981021082, 13670161504, 13358189983, 13045127720, 12730945923, 12415623769, 12099145348,
  11781486387, 11462621409, 11142531517, 10821193076, 10498581586, 10174673323, 9849435976, 9522865509, 9194906591, 8865527393,
  8534694357, 8202371749, 7868521374, 7533103452, 7196074428, 6857388877, 6516997460, 6174858731, 5830900826, 5485061947,
  5137275065, 4787466658, 4435556037, 4081454777, 3725064316, 3366279094, 3004968016, 2640990117, 2274183295, 1904357964,
  1531291603, 1154712552, 774289033, 389600579, 0]

private def eVec130 : List Nat :=
[0, 4132608, 8261176, 12385661, 16506021, 20622214, 24734197, 28841927, 32945362, 37044461,
  41139180, 45229479, 49315315, 53396646, 57473431, 61545628, 65613196, 69676093, 73734277, 77787708,
  81836344, 85880145, 89919069, 93953075, 97982123, 102006172, 106025182, 110039111, 114047920, 118051568,
  122050015, 126043221, 130031145, 134013749, 137990992, 141962835, 145929237, 149890159, 153845563, 157795408,
  161739656, 165678267, 169611202, 173538423, 177459890, 181375565, 185285410, 189189385, 193087452, 196979574,
  200865712, 204745827, 208619883, 212487840, 216349662, 220205310, 224054748, 227897937, 231734840, 235565420,
  239389640, 243207463, 247018852, 250823770, 254622181, 258414048, 262199334, 265978003, 269750018, 273515345,
  277273946, 281025786, 284770829, 288509039, 292240380, 295964818, 299682316, 303392840, 307096355, 310792824,
  314482214, 318164490, 321839617, 325507560, 329168284, 332821757, 336467943, 340106808, 343738318, 347362440,
  350979139, 354588382, 358190135, 361784366, 365371040, 368950125, 372521587, 376085394, 379641512, 383189909,
  386730553, 390263411, 393788450, 397305638, 400814944, 404316335, 407809779, 411295245, 414772701, 418242115,
  421703456, 425156693, 428601795, 432038731, 435467469, 438887979, 442300230, 445704193, 449099835, 452487128,
  455866040, 459236542, 462598605, 465952197, 469297290, 472633854, 475961859, 479281277, 482592078, 485894232,
  489187712, 492472488, 495748532, 499015815, 502274309, 505523985, 508764815, 511996772, 515219827, 518433952,
  521639120, 524835304, 528022476, 531200608, 534369674, 537529647, 540680499, 543822204, 546954736, 550078067,
  553192172, 556297024, 559392598, 562478866, 565555804, 568623386, 571681585, 574730377, 577769737, 580799638,
  583820057, 586830967, 589832345, 592824166, 595806404, 598779037, 601742038, 604695385, 607639054, 610573020,
  613497259, 616411749, 619316465, 622211385, 625096485, 627971741, 630837132, 633692634, 636538224, 639373881,
  642199581, 645015303, 647821024, 650616722, 653402375, 656177962, 658943461, 661698851, 664444110, 667179217,
  669904151, 672618891, 675323416, 678017706, 680701740, 683375497, 686038958, 688692102, 691334910, 693967361,
  696589436, 699201116, 701802380, 704393209, 706973585, 709543489, 712102900, 714651802, 717190174, 719717999,
  722235259, 724741934, 727238007, 729723461, 732198276, 734662436, 737115924, 739558720, 741990810, 744412175,
  746822798, 749222662, 751611752, 753990050, 756357539, 758714204, 761060029, 763394997, 765719093, 768032301,
  770334604, 772625989, 774906439, 777175939, 779434475, 781682031, 783918593, 786144146, 788358675, 790562166,
  792754605, 794935979, 797106272, 799265471, 801413563, 803550534, 805676371, 807791060, 809894588, 811986943,
  814068111, 816138080, 818196837, 820244371, 822280668, 824305716, 826319504, 828322020, 830313252, 832293188,
  834261817, 836219128, 838165110, 840099751, 842023041, 843934968, 845835523, 847724695, 849602474, 851468849,
  853323810, 855167348, 856999452, 858820114, 860629323, 862427071, 864213347, 865988143, 867751451, 869503261,
  871243564, 872972352, 874689617, 876395351, 878089545, 879772191, 881443282, 883102810, 884750767, 886387146,
  888011939, 889625141, 891226742, 892816738, 894395120, 895961882, 897517019, 899060522, 900592388, 902112608,
  903621178, 905118092, 906603344, 908076928, 909538839, 910989073, 912427623, 913854485, 915269654, 916673125,
  918064895, 919444958, 920813310, 922169947, 923514865, 924848060, 926169528, 927479266, 928777271, 930063539,
  931338066, 932600851, 933851889, 935091178, 936318716, 937534499, 938738526, 939930794, 941111302, 942280046,
  943437026, 944582240, 945715685, 946837362, 947947267, 949045401, 950131761, 951206348, 952269160, 953320198,
  954359459, 955386944, 956402653, 957406586, 958398742, 959379123, 960347727, 961304556, 962249610, 963182890,
  964104396, 965014130, 965912093, 966798286, 967672711, 968535368, 969386260, 970225388, 971052754, 971868361,
  972672209, 973464303, 974244644, 975013234, 975770077, 976515175, 977248532, 977970149, 978680031, 979378181,
  980064603, 980739299, 981402274, 982053531, 982693075, 983320910, 983937040, 984541469, 985134201, 985715243,
  986284597, 986842270, 987388266, 987922590, 988445248, 988956245, 989455587, 989943278, 990419326, 990883736,
  991336514, 991777666, 992207198, 992625118, 993031430, 993426143, 993809263, 994180796, 994540750, 994889132,
  995225950, 995551210, 995864920, 996167088, 996457722, 996736829, 997004417, 997260495, 997505071, 997738153,
  997959750, 998169869, 998368521, 998555714, 998731456, 998895758, 999048627, 999190073, 999320107, 999438736,
  999545971, 999641822, 999726299, 999799411, 999861168, 999911581, 999950661, 999978417, 999994859, 1000000000,
  999993849, 999976417, 999947716, 999907756, 999856549, 999794105, 999720438, 999635557, 999539474, 999432202,
  999313753, 999184138, 999043369, 998891459, 998728420, 998554265, 998369007, 998172657, 997965229, 997746736,
  997517191, 997276607, 997024997, 996762376, 996488756, 996204151, 995908575, 995602042, 995284566, 994956161,
  994616841, 994266622, 993905516, 993533539, 993150706, 992757032, 992352531, 991937218, 991511109, 991074220,
  990626565, 990168160, 989699020, 989219162, 988728602, 988227354, 987715437, 987192865, 986659655, 986115823,
  985561387, 984996362, 984420765, 983834614, 983237925, 982630715, 982013002, 981384803, 980746135, 980097016,
  979437463, 978767494, 978087127, 977396380, 976695270, 975983816, 975262037, 974529950, 973787573, 973034926,
  972272026, 971498893, 970715546, 969922002, 969118282, 968304403, 967480387, 966646250, 965802014, 964947696,
  964083318, 963208898, 962324456, 961430011, 960525584, 959611195, 958686863, 957752609, 956808452, 955854414,
  954890514, 953916772, 952933210, 951939847, 950936704, 949923803, 948901163, 947868806, 946826752, 945775023,
  944713639, 943642622, 942561993, 941471773, 940371983, 939262645, 938143781, 937015411, 935877557, 934730241,
  933573485, 932407310, 931231738, 930046791, 928852492, 927648861, 926435921, 925213694, 923982202, 922741467,
  921491513, 920232360, 918964031, 917686549, 916399936, 915104214, 913799406, 912485535, 911162624, 909830695,
  908489771, 907139876, 905781033, 904413266, 903036599, 901651055, 900256660, 898853436, 897441409, 896020603,
  894591043, 893152754, 891705761, 890250088, 888785761, 887312806, 885831249, 884341113, 882842426, 881335214,
  879819501, 878295315, 876762682, 875221627, 873672177, 872114359, 870548199, 868973723, 867390959, 865799933,
  864200673, 862593204, 860977555, 859353752, 857721822, 856081792, 854433691, 852777545, 851113381, 849441228,
  847761112, 846073061, 844377103, 842673265, 840961576, 839242062, 837514752, 835779673, 834036854, 832286321,
  830528104, 828762230, 826988726, 825207622, 823418944, 821622722, 819818982, 818007753, 816189064, 814362941,
  812529414, 810688510, 808840257, 806984684, 805121819, 803251689, 801374323, 799489749, 797597995, 795699090,
  793793060, 791879935, 789959742, 788032509, 786098265, 784157037, 782208854, 780253743, 778291733, 776322851,
  774347125, 772364584, 770375255, 768379165, 766376344, 764366818, 762350615, 760327764, 758298291, 756262225,
  754219593, 752170423, 750114742, 748052578, 745983958, 743908910, 741827461, 739739639, 737645471, 735544984,
  733438206, 731325163, 729205883, 727080393, 724948720, 722810891, 720666932, 718516872, 716360737, 714198552,
  712030347, 709856146, 707675977, 705489866, 703297840, 701099925, 698896147, 696686534, 694471111, 692249904,
  690022941, 687790246, 685551846, 683307767, 681058035, 678802675, 676541714, 674275195, 672003160, 669725652,
  667442713, 665154385, 662860708, 660561725, 658257477, 655948002, 653633343, 651313538, 648988628, 646658651,
  644323646, 641983653, 639638710, 637288854, 634934123, 632574556, 630210188, 627841058, 625467201, 623088655,
  620705454, 618317636, 615925234, 613528286, 611126825, 608720887, 606310506, 603895715, 601476550, 599053043,
  596625228, 594193139, 591756807, 589316266, 586871548, 584422685, 581969709, 579512652, 577051544, 574586419,
  572117305, 569644234, 567167236, 564686342, 562201581, 559712983, 557220578, 554724395, 552224463, 549720811,
  547213467, 544702461, 542187819, 539669570, 537147742, 534622363, 532093459, 529561058, 527025186, 524485871,
  521943138, 519397015, 516847527, 514294700, 511738560, 509179132, 506616441, 504050513, 501481373, 498909045,
  496333553, 493754923, 491173178, 488588342, 486000439, 483409493, 480815527, 478218564, 475618627, 473015739,
  470409924, 467801202, 465189597, 462575132, 459957827, 457337704, 454714787, 452089095, 449460650, 446829474,
  444195587, 441559011, 438919765, 436277871, 433633349, 430986219, 428336502, 425684216, 423029382, 420372020,
  417712148, 415049787, 412384954, 409717671, 407047954, 404375824, 401701297, 399024394, 396345132, 393663529,
  390979604, 388293374, 385604856, 382914070, 380221031, 377525758, 374828267, 372128575, 369426700, 366722659,
  364016467, 361308142, 358597700, 355885157, 353170529, 350453833, 347737137, 345020441, 342303745, 339587049,
  336870353, 334153657, 331436961, 328720265, 326003569, 323286873, 320570177, 317853481, 315136785, 312420089,
  309703393, 306986697, 304270001, 301553305, 298836609, 296119913, 293403217, 290686521, 287969825, 285253129,
  282536433, 279819737, 277103041, 274386345, 271669649, 268952953, 266236257, 263519561, 260802865, 258086169,
  255369473, 252652777, 249936081, 247219385, 244502689, 241785993, 239069297, 236352601, 233635905, 230919209,
  228202513, 225485817, 222769121, 220052425, 217335729, 214619033, 211902337, 209185641, 206468945, 203752249,
  201035553, 198318857, 195602161, 192885465, 190168769, 187452073, 184735377, 182018681, 179301985, 176585289,
  173868593, 171151897, 168435201, 165718505, 163001809, 160285113, 157568417, 154851721, 152135025, 149418329,
  146701633, 143984937, 141268241, 138551545, 135834849, 133118153, 130401456, 127684759, 124968062, 122251365,
  119534668, 116817971, 114101274, 111384577, 108667880, 105951183, 103234486, 100517789, 97801092, 95084395,
  92367698, 89651001, 86934304, 84217607, 81500910, 78784213, 76067516, 73350819, 70634122, 67917425,
  65200728, 62484031, 59767334, 57050637, 54333940, 51617243, 48900546, 46183849, 43467152, 40750455,
  38033758, 35317061, 32600364, 29883667, 27166970, 24450273, 21733576, 19016879, 16300182, 13583485,
  10866788, 8150091, 5433394, 2716697, 0]

private def u130 : List Nat :=
[0, 339851057, 678982608, 1017394653, 1355087193, 1692060229, 2028313759, 2363847784, 2698662304, 3032757319,
  3366132829, 3698788833, 4030725332, 4361942326, 4692439814, 5022217798, 5351276276, 5679615248, 6007234715, 6334134677,
  6660315134, 6985776085, 7310517530, 7634539470, 7957841905, 8280424835, 8602288259, 8923432177, 9243856590, 9563561497,
  9882546900, 10200812796, 10518359187, 10835186072, 11151293452, 11466681327, 11781349696, 12095298559, 12408527917, 12721037769,
  13032828117, 13343898958, 13654250294, 13963882124, 14272794449, 14580987270, 14888460584, 15195214393, 15501248696, 15806563494,
  16111158788, 16415034576, 16718190858, 17020627635, 17322344907, 17623342675, 17923620937, 18223179694, 18522018946, 18820138693,
  19117538935, 19414219673, 19710180905, 20005422632, 20299944855, 20593747573, 20886830787, 21179194496, 21470838700, 21761763400,
  22051968595, 22341454287, 22630220473, 22918267155, 23205594332, 23492202005, 23778090174, 24063258840, 24347708000, 24631437656,
  24914447808, 25196738456, 25478309601, 25759161241, 26039293377, 26318706009, 26597399137, 26875372761, 27152626880, 27429161495,
  27704976606, 27980072213, 28254448316, 28528104916, 28801042011, 29073259602, 29344757688, 29615536270, 29885595348, 30154934923,
  30423554992, 30691455557, 30958636617, 31225098173, 31490840225, 31755862772, 32020165814, 32283749351, 32546613383, 32808757910,
  33070182933, 33330888450, 33590874462, 33850140968, 34108687969, 34366515465, 34623623456, 34880011940, 35135680919, 35390630392,
  35644860359, 35898370820, 36151161776, 36403233224, 36654585166, 36905217602, 37155130531, 37404323953, 37652797870, 37900552279,
  38147587181, 38393902576, 38639498464, 38884374845, 39128531720, 39371969086, 39614686945, 39856685297, 40097964141, 40338523478,
  40578363308, 40817483630, 41055884444, 41293565751, 41530527550, 41766769842, 42002292627, 42237095904, 42471179673, 42704543935,
  42937188690, 43169113937, 43400319677, 43630805911, 43860572637, 44089619856, 44317947568, 44545555774, 44772444473, 44998613667,
  45224063354, 45448793535, 45672804210, 45896095379, 46118667043, 46340519202, 46561651857, 46782065006, 47001758650, 47220732790,
  47438987426, 47656522558, 47873338187, 48089434314, 48304810937, 48519468057, 48733405674, 48946623789, 49159122402, 49370901514,
  49581961125, 49792301234, 50001921842, 50210822949, 50419004556, 50626466663, 50833209270, 51039232378, 51244535985, 51449120092,
  51652984700, 51856129808, 52058555417, 52260261527, 52461248139, 52661515251, 52861062864, 53059890978, 53257999593, 53455388708,
  53652058324, 53848008441, 54043239059, 54237750177, 54431541795, 54624613913, 54816966531, 55008599648, 55199513265, 55389707381,
  55579181996, 55767937109, 55955972720, 56143288828, 56329885433, 56515762535, 56700920134, 56885358228, 57069076819, 57252075904,
  57434355483, 57615915556, 57796756123, 57976877183, 58156278735, 58334960779, 58512923315, 58690166341, 58866689857, 59042493863,
  59217578358, 59391943341, 59565588812, 59738514771, 59910721216, 60082208149, 60252975567, 60423023470, 60592351858, 60760960731,
  60928850088, 61096019928, 61262470251, 61428201057, 61593212347, 61757504118, 61921076371, 62083929106, 62246062322, 62407476020,
  62568170199, 62728144859, 62887400000, 63045935624, 63203751728, 63360848313, 63517225380, 63672882928, 63827820958, 63982039471,
  64135538466, 64288317944, 64440377906, 64591718353, 64742339284, 64892240700, 65041422602, 65189884991, 65337627867, 65484651232,
  65630955086, 65776539430, 65921404266, 66065549594, 66208975417, 66351681734, 66493668547, 66634935857, 66775483666, 66915311975,
  67054420785, 67192810098, 67330479915, 67467430238, 67603661068, 67739172407, 67873964257, 68008036618, 68141389492, 68274022881,
  68405936787, 68537131211, 68667606154, 68797361618, 68926397605, 69054714115, 69182311150, 69309188712, 69435346802, 69560785419,
  69685504566, 69809504243, 69932784450, 70055345188, 70177186458, 70298308260, 70418710593, 70538393458, 70657356855, 70775600783,
  70893125241, 71009930229, 71126015746, 71241381790, 71356028360, 71469955455, 71583163073, 71695651213, 71807419872, 71918469049,
  72028798741, 72138408946, 72247299662, 72355470886, 72462922616, 72569654848, 72675667580, 72780960809, 72885534533, 72989388747,
  73092523449, 73194938635, 73296634302, 73397610447, 73497867067, 73597404158, 73696221717, 73794319741, 73891698227, 73988357171,
  74084296570, 74179516421, 74274016721, 74367797467, 74460858656, 74553200286, 74644822354, 74735724857, 74825907792, 74915371158,
  75004114952, 75092139172, 75179443817, 75266028885, 75351894374, 75437040284, 75521466613, 75605173361, 75688160527, 75770428110,
  75851976111, 75932804529, 76012913365, 76092302620, 76170972295, 76248922391, 76326152909, 76402663851, 76478455219, 76553527015,
  76627879243, 76701511903, 76774425000, 76846618537, 76918092518, 76988846946, 77058881826, 77128197163, 77196792961, 77264669225,
  77331825961, 77398263174, 77463980870, 77528979055, 77593257735, 77656816917, 77719656607, 77781776812, 77843177540, 77903858797,
  77963820592, 78023062931, 78081585823, 78139389275, 78196473295, 78252837891, 78308483071, 78363408844, 78417615217, 78471102199,
  78523869797, 78575918020, 78627246875, 78677856370, 78727746513, 78776917311, 78825368771, 78873100900, 78920113704, 78966407190,
  79011981364, 79056836231, 79100971796, 79144388063, 79187085036, 79229062719, 79270321113, 79310860221, 79350680043, 79389780579,
  79428161828, 79465823788, 79502766456, 79538989827, 79574493896, 79609278656, 79643344097, 79676690210, 79709316982, 79741224400,
  79772412449, 79802881113, 79832630373, 79861660212, 79889970609, 79917561545, 79944432998, 79970584948, 79996017372, 80020730248,
  80044723554, 80067997267, 80090551365, 80112385825, 80133500625, 80153895744, 80173571159, 80192526850, 80210762796, 80228278977,
  80245075374, 80261151968, 80276508741, 80291145677, 80305062759, 80318259972, 80330737303, 80342494738, 80353532265, 80363849874,
  80373447555, 80382325300, 80390483102, 80397920956, 80404638856, 80410636800, 80415914786, 80420472814, 80424310885, 80427429001,
  80429827167, 80431505388, 80432463671, 80432702025, 80432220460, 80431018988, 80429097621, 80426456375, 80423095266, 80419014311,
  80414213530, 80408692942, 80402452570, 80395492437, 80387812568, 80379412988, 80370293725, 80360454807, 80349896263, 80338618124,
  80326620420, 80313903186, 80300466455, 80286310261, 80271434639, 80255839625, 80239525257, 80222491571, 80204738606, 80186266401,
  80167074994, 80147164425, 80126534733, 80105185959, 80083118142, 80060331322, 80036825539, 80012600832, 79987657241, 79961994805,
  79935613562, 79908513551, 79880694808, 79852157369, 79822901270, 79792926543, 79762233224, 79730821343, 79698690930, 79665842014,
  79632274621, 79597988775, 79562984499, 79527261813, 79490820735, 79453661280, 79415783460, 79377187284, 79337872758, 79297839885,
  79257088664, 79215619090, 79173431153, 79130524841, 79086900136, 79042557014, 78997495449, 78951715408, 78905216851, 78857999734,
  78810064005, 78761409607, 78712036475, 78661944537, 78611133713, 78559603914, 78507355044, 78454386996, 78400699655, 78346292894,
  78291166575, 78235320550, 78178754657, 78121468723, 78063462558, 78004735958, 77945288703, 77885120555, 77824231293, 77762620715,
  77700288637, 77637234890, 77573459322, 77508961796, 77443742197, 77377800418, 77311136370, 77243749974, 77175641171, 77106809911,
  77037256159, 76966979893, 76895981103, 76824259791, 76751815970, 76678649666, 76604760915, 76530149763, 76454816267, 76378760493,
  76301982517, 76224482425, 76146260310, 76067316274, 75987650427, 75907262886, 75826153777, 75744323231, 75661771386, 75578498387,
  75494504384, 75409789534, 75324353997, 75238197938, 75151321529, 75063724943, 74975408358, 74886371956, 74796615927, 74706140472,
  74614945795, 74523032100, 74430399593, 74337048480, 74242978968, 74148191261, 74052685566, 73956462092, 73859521047, 73761862637,
  73663487065, 73564394533, 73464585238, 73364059374, 73262817133, 73160858702, 73058184263, 72954793997, 72850688075, 72745866666,
  72640329932, 72534078030, 72427111109, 72319429315, 72211032787, 72101921656, 71992096045, 71881556066, 71770301826, 71658333418,
  71545650928, 71432254430, 71318143986, 71203319648, 71087781457, 70971529440, 70854563611, 70736883971, 70618490507, 70499383195,
  70379561991, 70259026838, 70137777662, 70015814371, 69893136856, 69769744990, 69645638627, 69520817601, 69395281726, 69269030796,
  69142064581, 69014382829, 68885985265, 68756871589, 68627041475, 68496494571, 68365230498, 68233248846, 68100549180, 67967131030,
  67832993896, 67698137245, 67562560507, 67426263076, 67289244307, 67151503516, 67013039975, 66873852913, 66733941514, 66593304912,
  66451942191, 66309852379, 66167034447, 66023487307, 65879209805, 65734200718, 65588458749, 65441982526, 65294770589, 65146821386,
  64998133267, 64848704470, 64698533113, 64547617180, 64395954502, 64243542733, 64090379320, 63936466385, 63781806096, 63626400502,
  63470251488, 63313360987, 63155730895, 62997363791, 62838260893, 62678424028, 62517854986, 62356555518, 62194527339, 62031772126,
  61868291519, 61704087121, 61539160451, 61373513039, 61207146373, 61040061907, 60872261055, 60703745194, 60534515614, 60364573617,
  60193920465, 60022557382, 59850485555, 59677706080, 59504220065, 59330028579, 59155132652, 58979533274, 58803231396, 58626227928,
  58448523741, 58270119612, 58091016330, 57911214643, 57730715260, 57549518845, 57367626023, 57185038050, 57001756701, 56817782339,
  56633115400, 56447756161, 56261704854, 56074961784, 55887527092, 55699400872, 55510583906, 55321076189, 55130877669, 54939988246,
  54748407772, 54556136049, 54363172829, 54169517945, 53975171048, 53780131734, 53584399546, 53387974112, 53190854866, 52993041187,
  52794532539, 52595328184, 52395427770, 52194830584, 51993535703, 51791542142, 51588848851, 51385454716, 51181358716, 50976559601,
  50771056052, 50564846678, 50357930016, 50150304700, 49941969114, 49732921562, 49523160268, 49312683637, 49101489863, 48889576649,
  48676942029, 48463583848, 48249499682, 48034687325, 47819144123, 47602867719, 47385855199, 47168103835, 46949610698, 46730372722,
  46510386743, 46289649433, 46068157294, 45845906712, 45622893916, 45399114976, 45174565810, 44949242120, 44723139608, 44496253586,
  44268579153, 44040111194, 43810844353, 43580773023, 43349891335, 43118193129, 42885671943, 42652320985, 42418133199, 42183101028,
  41947216497, 41710471179, 41472856145, 41234361914, 40994978398, 40754694828, 40513499708, 40271380619, 40028324154, 39784315763,
  39539339550, 39293378028, 39046411755, 38798418889, 38549374518, 38299248945, 38048647724, 37797578777, 37546028725, 37293978583,
  37041436294, 36788398976, 36534957325, 36280937040, 36026418408, 35771398416, 35515874012, 35259842099, 35003299542, 34746243157,
  34488669719, 34230570052, 33971946744, 33712796427, 33453115682, 33192901044, 32932148993, 32670849766, 32409005936, 32146613822,
  31883669698, 31620169755, 31356103672, 31091474009, 30826276800, 30560507991, 30294163473, 30027239071, 29759730541, 29491633566,
  29222936835, 28953642819, 28683746980, 28413244699, 28142131276, 27870401930, 27598139566, 27325412564, 27052039585, 26778030241,
  26503364253, 26228036121, 25952055631, 25675401696, 25398068522, 25120145227, 24841530618, 24562218514, 24282202639, 24001476555,
  23720033707, 23437867417, 23154987984, 22871371244, 22587010076, 22301897164, 22016043063, 21729422092, 21442026461, 21153866880,
  20864916410, 20575224244, 20284743523, 19993445991, 19701322643, 19408364201, 19114561168, 18819924656, 18524423753, 18228048177,
  17930787388, 17632630505, 17333588840, 17033628378, 16732737264, 16430903309, 16128148255, 15824442952, 15519722017, 15214025998,
  14907328422, 14599592176, 14290843118, 13981021088, 13670161510, 13358189989, 13045127726, 12730945929, 12415623774, 12099145353,
  11781486392, 11462621414, 11142531522, 10821193081, 10498581591, 10174673327, 9849435980, 9522865513, 9194906595, 8865527397,
  8534694361, 8202371753, 7868521377, 7533103455, 7196074431, 6857388880, 6516997463, 6174858734, 5830900829, 5485061950,
  5137275067, 4787466660, 4435556039, 4081454779, 3725064318, 3366279096, 3004968018, 2640990118, 2274183296, 1904357965,
  1531291604, 1154712553, 774289034, 389600580, 0]

private def c169_out : List Nat :=
[0, 329739209, 658818746, 987238256, 1314997388, 1642095793, 1968533122, 2294309030, 2619423173, 2943875209,
  3267664799, 3590791605, 3913255291, 4235055524, 4556191972, 4876664306, 5196472198, 5515615322, 5834093354, 6151905972,
  6469052856, 6785533688, 7101348152, 7416495934, 7730976721, 8044790202, 8357936068, 8670414013, 8982223731, 9293364919,
  9603837275, 9913640499, 10222774294, 10531238363, 10839032411, 11146156146, 11452609277, 11758391514, 12063502570, 12367942159,
  12671709997, 12974805801, 13277229290, 13578980185, 13880058209, 14180463085, 14480194539, 14779252299, 15077636094, 15375345654,
  15672380711, 15968740999, 16264426253, 16559436210, 16853770609, 17147429189, 17440411692, 17732717861, 18024347440, 18315300176,
  18605575816, 18895174109, 19184094805, 19472337657, 19759902418, 20046788843, 20332996688, 20618525711, 20903375671, 21187546329,
  21471037447, 21753848789, 22035980119, 22317431203, 22598201810, 22878291708, 23157700667, 23436428459, 23714474858, 23991839637,
  24268522573, 24544523442, 24819842023, 25094478096, 25368431441, 25641701841, 25914289080, 26186192942, 26457413214, 26727949682,
  26997802136, 27266970366, 27535454162, 27803253317, 28070367625, 28336796881, 28602540880, 28867599420, 29131972300, 29395659319,
  29658660278, 29920974979, 30182603225, 30443544821, 30703799572, 30963367285, 31222247768, 31480440830, 31737946281, 31994763932,
  32250893596, 32506335086, 32761088217, 33015152805, 33268528666, 33521215619, 33773213482, 34024522076, 34275141222, 34525070742,
  34774310459, 35022860198, 35270719784, 35517889044, 35764367805, 36010155895, 36255253145, 36499659384, 36743374444, 36986398158,
  37228730360, 37470370884, 37711319565, 37951576240, 38191140747, 38430012924, 38668192610, 38905679646, 39142473873, 39378575134,
  39613983271, 39848698129, 40082719552, 40316047387, 40548681481, 40780621681, 41011867836, 41242419795, 41472277409, 41701440529,
  41929909007, 42157682696, 42384761450, 42611145124, 42836833574, 43061826655, 43286124226, 43509726144, 43732632268, 43954842457,
  44176356573, 44397174476, 44617296029, 44836721094, 45055449536, 45273481219, 45490816008, 45707453769, 45923394369, 46138637676,
  46353183558, 46567031884, 46780182524, 46992635349, 47204390230, 47415447039, 47625805649, 47835465934, 48044427768, 48252691026,
  48460255584, 48667121318, 48873288106, 49078755825, 49283524354, 49487593573, 49690963362, 49893633601, 50095604172, 50296874957,
  50497445839, 50697316701, 50896487428, 51094957905, 51292728017, 51489797650, 51686166692, 51881835030, 52076802553, 52271069149,
  52464634708, 52657499121, 52849662278, 53041124071, 53231884393, 53421943136, 53611300194, 53799955462, 53987908834, 54175160206,
  54361709474, 54547556534, 54732701285, 54917143624, 55100883451, 55283920664, 55466255164, 55647886852, 55828815628, 56009041395,
  56188564055, 56367383512, 56545499669, 56722912431, 56899621702, 57075627389, 57250929397, 57425527633, 57599422005, 57772612421,
  57945098789, 58116881019, 58287959020, 58458332703, 58628001979, 58796966759, 58965226956, 59132782482, 59299633250, 59465779174,
  59631220168, 59795956147, 59959987027, 60123312723, 60285933152, 60447848231, 60609057878, 60769562010, 60929360546, 61088453405,
  61246840506, 61404521769, 61561497115, 61717766465, 61873329740, 62028186862, 62182337752, 62335782334, 62488520531, 62640552266,
  62791877462, 62942496044, 63092407937, 63241613065, 63390111354, 63537902729, 63684987116, 63831364441, 63977034630, 64121997611,
  64266253311, 64409801657, 64552642576, 64694775997, 64836201848, 64976920058, 65116930555, 65256233269, 65394828129, 65532715065,
  65669894007, 65806364885, 65942127630, 66077182173, 66211528445, 66345166378, 66478095904, 66610316954, 66741829462, 66872633360,
  67002728581, 67132115059, 67260792727, 67388761520, 67516021372, 67642572218, 67768413994, 67893546635, 68017970076, 68141684255,
  68264689108, 68386984572, 68508570584, 68629447083, 68749614006, 68869071293, 68987818882, 69105856714, 69223184728, 69339802865,
  69455711065, 69570909270, 69685397422, 69799175463, 69912243336, 70024600984, 70136248351, 70247185381, 70357412019, 70466928210,
  70575733899, 70683829033, 70791213559, 70897887423, 71003850574, 71109102959, 71213644528, 71317475229, 71420595013, 71523003830,
  71624701630, 71725688365, 71825963987, 71925528448, 72024381701, 72122523699, 72219954397, 72316673748, 72412681708, 72507978232,
  72602563276, 72696436797, 72789598751, 72882049096, 72973787789, 73064814789, 73155130055, 73244733546, 73333625221, 73421805041,
  73509272966, 73596028957, 73682072975, 73767404982, 73852024940, 73935932812, 74019128560, 74101612147, 74183383536, 74264442691,
  74344789576, 74424424154, 74503346390, 74581556249, 74659053695, 74735838693, 74811911207, 74887271203, 74961918645, 75035853498,
  75109075728, 75181585299, 75253382176, 75324466323, 75394837705, 75464496287, 75533442032, 75601674904, 75669194866, 75736001881,
  75802095912, 75867476921, 75932144868, 75996099715, 76059341421, 76121869946, 76183685248, 76244787284, 76305176011, 76364851384,
  76423813357, 76482061883, 76539596914, 76596418402, 76652526298, 76707920552, 76762601115, 76816567936, 76869820965, 76922360151,
  76974185444, 77025296793, 77075694147, 77125377456, 77174346670, 77222601739, 77270142613, 77316969243, 77363081581, 77408479579,
  77453163189, 77497132365, 77540387061, 77582927232, 77624752833, 77665863821, 77706260153, 77745941787, 77784908683, 77823160801,
  77860698103, 77897520551, 77933628109, 77969020741, 78003698414, 78037661094, 78070908750, 78103441351, 78135258869, 78166361275,
  78196748542, 78226420645, 78255377560, 78283619264, 78311145736, 78337956956, 78364052906, 78389433568, 78414098926, 78438048965,
  78461283672, 78483803035, 78505607044, 78526695689, 78547068961, 78566726854, 78585669361, 78603896478, 78621408201, 78638204528,
  78654285457, 78669650988, 78684301121, 78698235857, 78711455198, 78723959148, 78735747711, 78746820891, 78757178693, 78766821124,
  78775748190, 78783959898, 78791456256, 78798237272, 78804302953, 78809653309, 78814288348, 78818208079, 78821412511, 78823901653,
  78825675513, 78826734100, 78827077422, 78826705486, 78825618300, 78823815871, 78821298205, 78818065307, 78814117181, 78809453831,
  78804075259, 78797981466, 78791172452, 78783648214, 78775408750, 78766454054, 78756784118, 78746398934, 78735298490, 78723482773,
  78710951766, 78697705451, 78683743805, 78669066804, 78653674420, 78637566622, 78620743374, 78603204638, 78584950371, 78565980525,
  78546295048, 78525893884, 78504776971, 78482944242, 78460395625, 78437131040, 78413150402, 78388453620, 78363040594, 78336911218,
  78310065377, 78282502948, 78254223799, 78225227788, 78195514763, 78165084561, 78133937007, 78102071913, 78069489078, 78036188313,
  78002169445, 77967432312, 77931976765, 77895802668, 77858909897, 77821298343, 77782967905, 77743918494, 77704150032, 77663662452,
  77622455697, 77580529720, 77537884485, 77494519965, 77450436142, 77405633008, 77360110563, 77313868816, 77266907785, 77219227494,
  77170827977, 77121709273, 77071871431, 77021314504, 76970038554, 76918043649, 76865329861, 76811897270, 76757745961, 76702876025,
  76647287557, 76590980657, 76533955429, 76476211983, 76417750432, 76358570892, 76298673483, 76238058328, 76176725554, 76114675293,
  76051907689, 75988422885, 75924221027, 75859302261, 75793666735, 75727314596, 75660245992, 75592461071, 75523959984, 75454742881,
  75384809912, 75314161224, 75242796964, 75170717275, 75097922299, 75024412175, 74950187041, 74875247030, 74799592272, 74723222895,
  74646139022, 74568340771, 74489828258, 74410601592, 74330660880, 74250006224, 74168637721, 74086555460, 74003759524, 73920249989,
  73836026925, 73751090393, 73665440447, 73579077132, 73492000483, 73404210528, 73315707286, 73226490764, 73136560959, 73045917859,
  72954561442, 72862491671, 72769708498, 72676211864, 72582001694, 72487077902, 72391440385, 72295089029, 72198023701, 72100244255,
  72001750527, 71902542336, 71802619483, 71701981752, 71600628906, 71498560689, 71395776823, 71292277010, 71188060929, 71083128235,
  70977478559, 70871111509, 70764026663, 70656223574, 70547701765, 70438460728, 70328499924, 70217818780, 70106416689, 69994293007,
  69881447052, 69767878102, 69653585391, 69538568108, 69422825395, 69306356342, 69189159984, 69071235299, 68952581204, 68833196546,
  68713080103, 68592230571, 68470646562, 68348326591, 68225269068, 68101472283, 67976934388, 67851653370, 67725630813, 67598868336,
  67471367471, 67343129628, 67214156256, 67084448778, 66954009145, 66822838265, 66690937517, 66558308253, 66424951799, 66290869454,
  66156062493, 66020532162, 65884279683, 65747306215, 65609612925, 65471200954, 65332071417, 65192225400, 65051663962, 64910388100,
  64768398818, 64625697093, 64482283874, 64338160083, 64193326574, 64047784212, 63901533834, 63754576246, 63606912226, 63458542524,
  63309467858, 63159688918, 63009206323, 62858020701, 62706132652, 62553542744, 62400251513, 62246259465, 62091567593, 61936177288,
  61780088861, 61623302677, 61465818979, 61307637977, 61148759936, 60989184996, 60828913262, 60667945365, 60506281334, 60343921160,
  60180864799, 60017112167, 59852663143, 59687517567, 59521675341, 59355136225, 59187899937, 59019966154, 58851334618, 58682004919,
  58511976605, 58341249290, 58169822430, 57997695775, 57824868800, 57651340816, 57477111084, 57302178815, 57126543169, 56950203376,
  56773158487, 56595407500, 56416949354, 56237782932, 56057907189, 55877320885, 55696022718, 55514011322, 55331285466, 55147843756,
  54963684417, 54778805926, 54593206612, 54406884594, 54219838156, 54032065235, 53843563991, 53654332153, 53464367591, 53273668016,
  53082231029, 52890054152, 52697134777, 52503470162, 52309057469, 52113893736, 51917975874, 51721300672, 51523864748, 51325664714,
  51126696876, 50926957373, 50726442169, 50525147039, 50323067558, 50120199093, 49916536778, 49712075509, 49506809920, 49300734430,
  49093843068, 48886129532, 48677587159, 48468208892, 48257987239, 48046914227, 47834981349, 47622179522, 47408498942, 47193929029,
  46978458305, 46762074241, 46544763062, 46326509470, 46107296293, 45887103972, 45665909235, 45444324957, 45222410977, 45000194541,
  44777581228, 44554569235, 44331152473, 44107333367, 43883110058, 43658480666, 43433443290, 43207991623, 42982128116, 42755850808,
  42529157718, 42302046844, 42074511640, 41846545477, 41618155397, 41389348527, 41160104256, 40930415725, 40700299481, 40469748633,
  40238765720, 40007372431, 39775532991, 39543240256, 39310496718, 39077309804, 38843667309, 38609566803, 38375005818, 38139981876,
  37904492457, 37668540116, 37432122303, 37195231265, 36957864346, 36720024134, 36481707941, 36242923686, 36003657988, 35763891859,
  35523633239, 35282879243, 35041720565, 34799982901, 34557746534, 34315008449, 34071765591, 33828014861, 33583753118, 33338977177,
  33093683809, 32847863835, 32601519840, 32354648452, 32107246250, 31859309764, 31610835470, 31361813602, 31112246730, 30862131168,
  30611463187, 30360238974, 30108448204, 29856093432, 29603170689, 29349675916, 29095605000, 28840953761, 28585717951, 28329893250,
  28073468339, 27816445686, 27558820748, 27300588901, 27041745440, 26782285578, 26522292216, 26261833727, 26000728767, 25738986942,
  25476587967, 25213526337, 24949811832, 24685423358, 24420355114, 24154696212, 23888345451, 23621296644, 23353543508, 23085079598,
  22815898351, 22545993082, 22275374080, 22004017175, 21731915237, 21459060941, 21185464832, 20911101222, 20635962311, 20360058798,
  20083363735, 19805926304, 19527699636, 19248655464, 18968784772, 18688078270, 18406526449, 18124140407, 17840889220, 17556762593,
  17271749971, 16985840460, 16699045356, 16411330629, 16122684407, 15833094484, 15542582585, 15251119542, 14958639952, 14665184344,
  14370726225, 14075228458, 13778716880, 13481131307, 13182507138, 12882769951, 12581940920, 12279991224, 11976900010, 11672651336,
  11367220894, 11060583170, 10752719230, 10443605398, 10133217131, 9821530658, 9508513620, 9194161926, 8878420190, 8561256521,
  8242637295, 7922526706, 7600886482, 7277676757, 6952853884, 6626372335, 6298182659, 5968243283, 5636482203, 5302837463,
  4967241855, 4629621653, 4289895931, 3947975988, 3603762937, 3257150828, 2908008088, 2556193155, 2201543160, 1843867493,
  1482942202, 1118493477, 750185958, 377592017, 0]

private def c170_m0 : List Nat :=
[0, 288020569, 575437047, 862249377, 1148457502, 1434061365, 1719060910, 2003456080, 2287246819, 2570433070,
  2853014778, 3134991887, 3416364341, 3697132084, 3977295061, 4256853217, 4535806497, 4814154846, 5091898210, 5369036534,
  5645569763, 5921497844, 6196820722, 6471538344, 6745650656, 7019157605, 7292059137, 7564355199, 7836045738, 8107130702,
  8377610038, 8647483694, 8916751617, 9185413756, 9453470058, 9720920473, 9987764948, 10254003433, 10519635876, 10784662227,
  11049082435, 11312896450, 11576104221, 11838705698, 12100700832, 12362089572, 12622871870, 12883047676, 13142616941, 13401579616,
  13659935653, 13917685003, 14174827618, 14431363450, 14687292451, 14942614573, 15197329769, 15451437992, 15704939195, 15957833331,
  16210120354, 16461800217, 16712872874, 16963338279, 17213196386, 17462447150, 17711090525, 17959126466, 18206554929, 18453375868,
  18699589239, 18945194998, 19190193101, 19434583503, 19678366162, 19921541033, 20164108073, 20406067240, 20647418490, 20888161780,
  21128297068, 21367824312, 21606743470, 21845054499, 22082757358, 22319852006, 22556338401, 22792216502, 23027486268, 23262147657,
  23496200630, 23729645146, 23962481164, 24194708644, 24426327547, 24657337832, 24887739460, 25117532391, 25346716586, 25575292006,
  25803258611, 26030616363, 26257365222, 26483505150, 26709036109, 26933958059, 27158270963, 27381974782, 27605069478, 27827555012,
  28049431347, 28270698445, 28491356269, 28711404780, 28930843941, 29149673715, 29367894065, 29585504953, 29802506342, 30018898196,
  30234680477, 30449853149, 30664416175, 30878369518, 31091713142, 31304447011, 31516571089, 31728085340, 31938989728, 32149284217,
  32358968771, 32568043355, 32776507934, 32984362473, 33191606936, 33398241289, 33604265497, 33809679525, 34014483339, 34218676904,
  34422260187, 34625233153, 34827595769, 35029348002, 35230489818, 35431021183, 35630942065, 35830252431, 36028952249, 36227041486,
  36424520109, 36621388087, 36817645388, 37013291981, 37208327834, 37402752917, 37596567198, 37789770647, 37982363233, 38174344927,
  38365715698, 38556475517, 38746624355, 38936162182, 39125088970, 39313404690, 39501109314, 39688202814, 39874685162, 40060556331,
  40245816294, 40430465024, 40614502494, 40797928678, 40980743550, 41162947084, 41344539255, 41525520039, 41705889410, 41885647344,
  42064793817, 42243328805, 42421252284, 42598564232, 42775264625, 42951353442, 43126830660, 43301696257, 43475950212, 43649592503,
  43822623110, 43995042013, 44166849191, 44338044624, 44508628294, 44678600180, 44847960265, 45016708529, 45184844955, 45352369525,
  45519282222, 45685583028, 45851271927, 46016348902, 46180813937, 46344667017, 46507908126, 46670537249, 46832554371, 46993959478,
  47154752556, 47314933591, 47474502569, 47633459478, 47791804304, 47949537035, 48106657659, 48263166163, 48419062536, 48574346767,
  48729018844, 48883078756, 49036526493, 49189362045, 49341585401, 49493196552, 49644195487, 49794582198, 49944356675, 50093518909,
  50242068891, 50390006613, 50537332066, 50684045242, 50830146133, 50975634730, 51120511026, 51264775013, 51408426684, 51551466030,
  51693893045, 51835707720, 51976910049, 52117500024, 52257477637, 52396842881, 52535595749, 52673736234, 52811264327, 52948180021,
  53084483309, 53220174182, 53355252633, 53489718653, 53623572234, 53756813368, 53889442045, 54021458257, 54152861994, 54283653246,
  54413832003, 54543398254, 54672351989, 54800693196, 54928421863, 55055537977, 55182041525, 55307932493, 55433210867, 55557876631,
  55681929770, 55805370267, 55928198106, 56050413269, 56172015739, 56293005498, 56413382528, 56533146810, 56652298327, 56770837060,
  56888762990, 57006076098, 57122776367, 57238863777, 57354338311, 57469199950, 57583448676, 57697084471, 57810107318, 57922517200,
  58034314099, 58145497999, 58256068884, 58366026738, 58475371546, 58584103293, 58692221965, 58799727548, 58906620029, 59012899396,
  59118565636, 59223618738, 59328058691, 59431885485, 59535099111, 59637699560, 59739686824, 59841060897, 59941821771, 60041969441,
  60141503902, 60240425151, 60338733184, 60436427998, 60533509592, 60629977965, 60725833118, 60821075051, 60915703767, 61009719268,
  61103121557, 61195910639, 61288086520, 61379649206, 61470598704, 61560935022, 61650658170, 61739768157, 61828264994, 61916148692,
  62003419265, 62090076725, 62176121087, 62261552367, 62346370580, 62430575743, 62514167875, 62597146993, 62679513118, 62761266270,
  62842406470, 62922933740, 63002848103, 63082149582, 63160838202, 63238913988, 63316376966, 63393227163, 63469464605, 63545089321,
  63620101340, 63694500691, 63768287404, 63841461511, 63914023042, 63985972030, 64057308508, 64128032508, 64198144065, 64267643212,
  64336529985, 64404804419, 64472466550, 64539516413, 64605954045, 64671779483, 64736992764, 64801593926, 64865583006, 64928960042,
  64991725071, 65053878132, 65115419263, 65176348502, 65236665887, 65296371456, 65355465247, 65413947298, 65471817647, 65529076332,
  65585723389, 65641758856, 65697182769, 65751995164, 65806196077, 65859785543, 65912763596, 65965130270, 66016885599, 66068029614,
  66118562348, 66168483831, 66217794092, 66266493161, 66314581065, 66362057831, 66408923483, 66455178046, 66500821542, 66545853993,
  66590275417, 66634085833, 66677285257, 66719873704, 66761851185, 66803217712, 66843973293, 66884117934, 66923651640, 66962574411,
  67000886247, 67038587145, 67075677099, 67112156099, 67148024133, 67183281187, 67217927241, 67251962275, 67285386262, 67318199174,
  67350400978, 67381991637, 67412971110, 67443339351, 67473096310, 67502241932, 67530776157, 67558698920, 67586010149, 67612709768,
  67638797693, 67664273835, 67689138097, 67713390376, 67737030560, 67760058529, 67782474155, 67804277300, 67825467834, 67846045639,
  67866010605, 67885362637, 67904101646, 67922227554, 67939740289, 67956639788, 67972925996, 67988598866, 68003658358, 68018104440,
  68031937088, 68045156283, 68057762015, 68069754280, 68081133081, 68091898427, 68102050333, 68111588822, 68120513922, 68128825666,
  68136524094, 68143609252, 68150081190, 68155939966, 68161185642, 68165818286, 68169837970, 68173244771, 68176038771, 68178220056,
  68179788716, 68180744846, 68181088545, 68180819915, 68179939062, 68178446096, 68176341131, 68173624284, 68170295674, 68166355426,
  68161803666, 68156640523, 68150866130, 68144480620, 68137484133, 68129876808, 68121658787, 68112830214, 68103391234, 68093341995,
  68082682645, 68071413336, 68059534219, 68047045448, 68033947177, 68020239562, 68005922758, 67990996923, 67975462215, 67959318792,
  67942566812, 67925206433, 67907237814, 67888661114, 67869476491, 67849684102, 67829284105, 67808276657, 67786661913, 67764440029,
  67741611158, 67718175454, 67694133068, 67669484149, 67644228846, 67618367305, 67591899671, 67564826086, 67537146694, 67508861641,
  67479971070, 67450475122, 67420373934, 67389667640, 67358356370, 67326440251, 67293919405, 67260793953, 67227064012, 67192729695,
  67157791109, 67122248357, 67086101536, 67049350739, 67011996053, 66974037560, 66935475335, 66896309449, 66856539965, 66816166941,
  66775190429, 66733610473, 66691427112, 66648640378, 66605250297, 66561256887, 66516660158, 66471460112, 66425656744, 66379250038,
  66332239972, 66284626514, 66236409621, 66187589243, 66138165318, 66088137777, 66037506538, 65986271508, 65934432586, 65881989659,
  65828942601, 65775291276, 65721035533, 65666175211, 65610710134, 65554640113, 65497964946, 65440684417, 65382798293, 65324306329,
  65265208262, 65205503814, 65145192691, 65084274580, 65022749152, 64960616058, 64897874931, 64834525385, 64770567012, 64705999384,
  64640822052, 64575034544, 64508636364, 64441626990, 64374005877, 64305772451, 64236926111, 64167466227, 64097392138, 64026703152,
  63955398543, 63883477550, 63810939374, 63737783178, 63664008082, 63589613162, 63514597448, 63438959919, 63362699500, 63285815058,
  63208305396, 63130169249, 63051405275, 62972012049, 62891988050, 62811331648, 62730041082, 62648117801, 62565563235, 62482379158,
  62398567494, 62314129601, 62229066817, 62143380436, 62057071761, 61970142074, 61882592639, 61794424702, 61705639464, 61616238134,
  61526221902, 61435591939, 61344349398, 61252495386, 61160030965, 61066957232, 60973275319, 60878986231, 60784090926, 60688590455,
  60592485820, 60495778034, 60398468231, 60300557328, 60202046194, 60102935709, 60003226789, 59902920275, 59802016989, 59700517731,
  59598423285, 59495734413, 59392451889, 59288576467, 59184108851, 59079049725, 58973399784, 58867159704, 58760330203, 58652911916,
  58544905363, 58436311107, 58327129692, 58217362191, 58107008645, 57996069568, 57884545454, 57772436774, 57659743980, 57546467501,
  57432607747, 57318165105, 57203139905, 57087532492, 56971343189, 56854572296, 56737220091, 56619286831, 56500772712, 56381677945,
  56262002718, 56141747196, 56020911521, 55899495772, 55777500044, 55654924408, 55531768910, 55408033572, 55283718391, 55158823339,
  55033348363, 54907293344, 54780658178, 54653442735, 54525646858, 54397270363, 54268313040, 54138775167, 54008657424, 53877959418,
  53746680817, 53614821170, 53482379998, 53349356880, 53215751275, 53081562611, 52946790844, 52811435333, 52675495406, 52538970358,
  52401859450, 52264161908, 52125876924, 51987003755, 51847541521, 51707489304, 51566846149, 51425611168, 51283783328, 51141361556,
  50998344848, 50854732047, 50710522293, 50565714455, 50420307242, 50274299318, 50127689300, 49980475758, 49832657334, 49684232497,
  49535199665, 49385557203, 49235303420, 49084436704, 48932955250, 48780857195, 48628140615, 48474803725, 48320844579, 48166260857,
  48011050492, 47855211274, 47698740785, 47541636776, 47383896655, 47225518055, 47066498185, 46906834394, 46746523878, 46585563726,
  46423950951, 46261682440, 46098754949, 45935165141, 45770909560, 45605984626, 45440386639, 45274111732, 45107156036, 44939515378,
  44771185424, 44602161666, 44432439413, 44262013775, 44090879658, 43919031740, 43746464463, 43573172011, 43399148357, 43224387086,
  43048881457, 42872624373, 42695608345, 42517825452, 42339267297, 42159924952, 41979788918, 41798848978, 41617094141, 41434512525,
  41251091194, 41066815973, 40881671158, 40695639166, 40508700002, 40320829601, 40132571399, 39943923656, 39754946211, 39565666310,
  39375989531, 39185914072, 38995433845, 38804551274, 38613264500, 38421571642, 38229470801, 38036955669, 37844028697, 37650687924,
  37456931368, 37262757028, 37068158359, 36873128731, 36677675186, 36481804851, 36285497115, 36088745119, 35891565410, 35693951097,
  35495904719, 35297447965, 35098545060, 34899188860, 34699381857, 34499131478, 34298425518, 34097261547, 33895637097, 33693549690,
  33490996806, 33287981000, 33084499722, 32880545219, 32676114835, 32471211158, 32265831499, 32059983779, 31853654615, 31646825021,
  31439502935, 31231685474, 31023463330, 30814662200, 30605362368, 30395560818, 30185254495, 29974440300, 29763115092, 29551275686,
  29338918853, 29126035414, 28912627954, 28698693101, 28484227434, 28269227482, 28053689723, 27837604390, 27620974052, 27403795025,
  27186063578, 26967775900, 26748921665, 26529503427, 26309517219, 26088958980, 25867824598, 25646109894, 25423810619, 25200922453,
  24977434077, 24753347959, 24528659556, 24303364244, 24077457318, 23850933991, 23623877164, 23396355210, 23168186784, 22939381494,
  22709919054, 22479793958, 22249015987, 22017564047, 21785432338, 21552709970, 21319295744, 21085183472, 20850366871, 20614839496,
  20378594784, 20141626049, 19903943582, 19665523212, 19426357808, 19186440046, 18945780472, 18704353397, 18462151021, 18219184043,
  17975425514, 17730924618, 17485634485, 17239526848, 16992592690, 16744822722, 16496207436, 16246757929, 15996443277, 15745253185,
  15493177098, 15240204121, 14986345551, 14731567359, 14475857672, 14219204284, 13961628920, 13703102411, 13443559356, 13183040283,
  12921518699, 12658957467, 12395382424, 12130733386, 11865045751, 11598245099, 11330352603, 11061339442, 10791184762, 10519872622,
  10247378714, 9973677525, 9698750119, 9422572821, 9145121089, 8866371151, 8586290647, 8304875488, 8022070286, 7737843152,
  7452160460, 7164986406, 6876282716, 6586009526, 6294123188, 6000578174, 5705325033, 5408322192, 5109497647, 4808789442,
  4506130369, 4201446702, 3894657515, 3585674107, 3274397591, 2960722016, 2644515811, 2325637413, 2003923952, 1679184820,
  1351196063, 1019683873, 684312889, 344655483, 0]

private def c170_out : List Nat :=
[0, 285793775, 570986312, 855577576, 1139567531, 1422956142, 1705743375, 1987929194, 2269513564, 2550496451,
  2830877820, 3110657636, 3389835865, 3668412473, 3946387425, 4223760687, 4500532226, 4776702007, 5052269996, 5327236160,
  5601600465, 5875362877, 6148523363, 6421081890, 6693038425, 6964392935, 7235145386, 7505295746, 7774843983, 8043790063,
  8312133955, 8579875625, 8847015042, 9113552174, 9379486988, 9644819453, 9909549537, 10173677209, 10437202437, 10700125189,
  10962445435, 11224163143, 11485278283, 11745790824, 12005700735, 12265007985, 12523712544, 12781814382, 13039313469, 13296209774,
  13552503268, 13808193921, 14063281704, 14317766587, 14571648540, 14824927535, 15077603542, 15329676533, 15581146479, 15832013351,
  16082277120, 16331937759, 16580995239, 16829449532, 17077300610, 17324548445, 17571193010, 17817234277, 18062672219, 18307506808,
  18551738018, 18795365821, 19038390191, 19280811101, 19522628524, 19763842434, 20004452804, 20244459609, 20483862822, 20722662417,
  20960858369, 21198450652, 21435439240, 21671824108, 21907605230, 22142782582, 22377356138, 22611325873, 22844691762, 23077453781,
  23309611905, 23541166109, 23772116369, 24002462661, 24232204960, 24461343242, 24689877483, 24917807658, 25145133744, 25371855717,
  25597973553, 25823487228, 26048396719, 26272702002, 26496403053, 26719499848, 26941992364, 27163880578, 27385164466, 27605844005,
  27825919171, 28045389941, 28264256291, 28482518198, 28700175639, 28917228591, 29133677031, 29349520935, 29564760280, 29779395044,
  29993425203, 30206850734, 30419671614, 30631887821, 30843499331, 31054506122, 31264908171, 31474705455, 31683897951, 31892485637,
  32100468491, 32307846490, 32514619611, 32720787832, 32926351131, 33131309486, 33335662875, 33539411275, 33742554665, 33945093023,
  34147026327, 34348354555, 34549077686, 34749195698, 34948708570, 35147616281, 35345918810, 35543616135, 35740708236, 35937195092,
  36133076683, 36328352988, 36523023987, 36717089659, 36910549985, 37103404944, 37295654517, 37487298684, 37678337426, 37868770724,
  38058598559, 38247820912, 38436437764, 38624449097, 38811854892, 38998655131, 39184849796, 39370438870, 39555422335, 39739800174,
  39923572370, 40106738905, 40289299764, 40471254929, 40652604385, 40833348115, 41013486104, 41193018336, 41371944796, 41550265469,
  41727980340, 41905089394, 42081592618, 42257489997, 42432781517, 42607467164, 42781546926, 42955020789, 43127888740, 43300150767,
  43471806858, 43642857000, 43813301182, 43983139392, 44152371619, 44320997852, 44489018081, 44656432294, 44823240482, 44989442635,
  45155038743, 45320028796, 45484412786, 45648190703, 45811362539, 45973928286, 46135887935, 46297241478, 46457988908, 46618130218,
  46777665400, 46936594447, 47094917353, 47252634111, 47409744715, 47566249160, 47722147439, 47877439547, 48032125478, 48186205227,
  48339678790, 48492546161, 48644807336, 48796462311, 48947511081, 49097953643, 49247789992, 49397020125, 49545644038, 49693661727,
  49841073189, 49987878421, 50134077420, 50279670182, 50424656705, 50569036986, 50712811021, 50855978808, 50998540344, 51140495627,
  51281844653, 51422587420, 51562723924, 51702254163, 51841178134, 51979495834, 52117207259, 52254312406, 52390811272, 52526703854,
  52661990147, 52796670148, 52930743852, 53064211255, 53197072352, 53329327139, 53460975609, 53592017758, 53722453579, 53852283065,
  53981506210, 54110123006, 54238133446, 54365537521, 54492335221, 54618526538, 54744111460, 54869089977, 54993462077, 55117227747,
  55240386973, 55362939742, 55484886040, 55606225852, 55726959162, 55847085955, 55966606214, 56085519924, 56203827068, 56321527630,
  56438621592, 56555108938, 56670989651, 56786263714, 56900931110, 57014991823, 57128445836, 57241293132, 57353533695, 57465167509,
  57576194558, 57686614826, 57796428299, 57905634961, 58014234798, 58122227795, 58229613939, 58336393217, 58442565616, 58548131124,
  58653089729, 58757441420, 58861186187, 58964324019, 59066854907, 59168778843, 59270095818, 59370805825, 59470908858, 59570404910,
  59669293976, 59767576051, 59865251132, 59962319216, 60058780300, 60154634383, 60249881464, 60344521543, 60438554621, 60531980700,
  60624799782, 60717011870, 60808616969, 60899615083, 60990006218, 61079790381, 61168967579, 61257537820, 61345501114, 61432857470,
  61519606899, 61605749412, 61691285022, 61776213741, 61860535584, 61944250566, 62027358702, 62109860008, 62191754501, 62273042199,
  62353723121, 62433797286, 62513264715, 62592125428, 62670379446, 62748026792, 62825067488, 62901501558, 62977329027, 63052549919,
  63127164260, 63201172075, 63274573392, 63347368238, 63419556640, 63491138628, 63562114230, 63632483476, 63702246395, 63771403019,
  63839953378, 63907897503, 63975235426, 64041967179, 64108092794, 64173612304, 64238525741, 64302833139, 64366534530, 64429629948,
  64492119426, 64554002998, 64615280697, 64675952556, 64736018609, 64795478889, 64854333429, 64912582262, 64970225421, 65027262938,
  65083694845, 65139521174, 65194741956, 65249357222, 65303367002, 65356771326, 65409570222, 65461763719, 65513351845, 65564334626,
  65614712088, 65664484256, 65713651154, 65762212805, 65810169230, 65857520450, 65904266484, 65950407350, 65995943065, 66040873643,
  66085199097, 66128919439, 66172034679, 66214544825, 66256449883, 66297749857, 66338444749, 66378534559, 66418019284, 66456898918,
  66495173455, 66532842884, 66569907192, 66606366363, 66642220378, 66677469215, 66712112849, 66746151251, 66779584388, 66812412224,
  66844634719, 66876251829, 66907263506, 66937669697, 66967470344, 66996665384, 67025254750, 67053238369, 67080616163, 67107388046,
  67133553929, 67159113714, 67184067296, 67208414565, 67232155401, 67255289676, 67277817254, 67299737988, 67321051742, 67341758389,
  67361857811, 67381349904, 67400234572, 67418511727, 67436181289, 67453243187, 67469697357, 67485543742, 67500782294, 67515412972,
  67529435742, 67542850577, 67555657456, 67567856367, 67579447303, 67590430264, 67600805256, 67610572291, 67619731388, 67628282570,
  67636225867, 67643561314, 67650288952, 67656408829, 67661920997, 67666825513, 67671122439, 67674811841, 67677893791, 67680368365,
  67682235642, 67683495707, 67684148647, 67684194554, 67683633523, 67682465654, 67680691049, 67678309814, 67675322058, 67671727893,
  67667527436, 67662720804, 67657308118, 67651289501, 67644665081, 67637434986, 67629599346, 67621158294, 67612111963, 67602460490,
  67592204011, 67581342666, 67569876596, 67557805942, 67545130846, 67531851452, 67517967905, 67503480350, 67488388933, 67472693800,
  67456395097, 67439492970, 67421987567, 67403879034, 67385167516, 67365853160, 67345936111, 67325416513, 67304294510, 67282570245,
  67260243859, 67237315493, 67213785286, 67189653376, 67164919899, 67139584988, 67113648776, 67087111393, 67059972969, 67032233639,
  67003893534, 66974952782, 66945411507, 66915269831, 66884527871, 66853185741, 66821243551, 66788701410, 66755559422, 66721817687,
  66687476300, 66652535351, 66616994925, 66580855102, 66544115956, 66506777556, 66468839965, 66430303241, 66391167435, 66351432592,
  66311098750, 66270165942, 66228634193, 66186503523, 66143773945, 66100445465, 66056518080, 66011991779, 65966866544, 65921142347,
  65874819152, 65827896915, 65780375581, 65732255086, 65683535356, 65634216308, 65584297848, 65533779872, 65482662264, 65430944899,
  65378627639, 65325710333, 65272192820, 65218074924, 65163356458, 65108037219, 65052116994, 64995595552, 64938472649, 64880748027,
  64822421410, 64763492508, 64703961013, 64643826600, 64583088927, 64521747633, 64459802338, 64397252643, 64334098128, 64270338353,
  64205972855, 64141001150, 64075422729, 64009237058, 63942443579, 63875041706, 63807030825, 63738410293, 63669179437, 63599337553,
  63528883902, 63457817710, 63386138167, 63313844422, 63240935583, 63167410715, 63093268834, 63018508907, 62943129846, 62867130506,
  62790509678, 62713266085, 62635398372, 62556905102, 62477784741, 62398035648, 62317656048, 62236647370, 62155011022, 62072748758,
  61989862480, 61906353524, 61822223207, 61737472804, 61652103596, 61566116845, 61479513795, 61392295671, 61304463654, 61216018933,
  61126962678, 61037296040, 60947020153, 60856136104, 60764644935, 60672547724, 60579845585, 60486539502, 60392630416, 60298119357,
  60203007310, 60107295268, 60010984347, 59914075445, 59816569413, 59718467112, 59619769442, 59520477225, 59420591263, 59320112341,
  59219041224, 59117378657, 59015125396, 58912282177, 58808849687, 58704828594, 58600219575, 58495023289, 58389240437, 58282871638,
  58175917395, 58068378254, 57960254742, 57851547916, 57742257802, 57632384897, 57521929677, 57410892600, 57299274100, 57187074591,
  57074294467, 56960934099, 56846993802, 56732473906, 56617374718, 56501696522, 56385439582, 56268604139, 56151190375, 56033198485,
  55914628643, 55795480999, 55675755680, 55555452751, 55434572292, 55313114360, 55191078986, 55068466178, 54945275919, 54821508168,
  54697162857, 54572239853, 54446739038, 54320660268, 54194003373, 54066768156, 53938954392, 53810562347, 53681592686, 53552045005,
  53421918957, 53291214079, 53159929877, 53028065919, 52895621651, 52762596488, 52628990372, 52494802651, 52360032640, 52224679621,
  52088742843, 51952221520, 51815114831, 51677422021, 51539142198, 51400274432, 51260817756, 51120771270, 50980133929, 50838904648,
  50697082411, 50554666051, 50411654695, 50268047201, 50123842266, 49979038543, 49833634638, 49687629108, 49541020586, 49393807529,
  49245988344, 49097561385, 48948524951, 48798877417, 48648616969, 48497741733, 48346249774, 48194139297, 48041408344, 47888054586,
  47734075946, 47579470202, 47424234927, 47268367861, 47111866402, 46954728173, 46796950372, 46638530339, 46479465260, 46319752214,
  46159388204, 45998370108, 45836694672, 45674358550, 45511358275, 45347690258, 45183350790, 45018335994, 44852641991, 44686264600,
  44519199477, 44351442105, 44182987783, 44013831614, 43843968493, 43673393090, 43502099838, 43330082911, 43157336275, 42983853505,
  42809627852, 42634652210, 42458919081, 42282420535, 42105148168, 41927093043, 41748245652, 41568595769, 41388132397, 41206843643,
  41024716565, 40841736979, 40657889173, 40473155555, 40287516123, 40100946804, 39913989684, 39726643023, 39538966660, 39350987840,
  39162612143, 38973837766, 38784658620, 38595077131, 38405091439, 38214699663, 38023899903, 37832685852, 37641059961, 37449020270,
  37256564796, 37063691538, 36870393951, 36676665404, 36482512941, 36287943688, 36092937033, 35897486118, 35701607491, 35505294259,
  35308548962, 35111393290, 34913791467, 34715736349, 34517230427, 34318281130, 34118876252, 33919013363, 33718689994, 33517903668,
  33316651866, 33114937141, 32912756945, 32710103524, 32506974222, 32303371627, 32099293050, 31894746412, 31689718330, 31484189817,
  31278168813, 31071652434, 30864731372, 30657231324, 30449232573, 30240732105, 30031726863, 29822213750, 29612189624, 29401651300,
  29190595548, 28979013191, 28766906812, 28554273040, 28341108454, 28127409584, 27913172906, 27698388655, 27483059399, 27267181453,
  27050751088, 26833764492, 26616211338, 26398094182, 26179409055, 25960151898, 25740318598, 25519904975, 25298906782, 25077319698,
  24855132403, 24632347366, 24408960044, 24184965813, 23960359968, 23735137723, 23509381978, 23283161106, 23056293762, 22828789553,
  22600628195, 22371804181, 22142327292, 21912176434, 21681345807, 21449924521, 21217811377, 20985000187, 20751484668, 20517258375,
  20282314744, 20046647091, 19810265706, 19573146417, 19335282095, 19096665415, 18857306923, 18617180929, 18376279634, 18134613737,
  17892156290, 17648956475, 17404967423, 17160160867, 16914527791, 16668058905, 16420744701, 16172596276, 15923582705, 15673693694,
  15422918689, 15171246794, 14918689306, 14665212195, 14410803589, 14155451283, 13899177001, 13641951574, 13383709601, 13124491610,
  12864271107, 12603010957, 12340736995, 12077389038, 11813002485, 11547502914, 11280911499, 11013199419, 10744345821, 10474334763,
  10203141937, 9930741830, 9657115506, 9382239290, 9106088639, 8828639783, 8549860361, 8269746284, 7988242164, 7705316111,
  7420934501, 7135061528, 6847658920, 6558686812, 6268101556, 5975857624, 5681905564, 5386203804, 5088680341, 4789273217,
  4487915225, 4184532639, 3879044533, 3571362206, 3261386772, 2949012279, 2634107155, 2316529839, 1996117460, 1672679410,
  1345991735, 1015780627, 681710725, 343354401, 0]

private def c171_out : List Nat :=
[0, 282183303, 563770986, 844763038, 1125159448, 1404960205, 1684165297, 1962774713, 2240788443, 2518206475,
  2795028798, 3071255401, 3346886273, 3621921403, 3896360780, 4170204394, 4443452233, 4716104287, 4988160545, 5259620997,
  5530485631, 5800754438, 6070427406, 6339504525, 6607985785, 6875871175, 7143160685, 7409854305, 7675952024, 7941453832,
  8206359719, 8470669675, 8734383690, 8997501753, 9260023855, 9521949986, 9783280136, 10044014296, 10304152455, 10563694604,
  10822640733, 11080990833, 11338744894, 11595902907, 11852464863, 12108430752, 12363800565, 12618574292, 12872751925, 13126333454,
  13379318871, 13631708166, 13883501331, 14134698357, 14385299235, 14635303956, 14884712512, 15133524894, 15381741093, 15629361102,
  15876384911, 16122812513, 16368643899, 16613879061, 16858517990, 17102560679, 17346007120, 17588857304, 17831111224, 18072768872,
  18313830239, 18554295319, 18794164103, 19033436584, 19272112754, 19510192605, 19747676130, 19984563322, 20220854172, 20456548674,
  20691646820, 20926148603, 21160054015, 21393363050, 21626075699, 21858191956, 22089711813, 22320635264, 22550962301, 22780692916,
  23009827103, 23238364854, 23466306162, 23693651020, 23920399421, 24146551358, 24372106823, 24597065809, 24821428309, 25045194315,
  25268363820, 25490936817, 25712913298, 25934293255, 26155076681, 26375263569, 26594853911, 26813847699, 27032244926, 27250045583,
  27467249663, 27683857158, 27899868061, 28115282363, 28330100056, 28544321133, 28757945585, 28970973404, 29183404582, 29395239111,
  29606476982, 29817118188, 30027162720, 30236610570, 30445461729, 30653716189, 30861373942, 31068434980, 31274899294, 31480766875,
  31686037715, 31890711806, 32094789140, 32298269708, 32501153501, 32703440511, 32905130730, 33106224150, 33306720762, 33506620557,
  33705923528, 33904629666, 34102738963, 34300251411, 34497167002, 34693485727, 34889207579, 35084332549, 35278860630, 35472791814,
  35666126093, 35858863459, 36051003905, 36242547423, 36433494005, 36623843645, 36813596334, 37002752066, 37191310834, 37379272630,
  37566637448, 37753405281, 37939576122, 38125149965, 38310126803, 38494506630, 38678289439, 38861475225, 39044063982, 39226055703,
  39407450384, 39588248018, 39768448601, 39948052127, 40127058591, 40305467988, 40483280313, 40660495562, 40837113730, 41013134813,
  41188558807, 41363385708, 41537615512, 41711248216, 41884283816, 42056722308, 42228563690, 42399807959, 42570455112, 42740505146,
  42909958059, 43078813848, 43247072512, 43414734049, 43581798457, 43748265734, 43914135879, 44079408891, 44244084769, 44408163512,
  44571645119, 44734529590, 44896816925, 45058507123, 45219600184, 45380096109, 45539994897, 45699296550, 45858001067, 46016108450,
  46173618699, 46330531816, 46486847801, 46642566656, 46797688382, 46952212981, 47106140454, 47259470804, 47412204031, 47564340138,
  47715879127, 47866821000, 48017165759, 48166913406, 48316063944, 48464617375, 48612573701, 48759932924, 48906695047, 49052860073,
  49198428003, 49343398840, 49487772586, 49631549244, 49774728816, 49917311304, 50059296710, 50200685036, 50341476283, 50481670454,
  50621267550, 50760267573, 50898670523, 51036476402, 51173685211, 51310296950, 51446311619, 51581729219, 51716549749, 51850773209,
  51984399598, 52117428914, 52249861156, 52381696321, 52512934407, 52643575411, 52773619330, 52903066159, 53031915893, 53160168527,
  53287824055, 53414882471, 53541343767, 53667207934, 53792474964, 53917144846, 54041217570, 54164693125, 54287571499, 54409852679,
  54531536652, 54652623405, 54773112925, 54893005197, 55012300206, 55130997939, 55249098380, 55366601514, 55483507326, 55599815801,
  55715526923, 55830640677, 55945157048, 56059076021, 56172397580, 56285121711, 56397248399, 56508777629, 56619709387, 56730043659,
  56839780430, 56948919688, 57057461419, 57165405610, 57272752249, 57379501324, 57485652824, 57591206737, 57696163053, 57800521761,
  57904282853, 58007446319, 58110012150, 58211980339, 58313350878, 58414123761, 58514298982, 58613876535, 58712856416, 58811238620,
  58909023144, 59006209985, 59102799141, 59198790610, 59294184392, 59388980487, 59483178896, 59576779620, 59669782662, 59762188024,
  59853995710, 59945205724, 60035818072, 60125832759, 60215249792, 60304069178, 60392290925, 60479915042, 60566941539, 60653370426,
  60739201714, 60824435414, 60909071539, 60993110102, 61076551117, 61159394598, 61241640561, 61323289021, 61404339994, 61484793498,
  61564649551, 61643908170, 61722569375, 61800633185, 61878099621, 61954968703, 62031240452, 62106914890, 62181992039, 62256471922,
  62330354563, 62403639985, 62476328213, 62548419272, 62619913186, 62690809982, 62761109685, 62830812321, 62899917917, 62968426500,
  63036338097, 63103652735, 63170370442, 63236491246, 63302015174, 63366942254, 63431272514, 63495005982, 63558142686, 63620682654,
  63682625914, 63743972493, 63804722418, 63864875717, 63924432417, 63983392544, 64041756125, 64099523185, 64156693750, 64213267845,
  64269245494, 64324626721, 64379411549, 64433600001, 64487192098, 64540187861, 64592587309, 64644390462, 64695597338, 64746207954,
  64796222326, 64845640468, 64894462393, 64942688114, 64990317641, 65037350983, 65083788148, 65129629141, 65174873967, 65219522629,
  65263575126, 65307031457, 65349891619, 65392155606, 65433823410, 65474895021, 65515370426, 65555249609, 65594532552, 65633219235,
  65671309634, 65708803722, 65745701469, 65782002842, 65817707803, 65852816313, 65887328328, 65921243799, 65954562674, 65987284897,
  66019410407, 66050939139, 66081871022, 66112205981, 66141943935, 66171084797, 66199628475, 66227574871, 66254923879, 66281675388,
  66307829278, 66333385423, 66358343687, 66382703927, 66406465989, 66429629728, 66452195009, 66474161706, 66495529702, 66516298892,
  66536469180, 66556040477, 66575012703, 66593385784, 66611159654, 66628334256, 66644909538, 66660885456, 66676261972, 66691039057,
  66705216686, 66718794842, 66731773514, 66744152697, 66755932391, 66767112604, 66777693348, 66787674640, 66797056504, 66805838969,
  66814022069, 66821605844, 66828590339, 66834975603, 66840761690, 66845948659, 66850536573, 66854525498, 66857915506, 66860706671,
  66862899071, 66864492789, 66865487910, 66865884524, 66865682722, 66864882600, 66863484256, 66861487792, 66858893313, 66855700925,
  66851910737, 66847522861, 66842537413, 66836954509, 66830774266, 66823996805, 66816622247, 66808650715, 66800082334, 66790917230,
  66781155530, 66770797362, 66759842855, 66748292140, 66736145347, 66723402608, 66710064054, 66696129817, 66681600029, 66666474823,
  66650754330, 66634438683, 66617528012, 66600022449, 66581922123, 66563227165, 66543937703, 66524053864, 66503575775, 66482503561,
  66460837346, 66438577251, 66415723397, 66392275902, 66368234882, 66343600452, 66318372727, 66292551824, 66266137859, 66239130943,
  66211531185, 66183338690, 66154553559, 66125175889, 66095205775, 66064643308, 66033488577, 66001741664, 65969402649, 65936471604,
  65902948598, 65868833695, 65834126952, 65798828422, 65762938151, 65726456180, 65689382544, 65651717271, 65613460384, 65574611898,
  65535171822, 65495140159, 65454516906, 65413302053, 65371495580, 65329097460, 65286107658, 65242526130, 65198352825, 65153587681,
  65108230627, 65062281584, 65015740462, 64968607162, 64920881574, 64872563577, 64823653041, 64774149824, 64724053773, 64673364722,
  64622082493, 64570206896, 64517737728, 64464674773, 64411017800, 64356766566, 64301920811, 64246480261, 64190444628, 64133813606,
  64076586873, 64018764091, 63960344903, 63901328935, 63841715794, 63781505066, 63720696319, 63659289099, 63597282932, 63534677319,
  63471471740, 63407665650, 63343258477, 63278249624, 63212638467, 63146424351, 63079606593, 63012184477, 62944157255, 62875524143,
  62806284321, 62736436930, 62665981070, 62594915796, 62523240117, 62450952994, 62378053332, 62304539979, 62230411722, 62155667278,
  62080305290, 62004324317, 61927722824, 61850499168, 61772651576, 61694181439, 61615090130, 61535379004, 61455049757, 61374104235,
  61292543722, 61210369482, 61127582737, 61044184716, 60960176630, 60875559672, 60790335017, 60704503796, 60618067148, 60531026193,
  60443382033, 60355135753, 60266288393, 60176840948, 60086794448, 59996149958, 59904908418, 59813070721, 59720637853, 59627610752,
  59533990367, 59439777767, 59344973807, 59249579294, 59153595045, 59057021916, 58959860686, 58862112117, 58763776950, 58664855908,
  58565349696, 58465259028, 58364584600, 58263327059, 58161487031, 58059065155, 57956062050, 57852478378, 57748314719, 57643571538,
  57538249344, 57432348626, 57325870401, 57218814660, 57111181863, 57002972452, 56894186846, 56784825446, 56674888630, 56564376755,
  56453290159, 56341629124, 56229393944, 56116584893, 56003202222, 55889246161, 55774716919, 55659614645, 55543939503, 55427691635,
  55310871159, 55193478171, 55075512706, 54956974814, 54837864520, 54718181827, 54597926713, 54477099131, 54355699011, 54233726257,
  54111180708, 53988062218, 53864370616, 53740105703, 53615267256, 53489855024, 53363869243, 53237310547, 53110178505, 52982472746,
  52854192783, 52725338098, 52595908233, 52465902612, 52335320626, 52204162191, 52072426632, 51940113243, 51807221283, 51673749980,
  51539698526, 51405066080, 51269851866, 51134054971, 50997674445, 50860709302, 50723158622, 50585021341, 50446296356, 50306982632,
  50167078983, 50026584518, 49885498076, 49743818339, 49601543943, 49458673477, 49315205484, 49171138579, 49026471206, 48881201757,
  48735328571, 48588849934, 48441764208, 48294069565, 48145764118, 47996845921, 47847313166, 47697163884, 47546395736, 47395006633,
  47242994344, 47090356433, 46937090631, 46783194328, 46628665138, 46473500253, 46317697006, 46161252576, 46004164038, 45846428389,
  45688042503, 45529003122, 45369306896, 45208950358, 45047929916, 44886241861, 44723882316, 44560847403, 44397132943, 44232734594,
  44067647843, 43901867995, 43735390157, 43568209233, 43400319902, 43231716606, 43062393531, 42892344654, 42721563566, 42550043534,
  42377777471, 42204757899, 42030976912, 41856426132, 41681096649, 41504978988, 41328062960, 41150337606, 40971791080, 40792410490,
  40612181710, 40431089095, 40249115131, 40066239905, 39882439459, 39698252943, 39513678627, 39328714769, 39143421209, 38957825193,
  38771832300, 38585440727, 38398644385, 38211445699, 38023842810, 37835833838, 37647416882, 37458585635, 37269342548, 37079685661,
  36889612991, 36699122537, 36508207754, 36316862011, 36125092352, 35932905902, 35740282051, 35547213940, 35353718117, 35159787689,
  34965425196, 34770652328, 34575433309, 34379760995, 34183637877, 33987071384, 33790049310, 33592569225, 33394628660, 33196225138,
  32997356140, 32798024219, 32598226827, 32397956210, 32197209712, 31995989921, 31794294148, 31592130313, 31389485035, 31186339326,
  30982701126, 30778567551, 30574029293, 30368912049, 30163296102, 29957178438, 29750556000, 29543425691, 29335784369, 29127628849,
  28918955901, 28709756348, 28500032773, 28289781805, 28079000023, 27867683957, 27655830083, 27443428636, 27230482184, 27016987042,
  26802939481, 26588335689, 26373165339, 26157430987, 25941128664, 25724254311, 25506803815, 25288772996, 25070157607, 24850953326,
  24631148835, 24410746602, 24189742084, 23968130657, 23745907616, 23523068175, 23299695234, 23075857165, 22851372625, 22626251220,
  22400472666, 22174031456, 21946937371, 21719169317, 21490721494, 21261683012, 21031952671, 20801524285, 20570391569, 20338548080,
  20105987253, 19872702404, 19638703822, 19403967337, 19168485819, 18932251943, 18695276255, 18457533065, 18219014574, 17979731481,
  17739656838, 17498839827, 17257233579, 17014809827, 16771559555, 16527473473, 16282542072, 16036776450, 15790145683, 15542639476,
  15294247274, 15044958183, 14794783499, 14543689192, 14291663390, 14038693888, 13784802410, 13529959787, 13274100618, 13017265431,
  12759427732, 12500550386, 12240659228, 11979694075, 11717690326, 11454573559, 11190364948, 10925035672, 10658564878, 10390936624,
  10122126602, 9852109299, 9580865779, 9308372367, 9034604520, 8759538467, 8483141849, 8205410576, 7926289260, 7645746011,
  7363747205, 7080257036, 6795237232, 6508647928, 6220445476, 5930584348, 5639015092, 5345696136, 5050555477, 4753531157,
  4454555969, 4153556187, 3850450885, 3545151362, 3237558732, 2927567043, 2615044723, 2299850211, 1981820636, 1660765390,
  1336460519, 1008632215, 676945117, 340971597, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 944 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 814 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117465336 118375920 1000000 tailC_130_1024 814 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 733358120174 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    733358120174 * 910584 ^ 250 ≤ 50 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 50 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 944, (runPrimalTours 944 130 1024 250 (gsInitList180 944)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 944) (b := 130) (epsP := 1024) (s_sub_b := 814) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117465336) (bp := 118375920) (p := 910584) (q := 1000000)
    (D := 1000000000) (A := 733358120174) (B := 50) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 944 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 775) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 944 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 774) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 944 170 44000 3 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 774) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 944 170 44000 17 c169_out = c170_out := by
  have ha0 : runPrimalTours 944 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 944 170 44000 17 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 944 170 44000 t c169_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 944 170 44000 14 3 c169_out).trans
        ((congrArg (runPrimalTours 944 170 44000 3) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 944 171 44000 9 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 773) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 944 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 944 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 280944057 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 944 W14_D_FIN W14_EPS_172 (runCone 944 w14OuterCone c171_out) = 280944057 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 280944057 D24 (43276969 * 43276969) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 944 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 944 944 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 944 944 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 944, (gsSchedUQ24_180 944 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 944 w14OuterStages = (runPrimalTours 944 171 W14_EPS_172 9 (runPrimalTours 944 170 W14_EPS_172 17 (runPrimalTours 944 169 W14_EPS_172 1 (runPrimalTours 944 130 W14_EPS_PRE 250 (gsInitList180 944))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 944 w14OuterStages = (runPrimalTours 944 171 44000 9 (runPrimalTours 944 170 44000 17 (runPrimalTours 944 169 44000 1 (runPrimalTours 944 130 1024 250 (gsInitList180 944))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 944, (runPrimalTours 944 169 44000 1 (runPrimalTours 944 130 1024 250 (gsInitList180 944))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 944, (runPrimalTours 944 170 44000 17 (runPrimalTours 944 169 44000 1 (runPrimalTours 944 130 1024 250 (gsInitList180 944)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 944 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 944) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 944) (le_refl 944)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 944) (le_refl 944)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 280944057 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 944 W14_D_FIN W14_EPS_172
            (runCone 944 w14OuterCone (gsSchedUQ24_180 944 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 944 W14_D_FIN W14_EPS_172 (runCone 944 w14OuterCone c171_out) := hmono_n
      _ = 280944057 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((280944057 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((43276969 * 43276969 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
