import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 957` Hermite Multiplier (`gamma = 48682384 / 10000 = 4868.238400`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x16 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `284892542` (`gamma_exact = 4868.101881 <= 4868.238400`).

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
def W14_GAMMA_NUM : Nat := 48682384
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 16 W14_EPS_172
  , .primal 171 8 W14_EPS_172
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
[0, 2414748928, 4824446080, 7229091456, 9628685056, 12023226880, 14412716928, 16797155200, 19176541696, 21550876416,
  23920159360, 26284390528, 28643569920, 30997697536, 33346773376, 35690797440, 38029769728, 40363690240, 42692558976, 45016375936,
  47335141120, 49648854528, 51957516160, 54261126016, 56559684096, 58853190400, 61141644928, 63425047680, 65703398656, 67976697856,
  70244945280, 72508140928, 74766284800, 77019376896, 79267417216, 81510405760, 83748342528, 85981227520, 88209060736, 90431842176,
  92649571840, 94862249728, 97069875840, 99272450176, 101469972736, 103662443520, 105849862528, 108032229760, 110209545216, 112381808896,
  114549020800, 116711180928, 118868289280, 121020345856, 123167350656, 125309303680, 127446204928, 129578054400, 131704852096, 133826598016,
  135943292160, 138054934528, 140161525120, 142263063936, 144359550976, 146450986240, 148537369728, 150618701440, 152694981376, 154766209536,
  156832385920, 158893510528, 160949583360, 163000604416, 165046573696, 167087491200, 169123356928, 171154170880, 173179933056, 175200643456,
  177216302080, 179226908928, 181232464000, 183232967296, 185228418816, 187218818560, 189204166528, 191184462720, 193159707136, 195129899776,
  197095040640, 199055129728, 201010167040, 202960152576, 204905086336, 206844968320, 208779798528, 210709576960, 212634303616, 214553978496,
  216468601600, 218378172928, 220282692480, 222182160256, 224076576256, 225965940480, 227850252928, 229729513600, 231603722496, 233472879616,
  235336984960, 237196038528, 239050040320, 240898990336, 242742888576, 244581735040, 246415529728, 248244272640, 250067963776, 251886603136,
  253700190720, 255508726528, 257312210560, 259110642816, 260904023296, 262692352000, 264475628928, 266253854080, 268027027456, 269795149056,
  271558218880, 273316236928, 275069203200, 276817117696, 278559980416, 280297791360, 282030550528, 283758257920, 285480913536, 287198517376,
  288911069440, 290618569728, 292321018240, 294018414976, 295710759936, 297398053120, 299080294528, 300757484160, 302429622016, 304096708096,
  305758742400, 307415724928, 309067655680, 310714534656, 312356361856, 313993137280, 315624860928, 317251532800, 318873152896, 320489721216,
  322101237760, 323707702528, 325309115520, 326905476736, 328496786176, 330083043840, 331664249728, 333240403840, 334811506176, 336377556736,
  337938555520, 339494502528, 341045397760, 342591241216, 344132032896, 345667772800, 347198460928, 348724097280, 350244681856, 351760214656,
  353270695680, 354776124928, 356276502400, 357771828096, 359262102016, 360747324160, 362227494528, 363702613120, 365172679936, 366637694976,
  368097658240, 369552569728, 371002429440, 372447237376, 373886993536, 375321697920, 376751350528, 378175951360, 379595500416, 381009997696,
  382419443200, 383823836928, 385223178880, 386617469056, 388006707456, 389390894080, 390770028928, 392144112000, 393513143296, 394877122816,
  396236050560, 397589926528, 398938750720, 400282523136, 401621243776, 402954912640, 404283529728, 405607095040, 406925608576, 408239070336,
  409547480320, 410850838528, 412149144960, 413442399616, 414730602496, 416013753600, 417291852928, 418564900480, 419832896256, 421095840256,
  422353732480, 423606572928, 424854361600, 426097098496, 427334783616, 428567416960, 429794998528, 431017528320, 432235006336, 433447432576,
  434654807040, 435857129728, 437054400640, 438246619776, 439433787136, 440615902720, 441792966528, 442964978560, 444131938816, 445293847296,
  446450704000, 447602508928, 448749262080, 449890963456, 451027613056, 452159210880, 453285756928, 454407251200, 455523693696, 456635084416,
  457741423360, 458842710528, 459938945920, 461030129536, 462116261376, 463197341440, 464273369728, 465344346240, 466410270976, 467471143936,
  468526965120, 469577734528, 470623452160, 471664118016, 472699732096, 473730294400, 474755804928, 475776263680, 476791670656, 477802025856,
  478807329280, 479807580928, 480802780800, 481792928896, 482778025216, 483758069760, 484733062528, 485703003520, 486667892736, 487627730176,
  488582515840, 489532249728, 490476931840, 491416562176, 492351140736, 493280667520, 494205142528, 495124565760, 496038937216, 496948256896,
  497852524800, 498751740928, 499645905280, 500535017856, 501419078656, 502298087680, 503172044928, 504040950400, 504904804096, 505763606016,
  506617356160, 507466054528, 508309701120, 509148295936, 509981838976, 510810330240, 511633769728, 512452157440, 513265493376, 514073777536,
  514877009920, 515675190528, 516468319360, 517256396416, 518039421696, 518817395200, 519590316928, 520358186880, 521121005056, 521878771456,
  522631486080, 523379148928, 524121760000, 524859319296, 525591826816, 526319282560, 527041686528, 527759038720, 528471339136, 529178587776,
  529880784640, 530577929728, 531270023040, 531957064576, 532639054336, 533315992320, 533987878528, 534654712960, 535316495616, 535973226496,
  536624905600, 537271532928, 537913108480, 538549632256, 539181104256, 539807524480, 540428892928, 541045209600, 541656474496, 542262687616,
  542863848960, 543459958528, 544051016320, 544637022336, 545217976576, 545793879040, 546364729728, 546930528640, 547491275776, 548046971136,
  548597614720, 549143206528, 549683746560, 550219234816, 550749671296, 551275056000, 551795388928, 552310670080, 552820899456, 553326077056,
  553826202880, 554321276928, 554811299200, 555296269696, 555776188416, 556251055360, 556720870528, 557185633920, 557645345536, 558100005376,
  558549613440, 558994169728, 559433674240, 559868126976, 560297527936, 560721877120, 561141174528, 561555420160, 561964614016, 562368756096,
  562767846400, 563161884928, 563550871680, 563934806656, 564313689856, 564687521280, 565056300928, 565420028800, 565778704896, 566132329216,
  566480901760, 566824422528, 567162891520, 567496308736, 567824674176, 568147987840, 568466249728, 568779459840, 569087618176, 569390724736,
  569688779520, 569981782528, 570269733760, 570552633216, 570830480896, 571103276800, 571371020928, 571633713280, 571891353856, 572143942656,
  572391479680, 572633964928, 572871398400, 573103780096, 573331110016, 573553388160, 573770614528, 573982789120, 574189911936, 574391982976,
  574589002240, 574780969728, 574967885440, 575149749376, 575326561536, 575498321920, 575665030528, 575826687360, 575983292416, 576134845696,
  576281347200, 576422796928, 576559194880, 576690541056, 576816835456, 576938078080, 577054268928, 577165408000, 577271495296, 577372530816,
  577468514560, 577559446528, 577645326720, 577726155136, 577801931776, 577872656640, 577938329728, 577998951040, 578054520576, 578105038336,
  578150504320, 578190918528, 578226280960, 578256591616, 578281850496, 578302057600, 578317212928, 578327316480, 578332368256, 578332368256,
  578327316480, 578317212928, 578302057600, 578281850496, 578256591616, 578226280960, 578190918528, 578150504320, 578105038336, 578054520576,
  577998951040, 577938329728, 577872656640, 577801931776, 577726155136, 577645326720, 577559446528, 577468514560, 577372530816, 577271495296,
  577165408000, 577054268928, 576938078080, 576816835456, 576690541056, 576559194880, 576422796928, 576281347200, 576134845696, 575983292416,
  575826687360, 575665030528, 575498321920, 575326561536, 575149749376, 574967885440, 574780969728, 574589002240, 574391982976, 574189911936,
  573982789120, 573770614528, 573553388160, 573331110016, 573103780096, 572871398400, 572633964928, 572391479680, 572143942656, 571891353856,
  571633713280, 571371020928, 571103276800, 570830480896, 570552633216, 570269733760, 569981782528, 569688779520, 569390724736, 569087618176,
  568779459840, 568466249728, 568147987840, 567824674176, 567496308736, 567162891520, 566824422528, 566480901760, 566132329216, 565778704896,
  565420028800, 565056300928, 564687521280, 564313689856, 563934806656, 563550871680, 563161884928, 562767846400, 562368756096, 561964614016,
  561555420160, 561141174528, 560721877120, 560297527936, 559868126976, 559433674240, 558994169728, 558549613440, 558100005376, 557645345536,
  557185633920, 556720870528, 556251055360, 555776188416, 555296269696, 554811299200, 554321276928, 553826202880, 553326077056, 552820899456,
  552310670080, 551795388928, 551275056000, 550749671296, 550219234816, 549683746560, 549143206528, 548597614720, 548046971136, 547491275776,
  546930528640, 546364729728, 545793879040, 545217976576, 544637022336, 544051016320, 543459958528, 542863848960, 542262687616, 541656474496,
  541045209600, 540428892928, 539807524480, 539181104256, 538549632256, 537913108480, 537271532928, 536624905600, 535973226496, 535316495616,
  534654712960, 533987878528, 533315992320, 532639054336, 531957064576, 531270023040, 530577929728, 529880784640, 529178587776, 528471339136,
  527759038720, 527041686528, 526319282560, 525591826816, 524859319296, 524121760000, 523379148928, 522631486080, 521878771456, 521121005056,
  520358186880, 519590316928, 518817395200, 518039421696, 517256396416, 516468319360, 515675190528, 514877009920, 514073777536, 513265493376,
  512452157440, 511633769728, 510810330240, 509981838976, 509148295936, 508309701120, 507466054528, 506617356160, 505763606016, 504904804096,
  504040950400, 503172044928, 502298087680, 501419078656, 500535017856, 499645905280, 498751740928, 497852524800, 496948256896, 496038937216,
  495124565760, 494205142528, 493280667520, 492351140736, 491416562176, 490476931840, 489532249728, 488582515840, 487627730176, 486667892736,
  485703003520, 484733062528, 483758069760, 482778025216, 481792928896, 480802780800, 479807580928, 478807329280, 477802025856, 476791670656,
  475776263680, 474755804928, 473730294400, 472699732096, 471664118016, 470623452160, 469577734528, 468526965120, 467471143936, 466410270976,
  465344346240, 464273369728, 463197341440, 462116261376, 461030129536, 459938945920, 458842710528, 457741423360, 456635084416, 455523693696,
  454407251200, 453285756928, 452159210880, 451027613056, 449890963456, 448749262080, 447602508928, 446450704000, 445293847296, 444131938816,
  442964978560, 441792966528, 440615902720, 439433787136, 438246619776, 437054400640, 435857129728, 434654807040, 433447432576, 432235006336,
  431017528320, 429794998528, 428567416960, 427334783616, 426097098496, 424854361600, 423606572928, 422353732480, 421095840256, 419832896256,
  418564900480, 417291852928, 416013753600, 414730602496, 413442399616, 412149144960, 410850838528, 409547480320, 408239070336, 406925608576,
  405607095040, 404283529728, 402954912640, 401621243776, 400282523136, 398938750720, 397589926528, 396236050560, 394877122816, 393513143296,
  392144112000, 390770028928, 389390894080, 388006707456, 386617469056, 385223178880, 383823836928, 382419443200, 381009997696, 379595500416,
  378175951360, 376751350528, 375321697920, 373886993536, 372447237376, 371002429440, 369552569728, 368097658240, 366637694976, 365172679936,
  363702613120, 362227494528, 360747324160, 359262102016, 357771828096, 356276502400, 354776124928, 353270695680, 351760214656, 350244681856,
  348724097280, 347198460928, 345667772800, 344132032896, 342591241216, 341045397760, 339494502528, 337938555520, 336377556736, 334811506176,
  333240403840, 331664249728, 330083043840, 328496786176, 326905476736, 325309115520, 323707702528, 322101237760, 320489721216, 318873152896,
  317251532800, 315624860928, 313993137280, 312356361856, 310714534656, 309067655680, 307415724928, 305758742400, 304096708096, 302429622016,
  300757484160, 299080294528, 297398053120, 295710759936, 294018414976, 292321018240, 290618569728, 288911069440, 287198517376, 285480913536,
  283758257920, 282030550528, 280297791360, 278559980416, 276817117696, 275069203200, 273316236928, 271558218880, 269795149056, 268027027456,
  266253854080, 264475628928, 262692352000, 260904023296, 259110642816, 257312210560, 255508726528, 253700190720, 251886603136, 250067963776,
  248244272640, 246415529728, 244581735040, 242742888576, 240898990336, 239050040320, 237196038528, 235336984960, 233472879616, 231603722496,
  229729513600, 227850252928, 225965940480, 224076576256, 222182160256, 220282692480, 218378172928, 216468601600, 214553978496, 212634303616,
  210709576960, 208779798528, 206844968320, 204905086336, 202960152576, 201010167040, 199055129728, 197095040640, 195129899776, 193159707136,
  191184462720, 189204166528, 187218818560, 185228418816, 183232967296, 181232464000, 179226908928, 177216302080, 175200643456, 173179933056,
  171154170880, 169123356928, 167087491200, 165046573696, 163000604416, 160949583360, 158893510528, 156832385920, 154766209536, 152694981376,
  150618701440, 148537369728, 146450986240, 144359550976, 142263063936, 140161525120, 138054934528, 135943292160, 133826598016, 131704852096,
  129578054400, 127446204928, 125309303680, 123167350656, 121020345856, 118868289280, 116711180928, 114549020800, 112381808896, 110209545216,
  108032229760, 105849862528, 103662443520, 101469972736, 99272450176, 97069875840, 94862249728, 92649571840, 90431842176, 88209060736,
  85981227520, 83748342528, 81510405760, 79267417216, 77019376896, 74766284800, 72508140928, 70244945280, 67976697856, 65703398656,
  63425047680, 61141644928, 58853190400, 56559684096, 54261126016, 51957516160, 49648854528, 47335141120, 45016375936, 42692558976,
  40363690240, 38029769728, 35690797440, 33346773376, 30997697536, 28643569920, 26284390528, 23920159360, 21550876416, 19176541696,
  16797155200, 14412716928, 12023226880, 9628685056, 7229091456, 4824446080, 2414748928, 0]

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
[0, 344519627, 688319749, 1031400366, 1373761478, 1715403085, 2056325187, 2396527784, 2736010876, 3074774463,
  3412818545, 3750143122, 4086748194, 4422633761, 4757799823, 5092246380, 5425973432, 5758980979, 6091269021, 6422837558,
  6753686589, 7083816115, 7413226136, 7741916652, 8069887663, 8397139168, 8723671168, 9049483663, 9374576652, 9698950136,
  10022604115, 10345538588, 10667753556, 10989249019, 11310024976, 11630081428, 11949418374, 12268035815, 12585933751, 12903112181,
  13219571106, 13535310525, 13850330439, 14164630847, 14478211750, 14791073147, 15103215039, 15414637425, 15725340306, 16035323681,
  16344587551, 16653131915, 16960956774, 17268062127, 17574447975, 17880114317, 18185061154, 18489288485, 18792796311, 19095584632,
  19397653447, 19699002757, 19999632562, 20299542861, 20598733655, 20897204944, 21194956728, 21491989007, 21788301780, 22083895048,
  22378768811, 22672923069, 22966357822, 23259073070, 23551068814, 23842345053, 24132901787, 24422739016, 24711856741, 25000254961,
  25287933676, 25574892887, 25861132593, 26146652795, 26431453492, 26715534685, 26998896373, 27281538557, 27563461237, 27844664412,
  28125148083, 28404912250, 28683956913, 28962282072, 29239887727, 29516773877, 29792940523, 30068387665, 30343115303, 30617123437,
  30890412067, 31162981193, 31434830815, 31705960933, 31976371547, 32246062657, 32515034262, 32783286363, 33050818960, 33317632053,
  33583725642, 33849099726, 34113754306, 34377689382, 34640904953, 34903401020, 35165177582, 35426234640, 35686572193, 35946190241,
  36205088785, 36463267824, 36720727358, 36977467387, 37233487911, 37488788929, 37743370442, 37997232450, 38250374952, 38502797949,
  38754501440, 39005485425, 39255749904, 39505294877, 39754120344, 40002226305, 40249612760, 40496279709, 40742227151, 40987455087,
  41231963516, 41475752438, 41718821853, 41961171761, 42202802163, 42443713057, 42683904444, 42923376324, 43162128697, 43400161563,
  43637474921, 43874068772, 44109943115, 44345097951, 44579533279, 44813249100, 45046245413, 45278522219, 45510079517, 45740917308,
  45971035591, 46200434367, 46429113636, 46657073397, 46884313651, 47110834398, 47336635638, 47561717371, 47786079597, 48009722316,
  48232645528, 48454849234, 48676333433, 48897098126, 49117143313, 49336468994, 49555075170, 49772961840, 49990129005, 50206576665,
  50422304820, 50637313471, 50851602618, 51065172261, 51278022400, 51490153035, 51701564167, 51912255796, 52122227922, 52331480546,
  52540013668, 52747827288, 52954921406, 53161296023, 53366951139, 53571886754, 53776102868, 53979599482, 54182376595, 54384434208,
  54585772321, 54786390935, 54986290049, 55185469663, 55383929778, 55581670394, 55778691511, 55974993129, 56170575247, 56365437866,
  56559580986, 56753004607, 56945708729, 57137693352, 57328958475, 57519504099, 57709330223, 57898436848, 58086823973, 58274491597,
  58461439721, 58647668344, 58833177466, 59017967087, 59202037206, 59385387823, 59568018938, 59749930550, 59931122659, 60111595264,
  60291348365, 60470381962, 60648696054, 60826290640, 61003165720, 61179321293, 61354757359, 61529473918, 61703470969, 61876748511,
  62049306544, 62221145067, 62392264079, 62562663580, 62732343570, 62901304048, 63069545013, 63237066465, 63403868404, 63569950828,
  63735313738, 63899957133, 64063881012, 64227085375, 64389570222, 64551335552, 64712381365, 64872707660, 65032314438, 65191201698,
  65349369439, 65506817662, 65663546366, 65819555552, 65974845219, 66129415367, 66283265996, 66436397106, 66588808698, 66740500771,
  66891473326, 67041726363, 67191259882, 67340073884, 67488168369, 67635543338, 67782198791, 67928134728, 68073351151, 68217848060,
  68361625455, 68504683338, 68647021709, 68788640570, 68929539921, 69069719763, 69209180098, 69347920927, 69485942250, 69623244069,
  69759826386, 69895689201, 70030832516, 70165256333, 70298960652, 70431945476, 70564210805, 70695756642, 70826582987, 70956689843,
  71086077211, 71214745092, 71342693488, 71469922401, 71596431832, 71722221782, 71847292253, 71971643246, 72095274763, 72218186805,
  72340379373, 72461852469, 72582606093, 72702640246, 72821954929, 72940550143, 73058425888, 73175582165, 73292018973, 73407736313,
  73522734185, 73637012588, 73750571522, 73863410987, 73975530981, 74086931504, 74197612554, 74307574131, 74416816233, 74525338858,
  74633142004, 74740225670, 74846589854, 74952234553, 75057159765, 75161365488, 75264851719, 75367618455, 75469665694, 75570993433,
  75671601669, 75771490399, 75870659620, 75969109328, 76066839521, 76163850195, 76260141347, 76355712974, 76450565072, 76544697638,
  76638110669, 76730804161, 76822778112, 76914032518, 77004567376, 77094382683, 77183478436, 77271854632, 77359511269, 77446448343,
  77532665852, 77618163794, 77702942166, 77787000967, 77870340194, 77952959846, 78034859921, 78116040417, 78196501333, 78276242669,
  78355264423, 78433566595, 78511149185, 78588012192, 78664155617, 78739579460, 78814283722, 78888268403, 78961533505, 79034079029,
  79105904977, 79177011351, 79247398154, 79317065387, 79386013054, 79454241158, 79521749702, 79588538689, 79654608124, 79719958011,
  79784588355, 79848499160, 79911690431, 79974162174, 80035914394, 80096947096, 80157260287, 80216853974, 80275728162, 80333882859,
  80391318071, 80448033805, 80504030069, 80559306870, 80613864216, 80667702114, 80720820573, 80773219600, 80824899203, 80875859390,
  80926100170, 80975621550, 81024423538, 81072506143, 81119869372, 81166513234, 81212437736, 81257642885, 81302128689, 81345895156,
  81388942292, 81431270103, 81472878596, 81513767777, 81553937651, 81593388223, 81632119497, 81670131477, 81707424166, 81743997567,
  81779851681, 81814986510, 81849402053, 81883098309, 81916075276, 81948332951, 81979871329, 82010690405, 82040790171, 82070170619,
  82098831739, 82126773518, 82153995943, 82180498999, 82206282669, 82231346936, 82255691781, 82279317185, 82302223128, 82324409588,
  82345876544, 82366623975, 82386651858, 82405960170, 82424548890, 82442417994, 82459567461, 82475997268, 82491707393, 82506697815,
  82520968513, 82534519466, 82547350654, 82559462058, 82570853659, 82581525439, 82591477381, 82600709470, 82609221690, 82617014027,
  82624086469, 82630439003, 82636071619, 82640984307, 82645177059, 82648649868, 82651402728, 82653435635, 82654748586, 82655341579,
  82655214614, 82654367692, 82652800815, 82650513987, 82647507214, 82643780504, 82639333864, 82634167306, 82628280840, 82621674480,
  82614348241, 82606302138, 82597536190, 82588050415, 82577844834, 82566919469, 82555274343, 82542909481, 82529824908, 82516020652,
  82501496740, 82486253203, 82470290070, 82453607374, 82436205147, 82418083422, 82399242234, 82379681619, 82359401612, 82338402250,
  82316683571, 82294245613, 82271088414, 82247212014, 82222616452, 82197301767, 82171267999, 82144515188, 82117043375, 82088852599,
  82059942899, 82030314315, 81999966886, 81968900650, 81937115645, 81904611908, 81871389476, 81837448383, 81802788664, 81767410352,
  81731313478, 81694498072, 81656964162, 81618711775, 81579740936, 81540051667, 81499643988, 81458517917, 81416673468, 81374110654,
  81330829485, 81286829966, 81242112100, 81196675885, 81150521317, 81103648387, 81056057082, 81007747383, 80958719268, 80908972710,
  80858507675, 80807324125, 80755422014, 80702801292, 80649461901, 80595403776, 80540626845, 80485131027, 80428916235, 80371982371,
  80314329330, 80255956995, 80196865240, 80137053928, 80076522910, 80015272024, 79953301096, 79890609938, 79827198345, 79763066097,
  79698212955, 79632638699, 79566343128, 79499326057, 79431587317, 79363126756, 79293944237, 79224039644, 79153412872, 79082063830,
  79009992442, 78937198646, 78863682393, 78789443648, 78714482389, 78638798606, 78562392301, 78485263487, 78407412190, 78328838445,
  78249542299, 78169523810, 78088783043, 78007320074, 77925134989, 77842227881, 77758598852, 77674248012, 77589175478, 77503381375,
  77416865835, 77329628996, 77241671003, 77152992007, 77063592163, 76973471632, 76882630580, 76791069177, 76698787598, 76605786020,
  76512064625, 76417623602, 76322463154, 76226583483, 76129984795, 76032667295, 75934631189, 75835876683, 75736403983, 75636213295,
  75535304828, 75433678790, 75331335387, 75228274822, 75124497296, 75020003007, 74914792150, 74808864916, 74702221492, 74594862061,
  74486786801, 74377995886, 74268489484, 74158267757, 74047330861, 73935678946, 73823312158, 73710230637, 73596434513, 73481923909,
  73366698938, 73250759704, 73134106303, 73016738819, 72898657327, 72779861890, 72660352559, 72540129374, 72419192363, 72297541540,
  72175176906, 72052098449, 71928306144, 71803799947, 71678579801, 71552645631, 71425997346, 71298634838, 71170557978, 71041766622,
  70912260603, 70782039735, 70651103811, 70519452602, 70387085857, 70254003300, 70120204631, 69985689524, 69850457627, 69714508560,
  69577841916, 69440457256, 69302354113, 69163531986, 69023990341, 68883728609, 68742746184, 68601042422, 68458616637, 68315468103,
  68171596048, 68026999656, 67881678061, 67735630346, 67588855540, 67441352615, 67293120481, 67144157985, 66994463905, 66844036944,
  66692875728, 66540978798, 66388344602, 66234971489, 66080857698, 65926001348, 65770400422, 65614052750, 65456955988, 65299107582,
  65140509654, 64981164372, 64821073784, 64660239777, 64498664283, 64336349198, 64173297101, 64009509210, 63844987352, 63679733316,
  63513748854, 63347035681, 63179595474, 63011429874, 62842540483, 62672928821, 62502596415, 62331544756, 62159775296, 61987289451,
  61814088596, 61640174023, 61465547033, 61290208888, 61114160812, 60937403991, 60759939522, 60581768513, 60402892034, 60223311114,
  60043026743, 59862039872, 59680351411, 59497962231, 59314873108, 59131084832, 58946598152, 58761413775, 58575532367, 58388954552,
  58201681587, 58013715244, 57825055889, 57635703957, 57445659725, 57254923424, 57063495360, 56871375674, 56678564462, 56485062503,
  56290869793, 56095986280, 55900411864, 55704146397, 55507189681, 55309541468, 55111201592, 54912169702, 54712445394, 54512028212,
  54310917785, 54109113546, 53906614873, 53703421232, 53499531884, 53294946476, 53089664297, 52883684423, 52677005868, 52469627583,
  52261548454, 52052767461, 51843283353, 51633094811, 51422200444, 51210598788, 50998288479, 50785267899, 50571535354, 50357089067,
  50141927443, 49926048676, 49709450469, 49492130856, 49274087682, 49055318523, 48835821172, 48615592977, 48394631580, 48172934066,
  47950497708, 47727319578, 47503396609, 47278725637, 47053303334, 46827126203, 46600190627, 46372492837, 46144028903, 45914794744,
  45684786060, 45453998555, 45222427539, 44990068114, 44756915161, 44522963326, 44288207003, 44052640321, 43816257121, 43579050942,
  43341014992, 43102142213, 42862425048, 42621855524, 42380425213, 42138125186, 41894945962, 41650877453, 41405908890, 41160028776,
  40913224693, 40665483235, 40416789851, 40167128644, 39916482129, 39664830863, 39412153003, 39158423639, 38903613073, 38648326859,
  38392572919, 38136337874, 37879602739, 37622375457, 37364653146, 37106526502, 36847821224, 36588617598, 36328912613, 36068703216,
  35807986311, 35546758760, 35285017382, 35022758950, 34759974290, 34496665989, 34232830678, 33968464941, 33703565310, 33438128265,
  33172144045, 32905615222, 32638538114, 32370908996, 32102724060, 31833972984, 31564658327, 31294776125, 31024322322, 30753292810,
  30481683414, 30209489891, 29936707924, 29663326199, 29389347189, 29114766357, 28839579083, 28563780667, 28287366328, 28010418972,
  27733006977, 27454949004, 27176254666, 26896903684, 26616890558, 26336225075, 26054886147, 25772867980, 25490259692, 25206960089,
  24922962991, 24638262122, 24352851045, 24066723204, 23779871921, 23492307494, 23204005761, 22914959600, 22625161695, 22334622600,
  22043316636, 21751236013, 21458391438, 21164755974, 20870378814, 20575213099, 20279230574, 19982422233, 19684778798, 19386290773,
  19086969268, 18786783372, 18485722803, 18183777021, 17880935145, 17577208487, 17272563032, 16966986925, 16660467977, 16353027930,
  16044637634, 15735231706, 15424850694, 15113468126, 14801046887, 14487612836, 14173105813, 13857561242, 13540904727, 13223157470,
  12904290679, 12584283532, 12263120118, 11940776164, 11617226193, 11292451307, 10966427872, 10639131389, 10310538132, 9980615792,
  9649360331, 9316716419, 8982652228, 8647134198, 8310126596, 7971591227, 7631488312, 7289774295, 6946403751, 6601327341,
  6254503619, 5905860721, 5555336848, 5202864973, 4848371573, 4491775959, 4132989705, 3771914251, 3408444035, 3042447963,
  2673785071, 2302293255, 1927782931, 1550031577, 1168767533, 783659020, 394285573, 0]

private def eVec130 : List Nat :=
[0, 4064922, 8125979, 12183130, 16236334, 20285549, 24330736, 28371853, 32408861, 36441718,
  40470385, 44494820, 48514985, 52530838, 56542340, 60549451, 64552131, 68550340, 72544038, 76533186,
  80517745, 84497675, 88472936, 92443489, 96409296, 100370317, 104326512, 108277845, 112224274, 116165763,
  120102271, 124033761, 127960194, 131881532, 135797737, 139708770, 143614593, 147515169, 151410459, 155300426,
  159185031, 163064239, 166938010, 170806307, 174669094, 178526332, 182377985, 186224017, 190064389, 193899064,
  197728008, 201551181, 205368549, 209180075, 212985722, 216785454, 220579234, 224367028, 228148799, 231924510,
  235694127, 239457613, 243214934, 246966053, 250710936, 254449547, 258181850, 261907812, 265627396, 269340568,
  273047294, 276747539, 280441268, 284128446, 287809041, 291483016, 295150339, 298810975, 302464890, 306112050,
  309752422, 313385973, 317012668, 320632475, 324245360, 327851290, 331450232, 335042152, 338627019, 342204800,
  345775461, 349338970, 352895296, 356444405, 359986266, 363520846, 367048113, 370568036, 374080584, 377585723,
  381083423, 384573652, 388056380, 391531574, 394999204, 398459239, 401911649, 405356401, 408793466, 412222813,
  415644412, 419058233, 422464245, 425862418, 429252722, 432635129, 436009607, 439376127, 442734660, 446085176,
  449427647, 452762043, 456088335, 459406493, 462716491, 466018298, 469311886, 472597227, 475874292, 479143054,
  482403484, 485655554, 488899236, 492134503, 495361327, 498579681, 501789536, 504990867, 508183646, 511367845,
  514543438, 517710399, 520868699, 524018314, 527159217, 530291380, 533414779, 536529387, 539635178, 542732127,
  545820207, 548899393, 551969660, 555030982, 558083334, 561126691, 564161029, 567186322, 570202545, 573209674,
  576207685, 579196553, 582176254, 585146764, 588108059, 591060115, 594002909, 596936416, 599860613, 602775478,
  605680986, 608577115, 611463841, 614341142, 617208996, 620067379, 622916269, 625755643, 628585480, 631405758,
  634216454, 637017546, 639809013, 642590834, 645362986, 648125449, 650878201, 653621221, 656354488, 659077981,
  661791680, 664495565, 667189614, 669873807, 672548124, 675212545, 677867050, 680511620, 683146234, 685770873,
  688385517, 690990148, 693584746, 696169292, 698743767, 701308152, 703862429, 706406579, 708940584, 711464425,
  713978085, 716481545, 718974787, 721457793, 723930547, 726393030, 728845225, 731287115, 733718683, 736139911,
  738550783, 740951283, 743341393, 745721096, 748090378, 750449221, 752797610, 755135528, 757462959, 759779889,
  762086300, 764382179, 766667510, 768942277, 771206465, 773460060, 775703046, 777935410, 780157136, 782368210,
  784568618, 786758346, 788937380, 791105706, 793263309, 795410178, 797546297, 799671654, 801786236, 803890029,
  805983020, 808065197, 810136547, 812197058, 814246716, 816285510, 818313428, 820330457, 822336586, 824331802,
  826316095, 828289452, 830251862, 832203315, 834143798, 836073301, 837991814, 839899324, 841795822, 843681298,
  845555740, 847419139, 849271485, 851112768, 852942977, 854762104, 856570138, 858367071, 860152892, 861927594,
  863691166, 865443600, 867184887, 868915019, 870633987, 872341782, 874038397, 875723823, 877398052, 879061077,
  880712890, 882353483, 883982849, 885600980, 887207869, 888803510, 890387894, 891961016, 893522869, 895073446,
  896612741, 898140747, 899657459, 901162869, 902656974, 904139766, 905611240, 907071390, 908520212, 909957699,
  911383847, 912798651, 914202106, 915594207, 916974949, 918344329, 919702341, 921048982, 922384247, 923708132,
  925020634, 926321749, 927611473, 928889803, 930156736, 931412267, 932656395, 933889116, 935110428, 936320327,
  937518812, 938705879, 939881526, 941045752, 942198554, 943339930, 944469879, 945588398, 946695486, 947791143,
  948875365, 949948153, 951009506, 952059421, 953097899, 954124939, 955140541, 956144703, 957137426, 958118709,
  959088553, 960046958, 960993923, 961929449, 962853537, 963766187, 964667400, 965557177, 966435518, 967302425,
  968157899, 969001942, 969834555, 970655739, 971465496, 972263828, 973050737, 973826226, 974590296, 975342949,
  976084189, 976814017, 977532437, 978239452, 978935064, 979619276, 980292091, 980953514, 981603547, 982242195,
  982869460, 983485346, 984089858, 984683000, 985264776, 985835190, 986394246, 986941949, 987478305, 988003317,
  988516990, 989019331, 989510343, 989990032, 990458403, 990915463, 991361216, 991795669, 992218827, 992630697,
  993031284, 993420595, 993798636, 994165413, 994520933, 994865204, 995198231, 995520022, 995830583, 996129923,
  996418047, 996694964, 996960682, 997215207, 997458547, 997690711, 997911706, 998121541, 998320223, 998507761,
  998684164, 998849440, 999003597, 999146644, 999278591, 999399446, 999509218, 999607917, 999695551, 999772131,
  999837666, 999892164, 999935637, 999968094, 999989545, 1000000000, 999999469, 999987962, 999965491, 999932064,
  999887694, 999832389, 999766163, 999689024, 999600985, 999502056, 999392249, 999271574, 999140044, 998997670,
  998844463, 998680435, 998505599, 998319965, 998123547, 997916356, 997698405, 997469706, 997230271, 996980114,
  996719246, 996447682, 996165433, 995872513, 995568935, 995254713, 994929859, 994594387, 994248312, 993891646,
  993524404, 993146599, 992758245, 992359358, 991949950, 991530037, 991099633, 990658753, 990207410, 989745621,
  989273400, 988790762, 988297723, 987794297, 987280500, 986756347, 986221855, 985677038, 985121913, 984556495,
  983980801, 983394846, 982798646, 982192219, 981575581, 980948747, 980311735, 979664561, 979007242, 978339796,
  977662238, 976974587, 976276859, 975569071, 974851242, 974123388, 973385527, 972637677, 971879856, 971112081,
  970334371, 969546742, 968749215, 967941806, 967124534, 966297418, 965460476, 964613726, 963757187, 962890878,
  962014818, 961129026, 960233520, 959328320, 958413445, 957488914, 956554746, 955610960, 954657578, 953694616,
  952722096, 951740037, 950748459, 949747382, 948736825, 947716808, 946687352, 945648476, 944600202, 943542548,
  942475536, 941399186, 940313517, 939218552, 938114309, 937000811, 935878077, 934746129, 933604986, 932454671,
  931295204, 930126606, 928948898, 927762101, 926566236, 925361325, 924147388, 922924448, 921692525, 920451641,
  919201817, 917943076, 916675437, 915398924, 914113557, 912819359, 911516351, 910204555, 908883993, 907554686,
  906216657, 904869928, 903514521, 902150458, 900777761, 899396455, 898006562, 896608104, 895201106, 893785589,
  892361579, 890929099, 889488172, 888038823, 886581075, 885114953, 883640481, 882157683, 880666585, 879167211,
  877659585, 876143733, 874619679, 873087450, 871547069, 869998562, 868441955, 866877273, 865304542, 863723788,
  862135035, 860538311, 858933640, 857321049, 855700565, 854072212, 852436017, 850792007, 849140208, 847480645,
  845813347, 844138338, 842455646, 840765297, 839067318, 837361735, 835648575, 833927865, 832199632, 830463902,
  828720702, 826970059, 825212001, 823446553, 821673743, 819893598, 818106146, 816311412, 814509423, 812700208,
  810883793, 809060205, 807229472, 805391619, 803546675, 801694666, 799835620, 797969564, 796096525, 794216529,
  792329604, 790435778, 788535076, 786627527, 784713157, 782791994, 780864064, 778929394, 776988012, 775039945,
  773085218, 771123860, 769155898, 767181357, 765200266, 763212651, 761218539, 759217956, 757210930, 755197487,
  753177654, 751151457, 749118924, 747080081, 745034954, 742983571, 740925957, 738862139, 736792144, 734715997,
  732633726, 730545357, 728450915, 726350428, 724243921, 722131420, 720012952, 717888543, 715758219, 713622005,
  711479927, 709332012, 707178285, 705018772, 702853499, 700682491, 698505774, 696323374, 694135315, 691941624,
  689742325, 687537445, 685327008, 683111040, 680889565, 678662609, 676430196, 674192353, 671949103, 669700472,
  667446500, 665187230, 662922701, 660652954, 658378030, 656097968, 653812808, 651522588, 649227348, 646927127,
  644621962, 642311893, 639996955, 637677188, 635352628, 633023311, 630689275, 628350557, 626007190, 623659213,
  621306660, 618949566, 616587966, 614221895, 611851387, 609476477, 607097198, 604713584, 602325668, 599933483,
  597537063, 595136439, 592731645, 590322711, 587909671, 585492555, 583071395, 580646222, 578217067, 575783960,
  573346933, 570906014, 568461235, 566012624, 563560211, 561104026, 558644098, 556180454, 553713125, 551242137,
  548767520, 546289302, 543807509, 541322169, 538833311, 536340960, 533845144, 531345889, 528843222, 526337169,
  523827755, 521315008, 518798953, 516279614, 513757018, 511231189, 508702152, 506169932, 503634553, 501096040,
  498554417, 496009708, 493461935, 490911124, 488357297, 485800478, 483240690, 480677954, 478112295, 475543734,
  472972295, 470397998, 467820866, 465240921, 462658185, 460072679, 457484423, 454893440, 452299751, 449703376,
  447104335, 444502650, 441898341, 439291427, 436681930, 434069868, 431455261, 428838130, 426218493, 423596370,
  420971780, 418344742, 415715275, 413083397, 410449127, 407812483, 405173484, 402532147, 399888492, 397242534,
  394594293, 391943786, 389291030, 386636043, 383978842, 381319443, 378657863, 375994121, 373328231, 370660211,
  367990076, 365317844, 362643531, 359967152, 357288723, 354608260, 351925778, 349241294, 346554823, 343868352,
  341181881, 338495410, 335808939, 333122468, 330435997, 327749526, 325063055, 322376584, 319690113, 317003642,
  314317171, 311630700, 308944229, 306257758, 303571287, 300884816, 298198345, 295511874, 292825403, 290138932,
  287452461, 284765990, 282079519, 279393048, 276706577, 274020106, 271333635, 268647164, 265960693, 263274222,
  260587751, 257901280, 255214809, 252528338, 249841867, 247155396, 244468925, 241782454, 239095983, 236409512,
  233723041, 231036570, 228350099, 225663628, 222977157, 220290686, 217604215, 214917744, 212231273, 209544802,
  206858331, 204171860, 201485389, 198798918, 196112447, 193425976, 190739505, 188053034, 185366563, 182680092,
  179993621, 177307150, 174620679, 171934208, 169247736, 166561264, 163874792, 161188320, 158501848, 155815376,
  153128904, 150442432, 147755960, 145069488, 142383016, 139696544, 137010072, 134323600, 131637128, 128950656,
  126264184, 123577712, 120891240, 118204768, 115518296, 112831824, 110145352, 107458880, 104772408, 102085936,
  99399464, 96712992, 94026520, 91340048, 88653576, 85967104, 83280632, 80594160, 77907688, 75221216,
  72534744, 69848272, 67161800, 64475328, 61788856, 59102384, 56415912, 53729440, 51042968, 48356496,
  45670024, 42983552, 40297080, 37610608, 34924136, 32237664, 29551192, 26864720, 24178248, 21491776,
  18805304, 16118832, 13432360, 10745888, 8059416, 5372944, 2686472, 0]

private def u130 : List Nat :=
[0, 344519628, 688319750, 1031400367, 1373761479, 1715403086, 2056325188, 2396527785, 2736010877, 3074774464,
  3412818546, 3750143123, 4086748195, 4422633762, 4757799824, 5092246381, 5425973433, 5758980980, 6091269022, 6422837559,
  6753686590, 7083816116, 7413226137, 7741916653, 8069887664, 8397139169, 8723671169, 9049483664, 9374576653, 9698950137,
  10022604116, 10345538589, 10667753557, 10989249020, 11310024977, 11630081429, 11949418375, 12268035816, 12585933752, 12903112182,
  13219571107, 13535310526, 13850330440, 14164630848, 14478211751, 14791073148, 15103215040, 15414637426, 15725340307, 16035323682,
  16344587552, 16653131916, 16960956775, 17268062128, 17574447976, 17880114318, 18185061155, 18489288486, 18792796312, 19095584633,
  19397653448, 19699002758, 19999632563, 20299542862, 20598733656, 20897204945, 21194956729, 21491989008, 21788301781, 22083895049,
  22378768812, 22672923070, 22966357823, 23259073071, 23551068815, 23842345054, 24132901788, 24422739017, 24711856742, 25000254962,
  25287933677, 25574892888, 25861132594, 26146652796, 26431453493, 26715534686, 26998896374, 27281538558, 27563461238, 27844664413,
  28125148084, 28404912251, 28683956914, 28962282073, 29239887728, 29516773878, 29792940524, 30068387666, 30343115304, 30617123438,
  30890412068, 31162981194, 31434830816, 31705960934, 31976371548, 32246062658, 32515034263, 32783286364, 33050818961, 33317632054,
  33583725643, 33849099727, 34113754307, 34377689383, 34640904954, 34903401021, 35165177583, 35426234641, 35686572194, 35946190242,
  36205088786, 36463267825, 36720727359, 36977467388, 37233487912, 37488788930, 37743370443, 37997232451, 38250374953, 38502797950,
  38754501441, 39005485426, 39255749905, 39505294878, 39754120345, 40002226306, 40249612762, 40496279711, 40742227153, 40987455089,
  41231963518, 41475752440, 41718821855, 41961171763, 42202802165, 42443713059, 42683904446, 42923376326, 43162128699, 43400161565,
  43637474923, 43874068774, 44109943117, 44345097953, 44579533281, 44813249102, 45046245415, 45278522221, 45510079519, 45740917310,
  45971035593, 46200434369, 46429113638, 46657073399, 46884313653, 47110834400, 47336635640, 47561717373, 47786079599, 48009722318,
  48232645530, 48454849236, 48676333435, 48897098128, 49117143315, 49336468996, 49555075172, 49772961842, 49990129007, 50206576667,
  50422304822, 50637313473, 50851602620, 51065172263, 51278022402, 51490153037, 51701564169, 51912255798, 52122227924, 52331480548,
  52540013670, 52747827290, 52954921408, 53161296025, 53366951141, 53571886756, 53776102870, 53979599484, 54182376597, 54384434210,
  54585772323, 54786390937, 54986290051, 55185469665, 55383929780, 55581670396, 55778691513, 55974993131, 56170575249, 56365437868,
  56559580988, 56753004609, 56945708731, 57137693354, 57328958477, 57519504101, 57709330225, 57898436850, 58086823975, 58274491599,
  58461439723, 58647668346, 58833177468, 59017967089, 59202037208, 59385387825, 59568018940, 59749930552, 59931122661, 60111595266,
  60291348367, 60470381964, 60648696056, 60826290642, 61003165722, 61179321295, 61354757361, 61529473920, 61703470971, 61876748513,
  62049306546, 62221145069, 62392264081, 62562663582, 62732343572, 62901304050, 63069545015, 63237066467, 63403868406, 63569950830,
  63735313740, 63899957135, 64063881014, 64227085377, 64389570224, 64551335554, 64712381367, 64872707662, 65032314440, 65191201700,
  65349369441, 65506817664, 65663546368, 65819555554, 65974845221, 66129415369, 66283265998, 66436397108, 66588808700, 66740500773,
  66891473328, 67041726365, 67191259884, 67340073886, 67488168371, 67635543340, 67782198793, 67928134730, 68073351153, 68217848062,
  68361625457, 68504683340, 68647021711, 68788640572, 68929539923, 69069719765, 69209180100, 69347920929, 69485942252, 69623244071,
  69759826388, 69895689203, 70030832518, 70165256335, 70298960654, 70431945478, 70564210807, 70695756644, 70826582989, 70956689845,
  71086077213, 71214745094, 71342693490, 71469922403, 71596431834, 71722221784, 71847292255, 71971643248, 72095274765, 72218186807,
  72340379375, 72461852471, 72582606095, 72702640248, 72821954931, 72940550145, 73058425890, 73175582167, 73292018975, 73407736315,
  73522734187, 73637012590, 73750571524, 73863410989, 73975530983, 74086931506, 74197612556, 74307574133, 74416816235, 74525338860,
  74633142006, 74740225672, 74846589856, 74952234555, 75057159767, 75161365490, 75264851721, 75367618457, 75469665696, 75570993435,
  75671601671, 75771490401, 75870659622, 75969109330, 76066839523, 76163850197, 76260141349, 76355712976, 76450565074, 76544697640,
  76638110671, 76730804163, 76822778114, 76914032520, 77004567378, 77094382685, 77183478438, 77271854634, 77359511271, 77446448345,
  77532665854, 77618163796, 77702942168, 77787000969, 77870340196, 77952959848, 78034859923, 78116040419, 78196501335, 78276242671,
  78355264425, 78433566597, 78511149187, 78588012194, 78664155619, 78739579462, 78814283724, 78888268405, 78961533507, 79034079031,
  79105904979, 79177011353, 79247398156, 79317065389, 79386013056, 79454241160, 79521749704, 79588538691, 79654608126, 79719958013,
  79784588357, 79848499162, 79911690433, 79974162176, 80035914396, 80096947098, 80157260289, 80216853976, 80275728164, 80333882861,
  80391318073, 80448033807, 80504030071, 80559306872, 80613864218, 80667702116, 80720820575, 80773219602, 80824899205, 80875859392,
  80926100172, 80975621552, 81024423540, 81072506145, 81119869374, 81166513236, 81212437738, 81257642887, 81302128691, 81345895158,
  81388942294, 81431270105, 81472878598, 81513767779, 81553937653, 81593388225, 81632119499, 81670131479, 81707424168, 81743997569,
  81779851683, 81814986512, 81849402055, 81883098311, 81916075278, 81948332953, 81979871331, 82010690407, 82040790173, 82070170621,
  82098831741, 82126773520, 82153995945, 82180499001, 82206282671, 82231346938, 82255691783, 82279317187, 82302223130, 82324409590,
  82345876546, 82366623977, 82386651860, 82405960172, 82424548892, 82442417996, 82459567463, 82475997270, 82491707395, 82506697817,
  82520968515, 82534519468, 82547350656, 82559462060, 82570853661, 82581525441, 82591477383, 82600709472, 82609221692, 82617014029,
  82624086471, 82630439005, 82636071621, 82640984309, 82645177061, 82648649870, 82651402730, 82653435637, 82654748588, 82655341581,
  82655214616, 82654367694, 82652800817, 82650513989, 82647507216, 82643780506, 82639333866, 82634167308, 82628280842, 82621674482,
  82614348243, 82606302140, 82597536192, 82588050417, 82577844836, 82566919471, 82555274345, 82542909483, 82529824910, 82516020654,
  82501496742, 82486253205, 82470290072, 82453607376, 82436205149, 82418083424, 82399242236, 82379681621, 82359401614, 82338402252,
  82316683573, 82294245615, 82271088416, 82247212016, 82222616454, 82197301769, 82171268001, 82144515190, 82117043377, 82088852601,
  82059942901, 82030314317, 81999966888, 81968900652, 81937115647, 81904611910, 81871389478, 81837448385, 81802788666, 81767410354,
  81731313480, 81694498074, 81656964164, 81618711777, 81579740938, 81540051669, 81499643990, 81458517919, 81416673470, 81374110656,
  81330829487, 81286829968, 81242112102, 81196675887, 81150521319, 81103648389, 81056057084, 81007747385, 80958719270, 80908972712,
  80858507677, 80807324127, 80755422016, 80702801294, 80649461903, 80595403778, 80540626847, 80485131029, 80428916237, 80371982373,
  80314329332, 80255956997, 80196865242, 80137053930, 80076522912, 80015272026, 79953301098, 79890609940, 79827198347, 79763066099,
  79698212957, 79632638701, 79566343130, 79499326059, 79431587319, 79363126758, 79293944239, 79224039646, 79153412874, 79082063832,
  79009992444, 78937198648, 78863682395, 78789443650, 78714482391, 78638798608, 78562392303, 78485263489, 78407412192, 78328838447,
  78249542301, 78169523812, 78088783045, 78007320076, 77925134991, 77842227883, 77758598854, 77674248014, 77589175480, 77503381377,
  77416865837, 77329628998, 77241671005, 77152992009, 77063592165, 76973471634, 76882630582, 76791069179, 76698787600, 76605786022,
  76512064627, 76417623604, 76322463156, 76226583485, 76129984797, 76032667297, 75934631191, 75835876685, 75736403985, 75636213297,
  75535304830, 75433678792, 75331335389, 75228274824, 75124497298, 75020003009, 74914792152, 74808864918, 74702221494, 74594862063,
  74486786803, 74377995888, 74268489486, 74158267759, 74047330863, 73935678948, 73823312160, 73710230639, 73596434515, 73481923911,
  73366698940, 73250759706, 73134106305, 73016738821, 72898657329, 72779861892, 72660352561, 72540129376, 72419192365, 72297541542,
  72175176908, 72052098451, 71928306146, 71803799949, 71678579803, 71552645633, 71425997348, 71298634840, 71170557980, 71041766624,
  70912260605, 70782039737, 70651103813, 70519452604, 70387085859, 70254003302, 70120204633, 69985689526, 69850457629, 69714508562,
  69577841918, 69440457258, 69302354115, 69163531988, 69023990343, 68883728611, 68742746186, 68601042424, 68458616639, 68315468105,
  68171596050, 68026999658, 67881678063, 67735630348, 67588855542, 67441352617, 67293120483, 67144157987, 66994463907, 66844036946,
  66692875730, 66540978800, 66388344604, 66234971491, 66080857700, 65926001350, 65770400424, 65614052752, 65456955990, 65299107584,
  65140509656, 64981164374, 64821073786, 64660239779, 64498664285, 64336349200, 64173297103, 64009509212, 63844987354, 63679733318,
  63513748856, 63347035683, 63179595476, 63011429876, 62842540485, 62672928823, 62502596417, 62331544758, 62159775298, 61987289453,
  61814088598, 61640174025, 61465547035, 61290208890, 61114160814, 60937403993, 60759939524, 60581768515, 60402892036, 60223311116,
  60043026745, 59862039874, 59680351413, 59497962233, 59314873110, 59131084834, 58946598154, 58761413777, 58575532369, 58388954554,
  58201681589, 58013715246, 57825055891, 57635703959, 57445659727, 57254923426, 57063495362, 56871375676, 56678564464, 56485062505,
  56290869795, 56095986282, 55900411866, 55704146399, 55507189683, 55309541470, 55111201594, 54912169704, 54712445396, 54512028214,
  54310917787, 54109113548, 53906614875, 53703421234, 53499531886, 53294946478, 53089664299, 52883684425, 52677005870, 52469627585,
  52261548455, 52052767462, 51843283354, 51633094812, 51422200445, 51210598789, 50998288480, 50785267900, 50571535355, 50357089068,
  50141927444, 49926048677, 49709450470, 49492130857, 49274087683, 49055318524, 48835821173, 48615592978, 48394631581, 48172934067,
  47950497709, 47727319579, 47503396610, 47278725638, 47053303335, 46827126204, 46600190628, 46372492838, 46144028904, 45914794745,
  45684786061, 45453998556, 45222427540, 44990068115, 44756915162, 44522963327, 44288207004, 44052640322, 43816257122, 43579050943,
  43341014993, 43102142214, 42862425049, 42621855525, 42380425214, 42138125187, 41894945963, 41650877454, 41405908891, 41160028777,
  40913224694, 40665483236, 40416789852, 40167128645, 39916482130, 39664830864, 39412153004, 39158423640, 38903613074, 38648326860,
  38392572920, 38136337875, 37879602740, 37622375458, 37364653147, 37106526503, 36847821225, 36588617599, 36328912614, 36068703217,
  35807986312, 35546758761, 35285017383, 35022758951, 34759974291, 34496665990, 34232830679, 33968464942, 33703565311, 33438128266,
  33172144046, 32905615223, 32638538115, 32370908997, 32102724061, 31833972985, 31564658328, 31294776126, 31024322323, 30753292811,
  30481683415, 30209489892, 29936707925, 29663326200, 29389347190, 29114766358, 28839579084, 28563780668, 28287366329, 28010418973,
  27733006978, 27454949005, 27176254667, 26896903685, 26616890559, 26336225076, 26054886148, 25772867981, 25490259693, 25206960090,
  24922962992, 24638262123, 24352851046, 24066723205, 23779871922, 23492307495, 23204005762, 22914959601, 22625161696, 22334622601,
  22043316637, 21751236014, 21458391439, 21164755975, 20870378815, 20575213100, 20279230575, 19982422234, 19684778799, 19386290774,
  19086969269, 18786783373, 18485722804, 18183777022, 17880935146, 17577208488, 17272563033, 16966986926, 16660467978, 16353027931,
  16044637635, 15735231707, 15424850695, 15113468127, 14801046888, 14487612837, 14173105814, 13857561243, 13540904728, 13223157471,
  12904290680, 12584283533, 12263120119, 11940776165, 11617226194, 11292451308, 10966427873, 10639131390, 10310538133, 9980615793,
  9649360332, 9316716420, 8982652229, 8647134199, 8310126597, 7971591228, 7631488313, 7289774296, 6946403752, 6601327342,
  6254503620, 5905860722, 5555336849, 5202864974, 4848371574, 4491775960, 4132989706, 3771914252, 3408444036, 3042447964,
  2673785072, 2302293256, 1927782932, 1550031578, 1168767534, 783659021, 394285574, 0]

private def c169_out : List Nat :=
[0, 322970410, 645304885, 967003143, 1288064903, 1608489883, 1928277804, 2247428386, 2565941351, 2883816420,
  3201053316, 3517651763, 3833611485, 4148932206, 4463613652, 4777655549, 5091057624, 5403819604, 5715941218, 6027422195,
  6338262264, 6648461156, 6958018601, 7266934332, 7575208080, 7882839579, 8189828563, 8496174766, 8801877923, 9106937770,
  9411354043, 9715126480, 10018254819, 10320738798, 10622578157, 10923772636, 11224321975, 11524225916, 11823484201, 12122096573,
  12420062775, 12717382551, 13014055646, 13310081806, 13605460777, 13900192305, 14194276139, 14487712026, 14780499716, 15072638958,
  15364129503, 15654971101, 15945163504, 16234706465, 16523599737, 16811843073, 17099436228, 17386378957, 17672671016, 17958312162,
  18243302151, 18527640741, 18811327691, 19094362760, 19376745708, 19658476296, 19939554285, 20219979436, 20499751513, 20778870278,
  21057335495, 21335146929, 21612304346, 21888807511, 22164656190, 22439850151, 22714389162, 22988272991, 23261501408, 23534074182,
  23805991084, 24077251886, 24347856359, 24617804275, 24887095408, 25155729531, 25423706419, 25691025847, 25957687591, 26223691427,
  26489037132, 26753724484, 27017753261, 27281123242, 27543834206, 27805885934, 28067278207, 28328010806, 28588083513, 28847496111,
  29106248384, 29364340115, 29621771089, 29878541091, 30134649907, 30390097324, 30644883129, 30899007110, 31152469055, 31405268753,
  31657405993, 31908880566, 32159692263, 32409840876, 32659326196, 32908148016, 33156306130, 33403800332, 33650630416, 33896796177,
  34142297412, 34387133916, 34631305487, 34874811923, 35117653021, 35359828581, 35601338402, 35842182285, 36082360030, 36321871439,
  36560716313, 36798894456, 37036405670, 37273249759, 37509426528, 37744935782, 37979777327, 38213950969, 38447456514, 38680293771,
  38912462547, 39143962651, 39374793893, 39604956082, 39834449030, 40063272547, 40291426445, 40518910537, 40745724635, 40971868554,
  41197342107, 41422145110, 41646277378, 41869738727, 42092528974, 42314647936, 42536095431, 42756871277, 42976975294, 43196407301,
  43415167119, 43633254569, 43850669472, 44067411651, 44283480928, 44498877126, 44713600070, 44927649584, 45141025493, 45353727623,
  45565755800, 45777109852, 45987789605, 46197794888, 46407125530, 46615781359, 46823762206, 47031067901, 47237698275, 47443653160,
  47648932387, 47853535790, 48057463201, 48260714455, 48463289386, 48665187829, 48866409619, 49066954592, 49266822585, 49466013435,
  49664526979, 49862363055, 50059521503, 50256002161, 50451804869, 50646929467, 50841375795, 51035143695, 51228233008, 51420643576,
  51612375242, 51803427849, 51993801240, 52183495259, 52372509750, 52560844558, 52748499528, 52935474506, 53121769338, 53307383870,
  53492317950, 53676571424, 53860144141, 54043035949, 54225246696, 54406776232, 54587624406, 54767791069, 54947276071, 55126079262,
  55304200494, 55481639619, 55658396490, 55834470959, 56009862879, 56184572103, 56358598486, 56531941883, 56704602148, 56876579137,
  57047872706, 57218482712, 57388409011, 57557651461, 57726209920, 57894084246, 58061274298, 58227779936, 58393601019, 58558737408,
  58723188964, 58886955548, 59050037022, 59212433249, 59374144092, 59535169415, 59695509081, 59855162955, 60014130903, 60172412790,
  60330008482, 60486917846, 60643140750, 60798677062, 60953526650, 61107689383, 61261165131, 61413953764, 61566055153, 61717469169,
  61868195684, 62018234571, 62167585703, 62316248953, 62464224196, 62611511307, 62758110161, 62904020634, 63049242603, 63193775944,
  63337620536, 63480776257, 63623242985, 63765020601, 63906108984, 64046508015, 64186217575, 64325237546, 64463567810, 64601208249,
  64738158748, 64874419190, 65009989460, 65144869442, 65279059023, 65412558088, 65545366524, 65677484218, 65808911058, 65939646931,
  66069691726, 66199045333, 66327707640, 66455678538, 66582957917, 66709545668, 66835441682, 66960645850, 67085158065, 67208978219,
  67332106204, 67454541914, 67576285242, 67697336082, 67817694327, 67937359872, 68056332611, 68174612438, 68292199249, 68409092938,
  68525293401, 68640800532, 68755614227, 68869734382, 68983160891, 69095893650, 69207932554, 69319277499, 69429928379, 69539885089,
  69649147524, 69757715578, 69865589145, 69972768119, 70079252393, 70185041860, 70290136412, 70394535942, 70498240341, 70601249502,
  70703563316, 70805181675, 70906104471, 71006331595, 71105862940, 71204698398, 71302837861, 71400281222, 71497028373, 71593079208,
  71688433621, 71783091506, 71877052758, 71970317271, 72062884941, 72154755665, 72245929339, 72336405861, 72426185129, 72515267042,
  72603651499, 72691338401, 72778327649, 72864619145, 72950212791, 73035108491, 73119306150, 73202805673, 73285606966, 73367709936,
  73449114491, 73529820540, 73609827994, 73689136763, 73767746759, 73845657895, 73922870085, 73999383244, 74075197288, 74150312134,
  74224727700, 74298443905, 74371460669, 74443777914, 74515395562, 74586313536, 74656531761, 74726050162, 74794868665, 74862987198,
  74930405689, 74997124067, 75063142262, 75128460206, 75193077830, 75256995068, 75320211853, 75382728120, 75444543805, 75505658844,
  75566073174, 75625786732, 75684799457, 75743111289, 75800722167, 75857632032, 75913840825, 75969348487, 76024154961, 76078260189,
  76131664114, 76184366680, 76236367831, 76287667510, 76338265662, 76388162232, 76437357164, 76485850403, 76533641893, 76580731580,
  76627119408, 76672805322, 76717789266, 76762071184, 76805651020, 76848528718, 76890704220, 76932177468, 76972948404, 77013016970,
  77052383105, 77091046748, 77129007838, 77166266312, 77202822106, 77238675154, 77273825390, 77308272746, 77342017152, 77375058536,
  77407396825, 77439031944, 77469963816, 77500192360, 77529717495, 77558539136, 77586657196, 77614071584, 77640782207, 77666788968,
  77692091767, 77716690500, 77740585059, 77763775333, 77786261205, 77808042554, 77829119253, 77849491171, 77869158171, 77888120109,
  77906376836, 77923928194, 77940774017, 77956914133, 77972348381, 77987076616, 78001098709, 78014414543, 78027024012, 78038927024,
  78050123497, 78060613361, 78070396558, 78079473041, 78087842773, 78095505729, 78102461893, 78108711260, 78114253836, 78119089636,
  78123218684, 78126641015, 78129356673, 78131365711, 78132668190, 78133264181, 78133153763, 78132337024, 78130814061, 78128584979,
  78125649891, 78122008917, 78117662186, 78112609833, 78106852000, 78100388837, 78093220500, 78085347151, 78076768960, 78067486102,
  78057498759, 78046807118, 78035411373, 78023311723, 78010508372, 77997001531, 77982791415, 77967878244, 77952262242, 77935943642,
  77918922677, 77901199586, 77882774611, 77863647999, 77843820000, 77823290868, 77802060860, 77780130238, 77757499265, 77734168209,
  77710137339, 77685406929, 77659977253, 77633848589, 77607021217, 77579495419, 77551271478, 77522349680, 77492730312, 77462413662,
  77431400020, 77399689676, 77367282922, 77334180050, 77300381353, 77265887124, 77230697657, 77194813245, 77158234182, 77120960761,
  77082993275, 77044332016, 77004977276, 76964929348, 76924188530, 76882755119, 76840629409, 76797811693, 76754302261, 76710101401,
  76665209399, 76619626536, 76573353095, 76526389355, 76478735591, 76430392076, 76381359077, 76331636857, 76281225676, 76230125790,
  76178337449, 76125860898, 76072696379, 76018844127, 75964304373, 75909077341, 75853163250, 75796562313, 75739274738, 75681300728,
  75622640478, 75563294177, 75503262005, 75442544135, 75381140733, 75319051957, 75256277955, 75192818868, 75128674827, 75063845954,
  74998332363, 74932134156, 74865251426, 74797684256, 74729432719, 74660496876, 74590876776, 74520572457, 74449583943, 74377911248,
  74305554371, 74232513299, 74158788004, 74084378444, 74009284562, 73933506287, 73857043530, 73779896187, 73702064137, 73623547242,
  73544345344, 73464458268, 73383885818, 73302627779, 73220683916, 73138053971, 73054737664, 72970734692, 72886044726, 72800667411,
  72714602368, 72627849187, 72540407431, 72452276632, 72363456289, 72273945869, 72183744803, 72092852484, 72001268266, 71908991461,
  71816021337, 71722357114, 71627997961, 71532942994, 71437191269, 71340741779, 71243593447, 71145745120, 71047195559, 70947943429,
  70847987286, 70747325552, 70645960098, 70543893136, 70441127028, 70337663562, 70233504505, 70128651579, 70023106508, 69916870996,
  69809946726, 69702335359, 69594038510, 69485057797, 69375394819, 69265051152, 69154028352, 69042327927, 68929951336, 68816900072,
  68703175661, 68588779498, 68473712929, 68357977390, 68241574268, 68124504956, 68006770968, 67888373597, 67769314086, 67649593686,
  67529213684, 67408175287, 67286479681, 67164128029, 67041121475, 66917461139, 66793148151, 66668183618, 66542568595, 66416304115,
  66289391221, 66161830933, 66033624313, 65904772336, 65775275859, 65645135782, 65514352982, 65382928868, 65250863808, 65118158644,
  64984814195, 64850831257, 64716210603, 64580952982, 64445059121, 64308529723, 64171365432, 64033566905, 63895134774, 63756069647,
  63616372108, 63476042717, 63335081972, 63193490385, 63051268441, 62908416602, 62764935304, 62620824918, 62476085830, 62330718400,
  62184722960, 62038099818, 61890849253, 61742971520, 61594466844, 61445335384, 61295577312, 61145192772, 60994181880, 60842544722,
  60690281358, 60537392335, 60383878604, 60229740036, 60074976559, 59919587983, 59763574086, 59606934704, 59449669551, 59291778307,
  59133261182, 58974117785, 58814347692, 58653950443, 58492925544, 58331272464, 58168990636, 58006079557, 57842538584, 57678367035,
  57513564190, 57348129396, 57182061850, 57015360708, 56848025196, 56680054383, 56511447636, 56342204048, 56172322549, 56001802024,
  55830641308, 55658839188, 55486394522, 55313305994, 55139572233, 54965191814, 54790163257, 54614485157, 54438155915, 54261173873,
  54083537310, 53905244642, 53726294125, 53546683635, 53366411303, 53185475112, 53003872840, 52821602428, 52638661475, 52455047803,
  52270758807, 52085792023, 51900144829, 51713814498, 51526798222, 51339093068, 51150695968, 50961603761, 50771813164, 50581320769,
  50390123046, 50198216296, 50005596817, 49812260601, 49618203476, 49423421094, 49227908923, 49031662229, 48834676072, 48636945282,
  48438464450, 48239227908, 48039229773, 47838463773, 47636923306, 47434601410, 47231490730, 47027583474, 46822871372, 46617345618,
  46410996831, 46203814907, 45995788963, 45786907219, 45577156835, 45366523722, 45154992254, 44942544915, 44729161760, 44514818752,
  44300086203, 44085023952, 43869659245, 43653897661, 43437737397, 43221172364, 43004204987, 42786833407, 42569055744, 42350870097,
  42132270159, 41913258381, 41693832802, 41473991441, 41253732296, 41033048821, 40811934387, 40590396036, 40368440895, 40146048353,
  39923211551, 39699947036, 39476247917, 39252116733, 39027575174, 38802587463, 38577146457, 38351254648, 38124919463, 37898128697,
  37670879921, 37443170665, 37214998452, 36986360762, 36757260150, 36527694066, 36297654757, 36067139567, 35836151084, 35604686620,
  35372754094, 35140340125, 34907425725, 34674018834, 34440116567, 34205809618, 33970923683, 33735539045, 33499652689, 33263261560,
  33026362559, 32788952545, 32551028333, 32312586694, 32073618450, 31834126184, 31594106525, 31353556052, 31112471295, 30870848730,
  30628678592, 30385963449, 30142699616, 29898883364, 29654510880, 29409571839, 29164068796, 28917997782, 28671354738, 28424135551,
  28176336041, 27927951960, 27678978988, 27429405806, 27179234882, 26928461673, 26677081555, 26425089823, 26172481690, 25919340058,
  25665733298, 25411480067, 25156589971, 24901042725, 24644832824, 24387970048, 24130433303, 23872216789, 23613409616, 23353910584,
  23093713506, 22832812099, 22571199918, 22308870400, 22045816860, 21782049587, 21517544411, 21252294202, 20986291635, 20719547255,
  20452035374, 20183748192, 19914696408, 19644853074, 19374267372, 19102892433, 18830699990, 18557681027, 18283826254, 18009126162,
  17733591849, 17457192391, 17179917493, 16901756600, 16622698818, 16342755443, 16061892445, 15780097952, 15497359758, 15213699588,
  14929088274, 14643460413, 14356856535, 14069250145, 13780604107, 13490944258, 13200210414, 12908437974, 12615552516, 12321575214,
  12026477247, 11730237762, 11432840817, 11134262104, 10834476109, 10533463898, 10231201795, 9927665257, 9622830513, 9316665204,
  9009165239, 8700275232, 8389963292, 8078195795, 7764936935, 7450148440, 7133790445, 6815819302, 6496189482, 6174851535,
  5851763888, 5526854537, 5200061526, 4871317647, 4540549174, 4207675181, 3872606967, 3535245646, 3195485266, 2853194255,
  2508231052, 2160432786, 1809608848, 1455535286, 1097938290, 736482500, 370740288, 0]

private def c170_m0 : List Nat :=
[0, 290708934, 580815451, 870319507, 1159221058, 1447520059, 1735216466, 2022310235, 2308801322, 2594689684,
  2879975276, 3164658056, 3448737979, 3732215002, 4015089083, 4297360178, 4579028244, 4860093238, 5140555117, 5420413839,
  5699669361, 5978321641, 6256370637, 6533816307, 6810658608, 7086897499, 7362532938, 7637564884, 7911993295, 8185818129,
  8459039346, 8731656904, 9003670763, 9275080881, 9545887218, 9816089734, 10085688388, 10354683140, 10623073950, 10890860778,
  11158043584, 11424622328, 11690596971, 11955967474, 12220733797, 12484895902, 12748453749, 13011407300, 13273756516, 13535501358,
  13796641789, 14057177770, 14317109263, 14576436230, 14835158634, 15093276437, 15350789602, 15607698092, 15864001869, 16119700897,
  16374795139, 16629284559, 16883169120, 17136448785, 17389123519, 17641193286, 17892658050, 18143517776, 18393772428, 18643421971,
  18892466370, 19140905590, 19388739596, 19635968354, 19882591830, 20128609989, 20374022797, 20618830220, 20863032224, 21106628776,
  21349619843, 21592005391, 21833785387, 22074959798, 22315528592, 22555491736, 22794849197, 23033600944, 23271746944, 23509287165,
  23746221576, 23982550145, 24218272840, 24453389630, 24687900484, 24921805371, 25155104260, 25387797121, 25619883922, 25851364634,
  26082239226, 26312507668, 26542169930, 26771225982, 26999675794, 27227519337, 27454756581, 27681387496, 27907412054, 28132830225,
  28357641980, 28581847291, 28805446128, 29028438463, 29250824266, 29472603510, 29693776165, 29914342204, 30134301598, 30353654318,
  30572400337, 30790539626, 31008072157, 31224997902, 31441316833, 31657028922, 31872134141, 32086632463, 32300523860, 32513808304,
  32726485768, 32938556224, 33150019644, 33360876002, 33571125270, 33780767420, 33989802426, 34198230260, 34406050896, 34613264306,
  34819870464, 35025869343, 35231260916, 35436045157, 35640222039, 35843791535, 36046753620, 36249108267, 36450855450, 36651995143,
  36852527320, 37052451956, 37251769025, 37450478501, 37648580359, 37846074573, 38042961119, 38239239971, 38434911105, 38629974496,
  38824430120, 39018277952, 39211517967, 39404150142, 39596174453, 39787590876, 39978399388, 40168599965, 40358192584, 40547177222,
  40735553856, 40923322464, 41110483023, 41297035511, 41482979906, 41668316186, 41853044329, 42037164315, 42220676122, 42403579729,
  42585875115, 42767562260, 42948641144, 43129111747, 43308974049, 43488228031, 43666873673, 43844910957, 44022339864, 44199160375,
  44375372472, 44550976137, 44725971353, 44900358102, 45074136367, 45247306131, 45419867378, 45591820091, 45763164254, 45933899852,
  46104026869, 46273545290, 46442455100, 46610756285, 46778448830, 46945532721, 47112007945, 47277874488, 47443132337, 47607781479,
  47771821902, 47935253593, 48098076540, 48260290732, 48421896158, 48582892806, 48743280666, 48903059727, 49062229978, 49220791410,
  49378744013, 49536087778, 49692822696, 49848948758, 50004465955, 50159374279, 50313673722, 50467364276, 50620445934, 50772918688,
  50924782531, 51076037457, 51226683459, 51376720530, 51526148665, 51674967857, 51823178101, 51970779391, 52117771722, 52264155089,
  52409929487, 52555094911, 52699651356, 52843598818, 52986937293, 53129666776, 53271787263, 53413298751, 53554201235, 53694494711,
  53834179176, 53973254626, 54111721057, 54249578466, 54386826848, 54523466201, 54659496520, 54794917802, 54929730043, 55063933240,
  55197527388, 55330512483, 55462888522, 55594655500, 55725813412, 55856362254, 55986302020, 56115632706, 56244354306, 56372466815,
  56499970226, 56626864533, 56753149729, 56878825807, 57003892759, 57128350577, 57252199253, 57375438777, 57498069139, 57620090329,
  57741502336, 57862305147, 57982498750, 58102083132, 58221058279, 58339424176, 58457180809, 58574328162, 58690866220, 58806794967,
  58922114387, 59036824464, 59150925181, 59264416522, 59377298470, 59489571009, 59601234122, 59712287792, 59822732004, 59932566741,
  60041791987, 60150407726, 60258413942, 60365810620, 60472597745, 60578775303, 60684343279, 60789301659, 60893650430, 60997389579,
  61100519093, 61203038961, 61304949171, 61406249712, 61506940573, 61607021746, 61706493221, 61805354989, 61903607043, 62001249376,
  62098281981, 62194704853, 62290517986, 62385721377, 62480315022, 62574298918, 62667673064, 62760437458, 62852592101, 62944136992,
  63035072133, 63125397526, 63215113174, 63304219081, 63392715252, 63480601692, 63567878407, 63654545405, 63740602694, 63826050282,
  63910888180, 63995116398, 64078734947, 64161743840, 64244143090, 64325932711, 64407112717, 64487683125, 64567643950, 64646995211,
  64725736925, 64803869111, 64881391789, 64958304979, 65034608703, 65110302983, 65185387841, 65259863301, 65333729387, 65406986124,
  65479633537, 65551671653, 65623100499, 65693920103, 65764130492, 65833731696, 65902723744, 65971106667, 66038880495, 66106045259,
  66172600991, 66238547724, 66303885490, 66368614323, 66432734256, 66496245323, 66559147559, 66621440998, 66683125676, 66744201628,
  66804668889, 66864527495, 66923777482, 66982418886, 67040451742, 67097876087, 67154691957, 67210899388, 67266498416, 67321489077,
  67375871406, 67429645439, 67482811211, 67535368757, 67587318112, 67638659310, 67689392384, 67739517367, 67789034292, 67837943191,
  67886244095, 67933937035, 67981022041, 68027499141, 68073368363, 68118629734, 68163283281, 68207329028, 68250766998, 68293597214,
  68335819697, 68377434466, 68418441540, 68458840935, 68498632665, 68537816744, 68576393184, 68614361993, 68651723179, 68688476747,
  68724622701, 68760161041, 68795091765, 68829414869, 68863130346, 68896238187, 68928738379, 68960630906, 68991915750, 69022592890,
  69052662299, 69082123949, 69110977807, 69139223837, 69166861998, 69193892246, 69220314531, 69246128799, 69271334991, 69295933043,
  69319922886, 69343304445, 69366077639, 69388242381, 69409798578, 69430746129, 69451084927, 69470814856, 69489935792, 69508447602,
  69526350144, 69543643285, 69560326902, 69576400881, 69591865122, 69606719533, 69620964030, 69634598537, 69647622987, 69660037320,
  69671841484, 69683035435, 69693619135, 69703592555, 69712955672, 69721708471, 69729850943, 69737383086, 69744304904, 69750616407,
  69756317612, 69761408542, 69765889225, 69769759696, 69773019994, 69775670165, 69777710261, 69779140339, 69779960461, 69780170693,
  69779771107, 69778761779, 69777142789, 69774914222, 69772076167, 69768628717, 69764571968, 69759906020, 69754630978, 69748746949,
  69742254044, 69735152377, 69727442065, 69719123230, 69710195994, 69700660483, 69690516825, 69679765153, 69668405601, 69656438303,
  69643863397, 69630681022, 69616891320, 69602494433, 69587490505, 69571879682, 69555662110, 69538837938, 69521407314, 69503370389,
  69484727312, 69465478235, 69445623309, 69425162686, 69404096518, 69382424957, 69360148154, 69337266261, 69313779429, 69289687809,
  69264991550, 69239690802, 69213785713, 69187276430, 69160163099, 69132445864, 69104124868, 69075200253, 69045672158, 69015540721,
  68984806078, 68953468364, 68921527720, 68888984281, 68855838182, 68822089552, 68787738518, 68752785203, 68717229727, 68681072205,
  68644312752, 68606951477, 68568988486, 68530423879, 68491257752, 68451490195, 68411121293, 68370151126, 68328579769, 68286407291,
  68243633754, 68200259216, 68156283727, 68111707331, 68066530066, 68020751963, 67974373047, 67927393337, 67879812844, 67831631571,
  67782849512, 67733466655, 67683482977, 67632898449, 67581713031, 67529926674, 67477539320, 67424550901, 67370961339, 67316770545,
  67261978420, 67206584855, 67150589730, 67093992912, 67036794257, 66978993608, 66920590796, 66861585638, 66801977938, 66741767487,
  66680954060, 66619537419, 66557517311, 66494893466, 66431665598, 66367833406, 66303396571, 66238354755, 66172707604, 66106454742,
  66039595776, 65972130292, 65904057854, 65835378006, 65766090269, 65696194139, 65625689088, 65554574563, 65482849983, 65410514740,
  65337568197, 65264009686, 65189838508, 65115053930, 65039655183, 64963641462, 64887011922, 64809765676, 64731901794, 64653419298,
  64574317160, 64494594298, 64414249572, 64333281778, 64251689644, 64169471821, 64086626877, 64003153283, 63919049403, 63834313469,
  63748946917, 63662951166, 63576327977, 63489079262, 63401206366, 63312710616, 63223593294, 63133855690, 63043499075, 62952524701,
  62860933802, 62768727568, 62675907196, 62582473865, 62488428734, 62393772945, 62298507593, 62202633730, 62106152441, 62009064847,
  61911371942, 61813074674, 61714174081, 61614671156, 61514566901, 61413862439, 61312558676, 61210656471, 61108156692, 61005060247,
  60901367965, 60797080657, 60692199115, 60586724110, 60480656396, 60373996736, 60266745874, 60158904504, 60050473300, 59941452948,
  59831844114, 59721647506, 59610863749, 59499493353, 59387536873, 59274994841, 59161868322, 59048157348, 58933862424, 58818984033,
  58703522638, 58587478681, 58470852583, 58353644744, 58235855542, 58117485299, 57998534351, 57879003011, 57758891571, 57638200300,
  57516929445, 57395079195, 57272649752, 57149641295, 57026053981, 56901887943, 56777143253, 56651819997, 56525918237, 56399438011,
  56272379333, 56144742191, 56016526550, 55887732349, 55758359460, 55628407772, 55497877146, 55366767418, 55235078396, 55102809862,
  54969962087, 54836535742, 54702530427, 54567945803, 54432781411, 54297036763, 54160711433, 54023804871, 53886316498, 53748246262,
  53609593516, 53470357581, 53330537743, 53190133257, 53049143342, 52907567182, 52765404028, 52622652992, 52479313150, 52335383539,
  52190863266, 52045751290, 51900046530, 51753747977, 51606854467, 51459365133, 51311278837, 51162594282, 51013310125, 50863424976,
  50712937399, 50561846030, 50410149331, 50257845714, 50104933537, 49951411104, 49797276796, 49642528802, 49487165252, 49331184217,
  49174583905, 49017362364, 48859517269, 48701046546, 48541947978, 48382219144, 48221857786, 48060861308, 47899227337, 47736953076,
  47574035868, 47410472903, 47246261265, 47081397961, 46915879872, 46749703749, 46582866250, 46415363912, 46247193150, 46078350259,
  45908831367, 45738632598, 45567749775, 45396178558, 45223914434, 45050952706, 44877288480, 44702916656, 44527831907, 44352028670,
  44175501123, 43998243235, 43820248586, 43641510430, 43462021664, 43281774794, 43100761895, 42918974565, 42736403871, 42553040309,
  42368873656, 42183892918, 41998086207, 41811440584, 41623941867, 41435574349, 41246320442, 41056160145, 40865069390, 40673590834,
  40481722737, 40289524938, 40097024683, 39904127551, 39710831739, 39517131158, 39323028233, 39128521105, 38933607894, 38738286699,
  38542551213, 38346403887, 38149842760, 37952865851, 37755471158, 37557652135, 37359402153, 37160728254, 36961637565, 36762109475,
  36562137125, 36361737062, 36160902395, 35959635663, 35757958555, 35555835296, 35353258742, 35150231385, 34946760652, 34742834338,
  34538450013, 34333605209, 34128297448, 33922524210, 33716288050, 33509586418, 33302411561, 33094760823, 32886636792, 32678036780,
  32468968706, 32259419189, 32049369241, 31838826802, 31627788987, 31416346490, 31204325007, 30991804821, 30778782917, 30565256240,
  30351221691, 30136676129, 29921616369, 29706039182, 29489935389, 29273307575, 29056152368, 28838466347, 28620246042, 28401487929,
  28182182242, 27962331551, 27741932170, 27520980370, 27299472338, 27077397749, 26854759158, 26631552596, 26407774004, 26183419269,
  25958484211, 25732964582, 25506856062, 25280147332, 25052840860, 24824932103, 24596416437, 24367289157, 24137545476, 23907268295,
  23676525987, 23445137208, 23213111564, 22980428770, 22747083321, 22513084997, 22278412703, 22043060640, 21807117918, 21570483338,
  21333150712, 21095113757, 20856366028, 20616900962, 20376711874, 20135809053, 19894168329, 19651782572, 19408644456, 19164764528,
  18920117099, 18674694369, 18428507037, 18181528155, 17933806905, 17685296418, 17435968427, 17185813916, 16934823595, 16682987955,
  16430318094, 16176783088, 15922372642, 15667076201, 15410882871, 15153803948, 14895805402, 14636875361, 14377001619, 14116205901,
  13854459039, 13591695630, 13327956203, 13063214265, 12797432679, 12530637282, 12262767890, 11993859902, 11723838896, 11452726046,
  11180492531, 10907117498, 10632585004, 10356870743, 10079949200, 9801801440, 9522403788, 9241731702, 8959761410, 8676460552,
  8391825039, 8105799484, 7818351996, 7529448951, 7239054543, 6947130500, 6653636956, 6358530264, 6061764896, 5763291401,
  5463068206, 5161023307, 4857094748, 4551215321, 4243311300, 3933301759, 3621097997, 3306601127, 2989705199, 2670278640,
  2348179888, 2023246074, 1695286588, 1364077478, 1029344934, 690753596, 347875836, 0]

private def c170_out : List Nat :=
[0, 289462505, 578324148, 866584897, 1154244720, 1441303584, 1727761456, 2013618304, 2298874097, 2583528802,
  2867582387, 3151034820, 3433886069, 3716136103, 3997784890, 4278832398, 4559278596, 4839123452, 5118366935, 5397009014,
  5675049658, 5952488835, 6229326515, 6505562667, 6781197260, 7056230263, 7330661646, 7604491378, 7877719429, 8150345769,
  8422370367, 8693793194, 8964614219, 9234833412, 9504450744, 9773466185, 10041879706, 10309691277, 10576900868, 10843508451,
  11109513996, 11374917474, 11639718857, 11903918115, 12167515220, 12430510144, 12692902857, 12954693332, 13215881540, 13476467453,
  13736451043, 13995832283, 14254611144, 14512787599, 14770361621, 15027333182, 15283702254, 15539468811, 15794632826, 16049194271,
  16303153120, 16556509346, 16809262923, 17061413825, 17312962025, 17563907497, 17814250215, 18063990153, 18313127285, 18561661586,
  18809593030, 19056921592, 19303647247, 19549769970, 19795289735, 20040206518, 20284520294, 20528231039, 20771338728, 21013843336,
  21255744840, 21497043215, 21737738438, 21977830485, 22217319332, 22456204955, 22694487331, 22932166437, 23169242250, 23405714746,
  23641583902, 23876849696, 24111512105, 24345571106, 24579026677, 24811878796, 25044127440, 25275772587, 25506814215, 25737252302,
  25967086826, 26196317766, 26424945099, 26652968805, 26880388861, 27107205247, 27333417941, 27559026922, 27784032168, 28008433659,
  28232231373, 28455425290, 28678015389, 28900001648, 29121384047, 29342162566, 29562337183, 29781907878, 30000874630, 30219237419,
  30436996224, 30654151025, 30870701801, 31086648531, 31301991195, 31516729773, 31730864244, 31944394587, 32157320783, 32369642811,
  32581360651, 32792474282, 33002983684, 33212888837, 33422189721, 33630886315, 33838978600, 34046466555, 34253350160, 34459629395,
  34665304240, 34870374676, 35074840682, 35278702238, 35481959325, 35684611923, 35886660012, 36088103573, 36288942586, 36489177032,
  36688806891, 36887832144, 37086252771, 37284068754, 37481280073, 37677886709, 37873888643, 38069285857, 38264078332, 38458266049,
  38651848990, 38844827136, 39037200470, 39228968973, 39420132627, 39610691414, 39800645316, 39989994316, 40178738396, 40366877539,
  40554411728, 40741340946, 40927665176, 41113384401, 41298498605, 41483007771, 41666911883, 41850210925, 42032904882, 42214993737,
  42396477476, 42577356083, 42757629543, 42937297841, 43116360962, 43294818892, 43472671617, 43649919123, 43826561396, 44002598422,
  44178030188, 44352856681, 44527077888, 44700693796, 44873704393, 45046109666, 45217909604, 45389104195, 45559693427, 45729677289,
  45899055770, 46067828859, 46235996546, 46403558820, 46570515671, 46736867090, 46902613066, 47067753591, 47232288656, 47396218251,
  47559542369, 47722261001, 47884374138, 48045881774, 48206783900, 48367080509, 48526771595, 48685857150, 48844337168, 49002211642,
  49159480567, 49316143936, 49472201744, 49627653986, 49782500657, 49936741751, 50090377264, 50243407191, 50395831528, 50547650271,
  50698863416, 50849470960, 50999472899, 51148869229, 51297659948, 51445845052, 51593424539, 51740398406, 51886766651, 52032529271,
  52177686265, 52322237630, 52466183364, 52609523465, 52752257932, 52894386762, 53035909955, 53176827508, 53317139421, 53456845691,
  53595946318, 53734441300, 53872330635, 54009614323, 54146292361, 54282364749, 54417831484, 54552692565, 54686947991, 54820597759,
  54953641868, 55086080316, 55217913100, 55349140218, 55479761667, 55609777444, 55739187546, 55867991970, 55996190711, 56123783766,
  56250771130, 56377152799, 56502928767, 56628099028, 56752663576, 56876622404, 56999975505, 57122722871, 57244864494, 57366400364,
  57487330471, 57607654804, 57727373352, 57846486102, 57964993042, 58082894159, 58200189438, 58316878865, 58432962426, 58548440106,
  58663311889, 58777577760, 58891237703, 59004291703, 59116739743, 59228581808, 59339817882, 59450447949, 59560471992, 59669889996,
  59778701946, 59886907826, 59994507620, 60101501314, 60207888893, 60313670343, 60418845649, 60523414798, 60627377776, 60730734570,
  60833485168, 60935629558, 61037167728, 61138099668, 61238425367, 61338144815, 61437258003, 61535764922, 61633665564, 61730959922,
  61827647989, 61923729759, 62019205226, 62114074386, 62208337235, 62301993770, 62395043988, 62487487887, 62579325466, 62670556726,
  62761181666, 62851200288, 62940612594, 63029418588, 63117618272, 63205211652, 63292198733, 63378579521, 63464354022, 63549522245,
  63634084198, 63718039891, 63801389334, 63884132538, 63966269515, 64047800277, 64128724838, 64209043212, 64288755415, 64367861462,
  64446361369, 64524255154, 64601542835, 64678224431, 64754299961, 64829769446, 64904632907, 64978890365, 65052541843, 65125587364,
  65198026951, 65269860629, 65341088423, 65411710359, 65481726462, 65551136760, 65619941280, 65688140050, 65755733099, 65822720455,
  65889102149, 65954878210, 66020048669, 66084613556, 66148572903, 66211926742, 66274675104, 66336818022, 66398355528, 66459287655,
  66519614436, 66579335904, 66638452092, 66696963034, 66754868762, 66812169310, 66868864712, 66924955000, 66980440208, 67035320369,
  67089595515, 67143265679, 67196330893, 67248791189, 67300646599, 67351897154, 67402542884, 67452583819, 67502019988, 67550851421,
  67599078145, 67646700188, 67693717576, 67740130335, 67785938489, 67831142062, 67875741077, 67919735554, 67963125514, 68005910976,
  68048091958, 68089668475, 68130640542, 68171008172, 68210771376, 68249930163, 68288484541, 68326434516, 68363780092, 68400521270,
  68436658049, 68472190426, 68507118396, 68541441950, 68575161078, 68608275767, 68640786000, 68672691757, 68703993016, 68734689752,
  68764781934, 68794269530, 68823152503, 68851430813, 68879104415, 68906173260, 68932637294, 68958496459, 68983750693, 69008399927,
  69032444087, 69055883095, 69078716865, 69100945306, 69122568320, 69143585802, 69163997640, 69183803715, 69203003898, 69221598052,
  69239586030, 69256967694, 69273742917, 69289911581, 69305473580, 69320428818, 69334777206, 69348518664, 69361653119, 69374180507,
  69386100770, 69397413860, 69408119734, 69418218357, 69427709702, 69436593748, 69444870480, 69452539892, 69459601982, 69466056755,
  69471904223, 69477144403, 69481777317, 69485802995, 69489221471, 69492032785, 69494236983, 69495834116, 69496824241, 69497207419,
  69496983715, 69496153200, 69494715948, 69492672038, 69490021552, 69486764578, 69482901206, 69478431531, 69473355650, 69467673665,
  69461385681, 69454491806, 69446992151, 69438886830, 69430175961, 69420859663, 69410938058, 69400411273, 69389279434, 69377542671,
  69365201114, 69352254896, 69338704152, 69324549019, 69309789634, 69294426136, 69278458666, 69261887365, 69244712375, 69226933840,
  69208551904, 69189566711, 69169978406, 69149787133, 69128993039, 69107596268, 69085596966, 69062995277, 69039791346, 69015985317,
  68991577333, 68966567536, 68940956068, 68914743069, 68887928678, 68860513033, 68832496270, 68803878524, 68774659928, 68744840612,
  68714420705, 68683400336, 68651779638, 68619558741, 68586737771, 68553316852, 68519296103, 68484675641, 68449455578, 68413636023,
  68377217083, 68340198861, 68302581455, 68264364959, 68225549461, 68186135045, 68146121789, 68105509767, 68064299046, 68022489687,
  67980081747, 67937075275, 67893470315, 67849266904, 67804465073, 67759064846, 67713066241, 67666469270, 67619273937, 67571480238,
  67523088161, 67474097685, 67424508782, 67374321415, 67323535537, 67272151092, 67220168014, 67167586229, 67114405652, 67060626187,
  67006247729, 66951270161, 66895693355, 66839517172, 66782741461, 66725366058, 66667390786, 66608815456, 66549639865, 66489863797,
  66429487021, 66368509291, 66306930346, 66244749910, 66181967691, 66118583380, 66054596651, 65990007159, 65924814543, 65859018421,
  65792618392, 65725614035, 65658004908, 65589790547, 65520970466, 65451544155, 65381511079, 65310870678, 65239622364, 65167765523,
  65095299510, 65022223650, 64948537237, 64874239532, 64799329759, 64723807106, 64647670721, 64570919711, 64493553138, 64415570017,
  64336969314, 64257749940, 64177910748, 64097450528, 64016368001, 63934661811, 63852330519, 63769372590, 63685786381, 63601570117,
  63516725222, 63431253103, 63345155511, 63258434345, 63171090939, 63083126608, 62994542623, 62905340263, 62815520788, 62725085439,
  62634035438, 62542371965, 62450096205, 62357209326, 62263712477, 62169606789, 62074893347, 61979573191, 61883647396, 61787117073,
  61689983205, 61592246730, 61493908675, 61394970024, 61295431767, 61195295018, 61094560673, 60993229580, 60891302598, 60788780624,
  60685664479, 60581954963, 60477652858, 60372758926, 60267273911, 60161198567, 60054533628, 59947279778, 59839437683, 59731008018,
  59621991440, 59512388649, 59402200260, 59291426775, 59180068738, 59068126673, 58955601636, 58842493650, 58728803211, 58614530794,
  58499676853, 58384241821, 58268226110, 58151630111, 58034454194, 57916698673, 57798363875, 57679450105, 57559957646, 57439886759,
  57319237683, 57198010599, 57076205700, 56953823158, 56830863121, 56707325715, 56583211003, 56458519063, 56333249949, 56207403692,
  56080980298, 55953979748, 55826401998, 55698246980, 55569514559, 55440204615, 55310317002, 55179851549, 55048808056, 54917186298,
  54784986539, 54652209442, 54518854601, 54384921668, 54250410177, 54115319635, 53979649606, 53843399536, 53706568837, 53569157451,
  53431164723, 53292589967, 53153432464, 53013691460, 52873366169, 52732455768, 52590959501, 52448876473, 52306205753, 52162946373,
  52019097432, 51874657883, 51729626640, 51584002685, 51437784849, 51290972259, 51143563770, 50995558079, 50846953837, 50697749648,
  50547944069, 50397535731, 50246523090, 50094904551, 49942678466, 49789843133, 49636396927, 49482338032, 49327664572, 49172374611,
  49016466353, 48859937839, 48702786738, 48545010971, 48386608316, 48227576345, 48067912796, 47907615066, 47746680776, 47585107124,
  47422891448, 47260030933, 47096522657, 46932363622, 46767550704, 46602080648, 46435950106, 46269155612, 46101693574, 45933560282,
  45764751858, 45595264423, 45425093794, 45254235625, 45082685399, 44910438414, 44737489771, 44563834365, 44389466864, 44214381700,
  44038573046, 43862034866, 43684760736, 43506743904, 43327977264, 43148453317, 42968164132, 42787101303, 42605255892, 42422618391,
  42239178573, 42054925438, 41869847094, 41683930597, 41497161762, 41309524877, 41121002349, 40931574173, 40741216277, 40550470580,
  40359335342, 40167870402, 39976103006, 39783938732, 39591375778, 39398408056, 39205037990, 39011263721, 38817083368, 38622495032,
  38427492404, 38232077936, 38036249668, 37840005617, 37643343782, 37446257618, 37248740494, 37050799454, 36852441624, 36653646393,
  36454406902, 36254739698, 36054637890, 35854104016, 35653159767, 35451769367, 35249925672, 35047631174, 34844893300, 34641699845,
  34438048379, 34233936434, 34029361532, 33824321153, 33618817851, 33412849078, 33206407080, 32999489201, 32792098029, 32584230875,
  32375895660, 32167079001, 31957761912, 31747952331, 31537647375, 31326937736, 31115649111, 30903861784, 30691572739, 30478778921,
  30265477231, 30051664528, 29837337627, 29622493299, 29407122365, 29191227410, 28974805061, 28757851899, 28540364452, 28322339198,
  28103766370, 27884648537, 27664982014, 27444763072, 27223987899, 27002646168, 26780740435, 26558266732, 26335220998, 26111599121,
  25887396922, 25662610152, 25437234491, 25211258619, 24984685006, 24757509108, 24529726301, 24301331880, 24072321058, 23842776736,
  23612767287, 23382111366, 23150818581, 22918868646, 22686256055, 22452990589, 22219051154, 21984431950, 21749222087, 21513320366,
  21276720599, 21039416503, 20801401633, 20562669426, 20323213196, 20083043234, 19842135368, 19600482469, 19358077212, 19114930143,
  18871015573, 18626325702, 18380871228, 18134625204, 17887636813, 17639859184, 17391264052, 17141842399, 16891584936, 16640482155,
  16388545153, 16135743005, 15882065418, 15627501836, 15372041364, 15115695299, 14858429611, 14600232428, 14341091545, 14081028686,
  13820014682, 13557984132, 13294977564, 13030968485, 12765919758, 12499857220, 12232720686, 11964545556, 11695257409, 11424877417,
  11153376761, 10880734586, 10606934951, 10331953548, 10055764864, 9778349963, 9499685170, 9219745942, 8938508509, 8655940510,
  8372037856, 8086745159, 7800030530, 7511860343, 7222198794, 6931007609, 6638246924, 6343873091, 6047840582, 5750099945,
  5450609609, 5149297569, 4846101868, 4540955300, 4233784137, 3924507455, 3613036552, 3299272541, 2983109471, 2664415771,
  2343049878, 2018848922, 1691622295, 1361146043, 1027146358, 689287879, 347142978, 0]

private def c171_out : List Nat :=
[0, 286225248, 571854691, 856888316, 1141326110, 1425168061, 1708414156, 1991064383, 2273118728, 2554577180,
  2835439725, 3115706351, 3395377046, 3674451797, 3952930591, 4230813416, 4508100260, 4784791110, 5060885955, 5336384781,
  5611287577, 5885594330, 6159305029, 6432419661, 6704938214, 6976860676, 7248187034, 7518917277, 7789051393, 8058589371,
  8327531198, 8595876863, 8863626353, 9130779657, 9397336764, 9663297662, 9928662339, 10193430784, 10457602985, 10721178931,
  10984158611, 11246542014, 11508329128, 11769519942, 12030114445, 12290112625, 12549514472, 12808319975, 13066529123, 13324141905,
  13581158311, 13837578329, 14093401949, 14348629161, 14603259954, 14857294317, 15110732240, 15363573713, 15615818726, 15867467268,
  16118519329, 16368974899, 16618833968, 16868096526, 17116762564, 17364832071, 17612305038, 17859181455, 18105461312, 18351144600,
  18596231309, 18840721430, 19084614954, 19327911871, 19570612172, 19812715848, 20054222890, 20295133288, 20535447034, 20775164119,
  21014284534, 21252808270, 21490735319, 21728065671, 21964799318, 22200936252, 22436476464, 22671419945, 22905766688, 23139516683,
  23372669923, 23605226399, 23837186103, 24068549026, 24299315161, 24529484499, 24759057033, 24988032754, 25216411654, 25444193725,
  25671378959, 25897967349, 26123958886, 26349353562, 26574151369, 26798352300, 27021956346, 27244963499, 27467373752, 27689187096,
  27910403524, 28131023027, 28351045597, 28570471227, 28789299908, 29007531632, 29225166390, 29442204175, 29658644978, 29874488791,
  30089735605, 30304385412, 30518438204, 30731893972, 30944752708, 31157014403, 31368679048, 31579746635, 31790217155, 32000090600,
  32209366960, 32418046227, 32626128392, 32833613447, 33040501382, 33246792188, 33452485857, 33657582380, 33862081747, 34065983950,
  34269288980, 34471996827, 34674107483, 34875620939, 35076537185, 35276856213, 35476578014, 35675702578, 35874229897, 36072159962,
  36269492764, 36466228293, 36662366542, 36857907501, 37052851161, 37247197514, 37440946551, 37634098263, 37826652642, 38018609679,
  38209969365, 38400731692, 38590896652, 38780464237, 38969434438, 39157807247, 39345582656, 39532760657, 39719341242, 39905324404,
  40090710135, 40275498427, 40459689272, 40643282664, 40826278595, 41008677058, 41190478046, 41371681552, 41552287569, 41732296091,
  41911707111, 42090520623, 42268736620, 42446355097, 42623376047, 42799799465, 42975625346, 43150853683, 43325484472, 43499517707,
  43672953383, 43845791496, 44018032040, 44189675012, 44360720407, 44531168220, 44701018448, 44870271087, 45038926134, 45206983585,
  45374443436, 45541305685, 45707570328, 45873237363, 46038306788, 46202778600, 46366652796, 46529929375, 46692608335, 46854689674,
  47016173391, 47177059485, 47337347954, 47497038797, 47656132014, 47814627604, 47972525567, 48129825902, 48286528609, 48442633688,
  48598141140, 48753050965, 48907363163, 49061077735, 49214194681, 49366714003, 49518635702, 49669959779, 49820686235, 49970815072,
  50120346291, 50269279894, 50417615882, 50565354258, 50712495023, 50859038179, 51004983728, 51150331673, 51295082015, 51439234757,
  51582789901, 51725747449, 51868107403, 52009869766, 52151034539, 52291601725, 52431571327, 52570943346, 52709717784, 52847894643,
  52985473925, 53122455632, 53258839766, 53394626328, 53529815319, 53664406740, 53798400593, 53931796878, 54064595595, 54196796745,
  54328400328, 54459406343, 54589814790, 54719625668, 54848838976, 54977454712, 55105472873, 55232893457, 55359716461, 55485941881,
  55611569714, 55736599954, 55861032596, 55984867634, 56108105061, 56230744870, 56352787053, 56474231600, 56595078502, 56715327748,
  56834979326, 56954033225, 57072489433, 57190347936, 57307608721, 57424271775, 57540337083, 57655804631, 57770674405, 57884946389,
  57998620569, 58111696930, 58224175456, 58336056133, 58447338945, 58558023876, 58668110912, 58777600038, 58886491239, 58994784500,
  59102479807, 59209577145, 59316076501, 59421977861, 59527281211, 59631986538, 59736093830, 59839603075, 59942514260, 60044827374,
  60146542407, 60247659348, 60348178187, 60448098914, 60547421521, 60646145999, 60744272341, 60841800540, 60938730589, 61035062483,
  61130796216, 61225931783, 61320469181, 61414408406, 61507749456, 61600492329, 61692637024, 61784183540, 61875131878, 61965482039,
  62055234024, 62144387836, 62232943478, 62320900954, 62408260269, 62495021428, 62581184437, 62666749303, 62751716034, 62836084638,
  62919855124, 63003027502, 63085601783, 63167577978, 63248956099, 63329736158, 63409918169, 63489502146, 63568488104, 63646876059,
  63724666026, 63801858022, 63878452065, 63954448173, 64029846365, 64104646660, 64178849077, 64252453638, 64325460363, 64397869274,
  64469680393, 64540893743, 64611509347, 64681527229, 64750947413, 64819769924, 64887994787, 64955622027, 65022651671, 65089083745,
  65154918276, 65220155290, 65284794815, 65348836879, 65412281509, 65475128733, 65537378580, 65599031078, 65660086255, 65720544139,
  65780404759, 65839668143, 65898334320, 65956403317, 66013875163, 66070749886, 66127027513, 66182708072, 66237791590, 66292278094,
  66346167610, 66399460164, 66452155781, 66504254487, 66555756306, 66606661261, 66656969375, 66706680671, 66755795170, 66804312892,
  66852233857, 66899558083, 66946285588, 66992416388, 67037950498, 67082887933, 67127228705, 67170972825, 67214120302, 67256671145,
  67298625360, 67339982952, 67380743924, 67420908277, 67460476010, 67499447120, 67537821603, 67575599450, 67612780652, 67649365197,
  67685353070, 67720744253, 67755538727, 67789736468, 67823337450, 67856341643, 67888749015, 67920559530, 67951773148, 67982389826,
  68012409516, 68041832167, 68070657723, 68098886123, 68126517303, 68153551193, 68179987719, 68205826800, 68231068350, 68255712278,
  68279758486, 68303206869, 68326057316, 68348309709, 68369963921, 68391019818, 68411477257, 68431336085, 68450596158, 68469257341,
  68487319508, 68504782544, 68521646345, 68537910815, 68553575866, 68568641418, 68583107399, 68596973743, 68610240393, 68622907299,
  68634974417, 68646441711, 68657309151, 68667576714, 68677244384, 68686312150, 68694780007, 68702647958, 68709916010, 68716584176,
  68722652475, 68728120931, 68732989574, 68737258438, 68740927565, 68743997000, 68746466793, 68748337000, 68749607679, 68750278895,
  68750350715, 68749823211, 68748696458, 68746970536, 68744645527, 68741721519, 68738198601, 68734076866, 68729356410, 68724037333,
  68718119737, 68711603728, 68704489413, 68696776903, 68688466309, 68679557749, 68670051339, 68659947199, 68649245449, 68637946211,
  68626049610, 68613555771, 68600464821, 68586776888, 68572492102, 68557610592, 68542132490, 68526057927, 68509387035, 68492119947,
  68474256796, 68455797715, 68436742837, 68417092295, 68396846222, 68376004750, 68354568011, 68332536137, 68309909257, 68286687501,
  68262870998, 68238459875, 68213454259, 68187854274, 68161660042, 68134871685, 68107489322, 68079513071, 68050943046, 68021779364,
  67992022144, 67961671501, 67930727548, 67899190395, 67867060148, 67834336909, 67801020776, 67767111844, 67732610207, 67697515953,
  67661829166, 67625549926, 67588678308, 67551214381, 67513158208, 67474509849, 67435269358, 67395436782, 67355012162, 67313995535,
  67272386930, 67230186370, 67187393872, 67144009446, 67100033095, 67055464818, 67010304605, 66964552438, 66918208290, 66871272128,
  66823743909, 66775623581, 66726911085, 66677606351, 66627709300, 66577219844, 66526137884, 66474463311, 66422196005, 66369335838,
  66315882668, 66261836343, 66207196699, 66151963558, 66096136732, 66039716018, 65982701201, 65925092052, 65866888327, 65808089768,
  65748696103, 65688707043, 65628122285, 65566941507, 65505164372, 65442790524, 65379819590, 65316251177, 65252084874, 65187320248,
  65121956848, 65055994199, 64989431805, 64922269145, 64854505675, 64786140826, 64717174000, 64647604574, 64577431895, 64506655280,
  64435274015, 64363287353, 64290694510, 64217494668, 64143686968, 64069270511, 63994244353, 63918607505, 63842358927, 63765497526,
  63688022152, 63609931592, 63531224564, 63451899711, 63371955594, 63291390678, 63210203322, 63128391754, 63045957366, 62962901533,
  62879225611, 62794931299, 62710020443, 62624494329, 62538354223, 62451601348, 62364236935, 62276262197, 62187678327, 62098486503,
  62008687856, 61918283527, 61827274638, 61735662293, 61643447578, 61550631534, 61457215158, 61363199480, 61268585569, 61173374365,
  61077566762, 60981163748, 60884166262, 60786575255, 60688391797, 60589616744, 60490250905, 60390295098, 60289750181, 60188616934,
  60086896120, 59984588482, 59881694744, 59778215611, 59674151800, 59569504008, 59464272883, 59358459053, 59252063157, 59145085817,
  59037527695, 58929389372, 58820671315, 58711374033, 58601498018, 58491044287, 58380012832, 58268404116, 58156218580, 58043456646,
  57930118715, 57816205166, 57701716359, 57586652632, 57471014268, 57354801562, 57238014789, 57120654202, 57002720032, 56884212489,
  56765131723, 56645477899, 56525251160, 56404451625, 56283079392, 56161134496, 56038616988, 55915526896, 55791864222, 55667628946,
  55542821022, 55417440381, 55291486928, 55164960503, 55037860961, 54910188131, 54781941817, 54653121796, 54523727818, 54393760120,
  54263219337, 54132105040, 54000416858, 53868154304, 53735316862, 53601904076, 53467915369, 53333350134, 53198208289, 53062489159,
  52926192038, 52789316187, 52651860834, 52513825173, 52375208364, 52236009631, 52096228062, 51955862709, 51814912586, 51673376774,
  51531254210, 51388543792, 51245244486, 51101355106, 50956874762, 50811802295, 50666136387, 50519875674, 50373018748, 50225564151,
  50077510500, 49928856239, 49779599761, 49629739406, 49479273461, 49328200288, 49176518061, 49024224894, 48871318841, 48717798094,
  48563660686, 48408904278, 48253526783, 48097525970, 47940899404, 47783644816, 47625759598, 47467241364, 47308087307, 47148294760,
  46987860903, 46826782812, 46665057485, 46502681796, 46339652488, 46175966213, 46011619503, 45846608768, 45680930299, 45514580220,
  45347554653, 45179849420, 45011460180, 44842382421, 44672611448, 44502142369, 44330970089, 44159089287, 43986494406, 43813179632,
  43639138944, 43464365933, 43288853867, 43112595659, 42935583832, 42757810481, 42579267227, 42399945163, 42219834813, 42038925989,
  41857207733, 41674668199, 41491294496, 41307072498, 41121986562, 40936019174, 40749150421, 40561356346, 40373176202, 40184608257,
  39995650771, 39806363583, 39616773939, 39426787417, 39236402215, 39045612244, 38854419930, 38662823413, 38470820812, 38278410228,
  38085585352, 37892348636, 37698698120, 37504631821, 37310147738, 37115239326, 36919899954, 36724136666, 36527956588, 36331339108,
  36134277368, 35936787916, 35738863860, 35540507738, 35341741241, 35142528593, 34942862650, 34742745904, 34542185782, 34341170079,
  34139696365, 33937762172, 33735365022, 33532502395, 33329176845, 33125385824, 32921121578, 32716381451, 32511168031, 32305478629,
  32099321166, 31892682259, 31685542922, 31477911093, 31269783889, 31061252002, 30852141129, 30642531554, 30432420261, 30221804194,
  30010680256, 29799045305, 29586896156, 29374229580, 29161036398, 28947319194, 28733074597, 28518299187, 28302989492, 28087141989,
  27870746913, 27653806832, 27436318061, 27218276871, 26999679450, 26780515471, 26560787490, 26340491539, 26119623557, 25898179432,
  25676154984, 25453545966, 25230348057, 25006549937, 24782154076, 24557155929, 24331550874, 24105334205, 23878501135, 23651134565,
  23423302868, 23194824699, 22965709666, 22735937483, 22505502644, 22274414930, 22042653247, 21810211795, 21577179684, 21343455715,
  21109033700, 20873907356, 20638070238, 20401515783, 20164237305, 19926245095, 19687514981, 19448039834, 19207812329, 18966843012,
  18725106194, 18482594075, 18239317353, 17995249081, 17750438442, 17504838565, 17258421185, 17011177284, 16763097573, 16514172544,
  16264413294, 16013788898, 15762289062, 15509903232, 15256620512, 15002452199, 14747364263, 14491344832, 14234381701, 13976496594,
  13717660342, 13457807544, 13196978728, 12935147401, 12672276426, 12408391640, 12143432858, 11877435480, 11610325084, 11342122844,
  11072799940, 10802335517, 10530713634, 10257909983, 9983899051, 9708661902, 9432174861, 9154413385, 8875353704, 8594963457,
  8313238555, 8030123610, 7745586732, 7459594297, 7172110499, 6883097066, 6592514133, 6300318052, 6006463295, 5710900410,
  5413587825, 5114453537, 4813435588, 4510466772, 4205473361, 3898374431, 3589081280, 3277495021, 2963509703, 2646993755,
  2327805614, 2005782410, 1680733535, 1352435035, 1020613102, 684932375, 344965226, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 957 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 827 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117765132 118678040 1000000 tailC_130_1024 827 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 752088000545 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    752088000545 * 912908 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 957, (runPrimalTours 957 130 1024 300 (gsInitList180 957)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 957) (b := 130) (epsP := 1024) (s_sub_b := 827) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117765132) (bp := 118678040) (p := 912908) (q := 1000000)
    (D := 1000000000) (A := 752088000545) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 957 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 788) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 957 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 787) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 957 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 787) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 957 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 957 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 957 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 957 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 957 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 957 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 957 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 786) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 957 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 957 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 284892542 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 957 W14_D_FIN W14_EPS_172 (runCone 957 w14OuterCone c171_out) = 284892542 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 284892542 D24 (48682384 * 48682384) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 957 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 957 957 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 957 957 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 957, (gsSchedUQ24_180 957 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 957 w14OuterStages = (runPrimalTours 957 171 W14_EPS_172 8 (runPrimalTours 957 170 W14_EPS_172 16 (runPrimalTours 957 169 W14_EPS_172 3 (runPrimalTours 957 130 W14_EPS_PRE 300 (gsInitList180 957))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 957 w14OuterStages = (runPrimalTours 957 171 44000 8 (runPrimalTours 957 170 44000 16 (runPrimalTours 957 169 44000 3 (runPrimalTours 957 130 1024 300 (gsInitList180 957))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 957, (runPrimalTours 957 169 44000 3 (runPrimalTours 957 130 1024 300 (gsInitList180 957))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 957, (runPrimalTours 957 170 44000 16 (runPrimalTours 957 169 44000 3 (runPrimalTours 957 130 1024 300 (gsInitList180 957)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 957 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 957) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 957) (le_refl 957)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 957) (le_refl 957)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 284892542 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 957 W14_D_FIN W14_EPS_172
            (runCone 957 w14OuterCone (gsSchedUQ24_180 957 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 957 W14_D_FIN W14_EPS_172 (runCone 957 w14OuterCone c171_out) := hmono_n
      _ = 284892542 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((284892542 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((48682384 * 48682384 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
