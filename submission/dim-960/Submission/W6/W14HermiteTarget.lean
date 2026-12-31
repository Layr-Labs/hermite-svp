import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 960` Hermite Multiplier (`gamma = 50045319 / 10000 = 5004.531900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x20 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `285819979` (`gamma_exact = 5004.531890 <= 5004.531900`).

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
def W14_GAMMA_NUM : Nat := 50045319
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 20 W14_EPS_172
  , .primal 171 7 W14_EPS_172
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
[0, 2422326592, 4839601408, 7251824448, 9658995712, 12061115200, 14458182912, 16850198848, 19237163008, 21619075392,
  23995936000, 26367744832, 28734501888, 31096207168, 33452860672, 35804462400, 38151012352, 40492510528, 42828956928, 45160351552,
  47486694400, 49807985472, 52124224768, 54435412288, 56741548032, 59042632000, 61338664192, 63629644608, 65915573248, 68196450112,
  70472275200, 72743048512, 75008770048, 77269439808, 79525057792, 81775624000, 84021138432, 86261601088, 88497011968, 90727371072,
  92952678400, 95172933952, 97388137728, 99598289728, 101803389952, 104003438400, 106198435072, 108388379968, 110573273088, 112753114432,
  114927904000, 117097641792, 119262327808, 121421962048, 123576544512, 125726075200, 127870554112, 130009981248, 132144356608, 134273680192,
  136397952000, 138517172032, 140631340288, 142740456768, 144844521472, 146943534400, 149037495552, 151126404928, 153210262528, 155289068352,
  157362822400, 159431524672, 161495175168, 163553773888, 165607320832, 167655816000, 169699259392, 171737651008, 173770990848, 175799278912,
  177822515200, 179840699712, 181853832448, 183861913408, 185864942592, 187862920000, 189855845632, 191843719488, 193826541568, 195804311872,
  197777030400, 199744697152, 201707312128, 203664875328, 205617386752, 207564846400, 209507254272, 211444610368, 213376914688, 215304167232,
  217226368000, 219143516992, 221055614208, 222962659648, 224864653312, 226761595200, 228653485312, 230540323648, 232422110208, 234298844992,
  236170528000, 238037159232, 239898738688, 241755266368, 243606742272, 245453166400, 247294538752, 249130859328, 250962128128, 252788345152,
  254609510400, 256425623872, 258236685568, 260042695488, 261843653632, 263639560000, 265430414592, 267216217408, 268996968448, 270772667712,
  272543315200, 274308910912, 276069454848, 277824947008, 279575387392, 281320776000, 283061112832, 284796397888, 286526631168, 288251812672,
  289971942400, 291687020352, 293397046528, 295102020928, 296801943552, 298496814400, 300186633472, 301871400768, 303551116288, 305225780032,
  306895392000, 308559952192, 310219460608, 311873917248, 313523322112, 315167675200, 316806976512, 318441226048, 320070423808, 321694569792,
  323313664000, 324927706432, 326536697088, 328140635968, 329739523072, 331333358400, 332922141952, 334505873728, 336084553728, 337658181952,
  339226758400, 340790283072, 342348755968, 343902177088, 345450546432, 346993864000, 348532129792, 350065343808, 351593506048, 353116616512,
  354634675200, 356147682112, 357655637248, 359158540608, 360656392192, 362149192000, 363636940032, 365119636288, 366597280768, 368069873472,
  369537414400, 370999903552, 372457340928, 373909726528, 375357060352, 376799342400, 378236572672, 379668751168, 381095877888, 382517952832,
  383934976000, 385346947392, 386753867008, 388155734848, 389552550912, 390944315200, 392331027712, 393712688448, 395089297408, 396460854592,
  397827360000, 399188813632, 400545215488, 401896565568, 403242863872, 404584110400, 405920305152, 407251448128, 408577539328, 409898578752,
  411214566400, 412525502272, 413831386368, 415132218688, 416427999232, 417718728000, 419004404992, 420285030208, 421560603648, 422831125312,
  424096595200, 425357013312, 426612379648, 427862694208, 429107956992, 430348168000, 431583327232, 432813434688, 434038490368, 435258494272,
  436473446400, 437683346752, 438888195328, 440087992128, 441282737152, 442472430400, 443657071872, 444836661568, 446011199488, 447180685632,
  448345120000, 449504502592, 450658833408, 451808112448, 452952339712, 454091515200, 455225638912, 456354710848, 457478731008, 458597699392,
  459711616000, 460820480832, 461924293888, 463023055168, 464116764672, 465205422400, 466289028352, 467367582528, 468441084928, 469509535552,
  470572934400, 471631281472, 472684576768, 473732820288, 474776012032, 475814152000, 476847240192, 477875276608, 478898261248, 479916194112,
  480929075200, 481936904512, 482939682048, 483937407808, 484930081792, 485917704000, 486900274432, 487877793088, 488850259968, 489817675072,
  490780038400, 491737349952, 492689609728, 493636817728, 494578973952, 495516078400, 496448131072, 497375131968, 498297081088, 499213978432,
  500125824000, 501032617792, 501934359808, 502831050048, 503722688512, 504609275200, 505490810112, 506367293248, 507238724608, 508105104192,
  508966432000, 509822708032, 510673932288, 511520104768, 512361225472, 513197294400, 514028311552, 514854276928, 515675190528, 516491052352,
  517301862400, 518107620672, 518908327168, 519703981888, 520494584832, 521280136000, 522060635392, 522836083008, 523606478848, 524371822912,
  525132115200, 525887355712, 526637544448, 527382681408, 528122766592, 528857800000, 529587781632, 530312711488, 531032589568, 531747415872,
  532457190400, 533161913152, 533861584128, 534556203328, 535245770752, 535930286400, 536609750272, 537284162368, 537953522688, 538617831232,
  539277088000, 539931292992, 540580446208, 541224547648, 541863597312, 542497595200, 543126541312, 543750435648, 544369278208, 544983068992,
  545591808000, 546195495232, 546794130688, 547387714368, 547976246272, 548559726400, 549138154752, 549711531328, 550279856128, 550843129152,
  551401350400, 551954519872, 552502637568, 553045703488, 553583717632, 554116680000, 554644590592, 555167449408, 555685256448, 556198011712,
  556705715200, 557208366912, 557705966848, 558198515008, 558686011392, 559168456000, 559645848832, 560118189888, 560585479168, 561047716672,
  561504902400, 561957036352, 562404118528, 562846148928, 563283127552, 563715054400, 564141929472, 564563752768, 564980524288, 565392244032,
  565798912000, 566200528192, 566597092608, 566988605248, 567375066112, 567756475200, 568132832512, 568504138048, 568870391808, 569231593792,
  569587744000, 569938842432, 570284889088, 570625883968, 570961827072, 571292718400, 571618557952, 571939345728, 572255081728, 572565765952,
  572871398400, 573171979072, 573467507968, 573757985088, 574043410432, 574323784000, 574599105792, 574869375808, 575134594048, 575394760512,
  575649875200, 575899938112, 576144949248, 576384908608, 576619816192, 576849672000, 577074476032, 577294228288, 577508928768, 577718577472,
  577923174400, 578122719552, 578317212928, 578506654528, 578691044352, 578870382400, 579044668672, 579213903168, 579378085888, 579537216832,
  579691296000, 579840323392, 579984299008, 580123222848, 580257094912, 580385915200, 580509683712, 580628400448, 580742065408, 580850678592,
  580954240000, 581052749632, 581146207488, 581234613568, 581317967872, 581396270400, 581469521152, 581537720128, 581600867328, 581658962752,
  581712006400, 581759998272, 581802938368, 581840826688, 581873663232, 581901448000, 581924180992, 581941862208, 581954491648, 581962069312,
  581964595200, 581962069312, 581954491648, 581941862208, 581924180992, 581901448000, 581873663232, 581840826688, 581802938368, 581759998272,
  581712006400, 581658962752, 581600867328, 581537720128, 581469521152, 581396270400, 581317967872, 581234613568, 581146207488, 581052749632,
  580954240000, 580850678592, 580742065408, 580628400448, 580509683712, 580385915200, 580257094912, 580123222848, 579984299008, 579840323392,
  579691296000, 579537216832, 579378085888, 579213903168, 579044668672, 578870382400, 578691044352, 578506654528, 578317212928, 578122719552,
  577923174400, 577718577472, 577508928768, 577294228288, 577074476032, 576849672000, 576619816192, 576384908608, 576144949248, 575899938112,
  575649875200, 575394760512, 575134594048, 574869375808, 574599105792, 574323784000, 574043410432, 573757985088, 573467507968, 573171979072,
  572871398400, 572565765952, 572255081728, 571939345728, 571618557952, 571292718400, 570961827072, 570625883968, 570284889088, 569938842432,
  569587744000, 569231593792, 568870391808, 568504138048, 568132832512, 567756475200, 567375066112, 566988605248, 566597092608, 566200528192,
  565798912000, 565392244032, 564980524288, 564563752768, 564141929472, 563715054400, 563283127552, 562846148928, 562404118528, 561957036352,
  561504902400, 561047716672, 560585479168, 560118189888, 559645848832, 559168456000, 558686011392, 558198515008, 557705966848, 557208366912,
  556705715200, 556198011712, 555685256448, 555167449408, 554644590592, 554116680000, 553583717632, 553045703488, 552502637568, 551954519872,
  551401350400, 550843129152, 550279856128, 549711531328, 549138154752, 548559726400, 547976246272, 547387714368, 546794130688, 546195495232,
  545591808000, 544983068992, 544369278208, 543750435648, 543126541312, 542497595200, 541863597312, 541224547648, 540580446208, 539931292992,
  539277088000, 538617831232, 537953522688, 537284162368, 536609750272, 535930286400, 535245770752, 534556203328, 533861584128, 533161913152,
  532457190400, 531747415872, 531032589568, 530312711488, 529587781632, 528857800000, 528122766592, 527382681408, 526637544448, 525887355712,
  525132115200, 524371822912, 523606478848, 522836083008, 522060635392, 521280136000, 520494584832, 519703981888, 518908327168, 518107620672,
  517301862400, 516491052352, 515675190528, 514854276928, 514028311552, 513197294400, 512361225472, 511520104768, 510673932288, 509822708032,
  508966432000, 508105104192, 507238724608, 506367293248, 505490810112, 504609275200, 503722688512, 502831050048, 501934359808, 501032617792,
  500125824000, 499213978432, 498297081088, 497375131968, 496448131072, 495516078400, 494578973952, 493636817728, 492689609728, 491737349952,
  490780038400, 489817675072, 488850259968, 487877793088, 486900274432, 485917704000, 484930081792, 483937407808, 482939682048, 481936904512,
  480929075200, 479916194112, 478898261248, 477875276608, 476847240192, 475814152000, 474776012032, 473732820288, 472684576768, 471631281472,
  470572934400, 469509535552, 468441084928, 467367582528, 466289028352, 465205422400, 464116764672, 463023055168, 461924293888, 460820480832,
  459711616000, 458597699392, 457478731008, 456354710848, 455225638912, 454091515200, 452952339712, 451808112448, 450658833408, 449504502592,
  448345120000, 447180685632, 446011199488, 444836661568, 443657071872, 442472430400, 441282737152, 440087992128, 438888195328, 437683346752,
  436473446400, 435258494272, 434038490368, 432813434688, 431583327232, 430348168000, 429107956992, 427862694208, 426612379648, 425357013312,
  424096595200, 422831125312, 421560603648, 420285030208, 419004404992, 417718728000, 416427999232, 415132218688, 413831386368, 412525502272,
  411214566400, 409898578752, 408577539328, 407251448128, 405920305152, 404584110400, 403242863872, 401896565568, 400545215488, 399188813632,
  397827360000, 396460854592, 395089297408, 393712688448, 392331027712, 390944315200, 389552550912, 388155734848, 386753867008, 385346947392,
  383934976000, 382517952832, 381095877888, 379668751168, 378236572672, 376799342400, 375357060352, 373909726528, 372457340928, 370999903552,
  369537414400, 368069873472, 366597280768, 365119636288, 363636940032, 362149192000, 360656392192, 359158540608, 357655637248, 356147682112,
  354634675200, 353116616512, 351593506048, 350065343808, 348532129792, 346993864000, 345450546432, 343902177088, 342348755968, 340790283072,
  339226758400, 337658181952, 336084553728, 334505873728, 332922141952, 331333358400, 329739523072, 328140635968, 326536697088, 324927706432,
  323313664000, 321694569792, 320070423808, 318441226048, 316806976512, 315167675200, 313523322112, 311873917248, 310219460608, 308559952192,
  306895392000, 305225780032, 303551116288, 301871400768, 300186633472, 298496814400, 296801943552, 295102020928, 293397046528, 291687020352,
  289971942400, 288251812672, 286526631168, 284796397888, 283061112832, 281320776000, 279575387392, 277824947008, 276069454848, 274308910912,
  272543315200, 270772667712, 268996968448, 267216217408, 265430414592, 263639560000, 261843653632, 260042695488, 258236685568, 256425623872,
  254609510400, 252788345152, 250962128128, 249130859328, 247294538752, 245453166400, 243606742272, 241755266368, 239898738688, 238037159232,
  236170528000, 234298844992, 232422110208, 230540323648, 228653485312, 226761595200, 224864653312, 222962659648, 221055614208, 219143516992,
  217226368000, 215304167232, 213376914688, 211444610368, 209507254272, 207564846400, 205617386752, 203664875328, 201707312128, 199744697152,
  197777030400, 195804311872, 193826541568, 191843719488, 189855845632, 187862920000, 185864942592, 183861913408, 181853832448, 179840699712,
  177822515200, 175799278912, 173770990848, 171737651008, 169699259392, 167655816000, 165607320832, 163553773888, 161495175168, 159431524672,
  157362822400, 155289068352, 153210262528, 151126404928, 149037495552, 146943534400, 144844521472, 142740456768, 140631340288, 138517172032,
  136397952000, 134273680192, 132144356608, 130009981248, 127870554112, 125726075200, 123576544512, 121421962048, 119262327808, 117097641792,
  114927904000, 112753114432, 110573273088, 108388379968, 106198435072, 104003438400, 101803389952, 99598289728, 97388137728, 95172933952,
  92952678400, 90727371072, 88497011968, 86261601088, 84021138432, 81775624000, 79525057792, 77269439808, 75008770048, 72743048512,
  70472275200, 68196450112, 65915573248, 63629644608, 61338664192, 59042632000, 56741548032, 54435412288, 52124224768, 49807985472,
  47486694400, 45160351552, 42828956928, 40492510528, 38151012352, 35804462400, 33452860672, 31096207168, 28734501888, 26367744832,
  23995936000, 21619075392, 19237163008, 16850198848, 14458182912, 12061115200, 9658995712, 7251824448, 4839601408, 2422326592,
  0]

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
[0, 345597021, 690474537, 1034632548, 1378071054, 1720790055, 2062789551, 2404069543, 2744630030, 3084471012,
  3423592489, 3761994461, 4099676928, 4436639890, 4772883347, 5108407299, 5443211745, 5777296686, 6110662122, 6443308053,
  6775234479, 7106441400, 7436928816, 7766696727, 8095745133, 8424074033, 8751683428, 9078573318, 9404743703, 9730194582,
  10054925956, 10378937825, 10702230188, 11024803046, 11346656399, 11667790246, 11988204588, 12307899425, 12626874756, 12945130582,
  13262666902, 13579483717, 13895581026, 14210958830, 14525617129, 14839555922, 15152775210, 15465274992, 15777055269, 16088116040,
  16398457306, 16708079066, 17016981320, 17325164069, 17632627312, 17939371050, 18245395283, 18550700010, 18855285232, 19159150948,
  19462297159, 19764723864, 20066431064, 20367418759, 20667686948, 20967235632, 21266064811, 21564174484, 21861564652, 22158235315,
  22454186473, 22749418126, 23043930274, 23337722917, 23630796055, 23923149688, 24214783816, 24505698439, 24795893557, 25085369170,
  25374125278, 25662161882, 25949478981, 26236076575, 26521954665, 26807113250, 27091552331, 27375271907, 27658271979, 27940552547,
  28222113610, 28502955169, 28783077224, 29062479775, 29341162821, 29619126363, 29896370401, 30172894935, 30448699965, 30723785491,
  30998151512, 31271798029, 31544725042, 31816932551, 32088420556, 32359189057, 32629238054, 32898567547, 33167177536, 33435068021,
  33702239002, 33968690478, 34234422450, 34499434918, 34763727882, 35027301341, 35290155296, 35552289747, 35813704693, 36074400135,
  36334376072, 36593632504, 36852169432, 37109986855, 37367084773, 37623463186, 37879122094, 38134061497, 38388281395, 38641781787,
  38894562674, 39146624055, 39397965931, 39648588301, 39898491165, 40147674524, 40396138377, 40643882724, 40890907564, 41137212898,
  41382798726, 41627665047, 41871811862, 42115239170, 42357946971, 42599935266, 42841204054, 43081753335, 43321583109, 43560693376,
  43799084135, 44036755387, 44273707132, 44509939369, 44745452099, 44980245322, 45214319037, 45447673245, 45680307945, 45912223138,
  46143418823, 46373895001, 46603651671, 46832688834, 47061006489, 47288604637, 47515483277, 47741642410, 47967082036, 48191802155,
  48415802767, 48639083872, 48861645470, 49083487562, 49304610147, 49525013226, 49744696799, 49963660866, 50181905427, 50399430482,
  50616236032, 50832322076, 51047688615, 51262335650, 51476263180, 51689471206, 51901959728, 52113728746, 52324778261, 52535108272,
  52744718780, 52953609786, 53161781289, 53369233290, 53575965789, 53781978786, 53987272282, 54191846277, 54395700771, 54598835764,
  54801251257, 55002947249, 55203923741, 55404180733, 55603718226, 55802536219, 56000634713, 56198013707, 56394673202, 56590613198,
  56785833695, 56980334693, 57174116192, 57367178192, 57559520692, 57751143693, 57942047195, 58132231198, 58321695701, 58510440705,
  58698466209, 58885772213, 59072358717, 59258225720, 59443373222, 59627801223, 59811509723, 59994498721, 60176768217, 60358318211,
  60539148702, 60719259690, 60898651174, 61077323154, 61255275630, 61432508601, 61609022066, 61784816025, 61959890478, 62134245424,
  62307880862, 62480796792, 62652993213, 62824470125, 62995227527, 63165265419, 63334583800, 63503182669, 63671062026, 63838221870,
  64004662201, 64170383019, 64335384323, 64499666112, 64663228386, 64826071144, 64988194386, 65149598112, 65310282321, 65470247013,
  65629492188, 65788017845, 65945823984, 66102910605, 66259277707, 66414925291, 66569853356, 66724061902, 66877550929, 67030320437,
  67182370427, 67333700898, 67484311851, 67634203285, 67783375201, 67931827600, 68079560481, 68226573845, 68372867693, 68518442025,
  68663296842, 68807432144, 68950847932, 69093544207, 69235520969, 69376778220, 69517315960, 69657134190, 69796232912, 69934612126,
  70072271834, 70209212037, 70345432736, 70480933932, 70615715626, 70749777820, 70883120516, 71015743715, 71147647418, 71278831627,
  71409296343, 71539041568, 71668067303, 71796373550, 71923960310, 72050827585, 72176975377, 72302403687, 72427112516, 72551101866,
  72674371739, 72796922135, 72918753056, 73039864504, 73160256479, 73279928982, 73398882014, 73517115576, 73634629669, 73751424293,
  73867499449, 73982855137, 74097491356, 74211408107, 74324605389, 74437083202, 74548841546, 74659880419, 74770199821, 74879799751,
  74988680207, 75096841188, 75204282692, 75311004718, 75417007263, 75522290326, 75626853904, 75730697995, 75833822597, 75936227707,
  76037913323, 76138879441, 76239126059, 76338653174, 76437460783, 76535548883, 76632917470, 76729566542, 76825496095, 76920706126,
  77015196632, 77108967609, 77202019054, 77294350964, 77385963336, 77476856166, 77567029451, 77656483188, 77745217374, 77833232006,
  77920527081, 78007102597, 78092958550, 78178094939, 78262511760, 78346209012, 78429186692, 78511444798, 78592983329, 78673802283,
  78753901658, 78833281454, 78911941669, 78989882302, 79067103353, 79143604822, 79219386709, 79294449013, 79368791735, 79442414876,
  79515318437, 79587502418, 79658966822, 79729711650, 79799736904, 79869042586, 79937628698, 80005495244, 80072642227, 80139069650,
  80204777517, 80269765831, 80334034597, 80397583820, 80460413504, 80522523654, 80583914276, 80644585375, 80704536957, 80763769028,
  80822281594, 80880074661, 80937148237, 80993502328, 81049136942, 81104052085, 81158247765, 81211723990, 81264480768, 81316518106,
  81367836012, 81418434494, 81468313560, 81517473219, 81565913478, 81613634346, 81660635830, 81706917938, 81752480679, 81797324060,
  81841448089, 81884852773, 81927538119, 81969504134, 82010750824, 82051278196, 82091086256, 82130175009, 82168544460, 82206194613,
  82243125472, 82279337041, 82314829321, 82349602315, 82383656023, 82416990445, 82449605580, 82481501426, 82512677980, 82543135237,
  82572873192, 82601891837, 82630191164, 82657771163, 82684631821, 82710773125, 82736195060, 82760897609, 82784880755, 82808144479,
  82830688762, 82852513584, 82873618923, 82894004758, 82913671068, 82932617830, 82950845022, 82968352621, 82985140605, 83001208951,
  83016557637, 83031186641, 83045095942, 83058285519, 83070755351, 83082505418, 83093535701, 83103846181, 83113436840, 83122307662,
  83130458630, 83137889729, 83144600946, 83150592267, 83155863680, 83160415175, 83164246742, 83167358373, 83169750061, 83171421800,
  83172373586, 83172605416, 83172117288, 83170909202, 83168981159, 83166333161, 83162965213, 83158877320, 83154069489, 83148541729,
  83142294050, 83135326463, 83127638982, 83119231622, 83110104399, 83100257330, 83089690434, 83078403732, 83066397246, 83053670999,
  83040225016, 83026059322, 83011173945, 82995568912, 82979244254, 82962200001, 82944436184, 82925952836, 82906749990, 82886827681,
  82866185945, 82844824817, 82822744334, 82799944534, 82776425455, 82752187135, 82727229614, 82701552931, 82675157125, 82648042236,
  82620208305, 82591655371, 82562383474, 82532392653, 82501682948, 82470254398, 82438107041, 82405240915, 82371656058, 82337352505,
  82302330291, 82266589451, 82230130018, 82192952023, 82155055496, 82116440465, 82077106957, 82037054997, 81996284607, 81954795807,
  81912588615, 81869663046, 81826019112, 81781656822, 81736576182, 81690777195, 81644259860, 81597024171, 81549070120, 81500397694,
  81451006875, 81400897640, 81350069961, 81298523805, 81246259134, 81193275902, 81139574059, 81085153547, 81030014301, 80974156249,
  80917579311, 80860283398, 80802268414, 80743534252, 80684080796, 80623907920, 80563015487, 80501403348, 80439071342, 80376019294,
  80312247015, 80247754301, 80182540932, 80116606669, 80049951293, 79982574601, 79914476409, 79845656548, 79776114866, 79705851226,
  79634865512, 79563157619, 79490727456, 79417574947, 79343700030, 79269102656, 79193782790, 79117740410, 79040975506, 78963488080,
  78885278145, 78806345727, 78726690861, 78646313595, 78565213985, 78483392097, 78400848008, 78317581802, 78233593573, 78148883423,
  78063451462, 77977297807, 77890422583, 77802825922, 77714507963, 77625468850, 77535708733, 77445227768, 77354026117, 77262103945,
  77169461422, 77076098722, 76982016023, 76887213507, 76791691363, 76695449794, 76598489003, 76500809194, 76402410573, 76303293346,
  76203457719, 76102903899, 76001632090, 75899642502, 75796935343, 75693510819, 75589369133, 75484510486, 75378935076, 75272643098,
  75165634743, 75057910198, 74949469646, 74840313265, 74730441229, 74619853706, 74508550858, 74396532842, 74283799807, 74170351899,
  74056189257, 73941312012, 73825720287, 73709414195, 73592393840, 73474659318, 73356210714, 73237048102, 73117171544, 72996581092,
  72875276787, 72753258656, 72630526713, 72507080958, 72382921380, 72258047954, 72132460636, 72006159369, 71879144079, 71751414673,
  71622971044, 71493813063, 71363940586, 71233353446, 71102051457, 70970034413, 70837302084, 70703854218, 70569690540, 70434810750,
  70299214522, 70162901504, 70025871317, 69888123552, 69749657771, 69610473507, 69470570259, 69329947494, 69188604642, 69046541097,
  68903756214, 68760249308, 68616019653, 68471066478, 68325388965, 68178986249, 68031857413, 67884001487, 67735417441, 67586104187,
  67436060571, 67285285370, 67133777288, 66981534951, 66828556900, 66674841583, 66520387349, 66365192438, 66209254967, 66052572920,
  65895144127, 65736966245, 65578036718, 65418357669, 65257931266, 65096759557, 64934844429, 64772187814, 64608791608, 64444658390,
  64279789379, 64114186400, 63947851243, 63780785661, 63612991367, 63444470040, 63275223319, 63105252807, 62934560024, 62763146497,
  62591013717, 62418163137, 62244596171, 62070314196, 61895318502, 61719610391, 61543191125, 61366061929, 61188223988, 61009678399,
  60830426270, 60650468670, 60469806629, 60288441137, 60106373145, 59923603563, 59740133262, 59555963019, 59371093623, 59185525822,
  58999260324, 58812297795, 58624638859, 58436284773, 58247237310, 58057496834, 57867063781, 57675938428, 57484121007, 57291611823,
  57098411017, 56904518684, 56709935604, 56514661773, 56318697139, 56122041602, 55924695014, 55726657177, 55527927843, 55328506846,
  55128393835, 54927588406, 54726090104, 54523898556, 54321013196, 54117433403, 53913158641, 53708188173, 53502521645, 53296158345,
  53089097350, 52881337675, 52672878270, 52463718021, 52253855907, 52043290679, 51832021016, 51620045528, 51407362752, 51193971322,
  50979869622, 50765055956, 50549528548, 50333285804, 50116325916, 49898646588, 49680245854, 49461121559, 49241271279, 49020692807,
  48799383492, 48577340974, 48354562340, 48131044861, 47906785610, 47681781520, 47456029427, 47229526003, 47002267751, 46774251055,
  46545472144, 46315927090, 46085611810, 45854522006, 45622653380, 45390001243, 45156560697, 44922326624, 44687293669, 44451456225,
  44214808423, 43977344103, 43739056803, 43499939732, 43259985832, 43019187547, 42777536902, 42535025470, 42291644322, 42047383977,
  41802234347, 41556184664, 41309223430, 41061338227, 40812515648, 40562741143, 40311998816, 40060271180, 39807538794, 39553779814,
  39298969329, 39043077642, 38786710307, 38529875246, 38272559080, 38014742825, 37756434422, 37497630990, 37238423225, 36978636826,
  36718352080, 36457565974, 36196275456, 35934477430, 35672168759, 35409346260, 35146006708, 34882140927, 34617751505, 34352835073,
  34087388215, 33821407463, 33554889298, 33287823957, 33020214013, 32752055785, 32483345547, 32214079490, 31944247293, 31673851515,
  31402888192, 31131353269, 30859242637, 30586552120, 30313277476, 30039414388, 29764951543, 29489891413, 29214229460, 28937961065,
  28661081528, 28383586068, 28105557591, 27827064475, 27547925382, 27268149924, 26987717822, 26706623575, 26424876971, 26142456922,
  25859357635, 25575668226, 25291287503, 25006209285, 24720427296, 24433935098, 24146726136, 23858793733, 23570148186, 23280765332,
  22990638050, 22699759024, 22408138809, 22115751724, 21822589980, 21528664285, 21233947701, 20938489421, 20642242586, 20345178940,
  20047289478, 19748564922, 19448995776, 19148593150, 18847326133, 18545184443, 18242157540, 17938234543, 17633426764, 17327700189,
  17021042961, 16713442892, 16404921724, 16095450307, 15784963258, 15473501125, 15161037436, 14847535076, 14533019904, 14217431760,
  13900806068, 13583068433, 13264240055, 12944292144, 12623203876, 12300959341, 11977534266, 11652903174, 11327047167, 10999942611,
  10671565007, 10341890630, 10010887169, 9678550588, 9344825556, 9009680244, 8673081094, 8334992372, 7995375883, 7654191847,
  7311396709, 6966945044, 6620787513, 6272882670, 5923158651, 5571553658, 5218000662, 4862426141, 4504749406, 4144882032,
  3782725457, 3418174121, 3051096929, 2681352916, 2308779980, 1933188535, 1554356060, 1172010895, 785821262, 395366694,
  0]

private def eVec130 : List Nat :=
[0, 4049605, 8095383, 12137295, 16175298, 20209354, 24239421, 28265460, 32287430, 36305291,
  40319004, 44328528, 48333823, 52334851, 56331570, 60323942, 64311927, 68295486, 72274579, 76249168,
  80219212, 84184673, 88145513, 92101691, 96053170, 99999910, 103941873, 107879021, 111811315, 115738716,
  119661187, 123578689, 127491184, 131398634, 135301001, 139198248, 143090336, 146977229, 150858888, 154735276,
  158606355, 162472089, 166332441, 170187372, 174036847, 177880828, 181719278, 185552162, 189379441, 193201080,
  197017043, 200827292, 204631792, 208430507, 212223401, 216010437, 219791579, 223566793, 227336043, 231099292,
  234856506, 238607649, 242352685, 246091581, 249824300, 253550808, 257271070, 260985051, 264692716, 268394032,
  272088963, 275777475, 279459534, 283135107, 286804157, 290466653, 294122560, 297771844, 301414472, 305050410,
  308679625, 312302083, 315917752, 319526598, 323128588, 326723689, 330311869, 333893095, 337467334, 341034554,
  344594723, 348147808, 351693777, 355232598, 358764239, 362288669, 365805855, 369315766, 372818371, 376313638,
  379801536, 383282034, 386755100, 390220705, 393678816, 397129403, 400572436, 404007885, 407435718, 410855905,
  414268417, 417673223, 421070293, 424459598, 427841107, 431214792, 434580622, 437938569, 441288603, 444630694,
  447964815, 451290935, 454609027, 457919061, 461221009, 464514842, 467800532, 471078052, 474347371, 477608464,
  480861301, 484105856, 487342100, 490570005, 493789546, 497000693, 500203420, 503397700, 506583507, 509760812,
  512929589, 516089813, 519241456, 522384491, 525518894, 528644637, 531761694, 534870041, 537969650, 541060496,
  544142555, 547215799, 550280205, 553335747, 556382399, 559420138, 562448937, 565468773, 568479621, 571481456,
  574474255, 577457992, 580432644, 583398187, 586354597, 589301850, 592239923, 595168792, 598088434, 600998826,
  603899945, 606791767, 609674269, 612547430, 615411226, 618265635, 621110635, 623946203, 626772317, 629588955,
  632396096, 635193717, 637981797, 640760315, 643529248, 646288577, 649038279, 651778334, 654508721, 657229419,
  659940407, 662641666, 665333174, 668014911, 670686858, 673348994, 676001299, 678643754, 681276338, 683899034,
  686511820, 689114678, 691707590, 694290535, 696863494, 699426450, 701979384, 704522277, 707055110, 709577866,
  712090527, 714593073, 717085489, 719567755, 722039855, 724501770, 726953484, 729394979, 731826238, 734247244,
  736657981, 739058431, 741448579, 743828407, 746197899, 748557040, 750905812, 753244201, 755572190, 757889764,
  760196906, 762493603, 764779838, 767055596, 769320862, 771575621, 773819859, 776053560, 778276711, 780489297,
  782691303, 784882716, 787063522, 789233706, 791393254, 793542154, 795680392, 797807954, 799924827, 802030998,
  804126455, 806211183, 808285171, 810348406, 812400875, 814442566, 816473467, 818493566, 820502851, 822501310,
  824488931, 826465703, 828431614, 830386654, 832330810, 834264072, 836186429, 838097871, 839998386, 841887964,
  843766594, 845634267, 847490972, 849336700, 851171439, 852995182, 854807917, 856609636, 858400329, 860179986,
  861948600, 863706161, 865452659, 867188087, 868912435, 870625696, 872327861, 874018921, 875698870, 877367698,
  879025397, 880671961, 882307382, 883931652, 885544764, 887146711, 888737486, 890317081, 891885491, 893442708,
  894988726, 896523538, 898047139, 899559522, 901060681, 902550610, 904029304, 905496756, 906952962, 908397916,
  909831613, 911254047, 912665214, 914065108, 915453725, 916831061, 918197111, 919551870, 920895335, 922227501,
  923548364, 924857921, 926156167, 927443099, 928718714, 929983007, 931235977, 932477620, 933707933, 934926913,
  936134557, 937330863, 938515828, 939689450, 940851727, 942002657, 943142237, 944270466, 945387342, 946492863,
  947587029, 948669837, 949741287, 950801377, 951850107, 952887475, 953913481, 954928124, 955931404, 956923320,
  957903873, 958873062, 959830886, 960777347, 961712445, 962636180, 963548552, 964449562, 965339212, 966217501,
  967084431, 967940002, 968784218, 969617077, 970438583, 971248737, 972047541, 972834996, 973611104, 974375868,
  975129290, 975871372, 976602116, 977321527, 978029605, 978726354, 979411778, 980085878, 980748659, 981400123,
  982040275, 982669117, 983286654, 983892889, 984487827, 985071471, 985643825, 986204895, 986754683, 987293196,
  987820437, 988336412, 988841125, 989334582, 989816787, 990287746, 990747464, 991195947, 991633200, 992059230,
  992474041, 992877641, 993270034, 993651228, 994021229, 994380043, 994727676, 995064136, 995389429, 995703562,
  996006542, 996298377, 996579073, 996848638, 997107079, 997354405, 997590622, 997815738, 998029762, 998232702,
  998424565, 998605360, 998775096, 998933780, 999081422, 999218030, 999343613, 999458179, 999561739, 999654300,
  999735873, 999806467, 999866091, 999914754, 999952467, 999979239, 999995080, 1000000000, 999994009, 999977118,
  999949336, 999910674, 999861143, 999800753, 999729515, 999647440, 999554538, 999450821, 999336300, 999210986,
  999074890, 998928024, 998770399, 998602028, 998422921, 998233091, 998032549, 997821308, 997599380, 997366778,
  997123513, 996869598, 996605046, 996329869, 996044081, 995747694, 995440722, 995123177, 994795074, 994456424,
  994107242, 993747542, 993377337, 992996641, 992605467, 992203831, 991791746, 991369226, 990936286, 990492940,
  990039204, 989575090, 989100615, 988615794, 988120640, 987615170, 987099399, 986573341, 986037013, 985490430,
  984933608, 984366562, 983789308, 983201862, 982604241, 981996459, 981378535, 980750483, 980112321, 979464065,
  978805731, 978137337, 977458899, 976770434, 976071959, 975363492, 974645049, 973916648, 973178307, 972430042,
  971671872, 970903814, 970125885, 969338105, 968540490, 967733059, 966915829, 966088820, 965252049, 964405535,
  963549297, 962683352, 961807720, 960922419, 960027467, 959122885, 958208691, 957284903, 956351542, 955408626,
  954456174, 953494206, 952522742, 951541800, 950551401, 949551563, 948542308, 947523654, 946495621, 945458229,
  944411499, 943355451, 942290103, 941215478, 940131594, 939038473, 937936134, 936824598, 935703886, 934574018,
  933435015, 932286898, 931129687, 929963403, 928788066, 927603699, 926410321, 925207954, 923996620, 922776338,
  921547130, 920309018, 919062023, 917806165, 916541467, 915267950, 913985636, 912694545, 911394699, 910086121,
  908768831, 907442852, 906108204, 904764911, 903412993, 902052473, 900683374, 899305717, 897919525, 896524821,
  895121629, 893709970, 892289869, 890861348, 889424432, 887979143, 886525506, 885063545, 883593283, 882114745,
  880627955, 879132938, 877629717, 876118318, 874598765, 873071083, 871535297, 869991433, 868439514, 866879567,
  865311617, 863735689, 862151808, 860560000, 858960291, 857352707, 855737273, 854114015, 852482958, 850844130,
  849197556, 847543262, 845881274, 844211619, 842534322, 840849410, 839156910, 837456847, 835749249, 834034141,
  832311551, 830581505, 828844029, 827099149, 825346894, 823587289, 821820361, 820046137, 818264643, 816475907,
  814679955, 812876814, 811066511, 809249072, 807424525, 805592896, 803754212, 801908501, 800055788, 798196101,
  796329467, 794455912, 792575464, 790688150, 788793995, 786893028, 784985274, 783070761, 781149516, 779221565,
  777286935, 775345653, 773397747, 771443241, 769482164, 767514542, 765540401, 763559769, 761572671, 759579135,
  757579188, 755572855, 753560163, 751541139, 749515809, 747484200, 745446338, 743402250, 741351961, 739295498,
  737232887, 735164155, 733089328, 731008432, 728921492, 726828536, 724729588, 722624676, 720513824, 718397060,
  716274407, 714145894, 712011544, 709871384, 707725440, 705573737, 703416300, 701253156, 699084329, 696909844,
  694729728, 692544006, 690352702, 688155842, 685953451, 683745553, 681532175, 679313341, 677089075, 674859403,
  672624349, 670383939, 668138195, 665887161, 663630875, 661369380, 659102714, 656830918, 654554031, 652272092,
  649985140, 647693214, 645396351, 643094591, 640787969, 638476525, 636160295, 633839316, 631513624, 629183256,
  626848247, 624508633, 622164450, 619815733, 617462517, 615104836, 612742725, 610376218, 608005348, 605630149,
  603250655, 600866898, 598478911, 596086728, 593690379, 591289897, 588885315, 586476662, 584063972, 581647274,
  579226600, 576801981, 574373446, 571941025, 569504749, 567064648, 564620750, 562173085, 559721682, 557266569,
  554807776, 552345330, 549879260, 547409593, 544936357, 542459580, 539979289, 537495510, 535008271, 532517599,
  530023519, 527526058, 525025242, 522521096, 520013647, 517502920, 514988939, 512471731, 509951319, 507427729,
  504900985, 502371111, 499838131, 497302070, 494762950, 492220795, 489675630, 487127476, 484576357, 482022295,
  479465314, 476905436, 474342683, 471777076, 469208639, 466637393, 464063360, 461486560, 458907015, 456324747,
  453739776, 451152124, 448561809, 445968854, 443373279, 440775103, 438174347, 435571030, 432965172, 430356794,
  427745913, 425132550, 422516723, 419898451, 417277754, 414654650, 412029157, 409401294, 406771078, 404138529,
  401503664, 398866501, 396227058, 393585351, 390941399, 388295219, 385646827, 382996242, 380343479, 377688556,
  375031489, 372372295, 369710989, 367047589, 364382111, 361714569, 359044981, 356373362, 353699727, 351024093,
  348346474, 345666886, 342987298, 340307710, 337628122, 334948534, 332268946, 329589358, 326909770, 324230182,
  321550594, 318871006, 316191418, 313511830, 310832242, 308152654, 305473066, 302793478, 300113890, 297434302,
  294754714, 292075126, 289395538, 286715950, 284036362, 281356774, 278677186, 275997598, 273318010, 270638422,
  267958834, 265279246, 262599658, 259920070, 257240482, 254560894, 251881306, 249201718, 246522130, 243842542,
  241162954, 238483366, 235803778, 233124190, 230444602, 227765014, 225085426, 222405838, 219726250, 217046662,
  214367074, 211687486, 209007898, 206328310, 203648722, 200969134, 198289546, 195609958, 192930370, 190250782,
  187571194, 184891606, 182212018, 179532430, 176852842, 174173254, 171493666, 168814078, 166134490, 163454902,
  160775314, 158095726, 155416138, 152736550, 150056962, 147377374, 144697786, 142018198, 139338610, 136659022,
  133979434, 131299846, 128620258, 125940670, 123261082, 120581494, 117901906, 115222318, 112542730, 109863142,
  107183554, 104503966, 101824378, 99144790, 96465202, 93785614, 91106026, 88426437, 85746848, 83067259,
  80387670, 77708081, 75028492, 72348903, 69669314, 66989725, 64310136, 61630547, 58950958, 56271369,
  53591780, 50912191, 48232602, 45553013, 42873424, 40193835, 37514246, 34834657, 32155068, 29475479,
  26795890, 24116301, 21436712, 18757123, 16077534, 13397945, 10718356, 8038767, 5359178, 2679589,
  0]

private def u130 : List Nat :=
[0, 345597022, 690474538, 1034632549, 1378071055, 1720790056, 2062789552, 2404069544, 2744630031, 3084471013,
  3423592490, 3761994462, 4099676929, 4436639891, 4772883348, 5108407300, 5443211746, 5777296687, 6110662123, 6443308054,
  6775234480, 7106441401, 7436928817, 7766696728, 8095745134, 8424074034, 8751683429, 9078573319, 9404743704, 9730194583,
  10054925957, 10378937826, 10702230189, 11024803047, 11346656400, 11667790247, 11988204589, 12307899426, 12626874757, 12945130583,
  13262666903, 13579483718, 13895581027, 14210958831, 14525617130, 14839555923, 15152775211, 15465274993, 15777055270, 16088116041,
  16398457307, 16708079067, 17016981321, 17325164070, 17632627313, 17939371051, 18245395284, 18550700011, 18855285233, 19159150949,
  19462297160, 19764723865, 20066431065, 20367418760, 20667686949, 20967235633, 21266064812, 21564174485, 21861564653, 22158235316,
  22454186474, 22749418127, 23043930275, 23337722918, 23630796056, 23923149689, 24214783817, 24505698440, 24795893558, 25085369171,
  25374125279, 25662161883, 25949478982, 26236076576, 26521954666, 26807113251, 27091552332, 27375271908, 27658271980, 27940552548,
  28222113611, 28502955170, 28783077225, 29062479776, 29341162822, 29619126364, 29896370402, 30172894936, 30448699966, 30723785492,
  30998151513, 31271798030, 31544725043, 31816932552, 32088420557, 32359189058, 32629238055, 32898567548, 33167177537, 33435068022,
  33702239003, 33968690479, 34234422451, 34499434919, 34763727883, 35027301342, 35290155297, 35552289748, 35813704694, 36074400136,
  36334376073, 36593632505, 36852169433, 37109986856, 37367084774, 37623463187, 37879122095, 38134061498, 38388281396, 38641781788,
  38894562675, 39146624056, 39397965932, 39648588302, 39898491166, 40147674525, 40396138379, 40643882726, 40890907566, 41137212900,
  41382798728, 41627665049, 41871811864, 42115239172, 42357946973, 42599935268, 42841204056, 43081753337, 43321583111, 43560693378,
  43799084137, 44036755389, 44273707134, 44509939371, 44745452101, 44980245324, 45214319039, 45447673247, 45680307947, 45912223140,
  46143418825, 46373895003, 46603651673, 46832688836, 47061006491, 47288604639, 47515483279, 47741642412, 47967082038, 48191802157,
  48415802769, 48639083874, 48861645472, 49083487564, 49304610149, 49525013228, 49744696801, 49963660868, 50181905429, 50399430484,
  50616236034, 50832322078, 51047688617, 51262335652, 51476263182, 51689471208, 51901959730, 52113728748, 52324778263, 52535108274,
  52744718782, 52953609788, 53161781291, 53369233292, 53575965791, 53781978788, 53987272284, 54191846279, 54395700773, 54598835766,
  54801251259, 55002947251, 55203923743, 55404180735, 55603718228, 55802536221, 56000634715, 56198013709, 56394673204, 56590613200,
  56785833697, 56980334695, 57174116194, 57367178194, 57559520694, 57751143695, 57942047197, 58132231200, 58321695703, 58510440707,
  58698466211, 58885772215, 59072358719, 59258225722, 59443373224, 59627801225, 59811509725, 59994498723, 60176768219, 60358318213,
  60539148704, 60719259692, 60898651176, 61077323156, 61255275632, 61432508603, 61609022068, 61784816027, 61959890480, 62134245426,
  62307880864, 62480796794, 62652993215, 62824470127, 62995227529, 63165265421, 63334583802, 63503182671, 63671062028, 63838221872,
  64004662203, 64170383021, 64335384325, 64499666114, 64663228388, 64826071146, 64988194388, 65149598114, 65310282323, 65470247015,
  65629492190, 65788017847, 65945823986, 66102910607, 66259277709, 66414925293, 66569853358, 66724061904, 66877550931, 67030320439,
  67182370429, 67333700900, 67484311853, 67634203287, 67783375203, 67931827602, 68079560483, 68226573847, 68372867695, 68518442027,
  68663296844, 68807432146, 68950847934, 69093544209, 69235520971, 69376778222, 69517315962, 69657134192, 69796232914, 69934612128,
  70072271836, 70209212039, 70345432738, 70480933934, 70615715628, 70749777822, 70883120518, 71015743717, 71147647420, 71278831629,
  71409296345, 71539041570, 71668067305, 71796373552, 71923960312, 72050827587, 72176975379, 72302403689, 72427112518, 72551101868,
  72674371741, 72796922137, 72918753058, 73039864506, 73160256481, 73279928984, 73398882016, 73517115578, 73634629671, 73751424295,
  73867499451, 73982855139, 74097491358, 74211408109, 74324605391, 74437083204, 74548841548, 74659880421, 74770199823, 74879799753,
  74988680209, 75096841190, 75204282694, 75311004720, 75417007265, 75522290328, 75626853906, 75730697997, 75833822599, 75936227709,
  76037913325, 76138879443, 76239126061, 76338653176, 76437460785, 76535548885, 76632917472, 76729566544, 76825496097, 76920706128,
  77015196634, 77108967611, 77202019056, 77294350966, 77385963338, 77476856168, 77567029453, 77656483190, 77745217376, 77833232008,
  77920527083, 78007102599, 78092958552, 78178094941, 78262511762, 78346209014, 78429186694, 78511444800, 78592983331, 78673802285,
  78753901660, 78833281456, 78911941671, 78989882304, 79067103355, 79143604824, 79219386711, 79294449015, 79368791737, 79442414878,
  79515318439, 79587502420, 79658966824, 79729711652, 79799736906, 79869042588, 79937628700, 80005495246, 80072642229, 80139069652,
  80204777519, 80269765833, 80334034599, 80397583822, 80460413506, 80522523656, 80583914278, 80644585377, 80704536959, 80763769030,
  80822281596, 80880074663, 80937148239, 80993502330, 81049136944, 81104052087, 81158247767, 81211723992, 81264480770, 81316518108,
  81367836014, 81418434496, 81468313562, 81517473221, 81565913480, 81613634348, 81660635832, 81706917940, 81752480681, 81797324062,
  81841448091, 81884852775, 81927538121, 81969504136, 82010750826, 82051278198, 82091086258, 82130175011, 82168544462, 82206194615,
  82243125474, 82279337043, 82314829323, 82349602317, 82383656025, 82416990447, 82449605582, 82481501428, 82512677982, 82543135239,
  82572873194, 82601891839, 82630191166, 82657771165, 82684631823, 82710773127, 82736195062, 82760897611, 82784880757, 82808144481,
  82830688764, 82852513586, 82873618925, 82894004760, 82913671070, 82932617832, 82950845024, 82968352623, 82985140607, 83001208953,
  83016557639, 83031186643, 83045095944, 83058285521, 83070755353, 83082505420, 83093535703, 83103846183, 83113436842, 83122307664,
  83130458632, 83137889731, 83144600948, 83150592269, 83155863682, 83160415177, 83164246744, 83167358375, 83169750063, 83171421802,
  83172373588, 83172605418, 83172117290, 83170909204, 83168981161, 83166333163, 83162965215, 83158877322, 83154069491, 83148541731,
  83142294052, 83135326465, 83127638984, 83119231624, 83110104401, 83100257332, 83089690436, 83078403734, 83066397248, 83053671001,
  83040225018, 83026059324, 83011173947, 82995568914, 82979244256, 82962200003, 82944436186, 82925952838, 82906749992, 82886827683,
  82866185947, 82844824819, 82822744336, 82799944536, 82776425457, 82752187137, 82727229616, 82701552933, 82675157127, 82648042238,
  82620208307, 82591655373, 82562383476, 82532392655, 82501682950, 82470254400, 82438107043, 82405240917, 82371656060, 82337352507,
  82302330293, 82266589453, 82230130020, 82192952025, 82155055498, 82116440467, 82077106959, 82037054999, 81996284609, 81954795809,
  81912588617, 81869663048, 81826019114, 81781656824, 81736576184, 81690777197, 81644259862, 81597024173, 81549070122, 81500397696,
  81451006877, 81400897642, 81350069963, 81298523807, 81246259136, 81193275904, 81139574061, 81085153549, 81030014303, 80974156251,
  80917579313, 80860283400, 80802268416, 80743534254, 80684080798, 80623907922, 80563015489, 80501403350, 80439071344, 80376019296,
  80312247017, 80247754303, 80182540934, 80116606671, 80049951295, 79982574603, 79914476411, 79845656550, 79776114868, 79705851228,
  79634865514, 79563157621, 79490727458, 79417574949, 79343700032, 79269102658, 79193782792, 79117740412, 79040975508, 78963488082,
  78885278147, 78806345729, 78726690863, 78646313597, 78565213987, 78483392099, 78400848010, 78317581804, 78233593575, 78148883425,
  78063451464, 77977297809, 77890422585, 77802825924, 77714507965, 77625468852, 77535708735, 77445227770, 77354026119, 77262103947,
  77169461424, 77076098724, 76982016025, 76887213509, 76791691365, 76695449796, 76598489005, 76500809196, 76402410575, 76303293348,
  76203457721, 76102903901, 76001632092, 75899642504, 75796935345, 75693510821, 75589369135, 75484510488, 75378935078, 75272643100,
  75165634745, 75057910200, 74949469648, 74840313267, 74730441231, 74619853708, 74508550860, 74396532844, 74283799809, 74170351901,
  74056189259, 73941312014, 73825720289, 73709414197, 73592393842, 73474659320, 73356210716, 73237048104, 73117171546, 72996581094,
  72875276789, 72753258658, 72630526715, 72507080960, 72382921382, 72258047956, 72132460638, 72006159371, 71879144081, 71751414675,
  71622971046, 71493813065, 71363940588, 71233353448, 71102051459, 70970034415, 70837302086, 70703854220, 70569690542, 70434810752,
  70299214524, 70162901506, 70025871319, 69888123554, 69749657773, 69610473509, 69470570261, 69329947496, 69188604644, 69046541099,
  68903756216, 68760249310, 68616019655, 68471066480, 68325388967, 68178986251, 68031857415, 67884001489, 67735417443, 67586104189,
  67436060573, 67285285372, 67133777290, 66981534953, 66828556902, 66674841585, 66520387351, 66365192440, 66209254969, 66052572922,
  65895144129, 65736966247, 65578036720, 65418357671, 65257931268, 65096759559, 64934844431, 64772187816, 64608791610, 64444658392,
  64279789381, 64114186402, 63947851245, 63780785663, 63612991369, 63444470042, 63275223321, 63105252809, 62934560026, 62763146499,
  62591013719, 62418163139, 62244596173, 62070314198, 61895318504, 61719610393, 61543191127, 61366061931, 61188223990, 61009678401,
  60830426272, 60650468672, 60469806631, 60288441139, 60106373147, 59923603565, 59740133264, 59555963021, 59371093625, 59185525824,
  58999260326, 58812297797, 58624638861, 58436284775, 58247237312, 58057496836, 57867063783, 57675938430, 57484121009, 57291611825,
  57098411019, 56904518686, 56709935606, 56514661775, 56318697141, 56122041604, 55924695016, 55726657179, 55527927845, 55328506848,
  55128393837, 54927588408, 54726090106, 54523898558, 54321013198, 54117433405, 53913158643, 53708188175, 53502521647, 53296158347,
  53089097352, 52881337677, 52672878271, 52463718022, 52253855908, 52043290680, 51832021017, 51620045529, 51407362753, 51193971323,
  50979869623, 50765055957, 50549528549, 50333285805, 50116325917, 49898646589, 49680245855, 49461121560, 49241271280, 49020692808,
  48799383493, 48577340975, 48354562341, 48131044862, 47906785611, 47681781521, 47456029428, 47229526004, 47002267752, 46774251056,
  46545472145, 46315927091, 46085611811, 45854522007, 45622653381, 45390001244, 45156560698, 44922326625, 44687293670, 44451456226,
  44214808424, 43977344104, 43739056804, 43499939733, 43259985833, 43019187548, 42777536903, 42535025471, 42291644323, 42047383978,
  41802234348, 41556184665, 41309223431, 41061338228, 40812515649, 40562741144, 40311998817, 40060271181, 39807538795, 39553779815,
  39298969330, 39043077643, 38786710308, 38529875247, 38272559081, 38014742826, 37756434423, 37497630991, 37238423226, 36978636827,
  36718352081, 36457565975, 36196275457, 35934477431, 35672168760, 35409346261, 35146006709, 34882140928, 34617751506, 34352835074,
  34087388216, 33821407464, 33554889299, 33287823958, 33020214014, 32752055786, 32483345548, 32214079491, 31944247294, 31673851516,
  31402888193, 31131353270, 30859242638, 30586552121, 30313277477, 30039414389, 29764951544, 29489891414, 29214229461, 28937961066,
  28661081529, 28383586069, 28105557592, 27827064476, 27547925383, 27268149925, 26987717823, 26706623576, 26424876972, 26142456923,
  25859357636, 25575668227, 25291287504, 25006209286, 24720427297, 24433935099, 24146726137, 23858793734, 23570148187, 23280765333,
  22990638051, 22699759025, 22408138810, 22115751725, 21822589981, 21528664286, 21233947702, 20938489422, 20642242587, 20345178941,
  20047289479, 19748564923, 19448995777, 19148593151, 18847326134, 18545184444, 18242157541, 17938234544, 17633426765, 17327700190,
  17021042962, 16713442893, 16404921725, 16095450308, 15784963259, 15473501126, 15161037437, 14847535077, 14533019905, 14217431761,
  13900806069, 13583068434, 13264240056, 12944292145, 12623203877, 12300959342, 11977534267, 11652903175, 11327047168, 10999942612,
  10671565008, 10341890631, 10010887170, 9678550589, 9344825557, 9009680245, 8673081095, 8334992373, 7995375884, 7654191848,
  7311396710, 6966945045, 6620787514, 6272882671, 5923158652, 5571553659, 5218000663, 4862426142, 4504749407, 4144882033,
  3782725458, 3418174122, 3051096930, 2681352917, 2308779981, 1933188536, 1554356061, 1172010896, 785821263, 395366695,
  0]

private def c170_m0 : List Nat :=
[0, 294369967, 588134137, 881292440, 1173844805, 1465791162, 1757131441, 2047865573, 2337993488, 2627515116,
  2916430389, 3204739237, 3492441592, 3779537385, 4066026547, 4351909010, 4637184706, 4921853567, 5205915525, 5489370513,
  5772218464, 6054459310, 6336092985, 6617119421, 6897538552, 7177350312, 7456554635, 7735151455, 8013140706, 8290522322,
  8567296238, 8843462389, 9119020710, 9393971136, 9668313603, 9942048047, 10215174403, 10487692607, 10759602596, 11030904307,
  11301597676, 11571682640, 11841159136, 12110027102, 12378286476, 12645937195, 12912979197, 13179412421, 13445236805, 13710452289,
  13975058811, 14239056310, 14502444726, 14765223998, 15027394066, 15288954871, 15549906353, 15810248452, 16069981110, 16329104267,
  16587617865, 16845521846, 17102816151, 17359500722, 17615575502, 17871040433, 18125895458, 18380140520, 18633775562, 18886800528,
  19139215362, 19391020007, 19642214408, 19892798509, 20142772255, 20392135591, 20640888463, 20889030815, 21136562594, 21383483746,
  21629794216, 21875493952, 22120582900, 22365061007, 22608928220, 22852184486, 23094829754, 23336863971, 23578287086, 23819099047,
  24059299802, 24298889301, 24537867493, 24776234327, 25013989753, 25251133721, 25487666181, 25723587083, 25958896378, 26193594016,
  26427679949, 26661154128, 26894016505, 27126267031, 27357905658, 27588932339, 27819347026, 28049149671, 28278340227, 28506918647,
  28734884885, 28962238894, 29188980627, 29415110038, 29640627081, 29865531711, 30089823882, 30313503548, 30536570664, 30759025184,
  30980867064, 31202096259, 31422712724, 31642716415, 31862107287, 32080885296, 32299050398, 32516602549, 32733541705, 32949867823,
  33165580859, 33380680769, 33595167511, 33809041042, 34022301318, 34234948297, 34446981937, 34658402195, 34869209028, 35079402395,
  35288982254, 35497948563, 35706301280, 35914040364, 36121165774, 36327677468, 36533575406, 36738859547, 36943529850, 37147586275,
  37351028782, 37553857331, 37756071882, 37957672395, 38158658831, 38359031151, 38558789316, 38757933287, 38956463025, 39154378493,
  39351679652, 39548366464, 39744438892, 39939896898, 40134740445, 40328969496, 40522584015, 40715583965, 40907969310, 41099740015,
  41290896043, 41481437360, 41671363930, 41860675719, 42049372692, 42237454814, 42424922052, 42611774373, 42798011743, 42983634129,
  43168641498, 43353033818, 43536811057, 43719973183, 43902520165, 44084451972, 44265768573, 44446469937, 44626556034, 44806026835,
  44984882310, 45163122430, 45340747167, 45517756492, 45694150377, 45869928794, 46045091716, 46219639117, 46393570969, 46566887247,
  46739587924, 46911672975, 47083142375, 47253996099, 47424234123, 47593856423, 47762862976, 47931253758, 48099028746, 48266187918,
  48432731252, 48598658726, 48763970319, 48928666010, 49092745778, 49256209603, 49419057466, 49581289347, 49742905227, 49903905087,
  50064288909, 50224056675, 50383208368, 50541743970, 50699663465, 50856966836, 51013654068, 51169725144, 51325180049, 51480018768,
  51634241287, 51787847591, 51940837666, 52093211499, 52244969076, 52396110384, 52546635410, 52696544142, 52845836568, 52994512676,
  53142572455, 53290015893, 53436842980, 53583053705, 53728648057, 53873626026, 54017987602, 54161732775, 54304861536, 54447373876,
  54589269785, 54730549254, 54871212275, 55011258839, 55150688937, 55289502561, 55427699703, 55565280355, 55702244508, 55838592155,
  55974323287, 56109437897, 56243935976, 56377817517, 56511082512, 56643730953, 56775762831, 56907178139, 57037976868, 57168159009,
  57297724555, 57426673496, 57555005823, 57682721528, 57809820600, 57936303030, 58062168808, 58187417923, 58312050364, 58436066120,
  58559465179, 58682247529, 58804413157, 58925962049, 59046894191, 59167209568, 59286908164, 59405989964, 59524454951, 59642303109,
  59759534421, 59876148869, 59992146437, 60107527106, 60222290859, 60336437678, 60449967545, 60562880443, 60675176354, 60786855260,
  60897917144, 61008361989, 61118189777, 61227400492, 61335994118, 61443970638, 61551330037, 61658072299, 61764197410, 61869705355,
  61974596119, 62078869690, 62182526055, 62285565201, 62387987117, 62489791791, 62590979213, 62691549374, 62791502264, 62890837875,
  62989556199, 63087657230, 63185140961, 63282007387, 63378256504, 63473888307, 63568902794, 63663299963, 63757079813, 63850242343,
  63942787554, 64034715447, 64126026025, 64216719291, 64306795249, 64396253904, 64485095262, 64573319330, 64660926115, 64747915627,
  64834287875, 64920042870, 65005180623, 65089701147, 65173604456, 65256890563, 65339559485, 65421611237, 65503045836, 65583863301,
  65664063650, 65743646904, 65822613083, 65900962209, 65978694304, 66055809392, 66132307497, 66208188644, 66283452860, 66358100171,
  66432130604, 66505544189, 66578340954, 66650520929, 66722084145, 66793030633, 66863360426, 66933073557, 67002170059, 67070649967,
  67138513315, 67205760140, 67272390478, 67338404365, 67403801840, 67468582940, 67532747704, 67596296171, 67659228380, 67721544372,
  67783244187, 67844327865, 67904795448, 67964646977, 68023882494, 68082502040, 68140505658, 68197893390, 68254665278, 68310821364,
  68366361691, 68421286301, 68475595236, 68529288539, 68582366252, 68634828416, 68686675073, 68737906265, 68788522033, 68838522417,
  68887907457, 68936677193, 68984831664, 69032370909, 69079294965, 69125603869, 69171297658, 69216376367, 69260840031, 69304688683,
  69347922355, 69390541079, 69432544885, 69473933801, 69514707855, 69554867074, 69594411481, 69633341100, 69671655951, 69709356055,
  69746441428, 69782912087, 69818768045, 69854009313, 69888635901, 69922647816, 69956045061, 69988827639, 70020995549, 70052548787,
  70083487346, 70113811216, 70143520385, 70172614836, 70201094549, 70228959500, 70256209662, 70282845004, 70308865490, 70334271080,
  70359061729, 70383237388, 70406798002, 70429743511, 70452073850, 70473788947, 70494888726, 70515373102, 70535241984, 70554495275,
  70573132868, 70591154650, 70608560497, 70625350278, 70641523869, 70657081156, 70672022038, 70686346424, 70700054232, 70713145389,
  70725619830, 70737477498, 70748718344, 70759342327, 70769349414, 70778739580, 70787512805, 70795669079, 70803208398, 70810130764,
  70816436187, 70822124682, 70827196272, 70831650986, 70835488859, 70838709931, 70841314249, 70843301864, 70844672835, 70845427226,
  70845565107, 70845086552, 70843991641, 70842280457, 70839953090, 70837009633, 70833450184, 70829274844, 70824483719, 70819076920,
  70813054559, 70806416754, 70799163626, 70791295300, 70782811902, 70773713564, 70764000421, 70753672609, 70742730267, 70731173538,
  70719002568, 70706217505, 70692818497, 70678805696, 70664179255, 70648939330, 70633086077, 70616619655, 70599540223, 70581847943,
  70563542977, 70544625488, 70525095641, 70504953600, 70484199531, 70462833600, 70440855973, 70418266816, 70395066296, 70371254580,
  70346831834, 70321798223, 70296153913, 70269899069, 70243033855, 70215558433, 70187472966, 70158777615, 70129472539, 70099557896,
  70069033842, 70037900532, 70006158119, 69973806753, 69940846585, 69907277771, 69873100462, 69838314806, 69802920949, 69766919033,
  69730309196, 69693091573, 69655266294, 69616833489, 69577793284, 69538145798, 69497891148, 69457029445, 69415560794, 69373485295,
  69330803045, 69287514133, 69243618643, 69199116653, 69154008236, 69108293458, 69061972378, 69015045049, 68967511518, 68919371825,
  68870626005, 68821274084, 68771316080, 68720752004, 68669581858, 68617805635, 68565423321, 68512434892, 68458840314, 68404639544,
  68349832530, 68294419210, 68238399510, 68181773346, 68124540625, 68066701242, 68008255080, 67949202009, 67889541889, 67829274565,
  67768399870, 67706917623, 67644827631, 67582129685, 67518823562, 67454909023, 67390385814, 67325253666, 67259512291, 67193161386,
  67126200629, 67058629680, 66990448180, 66921655750, 66852251991, 66782236484, 66711608787, 66640368436, 66568514942, 66496047793,
  66422966451, 66349270350, 66274958898, 66200031472, 66124487420, 66048326057, 65971546665, 65894148491, 65816130745, 65737492597,
  65658233175, 65578351563, 65497846799, 65416717870, 65334963708, 65252583189, 65169575123, 65085938254, 65001671247, 64916772685,
  64831241054, 64745074733, 64658271968, 64570834222, 64482762938, 64394059904, 64304727057, 64214765767, 64124177385, 64032963220,
  63941124585, 63848662777, 63755579072, 63661874729, 63567550961, 63472608990, 63377050018, 63280875228, 63184085786, 63086682811,
  62988667377, 62890040593, 62790803603, 62690957424, 62590503027, 62489441473, 62387773777, 62285500963, 62182624176, 62079144345,
  61975062351, 61870379084, 61765095473, 61659212369, 61552730605, 61445650994, 61337974329, 61229701384, 61120832943, 61011369771,
  60901312583, 60790662074, 60679418950, 60567583897, 60455157644, 60342140836, 60228534004, 60114337721, 59999552541, 59884179547,
  59768218791, 59651670797, 59534536068, 59416815086, 59298508313, 59179616188, 59060139130, 58940077535, 58819431745, 58698202113,
  58576388972, 58453992632, 58331013380, 58207451481, 58083307142, 57958580583, 57833272002, 57707381572, 57580909445, 57453855709,
  57326220468, 57198003801, 57069205764, 56939826387, 56809865677, 56679323614, 56548200154, 56416495186, 56284208615, 56151340319,
  56017890151, 55883857935, 55749243469, 55614047040, 55478269335, 55341909970, 55204968621, 55067444846, 54929338172, 54790648189,
  54651374362, 54511516128, 54371073450, 54230045696, 54088432201, 53946232268, 53803445166, 53660070128, 53516106355, 53371553110,
  53226409521, 53080674678, 52934347633, 52787427507, 52639913273, 52491803865, 52343098287, 52193795389, 52043894318, 51893393951,
  51742293003, 51590590146, 51438284004, 51285373153, 51131856243, 50977731750, 50822998098, 50667653659, 50511696750, 50355125764,
  50197938904, 50040134313, 49881710074, 49722664409, 49562995378, 49402700668, 49241778218, 49080225824, 48918041076, 48755221730,
  48591765201, 48427669128, 48262930726, 48097547350, 47931516203, 47764834380, 47597498900, 47429506656, 47260854410, 47091538832,
  46921556471, 46750903752, 46579576983, 46407572301, 46234885844, 46061513445, 45887450775, 45712693332, 45537236430, 45361075186,
  45184204510, 45006619087, 44828313364, 44649281531, 44469517566, 44289015060, 44107767277, 43925767125, 43743007121, 43559479349,
  43375175418, 43190086405, 43004202816, 42817514439, 42630010289, 42441678488, 42252506106, 42062478972, 41871581389, 41679795778,
  41487102148, 41293476440, 41099462931, 40905059881, 40710327129, 40515291921, 40319859836, 40124029071, 39927793537, 39731155659,
  39534113578, 39336665414, 39138809266, 38940538827, 38741856548, 38542760468, 38343248606, 38143318960, 37942964984, 37742180049,
  37540971197, 37339345555, 37137282512, 36934775209, 36731840193, 36528470573, 36324668888, 36120456827, 35915798615, 35710687108,
  35505124798, 35299119112, 35092657845, 34885738567, 34678358810, 34470516096, 34262207905, 34053436792, 33844200207, 33634490397,
  33424304706, 33213645722, 33002510757, 32790907730, 32578823260, 32366238359, 32153160967, 31939588199, 31725610749, 31511054313,
  31295999174, 31080442317, 30864380687, 30647811185, 30430730670, 30213135957, 29995023817, 29776385071, 29557222304, 29337532144,
  29117311170, 28896555912, 28675262846, 28453422206, 28231036562, 28008102228, 27784615475, 27560572490, 27335962948, 27110789404,
  26885047889, 26658734344, 26431844656, 26204374645, 25976320063, 25747676590, 25518432907, 25288591482, 25058147772, 24827097153,
  24595434920, 24363156286, 24130344152, 23897066891, 23663143159, 23428582562, 23193364815, 22957484413, 22720951136, 22483743890,
  22245856874, 22007379200, 21768209667, 21528342088, 21287770180, 21046487498, 20804487479, 20561763438, 20318325664, 20074149987,
  19829229277, 19583556209, 19337141328, 19089958946, 18842001263, 18593278978, 18343765143, 18093508940, 17842463500, 17590600556,
  17337911092, 17084385818, 16830015225, 16574810411, 16318740452, 16061795053, 15803963659, 15545235376, 15285621500, 15025088001,
  14763623007, 14501214312, 14237883641, 13973601826, 13708303464, 13442029084, 13174752193, 12906435654, 12637105304, 12366700959,
  12095258018, 11822702059, 11549054256, 11274285788, 10998375802, 10721308356, 10443059142, 10163602646, 9882919934, 9600987330,
  9317780291, 9033275046, 8747439236, 8460268770, 8171708262, 7881725821, 7590287823, 7297358462, 7002899466, 6706870969,
  6409229324, 6109929003, 5808920555, 5506162407, 5201582555, 4895119043, 4586704663, 4276265689, 3963721195, 3648982480,
  3331950657, 3012519776, 2690558264, 2365924559, 2038455792, 1707961353, 1374217290, 1036949793, 695823502, 350410789,
  0]

private def c170_out : List Nat :=
[0, 289876903, 579153565, 867829957, 1155906053, 1443381824, 1730257243, 2016532282, 2302206914, 2587281111,
  2871754846, 3155628092, 3438900822, 3721573008, 4003644623, 4285115640, 4565986032, 4846255773, 5125924835, 5404993192,
  5683460817, 5961327684, 6238593766, 6515259037, 6791323470, 7066787039, 7341649718, 7615911481, 7889572302, 8162632154,
  8435091012, 8706948850, 8978205643, 9248861365, 9518915990, 9788369493, 10057221849, 10325473032, 10593123017, 10860171780,
  11126619295, 11392465537, 11657710481, 11922354103, 12186396379, 12449837283, 12712676792, 12974914881, 13236551525, 13497586701,
  13758020385, 14017852553, 14277083181, 14535712245, 14793739722, 15051165588, 15307989820, 15564212395, 15819833290, 16074852481,
  16329269946, 16583085661, 16836299604, 17088911753, 17340922085, 17592330577, 17843137207, 18093341953, 18342944794, 18591945707,
  18840344670, 19088141662, 19335336661, 19581929645, 19827920593, 20073309484, 20318096297, 20562281011, 20805863605, 21048844058,
  21291222349, 21532998458, 21774172365, 22014744049, 22254713490, 22494080667, 22732845561, 22971008152, 23208568420, 23445526346,
  23681881910, 23917635092, 24152785873, 24387334234, 24621280156, 24854623619, 25087364605, 25319503095, 25551039070, 25781972512,
  26012303402, 26242031721, 26471157451, 26699680574, 26927601072, 27154918926, 27381634119, 27607746632, 27833256447, 28058163547,
  28282467914, 28506169530, 28729268378, 28951764439, 29173657697, 29394948133, 29615635731, 29835720473, 30055202341, 30274081318,
  30492357386, 30710030529, 30927100728, 31143567967, 31359432228, 31574693494, 31789351747, 32003406971, 32216859148, 32429708260,
  32641954291, 32853597223, 33064637039, 33275073722, 33484907254, 33694137618, 33902764797, 34110788774, 34318209532, 34525027053,
  34731241321, 34936852318, 35141860027, 35346264431, 35550065513, 35753263257, 35955857645, 36157848660, 36359236285, 36560020503,
  36760201298, 36959778653, 37158752551, 37357122975, 37554889909, 37752053336, 37948613240, 38144569604, 38339922413, 38534671649,
  38728817297, 38922359341, 39115297764, 39307632551, 39499363686, 39690491153, 39881014937, 40070935022, 40260251393, 40448964034,
  40637072931, 40824578068, 41011479430, 41197777003, 41383470772, 41568560723, 41753046842, 41936929114, 42120207525, 42302882061,
  42484952709, 42666419455, 42847282286, 43027541189, 43207196150, 43386247157, 43564694197, 43742537258, 43919776327, 44096411393,
  44272442443, 44447869466, 44622692450, 44796911384, 44970526257, 45143537058, 45315943777, 45487746403, 45658944925, 45829539334,
  45999529620, 46168915773, 46337697784, 46505875644, 46673449344, 46840418876, 47006784231, 47172545401, 47337702377, 47502255153,
  47666203720, 47829548072, 47992288201, 48154424101, 48315955765, 48476883186, 48637206359, 48796925278, 48956039937, 49114550331,
  49272456454, 49429758302, 49586455870, 49742549153, 49898038147, 50052922849, 50207203254, 50360879359, 50513951160, 50666418654,
  50818281838, 50969540709, 51120195265, 51270245503, 51419691420, 51568533015, 51716770286, 51864403231, 52011431848, 52157856136,
  52303676094, 52448891721, 52593503015, 52737509975, 52880912601, 53023710892, 53165904847, 53307494466, 53448479748, 53588860693,
  53728637300, 53867809569, 54006377500, 54144341092, 54281700345, 54418455259, 54554605833, 54690152067, 54825093961, 54959431514,
  55093164725, 55226293594, 55358818120, 55490738301, 55622054137, 55752765626, 55882872766, 56012375556, 56141273994, 56269568077,
  56397257803, 56524343169, 56650824171, 56776700806, 56901973069, 57026640956, 57150704462, 57274163582, 57397018309, 57519268637,
  57640914559, 57761956066, 57882393150, 58002225802, 58121454011, 58240077766, 58358097056, 58475511868, 58592322190, 58708528008,
  58824129309, 58939126078, 59053518301, 59167305963, 59280489050, 59393067545, 59505041434, 59616410701, 59727175330, 59837335306,
  59946890614, 60055841237, 60164187160, 60271928368, 60379064846, 60485596579, 60591523552, 60696845750, 60801563159, 60905675766,
  61009183556, 61112086517, 61214384636, 61316077900, 61417166298, 61517649818, 61617528450, 61716802183, 61815471007, 61913534913,
  62010993892, 62107847936, 62204097038, 62299741191, 62394780389, 62489214627, 62583043899, 62676268202, 62768887532, 62860901887,
  62952311265, 63043115665, 63133315086, 63222909529, 63311898994, 63400283484, 63488063002, 63575237550, 63661807134, 63747771758,
  63833131428, 63917886151, 64002035934, 64085580786, 64168520715, 64250855732, 64332585847, 64413711071, 64494231417, 64574146898,
  64653457527, 64732163320, 64810264291, 64887760457, 64964651834, 65040938440, 65116620293, 65191697412, 65266169817, 65340037529,
  65413300568, 65485958956, 65558012716, 65629461870, 65700306443, 65770546458, 65840181941, 65909212917, 65977639412, 66045461453,
  66112679068, 66179292284, 66245301129, 66310705632, 66375505822, 66439701729, 66503293383, 66566280815, 66628664055, 66690443134,
  66751618084, 66812188936, 66872155722, 66931518474, 66990277224, 67048432005, 67105982849, 67162929788, 67219272854, 67275012080,
  67330147498, 67384679139, 67438607036, 67491931221, 67544651725, 67596768579, 67648281814, 67699191460, 67749497547, 67799200105,
  67848299162, 67896794747, 67944686887, 67991975610, 68038660941, 68084742905, 68130221527, 68175096830, 68219368837, 68263037569,
  68306103046, 68348565287, 68390424309, 68431680129, 68472332761, 68512382218, 68551828513, 68590671654, 68628911651, 68666548509,
  68703582233, 68740012824, 68775840283, 68811064608, 68845685795, 68879703836, 68913118722, 68945930441, 68978138978, 69009744314,
  69040746429, 69071145299, 69100940897, 69130133192, 69158722149, 69186707730, 69214089893, 69240868591, 69267043774, 69292615387,
  69317583370, 69341947659, 69365708184, 69388864870, 69411417636, 69433366395, 69454711054, 69475451514, 69495587668, 69515119403,
  69534046596, 69552369118, 69570086831, 69587199585, 69603707242, 69619609671, 69634906753, 69649598382, 69663684458, 69677164891,
  69690039599, 69702308507, 69713971549, 69725028666, 69735479807, 69745324928, 69754563992, 69763196969, 69771223837, 69778644579,
  69785459186, 69791667654, 69797269987, 69802266194, 69806656290, 69810440296, 69813618239, 69816190150, 69818156068, 69819516037,
  69820270105, 69820418327, 69819960762, 69818897473, 69817228528, 69814953999, 69812073963, 69808588500, 69804497695, 69799801636,
  69794500415, 69788594128, 69782082873, 69774966754, 69767245876, 69758920347, 69749990281, 69740455791, 69730316995, 69719574011,
  69708226965, 69696275981, 69683721185, 69670562706, 69656800674, 69642435221, 69627466481, 69611894590, 69595719684, 69578941901,
  69561561380, 69543578260, 69524992683, 69505804789, 69486014721, 69465622621, 69444628631, 69423032894, 69400835553, 69378036750,
  69354636627, 69330635327, 69306032990, 69280829757, 69255025768, 69228621161, 69201616075, 69174010646, 69145805009, 69116999297,
  69087593643, 69057588176, 69026983024, 68995778314, 68963974172, 68931570729, 68898568111, 68864966442, 68830765843, 68795966430,
  68760568318, 68724571616, 68687976430, 68650782865, 68612991021, 68574600993, 68535612873, 68496026746, 68455842693, 68415060789,
  68373681105, 68331703706, 68289128651, 68245955993, 68202185779, 68157818050, 68112852840, 68067290177, 68021130083, 67974372573,
  67927017656, 67879065333, 67830515598, 67781368435, 67731623822, 67681281727, 67630342110, 67578804922, 67526670105, 67473937589,
  67420607298, 67366679144, 67312153028, 67257028842, 67201306466, 67144985771, 67088066614, 67030548841, 66972432286, 66913716769,
  66854402098, 66794488068, 66733974459, 66672861038, 66611147556, 66548833749, 66485919339, 66422404031, 66358287513, 66293569456,
  66228249514, 66162327321, 66095802493, 66028674627, 65960943299, 65892608064, 65823668456, 65754123986, 65683974140, 65613218382,
  65541856148, 65469886848, 65397309864, 65324124550, 65250330228, 65175926189, 65100911691, 65025285956, 64949048168, 64872197474,
  64794732977, 64716653737, 64637958767, 64558647029, 64478717432, 64398168826, 64316999998, 64235209667, 64152796474, 64069758977,
  63986095639, 63901804814, 63816884725, 63731336791, 63645162415, 63558363342, 63470941467, 63382898119, 63294234609, 63204952204,
  63115052178, 63024535786, 62933404266, 62841658835, 62749300668, 62656330947, 62562750835, 62468561477, 62373763998, 62278359480,
  62182348959, 62085733506, 61988514228, 61890692103, 61792268065, 61693243138, 61593618300, 61493394539, 61392572964, 61291154466,
  61189139891, 61086530093, 60983325966, 60879528326, 60775137969, 60670155674, 60564582199, 60458418284, 60351664679, 60244322115,
  60136391272, 60027872811, 59918767405, 59809075707, 59698798412, 59587936133, 59476489367, 59364458656, 59251844520, 59138648011,
  59024869149, 58910508426, 58795566313, 58680043261, 58563939699, 58447256037, 58329992662, 58212149941, 58093728184, 57974727714,
  57855148833, 57734991822, 57614256938, 57492944417, 57371054435, 57248587184, 57125542832, 57001921524, 56877723382, 56752948466,
  56627596851, 56501668589, 56375163707, 56248082208, 56120424070, 55992189246, 55863377665, 55733989188, 55604023693, 55473481031,
  55342361028, 55210663481, 55078388163, 54945535333, 54812105653, 54678098713, 54543514163, 54408351534, 54272610329, 54136290111,
  53999390322, 53861910372, 53723850199, 53585209147, 53445986526, 53306181615, 53165793657, 53024821863, 52883265408, 52741123533,
  52598395340, 52455079897, 52311176231, 52166683440, 52021600474, 51875926244, 51729659731, 51582799762, 51435345462, 51287295684,
  51138649122, 50989404424, 50839560193, 50689114982, 50538067420, 50386415961, 50234159007, 50081294909, 49927821962, 49773738538,
  49619042819, 49463732927, 49307806923, 49151263009, 48994099224, 48836313235, 48677902961, 48518866176, 48359200451, 48198903521,
  48037972782, 47876405853, 47714199929, 47551352346, 47387860287, 47223720827, 47058930967, 46893487580, 46727387410, 46560627106,
  46393203200, 46225112098, 46056350089, 45886913292, 45716797826, 45545999506, 45374513984, 45202336741, 45029463073, 44855888079,
  44681606652, 44506613458, 44330902927, 44154469231, 43977306332, 43799407803, 43620766891, 43441376487, 43261229091, 43080316770,
  42898631117, 42716163191, 42532903482, 42348841762, 42163967030, 41978267391, 41791729899, 41604340368, 41416083083, 41226940451,
  41036892464, 40845915048, 40654549831, 40462795073, 40270710613, 40078323697, 39885539904, 39692357431, 39498770189, 39304780603,
  39110386814, 38915586942, 38720379086, 38524756939, 38328722952, 38132275164, 37935411594, 37738130240, 37540424556, 37342287913,
  37143727354, 36944750004, 36745335253, 36545476242, 36345189519, 36144468191, 35943314798, 35741751030, 35539741111, 35337277897,
  35134363879, 34931006486, 34727193512, 34522922527, 34318191062, 34112996640, 33907336741, 33701213920, 33494625628, 33287564111,
  33080026713, 32872016022, 32663529349, 32454574614, 32245138436, 32035201827, 31824772727, 31613848252, 31402519094, 31190610950,
  30978204103, 30765295539, 30551882201, 30337960992, 30123528770, 29908582350, 29693118502, 29477128049, 29260613574, 29043571706,
  28825999024, 28607892058, 28389247284, 28170054937, 27950317585, 27730031543, 27509193082, 27287798390, 27065837140, 26843311888,
  26620218665, 26396553412, 26172312016, 25947490297, 25722084008, 25496088827, 25269493436, 25042300303, 24814504885, 24586102558,
  24357088617, 24127458276, 23897294435, 23666665466, 23435390026, 23203477721, 22970908267, 22737676157, 22503791172, 22269232218,
  22033993495, 21798164113, 21561642872, 21324423586, 21086499970, 20847865581, 20608513854, 20368438105, 20127648623, 19886121238,
  19643848820, 19400824044, 19157057456, 18912523366, 18667213975, 18421139982, 18174274439, 17926666528, 17678269380, 17429054728,
  17179013556, 16928136574, 16676414273, 16423857751, 16170436084, 15916138977, 15660955875, 15404875884, 15147910300, 14890025093,
  14631208391, 14371447989, 14110765611, 13849132088, 13586482019, 13322855932, 13058227333, 12792559087, 12525877029, 12258120976,
  11989326327, 11719418660, 11448419149, 11176298973, 10903037279, 10628618125, 10353017203, 10076209000, 9798174580, 9518890268,
  9238331521, 8956474568, 8673287050, 8388764877, 8102852661, 7815518512, 7526728806, 7236447737, 6944637033, 6651256829,
  6356263477, 6059611449, 5761251293, 5461141437, 5159209878, 4855394658, 4549628570, 4241837888, 3931941686, 3619851263,
  3305467733, 2988685144, 2669371924, 2347386512, 2022566037, 1694719891, 1363624120, 1029004915, 690526917, 347762497,
  0]

private def c171_out : List Nat :=
[0, 287188556, 573781245, 859778054, 1145178970, 1429983979, 1714193068, 1997806224, 2280823434, 2563244684,
  2845069962, 3126299254, 3406932547, 3686969829, 3966411086, 4245256305, 4523505473, 4801158577, 5078215605, 5354676543,
  5630541379, 5905810100, 6180482693, 6454559146, 6728039445, 7000923578, 7273211533, 7544903297, 7815998857, 8086498201,
  8356401317, 8625708192, 8894418814, 9162533171, 9430051250, 9696973039, 9963298526, 10229027699, 10494160545, 10758697053,
  11022637211, 11285981007, 11548728429, 11810879465, 12072434104, 12333392333, 12593754141, 12853519517, 13112688449, 13371260926,
  13629236936, 13886616468, 14143399510, 14399586052, 14655176082, 14910169589, 15164566562, 15418366990, 15671570862, 15924178167,
  16176188894, 16427603033, 16678420573, 16928641504, 17178265815, 17427293495, 17675724534, 17923558922, 18170796649, 18417437704,
  18663482077, 18908929758, 19153780737, 19398035004, 19641692550, 19884753364, 20127217437, 20369084759, 20610355320, 20851029111,
  21091106123, 21330586346, 21569469770, 21807756386, 22045446186, 22282539159, 22519035297, 22754934591, 22990237032, 23224942610,
  23459051317, 23692563144, 23925478082, 24157796123, 24389517257, 24620641476, 24851168771, 25081099134, 25310432556, 25539169029,
  25767308544, 25994851093, 26221796667, 26448145258, 26673896857, 26899051456, 27123609047, 27347569621, 27570933170, 27793699685,
  28015869158, 28237441581, 28458416945, 28678795242, 28898576463, 29117760600, 29336347645, 29554337588, 29771730422, 29988526137,
  30204724725, 30420326178, 30635330486, 30849737641, 31063547634, 31276760456, 31489376098, 31701394551, 31912815807, 32123639856,
  32333866689, 32543496297, 32752528671, 32960963802, 33168801681, 33376042299, 33582685646, 33788731713, 33994180491, 34199031970,
  34403286141, 34606942995, 34810002522, 35012464713, 35214329559, 35415597050, 35616267177, 35816339930, 36015815300, 36214693278,
  36412973854, 36610657019, 36807742764, 37004231079, 37200121955, 37395415383, 37590111354, 37784209858, 37977710887, 38170614431,
  38362920481, 38554629028, 38745740064, 38936253579, 39126169565, 39315488013, 39504208914, 39692332260, 39879858042, 40066786252,
  40253116881, 40438849921, 40623985365, 40808523204, 40992463430, 41175806035, 41358551012, 41540698353, 41722248051, 41903200098,
  42083554487, 42263311211, 42442470263, 42621031636, 42798995323, 42976361318, 43153129615, 43329300207, 43504873089, 43679848254,
  43854225696, 44028005410, 44201187391, 44373771633, 44545758131, 44717146880, 44887937875, 45058131111, 45227726584, 45396724290,
  45565124225, 45732926385, 45900130766, 46066737364, 46232746176, 46398157199, 46562970430, 46727185866, 46890803504, 47053823342,
  47216245377, 47378069608, 47539296032, 47699924648, 47859955454, 48019388449, 48178223631, 48336461000, 48494100555, 48651142294,
  48807586218, 48963432326, 49118680618, 49273331093, 49427383752, 49580838595, 49733695623, 49885954836, 50037616234, 50188679819,
  50339145591, 50489013552, 50638283703, 50786956045, 50935030579, 51082507307, 51229386230, 51375667351, 51521350671, 51666436191,
  51810923914, 51954813841, 52098105975, 52240800317, 52382896870, 52524395635, 52665296615, 52805599811, 52945305226, 53084412861,
  53222922718, 53360834800, 53498149108, 53634865643, 53770984407, 53906505402, 54041428629, 54175754089, 54309481783, 54442611711,
  54575143875, 54707078274, 54838414909, 54969153779, 55099294884, 55228838224, 55357783797, 55486131601, 55613881635, 55741033896,
  55867588382, 55993545089, 56118904013, 56243665150, 56367828496, 56491394044, 56614361789, 56736731724, 56858503841, 56979678131,
  57100254586, 57220233195, 57339613948, 57458396833, 57576581838, 57694168951, 57811158159, 57927549448, 58043342804, 58158538214,
  58273135662, 58387135134, 58500536616, 58613340092, 58725545546, 58837152964, 58948162330, 59058573629, 59168386846, 59277601965,
  59386218972, 59494237851, 59601658588, 59708481168, 59814705577, 59920331800, 60025359824, 60129789636, 60233621222, 60336854569,
  60439489666, 60541526500, 60642965060, 60743805335, 60844047314, 60943690988, 61042736347, 61141183382, 61239032085, 61336282448,
  61432934463, 61528988125, 61624443427, 61719300364, 61813558932, 61907219127, 62000280945, 62092744384, 62184609442, 62275876117,
  62366544410, 62456614320, 62546085849, 62634958998, 62723233770, 62810910167, 62897988194, 62984467856, 63070349157, 63155632104,
  63240316704, 63324402965, 63407890895, 63490780503, 63573071798, 63654764792, 63735859495, 63816355920, 63896254080, 63975553988,
  64054255658, 64132359104, 64209864343, 64286771390, 64363080263, 64438790979, 64513903556, 64588418012, 64662334367, 64735652641,
  64808372855, 64880495030, 64952019187, 65022945349, 65093273538, 65163003778, 65232136092, 65300670505, 65368607042, 65435945728,
  65502686588, 65568829649, 65634374937, 65699322479, 65763672302, 65827424433, 65890578900, 65953135731, 66015094954, 66076456597,
  66137220688, 66197387256, 66256956330, 66315927938, 66374302108, 66432078869, 66489258249, 66545840276, 66601824979, 66657212385,
  66712002522, 66766195417, 66819791097, 66872789588, 66925190916, 66976995107, 67028202187, 67078812179, 67128825107, 67178240995,
  67227059864, 67275281737, 67322906633, 67369934573, 67416365575, 67462199657, 67507436835, 67552077125, 67596120540, 67639567094,
  67682416797, 67724669660, 67766325691, 67807384896, 67847847280, 67887712847, 67926981598, 67965653532, 68003728646, 68041206935,
  68078088392, 68114373008, 68150060770, 68185151664, 68219645673, 68253542777, 68286842952, 68319546173, 68351652410, 68383161631,
  68414073801, 68444388879, 68474106822, 68503227583, 68531751111, 68559677351, 68587006242, 68613737719, 68639871713, 68665408150,
  68690346949, 68714688025, 68738431287, 68761576637, 68784123970, 68806073176, 68827424136, 68848176724, 68868330807, 68887886241,
  68906842873, 68925200560, 68942959167, 68960118569, 68976678650, 68992639307, 69008000444, 69022761973, 69036923815, 69050485897,
  69063448155, 69075810531, 69087572975, 69098735444, 69109297902, 69119260320, 69128622674, 69137384949, 69145547134, 69153109226,
  69160071226, 69166433142, 69172194988, 69177356783, 69181918551, 69185880322, 69189242131, 69192004020, 69194166034, 69195728224,
  69196690646, 69197053359, 69196816427, 69195979918, 69194543904, 69192508461, 69189873668, 69186639609, 69182806371, 69178374044,
  69173342722, 69167712501, 69161483481, 69154655765, 69147229458, 69139204669, 69130581507, 69121360086, 69111540523, 69101122935,
  69090107441, 69078494162, 69066283221, 69053474743, 69040068854, 69026065680, 69011465351, 68996267996, 68980473745, 68964082730,
  68947095083, 68929510936, 68911330423, 68892553676, 68873180829, 68853212016, 68832647370, 68811487024, 68789731111, 68767379764,
  68744433113, 68720891290, 68696754424, 68672022645, 68646696080, 68620774856, 68594259098, 68567148929, 68539444470, 68511145842,
  68482253162, 68452766545, 68422686108, 68392011971, 68360744249, 68328883056, 68296428502, 68263380693, 68229739732, 68195505717,
  68160678744, 68125258906, 68089246293, 68052640989, 68015443075, 67977652625, 67939269709, 67900294391, 67860726731, 67820566783,
  67779814594, 67738470207, 67696533658, 67654004978, 67610884189, 67567171309, 67522866347, 67477969309, 67432480193, 67386398989,
  67339725680, 67292460240, 67244602635, 67196152823, 67147110754, 67097476367, 67047249594, 66996430356, 66945018565, 66893014123,
  66840416921, 66787226840, 66733443751, 66679067515, 66624097978, 66568534977, 66512378336, 66455627865, 66398283363, 66340344614,
  66281811391, 66222683450, 66162960534, 66102642370, 66041728670, 65980219131, 65918113433, 65855411238, 65792112191, 65728215919,
  65663722030, 65598630112, 65532939734, 65466650445, 65399761770, 65332273214, 65264184256, 65195494353, 65126202935, 65056309407,
  64985813144, 64914713495, 64843009776, 64770701274, 64697787242, 64624266898, 64550139423, 64475403959, 64400059606, 64324105422,
  64247540418, 64170363555, 64092573740, 64014169823, 63935150591, 63855514763, 63775260983, 63694387812, 63612893716, 63530777053,
  63448036052, 63364672107, 63280686592, 63196080864, 63110856623, 63025015716, 62938559429, 62851489029, 62763805741, 62675510795,
  62586605405, 62497090766, 62406968055, 62316238405, 62224902957, 62132962834, 62040419140, 61947272962, 61853525342, 61759177277,
  61664229799, 61568683976, 61472540749, 61375801014, 61278465758, 61180535922, 61082012456, 60982896432, 60883188706, 60782890088,
  60682001396, 60580523489, 60478457148, 60375803136, 60272562197, 60168735056, 60064322418, 59959325001, 59853743502, 59747578569,
  59640830832, 59533500931, 59425589486, 59317097162, 59208024540, 59098372087, 58988140314, 58877329711, 58765941297, 58653975065,
  58541431478, 58428310978, 58314613987, 58200340907, 58085492118, 57970067979, 57854068830, 57737494953, 57620346645, 57502624181,
  57384327814, 57265457777, 57146014278, 57025997470, 56905407517, 56784244563, 56662508728, 56540200110, 56417318745, 56293864684,
  56169837955, 56045238561, 55920066482, 55794321674, 55668004067, 55541113567, 55413650014, 55285613264, 55157003147, 55027819467,
  54898062001, 54767730500, 54636825201, 54505346739, 54373294686, 54240668672, 54107468210, 53973692785, 53839341940, 53704415100,
  53568911658, 53432831531, 53296174046, 53158938497, 53021124146, 52882730221, 52743755916, 52604200392, 52464062873, 52323342448,
  52182038168, 52040149048, 51897674171, 51754612473, 51610962852, 51466724275, 51321895557, 51176475808, 51030463869, 50883858422,
  50736658105, 50588861508, 50440467176, 50291473725, 50141879599, 49991683192, 49840882845, 49689476844, 49537463553, 49384841144,
  49231607733, 49077761374, 48923300260, 48768222423, 48612525526, 48456207481, 48299266058, 48141698822, 47983503505, 47824677499,
  47665218418, 47505123456, 47344389946, 47183015069, 47020995900, 46858329438, 46695012557, 46531042001, 46366414422, 46201126352,
  46035174202, 45868554263, 45701262659, 45533295513, 45364648646, 45195317719, 45025298219, 44854585452, 44683174527, 44511060348,
  44338237594, 44164700709, 43990443880, 43815461086, 43639745918, 43463291644, 43286091177, 43108137042, 42929421333, 42749935671,
  42569671150, 42388618294, 42206766915, 42024106056, 41840623871, 41656307469, 41471142725, 41285113995, 41098203766, 40910392126,
  40721655117, 40532532039, 40343021160, 40153120740, 39962890618, 39772358040, 39581428584, 39390100448, 39198367544, 39006232296,
  38813692845, 38620747310, 38427393792, 38233625982, 38039446332, 37844852882, 37649843649, 37454416632, 37258565286, 37062282980,
  36865576758, 36668453746, 36470893332, 36272888659, 36074456273, 35875589283, 35676290227, 35476580796, 35276425214, 35075816337,
  34874756657, 34673253601, 34471294964, 34268878316, 34066001189, 33862661105, 33658855544, 33454587060, 33249853105, 33044645925,
  32838962864, 32632806510, 32426174174, 32219073777, 32011491936, 31803409665, 31594834902, 31385764764, 31176289943, 30966236136,
  30755683627, 30544629400, 30333070400, 30121003528, 29908425643, 29695333560, 29481724050, 29267587934, 29052927797, 28837740266,
  28622021922, 28405769293, 28188978856, 27971640846, 27753757831, 27535326126, 27316342002, 27096801647, 26876694734, 26656023819,
  26434784934, 26212974018, 25990586959, 25767619577, 25544067625, 25319926782, 25095185728, 24869846933, 24643905853, 24417357864,
  24190198261, 23962422257, 23734112753, 23505338122, 23275917019, 23045859052, 22815143935, 22583766162, 22351735514, 22119030897,
  21885646511, 21651671466, 21417004563, 21181639614, 20945570336, 20708790284, 20471292895, 20233071483, 19994136339, 19754463291,
  19514045210, 19272874771, 19030962520, 18788282768, 18544827715, 18300608059, 18055596853, 17809843280, 17563300469, 17315940155,
  17067753320, 16818730675, 16568862712, 16318160528, 16066593198, 15814150429, 15560821665, 15306596011, 15051484764, 14795453894,
  14538491529, 14280585464, 14021757423, 13761978237, 13501182505, 13239410755, 12976636494, 12712822585, 12447994865, 12182093149,
  11915152837, 11647099508, 11377954334, 11107688496, 10836281139, 10563716322, 10289969737, 10015015871, 9738835788, 9461405813,
  9182701403, 8902698788, 8621365607, 8338697771, 8054639892, 7769160080, 7482224711, 7193797980, 6903841613, 6612315746,
  6319176731, 6024379040, 5727873221, 5429617703, 5129540481, 4827579598, 4523667848, 4217731503, 3909689639, 3599453554,
  3286924361, 2971996109, 2654537227, 2334406152, 2011440014, 1685448205, 1356206771, 1023441904, 686818243, 345908160,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 960 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 830 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117832599 118746030 1000000 tailC_130_1024 830 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 756444327097 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    756444327097 * 913431 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 960, (runPrimalTours 960 130 1024 300 (gsInitList180 960)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 960) (b := 130) (epsP := 1024) (s_sub_b := 830) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117832599) (bp := 118746030) (p := 913431) (q := 1000000)
    (D := 1000000000) (A := 756444327097) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 960 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 790) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 960 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 790) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 960 170 44000 20 u130 = c170_out := by
  have ha0 : runPrimalTours 960 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 960 170 44000 20 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 960 170 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 960 170 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 960 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 960 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 789) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 960 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 960 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 285819979 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 960 W14_D_FIN W14_EPS_172 (runCone 960 w14OuterCone c171_out) = 285819979 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 285819979 D24 (50045319 * 50045319) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 960 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 960 960 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 960 960 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 960, (gsSchedUQ24_180 960 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 960 w14OuterStages = (runPrimalTours 960 171 W14_EPS_172 7 (runPrimalTours 960 170 W14_EPS_172 20 (runPrimalTours 960 130 W14_EPS_PRE 300 (gsInitList180 960)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 960 w14OuterStages = (runPrimalTours 960 171 44000 7 (runPrimalTours 960 170 44000 20 (runPrimalTours 960 130 1024 300 (gsInitList180 960)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 960, (runPrimalTours 960 170 44000 20 (runPrimalTours 960 130 1024 300 (gsInitList180 960))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 960 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 960) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 960) (le_refl 960)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 960) (le_refl 960)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 285819979 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 960 W14_D_FIN W14_EPS_172
            (runCone 960 w14OuterCone (gsSchedUQ24_180 960 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 960 W14_D_FIN W14_EPS_172 (runCone 960 w14OuterCone c171_out) := hmono_n
      _ = 285819979 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((285819979 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((50045319 * 50045319 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
