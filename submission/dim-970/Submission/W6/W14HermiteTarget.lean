import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 970` Hermite Multiplier (`gamma = 54774973 / 10000 = 5477.497300`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x17 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `288850092` (`gamma_exact = 5477.497218 <= 5477.497300`).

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
def W14_GAMMA_NUM : Nat := 54774973
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 17 W14_EPS_172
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
[0, 2447585472, 4890119168, 7327601088, 9760031232, 12187409600, 14609736192, 17027011008, 19439234048, 21846405312,
  24248524800, 26645592512, 29037608448, 31424572608, 33806484992, 36183345600, 38555154432, 40921911488, 43283616768, 45640270272,
  47991872000, 50338421952, 52679920128, 55016366528, 57347761152, 59674104000, 61995395072, 64311634368, 66622821888, 68928957632,
  71230041600, 73526073792, 75817054208, 78102982848, 80383859712, 82659684800, 84930458112, 87196179648, 89456849408, 91712467392,
  93963033600, 96208548032, 98449010688, 100684421568, 102914780672, 105140088000, 107360343552, 109575547328, 111785699328, 113990799552,
  116190848000, 118385844672, 120575789568, 122760682688, 124940524032, 127115313600, 129285051392, 131449737408, 133609371648, 135763954112,
  137913484800, 140057963712, 142197390848, 144331766208, 146461089792, 148585361600, 150704581632, 152818749888, 154927866368, 157031931072,
  159130944000, 161224905152, 163313814528, 165397672128, 167476477952, 169550232000, 171618934272, 173682584768, 175741183488, 177794730432,
  179843225600, 181886668992, 183925060608, 185958400448, 187986688512, 190009924800, 192028109312, 194041242048, 196049323008, 198052352192,
  200050329600, 202043255232, 204031129088, 206013951168, 207991721472, 209964440000, 211932106752, 213894721728, 215852284928, 217804796352,
  219752256000, 221694663872, 223632019968, 225564324288, 227491576832, 229413777600, 231330926592, 233243023808, 235150069248, 237052062912,
  238949004800, 240840894912, 242727733248, 244609519808, 246486254592, 248357937600, 250224568832, 252086148288, 253942675968, 255794151872,
  257640576000, 259481948352, 261318268928, 263149537728, 264975754752, 266796920000, 268613033472, 270424095168, 272230105088, 274031063232,
  275826969600, 277617824192, 279403627008, 281184378048, 282960077312, 284730724800, 286496320512, 288256864448, 290012356608, 291762796992,
  293508185600, 295248522432, 296983807488, 298714040768, 300439222272, 302159352000, 303874429952, 305584456128, 307289430528, 308989353152,
  310684224000, 312374043072, 314058810368, 315738525888, 317413189632, 319082801600, 320747361792, 322406870208, 324061326848, 325710731712,
  327355084800, 328994386112, 330628635648, 332257833408, 333881979392, 335501073600, 337115116032, 338724106688, 340328045568, 341926932672,
  343520768000, 345109551552, 346693283328, 348271963328, 349845591552, 351414168000, 352977692672, 354536165568, 356089586688, 357637956032,
  359181273600, 360719539392, 362252753408, 363780915648, 365304026112, 366822084800, 368335091712, 369843046848, 371345950208, 372843801792,
  374336601600, 375824349632, 377307045888, 378784690368, 380257283072, 381724824000, 383187313152, 384644750528, 386097136128, 387544469952,
  388986752000, 390423982272, 391856160768, 393283287488, 394705362432, 396122385600, 397534356992, 398941276608, 400343144448, 401739960512,
  403131724800, 404518437312, 405900098048, 407276707008, 408648264192, 410014769600, 411376223232, 412732625088, 414083975168, 415430273472,
  416771520000, 418107714752, 419438857728, 420764948928, 422085988352, 423401976000, 424712911872, 426018795968, 427319628288, 428615408832,
  429906137600, 431191814592, 432472439808, 433748013248, 435018534912, 436284004800, 437544422912, 438799789248, 440050103808, 441295366592,
  442535577600, 443770736832, 445000844288, 446225899968, 447445903872, 448660856000, 449870756352, 451075604928, 452275401728, 453470146752,
  454659840000, 455844481472, 457024071168, 458198609088, 459368095232, 460532529600, 461691912192, 462846243008, 463995522048, 465139749312,
  466278924800, 467413048512, 468542120448, 469666140608, 470785108992, 471899025600, 473007890432, 474111703488, 475210464768, 476304174272,
  477392832000, 478476437952, 479554992128, 480628494528, 481696945152, 482760344000, 483818691072, 484871986368, 485920229888, 486963421632,
  488001561600, 489034649792, 490062686208, 491085670848, 492103603712, 493116484800, 494124314112, 495127091648, 496124817408, 497117491392,
  498105113600, 499087684032, 500065202688, 501037669568, 502005084672, 502967448000, 503924759552, 504877019328, 505824227328, 506766383552,
  507703488000, 508635540672, 509562541568, 510484490688, 511401388032, 512313233600, 513220027392, 514121769408, 515018459648, 515910098112,
  516796684800, 517678219712, 518554702848, 519426134208, 520292513792, 521153841600, 522010117632, 522861341888, 523707514368, 524548635072,
  525384704000, 526215721152, 527041686528, 527862600128, 528678461952, 529489272000, 530295030272, 531095736768, 531891391488, 532681994432,
  533467545600, 534248044992, 535023492608, 535793888448, 536559232512, 537319524800, 538074765312, 538824954048, 539570091008, 540310176192,
  541045209600, 541775191232, 542500121088, 543219999168, 543934825472, 544644600000, 545349322752, 546048993728, 546743612928, 547433180352,
  548117696000, 548797159872, 549471571968, 550140932288, 550805240832, 551464497600, 552118702592, 552767855808, 553411957248, 554051006912,
  554685004800, 555313950912, 555937845248, 556556687808, 557170478592, 557779217600, 558382904832, 558981540288, 559575123968, 560163655872,
  560747136000, 561325564352, 561898940928, 562467265728, 563030538752, 563588760000, 564141929472, 564690047168, 565233113088, 565771127232,
  566304089600, 566832000192, 567354859008, 567872666048, 568385421312, 568893124800, 569395776512, 569893376448, 570385924608, 570873420992,
  571355865600, 571833258432, 572305599488, 572772888768, 573235126272, 573692312000, 574144445952, 574591528128, 575033558528, 575470537152,
  575902464000, 576329339072, 576751162368, 577167933888, 577579653632, 577986321600, 578387937792, 578784502208, 579176014848, 579562475712,
  579943884800, 580320242112, 580691547648, 581057801408, 581419003392, 581775153600, 582126252032, 582472298688, 582813293568, 583149236672,
  583480128000, 583805967552, 584126755328, 584442491328, 584753175552, 585058808000, 585359388672, 585654917568, 585945394688, 586230820032,
  586511193600, 586786515392, 587056785408, 587322003648, 587582170112, 587837284800, 588087347712, 588332358848, 588572318208, 588807225792,
  589037081600, 589261885632, 589481637888, 589696338368, 589905987072, 590110584000, 590310129152, 590504622528, 590694064128, 590878453952,
  591057792000, 591232078272, 591401312768, 591565495488, 591724626432, 591878705600, 592027732992, 592171708608, 592310632448, 592444504512,
  592573324800, 592697093312, 592815810048, 592929475008, 593038088192, 593141649600, 593240159232, 593333617088, 593422023168, 593505377472,
  593583680000, 593656930752, 593725129728, 593788276928, 593846372352, 593899416000, 593947407872, 593990347968, 594028236288, 594061072832,
  594088857600, 594111590592, 594129271808, 594141901248, 594149478912, 594152004800, 594149478912, 594141901248, 594129271808, 594111590592,
  594088857600, 594061072832, 594028236288, 593990347968, 593947407872, 593899416000, 593846372352, 593788276928, 593725129728, 593656930752,
  593583680000, 593505377472, 593422023168, 593333617088, 593240159232, 593141649600, 593038088192, 592929475008, 592815810048, 592697093312,
  592573324800, 592444504512, 592310632448, 592171708608, 592027732992, 591878705600, 591724626432, 591565495488, 591401312768, 591232078272,
  591057792000, 590878453952, 590694064128, 590504622528, 590310129152, 590110584000, 589905987072, 589696338368, 589481637888, 589261885632,
  589037081600, 588807225792, 588572318208, 588332358848, 588087347712, 587837284800, 587582170112, 587322003648, 587056785408, 586786515392,
  586511193600, 586230820032, 585945394688, 585654917568, 585359388672, 585058808000, 584753175552, 584442491328, 584126755328, 583805967552,
  583480128000, 583149236672, 582813293568, 582472298688, 582126252032, 581775153600, 581419003392, 581057801408, 580691547648, 580320242112,
  579943884800, 579562475712, 579176014848, 578784502208, 578387937792, 577986321600, 577579653632, 577167933888, 576751162368, 576329339072,
  575902464000, 575470537152, 575033558528, 574591528128, 574144445952, 573692312000, 573235126272, 572772888768, 572305599488, 571833258432,
  571355865600, 570873420992, 570385924608, 569893376448, 569395776512, 568893124800, 568385421312, 567872666048, 567354859008, 566832000192,
  566304089600, 565771127232, 565233113088, 564690047168, 564141929472, 563588760000, 563030538752, 562467265728, 561898940928, 561325564352,
  560747136000, 560163655872, 559575123968, 558981540288, 558382904832, 557779217600, 557170478592, 556556687808, 555937845248, 555313950912,
  554685004800, 554051006912, 553411957248, 552767855808, 552118702592, 551464497600, 550805240832, 550140932288, 549471571968, 548797159872,
  548117696000, 547433180352, 546743612928, 546048993728, 545349322752, 544644600000, 543934825472, 543219999168, 542500121088, 541775191232,
  541045209600, 540310176192, 539570091008, 538824954048, 538074765312, 537319524800, 536559232512, 535793888448, 535023492608, 534248044992,
  533467545600, 532681994432, 531891391488, 531095736768, 530295030272, 529489272000, 528678461952, 527862600128, 527041686528, 526215721152,
  525384704000, 524548635072, 523707514368, 522861341888, 522010117632, 521153841600, 520292513792, 519426134208, 518554702848, 517678219712,
  516796684800, 515910098112, 515018459648, 514121769408, 513220027392, 512313233600, 511401388032, 510484490688, 509562541568, 508635540672,
  507703488000, 506766383552, 505824227328, 504877019328, 503924759552, 502967448000, 502005084672, 501037669568, 500065202688, 499087684032,
  498105113600, 497117491392, 496124817408, 495127091648, 494124314112, 493116484800, 492103603712, 491085670848, 490062686208, 489034649792,
  488001561600, 486963421632, 485920229888, 484871986368, 483818691072, 482760344000, 481696945152, 480628494528, 479554992128, 478476437952,
  477392832000, 476304174272, 475210464768, 474111703488, 473007890432, 471899025600, 470785108992, 469666140608, 468542120448, 467413048512,
  466278924800, 465139749312, 463995522048, 462846243008, 461691912192, 460532529600, 459368095232, 458198609088, 457024071168, 455844481472,
  454659840000, 453470146752, 452275401728, 451075604928, 449870756352, 448660856000, 447445903872, 446225899968, 445000844288, 443770736832,
  442535577600, 441295366592, 440050103808, 438799789248, 437544422912, 436284004800, 435018534912, 433748013248, 432472439808, 431191814592,
  429906137600, 428615408832, 427319628288, 426018795968, 424712911872, 423401976000, 422085988352, 420764948928, 419438857728, 418107714752,
  416771520000, 415430273472, 414083975168, 412732625088, 411376223232, 410014769600, 408648264192, 407276707008, 405900098048, 404518437312,
  403131724800, 401739960512, 400343144448, 398941276608, 397534356992, 396122385600, 394705362432, 393283287488, 391856160768, 390423982272,
  388986752000, 387544469952, 386097136128, 384644750528, 383187313152, 381724824000, 380257283072, 378784690368, 377307045888, 375824349632,
  374336601600, 372843801792, 371345950208, 369843046848, 368335091712, 366822084800, 365304026112, 363780915648, 362252753408, 360719539392,
  359181273600, 357637956032, 356089586688, 354536165568, 352977692672, 351414168000, 349845591552, 348271963328, 346693283328, 345109551552,
  343520768000, 341926932672, 340328045568, 338724106688, 337115116032, 335501073600, 333881979392, 332257833408, 330628635648, 328994386112,
  327355084800, 325710731712, 324061326848, 322406870208, 320747361792, 319082801600, 317413189632, 315738525888, 314058810368, 312374043072,
  310684224000, 308989353152, 307289430528, 305584456128, 303874429952, 302159352000, 300439222272, 298714040768, 296983807488, 295248522432,
  293508185600, 291762796992, 290012356608, 288256864448, 286496320512, 284730724800, 282960077312, 281184378048, 279403627008, 277617824192,
  275826969600, 274031063232, 272230105088, 270424095168, 268613033472, 266796920000, 264975754752, 263149537728, 261318268928, 259481948352,
  257640576000, 255794151872, 253942675968, 252086148288, 250224568832, 248357937600, 246486254592, 244609519808, 242727733248, 240840894912,
  238949004800, 237052062912, 235150069248, 233243023808, 231330926592, 229413777600, 227491576832, 225564324288, 223632019968, 221694663872,
  219752256000, 217804796352, 215852284928, 213894721728, 211932106752, 209964440000, 207991721472, 206013951168, 204031129088, 202043255232,
  200050329600, 198052352192, 196049323008, 194041242048, 192028109312, 190009924800, 187986688512, 185958400448, 183925060608, 181886668992,
  179843225600, 177794730432, 175741183488, 173682584768, 171618934272, 169550232000, 167476477952, 165397672128, 163313814528, 161224905152,
  159130944000, 157031931072, 154927866368, 152818749888, 150704581632, 148585361600, 146461089792, 144331766208, 142197390848, 140057963712,
  137913484800, 135763954112, 133609371648, 131449737408, 129285051392, 127115313600, 124940524032, 122760682688, 120575789568, 118385844672,
  116190848000, 113990799552, 111785699328, 109575547328, 107360343552, 105140088000, 102914780672, 100684421568, 98449010688, 96208548032,
  93963033600, 91712467392, 89456849408, 87196179648, 84930458112, 82659684800, 80383859712, 78102982848, 75817054208, 73526073792,
  71230041600, 68928957632, 66622821888, 64311634368, 61995395072, 59674104000, 57347761152, 55016366528, 52679920128, 50338421952,
  47991872000, 45640270272, 43283616768, 40921911488, 38555154432, 36183345600, 33806484992, 31424572608, 29037608448, 26645592512,
  24248524800, 21846405312, 19439234048, 17027011008, 14609736192, 12187409600, 9760031232, 7327601088, 4890119168, 2447585472,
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
[0, 349188418, 697657331, 1045406739, 1392436642, 1738747040, 2084337933, 2429209321, 2773361204, 3116793582,
  3459506455, 3801499823, 4142773687, 4483328046, 4823162900, 5162278249, 5500674093, 5838350432, 6175307266, 6511544595,
  6847062419, 7181860738, 7515939552, 7849298861, 8181938665, 8513858964, 8845059758, 9175541047, 9505302831, 9834345110,
  10162667883, 10490271151, 10817154914, 11143319172, 11468763925, 11793489173, 12117494915, 12440781152, 12763347884, 13085195111,
  13406322832, 13726731048, 14046419759, 14365388965, 14683638665, 15001168860, 15317979549, 15634070733, 15949442412, 16264094585,
  16578027253, 16891240415, 17203734072, 17515508223, 17826562869, 18136898009, 18446513644, 18755409773, 19063586397, 19371043515,
  19677781128, 19983799235, 20289097837, 20593676933, 20897536524, 21200676609, 21503097189, 21804798263, 22105779832, 22406041896,
  22705584454, 23004407507, 23302511054, 23599895096, 23896559633, 24192504664, 24487730190, 24782236211, 25076022727, 25369089737,
  25661437242, 25953065242, 26243973737, 26534162727, 26823632212, 27112382192, 27400412667, 27687723637, 27974315102, 28260187063,
  28545339519, 28829772470, 29113485917, 29396479859, 29678754296, 29960309229, 30241144657, 30521260581, 30800657000, 31079333915,
  31357291326, 31634529232, 31911047634, 32186846532, 32461925926, 32736285816, 33009926201, 33282847082, 33555048459, 33826530332,
  34097292701, 34367335566, 34636658927, 34905262784, 35173147137, 35440311986, 35706757331, 35972483171, 36237489507, 36501776339,
  36765343667, 37028191491, 37290319811, 37551728626, 37812417937, 38072387744, 38331638046, 38590168844, 38847980138, 39105071927,
  39361444211, 39617096991, 39872030266, 40126244036, 40379738301, 40632513061, 40884568316, 41135904066, 41386520311, 41636417051,
  41885594285, 42134052014, 42381790237, 42628808955, 42875108167, 43120687873, 43365548073, 43609688767, 43853109955, 44095811637,
  44337793812, 44579056481, 44819599643, 45059423299, 45298527448, 45536912090, 45774577225, 46011522853, 46247748974, 46483255588,
  46718042695, 46952110295, 47185458387, 47418086972, 47649996050, 47881185620, 48111655683, 48341406238, 48570437286, 48798748826,
  49026340859, 49253213384, 49479366402, 49704799912, 49929513915, 50153508410, 50376783398, 50599338879, 50821174852, 51042291318,
  51262688277, 51482365729, 51701323675, 51919562114, 52137081047, 52353880473, 52569960393, 52785320807, 52999961715, 53213883118,
  53427085015, 53639567407, 53851330294, 54062373676, 54272697554, 54482301927, 54691186796, 54899352162, 55106798024, 55313524383,
  55519531239, 55724818592, 55929386443, 56133234792, 56336363639, 56538772984, 56740462828, 56941433170, 57141684011, 57341215352,
  57540027192, 57738119532, 57935492372, 58132145712, 58328079552, 58523293893, 58717788734, 58911564076, 59104619919, 59296956262,
  59488573106, 59679470451, 59869648297, 60059106644, 60247845492, 60435864841, 60623164691, 60809745041, 60995605892, 61180747243,
  61365169094, 61548871445, 61731854296, 61914117647, 62095661497, 62276485846, 62456590694, 62635976040, 62814641884, 62992588226,
  63169815065, 63346322401, 63522110233, 63697178561, 63871527384, 64045156702, 64218066515, 64390256822, 64561727622, 64732478915,
  64902510700, 65071822977, 65240415746, 65408289005, 65575442754, 65741876993, 65907591721, 66072586938, 66236862643, 66400418835,
  66563255514, 66725372679, 66886770330, 67047448467, 67207407088, 67366646194, 67525165784, 67682965858, 67840046415, 67996407455,
  68152048977, 68306970981, 68461173467, 68614656435, 68767419885, 68919463816, 69070788228, 69221393122, 69371278497, 69520444353,
  69668890690, 69816617509, 69963624809, 70109912591, 70255480855, 70400329601, 70544458830, 70687868542, 70830558737, 70972529416,
  71113780580, 71254312229, 71394124364, 71533216986, 71671590096, 71809243694, 71946177781, 72082392359, 72217887428, 72352662990,
  72486719045, 72620055595, 72752672641, 72884570184, 73015748226, 73146206768, 73275945811, 73404965357, 73533265407, 73660845963,
  73787707026, 73913848598, 74039270680, 74163973274, 74287956382, 74411220005, 74533764144, 74655588801, 74776693978, 74897079676,
  75016745896, 75135692640, 75253919909, 75371427704, 75488216026, 75604284877, 75719634257, 75834264167, 75948174608, 76061365580,
  76173837083, 76285589118, 76396621685, 76506934784, 76616528414, 76725402575, 76833557266, 76940992487, 77047708237, 77153704514,
  77258981317, 77363538645, 77467376497, 77570494870, 77672893763, 77774573173, 77875533099, 77975773538, 78075294487, 78174095945,
  78272177908, 78369540374, 78466183340, 78562106803, 78657310759, 78751795206, 78845560141, 78938605560, 79030931461, 79122537840,
  79213424693, 79303592018, 79393039811, 79481768069, 79569776788, 79657065965, 79743635598, 79829485683, 79914616217, 79999027197,
  80082718620, 80165690483, 80247942784, 80329475520, 80410288689, 80490382288, 80569756315, 80648410769, 80726345647, 80803560948,
  80880056671, 80955832814, 81030889376, 81105226357, 81178843756, 81251741572, 81323919806, 81395378458, 81466117528, 81536137016,
  81605436924, 81674017253, 81741878004, 81809019179, 81875440780, 81941142809, 82006125269, 82070388163, 82133931493, 82196755263,
  82258859477, 82320244139, 82380909253, 82440854823, 82500080854, 82558587352, 82616374321, 82673441767, 82729789696, 82785418114,
  82840327027, 82894516442, 82947986365, 83000736804, 83052767765, 83104079256, 83154671284, 83204543857, 83253696982, 83302130667,
  83349844920, 83396839750, 83443115164, 83488671170, 83533507777, 83577624992, 83621022823, 83663701279, 83705660367, 83746900095,
  83787420471, 83827221502, 83866303195, 83904665557, 83942308595, 83979232315, 84015436722, 84050921822, 84085687620, 84119734121,
  84153061328, 84185669244, 84217557872, 84248727213, 84279177268, 84308908037, 84337919519, 84366211713, 84393784614, 84420638219,
  84446772521, 84472187514, 84496883189, 84520859535, 84544116541, 84566654193, 84588472475, 84609571372, 84629950866, 84649610938,
  84668551569, 84686772738, 84704274425, 84721056608, 84737119265, 84752462374, 84767085913, 84780989859, 84794174190, 84806638883,
  84818383917, 84829409269, 84839714918, 84849300842, 84858167021, 84866313435, 84873740065, 84880446892, 84886433899, 84891701068,
  84896248383, 84900075830, 84903183394, 84905571062, 84907238823, 84908186666, 84908414581, 84907922560, 84906710596, 84904778683,
  84902126817, 84898754995, 84894663215, 84889851476, 84884319780, 84878068130, 84871096529, 84863404983, 84854993499, 84845862086,
  84836010754, 84825439515, 84814148382, 84802137369, 84789406493, 84775955771, 84761785223, 84746894869, 84731284731, 84714954832,
  84697905196, 84680135850, 84661646820, 84642438135, 84622509824, 84601861918, 84580494448, 84558407447, 84535600949, 84512074988,
  84487829599, 84462864819, 84437180684, 84410777232, 84383654501, 84355812529, 84327251355, 84297971019, 84267971561, 84237253020,
  84205815436, 84173658849, 84140783299, 84107188826, 84072875469, 84037843267, 84002092258, 83965622480, 83928433970, 83890526764,
  83851900898, 83812556406, 83772493320, 83731711672, 83690211493, 83647992810, 83605055650, 83561400037, 83517025994, 83471933542,
  83426122697, 83379593475, 83332345888, 83284379945, 83235695653, 83186293013, 83136172025, 83085332684, 83033774981, 82981498902,
  82928504430, 82874791542, 82820360211, 82765210403, 82709342079, 82652755195, 82595449700, 82537425535, 82478682636, 82419220931,
  82359040340, 82298140775, 82236522138, 82174184324, 82111127216, 82047350688, 81982854603, 81917638812, 81851703153, 81785047452,
  81717671520, 81649575154, 81580758132, 81511220217, 81440961188, 81369980844, 81298278999, 81225855486, 81152710151, 81078842859,
  81004253493, 80928941948, 80852908133, 80776151972, 80698673402, 80620472376, 80541548858, 80461902826, 80381534269, 80300443190,
  80218629603, 80136093532, 80052835014, 79968854095, 79884150832, 79798725292, 79712577550, 79625707691, 79538115809, 79449802006,
  79360766392, 79271009085, 79180530209, 79089329896, 78997408284, 78904765518, 78811401748, 78717317131, 78622511827, 78526986002,
  78430739826, 78333773473, 78236087122, 78137680953, 78038555157, 77938709935, 77838145491, 77736862030, 77634859757, 77532138878,
  77428699599, 77324542126, 77219666665, 77114073425, 77007762614, 76900734437, 76792989099, 76684526800, 76575347738, 76465452107,
  76354840099, 76243511902, 76131467698, 76018707665, 75905231977, 75791040802, 75676134302, 75560512633, 75444175945, 75327124384,
  75209358089, 75090877192, 74971681814, 74851772070, 74731148063, 74609809888, 74487757631, 74364991366, 74241511156, 74117317052,
  73992409094, 73866787310, 73740451714, 73613402307, 73485639077, 73357161998, 73227971028, 73098066108, 72967447165, 72836114107,
  72704066825, 72571305192, 72437829062, 72303638270, 72168732629, 72033111932, 71896775950, 71759724431, 71621957100, 71483473657,
  71344273777, 71204357107, 71063723267, 70922371850, 70780302417, 70637514500, 70494007600, 70349781182, 70204834677, 70059167479,
  69912778943, 69765668385, 69617835078, 69469278250, 69319997085, 69169990717, 69019258229, 68867798650, 68715610952, 68562694045,
  68409046776, 68254667922, 68099556188, 67943710199, 67787128495, 67629809526, 67471751640, 67312953076, 67153411953, 66993126253,
  66832093808, 66670312273, 66507779093, 66344496392, 66180466337, 66015690976, 65850172195, 65683911927, 65516912069, 65349175199,
  65180702535, 65011495904, 64841557095, 64670887860, 64499489914, 64327364934, 64154514561, 63980940397, 63806643961, 63631626782,
  63455890350, 63279436117, 63102265498, 62924379870, 62745780524, 62566468760, 62386445842, 62205712993, 62024271399, 61842122157,
  61659266375, 61475705122, 61291439428, 61106470284, 60920798639, 60734425405, 60547351452, 60359577556, 60171104507, 59981933054,
  59792063904, 59601497723, 59410235135, 59218277396, 59025626280, 58832282152, 58638245447, 58443516441, 58248095367, 58051982530,
  57855178071, 57657682085, 57459495352, 57260617868, 57061049581, 56860790392, 56659840151, 56458198661, 56255865675, 56052841026,
  55849124362, 55644715281, 55439613326, 55233818125, 55027329113, 54820145667, 54612267252, 54403693131, 54194422950, 53984455997,
  53773791349, 53562428021, 53350364963, 53137601061, 52924135295, 52709966414, 52495093099, 52279513959, 52063227530, 51846232447,
  51628527094, 51410109775, 51190978715, 50971132318, 50750568777, 50529285797, 50307281411, 50084553463, 49861099530, 49636917406,
  49412004438, 49186358267, 48959975980, 48732854849, 48504991945, 48276384203, 48047028457, 47816921381, 47586059476, 47354439127,
  47122056564, 46888907857, 46654988924, 46420295467, 46184823189, 45948567400, 45711523202, 45473685476, 45235048868, 44995607771,
  44755356316, 44514288343, 44272397390, 44029676666, 43786119113, 43541717175, 43296462878, 43050347793, 42803362992, 42555498994,
  42306745712, 42057092376, 41806527489, 41555038633, 41302612402, 41049234245, 40794888265, 40539556976, 40283220937, 40025858304,
  39767444166, 39507948827, 39247977839, 38987539126, 38726619307, 38465199399, 38203287343, 37940880259, 37678068841, 37414678790,
  37150790391, 36886400633, 36621506462, 36356104784, 36090192460, 35823766309, 35556823104, 35289353670, 35021360595, 34752840511,
  34483790000, 34214205595, 33944083777, 33673414783, 33402201186, 33130439305, 32858125414, 32585255705, 32311819856, 32037820426,
  31763253451, 31488114875, 31212400590, 30936106421, 30659228124, 30381761384, 30103694886, 29825031103, 29545765497, 29265893450,
  28985410261, 28704311148, 28422679019, 28140582251, 27857839505, 27574460394, 27290424639, 27005726740, 26720376484, 26434352783,
  26147649843, 25860356781, 25572372405, 25283690534, 24994304892, 24704209042, 24413396428, 24121860372, 23829611172, 23536624666,
  23242893732, 22948411053, 22653187185, 22357196448, 22060431051, 21762901703, 21464581466, 21165519533, 20865669045, 20565001746,
  20263508631, 19961180423, 19658007625, 19354001347, 19049130677, 18743385335, 18436754779, 18129228130, 17820816698, 17511486470,
  17201225590, 16890021869, 16577897049, 16264821979, 15950731277, 15635665492, 15319598150, 15002492137, 14684373312, 14365181515,
  14044952171, 13723610883, 13401178853, 13077627289, 12752935368, 12427087181, 12100058454, 11771823709, 11442364050, 11111655842,
  10779674585, 10446396555, 10111789442, 9775849208, 9438520523, 9099771558, 8759568755, 8417876380, 8074656238, 7729868549,
  7383469759, 7035414441, 6685653258, 6334144762, 5980817091, 5625608445, 5268451796, 4909273623, 4547993236, 4184522209,
  3818761981, 3450606992, 3079926147, 2706578482, 2330401893, 1951206796, 1568770669, 1182821852, 793028566, 398970346,
  0]

private def eVec130 : List Nat :=
[0, 3999369, 7995038, 11986966, 15975115, 19959446, 23939919, 27916495, 31889136, 35857803,
  39822457, 43783059, 47739571, 51691954, 55640169, 59584180, 63523946, 67459431, 71390595, 75317401,
  79239811, 83157787, 87071291, 90980286, 94884734, 98784597, 102679838, 106570419, 110456304, 114337455,
  118213835, 122085407, 125952133, 129813978, 133670904, 137522875, 141369853, 145211804, 149048689, 152880473,
  156707119, 160528592, 164344855, 168155873, 171961608, 175762026, 179557091, 183346767, 187131019, 190909811,
  194683108, 198450874, 202213075, 205969675, 209720639, 213465933, 217205521, 220939369, 224667443, 228389707,
  232106127, 235816669, 239521299, 243219983, 246912686, 250599374, 254280014, 257954572, 261623014, 265285307,
  268941416, 272591310, 276234954, 279872315, 283503360, 287128056, 290746371, 294358271, 297963724, 301562697,
  305155157, 308741073, 312320411, 315893140, 319459228, 323018643, 326571352, 330117323, 333656526, 337188929,
  340714500, 344233207, 347745019, 351249906, 354747836, 358238778, 361722701, 365199574, 368669367, 372132049,
  375587590, 379035959, 382477126, 385911061, 389337733, 392757114, 396169173, 399573879, 402971205, 406361119,
  409743593, 413118598, 416486103, 419846081, 423198501, 426543336, 429880556, 433210133, 436532038, 439846243,
  443152719, 446451437, 449742371, 453025492, 456300772, 459568183, 462827697, 466079288, 469322927, 472558587,
  475786240, 479005861, 482217420, 485420893, 488616252, 491803469, 494982520, 498153376, 501316012, 504470402,
  507616519, 510754337, 513883831, 517004974, 520117741, 523222106, 526318045, 529405530, 532484538, 535555043,
  538617021, 541670445, 544715292, 547751536, 550779154, 553798120, 556808411, 559810002, 562802870, 565786989,
  568762336, 571728888, 574686621, 577635512, 580575536, 583506671, 586428893, 589342180, 592246508, 595141855,
  598028198, 600905514, 603773782, 606632977, 609483079, 612324066, 615155914, 617978603, 620792110, 623596414,
  626391494, 629177328, 631953894, 634721172, 637479140, 640227777, 642967064, 645696978, 648417500, 651128608,
  653830284, 656522505, 659205253, 661878508, 664542248, 667196456, 669841110, 672476192, 675101682, 677717561,
  680323810, 682920410, 685507341, 688084586, 690652124, 693209939, 695758011, 698296323, 700824855, 703343590,
  705852510, 708351598, 710840835, 713320203, 715789686, 718249266, 720698927, 723138649, 725568418, 727988216,
  730398026, 732797832, 735187616, 737567364, 739937058, 742296683, 744646223, 746985661, 749314981, 751634170,
  753943209, 756242086, 758530783, 760809286, 763077581, 765335651, 767583483, 769821062, 772048372, 774265401,
  776472133, 778668554, 780854651, 783030409, 785195814, 787350854, 789495514, 791629781, 793753642, 795867084,
  797970093, 800062656, 802144762, 804216396, 806277547, 808328203, 810368350, 812397977, 814417071, 816425621,
  818423615, 820411042, 822387889, 824354145, 826309799, 828254840, 830189256, 832113037, 834026172, 835928651,
  837820462, 839701595, 841572040, 843431786, 845280824, 847119144, 848946736, 850763590, 852569696, 854365045,
  856149628, 857923436, 859686459, 861438689, 863180116, 864910732, 866630529, 868339497, 870037629, 871724916,
  873401351, 875066925, 876721630, 878365459, 879998404, 881620457, 883231612, 884831861, 886421197, 887999612,
  889567101, 891123656, 892669271, 894203939, 895727654, 897240410, 898742200, 900233018, 901712859, 903181717,
  904639586, 906086461, 907522337, 908947207, 910361067, 911763912, 913155737, 914536537, 915906308, 917265045,
  918612743, 919949399, 921275008, 922589566, 923893069, 925185513, 926466895, 927737211, 928996458, 930244632,
  931481731, 932707750, 933922687, 935126540, 936319305, 937500980, 938671562, 939831050, 940979440, 942116731,
  943242921, 944358007, 945461988, 946554863, 947636630, 948707287, 949766833, 950815267, 951852588, 952878796,
  953893888, 954897865, 955890726, 956872470, 957843098, 958802608, 959751002, 960688278, 961614437, 962529480,
  963433406, 964326216, 965207911, 966078492, 966937959, 967786313, 968623556, 969449689, 970264712, 971068628,
  971861438, 972643144, 973413747, 974173249, 974921653, 975658961, 976385174, 977100296, 977804328, 978497274,
  979179136, 979849917, 980509620, 981158248, 981795805, 982422293, 983037716, 983642077, 984235381, 984817631,
  985388831, 985948985, 986498097, 987036172, 987563213, 988079226, 988584214, 989078183, 989561138, 990033083,
  990494023, 990943963, 991382910, 991810868, 992227843, 992633840, 993028865, 993412924, 993786023, 994148168,
  994499365, 994839621, 995168942, 995487334, 995794804, 996091359, 996377005, 996651751, 996915601, 997168565,
  997410649, 997641860, 997862207, 998071696, 998270335, 998458133, 998635097, 998801235, 998956555, 999101066,
  999234776, 999357693, 999469826, 999571184, 999661776, 999741610, 999810695, 999869040, 999916655, 999953550,
  999979732, 999995212, 1000000000, 999994105, 999977537, 999950305, 999912421, 999863894, 999804733, 999734950,
  999654556, 999563559, 999461972, 999349804, 999227067, 999093771, 998949927, 998795547, 998630641, 998455222,
  998269300, 998072886, 997865993, 997648632, 997420815, 997182553, 996933860, 996674746, 996405224, 996125306,
  995835006, 995534334, 995223305, 994901930, 994570222, 994228195, 993875862, 993513234, 993140327, 992757153,
  992363725, 991960057, 991546163, 991122057, 990687752, 990243262, 989788602, 989323786, 988848827, 988363741,
  987868541, 987363242, 986847860, 986322408, 985786902, 985241357, 984685788, 984120209, 983544636, 982959086,
  982363572, 981758111, 981142718, 980517409, 979882200, 979237108, 978582147, 977917334, 977242686, 976558219,
  975863948, 975159892, 974446066, 973722487, 972989171, 972246137, 971493400, 970730978, 969958889, 969177148,
  968385774, 967584784, 966774196, 965954026, 965124294, 964285016, 963436210, 962577895, 961710088, 960832808,
  959946072, 959049899, 958144307, 957229315, 956304941, 955371204, 954428122, 953475714, 952513998, 951542995,
  950562722, 949573198, 948574443, 947566476, 946549316, 945522983, 944487494, 943442871, 942389133, 941326298,
  940254388, 939173420, 938083416, 936984395, 935876376, 934759380, 933633427, 932498536, 931354729, 930202024,
  929040442, 927870004, 926690730, 925502640, 924305754, 923100093, 921885678, 920662530, 919430668, 918190113,
  916940887, 915683009, 914416502, 913141385, 911857680, 910565407, 909264588, 907955244, 906637395, 905311063,
  903976269, 902633034, 901281380, 899921327, 898552897, 897176113, 895790995, 894397565, 892995846, 891585860,
  890167629, 888741176, 887306524, 885863694, 884412711, 882953598, 881486377, 880011072, 878527706, 877036303,
  875536887, 874029481, 872514109, 870990796, 869459566, 867920442, 866373449, 864818611, 863255953, 861685500,
  860107276, 858521306, 856927614, 855326226, 853717167, 852100461, 850476134, 848844211, 847204717, 845557678,
  843903118, 842241064, 840571540, 838894573, 837210188, 835518410, 833819265, 832112779, 830398977, 828677886,
  826949532, 825213939, 823471134, 821721143, 819963992, 818199707, 816428314, 814649838, 812864307, 811071745,
  809272179, 807465636, 805652140, 803831719, 802004399, 800170204, 798329163, 796481301, 794626643, 792765217,
  790897048, 789022162, 787140587, 785252346, 783357468, 781455978, 779547902, 777633266, 775712096, 773784419,
  771850260, 769909645, 767962602, 766009154, 764049330, 762083154, 760110652, 758131850, 756146775, 754155452,
  752157908, 750154167, 748144255, 746128199, 744106024, 742077756, 740043421, 738003043, 735956650, 733904265,
  731845916, 729781626, 727711423, 725635330, 723553374, 721465580, 719371973, 717272578, 715167421, 713056526,
  710939920, 708817626, 706689670, 704556076, 702416871, 700272078, 698121722, 695965829, 693804422, 691637527,
  689465168, 687287370, 685104157, 682915553, 680721583, 678522272, 676317643, 674107721, 671892530, 669672094,
  667446437, 665215583, 662979556, 660738395, 658492141, 656240833, 653984508, 651723207, 649456967, 647185826,
  644909821, 642628991, 640343373, 638053002, 635757917, 633458152, 631153745, 628844730, 626531144, 624213020,
  621890395, 619563303, 617231779, 614895855, 612555567, 610210947, 607862030, 605508848, 603151433, 600789820,
  598424039, 596054122, 593680103, 591302012, 588919880, 586533739, 584143619, 581749552, 579351567, 576949694,
  574543964, 572134406, 569721050, 567303925, 564883059, 562458482, 560030222, 557598308, 555162767, 552723627,
  550280917, 547834664, 545384894, 542931635, 540474914, 538014757, 535551192, 533084243, 530613937, 528140300,
  525663358, 523183136, 520699659, 518212952, 515723040, 513229948, 510733700, 508234320, 505731833, 503226263,
  500717632, 498205965, 495691286, 493173616, 490652980, 488129400, 485602899, 483073498, 480541222, 478006090,
  475468127, 472927353, 470383789, 467837458, 465288381, 462736579, 460182072, 457624882, 455065029, 452502534,
  449937417, 447369698, 444799398, 442226535, 439651131, 437073203, 434492773, 431909858, 429324479, 426736653,
  424146401, 421553740, 418958689, 416361267, 413761491, 411159380, 408554952, 405948225, 403339216, 400727942,
  398114422, 395498673, 392880711, 390260554, 387638218, 385013721, 382387079, 379758308, 377127426, 374494447,
  371859388, 369222266, 366583096, 363941894, 361298675, 358653455, 356006250, 353357074, 350705943, 348052872,
  345397876, 342740970, 340084064, 337427158, 334770252, 332113346, 329456440, 326799534, 324142628, 321485722,
  318828816, 316171910, 313515004, 310858098, 308201192, 305544286, 302887380, 300230474, 297573568, 294916662,
  292259756, 289602850, 286945944, 284289038, 281632132, 278975226, 276318320, 273661414, 271004508, 268347602,
  265690696, 263033790, 260376884, 257719978, 255063072, 252406165, 249749258, 247092351, 244435444, 241778537,
  239121630, 236464723, 233807816, 231150909, 228494002, 225837095, 223180188, 220523281, 217866374, 215209467,
  212552560, 209895653, 207238746, 204581839, 201924932, 199268025, 196611118, 193954211, 191297304, 188640397,
  185983490, 183326583, 180669676, 178012769, 175355862, 172698955, 170042048, 167385141, 164728234, 162071327,
  159414420, 156757513, 154100606, 151443699, 148786792, 146129885, 143472978, 140816071, 138159164, 135502257,
  132845350, 130188443, 127531536, 124874629, 122217722, 119560815, 116903908, 114247001, 111590094, 108933187,
  106276280, 103619373, 100962466, 98305559, 95648652, 92991745, 90334838, 87677931, 85021024, 82364117,
  79707210, 77050303, 74393396, 71736489, 69079582, 66422675, 63765768, 61108861, 58451954, 55795047,
  53138140, 50481233, 47824326, 45167419, 42510512, 39853605, 37196698, 34539791, 31882884, 29225977,
  26569070, 23912163, 21255256, 18598349, 15941442, 13284535, 10627628, 7970721, 5313814, 2656907,
  0]

private def u130 : List Nat :=
[0, 349188419, 697657332, 1045406740, 1392436643, 1738747041, 2084337934, 2429209322, 2773361205, 3116793583,
  3459506456, 3801499824, 4142773688, 4483328047, 4823162901, 5162278250, 5500674094, 5838350433, 6175307267, 6511544596,
  6847062420, 7181860739, 7515939553, 7849298862, 8181938666, 8513858965, 8845059759, 9175541048, 9505302832, 9834345111,
  10162667884, 10490271152, 10817154915, 11143319173, 11468763926, 11793489174, 12117494916, 12440781153, 12763347885, 13085195112,
  13406322833, 13726731049, 14046419760, 14365388966, 14683638666, 15001168861, 15317979550, 15634070734, 15949442413, 16264094586,
  16578027254, 16891240416, 17203734073, 17515508224, 17826562870, 18136898010, 18446513645, 18755409774, 19063586398, 19371043516,
  19677781129, 19983799236, 20289097838, 20593676934, 20897536525, 21200676610, 21503097190, 21804798264, 22105779833, 22406041897,
  22705584455, 23004407508, 23302511055, 23599895097, 23896559634, 24192504665, 24487730191, 24782236212, 25076022728, 25369089738,
  25661437243, 25953065243, 26243973738, 26534162728, 26823632213, 27112382193, 27400412668, 27687723638, 27974315104, 28260187065,
  28545339521, 28829772472, 29113485919, 29396479861, 29678754298, 29960309231, 30241144659, 30521260583, 30800657002, 31079333917,
  31357291328, 31634529234, 31911047636, 32186846534, 32461925928, 32736285818, 33009926203, 33282847084, 33555048461, 33826530334,
  34097292703, 34367335568, 34636658929, 34905262786, 35173147139, 35440311988, 35706757333, 35972483173, 36237489509, 36501776341,
  36765343669, 37028191493, 37290319813, 37551728628, 37812417939, 38072387746, 38331638048, 38590168846, 38847980140, 39105071929,
  39361444213, 39617096993, 39872030268, 40126244038, 40379738303, 40632513063, 40884568318, 41135904068, 41386520313, 41636417053,
  41885594287, 42134052016, 42381790239, 42628808957, 42875108169, 43120687875, 43365548075, 43609688769, 43853109957, 44095811639,
  44337793814, 44579056483, 44819599645, 45059423301, 45298527450, 45536912092, 45774577227, 46011522855, 46247748976, 46483255590,
  46718042697, 46952110297, 47185458389, 47418086974, 47649996052, 47881185622, 48111655685, 48341406240, 48570437288, 48798748828,
  49026340861, 49253213386, 49479366404, 49704799914, 49929513917, 50153508412, 50376783400, 50599338881, 50821174854, 51042291320,
  51262688279, 51482365731, 51701323677, 51919562116, 52137081049, 52353880475, 52569960395, 52785320809, 52999961717, 53213883120,
  53427085017, 53639567409, 53851330296, 54062373678, 54272697556, 54482301930, 54691186799, 54899352165, 55106798027, 55313524386,
  55519531242, 55724818595, 55929386446, 56133234795, 56336363642, 56538772987, 56740462831, 56941433173, 57141684014, 57341215355,
  57540027195, 57738119535, 57935492375, 58132145715, 58328079555, 58523293896, 58717788737, 58911564079, 59104619922, 59296956265,
  59488573109, 59679470454, 59869648300, 60059106647, 60247845495, 60435864844, 60623164694, 60809745044, 60995605895, 61180747246,
  61365169097, 61548871448, 61731854299, 61914117650, 62095661500, 62276485849, 62456590697, 62635976043, 62814641887, 62992588229,
  63169815068, 63346322404, 63522110236, 63697178564, 63871527387, 64045156705, 64218066518, 64390256825, 64561727625, 64732478918,
  64902510703, 65071822980, 65240415749, 65408289008, 65575442757, 65741876996, 65907591724, 66072586941, 66236862646, 66400418838,
  66563255517, 66725372682, 66886770333, 67047448470, 67207407091, 67366646197, 67525165787, 67682965861, 67840046418, 67996407458,
  68152048980, 68306970984, 68461173470, 68614656438, 68767419888, 68919463819, 69070788231, 69221393125, 69371278500, 69520444356,
  69668890693, 69816617512, 69963624812, 70109912594, 70255480858, 70400329604, 70544458833, 70687868545, 70830558740, 70972529419,
  71113780583, 71254312232, 71394124367, 71533216989, 71671590099, 71809243697, 71946177784, 72082392362, 72217887431, 72352662993,
  72486719048, 72620055598, 72752672644, 72884570187, 73015748229, 73146206771, 73275945814, 73404965360, 73533265410, 73660845966,
  73787707029, 73913848601, 74039270683, 74163973277, 74287956385, 74411220008, 74533764147, 74655588804, 74776693981, 74897079679,
  75016745899, 75135692643, 75253919912, 75371427707, 75488216029, 75604284880, 75719634260, 75834264170, 75948174611, 76061365583,
  76173837086, 76285589121, 76396621688, 76506934787, 76616528417, 76725402578, 76833557269, 76940992490, 77047708240, 77153704517,
  77258981320, 77363538648, 77467376500, 77570494873, 77672893766, 77774573176, 77875533102, 77975773541, 78075294490, 78174095948,
  78272177911, 78369540377, 78466183343, 78562106806, 78657310762, 78751795209, 78845560144, 78938605563, 79030931464, 79122537843,
  79213424696, 79303592021, 79393039814, 79481768072, 79569776791, 79657065968, 79743635601, 79829485686, 79914616220, 79999027200,
  80082718623, 80165690486, 80247942787, 80329475523, 80410288692, 80490382291, 80569756318, 80648410772, 80726345650, 80803560951,
  80880056674, 80955832817, 81030889379, 81105226360, 81178843759, 81251741575, 81323919809, 81395378461, 81466117531, 81536137019,
  81605436927, 81674017256, 81741878007, 81809019182, 81875440783, 81941142812, 82006125272, 82070388166, 82133931496, 82196755266,
  82258859480, 82320244142, 82380909256, 82440854826, 82500080857, 82558587355, 82616374324, 82673441770, 82729789699, 82785418117,
  82840327030, 82894516445, 82947986368, 83000736807, 83052767768, 83104079259, 83154671287, 83204543860, 83253696985, 83302130670,
  83349844923, 83396839753, 83443115167, 83488671173, 83533507780, 83577624995, 83621022826, 83663701282, 83705660370, 83746900098,
  83787420474, 83827221505, 83866303198, 83904665560, 83942308598, 83979232318, 84015436725, 84050921825, 84085687623, 84119734124,
  84153061331, 84185669247, 84217557875, 84248727216, 84279177271, 84308908040, 84337919522, 84366211716, 84393784617, 84420638222,
  84446772524, 84472187517, 84496883192, 84520859538, 84544116544, 84566654196, 84588472478, 84609571375, 84629950869, 84649610941,
  84668551572, 84686772741, 84704274428, 84721056611, 84737119268, 84752462377, 84767085916, 84780989862, 84794174193, 84806638886,
  84818383920, 84829409272, 84839714921, 84849300845, 84858167024, 84866313438, 84873740068, 84880446895, 84886433902, 84891701071,
  84896248386, 84900075833, 84903183397, 84905571065, 84907238826, 84908186669, 84908414584, 84907922563, 84906710599, 84904778686,
  84902126820, 84898754998, 84894663218, 84889851479, 84884319783, 84878068133, 84871096532, 84863404986, 84854993502, 84845862089,
  84836010757, 84825439518, 84814148385, 84802137372, 84789406496, 84775955774, 84761785226, 84746894872, 84731284734, 84714954835,
  84697905199, 84680135853, 84661646823, 84642438138, 84622509827, 84601861921, 84580494451, 84558407450, 84535600952, 84512074991,
  84487829602, 84462864822, 84437180687, 84410777235, 84383654504, 84355812532, 84327251358, 84297971022, 84267971564, 84237253023,
  84205815439, 84173658852, 84140783302, 84107188829, 84072875472, 84037843270, 84002092261, 83965622483, 83928433973, 83890526767,
  83851900901, 83812556409, 83772493323, 83731711675, 83690211496, 83647992813, 83605055653, 83561400040, 83517025997, 83471933545,
  83426122700, 83379593478, 83332345891, 83284379948, 83235695656, 83186293016, 83136172028, 83085332687, 83033774984, 82981498905,
  82928504433, 82874791545, 82820360214, 82765210406, 82709342082, 82652755198, 82595449703, 82537425538, 82478682639, 82419220934,
  82359040343, 82298140778, 82236522141, 82174184327, 82111127219, 82047350691, 81982854606, 81917638815, 81851703156, 81785047455,
  81717671523, 81649575157, 81580758135, 81511220220, 81440961191, 81369980847, 81298279002, 81225855489, 81152710154, 81078842862,
  81004253496, 80928941951, 80852908136, 80776151975, 80698673405, 80620472379, 80541548861, 80461902829, 80381534272, 80300443193,
  80218629606, 80136093535, 80052835017, 79968854098, 79884150835, 79798725295, 79712577553, 79625707694, 79538115812, 79449802009,
  79360766395, 79271009088, 79180530212, 79089329899, 78997408287, 78904765521, 78811401751, 78717317134, 78622511830, 78526986005,
  78430739829, 78333773476, 78236087125, 78137680956, 78038555160, 77938709938, 77838145494, 77736862033, 77634859760, 77532138881,
  77428699602, 77324542129, 77219666668, 77114073428, 77007762617, 76900734440, 76792989102, 76684526803, 76575347741, 76465452110,
  76354840102, 76243511905, 76131467701, 76018707668, 75905231980, 75791040805, 75676134305, 75560512636, 75444175948, 75327124387,
  75209358092, 75090877195, 74971681817, 74851772073, 74731148066, 74609809891, 74487757634, 74364991369, 74241511159, 74117317055,
  73992409097, 73866787313, 73740451717, 73613402310, 73485639080, 73357162001, 73227971031, 73098066111, 72967447168, 72836114110,
  72704066828, 72571305195, 72437829065, 72303638273, 72168732632, 72033111935, 71896775953, 71759724434, 71621957103, 71483473660,
  71344273780, 71204357110, 71063723270, 70922371853, 70780302420, 70637514503, 70494007603, 70349781185, 70204834680, 70059167482,
  69912778946, 69765668388, 69617835081, 69469278253, 69319997088, 69169990720, 69019258232, 68867798653, 68715610955, 68562694048,
  68409046779, 68254667925, 68099556191, 67943710202, 67787128498, 67629809529, 67471751643, 67312953079, 67153411956, 66993126256,
  66832093811, 66670312275, 66507779095, 66344496394, 66180466339, 66015690978, 65850172197, 65683911929, 65516912071, 65349175201,
  65180702537, 65011495906, 64841557097, 64670887862, 64499489916, 64327364936, 64154514563, 63980940399, 63806643963, 63631626784,
  63455890352, 63279436119, 63102265500, 62924379872, 62745780526, 62566468762, 62386445844, 62205712995, 62024271401, 61842122159,
  61659266377, 61475705124, 61291439430, 61106470286, 60920798641, 60734425407, 60547351454, 60359577558, 60171104509, 59981933056,
  59792063906, 59601497725, 59410235137, 59218277398, 59025626282, 58832282154, 58638245449, 58443516443, 58248095369, 58051982532,
  57855178073, 57657682087, 57459495354, 57260617870, 57061049583, 56860790394, 56659840153, 56458198663, 56255865677, 56052841028,
  55849124364, 55644715283, 55439613328, 55233818127, 55027329115, 54820145669, 54612267254, 54403693133, 54194422952, 53984455999,
  53773791351, 53562428023, 53350364965, 53137601063, 52924135297, 52709966416, 52495093101, 52279513961, 52063227532, 51846232449,
  51628527096, 51410109777, 51190978717, 50971132320, 50750568779, 50529285799, 50307281413, 50084553465, 49861099532, 49636917408,
  49412004440, 49186358269, 48959975982, 48732854851, 48504991947, 48276384205, 48047028459, 47816921383, 47586059478, 47354439129,
  47122056566, 46888907859, 46654988926, 46420295469, 46184823191, 45948567402, 45711523204, 45473685478, 45235048870, 44995607773,
  44755356318, 44514288345, 44272397392, 44029676668, 43786119115, 43541717177, 43296462880, 43050347795, 42803362994, 42555498996,
  42306745714, 42057092378, 41806527491, 41555038635, 41302612404, 41049234247, 40794888267, 40539556978, 40283220939, 40025858306,
  39767444168, 39507948829, 39247977841, 38987539128, 38726619309, 38465199400, 38203287344, 37940880260, 37678068842, 37414678791,
  37150790392, 36886400634, 36621506463, 36356104785, 36090192461, 35823766310, 35556823105, 35289353671, 35021360596, 34752840512,
  34483790001, 34214205596, 33944083778, 33673414784, 33402201187, 33130439306, 32858125415, 32585255706, 32311819857, 32037820427,
  31763253452, 31488114876, 31212400591, 30936106422, 30659228125, 30381761385, 30103694887, 29825031104, 29545765498, 29265893451,
  28985410262, 28704311149, 28422679020, 28140582252, 27857839506, 27574460395, 27290424640, 27005726741, 26720376485, 26434352784,
  26147649844, 25860356782, 25572372406, 25283690535, 24994304893, 24704209043, 24413396429, 24121860373, 23829611173, 23536624667,
  23242893733, 22948411054, 22653187186, 22357196449, 22060431052, 21762901704, 21464581467, 21165519534, 20865669046, 20565001747,
  20263508632, 19961180424, 19658007626, 19354001348, 19049130678, 18743385336, 18436754780, 18129228131, 17820816699, 17511486471,
  17201225591, 16890021870, 16577897050, 16264821980, 15950731278, 15635665493, 15319598151, 15002492138, 14684373313, 14365181516,
  14044952172, 13723610884, 13401178854, 13077627290, 12752935369, 12427087182, 12100058455, 11771823710, 11442364051, 11111655843,
  10779674586, 10446396556, 10111789443, 9775849209, 9438520524, 9099771559, 8759568756, 8417876381, 8074656239, 7729868550,
  7383469760, 7035414442, 6685653259, 6334144763, 5980817092, 5625608446, 5268451797, 4909273624, 4547993237, 4184522210,
  3818761982, 3450606993, 3079926148, 2706578483, 2330401894, 1951206797, 1568770670, 1182821853, 793028567, 398970347,
  0]

private def c169_out : List Nat :=
[0, 327639197, 654642460, 981009506, 1306740054, 1631833823, 1956290533, 2280109904, 2603291658, 2925835517,
  3247741204, 3569008442, 3889636955, 4209626468, 4528976706, 4847687396, 5165758264, 5483189038, 5799979447, 6116129219,
  6431638084, 6746505772, 7060732014, 7374316542, 7687259088, 7999559386, 8311217169, 8622232171, 8932604128, 9242332776,
  9551417851, 9859859090, 10167656232, 10474809015, 10781317178, 11087180461, 11392398605, 11696971351, 12000898441, 12304179618,
  12606814626, 12908803208, 13210145110, 13510840077, 13810887855, 14110288190, 14409040831, 14707145525, 15004602022, 15301410071,
  15597569422, 15893079827, 16187941037, 16482152804, 16775714881, 17068627023, 17360888983, 17652500516, 17943461379, 18233771327,
  18523430118, 18812437510, 19100793260, 19388497129, 19675548875, 19961948260, 20247695044, 20532788990, 20817229860, 21101017417,
  21384151425, 21666631648, 21948457852, 22229629803, 22510147267, 22790010011, 23069217803, 23347770412, 23625667607, 23902909158,
  24179494835, 24455424410, 24730697655, 25005314342, 25279274244, 25552577135, 25825222789, 26097210982, 26368541489, 26639214087,
  26909228553, 27178584665, 27447282201, 27715320940, 27982700662, 28249421147, 28515482177, 28780883532, 29045624995, 29309706349,
  29573127378, 29835887865, 30097987596, 30359426355, 30620203929, 30880320104, 31139774668, 31398567409, 31656698115, 31914166575,
  32170972579, 32427115918, 32682596383, 32937413765, 33191567856, 33445058450, 33697885340, 33950048320, 34201547184, 34452381728,
  34702551748, 34952057041, 35200897404, 35449072634, 35696582530, 35943426891, 36189605516, 36435118206, 36679964762, 36924144985,
  37167658677, 37410505640, 37652685678, 37894198595, 38135044195, 38375222283, 38614732665, 38853575147, 39091749536, 39329255639,
  39566093265, 39802262222, 40037762319, 40272593367, 40506755175, 40740247555, 40973070319, 41205223278, 41436706246, 41667519036,
  41897661462, 42127133339, 42355934482, 42584064706, 42811523829, 43038311667, 43264428038, 43489872760, 43714645653, 43938746535,
  44162175227, 44384931549, 44607015322, 44828426369, 45049164511, 45269229572, 45488621375, 45707339745, 45925384506, 46142755484,
  46359452505, 46575475395, 46790823981, 47005498092, 47219497555, 47432822200, 47645471856, 47857446353, 48068745521, 48279369192,
  48489317198, 48698589372, 48907185546, 49115105554, 49322349230, 49528916409, 49734806926, 49940020617, 50144557318, 50348416866,
  50551599099, 50754103855, 50955930973, 51157080292, 51357551652, 51557344893, 51756459856, 51954896382, 52152654313, 52349733492,
  52546133761, 52741854965, 52936896947, 53131259551, 53324942623, 53517946008, 53710269552, 53901913102, 54092876505, 54283159608,
  54472762259, 54661684306, 54849925598, 55037485985, 55224365316, 55410563441, 55596080211, 55780915477, 55965069090, 56148540902,
  56331330765, 56513438532, 56694864057, 56875607192, 57055667792, 57235045711, 57413740804, 57591752927, 57769081934, 57945727682,
  58121690028, 58296968829, 58471563941, 58645475223, 58818702533, 58991245730, 59163104672, 59334279220, 59504769233, 59674574572,
  59843695098, 60012130672, 60179881155, 60346946411, 60513326301, 60679020689, 60844029439, 61008352415, 61171989482, 61334940504,
  61497205347, 61658783878, 61819675962, 61979881467, 62139400261, 62298232211, 62456377186, 62613835055, 62770605688, 62926688955,
  63082084727, 63236792875, 63390813270, 63544145785, 63696790292, 63848746665, 64000014778, 64150594505, 64300485721, 64449688302,
  64598202123, 64746027062, 64893162995, 65039609800, 65185367356, 65330435541, 65474814235, 65618503318, 65761502670, 65903812173,
  66045431708, 66186361157, 66326600403, 66466149330, 66605007822, 66743175763, 66880653038, 67017439532, 67153535132, 67288939725,
  67423653198, 67557675438, 67691006334, 67823645775, 67955593651, 68086849851, 68217414265, 68347286785, 68476467302, 68604955708,
  68732751896, 68859855758, 68986267188, 69111986080, 69237012328, 69361345827, 69484986472, 69607934158, 69730188782, 69851750240,
  69972618429, 70092793246, 70212274589, 70331062355, 70449156443, 70566556751, 70683263178, 70799275623, 70914593985, 71029218164,
  71143148059, 71256383570, 71368924597, 71480771040, 71591922800, 71702379777, 71812141871, 71921208982, 72029581010, 72137257856,
  72244239420, 72350525602, 72456116301, 72561011417, 72665210849, 72768714496, 72871522257, 72973634029, 73075049710, 73175769197,
  73275792388, 73375119179, 73473749466, 73571683146, 73668920116, 73765460272, 73861303511, 73956449729, 74050898823, 74144650690,
  74237705228, 74330062334, 74421721906, 74512683842, 74602948041, 74692514402, 74781382824, 74869553208, 74957025455, 75043799466,
  75129875142, 75215252387, 75299931104, 75383911196, 75467192569, 75549775128, 75631658779, 75712843430, 75793328988, 75873115362,
  75952202462, 76030590199, 76108278483, 76185267228, 76261556346, 76337145752, 76412035361, 76486225089, 76559714853, 76632504571,
  76704594163, 76775983548, 76846672648, 76916661386, 76985949684, 77054537467, 77122424660, 77189611190, 77256096984, 77321881970,
  77386966078, 77451349238, 77515031381, 77578012440, 77640292349, 77701871041, 77762748451, 77822924516, 77882399172, 77941172358,
  77999244011, 78056614072, 78113282480, 78169249176, 78224514102, 78279077201, 78332938415, 78386097688, 78438554965, 78490310190,
  78541363309, 78591714268, 78641363013, 78690309491, 78738553649, 78786095435, 78832934796, 78879071681, 78924506038, 78969237815,
  79013266960, 79056593423, 79099217151, 79141138093, 79182356197, 79222871411, 79262683683, 79301792960, 79340199189, 79377902316,
  79414902288, 79451199049, 79486792544, 79521682717, 79555869510, 79589352865, 79622132723, 79654209023, 79685581703, 79716250700,
  79746215950, 79775477386, 79804034940, 79831888542, 79859038120, 79885483600, 79911224906, 79936261959, 79960594677, 79984222977,
  80007146771, 80029365970, 80050880480, 80071690204, 80091795042, 80111194889, 80129889637, 80147879172, 80165163376, 80181742126,
  80197615294, 80212782746, 80227244342, 80240999934, 80254049369, 80266392485, 80278029111, 80288959090, 80299182281, 80308698556,
  80317507802, 80325609917, 80333004811, 80339692406, 80345672635, 80350945443, 80355510785, 80359368628, 80362518949, 80364961736,
  80366696987, 80367724711, 80368044925, 80367657658, 80366562946, 80364760837, 80362251386, 80359034658, 80355110726, 80350479672,
  80345141587, 80339096572, 80332344734, 80324886189, 80316721060, 80307849478, 80298271581, 80287987515, 80276997432, 80265301491,
  80252899857, 80239792702, 80225980205, 80211462550, 80196239927, 80180312533, 80163680569, 80146344243, 80128303768, 80109559362,
  80090111247, 80069959650, 80049104807, 80027546954, 80005286332, 79982323185, 79958657764, 79934290321, 79909221112, 79883450398,
  79856978443, 79829805513, 79801931878, 79773357811, 79744083587, 79714109483, 79683435780, 79652062760, 79619990708, 79587219910,
  79553750653, 79519583228, 79484717925, 79449155036, 79412894854, 79375937673, 79338283788, 79299933494, 79260887088, 79221144865,
  79180707121, 79139574152, 79097746254, 79055223722, 79012006850, 78968095933, 78923491266, 78878193151, 78832201885, 78785517766,
  78738141089, 78690072146, 78641311228, 78591858622, 78541714612, 78490879484, 78439353519, 78387136994, 78334230184, 78280633359,
  78226346784, 78171370721, 78115705428, 78059351158, 78002308159, 77944576674, 77886156940, 77827049191, 77767253653, 77706770547,
  77645600088, 77583742487, 77521197949, 77457966671, 77394048843, 77329444649, 77264154263, 77198177854, 77131515581, 77064167595,
  76996134039, 76927415045, 76858010739, 76787921235, 76717146639, 76645687045, 76573542539, 76500713195, 76427199076, 76353000234,
  76278116708, 76202548526, 76126295702, 76049358238, 75971736122, 75893429329, 75814437819, 75734761536, 75654400411, 75573354358,
  75491623275, 75409207042, 75326105523, 75242318563, 75157845988, 75072687604, 74986843199, 74900312538, 74813095366, 74725191405,
  74636600353, 74547321884, 74457355645, 74366701258, 74275358315, 74183326381, 74090604989, 73997193642, 73903091807, 73808298917,
  73712814367, 73616637513, 73519767669, 73422204104, 73323946041, 73224992650, 73125343049, 73024996296, 72923951385, 72822207241,
  72719762713, 72616616564, 72512767460, 72408213959, 72302954485, 72196990910, 72090325450, 71982960468, 71874897755, 71766139081,
  71656686168, 71546540744, 71435704514, 71324179164, 71211966357, 71099067709, 70985484842, 70871219355, 70756272828, 70640646819,
  70524342837, 70407362343, 70289706833, 70171377834, 70052376744, 69932704910, 69812363771, 69691354715, 69569679138, 69447338555,
  69324334262, 69200667503, 69076339531, 68951351635, 68825705025, 68699400887, 68572440388, 68444824672, 68316554862, 68187632089,
  68058057462, 67927832039, 67796956854, 67665432952, 67533261354, 67400443124, 67266979239, 67132870558, 66998117983, 66862722392,
  66726685196, 66590006765, 66452687943, 66314729550, 66176132384, 66036897219, 65897024807, 65756515876, 65615371130, 65473591216,
  65331176791, 65188128489, 65044446920, 64900132670, 64755186300, 64609608311, 64463399215, 64316559499, 64169089626, 64020990034,
  63872261097, 63722903201, 63572916707, 63422301949, 63271059237, 63119188852, 62966691049, 62813566056, 62659814032, 62505435151,
  62350429558, 62194797371, 62038538678, 61881653539, 61724142504, 61566006524, 61407245472, 61247859278, 61087847753, 60927210676,
  60765947885, 60604059094, 60441543986, 60278402771, 60114635060, 59950240430, 59785218423, 59619568546, 59453290269, 59286383026,
  59118846316, 58950679497, 58781881889, 58612452773, 58442391496, 58271697257, 58100369214, 57928406593, 57755808465, 57582574198,
  57408702886, 57234193461, 57059044808, 56883255764, 56706825117, 56529751727, 56352034277, 56173671399, 55994661669, 55815003608,
  55634695812, 55453736683, 55272124564, 55089857735, 54906934615, 54723353458, 54539112144, 54354208803, 54168641420, 53982407774,
  53795505807, 53607933119, 53419687534, 53230766447, 53041167394, 52850887756, 52659924806, 52468275738, 52275937619, 52082907383,
  51889181869, 51694757796, 51499631756, 51303800221, 51107259492, 50910005869, 50712035345, 50513343747, 50313926730, 50113779762,
  49912898111, 49711276837, 49508910771, 49305794505, 49101922372, 48897288490, 48691886588, 48485710065, 48278751960, 48071004918,
  47862461149, 47653112384, 47442949817, 47231964068, 47020145034, 46807481833, 46593962686, 46379574753, 46164303947, 45948134643,
  45731049325, 45513028049, 45294046779, 45074675968, 44854975455, 44634972486, 44414572640, 44193774114, 43972570819, 43750965180,
  43528955338, 43306539413, 43083715504, 42860477304, 42636827264, 42412763423, 42188283800, 41963386393, 41738064656, 41512311960,
  41286135347, 41059541944, 40832511140, 40605036076, 40377133299, 40148795918, 39920026472, 39690846650, 39461220677, 39231141409,
  39000611338, 38769637891, 38538208863, 38306321824, 38073974306, 37841163831, 37607887879, 37374149005, 37139944659, 36905267088,
  36670113636, 36434486891, 36198384165, 35961813377, 35724761146, 35487208484, 35249163331, 35010622802, 34771677591, 34532153394,
  34292130494, 34051605876, 33810576485, 33569039222, 33326990946, 33084428472, 32841348571, 32597742064, 32353611536, 32108953615,
  31863764880, 31618041861, 31371781034, 31124972633, 30877619228, 30629717133, 30381262619, 30132251873, 29882674570, 29632533265,
  29381823989, 29130542683, 28878685234, 28626247462, 28373225119, 28119613885, 27865402441, 27610593255, 27355181784, 27099163404,
  26842533410, 26585287015, 26327507120, 26069262098, 25810370605, 25550842247, 25290656739, 25029808576, 24768307538, 24506132531,
  24243277754, 23979832319, 23715695025, 23450859685, 23185320016, 22919069573, 22652101793, 22384409991, 22116004456, 21846861018,
  21576972547, 21306331718, 21034949076, 20762798933, 20489873489, 20216183443, 19941701847, 19666477883, 19390464682, 19113633977,
  18835976752, 18557483717, 18278145363, 17997972788, 17716935068, 17435021908, 17152222753, 16868526709, 16583945072, 16298443812,
  16012011057, 15724634601, 15436336169, 15147086593, 14856820470, 14565578329, 14273333677, 13980049377, 13685751266, 13390379160,
  13093968458, 12796444738, 12497829174, 12198092945, 11897215198, 11595179991, 11291963016, 10987538759, 10681888286, 10374987921,
  10066813121, 9757340115, 9446536544, 9134398317, 8820870048, 8505919846, 8189514087, 7871616965, 7552190208, 7231193950,
  6908584544, 6584316462, 6258340253, 5930614344, 5601066731, 5269635458, 4936253317, 4600846582, 4263334327, 3923627851,
  3581628267, 3237229625, 2890300352, 2540698886, 2188262358, 1832800158, 1474088334, 1111853076, 745759024, 375378550,
  0]

private def c170_m0 : List Nat :=
[0, 294961618, 589320510, 883076628, 1176229926, 1468780357, 1760727875, 2052072433, 2342813984, 2632952483,
  2922487883, 3211420138, 3499749203, 3787475031, 4074597577, 4361116795, 4647032640, 4932345067, 5217054030, 5501159484,
  5784661385, 6067559687, 6349854346, 6631545317, 6912632556, 7193116018, 7472995659, 7752271435, 8030943302, 8309011217,
  8586475135, 8863335013, 9139590808, 9415242476, 9690289974, 9964733259, 10238572288, 10511807018, 10784437406, 11056463411,
  11327884989, 11598702099, 11868914698, 12138522744, 12407526196, 12675925012, 12943719150, 13210908569, 13477493228, 13743473086,
  14008848102, 14273618235, 14537783444, 14801343689, 15064298930, 15326649126, 15588394238, 15849534225, 16110069048, 16369998667,
  16629323043, 16888042137, 17146155909, 17403664321, 17660567334, 17916864910, 18172557009, 18427643594, 18682124627, 18936000070,
  19189269884, 19441934033, 19693992479, 19945445185, 20196292113, 20446533227, 20696168490, 20945197865, 21193621316, 21441438807,
  21688650302, 21935255765, 22181255160, 22426648452, 22671435605, 22915616584, 23159191355, 23402159882, 23644522131, 23886278067,
  24127427656, 24367970863, 24607907655, 24847237998, 25085961859, 25324079203, 25561589998, 25798494211, 26034791808, 26270482757,
  26505567025, 26740044580, 26973915390, 27207179422, 27439836645, 27671887027, 27903330536, 28134167141, 28364396810, 28594019512,
  28823035217, 29051443893, 29279245510, 29506440037, 29733027444, 29959007700, 30184380776, 30409146641, 30633305266, 30856856621,
  31079800676, 31302137402, 31523866769, 31744988748, 31965503310, 32185410426, 32404710067, 32623402205, 32841486810, 33058963854,
  33275833308, 33492095144, 33707749333, 33922795847, 34137234657, 34351065735, 34564289054, 34776904585, 34988912300, 35200312171,
  35411104170, 35621288270, 35830864443, 36039832661, 36248192897, 36455945123, 36663089312, 36869625436, 37075553468, 37280873381,
  37485585148, 37689688742, 37893184136, 38096071303, 38298350216, 38500020849, 38701083175, 38901537168, 39101382801, 39300620048,
  39499248883, 39697269280, 39894681213, 40091484656, 40287679583, 40483265969, 40678243788, 40872613016, 41066373627, 41259525596,
  41452068898, 41644003508, 41835329402, 42026046555, 42216154943, 42405654543, 42594545330, 42782827280, 42970500370, 43157564576,
  43344019876, 43529866246, 43715103663, 43899732105, 44083751550, 44267161975, 44449963358, 44632155678, 44813738913, 44994713041,
  45175078042, 45354833894, 45533980577, 45712518070, 45890446354, 46067765408, 46244475213, 46420575749, 46596066997, 46770948938,
  46945221554, 47118884826, 47291938736, 47464383266, 47636218398, 47807444115, 47978060400, 48148067236, 48317464607, 48486252497,
  48654430889, 48821999768, 48988959119, 49155308926, 49321049175, 49486179851, 49650700941, 49814612430, 49977914304, 50140606551,
  50302689157, 50464162110, 50625025397, 50785279006, 50944922926, 51103957144, 51262381650, 51420196433, 51577401482, 51733996787,
  51889982337, 52045358123, 52200124136, 52354280366, 52507826805, 52660763444, 52813090274, 52964807288, 53115914478, 53266411836,
  53416299355, 53565577028, 53714244848, 53862302809, 54009750904, 54156589128, 54302817474, 54448435937, 54593444512, 54737843194,
  54881631977, 55024810857, 55167379830, 55309338891, 55450688036, 55591427261, 55731556561, 55871075934, 56009985375, 56148284881,
  56285974449, 56423054076, 56559523758, 56695383492, 56830633275, 56965273104, 57099302976, 57232722888, 57365532837, 57497732821,
  57629322836, 57760302879, 57890672947, 58020433036, 58149583144, 58278123267, 58406053401, 58533373543, 58660083688, 58786183833,
  58911673973, 59036554103, 59160824218, 59284484313, 59407534383, 59529974421, 59651804421, 59773024376, 59893634279, 60013634121,
  60133023894, 60251803590, 60369973198, 60487532708, 60604482109, 60720821389, 60836550535, 60951669535, 61066178375, 61180077041,
  61293365518, 61406043792, 61518111848, 61629569671, 61740417245, 61850654555, 61960281585, 62069298319, 62177704742, 62285500838,
  62392686591, 62499261986, 62605227008, 62710581641, 62815325871, 62919459683, 63022983062, 63125895994, 63228198466, 63329890464,
  63430971975, 63531442986, 63631303486, 63730553463, 63829192906, 63927221804, 64024640148, 64121447928, 64217645136, 64313231763,
  64408207802, 64502573247, 64596328091, 64689472328, 64782005955, 64873928967, 64965241361, 65055943134, 65146034285, 65235514813,
  65324384718, 65412644001, 65500292663, 65587330706, 65673758134, 65759574951, 65844781162, 65929376772, 66013361788, 66096736217,
  66179500068, 66261653350, 66343196072, 66424128246, 66504449883, 66584160996, 66663261599, 66741751705, 66819631330, 66896900489,
  66973559200, 67049607480, 67125045347, 67199872821, 67274089922, 67347696670, 67420693087, 67493079196, 67564855020, 67636020582,
  67706575908, 67776521022, 67845855951, 67914580721, 67982695360, 68050199897, 68117094359, 68183378777, 68249053180, 68314117600,
  68378572067, 68442416614, 68505651273, 68568276077, 68630291060, 68691696256, 68752491699, 68812677424, 68872253466, 68931219861,
  68989576645, 69047323854, 69104461525, 69160989695, 69216908400, 69272217678, 69326917566, 69381008101, 69434489320, 69487361261,
  69539623961, 69591277457, 69642321787, 69692756987, 69742583095, 69791800146, 69840408177, 69888407224, 69935797322, 69982578506,
  70028750810, 70074314269, 70119268915, 70163614782, 70207351901, 70250480303, 70293000018, 70334911076, 70376213505, 70416907332,
  70456992583, 70496469283, 70535337456, 70573597124, 70611248308, 70648291028, 70684725301, 70720551144, 70755768571, 70790377595,
  70824378226, 70857770473, 70890554343, 70922729840, 70954296967, 70985255723, 71015606105, 71045348108, 71074481723, 71103006939,
  71130923743, 71158232117, 71184932040, 71211023489, 71236506436, 71261380850, 71285646696, 71309303934, 71332352521, 71354792410,
  71376623547, 71397845875, 71418459332, 71438463850, 71457859355, 71476645768, 71494823004, 71512390970, 71529349567, 71545698689,
  71561438222, 71576568043, 71591088021, 71604998016, 71618297895, 71630987537, 71643066830, 71654535675, 71665393981, 71675641666,
  71685278655, 71694304883, 71702720291, 71710524829, 71717718454, 71724301131, 71730272831, 71735633533, 71740383224, 71744521896,
  71748049548, 71750966186, 71753271822, 71754966474, 71756050167, 71756522930, 71756384800, 71755635818, 71754276031, 71752305493,
  71749724262, 71746532402, 71742729981, 71738317072, 71733293753, 71727660106, 71721416217, 71714562176, 71707098078, 71699024021,
  71690340107, 71681046442, 71671143135, 71660630298, 71649508048, 71637776503, 71625435786, 71612486021, 71598927336, 71584759861,
  71569983730, 71554599079, 71538606044, 71522004764, 71504795380, 71486978035, 71468552873, 71449520040, 71429879684, 71409631953,
  71388776997, 71367314966, 71345246012, 71322570286, 71299287942, 71275399133, 71250904012, 71225802733, 71200095449, 71173782314,
  71146863481, 71119339103, 71091209332, 71062474319, 71033134216, 71003189172, 70972639337, 70941484858, 70909725881, 70877362551,
  70844395011, 70810823402, 70776647864, 70741868533, 70706485548, 70670499050, 70633909177, 70596716065, 70558919845, 70520520646,
  70481518593, 70441913807, 70401706405, 70360896503, 70319484212, 70277469640, 70234852889, 70191634056, 70147813233, 70103390507,
  70058365960, 70012739668, 69966511702, 69919682126, 69872250998, 69824218372, 69775584292, 69726348799, 69676511925, 69626073697,
  69575034135, 69523393252, 69471151053, 69418307535, 69364862685, 69310816484, 69256168903, 69200919905, 69145069442, 69088617458,
  69031563886, 68973908650, 68915651663, 68856792828, 68797332037, 68737269172, 68676604102, 68615336684, 68553466763, 68490994171,
  68427918727, 68364240237, 68299958494, 68235073274, 68169584341, 68103491443, 68036794313, 67969492666, 67901586203, 67833074605,
  67763957538, 67694234647, 67623905560, 67552969885, 67481427208, 67409277097, 67336519097, 67263152729, 67189177492, 67114592860,
  67039398281, 66963593176, 66887176939, 66810148933, 66732508493, 66654254921, 66575387485, 66495905419, 66415807919, 66335094142,
  66253763202, 66171814171, 66089246072, 66006057879, 65922248511, 65837816830, 65752761634, 65667081652, 65580775537, 65493841858,
  65406279089, 65318085594, 65229259607, 65139802567, 65049715895, 64959001355, 64867660861, 64775695761, 64683107384, 64589897015,
  64496065946, 64401615450, 64306546783, 64210861181, 64114559836, 64017643947, 63920114695, 63821973243, 63723220734, 63623858266,
  63523886893, 63423307703, 63322121819, 63220330237, 63117933907, 63014933870, 62911331121, 62807126664, 62702321624, 62596916909,
  62490913381, 62384311910, 62277113406, 62169318700, 62060928606, 61951943917, 61842365407, 61732193832, 61621429957, 61510074528,
  61398128241, 61285591772, 61172465809, 61058751020, 60944448115, 60829557721, 60714080351, 60598016560, 60481366884, 60364132389,
  60246313109, 60127909551, 60008922200, 59889351521, 59769197958, 59648461933, 59527143849, 59405244085, 59282762965, 59159700827,
  59036057986, 58911834736, 58787031348, 58661648070, 58535685093, 58409142621, 58282020836, 58154319895, 58026039933, 57897181024,
  57767743255, 57637726691, 57507131371, 57375957311, 57244204502, 57111872909, 56978962472, 56845473066, 56711404581, 56576756880,
  56441529800, 56305723152, 56169336719, 56032370773, 55894825987, 55756701963, 55617998363, 55478714730, 55338850577, 55198405480,
  55057378891, 54915770232, 54773579452, 54630805906, 54487448916, 54343507771, 54198981726, 54053870002, 53908171785, 53761886326,
  53615012740, 53467550103, 53319497455, 53170853903, 53021618408, 52871789891, 52721367343, 52570349603, 52418735804, 52266524810,
  52113715326, 51960306009, 51806295472, 51651682279, 51496465068, 51340642303, 51184212396, 51027173707, 50869524541, 50711263280,
  50552388114, 50392897176, 50232788537, 50072060406, 49910710833, 49748737494, 49586138317, 49422911086, 49259053379, 49094562942,
  48929437180, 48763673720, 48597269766, 48430222663, 48262529602, 48094187668, 47925193869, 47755545088, 47585238077, 47414269494,
  47242635879, 47070333647, 46897359094, 46723708349, 46549377538, 46374362485, 46198658850, 46022262122, 45845167605, 45667370406,
  45488865426, 45309647339, 45129710583, 44949049338, 44767657573, 44585528870, 44402656483, 44219033310, 44034651859, 43849504205,
  43663581948, 43476876156, 43289377325, 43101075234, 42911958890, 42722016405, 42531234841, 42339600018, 42147096230, 41953705889,
  41759408996, 41564181483, 41368566169, 41172561314, 40976226757, 40779589744, 40582555854, 40385123284, 40187285945, 39989046262,
  39790402376, 39591352407, 39391894454, 39192022210, 38991738126, 38791040241, 38589926574, 38388395123, 38186439342, 37984052602,
  37781241945, 37578014498, 37374349650, 37170240542, 36965703721, 36760732296, 36555328806, 36349514940, 36143254923, 35936541611,
  35729377496, 35521770005, 35313706933, 35105185850, 34896204288, 34686759769, 34476849773, 34266476855, 34055638465, 33844326850,
  33632539354, 33420278565, 33207541795, 32994336963, 32780650688, 32566463982, 32351784785, 32136610212, 31921030957, 31704872716,
  31488215772, 31271057110, 31053393675, 30835222368, 30616540048, 30397343530, 30177629585, 29957389035, 29736624463, 29515332498,
  29293509719, 29071152656, 28848257785, 28624815340, 28400827891, 28176291752, 27951203194, 27725558404, 27499347057, 27272571708,
  27045228388, 26817313038, 26588821545, 26359749729, 26130093342, 25899848064, 25669002576, 25437559346, 25205513831, 24972861407,
  24739597369, 24505716930, 24271302991, 24036423925, 23800898388, 23564735986, 23327916434, 23090434227, 22852299145, 22613490094,
  22374001273, 22133921794, 21893150456, 21651681072, 21409507359, 21166622872, 20923021048, 20678695202, 20433655623, 20187878141,
  19941355626, 19694080753, 19446064067, 19197279880, 18947720392, 18697396302, 18446280662, 18194422654, 17941775409, 17688310660,
  17434019391, 17178892312, 16922919914, 16666113295, 16408441531, 16149894327, 15890461128, 15630131040, 15368915359, 15106780055,
  14843713256, 14579702756, 14314770280, 14048886660, 13781986493, 13514110308, 13245231612, 12975313268, 12704381113, 12432374963,
  12159330217, 11885172453, 11609922845, 11333552572, 11056040781, 10777371530, 10497520511, 10216462210, 9934177693, 9650643284,
  9365834440, 9079727390, 8792289775, 8503517504, 8213355191, 7921770945, 7628731142, 7334199976, 7038139175, 6740508873,
  6441265423, 6140363297, 5837753044, 5533393091, 5227211434, 4919146117, 4609129932, 4297089153, 3982942854, 3666602334,
  3347968707, 3026936021, 2703372704, 2377137194, 2048066622, 1715970378, 1380624510, 1041755208, 699027112, 352012594,
  0]

private def c170_out : List Nat :=
[0, 293119080, 585637670, 877555740, 1168873260, 1459590201, 1749706534, 2039222229, 2328137256, 2616451586,
  2904165190, 3191278039, 3477790104, 3763701355, 4049011764, 4333721301, 4617829938, 4901337646, 5184244396, 5466550160,
  5748254909, 6029358615, 6309861249, 6589762783, 6869063189, 7147762439, 7425860504, 7703357356, 7980252968, 8256547312,
  8532240359, 8807332083, 9081822455, 9355711448, 9628999035, 9901685188, 10173769880, 10445253083, 10716134771, 10986414917,
  11256093493, 11525170473, 11793645830, 12061519538, 12328791570, 12595461899, 12861530499, 13126997344, 13391862408, 13656125664,
  13919787087, 14182846651, 14445304329, 14707160097, 14968413928, 15229065797, 15489115679, 15748563549, 16007409381, 16265653151,
  16523294833, 16780334402, 17036771834, 17292607104, 17547840188, 17802471061, 18056499699, 18309926078, 18562750174, 18814971963,
  19066591421, 19317608524, 19568023249, 19817835572, 20067045470, 20315652920, 20563657898, 20811060381, 21057860347, 21304057773,
  21549652636, 21794644914, 22039034584, 22282821624, 22526006012, 22768587725, 23010566742, 23251943041, 23492716600, 23732887398,
  23972455413, 24211420624, 24449783010, 24687542550, 24924699222, 25161253006, 25397203881, 25632551827, 25867296823, 26101438848,
  26334977883, 26567913907, 26800246900, 27031976842, 27263103713, 27493627494, 27723548165, 27952865707, 28181580100, 28409691324,
  28637199361, 28864104191, 29090405796, 29316104156, 29541199252, 29765691066, 29989579579, 30212864773, 30435546629, 30657625128,
  30879100253, 31099971984, 31320240304, 31539905194, 31758966637, 31977424614, 32195279107, 32412530098, 32629177569, 32845221502,
  33060661879, 33275498682, 33489731894, 33703361496, 33916387471, 34128809800, 34340628466, 34551843452, 34762454739, 34972462310,
  35181866146, 35390666231, 35598862546, 35806455074, 36013443797, 36219828697, 36425609757, 36630786959, 36835360285, 37039329718,
  37242695240, 37445456834, 37647614482, 37849168167, 38050117871, 38250463577, 38450205268, 38649342926, 38847876534, 39045806074,
  39243131530, 39439852884, 39635970119, 39831483218, 40026392165, 40220696942, 40414397532, 40607493919, 40799986086, 40991874017,
  41183157695, 41373837104, 41563912227, 41753383049, 41942249553, 42130511723, 42318169543, 42505222997, 42691672070, 42877516747,
  43062757012, 43247392849, 43431424244, 43614851181, 43797673646, 43979891624, 44161505101, 44342514062, 44522918493, 44702718379,
  44881913707, 45060504464, 45238490635, 45415872207, 45592649167, 45768821503, 45944389201, 46119352248, 46293710633, 46467464342,
  46640613364, 46813157687, 46985097300, 47156432191, 47327162349, 47497287763, 47666808422, 47835724315, 48004035432, 48171741763,
  48338843299, 48505340029, 48671231944, 48836519035, 49001201293, 49165278709, 49328751275, 49491618983, 49653881824, 49815539791,
  49976592876, 50137041072, 50296884372, 50456122769, 50614756256, 50772784828, 50930208478, 51087027200, 51243240988, 51398849837,
  51553853742, 51708252699, 51862046702, 52015235747, 52167819830, 52319798946, 52471173092, 52621942265, 52772106460, 52921665675,
  53070619907, 53218969153, 53366713411, 53513852678, 53660386952, 53806316231, 53951640513, 54096359796, 54240474079, 54383983361,
  54526887640, 54669186915, 54810881186, 54951970451, 55092454710, 55232333962, 55371608207, 55510277445, 55648341675, 55785800896,
  55922655109, 56058904313, 56194548509, 56329587696, 56464021874, 56597851042, 56731075201, 56863694350, 56995708490, 57127117619,
  57257921738, 57388120846, 57517714942, 57646704025, 57775088095, 57902867150, 58030041189, 58156610211, 58282574214, 58407933195,
  58532687152, 58656836083, 58780379984, 58903318852, 59025652684, 59147381475, 59268505220, 59389023914, 59508937551, 59628246125,
  59746949629, 59865048055, 59982541395, 60099429640, 60215712780, 60331390804, 60446463701, 60560931460, 60674794067, 60788051510,
  60900703775, 61012750849, 61124192717, 61235029365, 61345260779, 61454886943, 61563907843, 61672323463, 61780133789, 61887338805,
  61993938495, 62099932845, 62205321840, 62310105465, 62414283705, 62517856545, 62620823971, 62723185969, 62824942525, 62926093626,
  63026639259, 63126579411, 63225914069, 63324643222, 63422766859, 63520284968, 63617197539, 63713504562, 63809206028, 63904301929,
  63998792256, 64092677001, 64185956158, 64278629720, 64370697682, 64462160039, 64553016786, 64643267920, 64732913439, 64821953340,
  64910387621, 64998216283, 65085439325, 65172056749, 65258068556, 65343474748, 65428275329, 65512470303, 65596059675, 65679043450,
  65761421635, 65843194237, 65924361264, 66004922726, 66084878631, 66164228991, 66242973816, 66321113119, 66398646912, 66475575209,
  66551898025, 66627615375, 66702727274, 66777233740, 66851134790, 66924430442, 66997120715, 67069205629, 67140685204, 67211559462,
  67281828424, 67351492112, 67420550550, 67489003761, 67556851770, 67624094602, 67690732282, 67756764837, 67822192294, 67887014680,
  67951232023, 68014844351, 68077851694, 68140254081, 68202051542, 68263244107, 68323831807, 68383814674, 68443192739, 68501966033,
  68560134589, 68617698440, 68674657617, 68731012154, 68786762084, 68841907439, 68896448253, 68950384559, 69003716390, 69056443779,
  69108566759, 69160085363, 69210999623, 69261309572, 69311015243, 69360116667, 69408613876, 69456506901, 69503795773, 69550480522,
  69596561178, 69642037770, 69686910327, 69731178876, 69774843444, 69817904057, 69860360740, 69902213518, 69943462414, 69984107450,
  70024148647, 70063586024, 70102419601, 70140649394, 70178275419, 70215297689, 70251716218, 70287531016, 70322742092, 70357349454,
  70391353106, 70424753052, 70457549292, 70489741826, 70521330650, 70552315758, 70582697141, 70612474788, 70641648685, 70670218815,
  70698185158, 70725547691, 70752306388, 70778461218, 70804012148, 70828959141, 70853302155, 70877041146, 70900176063, 70922706853,
  70944633456, 70965955810, 70986673845, 71006787487, 71026296656, 71045201267, 71063501227, 71081196438, 71098286795, 71114772185,
  71130652487, 71145927572, 71160597302, 71174661530, 71188120117, 71200972935, 71213219865, 71224860802, 71235895647, 71246324312,
  71256146715, 71265362782, 71273972448, 71281975656, 71289372355, 71296162502, 71302346062, 71307923005, 71312893310, 71317256963,
  71321013954, 71324164282, 71326707950, 71328644970, 71329975357, 71330699133, 71330816326, 71330326970, 71329231103, 71327528771,
  71325220024, 71322304916, 71318783508, 71314655865, 71309922055, 71304582152, 71298636234, 71292084382, 71284926682, 71277163224,
  71268794101, 71259819410, 71250239250, 71240053726, 71229262944, 71217867015, 71205866052, 71193260170, 71180049488, 71166234126,
  71151814210, 71136789866, 71121161222, 71104928407, 71088091552, 71070650791, 71052606259, 71033958093, 71014706431, 70994851411,
  70974393174, 70953331861, 70931667614, 70909400575, 70886530887, 70863058694, 70838984140, 70814307369, 70789028524, 70763147750,
  70736665190, 70709580986, 70681895282, 70653608219, 70624719938, 70595230580, 70565140283, 70534449185, 70503157423, 70471265131,
  70438772442, 70405679488, 70371986398, 70337693299, 70302800320, 70267307591, 70231215241, 70194523395, 70157232175, 70119341700,
  70080852084, 70041763438, 70002075869, 69961789483, 69920904382, 69879420663, 69837338418, 69794657734, 69751378692, 69707501370,
  69663025840, 69617952167, 69572280412, 69526010629, 69479142867, 69431677167, 69383613566, 69334952092, 69285692768, 69235835611,
  69185380632, 69134327833, 69082677208, 69030428744, 68977582418, 68924138201, 68870096054, 68815455929, 68760217769, 68704381506,
  68647947065, 68590914359, 68533283291, 68475053753, 68416225627, 68356798785, 68296773086, 68236148377, 68174924492, 68113101253,
  68050678470, 67987655938, 67924033440, 67859810742, 67794987598, 67729563746, 67663538907, 67596912788, 67529685079, 67461855452,
  67393423561, 67324389043, 67254751514, 67184510573, 67113665796, 67042216741, 66970162942, 66897503911, 66824239137, 66750368083,
  66675890187, 66600804861, 66525111488, 66448809423, 66371897989, 66294376478, 66216244150, 66137500227, 66058143896, 65978174303,
  65897590554, 65816391710, 65734576784, 65652144741, 65569094490, 65485424882, 65401134706, 65316222681, 65230687451, 65144527574,
  65057741514, 64970327627, 64882284136, 64793612463, 64704314013, 64614390532, 64523843918, 64432675502, 64340886597, 64248478471,
  64155452400, 64061809642, 63967551435, 63872679000, 63777193513, 63681096157, 63584388098, 63487070482, 63389144437, 63290611046,
  63191471347, 63091726413, 62991377352, 62890425145, 62788870726, 62686715122, 62583959313, 62480604288, 62376651158, 62272100816,
  62166954109, 62061211894, 61954875065, 61847944440, 61740420818, 61632304978, 61523597681, 61414299668, 61304411690, 61193934480,
  61082868720, 60971215073, 60858974213, 60746146795, 60632733515, 60518734988, 60404151712, 60288984230, 60173233065, 60056899270,
  59939982866, 59822484347, 59704404185, 59585742833, 59466500722, 59346678263, 59226275844, 59105293834, 58983732544, 58861592299,
  58738873402, 58615576135, 58491700757, 58367247505, 58242216557, 58116608106, 57990422321, 57863659349, 57736319313, 57608402275,
  57479908311, 57350837474, 57221189793, 57090965271, 56960163888, 56828785599, 56696830333, 56564297954, 56431188340, 56297501344,
  56163236792, 56028394484, 55892974193, 55756976180, 55620401107, 55483248567, 55345518209, 55207209568, 55068322146, 54928855508,
  54788809097, 54648182324, 54506975129, 54365186857, 54222816819, 54079864294, 53936328528, 53792208732, 53647504082, 53502213821,
  53356337052, 53209872843, 53062820224, 52915178292, 52766946000, 52618122259, 52468706051, 52318696205, 52168091846, 52016891828,
  51865094847, 51712699552, 51559704546, 51406108385, 51251909697, 51097106938, 50941698511, 50785682767, 50629058003, 50471822592,
  50313974717, 50155512501, 49996434006, 49836737435, 49676420828, 49515481853, 49353918429, 49191728332, 49028909134, 48865458571,
  48701374039, 48536653159, 48371293126, 48205291278, 48038644797, 47871350761, 47703406171, 47534807901, 47365552695, 47195637205,
  47025057962, 46853811374, 46681893730, 46509301151, 46336029755, 46162075360, 45987433618, 45812100011, 45636069835, 45459338191,
  45281899972, 45103749845, 44924882241, 44745291333, 44564971083, 44383915066, 44202116529, 44019568365, 43836263073, 43652192722,
  43467348905, 43281722683, 43095304546, 42908084266, 42720050843, 42531192384, 42341495943, 42150947335, 41959530846, 41767228882,
  41574021438, 41379884440, 41185359641, 40990445301, 40795201259, 40599654761, 40403711386, 40207369331, 40010622507, 39813473339,
  39615919968, 39417960514, 39219593076, 39020811347, 38821617778, 38622010408, 38421987256, 38221546320, 38020681054, 37819384829,
  37617664687, 37415527755, 37212953422, 37009934829, 36806488523, 36602607613, 36398294638, 36193571288, 35988401786, 35782778989,
  35576705389, 35370188413, 35163215856, 34955785288, 34747894241, 34539540237, 34330720756, 34121438353, 33911690478, 33701469378,
  33490772397, 33279602123, 33067955868, 32855841551, 32643245791, 32430149600, 32216560918, 32002476860, 31787988120, 31572920394,
  31357353965, 31141285818, 30924712898, 30707632106, 30490040301, 30271934298, 30053310868, 29834160833, 29614486776, 29394285326,
  29173553062, 28952286514, 28730482158, 28508130229, 28285233295, 28061787671, 27837789628, 27613235353, 27388114521, 27162429687,
  26936176882, 26709352047, 26481951069, 26253969768, 26025403896, 25796249133, 25566494160, 25336141445, 25105186445, 24873624536,
  24641451013, 24408661089, 24175337666, 23941549115, 23707114093, 23472042206, 23236313169, 22999921477, 22762876910, 22525158374,
  22286760069, 22047771105, 21808090282, 21567711413, 21326628215, 21084834243, 20842322934, 20599087603, 20355138539, 20110451572,
  19865019572, 19618835214, 19371909043, 19124215371, 18875746398, 18626512823, 18376487698, 18125720205, 17874163475, 17621789241,
  17368588487, 17114551923, 16859670040, 16603953936, 16347372687, 16089915998, 15831573314, 15572333741, 15312208575, 15051163786,
  14789187502, 14526267517, 14262425556, 13997632451, 13731822799, 13465037130, 13197248949, 12928421120, 12658579480, 12387663845,
  12115709614, 11842642365, 11568483272, 11293203514, 11016782238, 10739203502, 10460442998, 10180475212, 9899281210, 9616837316,
  9333118987, 9048102452, 8761755352, 8474073596, 8185001798, 7894508067, 7602558779, 7309118128, 7014147842, 6717608056,
  6419455122, 6119643511, 5818123773, 5514854335, 5209763193, 4902788391, 4593862721, 4282912457, 3969856673, 3654606668,
  3337063556, 3017121385, 2694648583, 2369503589, 2041523532, 1710517803, 1376262450, 1038483663, 696846082, 350922079,
  0]

private def c171_out : List Nat :=
[0, 290275859, 579955739, 869039625, 1157527503, 1445419360, 1732715181, 2019414952, 2305518658, 2591026286,
  2875937822, 3160253252, 3443972562, 3727095739, 4009622768, 4291553635, 4572888327, 4853626830, 5133769130, 5413315213,
  5692265066, 5970618675, 6248376026, 6525537106, 6802101901, 7078070398, 7353442583, 7628218442, 7902397963, 8175981132,
  8448967935, 8721358359, 8993152391, 9264350018, 9534951226, 9804956002, 10074364333, 10343176207, 10611391610, 10879010529,
  11146032951, 11412458863, 11678288252, 11943521106, 12208157412, 12472197157, 12735640328, 12998486913, 13260736899, 13522390274,
  13783447026, 14043907142, 14303770609, 14563037416, 14821707550, 15079780999, 15337257751, 15594137794, 15850421116, 16106107705,
  16361197549, 16615690636, 16869586955, 17122886493, 17375589240, 17627695183, 17879204312, 18130116615, 18380432080, 18630150696,
  18879272452, 19127797337, 19375725340, 19623056450, 19869790655, 20115927945, 20361468309, 20606411737, 20850758217, 21094507740,
  21337660294, 21580215869, 21822174455, 22063536041, 22304300617, 22544468173, 22784038699, 23023012185, 23261388621, 23499167996,
  23736350301, 23972935526, 24208923662, 24444314699, 24679108627, 24913305436, 25146905117, 25379907661, 25612313058, 25844121299,
  26075332375, 26305946277, 26535962995, 26765382520, 26994204844, 27222429957, 27450057850, 27677088515, 27903521942, 28129358123,
  28354597048, 28579238709, 28803283098, 29026730205, 29249580022, 29471832540, 29693487750, 29914545644, 30135006213, 30354869448,
  30574135341, 30792803883, 31010875065, 31228348879, 31445225315, 31661504365, 31877186021, 32092270273, 32306757113, 32520646531,
  32733938519, 32946633068, 33158730169, 33370229812, 33581131989, 33791436691, 34001143908, 34210253631, 34418765852, 34626680560,
  34833997747, 35040717403, 35246839519, 35452364086, 35657291094, 35861620533, 36065352394, 36268486668, 36471023345, 36672962416,
  36874303871, 37075047701, 37275193896, 37474742446, 37673693342, 37872046574, 38069802133, 38266960009, 38463520192, 38659482673,
  38854847443, 39049614491, 39243783809, 39437355387, 39630329215, 39822705284, 40014483585, 40205664108, 40396246844, 40586231784,
  40775618918, 40964408238, 41152599734, 41340193397, 41527189219, 41713587190, 41899387302, 42084589546, 42269193913, 42453200395,
  42636608983, 42819419669, 43001632445, 43183247303, 43364264234, 43544683231, 43724504286, 43903727391, 44082352538, 44260379720,
  44437808930, 44614640161, 44790873405, 44966508656, 45141545906, 45315985150, 45489826380, 45663069591, 45835714776, 46007761929,
  46179211044, 46350062116, 46520315139, 46689970107, 46859027016, 47027485860, 47195346634, 47362609334, 47529273956, 47695340495,
  47860808946, 48025679306, 48189951571, 48353625737, 48516701801, 48679179760, 48841059611, 49002341351, 49163024977, 49323110486,
  49482597876, 49641487145, 49799778292, 49957471314, 50114566210, 50271062978, 50426961617, 50582262126, 50736964504, 50891068751,
  51044574866, 51197482848, 51349792697, 51501504414, 51652617998, 51803133450, 51953050770, 52102369958, 52251091016, 52399213944,
  52546738743, 52693665414, 52839993958, 52985724377, 53130856672, 53275390845, 53419326897, 53562664830, 53705404646, 53847546347,
  53989089934, 54130035410, 54270382776, 54410132035, 54549283189, 54687836239, 54825791188, 54963148038, 55099906791, 55236067449,
  55371630014, 55506594488, 55640960872, 55774729169, 55907899380, 56040471506, 56172445549, 56303821510, 56434599390, 56564779190,
  56694360911, 56823344553, 56951730116, 57079517600, 57206707005, 57333298330, 57459291574, 57584686736, 57709483814, 57833682805,
  57957283707, 58080286517, 58202691231, 58324497845, 58445706354, 58566316753, 58686329036, 58805743196, 58924559225, 59042777116,
  59160396859, 59277418444, 59393841861, 59509667098, 59624894144, 59739522986, 59853553611, 59966986006, 60079820158, 60192056052,
  60303693674, 60414733009, 60525174043, 60635016761, 60744261148, 60852907188, 60960954867, 61068404169, 61175255080, 61281507584,
  61387161666, 61492217312, 61596674507, 61700533237, 61803793487, 61906455244, 62008518494, 62109983223, 62210849419, 62311117069,
  62410786162, 62509856685, 62608328627, 62706201978, 62803476727, 62900152865, 62996230382, 63091709269, 63186589519, 63280871124,
  63374554077, 63467638372, 63560124003, 63652010965, 63743299253, 63833988864, 63924079795, 64013572044, 64102465609, 64190760489,
  64278456684, 64365554194, 64452053021, 64537953167, 64623254634, 64707957426, 64792061546, 64875567000, 64958473794, 65040781934,
  65122491427, 65203602281, 65284114505, 65364028108, 65443343100, 65522059492, 65600177296, 65677696524, 65754617189, 65830939304,
  65906662885, 65981787946, 66056314503, 66130242573, 66203572172, 66276303319, 66348436032, 66419970330, 66490906233, 66561243761,
  66630982934, 66700123775, 66768666305, 66836610547, 66903956523, 66970704258, 67036853776, 67102405101, 67167358259, 67231713275,
  67295470175, 67358628985, 67421189733, 67483152445, 67544517149, 67605283873, 67665452644, 67725023491, 67783996442, 67842371526,
  67900148772, 67957328208, 68013909863, 68069893766, 68125279946, 68180068432, 68234259252, 68287852435, 68340848010, 68393246004,
  68445046446, 68496249363, 68546854782, 68596862730, 68646273234, 68695086320, 68743302013, 68790920338, 68837941319, 68884364979,
  68930191342, 68975420429, 69020052261, 69064086858, 69107524239, 69150364423, 69192607426, 69234253264, 69275301951, 69315753501,
  69355607925, 69394865234, 69433525436, 69471588538, 69509054546, 69545923463, 69582195291, 69617870029, 69652947675, 69687428225,
  69721311672, 69754598006, 69787287217, 69819379290, 69850874208, 69881771951, 69912072497, 69941775821, 69970881893, 69999390682,
  70027302152, 70054616264, 70081332975, 70107452239, 70132974004, 70157898216, 70182224815, 70205953736, 70229084911, 70251618265,
  70273553719, 70294891188, 70315630581, 70335771800, 70355314742, 70374259297, 70392605346, 70410352764, 70427501417, 70444051163,
  70460001849, 70475353333, 70490105480, 70504258165, 70517811273, 70530764701, 70543118353, 70554872143, 70566025991, 70576579826,
  70586533583, 70595887206, 70604640645, 70612793857, 70620346807, 70627299466, 70633651811, 70639403827, 70644555504, 70649106838,
  70653057832, 70656408495, 70659158841, 70661308889, 70662858664, 70663808196, 70664157521, 70663906681, 70663055723, 70661604697,
  70659553660, 70656902671, 70653651795, 70649801101, 70645350662, 70640300554, 70634650857, 70628401654, 70621553034, 70614105087,
  70606057907, 70597411591, 70588166240, 70578321957, 70567878848, 70556837022, 70545196589, 70532957663, 70520120362, 70506684804,
  70492651109, 70478019398, 70462789794, 70446962423, 70430537411, 70413514886, 70395894977, 70377677814, 70358863528, 70339452251,
  70319444116, 70298839256, 70277637805, 70255839896, 70233445664, 70210455242, 70186868765, 70162686366, 70137908179, 70112534336,
  70086564970, 70060000212, 70032840193, 70005085042, 69976734887, 69947789856, 69918250074, 69888115665, 69857386751, 69826063453,
  69794145889, 69761634175, 69728528428, 69694828768, 69660535312, 69625648173, 69590167463, 69554093287, 69517425750, 69480164951,
  69442310985, 69403863947, 69364823927, 69325191010, 69284965276, 69244146801, 69202735655, 69160731904, 69118135607, 69074946819,
  69031165589, 68986791959, 68941825966, 68896267641, 68850117008, 68803374084, 68756038880, 68708111402, 68659591648, 68610479610,
  68560775270, 68510478603, 68459589577, 68408108149, 68356034270, 68303367880, 68250108911, 68196257285, 68141812915, 68086775703,
  68031145541, 67974922310, 67918105882, 67860696118, 67802692866, 67744095962, 67684905231, 67625120485, 67564741522, 67503768128,
  67442200075, 67380037120, 67317279006, 67253925462, 67189976201, 67125430919, 67060289297, 66994550998, 66928215667, 66861282932,
  66793752402, 66725623665, 66656896291, 66587569828, 66517643804, 66447117722, 66375991064, 66304263287, 66231933821, 66159002071,
  66085467414, 66011329198, 65936586741, 65861239330, 65785286219, 65708726626, 65631559732, 65553784680, 65475400572, 65396406466,
  65316801372, 65236584253, 65155754016, 65074309512, 64992249528, 64909572784, 64826277925, 64742363511, 64657828009, 64572669779,
  64486887050, 64400481216, 64313453653, 64225805718, 64137539112, 64048655684, 63959156720, 63869043488, 63778317214, 63686979129,
  63595030448, 63502472366, 63409306062, 63315532670, 63221153331, 63126169169, 63030581290, 62934390780, 62837598683, 62740205996,
  62642213753, 62543623022, 62444434746, 62344649821, 62244269234, 62143293928, 62041724854, 61939563084, 61836809475, 61733464838,
  61629529992, 61525005796, 61419893033, 61314192466, 61207904839, 61101030878, 60993571290, 60885526793, 60776898085, 60667685815,
  60557890613, 60447513120, 60336553958, 60225013791, 60112893201, 60000192656, 59886912667, 59773053727, 59658616854, 59543602042,
  59428009755, 59311840435, 59195094505, 59077772367, 58959874403, 58841400972, 58722352414, 58602729013, 58482531066, 58361758849,
  58240412616, 58118492600, 57995999010, 57872931999, 57749291733, 57625078356, 57500291988, 57374932728, 57249000612, 57122495693,
  56995417998, 56867767532, 56739544276, 56610748185, 56481379191, 56351437200, 56220922053, 56089833606, 55958171690, 55825936109,
  55693126641, 55559743038, 55425785537, 55291254774, 55156150322, 55020471810, 54884218753, 54747390636, 54609987003, 54472007279,
  54333450858, 54194317658, 54054607005, 53914318195, 53773450490, 53632003118, 53489975275, 53347366121, 53204174881, 53060400645,
  52916042465, 52771099356, 52625570400, 52479454535, 52332750660, 52185457741, 52037574595, 51889100332, 51740033793, 51590373661,
  51440118574, 51289267123, 51137817853, 50985769381, 50833120152, 50679868559, 50526012944, 50371551594, 50216482873, 50060804955,
  49904515954, 49747613926, 49590097064, 49431963401, 49273210600, 49113836573, 48953839091, 48793215720, 48631964191, 48470081897,
  48307566453, 48144415053, 47980625031, 47816193568, 47651117739, 47485394544, 47319020858, 47151993425, 46984308897, 46815963807,
  46646954565, 46477277464, 46306928628, 46135904180, 45964199942, 45791811574, 45618734565, 45444964221, 45270495651, 45095323760,
  44919443227, 44742848497, 44565533757, 44387492985, 44208719774, 44029207392, 43848948753, 43667936381, 43486162371, 43303618345,
  43120295396, 42936184050, 42751274119, 42565554645, 42379013784, 42191638644, 42003415101, 41814327512, 41624358363, 41433487743,
  41241691696, 41049509579, 40856939661, 40663980202, 40470691041, 40277099424, 40083110930, 39888723756, 39693931813, 39498737526,
  39303139036, 39107134463, 38910721906, 38713895058, 38516656370, 38319003881, 38120935610, 37922449555, 37723539170, 37524197826,
  37324432565, 37124250514, 36923631062, 36722567350, 36521075925, 36319149896, 36116791802, 35914023332, 35710808711, 35507140795,
  35303022076, 35098459981, 34893442305, 34687966618, 34482030452, 34275631329, 34068766729, 33861439207, 33653646213, 33445379994,
  33236637894, 33027422501, 32817731126, 32607571690, 32396930811, 32185789501, 31974155699, 31762026522, 31549492663, 31336379818,
  31122768270, 30908655004, 30694036965, 30478911054, 30263274130, 30047123008, 29830454459, 29613259304, 29395540128, 29177293559,
  28958516176, 28739204509, 28519355034, 28298957985, 28078015932, 27856525189, 27634482027, 27411882633, 27188716682, 26964986729,
  26740688805, 26515818850, 26290372752, 26064346332, 25837735341, 25610535459, 25382735367, 25154337533, 24925337414, 24695730386,
  24465511744, 24234676701, 24003308158, 23771474488, 23538994347, 23305877341, 23072103185, 22837666373, 22602576687, 22366813031,
  22130369606, 21893335522, 21655609580, 21417185592, 21178057275, 20938218184, 20697661756, 20456381306, 20214387123, 19971655037,
  19728177917, 19483948439, 19238977149, 18993238358, 18746724266, 18499445572, 18251375328, 18002562716, 17752960867, 17502541514,
  17251295640, 16999213956, 16746286954, 16492525731, 16237899363, 15982397555, 15726009752, 15468725060, 15210554775, 14951464867,
  14691443464, 14430478360, 14168591280, 13905753055, 13641898284, 13377067495, 13111234195, 12844361247, 12576474488, 12307513734,
  12037514384, 11766402016, 11494197804, 11220872927, 10946406532, 10670782676, 10393977052, 10115964147, 9836725025, 9556236011,
  9274472563, 8991410909, 8707018689, 8421291814, 8134174897, 7845636047, 7555641640, 7264155870, 6971140465, 6676555559,
  6380357505, 6082500775, 5782935918, 5481621361, 5178485100, 4873465179, 4566494390, 4257499007, 3946398104, 3633102980,
  3317514748, 2999527458, 2679009537, 2355819423, 2029794247, 1700743399, 1368442927, 1032619021, 692936321, 348967199,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 970 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 840 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118053447 118968590 1000000 tailC_130_1024 840 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 771052628489 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    771052628489 * 915143 ^ 300 ≤ 3 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 970, (runPrimalTours 970 130 1024 300 (gsInitList180 970)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 970) (b := 130) (epsP := 1024) (s_sub_b := 840) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118053447) (bp := 118968590) (p := 915143) (q := 1000000)
    (D := 1000000000) (A := 771052628489) (B := 3) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 970 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 801) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 970 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 800) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 970 170 44000 3 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 800) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 970 170 44000 17 c169_out = c170_out := by
  have ha0 : runPrimalTours 970 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 970 170 44000 17 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 970 170 44000 t c169_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 970 170 44000 14 3 c169_out).trans
        ((congrArg (runPrimalTours 970 170 44000 3) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 970 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 799) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 970 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 970 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 288850092 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 970 W14_D_FIN W14_EPS_172 (runCone 970 w14OuterCone c171_out) = 288850092 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 288850092 D24 (54774973 * 54774973) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 970 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 970 970 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 970 970 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 970, (gsSchedUQ24_180 970 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 970 w14OuterStages = (runPrimalTours 970 171 W14_EPS_172 7 (runPrimalTours 970 170 W14_EPS_172 17 (runPrimalTours 970 169 W14_EPS_172 3 (runPrimalTours 970 130 W14_EPS_PRE 300 (gsInitList180 970))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 970 w14OuterStages = (runPrimalTours 970 171 44000 7 (runPrimalTours 970 170 44000 17 (runPrimalTours 970 169 44000 3 (runPrimalTours 970 130 1024 300 (gsInitList180 970))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 970, (runPrimalTours 970 169 44000 3 (runPrimalTours 970 130 1024 300 (gsInitList180 970))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 970, (runPrimalTours 970 170 44000 17 (runPrimalTours 970 169 44000 3 (runPrimalTours 970 130 1024 300 (gsInitList180 970)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 970 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 970) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 970) (le_refl 970)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 970) (le_refl 970)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 288850092 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 970 W14_D_FIN W14_EPS_172
            (runCone 970 w14OuterCone (gsSchedUQ24_180 970 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 970 W14_D_FIN W14_EPS_172 (runCone 970 w14OuterCone c171_out) := hmono_n
      _ = 288850092 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((288850092 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((54774973 * 54774973 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
