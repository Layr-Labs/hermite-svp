import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 969` Hermite Multiplier (`gamma = 54283443 / 10000 = 5428.344300`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x17 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `288547628` (`gamma_exact = 5428.344216 <= 5428.344300`).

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
def W14_GAMMA_NUM : Nat := 54283443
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
[0, 2445059584, 4885067392, 7320023424, 9749927680, 12174780160, 14594580864, 17009329792, 19419026944, 21823672320,
  24223265920, 26617807744, 29007297792, 31391736064, 33771122560, 36145457280, 38514740224, 40878971392, 43238150784, 45592278400,
  47941354240, 50285378304, 52624350592, 54958271104, 57287139840, 59610956800, 61929721984, 64243435392, 66552097024, 68855706880,
  71154264960, 73447771264, 75736225792, 78019628544, 80297979520, 82571278720, 84839526144, 87102721792, 89360865664, 91613957760,
  93861998080, 96104986624, 98342923392, 100575808384, 102803641600, 105026423040, 107244152704, 109456830592, 111664456704, 113867031040,
  116064553600, 118257024384, 120444443392, 122626810624, 124804126080, 126976389760, 129143601664, 131305761792, 133462870144, 135614926720,
  137761931520, 139903884544, 142040785792, 144172635264, 146299432960, 148421178880, 150537873024, 152649515392, 154756105984, 156857644800,
  158954131840, 161045567104, 163131950592, 165213282304, 167289562240, 169360790400, 171426966784, 173488091392, 175544164224, 177595185280,
  179641154560, 181682072064, 183717937792, 185748751744, 187774513920, 189795224320, 191810882944, 193821489792, 195827044864, 197827548160,
  199822999680, 201813399424, 203798747392, 205779043584, 207754288000, 209724480640, 211689621504, 213649710592, 215604747904, 217554733440,
  219499667200, 221439549184, 223374379392, 225304157824, 227228884480, 229148559360, 231063182464, 232972753792, 234877273344, 236776741120,
  238671157120, 240560521344, 242444833792, 244324094464, 246198303360, 248067460480, 249931565824, 251790619392, 253644621184, 255493571200,
  257337469440, 259176315904, 261010110592, 262838853504, 264662544640, 266481184000, 268294771584, 270103307392, 271906791424, 273705223680,
  275498604160, 277286932864, 279070209792, 280848434944, 282621608320, 284389729920, 286152799744, 287910817792, 289663784064, 291411698560,
  293154561280, 294892372224, 296625131392, 298352838784, 300075494400, 301793098240, 303505650304, 305213150592, 306915599104, 308612995840,
  310305340800, 311992633984, 313674875392, 315352065024, 317024202880, 318691288960, 320353323264, 322010305792, 323662236544, 325309115520,
  326950942720, 328587718144, 330219441792, 331846113664, 333467733760, 335084302080, 336695818624, 338302283392, 339903696384, 341500057600,
  343091367040, 344677624704, 346258830592, 347834984704, 349406087040, 350972137600, 352533136384, 354089083392, 355639978624, 357185822080,
  358726613760, 360262353664, 361793041792, 363318678144, 364839262720, 366354795520, 367865276544, 369370705792, 370871083264, 372366408960,
  373856682880, 375341905024, 376822075392, 378297193984, 379767260800, 381232275840, 382692239104, 384147150592, 385597010304, 387041818240,
  388481574400, 389916278784, 391345931392, 392770532224, 394190081280, 395604578560, 397014024064, 398418417792, 399817759744, 401212049920,
  402601288320, 403985474944, 405364609792, 406738692864, 408107724160, 409471703680, 410830631424, 412184507392, 413533331584, 414877104000,
  416215824640, 417549493504, 418878110592, 420201675904, 421520189440, 422833651200, 424142061184, 425445419392, 426743725824, 428036980480,
  429325183360, 430608334464, 431886433792, 433159481344, 434427477120, 435690421120, 436948313344, 438201153792, 439448942464, 440691679360,
  441929364480, 443161997824, 444389579392, 445612109184, 446829587200, 448042013440, 449249387904, 450451710592, 451648981504, 452841200640,
  454028368000, 455210483584, 456387547392, 457559559424, 458726519680, 459888428160, 461045284864, 462197089792, 463343842944, 464485544320,
  465622193920, 466753791744, 467880337792, 469001832064, 470118274560, 471229665280, 472336004224, 473437291392, 474533526784, 475624710400,
  476710842240, 477791922304, 478867950592, 479938927104, 481004851840, 482065724800, 483121545984, 484172315392, 485218033024, 486258698880,
  487294312960, 488324875264, 489350385792, 490370844544, 491386251520, 492396606720, 493401910144, 494402161792, 495397361664, 496387509760,
  497372606080, 498352650624, 499327643392, 500297584384, 501262473600, 502222311040, 503177096704, 504126830592, 505071512704, 506011143040,
  506945721600, 507875248384, 508799723392, 509719146624, 510633518080, 511542837760, 512447105664, 513346321792, 514240486144, 515129598720,
  516013659520, 516892668544, 517766625792, 518635531264, 519499384960, 520358186880, 521211937024, 522060635392, 522904281984, 523742876800,
  524576419840, 525404911104, 526228350592, 527046738304, 527860074240, 528668358400, 529471590784, 530269771392, 531062900224, 531850977280,
  532634002560, 533411976064, 534184897792, 534952767744, 535715585920, 536473352320, 537226066944, 537973729792, 538716340864, 539453900160,
  540186407680, 540913863424, 541636267392, 542353619584, 543065920000, 543773168640, 544475365504, 545172510592, 545864603904, 546551645440,
  547233635200, 547910573184, 548582459392, 549249293824, 549911076480, 550567807360, 551219486464, 551866113792, 552507689344, 553144213120,
  553775685120, 554402105344, 555023473792, 555639790464, 556251055360, 556857268480, 557458429824, 558054539392, 558645597184, 559231603200,
  559812557440, 560388459904, 560959310592, 561525109504, 562085856640, 562641552000, 563192195584, 563737787392, 564278327424, 564813815680,
  565344252160, 565869636864, 566389969792, 566905250944, 567415480320, 567920657920, 568420783744, 568915857792, 569405880064, 569890850560,
  570370769280, 570845636224, 571315451392, 571780214784, 572239926400, 572694586240, 573144194304, 573588750592, 574028255104, 574462707840,
  574892108800, 575316457984, 575735755392, 576150001024, 576559194880, 576963336960, 577362427264, 577756465792, 578145452544, 578529387520,
  578908270720, 579282102144, 579650881792, 580014609664, 580373285760, 580726910080, 581075482624, 581419003392, 581757472384, 582090889600,
  582419255040, 582742568704, 583060830592, 583374040704, 583682199040, 583985305600, 584283360384, 584576363392, 584864314624, 585147214080,
  585425061760, 585697857664, 585965601792, 586228294144, 586485934720, 586738523520, 586986060544, 587228545792, 587465979264, 587698360960,
  587925690880, 588147969024, 588365195392, 588577369984, 588784492800, 588986563840, 589183583104, 589375550592, 589562466304, 589744330240,
  589921142400, 590092902784, 590259611392, 590421268224, 590577873280, 590729426560, 590875928064, 591017377792, 591153775744, 591285121920,
  591411416320, 591532658944, 591648849792, 591759988864, 591866076160, 591967111680, 592063095424, 592154027392, 592239907584, 592320736000,
  592396512640, 592467237504, 592532910592, 592593531904, 592649101440, 592699619200, 592745085184, 592785499392, 592820861824, 592851172480,
  592876431360, 592896638464, 592911793792, 592921897344, 592926949120, 592926949120, 592921897344, 592911793792, 592896638464, 592876431360,
  592851172480, 592820861824, 592785499392, 592745085184, 592699619200, 592649101440, 592593531904, 592532910592, 592467237504, 592396512640,
  592320736000, 592239907584, 592154027392, 592063095424, 591967111680, 591866076160, 591759988864, 591648849792, 591532658944, 591411416320,
  591285121920, 591153775744, 591017377792, 590875928064, 590729426560, 590577873280, 590421268224, 590259611392, 590092902784, 589921142400,
  589744330240, 589562466304, 589375550592, 589183583104, 588986563840, 588784492800, 588577369984, 588365195392, 588147969024, 587925690880,
  587698360960, 587465979264, 587228545792, 586986060544, 586738523520, 586485934720, 586228294144, 585965601792, 585697857664, 585425061760,
  585147214080, 584864314624, 584576363392, 584283360384, 583985305600, 583682199040, 583374040704, 583060830592, 582742568704, 582419255040,
  582090889600, 581757472384, 581419003392, 581075482624, 580726910080, 580373285760, 580014609664, 579650881792, 579282102144, 578908270720,
  578529387520, 578145452544, 577756465792, 577362427264, 576963336960, 576559194880, 576150001024, 575735755392, 575316457984, 574892108800,
  574462707840, 574028255104, 573588750592, 573144194304, 572694586240, 572239926400, 571780214784, 571315451392, 570845636224, 570370769280,
  569890850560, 569405880064, 568915857792, 568420783744, 567920657920, 567415480320, 566905250944, 566389969792, 565869636864, 565344252160,
  564813815680, 564278327424, 563737787392, 563192195584, 562641552000, 562085856640, 561525109504, 560959310592, 560388459904, 559812557440,
  559231603200, 558645597184, 558054539392, 557458429824, 556857268480, 556251055360, 555639790464, 555023473792, 554402105344, 553775685120,
  553144213120, 552507689344, 551866113792, 551219486464, 550567807360, 549911076480, 549249293824, 548582459392, 547910573184, 547233635200,
  546551645440, 545864603904, 545172510592, 544475365504, 543773168640, 543065920000, 542353619584, 541636267392, 540913863424, 540186407680,
  539453900160, 538716340864, 537973729792, 537226066944, 536473352320, 535715585920, 534952767744, 534184897792, 533411976064, 532634002560,
  531850977280, 531062900224, 530269771392, 529471590784, 528668358400, 527860074240, 527046738304, 526228350592, 525404911104, 524576419840,
  523742876800, 522904281984, 522060635392, 521211937024, 520358186880, 519499384960, 518635531264, 517766625792, 516892668544, 516013659520,
  515129598720, 514240486144, 513346321792, 512447105664, 511542837760, 510633518080, 509719146624, 508799723392, 507875248384, 506945721600,
  506011143040, 505071512704, 504126830592, 503177096704, 502222311040, 501262473600, 500297584384, 499327643392, 498352650624, 497372606080,
  496387509760, 495397361664, 494402161792, 493401910144, 492396606720, 491386251520, 490370844544, 489350385792, 488324875264, 487294312960,
  486258698880, 485218033024, 484172315392, 483121545984, 482065724800, 481004851840, 479938927104, 478867950592, 477791922304, 476710842240,
  475624710400, 474533526784, 473437291392, 472336004224, 471229665280, 470118274560, 469001832064, 467880337792, 466753791744, 465622193920,
  464485544320, 463343842944, 462197089792, 461045284864, 459888428160, 458726519680, 457559559424, 456387547392, 455210483584, 454028368000,
  452841200640, 451648981504, 450451710592, 449249387904, 448042013440, 446829587200, 445612109184, 444389579392, 443161997824, 441929364480,
  440691679360, 439448942464, 438201153792, 436948313344, 435690421120, 434427477120, 433159481344, 431886433792, 430608334464, 429325183360,
  428036980480, 426743725824, 425445419392, 424142061184, 422833651200, 421520189440, 420201675904, 418878110592, 417549493504, 416215824640,
  414877104000, 413533331584, 412184507392, 410830631424, 409471703680, 408107724160, 406738692864, 405364609792, 403985474944, 402601288320,
  401212049920, 399817759744, 398418417792, 397014024064, 395604578560, 394190081280, 392770532224, 391345931392, 389916278784, 388481574400,
  387041818240, 385597010304, 384147150592, 382692239104, 381232275840, 379767260800, 378297193984, 376822075392, 375341905024, 373856682880,
  372366408960, 370871083264, 369370705792, 367865276544, 366354795520, 364839262720, 363318678144, 361793041792, 360262353664, 358726613760,
  357185822080, 355639978624, 354089083392, 352533136384, 350972137600, 349406087040, 347834984704, 346258830592, 344677624704, 343091367040,
  341500057600, 339903696384, 338302283392, 336695818624, 335084302080, 333467733760, 331846113664, 330219441792, 328587718144, 326950942720,
  325309115520, 323662236544, 322010305792, 320353323264, 318691288960, 317024202880, 315352065024, 313674875392, 311992633984, 310305340800,
  308612995840, 306915599104, 305213150592, 303505650304, 301793098240, 300075494400, 298352838784, 296625131392, 294892372224, 293154561280,
  291411698560, 289663784064, 287910817792, 286152799744, 284389729920, 282621608320, 280848434944, 279070209792, 277286932864, 275498604160,
  273705223680, 271906791424, 270103307392, 268294771584, 266481184000, 264662544640, 262838853504, 261010110592, 259176315904, 257337469440,
  255493571200, 253644621184, 251790619392, 249931565824, 248067460480, 246198303360, 244324094464, 242444833792, 240560521344, 238671157120,
  236776741120, 234877273344, 232972753792, 231063182464, 229148559360, 227228884480, 225304157824, 223374379392, 221439549184, 219499667200,
  217554733440, 215604747904, 213649710592, 211689621504, 209724480640, 207754288000, 205779043584, 203798747392, 201813399424, 199822999680,
  197827548160, 195827044864, 193821489792, 191810882944, 189795224320, 187774513920, 185748751744, 183717937792, 181682072064, 179641154560,
  177595185280, 175544164224, 173488091392, 171426966784, 169360790400, 167289562240, 165213282304, 163131950592, 161045567104, 158954131840,
  156857644800, 154756105984, 152649515392, 150537873024, 148421178880, 146299432960, 144172635264, 142040785792, 139903884544, 137761931520,
  135614926720, 133462870144, 131305761792, 129143601664, 126976389760, 124804126080, 122626810624, 120444443392, 118257024384, 116064553600,
  113867031040, 111664456704, 109456830592, 107244152704, 105026423040, 102803641600, 100575808384, 98342923392, 96104986624, 93861998080,
  91613957760, 89360865664, 87102721792, 84839526144, 82571278720, 80297979520, 78019628544, 75736225792, 73447771264, 71154264960,
  68855706880, 66552097024, 64243435392, 61929721984, 59610956800, 57287139840, 54958271104, 52624350592, 50285378304, 47941354240,
  45592278400, 43238150784, 40878971392, 38514740224, 36145457280, 33771122560, 31391736064, 29007297792, 26617807744, 24223265920,
  21823672320, 19419026944, 17009329792, 14594580864, 12174780160, 9749927680, 7320023424, 4885067392, 2445059584, 0]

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
[0, 348829272, 696939039, 1044329302, 1391000060, 1736951313, 2082183061, 2426695304, 2770488042, 3113561275,
  3455915003, 3797549226, 4138463944, 4478659157, 4818134865, 5156891069, 5494927768, 5832244962, 6168842651, 6504720835,
  6839879514, 7174318688, 7508038357, 7841038521, 8173319180, 8504880333, 8835721981, 9165844124, 9495246762, 9823929895,
  10151893523, 10479137646, 10805662264, 11131467377, 11456552984, 11780919086, 12104565683, 12427492775, 12749700361, 13071188442,
  13391957018, 13712006088, 14031335653, 14349945713, 14667836267, 14985007316, 15301458860, 15617190898, 15932203431, 16246496458,
  16560069980, 16872923996, 17185058507, 17496473513, 17807169013, 18117145008, 18426401497, 18734938481, 19042755959, 19349853932,
  19656232399, 19961891361, 20266830817, 20571050768, 20874551213, 21177332153, 21479393587, 21780735516, 22081357939, 22381260857,
  22680444269, 22978908176, 23276652578, 23573677474, 23869982865, 24165568751, 24460435131, 24754582006, 25048009376, 25340717241,
  25632705601, 25923974456, 26214523806, 26504353651, 26793463991, 27081854826, 27369526156, 27656477981, 27942710301, 28228223116,
  28513016427, 28797090233, 29080444535, 29363079332, 29644994624, 29926190412, 30206666695, 30486423474, 30765460749, 31043778519,
  31321376785, 31598255547, 31874414805, 32149854558, 32424574807, 32698575552, 32971856793, 33244418530, 33516260763, 33787383491,
  34057786715, 34327470435, 34596434651, 34864679363, 35132204571, 35399010275, 35665096475, 35930463171, 36195110363, 36459038051,
  36722246234, 36984734913, 37246504088, 37507553759, 37767883925, 38027494587, 38286385745, 38544557398, 38802009547, 39058742191,
  39314755330, 39570048965, 39824623095, 40078477720, 40331612840, 40584028455, 40835724565, 41086701170, 41336958269, 41586495863,
  41835313951, 42083412534, 42330791611, 42577451182, 42823391248, 43068611808, 43313112862, 43556894409, 43799956450, 44042298985,
  44283922013, 44524825535, 44765009550, 45004474058, 45243219060, 45481244555, 45718550543, 45955137024, 46191003998, 46426151464,
  46660579423, 46894287875, 47127276819, 47359546256, 47591096186, 47821926608, 48052037523, 48281428930, 48510100830, 48738053222,
  48965286107, 49191799484, 49417593354, 49642667716, 49867022571, 50090657918, 50313573758, 50535770091, 50757246917, 50978004236,
  51198042048, 51417360353, 51635959152, 51853838444, 52070998230, 52287438510, 52503159284, 52718160552, 52932442314, 53146004571,
  53358847322, 53570970568, 53782374310, 53993058547, 54203023280, 54412268509, 54620794234, 54828600456, 55035687174, 55242054389,
  55447702102, 55652630312, 55856839020, 56060328226, 56263097930, 56465148133, 56666478835, 56867090036, 57066981736, 57266153936,
  57464606635, 57662339834, 57859353534, 58055647734, 58251222434, 58446077635, 58640213336, 58833629538, 59026326241, 59218303445,
  59409561150, 59600099356, 59789918063, 59979017270, 60167396978, 60355057187, 60541997897, 60728219107, 60913720818, 61098503029,
  61282565740, 61465908951, 61648532661, 61830436870, 62011621578, 62192086785, 62371832490, 62550858693, 62729165394, 62906752592,
  63083620287, 63259768478, 63435197165, 63609906348, 63783896026, 63957166198, 64129716864, 64301548024, 64472659677, 64643051822,
  64812724459, 64981677587, 65149911206, 65317425315, 65484219914, 65650295002, 65815650578, 65980286642, 66144203193, 66307400231,
  66469877756, 66631635767, 66792674263, 66952993244, 67112592709, 67271472658, 67429633091, 67587074007, 67743795406, 67899797288,
  68055079652, 68209642498, 68363485826, 68516609635, 68669013926, 68820698698, 68971663951, 69121909685, 69271435900, 69420242597,
  69568329775, 69715697435, 69862345576, 70008274199, 70153483305, 70297972893, 70441742964, 70584793519, 70727124558, 70868736082,
  71009628091, 71149800586, 71289253568, 71427987037, 71566000995, 71703295442, 71839870379, 71975725808, 72110861729, 72245278144,
  72378975054, 72511952460, 72644210363, 72775748764, 72906567665, 73036667068, 73166046974, 73294707384, 73422648300, 73549869723,
  73676371655, 73802154097, 73927217051, 74051560518, 74175184500, 74298088999, 74420274016, 74541739552, 74662485609, 74782512189,
  74901819292, 75020406920, 75138275075, 75255423757, 75371852967, 75487562706, 75602552975, 75716823775, 75830375106, 75943206969,
  76055319364, 76166712290, 76277385748, 76387339737, 76496574257, 76605089308, 76712884888, 76819960997, 76926317634, 77031954797,
  77136872485, 77241070696, 77344549429, 77447308681, 77549348451, 77650668736, 77751269534, 77851150843, 77950312660, 78048754983,
  78146477808, 78243481133, 78339764955, 78435329271, 78530174078, 78624299372, 78717705151, 78810391411, 78902358149, 78993605362,
  79084133046, 79173941198, 79263029815, 79351398894, 79439048431, 79525978423, 79612188867, 79697679760, 79782451099, 79866502881,
  79949835104, 80032447764, 80114340860, 80195514388, 80275968347, 80355702734, 80434717547, 80513012785, 80590588446, 80667444528,
  80743581031, 80818997953, 80893695293, 80967673051, 81040931227, 81113469821, 81185288832, 81256388261, 81326768109, 81396428377,
  81465369065, 81533590176, 81601091711, 81667873672, 81733936061, 81799278880, 81863902133, 81927805823, 81990989953, 82053454527,
  82115199548, 82176225021, 82236530951, 82296117342, 82354984199, 82413131528, 82470559334, 82527267623, 82583256401, 82638525674,
  82693075448, 82746905731, 82800016529, 82852407850, 82904079700, 82955032087, 83005265019, 83054778504, 83103572549, 83151647162,
  83199002351, 83245638124, 83291554490, 83336751456, 83381229031, 83424987222, 83468026037, 83510345485, 83551945573, 83592826309,
  83632987700, 83672429753, 83711152475, 83749155872, 83786439951, 83823004718, 83858850178, 83893976336, 83928383196, 83962070762,
  83995039038, 84027288025, 84058817726, 84089628141, 84119719270, 84149091112, 84177743665, 84205676926, 84232890890, 84259385552,
  84285160904, 84310216938, 84334553644, 84358171009, 84381069020, 84403247662, 84424706918, 84445446771, 84465467202, 84484768192,
  84503349721, 84521211767, 84538354309, 84554777326, 84570480795, 84585464694, 84599729000, 84613273691, 84626098744, 84638204137,
  84649589848, 84660255856, 84670202140, 84679428679, 84687935453, 84695722443, 84702789630, 84709136996, 84714764525, 84719672200,
  84723860006, 84727327930, 84730075958, 84732104078, 84733412280, 84734000554, 84733868892, 84733017287, 84731445733, 84729154226,
  84726142763, 84722411342, 84717959963, 84712788627, 84706897336, 84700286095, 84692954909, 84684903785, 84676132732, 84666641760,
  84656430880, 84645500106, 84633849453, 84621478937, 84608388575, 84594578386, 84580048391, 84564798612, 84548829072, 84532139796,
  84514730809, 84496602139, 84477753813, 84458185862, 84437898316, 84416891206, 84395164565, 84372718426, 84349552824, 84325667795,
  84301063374, 84275739598, 84249696505, 84222934133, 84195452520, 84167251706, 84138331730, 84108692631, 84078334449, 84047257225,
  84015460998, 83982945808, 83949711694, 83915758696, 83881086853, 83845696203, 83809586784, 83772758634, 83735211788, 83696946281,
  83657962148, 83618259422, 83577838134, 83536698314, 83494839990, 83452263189, 83408967936, 83364954253, 83320222160, 83274771675,
  83228602813, 83181715586, 83134110003, 83085786070, 83036743790, 82986983162, 82936504180, 82885306836, 82833391117, 82780757005,
  82727404477, 82673333505, 82618544056, 82563036092, 82506809567, 82449864431, 82392200626, 82333818087, 82274716742, 82214896511,
  82154357305, 82093099028, 82031121573, 81968424824, 81905008655, 81840872929, 81776017497, 81710442198, 81644146857, 81577131285,
  81509395278, 81440938616, 81371761060, 81301862391, 81231242406, 81159900921, 81087837767, 81015052792, 80941545859, 80867316852,
  80792365666, 80716692210, 80640296408, 80563178198, 80485337531, 80406774372, 80327488699, 80247480502, 80166749783, 80085296555,
  80003120844, 79920222685, 79836602126, 79752259223, 79667194042, 79581406660, 79494897161, 79407665639, 79319712196, 79231036942,
  79141639994, 79051521477, 78960681523, 78869120271, 78776837865, 78683834455, 78590110197, 78495665253, 78400499788, 78304613972,
  78208007979, 78110681987, 78012636178, 77913870741, 77814385879, 77714181795, 77613258693, 77511616779, 77409256259, 77306177339,
  77202380226, 77097865124, 76992632243, 76886681791, 76780013974, 76672628995, 76564527055, 76455708352, 76346173081, 76235921433,
  76124953595, 76013269750, 75900870076, 75787754747, 75673923931, 75559377790, 75444116481, 75328140153, 75211448952, 75094043017,
  74975922479, 74857087461, 74737538076, 74617274428, 74496296613, 74374604716, 74252198811, 74129078960, 74005245215, 73880697617,
  73755436193, 73629460957, 73502771909, 73375369038, 73247252319, 73118421708, 72988877148, 72858618565, 72727645866, 72595958944,
  72463557670, 72330441900, 72196611467, 72062066185, 71926805848, 71790830226, 71654139067, 71516732096, 71378609013, 71239769492,
  71100213181, 70959939701, 70818948643, 70677239569, 70534812012, 70391665471, 70247799413, 70103213268, 69957906430, 69811878254,
  69665128055, 69517655107, 69369458639, 69220537833, 69070891824, 68920519695, 68769420476, 68617593137, 68465036590, 68311749681,
  68157731187, 68002979812, 67847494182, 67691272838, 67534314228, 67376616701, 67218178497, 67058997733, 66899072393, 66738400307,
  66576979132, 66414806312, 66251883970, 66088214274, 65923799272, 65758640851, 65592740943, 65426101444, 65258724933, 65090612629,
  64921766357, 64752187907, 64581879032, 64410841445, 64239076825, 64066586811, 63893373006, 63719436930, 63544780110, 63369404037,
  63193310164, 63016499905, 62838974637, 62660735650, 62481784246, 62302121687, 62121749198, 61940667964, 61758879082, 61576383660,
  61393182767, 61209277433, 61024668648, 60839357363, 60653344488, 60466630894, 60279217358, 60091104669, 59902293575, 59712784784,
  59522578962, 59331676733, 59140079354, 58947788598, 58754804829, 58561128483, 58366759837, 58171699123, 57975946646, 57779502547,
  57582366921, 57384540548, 57186023424, 56986815497, 56786916667, 56586326786, 56385045656, 56183073029, 55980408739, 55777052435,
  55573003713, 55368262118, 55162827277, 54956698624, 54749875538, 54542357483, 54334143722, 54125233901, 53915627308, 53705323020,
  53494320052, 53282617354, 53070213812, 52857108405, 52643299884, 52428786928, 52213568147, 51997642078, 51781007355, 51563662362,
  51345605403, 51126834702, 50907348665, 50687145484, 50466222863, 50244578836, 50022211248, 49799117675, 49575295910, 49350743302,
  49125457491, 48899435564, 48672674792, 48445172248, 48216924865, 47987929479, 47758182762, 47527681217, 47296421228, 47064399024,
  46831610677, 46598052104, 46363719007, 46128607088, 45892711658, 45656027819, 45418550453, 45180274205, 44941193468, 44701302373,
  44460594760, 44219064167, 43976703803, 43733506610, 43489465032, 43244571094, 42998816369, 42752191928, 42504688290, 42256295367,
  42007002391, 41756797864, 41505669368, 41253603496, 41000585698, 40746600078, 40491629149, 40235653470, 39978651197, 39720597419,
  39461462439, 39201851811, 38941773457, 38681213998, 38420154450, 38158602754, 37896556029, 37634104971, 37371075279, 37107547240,
  36843517841, 36578984030, 36313942711, 36048390747, 35782324955, 35515742110, 35248633036, 34981000321, 34712840596, 34444150445,
  34174926400, 33905164942, 33634856308, 33364003071, 33092601550, 32820648019, 32548138669, 32275063179, 32001424108, 31727217492,
  31452439276, 31177085351, 30901151541, 30624633604, 30347527223, 30069821085, 29791517662, 29512612416, 29233100728, 28952977898,
  28672239145, 28390967375, 28109230966, 27826848580, 27543829829, 27260154434, 26975816894, 26690826997, 26405163655, 26118821075,
  25831888373, 25544264357, 25255942846, 24966917564, 24677182073, 24386729818, 24095554122, 23803665282, 23511039135, 23217668560,
  22923546241, 22628682733, 22333052355, 22036647318, 21739478330, 21441518453, 21142816880, 20843326752, 20543019813, 20241887058,
  19939919209, 19637106770, 19333460851, 19028950541, 18723565558, 18417295362, 18110129072, 17802078000, 17493108132, 17183207611,
  16872364249, 16560599788, 16247885078, 15934154736, 15619449310, 15303742328, 14986996675, 14669238210, 14350406773, 14030537788,
  13709556860, 13387485189, 13064293985, 12739962424, 12414474596, 12087806228, 11759931843, 11430832543, 11100484694, 10768863797,
  10435946127, 10101699373, 9766119499, 9429151174, 9090762569, 8750920126, 8409588111, 8066728329, 7722301000, 7376262569,
  7028567611, 6679166787, 6328018651, 5975051339, 5620203053, 5263406764, 4904588950, 4543668922, 4180558255, 3815158387,
  3447363758, 3077043273, 2704055967, 2328239738, 1949405000, 1567329232, 1181740774, 792307848, 398609987, 0]

private def eVec130 : List Nat :=
[0, 4004342, 8004971, 12001847, 15994932, 19984185, 23969568, 27951041, 31928566, 35902103,
  39871614, 43837060, 47798402, 51755602, 55708621, 59657420, 63601961, 67542207, 71478118, 75409656,
  79336783, 83259462, 87177655, 91091323, 95000429, 98904936, 102804805, 106700000, 110590482, 114476215,
  118357161, 122233283, 126104544, 129970907, 133832336, 137688793, 141540242, 145386646, 149227968, 153064172,
  156895223, 160721082, 164541715, 168357085, 172167156, 175971893, 179771259, 183565218, 187353736, 191136776,
  194914303, 198686281, 202452676, 206213453, 209968575, 213718008, 217461718, 221199669, 224931826, 228658156,
  232378622, 236093192, 239801831, 243504504, 247201177, 250891816, 254576388, 258254858, 261927193, 265593358,
  269253321, 272907047, 276554504, 280195659, 283830477, 287458926, 291080973, 294696585, 298305729, 301908373,
  305504483, 309094028, 312676976, 316253292, 319822947, 323385906, 326942140, 330491614, 334034299, 337570161,
  341099170, 344621294, 348136502, 351644762, 355146043, 358640315, 362127545, 365607704, 369080760, 372546683,
  376005442, 379457007, 382901348, 386338433, 389768234, 393190720, 396605862, 400013628, 403413990, 406806919,
  410192383, 413570355, 416940805, 420303703, 423659022, 427006730, 430346801, 433679205, 437003913, 440320897,
  443630128, 446931579, 450225221, 453511025, 456788965, 460059011, 463321137, 466575315, 469821516, 473059714,
  476289882, 479511991, 482726016, 485931929, 489129703, 492319311, 495500727, 498673925, 501838877, 504995557,
  508143940, 511283999, 514415708, 517539042, 520653974, 523760480, 526858532, 529948107, 533029179, 536101722,
  539165711, 542221122, 545267930, 548306110, 551335637, 554356487, 557368636, 560372059, 563366732, 566352631,
  569329733, 572298012, 575257447, 578208012, 581149686, 584082443, 587006262, 589921119, 592826991, 595723855,
  598611689, 601490469, 604360174, 607220781, 610072267, 612914611, 615747791, 618571784, 621386568, 624192123,
  626988427, 629775457, 632553193, 635321614, 638080698, 640830424, 643570773, 646301722, 649023251, 651735340,
  654437969, 657131117, 659814764, 662488890, 665153475, 667808499, 670453944, 673089788, 675716013, 678332600,
  680939529, 683536781, 686124338, 688702181, 691270290, 693828647, 696377235, 698916034, 701445026, 703964194,
  706473519, 708972983, 711462570, 713942260, 716412038, 718871884, 721321783, 723761717, 726191669, 728611622,
  731021560, 733421466, 735811323, 738191115, 740560826, 742920440, 745269940, 747609311, 749938538, 752257603,
  754566493, 756865191, 759153682, 761431952, 763699984, 765957765, 768205279, 770442513, 772669450, 774886077,
  777092380, 779288345, 781473956, 783649202, 785814067, 787968538, 790112602, 792246245, 794369454, 796482215,
  798584517, 800676345, 802757687, 804828530, 806888862, 808938671, 810977943, 813006667, 815024832, 817032424,
  819029432, 821015845, 822991651, 824956838, 826911395, 828855311, 830788576, 832711177, 834623105, 836524348,
  838414896, 840294739, 842163866, 844022267, 845869932, 847706851, 849533015, 851348413, 853153036, 854946875,
  856729920, 858502162, 860263592, 862014202, 863753981, 865482923, 867201017, 868908256, 870604632, 872290135,
  873964758, 875628494, 877281334, 878923270, 880554296, 882174403, 883783584, 885381833, 886969141, 888545502,
  890110910, 891665357, 893208837, 894741343, 896262869, 897773410, 899272958, 900761508, 902239054, 903705590,
  905161111, 906605611, 908039085, 909461528, 910872934, 912273298, 913662617, 915040884, 916408096, 917764247,
  919109334, 920443352, 921766297, 923078165, 924378953, 925668656, 926947270, 928214793, 929471221, 930716550,
  931950778, 933173901, 934385916, 935586822, 936776614, 937955291, 939122849, 940279288, 941424603, 942558795,
  943681859, 944793796, 945894602, 946984277, 948062818, 949130225, 950186496, 951231630, 952265627, 953288485,
  954300203, 955300781, 956290219, 957268516, 958235671, 959191685, 960136558, 961070289, 961992879, 962904328,
  963804636, 964693805, 965571835, 966438726, 967294480, 968139098, 968972580, 969794928, 970606144, 971406228,
  972195183, 972973011, 973739712, 974495290, 975239746, 975973083, 976695302, 977406407, 978106400, 978795283,
  979473060, 980139733, 980795305, 981439780, 982073161, 982695451, 983306654, 983906773, 984495812, 985073775,
  985640667, 986196490, 986741250, 987274950, 987797595, 988309190, 988809740, 989299248, 989777720, 990245162,
  990701578, 991146973, 991581352, 992004723, 992417089, 992818456, 993208831, 993588219, 993956627, 994314060,
  994660525, 994996028, 995320575, 995634174, 995936831, 996228553, 996509346, 996779218, 997038176, 997286228,
  997523379, 997749639, 997965015, 998169513, 998363143, 998545912, 998717828, 998878900, 999029135, 999168541,
  999297128, 999414903, 999521876, 999618056, 999703450, 999778068, 999841920, 999895014, 999937359, 999968966,
  999989843, 1000000000, 999999447, 999988193, 999966249, 999933625, 999890330, 999836374, 999771769, 999696524,
  999610651, 999514158, 999407058, 999289361, 999161078, 999022220, 998872798, 998712823, 998542306, 998361259,
  998169693, 997967621, 997755052, 997532001, 997298477, 997054494, 996800063, 996535196, 996259907, 995974206,
  995678108, 995371624, 995054766, 994727549, 994389985, 994042087, 993683867, 993315340, 992936519, 992547417,
  992148047, 991738424, 991318560, 990888471, 990448170, 989997671, 989536987, 989066135, 988585127, 988093979,
  987592704, 987081319, 986559836, 986028272, 985486642, 984934959, 984373241, 983801501, 983219756, 982628021,
  982026311, 981414642, 980793030, 980161491, 979520041, 978868696, 978207471, 977536384, 976855451, 976164688,
  975464112, 974753739, 974033586, 973303670, 972564008, 971814617, 971055514, 970286716, 969508240, 968720104,
  967922326, 967114922, 966297911, 965471310, 964635136, 963789409, 962934145, 962069363, 961195081, 960311317,
  959418090, 958515417, 957603318, 956681810, 955750912, 954810644, 953861023, 952902069, 951933800, 950956235,
  949969394, 948973296, 947967959, 946953403, 945929648, 944896712, 943854616, 942803378, 941743018, 940673556,
  939595012, 938507405, 937410755, 936305082, 935190407, 934066749, 932934127, 931792563, 930642077, 929482688,
  928314418, 927137286, 925951313, 924756519, 923552925, 922340551, 921119419, 919889548, 918650960, 917403674,
  916147713, 914883097, 913609847, 912327984, 911037528, 909738501, 908430925, 907114819, 905790205, 904457105,
  903115540, 901765531, 900407099, 899040266, 897665054, 896281483, 894889578, 893489358, 892080848, 890664069,
  889239043, 887805795, 886364345, 884914718, 883456937, 881991025, 880517005, 879034900, 877544735, 876046534,
  874540319, 873026115, 871503947, 869973837, 868435812, 866889894, 865336108, 863774479, 862205032, 860627792,
  859042782, 857450028, 855849555, 854241389, 852625553, 851002074, 849370976, 847732285, 846086026, 844432225,
  842770907, 841102098, 839425823, 837742108, 836050978, 834352460, 832646579, 830933361, 829212832, 827485017,
  825749943, 824007636, 822258121, 820501425, 818737574, 816966593, 815188509, 813403348, 811611136, 809811899,
  808005664, 806192456, 804372301, 802545227, 800711259, 798870423, 797022746, 795168253, 793306972, 791438928,
  789564147, 787682656, 785794480, 783899647, 781998182, 780090111, 778175461, 776254258, 774326528, 772392297,
  770451591, 768504436, 766550859, 764590885, 762624540, 760651852, 758672844, 756687545, 754695978, 752698171,
  750694149, 748683939, 746667565, 744645054, 742616432, 740581724, 738540956, 736494153, 734441342, 732382548,
  730317796, 728247112, 726170522, 724088050, 721999723, 719905565, 717805602, 715699860, 713588363, 711471136,
  709348205, 707219595, 705085331, 702945437, 700799939, 698648862, 696492230, 694330069, 692162402, 689989255,
  687810652, 685626618, 683437177, 681242355, 679042174, 676836659, 674625836, 672409727, 670188358, 667961752,
  665729933, 663492926, 661250770, 659003504, 656751169, 654493803, 652231444, 649964132, 647691905, 645414799,
  643132853, 640846104, 638554589, 636258344, 633957407, 631651812, 629341596, 627026794, 624707442, 622383575,
  620055227, 617722433, 615385227, 613043643, 610697714, 608347475, 605992958, 603634196, 601271222, 598904068,
  596532766, 594157349, 591777847, 589394293, 587006718, 584615151, 582219625, 579820170, 577416815, 575009592,
  572598528, 570183655, 567765002, 565342596, 562916468, 560486647, 558053159, 555616034, 553175300, 550730984,
  548283114, 545831717, 543376821, 540918452, 538456637, 535991402, 533522775, 531050780, 528575444, 526096792,
  523614851, 521129645, 518641199, 516149539, 513654688, 511156673, 508655516, 506151243, 503643876, 501133441,
  498619960, 496103457, 493583955, 491061477, 488536047, 486007686, 483476418, 480942265, 478405248, 475865391,
  473322714, 470777240, 468228990, 465677985, 463124247, 460567797, 458008655, 455446842, 452882379, 450315286,
  447745583, 445173291, 442598429, 440021017, 437441075, 434858622, 432273678, 429686261, 427096391, 424504087,
  421909366, 419312249, 416712753, 414110897, 411506698, 408900175, 406291346, 403680228, 401066839, 398451196,
  395833318, 393213220, 390590920, 387966436, 385339783, 382710979, 380080040, 377446982, 374811822, 372174576,
  369535260, 366893890, 364250481, 361605050, 358957612, 356308182, 353656776, 351003409, 348348096, 345690852,
  343031692, 340372532, 337713372, 335054212, 332395052, 329735892, 327076732, 324417572, 321758412, 319099252,
  316440092, 313780932, 311121772, 308462612, 305803452, 303144292, 300485132, 297825972, 295166812, 292507652,
  289848492, 287189332, 284530172, 281871012, 279211852, 276552692, 273893532, 271234372, 268575212, 265916052,
  263256892, 260597732, 257938572, 255279412, 252620252, 249961092, 247301932, 244642772, 241983612, 239324452,
  236665292, 234006132, 231346972, 228687812, 226028652, 223369492, 220710332, 218051172, 215392012, 212732852,
  210073692, 207414532, 204755372, 202096212, 199437052, 196777892, 194118732, 191459572, 188800412, 186141252,
  183482092, 180822932, 178163772, 175504612, 172845452, 170186292, 167527132, 164867972, 162208812, 159549652,
  156890492, 154231332, 151572172, 148913012, 146253852, 143594692, 140935532, 138276372, 135617211, 132958050,
  130298889, 127639728, 124980567, 122321406, 119662245, 117003084, 114343923, 111684762, 109025601, 106366440,
  103707279, 101048118, 98388957, 95729796, 93070635, 90411474, 87752313, 85093152, 82433991, 79774830,
  77115669, 74456508, 71797347, 69138186, 66479025, 63819864, 61160703, 58501542, 55842381, 53183220,
  50524059, 47864898, 45205737, 42546576, 39887415, 37228254, 34569093, 31909932, 29250771, 26591610,
  23932449, 21273288, 18614127, 15954966, 13295805, 10636644, 7977483, 5318322, 2659161, 0]

private def u130 : List Nat :=
[0, 348829273, 696939040, 1044329303, 1391000061, 1736951314, 2082183062, 2426695305, 2770488043, 3113561276,
  3455915004, 3797549227, 4138463945, 4478659158, 4818134866, 5156891070, 5494927769, 5832244963, 6168842652, 6504720836,
  6839879515, 7174318689, 7508038358, 7841038522, 8173319181, 8504880334, 8835721982, 9165844125, 9495246763, 9823929896,
  10151893524, 10479137647, 10805662265, 11131467378, 11456552985, 11780919087, 12104565684, 12427492776, 12749700362, 13071188443,
  13391957019, 13712006089, 14031335654, 14349945714, 14667836268, 14985007317, 15301458861, 15617190899, 15932203432, 16246496459,
  16560069981, 16872923997, 17185058508, 17496473514, 17807169014, 18117145009, 18426401498, 18734938482, 19042755960, 19349853933,
  19656232400, 19961891362, 20266830818, 20571050769, 20874551214, 21177332154, 21479393588, 21780735517, 22081357940, 22381260858,
  22680444270, 22978908177, 23276652579, 23573677475, 23869982866, 24165568752, 24460435132, 24754582007, 25048009377, 25340717242,
  25632705602, 25923974457, 26214523807, 26504353652, 26793463992, 27081854827, 27369526157, 27656477982, 27942710303, 28228223118,
  28513016429, 28797090235, 29080444537, 29363079334, 29644994626, 29926190414, 30206666697, 30486423476, 30765460751, 31043778521,
  31321376787, 31598255549, 31874414807, 32149854560, 32424574809, 32698575554, 32971856795, 33244418532, 33516260765, 33787383493,
  34057786717, 34327470437, 34596434653, 34864679365, 35132204573, 35399010277, 35665096477, 35930463173, 36195110365, 36459038053,
  36722246236, 36984734915, 37246504090, 37507553761, 37767883927, 38027494589, 38286385747, 38544557400, 38802009549, 39058742193,
  39314755332, 39570048967, 39824623097, 40078477722, 40331612842, 40584028457, 40835724567, 41086701172, 41336958271, 41586495865,
  41835313953, 42083412536, 42330791613, 42577451184, 42823391250, 43068611810, 43313112864, 43556894411, 43799956452, 44042298987,
  44283922015, 44524825537, 44765009552, 45004474060, 45243219062, 45481244557, 45718550545, 45955137026, 46191004000, 46426151466,
  46660579425, 46894287877, 47127276821, 47359546258, 47591096188, 47821926610, 48052037525, 48281428932, 48510100832, 48738053224,
  48965286109, 49191799486, 49417593356, 49642667718, 49867022573, 50090657920, 50313573760, 50535770093, 50757246919, 50978004238,
  51198042050, 51417360355, 51635959154, 51853838446, 52070998232, 52287438512, 52503159286, 52718160554, 52932442316, 53146004573,
  53358847324, 53570970570, 53782374312, 53993058549, 54203023282, 54412268512, 54620794237, 54828600459, 55035687177, 55242054392,
  55447702105, 55652630315, 55856839023, 56060328229, 56263097933, 56465148136, 56666478838, 56867090039, 57066981739, 57266153939,
  57464606638, 57662339837, 57859353537, 58055647737, 58251222437, 58446077638, 58640213339, 58833629541, 59026326244, 59218303448,
  59409561153, 59600099359, 59789918066, 59979017273, 60167396981, 60355057190, 60541997900, 60728219110, 60913720821, 61098503032,
  61282565743, 61465908954, 61648532664, 61830436873, 62011621581, 62192086788, 62371832493, 62550858696, 62729165397, 62906752595,
  63083620290, 63259768481, 63435197168, 63609906351, 63783896029, 63957166201, 64129716867, 64301548027, 64472659680, 64643051825,
  64812724462, 64981677590, 65149911209, 65317425318, 65484219917, 65650295005, 65815650581, 65980286645, 66144203196, 66307400234,
  66469877759, 66631635770, 66792674266, 66952993247, 67112592712, 67271472661, 67429633094, 67587074010, 67743795409, 67899797291,
  68055079655, 68209642501, 68363485829, 68516609638, 68669013929, 68820698701, 68971663954, 69121909688, 69271435903, 69420242600,
  69568329778, 69715697438, 69862345579, 70008274202, 70153483308, 70297972896, 70441742967, 70584793522, 70727124561, 70868736085,
  71009628094, 71149800589, 71289253571, 71427987040, 71566000998, 71703295445, 71839870382, 71975725811, 72110861732, 72245278147,
  72378975057, 72511952463, 72644210366, 72775748767, 72906567668, 73036667071, 73166046977, 73294707387, 73422648303, 73549869726,
  73676371658, 73802154100, 73927217054, 74051560521, 74175184503, 74298089002, 74420274019, 74541739555, 74662485612, 74782512192,
  74901819295, 75020406923, 75138275078, 75255423760, 75371852970, 75487562709, 75602552978, 75716823778, 75830375109, 75943206972,
  76055319367, 76166712293, 76277385751, 76387339740, 76496574260, 76605089311, 76712884891, 76819961000, 76926317637, 77031954800,
  77136872488, 77241070699, 77344549432, 77447308684, 77549348454, 77650668739, 77751269537, 77851150846, 77950312663, 78048754986,
  78146477811, 78243481136, 78339764958, 78435329274, 78530174081, 78624299375, 78717705154, 78810391414, 78902358152, 78993605365,
  79084133049, 79173941201, 79263029818, 79351398897, 79439048434, 79525978426, 79612188870, 79697679763, 79782451102, 79866502884,
  79949835107, 80032447767, 80114340863, 80195514391, 80275968350, 80355702737, 80434717550, 80513012788, 80590588449, 80667444531,
  80743581034, 80818997956, 80893695296, 80967673054, 81040931230, 81113469824, 81185288835, 81256388264, 81326768112, 81396428380,
  81465369068, 81533590179, 81601091714, 81667873675, 81733936064, 81799278883, 81863902136, 81927805826, 81990989956, 82053454530,
  82115199551, 82176225024, 82236530954, 82296117345, 82354984202, 82413131531, 82470559337, 82527267626, 82583256404, 82638525677,
  82693075451, 82746905734, 82800016532, 82852407853, 82904079703, 82955032090, 83005265022, 83054778507, 83103572552, 83151647165,
  83199002354, 83245638127, 83291554493, 83336751459, 83381229034, 83424987225, 83468026040, 83510345488, 83551945576, 83592826312,
  83632987703, 83672429756, 83711152478, 83749155875, 83786439954, 83823004721, 83858850181, 83893976339, 83928383199, 83962070765,
  83995039041, 84027288028, 84058817729, 84089628144, 84119719273, 84149091115, 84177743668, 84205676929, 84232890893, 84259385555,
  84285160907, 84310216941, 84334553647, 84358171012, 84381069023, 84403247665, 84424706921, 84445446774, 84465467205, 84484768195,
  84503349724, 84521211770, 84538354312, 84554777329, 84570480798, 84585464697, 84599729003, 84613273694, 84626098747, 84638204140,
  84649589851, 84660255859, 84670202143, 84679428682, 84687935456, 84695722446, 84702789633, 84709136999, 84714764528, 84719672203,
  84723860009, 84727327933, 84730075961, 84732104081, 84733412283, 84734000557, 84733868895, 84733017290, 84731445736, 84729154229,
  84726142766, 84722411345, 84717959966, 84712788630, 84706897339, 84700286098, 84692954912, 84684903788, 84676132735, 84666641763,
  84656430883, 84645500109, 84633849456, 84621478940, 84608388578, 84594578389, 84580048394, 84564798615, 84548829075, 84532139799,
  84514730812, 84496602142, 84477753816, 84458185865, 84437898319, 84416891209, 84395164568, 84372718429, 84349552827, 84325667798,
  84301063377, 84275739601, 84249696508, 84222934136, 84195452523, 84167251709, 84138331733, 84108692634, 84078334452, 84047257228,
  84015461001, 83982945811, 83949711697, 83915758699, 83881086856, 83845696206, 83809586787, 83772758637, 83735211791, 83696946284,
  83657962151, 83618259425, 83577838137, 83536698317, 83494839993, 83452263192, 83408967939, 83364954256, 83320222163, 83274771678,
  83228602816, 83181715589, 83134110006, 83085786073, 83036743793, 82986983165, 82936504183, 82885306839, 82833391120, 82780757008,
  82727404480, 82673333508, 82618544059, 82563036095, 82506809570, 82449864434, 82392200629, 82333818090, 82274716745, 82214896514,
  82154357308, 82093099031, 82031121576, 81968424827, 81905008658, 81840872932, 81776017500, 81710442201, 81644146860, 81577131288,
  81509395281, 81440938619, 81371761063, 81301862394, 81231242409, 81159900924, 81087837770, 81015052795, 80941545862, 80867316855,
  80792365669, 80716692213, 80640296411, 80563178201, 80485337534, 80406774375, 80327488702, 80247480505, 80166749786, 80085296558,
  80003120847, 79920222688, 79836602129, 79752259226, 79667194045, 79581406663, 79494897164, 79407665642, 79319712199, 79231036945,
  79141639997, 79051521480, 78960681526, 78869120274, 78776837868, 78683834458, 78590110200, 78495665256, 78400499791, 78304613975,
  78208007982, 78110681990, 78012636181, 77913870744, 77814385882, 77714181798, 77613258696, 77511616782, 77409256262, 77306177342,
  77202380229, 77097865127, 76992632246, 76886681794, 76780013977, 76672628998, 76564527058, 76455708355, 76346173084, 76235921436,
  76124953598, 76013269753, 75900870079, 75787754750, 75673923934, 75559377793, 75444116484, 75328140156, 75211448955, 75094043020,
  74975922482, 74857087464, 74737538079, 74617274431, 74496296616, 74374604719, 74252198814, 74129078963, 74005245218, 73880697620,
  73755436196, 73629460960, 73502771912, 73375369041, 73247252322, 73118421711, 72988877151, 72858618568, 72727645869, 72595958947,
  72463557673, 72330441903, 72196611470, 72062066188, 71926805851, 71790830229, 71654139070, 71516732099, 71378609016, 71239769495,
  71100213184, 70959939704, 70818948646, 70677239572, 70534812015, 70391665474, 70247799416, 70103213271, 69957906433, 69811878257,
  69665128058, 69517655110, 69369458642, 69220537836, 69070891827, 68920519698, 68769420479, 68617593140, 68465036593, 68311749684,
  68157731190, 68002979815, 67847494185, 67691272841, 67534314231, 67376616704, 67218178500, 67058997736, 66899072396, 66738400310,
  66576979134, 66414806314, 66251883972, 66088214276, 65923799274, 65758640853, 65592740945, 65426101446, 65258724935, 65090612631,
  64921766359, 64752187909, 64581879034, 64410841447, 64239076827, 64066586813, 63893373008, 63719436932, 63544780112, 63369404039,
  63193310166, 63016499907, 62838974639, 62660735652, 62481784248, 62302121689, 62121749200, 61940667966, 61758879084, 61576383662,
  61393182769, 61209277435, 61024668650, 60839357365, 60653344490, 60466630896, 60279217360, 60091104671, 59902293577, 59712784786,
  59522578964, 59331676735, 59140079356, 58947788600, 58754804831, 58561128485, 58366759839, 58171699125, 57975946648, 57779502549,
  57582366923, 57384540550, 57186023426, 56986815499, 56786916669, 56586326788, 56385045658, 56183073031, 55980408741, 55777052437,
  55573003715, 55368262120, 55162827279, 54956698626, 54749875540, 54542357485, 54334143724, 54125233903, 53915627310, 53705323022,
  53494320054, 53282617356, 53070213814, 52857108407, 52643299886, 52428786930, 52213568149, 51997642080, 51781007357, 51563662364,
  51345605405, 51126834704, 50907348667, 50687145486, 50466222865, 50244578838, 50022211250, 49799117677, 49575295912, 49350743304,
  49125457493, 48899435566, 48672674794, 48445172250, 48216924867, 47987929481, 47758182764, 47527681219, 47296421230, 47064399026,
  46831610679, 46598052106, 46363719009, 46128607090, 45892711660, 45656027821, 45418550455, 45180274207, 44941193470, 44701302375,
  44460594762, 44219064169, 43976703805, 43733506612, 43489465034, 43244571096, 42998816371, 42752191930, 42504688292, 42256295369,
  42007002393, 41756797866, 41505669370, 41253603498, 41000585700, 40746600080, 40491629151, 40235653472, 39978651199, 39720597421,
  39461462441, 39201851813, 38941773459, 38681214000, 38420154451, 38158602755, 37896556030, 37634104972, 37371075280, 37107547241,
  36843517842, 36578984031, 36313942712, 36048390748, 35782324956, 35515742111, 35248633037, 34981000322, 34712840597, 34444150446,
  34174926401, 33905164943, 33634856309, 33364003072, 33092601551, 32820648020, 32548138670, 32275063180, 32001424109, 31727217493,
  31452439277, 31177085352, 30901151542, 30624633605, 30347527224, 30069821086, 29791517663, 29512612417, 29233100729, 28952977899,
  28672239146, 28390967376, 28109230967, 27826848581, 27543829830, 27260154435, 26975816895, 26690826998, 26405163656, 26118821076,
  25831888374, 25544264358, 25255942847, 24966917565, 24677182074, 24386729819, 24095554123, 23803665283, 23511039136, 23217668561,
  22923546242, 22628682734, 22333052356, 22036647319, 21739478331, 21441518454, 21142816881, 20843326753, 20543019814, 20241887059,
  19939919210, 19637106771, 19333460852, 19028950542, 18723565559, 18417295363, 18110129073, 17802078001, 17493108133, 17183207612,
  16872364250, 16560599789, 16247885079, 15934154737, 15619449311, 15303742329, 14986996676, 14669238211, 14350406774, 14030537789,
  13709556861, 13387485190, 13064293986, 12739962425, 12414474597, 12087806229, 11759931844, 11430832544, 11100484695, 10768863798,
  10435946128, 10101699374, 9766119500, 9429151175, 9090762570, 8750920127, 8409588112, 8066728330, 7722301001, 7376262570,
  7028567612, 6679166788, 6328018652, 5975051340, 5620203054, 5263406765, 4904588951, 4543668923, 4180558256, 3815158388,
  3447363759, 3077043274, 2704055968, 2328239739, 1949405001, 1567329233, 1181740775, 792307849, 398609988, 0]

private def c169_out : List Nat :=
[0, 327280052, 653924170, 979932071, 1305303474, 1630038098, 1954135663, 2277595889, 2600418498, 2922603212,
  3244149754, 3565057847, 3885327215, 4204957583, 4523948676, 4842300221, 5160011944, 5477083573, 5793514836, 6109305462,
  6424455181, 6738963723, 7052830820, 7366056202, 7678639603, 7990580755, 8301879392, 8612535249, 8922548060, 9231917562,
  9540643491, 9848725584, 10156163580, 10462957217, 10769106234, 11074610371, 11379469369, 11683682969, 11987250913, 12290172944,
  12592448805, 12894078241, 13195060996, 13495396816, 13795085447, 14094126636, 14392520130, 14690265678, 14987363028, 15283811930,
  15579612135, 15874763393, 16169265456, 16463118076, 16756321007, 17048874002, 17340776815, 17632029202, 17922630918, 18212581720,
  18501881364, 18790529609, 19078526213, 19365870935, 19652563535, 19938603774, 20223991412, 20508726212, 20792807936, 21076236347,
  21359011209, 21641132286, 21922599344, 22203412149, 22483570467, 22763074066, 23041922713, 23320116177, 23597654227, 23874536633,
  24150763166, 24426333596, 24701247696, 24975505238, 25249105995, 25522049741, 25794336251, 26065965300, 26336936663, 26607250118,
  26876905441, 27145902410, 27414240803, 27681920399, 27948940978, 28215302320, 28481004207, 28746046419, 29010428739, 29274150950,
  29537212836, 29799614180, 30061354768, 30322434385, 30582852816, 30842609849, 31101705271, 31360138869, 31617910432, 31875019750,
  32131466612, 32387250808, 32642372130, 32896830369, 33150625317, 33403756768, 33656224514, 33908028350, 34159168071, 34409643472,
  34659454348, 34908600497, 35157081715, 35404897801, 35652048552, 35898533768, 36144353248, 36389506793, 36633994203, 36877815280,
  37120969826, 37363457643, 37605278535, 37846432305, 38086918758, 38326737699, 38565888934, 38804372268, 39042187509, 39279334464,
  39515812941, 39751622749, 39986763697, 40221235595, 40455038254, 40688171484, 40920635098, 41152428907, 41383552724, 41614006363,
  41843789638, 42072902364, 42301344355, 42529115428, 42756215399, 42982644086, 43208401305, 43433486876, 43657900617, 43881642347,
  44104711887, 44327109057, 44548833678, 44769885573, 44990264563, 45209970472, 45429003123, 45647362341, 45865047951, 46082059777,
  46298397646, 46514061385, 46729050821, 46943365781, 47157006094, 47369971589, 47582262095, 47793877442, 48004817462, 48215081985,
  48424670843, 48633583869, 48841820896, 49049381757, 49256266287, 49462474320, 49668005692, 49872860239, 50077037797, 50280538203,
  50483361294, 50685506909, 50886974887, 51087765066, 51287877287, 51487311390, 51686067215, 51884144604, 52081543399, 52278263443,
  52474304578, 52669666648, 52864349497, 53058352969, 53251676909, 53444321163, 53636285577, 53827569997, 54018174270, 54208098244,
  54397341766, 54585904685, 54773786849, 54960988108, 55147508311, 55333347308, 55518504950, 55702981088, 55886775573, 56069888256,
  56252318990, 56434067628, 56615134023, 56795518028, 56975219497, 57154238284, 57332574245, 57510227234, 57687197107, 57863483720,
  58039086930, 58214006593, 58388242567, 58561794709, 58734662878, 58906846932, 59078346730, 59249162132, 59419292998, 59588739189,
  59757500565, 59925576987, 60092968317, 60259674418, 60425695152, 60591030383, 60755679974, 60919643789, 61082921693, 61245513551,
  61407419229, 61568638593, 61729171509, 61889017845, 62048177468, 62206650246, 62364436048, 62521534743, 62677946200, 62833670290,
  62988706884, 63143055853, 63296717068, 63449690402, 63601975728, 63753572920, 63904481851, 64054702396, 64204234429, 64353077827,
  64501232466, 64648698222, 64795474973, 64941562596, 65086960970, 65231669974, 65375689488, 65519019392, 65661659566, 65803609892,
  65944870251, 66085440526, 66225320600, 66364510356, 66503009678, 66640818451, 66777936561, 66914363892, 67050100332, 67185145767,
  67319500084, 67453163172, 67586134918, 67718415212, 67850003944, 67980901003, 68111106280, 68240619666, 68369441053, 68497570332,
  68625007396, 68751752139, 68877804453, 69003164233, 69127831373, 69251805768, 69375087312, 69497675902, 69619571434, 69740773804,
  69861282909, 69981098646, 70100220912, 70218649605, 70336384624, 70453425866, 70569773230, 70685426616, 70800385922, 70914651047,
  71028221891, 71141098354, 71253280335, 71364767735, 71475560453, 71585658389, 71695061443, 71803769514, 71911782503, 72019100309,
  72125722832, 72231649971, 72336881625, 72441417694, 72545258075, 72648402667, 72750851367, 72852604073, 72953660681, 73054021088,
  73153685191, 73252652886, 73350924069, 73448498636, 73545376483, 73641557506, 73737041602, 73831828667, 73925918598, 74019311292,
  74112006645, 74204004556, 74295304922, 74385907642, 74475812615, 74565019740, 74653528916, 74741340044, 74828453025, 74914867761,
  75000584154, 75085602107, 75169921524, 75253542309, 75336464367, 75418687604, 75500211927, 75581037244, 75661163463, 75740590493,
  75819318245, 75897346630, 75974675559, 76051304946, 76127234705, 76202464750, 76276994998, 76350825365, 76423955769, 76496386128,
  76568116363, 76639146395, 76709476145, 76779105537, 76848034495, 76916262943, 76983790808, 77050618017, 77116744498, 77182170180,
  77246894993, 77310918868, 77374241737, 77436863533, 77498784191, 77560003644, 77620521829, 77680338682, 77739454141, 77797868144,
  77855580630, 77912591539, 77968900812, 78024508390, 78079414215, 78133618230, 78187120378, 78239920604, 78292018852, 78343415067,
  78394109195, 78444101181, 78493390973, 78541978517, 78589863761, 78637046652, 78683527138, 78729305167, 78774380687, 78818753646,
  78862423992, 78905391673, 78947656638, 78989218834, 79030078210, 79070234712, 79109688288, 79148438884, 79186486447, 79223830922,
  79260472254, 79296410387, 79331645264, 79366176828, 79400005021, 79433129783, 79465551053, 79497268769, 79528282868, 79558593284,
  79588199951, 79617102801, 79645301763, 79672796765, 79699587733, 79725674591, 79751057259, 79775735656, 79799709697, 79822979295,
  79845544360, 79867404798, 79888560512, 79909011402, 79928757362, 79947798284, 79966134054, 79983764554, 80000689661, 80016909246,
  80032423175, 80047231307, 80061333495, 80074729585, 80087419414, 80099402812, 80110679622, 80121249702, 80131112924, 80140269175,
  80148718353, 80156460367, 80163495139, 80169822602, 80175442700, 80180355389, 80184560635, 80188058415, 80190848717, 80192931538,
  80194306887, 80194974782, 80194935250, 80194188328, 80192734063, 80190572510, 80187703734, 80184127808, 80179844814, 80174854842,
  80169157992, 80162754373, 80155644099, 80147827294, 80139304088, 80130074619, 80120139033, 80109497481, 80098150122, 80086097122,
  80073338652, 80059874890, 80045706021, 80030832235, 80015253727, 79998970699, 79981983359, 79964291919, 79945896597, 79926797616,
  79906995202, 79886489590, 79865281016, 79843369721, 79820755950, 79797439952, 79773421980, 79748702290, 79723281142, 79697158800,
  79670335530, 79642811602, 79614587288, 79585662863, 79556038605, 79525714793, 79494691710, 79462969640, 79430548869, 79397429685,
  79363612377, 79329097236, 79293884554, 79257974623, 79221367737, 79184064191, 79146064281, 79107368301, 79067976548, 79027889317,
  78987106905, 78945629606, 78903457716, 78860591529, 78817031339, 78772777441, 78727830137, 78682189724, 78635856500, 78588830759,
  78541112793, 78492702893, 78443601346, 78393808436, 78343324448, 78292149663, 78240284359, 78187728810, 78134483285, 78080548051,
  78025923368, 77970609495, 77914606684, 77857915183, 77800535234, 77742467075, 77683710939, 77624267052, 77564135636, 77503316905,
  77441811070, 77379618335, 77316738898, 77253172949, 77188920670, 77123982237, 77058357817, 76992047570, 76925051647, 76857370190,
  76789003332, 76719951197, 76650213901, 76579791548, 76508684233, 76436892041, 76364415047, 76291253313, 76217406891, 76142875820,
  76067660127, 75991759827, 75915174921, 75837905398, 75759951231, 75681312381, 75601988793, 75521980396, 75441287104, 75359908815,
  75277845410, 75195096752, 75111662685, 75027543036, 74942737611, 74857246197, 74771068560, 74684204444, 74596653571, 74508415639,
  74419490321, 74329877265, 74239576092, 74148586395, 74056907738, 73964539655, 73871481647, 73777733182, 73683293693, 73588162575,
  73492339183, 73395822831, 73298612788, 73200708276, 73102108467, 73002812477, 72902819365, 72802128125, 72700737681, 72598646882,
  72495854491, 72392359174, 72288159489, 72183253859, 72077644157, 71971332598, 71864321545, 71756612789, 71648208100, 71539109200,
  71429317816, 71318835654, 71207664399, 71095805714, 70983261215, 70870032523, 70756121238, 70641528939, 70526257184, 70410307482,
  70293681295, 70176380117, 70058405476, 69939758769, 69820441344, 69700454638, 69579800041, 69458478947, 69336492873, 69213843113,
  69090530912, 68966557522, 68841924232, 68716632251, 68590682767, 68464076945, 68336815930, 68208900844, 68080332818, 67951112962,
  67821242332, 67690721964, 67559552901, 67427736165, 67295272819, 67162163841, 67028410089, 66894012465, 66758971847, 66623289646,
  66486966232, 66350002448, 66212399114, 66074157028, 65935276965, 65795759676, 65655605888, 65514816307, 65373391578, 65231332359,
  65088639284, 64945312962, 64801353979, 64656762896, 64511540213, 64365686443, 64219202073, 64072087566, 63924343360, 63775969827,
  63626967355, 63477336304, 63327077009, 63176189778, 63024674893, 62872532608, 62719763152, 62566366684, 62412343377, 62257693377,
  62102416800, 61946513736, 61789984244, 61632828873, 61475048575, 61316643223, 61157612746, 60997956955, 60837675629, 60676768607,
  60515235602, 60353076297, 60190290902, 60026879028, 59862840252, 59698174116, 59532880126, 59366957752, 59200406429, 59033225655,
  58865414788, 58696973148, 58527900015, 58358194737, 58187856513, 58016884501, 57845277926, 57673035860, 57500157670, 57326642450,
  57152489133, 56977696603, 56802263697, 56626189203, 56449471980, 56272110713, 56094104032, 55915450514, 55736148679, 55556197123,
  55375594249, 55194338399, 55012427853, 54829861030, 54646636184, 54462751195, 54278204193, 54092993163, 53907115883, 53720570296,
  53533354002, 53345464823, 53156900156, 52967657537, 52777734346, 52587127856, 52395835261, 52203853628, 52011179890, 51817810888,
  51623743339, 51428973836, 51233498850, 51037314683, 50840417634, 50642803696, 50444468697, 50245408291, 50045617946, 49845092930,
  49643828303, 49441818896, 49239059301, 49035543850, 48831266663, 48626221467, 48420401661, 48213800285, 48006409984, 47798222967,
  47589230965, 47379425172, 47168796208, 46957333970, 46745027577, 46531865248, 46317834144, 46102920178, 45887107725, 45670379268,
  45452714864, 45234090477, 45015076549, 44795732919, 44576086833, 44356043869, 44135602225, 43914755813, 43693507057, 43471854098,
  43249795055, 43027328029, 42804446712, 42581153555, 42357446597, 42133323856, 41908783331, 41683818477, 41458422664, 41232602934,
  41006366414, 40779692493, 40552574312, 40325028418, 40097047920, 39868635357, 39639812418, 39410543328, 39180820943, 38950647755,
  38720031191, 38488959046, 38257428890, 38025438255, 37792984663, 37560065594, 37326683603, 37092836140, 36858515452, 36623718883,
  36388449021, 36152703177, 35916489272, 35679793923, 35442598144, 35204909873, 34966726227, 34728137898, 34488970583, 34249304566,
  34009136831, 33768464323, 33527283943, 33285592550, 33043386959, 32800663941, 32557414317, 32313640672, 32069339634, 31824507782,
  31579141645, 31333237701, 31086786183, 30839789661, 30592244449, 30344146817, 30095492954, 29846272534, 29596488111, 29346135718,
  29095211294, 28843710727, 28591629838, 28338964378, 28085710027, 27831855466, 27577403163, 27322348575, 27066687078, 26810413967,
  26553524455, 26296101443, 26038213304, 25779678693, 25520507218, 25260678593, 25000187312, 24739043156, 24477225031, 24214727137,
  23951638584, 23687858173, 23423379716, 23158196930, 22892303370, 22625692473, 22358357554, 22090308902, 21821522347, 21551990758,
  21281706811, 21010681052, 20738887792, 20466319231, 20192986068, 19918861354, 19643994273, 19368337955, 19091864133, 18814563790,
  18536427637, 18257446166, 17977630474, 17696949637, 17415393360, 17132951088, 16849611926, 16565387171, 16280242794, 15994166922,
  15707147349, 15419205800, 15130313106, 14840403866, 14549518608, 14257630839, 13964703422, 13670762194, 13375746971, 13079693151,
  12782526314, 12484267633, 12184888287, 11884367422, 11582689097, 11279829004, 10975761630, 10670468039, 10363924556, 10056106639,
  9746990516, 9436543827, 9124762483, 8811591096, 8496997777, 8180948900, 7863408661, 7544338786, 7223699411, 6901446888,
  6577535689, 6251916363, 5924547337, 5595356607, 5264282217, 4931256959, 4596207107, 4259051735, 3919702142, 3578059441,
  3234017681, 2887445291, 2538200708, 2186121062, 1831015745, 1472660803, 1110782428, 745045259, 375021668, 0]

private def c170_m0 : List Nat :=
[0, 294633890, 588665077, 882093515, 1174919157, 1467141956, 1758761867, 2049778842, 2340192836, 2630003803,
  2919211696, 3207816470, 3495818079, 3783216478, 4070011621, 4356203463, 4641791958, 4926777061, 5211158728, 5494936913,
  5778111572, 6060682660, 6342650132, 6624013944, 6904774052, 7184930412, 7464482979, 7743431710, 8021776561, 8299517488,
  8576654448, 8853187397, 9129116292, 9404441090, 9679161748, 9953278223, 10226790472, 10499698453, 10772002123, 11043701440,
  11314796362, 11585286847, 11855172853, 12124454338, 12393131260, 12661203578, 12928671251, 13195534238, 13461792497, 13727445988,
  13992494670, 14256938502, 14520777444, 14784011455, 15046640496, 15308664526, 15570083506, 15830897396, 16091106157, 16350709749,
  16609708133, 16868101270, 17125889121, 17383071647, 17639648810, 17895620572, 18150986894, 18405747738, 18659903067, 18913452842,
  19166397026, 19418735582, 19670468473, 19921595661, 20172117110, 20422032783, 20671342643, 20920046654, 21168144780, 21415636985,
  21662523233, 21908803488, 22154477715, 22399545879, 22644007944, 22887863875, 23131113638, 23373757198, 23615794521, 23857225572,
  24098050317, 24338268722, 24577880754, 24816886378, 25055285562, 25293078272, 25530264475, 25766844138, 26002817229, 26238183715,
  26472943563, 26707096741, 26940643217, 27173582960, 27405915937, 27637642117, 27868761469, 28099273961, 28329179562, 28558478241,
  28787169967, 29015254710, 29242732439, 29469603124, 29695866734, 29921523239, 30146572610, 30371014816, 30594849828, 30818077616,
  31040698151, 31262711403, 31484117344, 31704915944, 31925107174, 32144691005, 32363667408, 32582036354, 32799797815, 33016951762,
  33233498167, 33449437001, 33664768236, 33879491843, 34093607795, 34307116063, 34520016619, 34732309436, 34943994485, 35155071738,
  35365541168, 35575402747, 35784656447, 35993302241, 36201340101, 36408770000, 36615591911, 36821805806, 37027411658, 37232409440,
  37436799125, 37640580686, 37843754096, 38046319328, 38248276356, 38449625153, 38650365693, 38850497949, 39050021895, 39248937505,
  39447244753, 39644943613, 39842034059, 40038516065, 40234389606, 40429654657, 40624311192, 40818359186, 41011798614, 41204629451,
  41396851672, 41588465253, 41779470169, 41969866396, 42159653910, 42348832687, 42537402703, 42725363935, 42912716359, 43099459952,
  43285594691, 43471120553, 43656037516, 43840345557, 44024044654, 44207134785, 44389615928, 44571488062, 44752751165, 44933405216,
  45113450194, 45292886078, 45471712848, 45649930484, 45827538966, 46004538274, 46180928388, 46356709290, 46531880960, 46706443380,
  46880396531, 47053740396, 47226474956, 47398600194, 47570116092, 47741022633, 47911319800, 48081007577, 48250085948, 48418554896,
  48586414406, 48753664463, 48920305052, 49086336157, 49251757764, 49416569859, 49580772428, 49744365458, 49907348935, 50069722846,
  50231487178, 50392641919, 50553187057, 50713122580, 50872448476, 51031164734, 51189271344, 51346768294, 51503655574, 51659933174,
  51815601085, 51970659297, 52125107800, 52278946586, 52432175646, 52584794971, 52736804554, 52888204387, 53038994462, 53189174772,
  53338745310, 53487706069, 53636057042, 53783798223, 53930929606, 54077451186, 54223362956, 54368664912, 54513357048, 54657439359,
  54800911840, 54943774487, 55086027296, 55227670262, 55368703381, 55509126649, 55648940062, 55788143617, 55926737310, 56064721137,
  56202095096, 56338859183, 56475013395, 56610557729, 56745492181, 56879816749, 57013531430, 57146636220, 57279131117, 57411016118,
  57542291219, 57672956417, 57803011709, 57932457092, 58061292562, 58189518115, 58317133748, 58444139456, 58570535236, 58696321083,
  58821496992, 58946062958, 59070018975, 59193365038, 59316101141, 59438227278, 59559743441, 59680649623, 59800945816, 59920632011,
  60039708200, 60158174372, 60276030517, 60393276624, 60509912681, 60625938675, 60741354594, 60856160423, 60970356149, 61083941757,
  61196917232, 61309282560, 61421037725, 61532182711, 61642717503, 61752642086, 61861956443, 61970660559, 62078754418, 62186238004,
  62293111302, 62399374296, 62505026971, 62610069312, 62714501304, 62818322933, 62921534185, 63024135046, 63126125502, 63227505540,
  63328275148, 63428434313, 63527983024, 63626921270, 63725249041, 63822966326, 63920073116, 64016569402, 64112455176, 64207730430,
  64302395158, 64396449353, 64489893010, 64582726124, 64674948691, 64766560708, 64857562173, 64947953083, 65037733438, 65126903237,
  65215462482, 65303411173, 65390749313, 65477476905, 65563593953, 65649100462, 65733996437, 65818281885, 65901956814, 65985021231,
  66067475145, 66149318567, 66230551507, 66311173977, 66391185989, 66470587556, 66549378693, 66627559415, 66705129738, 66782089678,
  66858439253, 66934178481, 67009307381, 67083825973, 67157734278, 67231032318, 67303720115, 67375797692, 67447265072, 67518122281,
  67588369343, 67658006285, 67727033133, 67795449915, 67863256658, 67930453392, 67997040146, 68063016949, 68128383833, 68193140829,
  68257287968, 68320825283, 68383752807, 68446070573, 68507778616, 68568876969, 68629365668, 68689244747, 68748514243, 68807174191,
  68865224627, 68922665588, 68979497110, 69035719230, 69091331986, 69146335414, 69200729551, 69254514435, 69307690103, 69360256593,
  69412213941, 69463562184, 69514301360, 69564431505, 69613952655, 69662864846, 69711168114, 69758862495, 69805948023, 69852424733,
  69898292658, 69943551832, 69988202287, 70032244054, 70075677165, 70118501650, 70160717538, 70202324857, 70243323634, 70283713896,
  70323495667, 70362668971, 70401233830, 70439190264, 70476538293, 70513277935, 70549409206, 70584932121, 70619846691, 70654152928,
  70687850840, 70720940434, 70753421713, 70785294680, 70816559335, 70847215674, 70877263692, 70906703381, 70935534729, 70963757723,
  70991372345, 71018378574, 71044776386, 71070565754, 71095746646, 71120319027, 71144282858, 71167638095, 71190384690, 71212522591,
  71234051740, 71254972074, 71275283525, 71294986020, 71314079479, 71332563817, 71350438941, 71367704752, 71384361144, 71400408003,
  71415845206, 71430672621, 71444890108, 71458497535, 71471494779, 71483881730, 71495658288, 71506824362, 71517379869, 71527324735,
  71536658895, 71545382289, 71553494867, 71560996587, 71567887412, 71574167314, 71579836273, 71584894273, 71589341308, 71593177377,
  71596402485, 71599016644, 71601019872, 71602412194, 71603193640, 71603364245, 71602924050, 71601873103, 71600211457, 71597939170,
  71595056306, 71591562933, 71587459124, 71582744957, 71577420513, 71571485879, 71564941145, 71557786404, 71550021756, 71541647302,
  71532663147, 71523069401, 71512866176, 71502053588, 71490631755, 71478600800, 71465960848, 71452712026, 71438854463, 71424388294,
  71409313654, 71393630680, 71377339510, 71360440285, 71342933148, 71324818243, 71306095716, 71286765714, 71266828386, 71246283881,
  71225132349, 71203373942, 71181008812, 71158037111, 71134458993, 71110274610, 71085484117, 71060087666, 71034085411, 71007477505,
  70980264101, 70952445351, 70924021406, 70894992417, 70865358534, 70835119905, 70804276679, 70772829001, 70740777016, 70708120866,
  70674860693, 70640996636, 70606528832, 70571457419, 70535782538, 70499504327, 70462622921, 70425138452, 70387051049, 70348360836,
  70309067934, 70269172460, 70228674530, 70187574255, 70145871742, 70103567094, 70060660407, 70017151774, 69973041281, 69928329010,
  69883015037, 69837099432, 69790582260, 69743463579, 69695743442, 69647421894, 69598498974, 69548974715, 69498849144, 69448122281,
  69396794139, 69344864722, 69292334027, 69239202042, 69185468747, 69131134113, 69076198102, 69020660667, 68964521751, 68907781288,
  68850439202, 68792495405, 68733949800, 68674802279, 68615052724, 68554701003, 68493746973, 68432190480, 68370031355, 68307269417,
  68243904472, 68179936312, 68115364715, 68050189443, 67984410245, 67918026853, 67851038982, 67783446333, 67715248587, 67646445410,
  67577036447, 67507021325, 67436399652, 67365171015, 67293334981, 67220891095, 67147838879, 67074177830, 66999907423, 66925027105,
  66849536298, 66773434395, 66696720760, 66619394726, 66541455596, 66462902638, 66383735086, 66303952135, 66223552942, 66142536622,
  66060902246, 65978648837, 65895775369, 65812280761, 65728163875, 65643423508, 65558058390, 65472067173, 65385448426, 65298200623,
  65210322129, 65121811176, 65032669204, 64942897633, 64852498227, 64761472901, 64669823001, 64577549857, 64484654753, 64391138982,
  64297003816, 64202250511, 64106880302, 64010894382, 63914293950, 63817080186, 63719254253, 63620817293, 63521770406, 63422114644,
  63321851094, 63220980881, 63119505000, 63017424400, 62914740123, 62811453163, 62707564524, 62603075331, 62497986493, 62392298870,
  62286013333, 62179130791, 62071652076, 61963578000, 61854909357, 61745646921, 61635791447, 61525343701, 61414304428, 61302674324,
  61190454065, 61077644339, 60964245813, 60850259197, 60735685119, 60620524091, 60504776668, 60388443386, 60271525311, 60154022476,
  60035935388, 59917264533, 59798010375, 59678173357, 59557753903, 59436752414, 59315169270, 59193004794, 59070259324, 58946933175,
  58823026641, 58698539992, 58573473478, 58447827288, 58321601627, 58194796675, 58067412591, 57939449509, 57810907502, 57681786658,
  57552087041, 57421808691, 57290951623, 57159515828, 57027501271, 56894907893, 56761735567, 56627984184, 56493653606, 56358743671,
  56223254189, 56087184943, 55950536205, 55813308648, 55675501874, 55537115544, 55398149201, 55258602359, 55118474593, 54977765355,
  54836474067, 54694600678, 54552144543, 54409104984, 54265481289, 54121272713, 53976478477, 53831097768, 53685129837, 53538573797,
  53391428725, 53243693661, 53095367711, 52946449837, 52796938960, 52646834070, 52496134006, 52344837901, 52192944619, 52040452865,
  51887361296, 51733668525, 51579373115, 51424473705, 51268968758, 51112856686, 50956135849, 50798804552, 50640861177, 50482303915,
  50323130897, 50163340195, 50002930018, 49841898415, 49680243062, 49517961887, 49355052674, 49191513002, 49027340616, 48862532920,
  48697087542, 48531001686, 48364272697, 48196897765, 48028873976, 47860198337, 47690867732, 47520878912, 47350228535, 47178913141,
  47006929145, 46834272843, 46660940363, 46486927832, 46312231073, 46136845747, 45960767342, 45783991163, 45606512316, 45428325702,
  45249425995, 45069807633, 44889464796, 44708391453, 44526581185, 44344027247, 44160722537, 43976659563, 43791830399, 43606226645,
  43419839369, 43232659067, 43044675519, 42855877730, 42666253814, 42475790831, 42284474603, 42092289422, 41899217700, 41705239439,
  41510330571, 41315033902, 41119347692, 40923331780, 40727013411, 40530298165, 40333184239, 40135665544, 39937744506, 39739419265,
  39540687940, 39341548632, 39141995032, 38942029592, 38741650352, 38540855329, 38339642522, 38138005386, 37935937290, 37733445278,
  37530536476, 37327190272, 37123399808, 36919181632, 36714528851, 36509444005, 36303948784, 36098007412, 35891612745, 35684767274,
  35477478428, 35269734001, 35061531563, 34852868645, 34643742771, 34434151420, 34224097146, 34013577401, 33802584431, 33591115580,
  33379173436, 33166755310, 32953869123, 32740501492, 32526633431, 32312272878, 32097416950, 31882156339, 31666316742, 31449978442,
  31233138425, 31015793634, 30797940972, 30579577297, 30360699424, 30141304124, 29921382218, 29700936290, 29479962969, 29258458835,
  29036420416, 28813844189, 28590720389, 28367051584, 28142834089, 27918064175, 27692738030, 27466845327, 27240388622, 27013363946,
  26785767240, 26557594391, 26328841219, 26099503477, 25869576844, 25639050000, 25407925414, 25176198543, 24943864764, 24710919370,
  24477357576, 24243262282, 24008701861, 23773494968, 23537651210, 23301150303, 23063986740, 22826170302, 22587679895, 22348509719,
  22108748884, 21868296191, 21627145452, 21385290384, 21142724542, 20899441363, 20655434161, 20410713227, 20165254389, 19919050518,
  19672094289, 19424396248, 19175930705, 18926689862, 18676684416, 18425887420, 18174348057, 17922019456, 17668873352, 17414900727,
  17160092292, 16904438539, 16647950565, 16390597445, 16132368885, 15873254331, 15613242887, 15352345850, 15090529190, 14827781035,
  14564089180, 14299475349, 14033910373, 13767328851, 13499771311, 13231211259, 12961611560, 12690998050, 12419310544, 12146584442,
  11872745322, 11597814358, 11321762729, 11044569582, 10766218975, 10486686600, 10205946944, 9923981071, 9640765306, 9356275106,
  9070486701, 8783367730, 8494914104, 8205070435, 7913804833, 7621083674, 7326871152, 7031128995, 6733817338, 6434892533,
  6134309052, 5832017443, 5527976134, 5222113122, 4914366449, 4604668909, 4292946774, 3979119120, 3663097244, 3344782261,
  3024068219, 2700823547, 2374906682, 2046154754, 1714377155, 1379349931, 1040799274, 698389823, 351693950, 0]

private def c170_out : List Nat :=
[0, 292799468, 584998464, 876596959, 1167594924, 1457992329, 1747789145, 2036985342, 2325580891, 2613575763,
  2900969929, 3187763360, 3473956027, 3759547901, 4044538953, 4328929154, 4612718476, 4895906890, 5178494367, 5460480879,
  5741866398, 6022650895, 6302834342, 6582416711, 6861397973, 7139778101, 7417557067, 7694734843, 7971311401, 8247286713,
  8522660752, 8797433490, 9071604899, 9345174953, 9618143624, 9890510884, 10162276707, 10433441066, 10704003933, 10973965282,
  11243325086, 11512083318, 11780239952, 12047794961, 12314748319, 12581100000, 12846849977, 13111998224, 13376544715, 13640489425,
  13903832327, 14166573396, 14428712606, 14690249931, 14951185346, 15211518826, 15471250346, 15730379880, 15988907404, 16246832892,
  16504156320, 16760877663, 17016996897, 17272513997, 17527428939, 17781741698, 18035452250, 18288560572, 18541066639, 18792970428,
  19044271915, 19294971077, 19545067890, 19794562330, 20043454375, 20291744001, 20539431186, 20786515906, 21032998139, 21278877863,
  21524155054, 21768829691, 22012901751, 22256371212, 22499238052, 22741502249, 22983163782, 23224222629, 23464678768, 23704532178,
  23943782837, 24182430725, 24420475820, 24657918101, 24894757548, 25130994140, 25366627856, 25601658676, 25836086579, 26069911546,
  26303133556, 26535752589, 26767768625, 26999181644, 27229991627, 27460198554, 27689802406, 27918803163, 28147200806, 28374995315,
  28602186672, 28828774858, 29054759854, 29280141640, 29504920199, 29729095511, 29952667558, 30175636322, 30398001784, 30619763925,
  30840922728, 31061478174, 31281430245, 31500778922, 31719524188, 31937666025, 32155204415, 32372139339, 32588470780, 32804198720,
  33019323141, 33233844025, 33447761354, 33661075111, 33873785278, 34085891836, 34297394768, 34508294057, 34718589684, 34928281632,
  35137369883, 35345854420, 35553735224, 35761012278, 35967685565, 36173755066, 36379220765, 36584082643, 36788340683, 36991994867,
  37195045178, 37397491598, 37599334110, 37800572697, 38001207341, 38201238024, 38400664730, 38599487441, 38797706140, 38995320809,
  39192331432, 39388737991, 39584540470, 39779738851, 39974333118, 40168323253, 40361709241, 40554491064, 40746668706, 40938242150,
  41129211380, 41319576380, 41509337133, 41698493624, 41887045836, 42074993754, 42262337362, 42449076644, 42635211585, 42820742169,
  43005668381, 43189990206, 43373707629, 43556820635, 43739329209, 43921233337, 44102533004, 44283228196, 44463318899, 44642805100,
  44821686784, 44999963938, 45177636549, 45354704603, 45531168087, 45707026989, 45882281296, 46056930995, 46230976075, 46404416523,
  46577252327, 46749483476, 46921109958, 47092131762, 47262548877, 47432361292, 47601568997, 47770171982, 47938170236, 48105563749,
  48272352512, 48438536515, 48604115749, 48769090205, 48933459875, 49097224750, 49260384821, 49422940081, 49584890522, 49746236136,
  49906976916, 50067112855, 50226643946, 50385570182, 50543891558, 50701608067, 50858719703, 51015226460, 51171128333, 51326425317,
  51481117407, 51635204599, 51788686887, 51941564268, 52093836737, 52245504291, 52396566926, 52547024639, 52696877426, 52846125285,
  52994768213, 53142806207, 53290239265, 53437067384, 53583290563, 53728908800, 53873922093, 54018330440, 54162133840, 54305332292,
  54447925795, 54589914348, 54731297950, 54872076600, 55012250297, 55151819042, 55290782833, 55429141671, 55566895555, 55704044484,
  55840588459, 55976527479, 56111861545, 56246590656, 56380714812, 56514234012, 56647148257, 56779457546, 56911161879, 57042261255,
  57172755674, 57302645135, 57431929637, 57560609180, 57688683762, 57816153381, 57943018037, 58069277727, 58194932449, 58319982201,
  58444426980, 58568266783, 58691501607, 58814131447, 58936156300, 59057576160, 59178391023, 59298600882, 59418205731, 59537205563,
  59655600371, 59773390146, 59890574879, 60007154560, 60123129179, 60238498724, 60353263183, 60467422543, 60580976792, 60693925916,
  60806269902, 60918008735, 61029142401, 61139670885, 61249594172, 61358912247, 61467625095, 61575732701, 61683235049, 61790132125,
  61896423913, 62002110398, 62107191565, 62211667399, 62315537886, 62418803011, 62521462760, 62623517119, 62724966075, 62825809615,
  62926047725, 63025680394, 63124707610, 63223129361, 63320945636, 63418156425, 63514761718, 63610761505, 63706155778, 63800944528,
  63895127748, 63988705431, 64081677571, 64174044162, 64265805199, 64356960678, 64447510595, 64537454947, 64626793732, 64715526949,
  64803654597, 64891176677, 64978093189, 65064404135, 65150109517, 65235209338, 65319703603, 65403592316, 65486875483, 65569553110,
  65651625205, 65733091775, 65813952830, 65894208379, 65973858432, 66052903001, 66131342097, 66209175734, 66286403925, 66363026684,
  66439044027, 66514455969, 66589262527, 66663463719, 66737059562, 66810050076, 66882435280, 66954215195, 67025389841, 67095959241,
  67165923416, 67235282390, 67304036186, 67372184829, 67439728344, 67506666756, 67573000092, 67638728378, 67703851641, 67768369910,
  67832283213, 67895591579, 67958295037, 68020393618, 68081887351, 68142776268, 68203060399, 68262739776, 68321814431, 68380284396,
  68438149703, 68495410384, 68552066473, 68608118002, 68663565004, 68718407512, 68772645559, 68826279179, 68879308404, 68931733267,
  68983553801, 69034770039, 69085382013, 69135389755, 69184793297, 69233592671, 69281787908, 69329379039, 69376366093, 69422749101,
  69468528091, 69513703092, 69558274131, 69602241235, 69645604431, 69688363743, 69730519196, 69772070812, 69813018614, 69853362623,
  69893102858, 69932239338, 69970772080, 70008701099, 70046026409, 70082748023, 70118865951, 70154380203, 70189290785, 70223597703,
  70257300959, 70290400555, 70322896489, 70354788757, 70386077354, 70416762271, 70446843496, 70476321016, 70505194813, 70533464867,
  70561131155, 70588193651, 70614652324, 70640507141, 70665758065, 70690405054, 70714448063, 70737887042, 70760721937, 70782952689,
  70804579235, 70825601505, 70846019426, 70865832917, 70885041893, 70903646261, 70921645923, 70939040773, 70955830699, 70972015579,
  70987595285, 71002569679, 71016938613, 71030701949, 71043859557, 71056411320, 71068357131, 71079696893, 71090430516, 71100557919,
  71110079028, 71118993778, 71127302111, 71135003976, 71142099331, 71148588140, 71154470374, 71159746011, 71164415036, 71168477441,
  71171933223, 71174782386, 71177024941, 71178660904, 71179690297, 71180113147, 71179929488, 71179139358, 71177742803, 71175739873,
  71173130623, 71169915112, 71166093406, 71161665573, 71156631686, 71150991824, 71144746067, 71137894502, 71130437217, 71122374306,
  71113705866, 71104431997, 71094552802, 71084068388, 71072978865, 71061284346, 71048984947, 71036080786, 71022571984, 71008458666,
  70993740958, 70978418987, 70962492883, 70945962777, 70928828803, 70911091096, 70892749792, 70873805029, 70854256945, 70834105681,
  70813351378, 70791994178, 70770034223, 70747471656, 70724306621, 70700539261, 70676169720, 70651198142, 70625624671, 70599449450,
  70572672621, 70545294328, 70517314712, 70488733914, 70459552074, 70429769331, 70399385822, 70368401684, 70336817052, 70304632058,
  70271846834, 70238461509, 70204476210, 70169891065, 70134706205, 70098921759, 70062537851, 70025554603, 69987972134, 69949790558,
  69911009986, 69871630526, 69831652283, 69791075358, 69749899848, 69708125846, 69665753438, 69622782706, 69579213727, 69535046573,
  69490281309, 69444917996, 69398956688, 69352397433, 69305240274, 69257485245, 69209132376, 69160181690, 69110633203, 69060486926,
  69009742860, 68958401001, 68906461334, 68853923838, 68800788482, 68747055228, 68692724027, 68637794822, 68582267546, 68526142122,
  68469418464, 68412096475, 68354176047, 68295657062, 68236539392, 68176822895, 68116507418, 68055592796, 67994078850, 67931965390,
  67869252211, 67805939096, 67742025811, 67677512110, 67612397730, 67546682393, 67480365805, 67413447656, 67345927619, 67277805347,
  67209080477, 67139752625, 67069821390, 66999286348, 66928147056, 66856403049, 66784053838, 66711098912, 66637537735, 66563369745,
  66488594352, 66413210940, 66337218864, 66260617447, 66183405981, 66105583725, 66027149902, 65948103698, 65868444260, 65788170693,
  65707282058, 65625777368, 65543655588, 65460915627, 65377556336, 65293576503, 65208974848, 65123750014, 65037900560, 64951424950,
  64864321538, 64776588549, 64688227404, 64599239507, 64509626605, 64419390596, 64328532810, 64237054560, 64144957114, 64052241748,
  63958909720, 63864962268, 63770400612, 63675225928, 63579439400, 63483042192, 63386035451, 63288420305, 63190197837, 63091369084,
  62991935119, 62891897051, 62791255860, 62690012480, 62588167938, 62485723213, 62382679295, 62279037294, 62174798104, 62069962571,
  61964531551, 61858505939, 61751886553, 61644674192, 61536869635, 61428473642, 61319486954, 61209910322, 61099744479, 60988990107,
  60877647869, 60765718439, 60653202471, 60540100661, 60426413624, 60312141859, 60197285908, 60081846294, 59965824069, 59849219255,
  59732032346, 59614263814, 59495914111, 59376983668, 59257472896, 59137382183, 59016711897, 58895462350, 58773633867, 58651226751,
  58528241283, 58404677722, 58280536306, 58155817212, 58030520633, 57904646738, 57778195674, 57651167563, 57523562468, 57395380465,
  57266621606, 57137285920, 57007373410, 56876884057, 56745817814, 56614174611, 56481954312, 56349156795, 56215781912, 56081829490,
  55947299328, 55812191199, 55676505364, 55540242486, 55403402156, 55265984025, 55127987626, 54989412463, 54850258099, 54710523977,
  54570209509, 54429314634, 54287838697, 54145781010, 54003140851, 53859917466, 53716110066, 53571717827, 53426739991, 53281175662,
  53135023907, 52988283757, 52840954309, 52693034514, 52544523285, 52395419603, 52245722297, 52095430492, 51944543042, 51793058643,
  51640975944, 51488293547, 51335010008, 51181123956, 51026633846, 50871538082, 50715835015, 50559522941, 50402600233, 50245065074,
  50086915586, 49928149833, 49768766016, 49608762176, 49448135980, 49286885348, 49125008056, 48962501674, 48799363940, 48635592250,
  48471184223, 48306137056, 48140448085, 47974114494, 47807133360, 47639501683, 47471216339, 47302274071, 47132671530, 46962405248,
  46791471632, 46619866971, 46447587386, 46274628996, 46100987618, 45926658904, 45751638336, 45575921211, 45399502628, 45222377481,
  45044540437, 44865985927, 44686708124, 44506700990, 44325958099, 44144472699, 43962237682, 43779245547, 43595488364, 43410957725,
  43225644691, 43039539752, 42852632681, 42664912477, 42476367246, 42286984044, 42096748684, 41905645453, 41713656757, 41520762591,
  41326938881, 41132727370, 40938126318, 40743195564, 40547962353, 40352332265, 40156303497, 39959869960, 39763034080, 39565793997,
  39368147830, 39170093679, 38971625237, 38772744955, 38573450873, 38373741008, 38173613359, 37973061381, 37772078443, 37570671589,
  37368847945, 37166586899, 36963881593, 36760748575, 36557180952, 36353181264, 36148771201, 35943914987, 35738605478, 35532845165,
  35326641477, 35119982208, 34912864928, 34705287168, 34497246451, 34288740258, 34079771142, 33870336555, 33660428743, 33450045050,
  33239188064, 33027855096, 32816054067, 32603771594, 32390988690, 32177713295, 31963942525, 31749767072, 31535012633, 31319759491,
  31104004632, 30887744999, 30670977495, 30453698978, 30235906263, 30017596120, 29798759372, 29579398602, 29359510439, 29139091462,
  28918138201, 28696647132, 28474608490, 28252024843, 28028892506, 27805207750, 27580966763, 27356159218, 27130787671, 26904848153,
  26678336605, 26451248914, 26223580900, 25995328316, 25766486841, 25537045155, 25307005727, 25076364014, 24845115392, 24613255156,
  24380778520, 24147768384, 23914293121, 23680171386, 23445412786, 23209997037, 22973918632, 22737187352, 22499782103, 22261697085,
  22023021408, 21783653873, 21543588292, 21302818382, 21061337698, 20819139677, 20576217633, 20332581857, 20088208177, 19843089464,
  19597218393, 19350605510, 19103225125, 18855069439, 18606149151, 18356437313, 18105983107, 17854739664, 17602678717, 17349791250,
  17096067973, 16841499378, 16586096562, 16329828600, 16072685198, 15814655802, 15555729516, 15295917637, 15035186135, 14773523138,
  14510916441, 14247387768, 13982907950, 13717411586, 13450939204, 13183464310, 12914949769, 12645421416, 12374819068, 12103178124,
  11830424162, 11556578356, 11281611885, 11005503896, 10728238447, 10449791230, 10170136732, 9889256017, 9607125410, 9323720368,
  9039017121, 8752983308, 8465614840, 8176856329, 7886675885, 7595039884, 7301912520, 7007255521, 6711029022, 6413189375,
  6113691052, 5812484601, 5509528450, 5204750596, 4898089081, 4589476698, 4278839721, 3966097224, 3651160506, 3333930681,
  3014301797, 2692142283, 2367310576, 2039643806, 1708951365, 1375009299, 1037543800, 696219507, 350608792, 0]

private def c171_out : List Nat :=
[0, 289968507, 579341044, 868117597, 1156298151, 1443882693, 1730871209, 2017263685, 2303060106, 2588260459,
  2872864730, 3156872905, 3440284970, 3723100911, 4005320715, 4286944368, 4567971856, 4848403165, 5128238281, 5407477191,
  5686119881, 5964166338, 6241616548, 6518470498, 6794728174, 7070389563, 7345454651, 7619923425, 7893795871, 8167071976,
  8439751727, 8711835110, 8983322113, 9254212722, 9524506924, 9794204706, 10063306055, 10331810958, 10599719402, 10867031374,
  11133746862, 11399865852, 11665388332, 11930314289, 12194643710, 12458376583, 12721512895, 12984052633, 13245995786, 13507342340,
  13768092284, 14028245605, 14287802291, 14546762329, 14805125708, 15062892415, 15320062439, 15576635767, 15832612388, 16087992290,
  16342775461, 16596961889, 16850551563, 17103544471, 17355940601, 17607739943, 17858942484, 18109548214, 18359557121, 18608969194,
  18857784422, 19106002793, 19353624297, 19600648923, 19847076660, 20092907498, 20338141425, 20582778431, 20826818505, 21070261637,
  21313107816, 21555357033, 21797009276, 22038064536, 22278522802, 22518384064, 22757648312, 22996315537, 23234385728, 23471858875,
  23708734969, 23945014000, 24180695958, 24415780834, 24650268618, 24884159301, 25117452874, 25350149327, 25582248650, 25813750835,
  26044655872, 26274963752, 26504674466, 26733788006, 26962304362, 27190223525, 27417545486, 27644270236, 27870397767, 28095928070,
  28320861136, 28545196956, 28768935521, 28992076823, 29214620853, 29436567603, 29657917064, 29878669227, 30098824083, 30318381624,
  30537341841, 30755704726, 30973470269, 31190638462, 31407209297, 31623182764, 31838558855, 32053337561, 32267518873, 32481102782,
  32694089279, 32906478355, 33118270001, 33329464208, 33540060967, 33750060269, 33959462105, 34168266465, 34376473341, 34584082723,
  34791094601, 34997508967, 35203325811, 35408545123, 35613166895, 35817191116, 36020617778, 36223446870, 36425678384, 36627312309,
  36828348636, 37028787356, 37228628459, 37427871936, 37626517776, 37824565971, 38022016510, 38218869385, 38415124585, 38610782101,
  38805841924, 39000304044, 39194168452, 39387435138, 39580104093, 39772175307, 39963648771, 40154524476, 40344802412, 40534482571,
  40723564943, 40912049519, 41099936290, 41287225247, 41473916382, 41660009685, 41845505148, 42030402762, 42214702519, 42398404410,
  42581508427, 42764014561, 42945922805, 43127233150, 43307945589, 43488060113, 43667576715, 43846495388, 44024816124, 44202538915,
  44379663755, 44556190636, 44732119552, 44907450495, 45082183459, 45256318438, 45429855425, 45602794414, 45775135399, 45946878374,
  46118023334, 46288570273, 46458519185, 46627870066, 46796622910, 46964777712, 47132334468, 47299293173, 47465653823, 47631416414,
  47796580941, 47961147401, 48125115791, 48288486107, 48451258345, 48613432503, 48775008577, 48935986565, 49096366465, 49256148274,
  49415331990, 49573917611, 49731905135, 49889294561, 50046085887, 50202279112, 50357874235, 50512871255, 50667270171, 50821070983,
  50974273690, 51126878292, 51278884789, 51430293182, 51581103470, 51731315654, 51880929734, 52029945711, 52178363586, 52326183360,
  52473405034, 52620028609, 52766054087, 52911481469, 53056310756, 53200541950, 53344175053, 53487210066, 53629646992, 53771485832,
  53912726588, 54053369262, 54193413857, 54332860374, 54471708815, 54609959183, 54747611479, 54884665706, 55021121865, 55156979959,
  55292239989, 55426901957, 55560965865, 55694431715, 55827299508, 55959569245, 56091240928, 56222314558, 56352790135, 56482667660,
  56611947134, 56740628557, 56868711928, 56996197248, 57123084515, 57249373729, 57375064888, 57500157990, 57624653033, 57748550014,
  57871848930, 57994549778, 58116652553, 58238157250, 58359063864, 58479372389, 58599082819, 58718195145, 58836709360, 58954625454,
  59071943418, 59188663241, 59304784911, 59420308417, 59535233746, 59649560885, 59763289822, 59876420542, 59988953031, 60100887275,
  60212223260, 60322960970, 60433100391, 60542641508, 60651584305, 60759928768, 60867674881, 60974822629, 61081371998, 61187322972,
  61292675536, 61397429676, 61501585377, 61605142626, 61708101408, 61810461710, 61912223518, 62013386819, 62113951601, 62213917852,
  62313285560, 62412054714, 62510225303, 62607797317, 62704770746, 62801145581, 62896921813, 62992099434, 63086678436, 63180658813,
  63274040558, 63366823665, 63459008129, 63550593946, 63641581113, 63731969626, 63821759483, 63910950682, 63999543222, 64087537103,
  64174932326, 64261728891, 64347926801, 64433526058, 64518526666, 64602928629, 64686731952, 64769936640, 64852542700, 64934550139,
  65015958965, 65096769187, 65176980814, 65256593856, 65335608323, 65414024228, 65491841582, 65569060399, 65645680693, 65721702477,
  65797125767, 65871950579, 65946176929, 66019804834, 66092834312, 66165265382, 66237098062, 66308332372, 66378968333, 66449005965,
  66518445289, 66587286328, 66655529104, 66723173640, 66790219959, 66856668086, 66922518046, 66987769863, 67052423564, 67116479174,
  67179936719, 67242796226, 67305057723, 67366721236, 67427786794, 67488254424, 67548124155, 67607396015, 67666070032, 67724146236,
  67781624655, 67838505317, 67894788252, 67950473489, 68005561056, 68060050982, 68113943295, 68167238024, 68219935197, 68272034841,
  68323536985, 68374441656, 68424748880, 68474458684, 68523571094, 68572086135, 68620003832, 68667324209, 68714047290, 68760173097,
  68805701652, 68850632976, 68894967089, 68938704010, 68981843758, 69024386349, 69066331798, 69107680120, 69148431329, 69188585435,
  69228142450, 69267102381, 69305465236, 69343231020, 69380399737, 69416971388, 69452945973, 69488323489, 69523103932, 69557287295,
  69590873569, 69623862742, 69656254800, 69688049727, 69719247502, 69749848103, 69779851505, 69809257678, 69838066591, 69866278208,
  69893892489, 69920909392, 69947328871, 69973150874, 69998375346, 70023002228, 70047031455, 70070462958, 70093296663, 70115532490,
  70137170355, 70158210166, 70178651826, 70198495231, 70217740270, 70236386826, 70254434773, 70271883978, 70288734297, 70304985579,
  70320637680, 70335690466, 70350143812, 70363997603, 70377251736, 70389906115, 70401960654, 70413415273, 70424269900, 70434524471,
  70444178929, 70453233225, 70461687316, 70469541166, 70476794746, 70483448034, 70489501014, 70494953676, 70499806017, 70504058039,
  70507709751, 70510761166, 70513212305, 70515063192, 70516313857, 70516964336, 70517014671, 70516464908, 70515315099, 70513565299,
  70511215568, 70508265971, 70504716576, 70500567456, 70495818688, 70490470351, 70484522529, 70477975310, 70470828784, 70463083046,
  70454738192, 70445794323, 70436251542, 70426109955, 70415369671, 70404030801, 70392093457, 70379557758, 70366423822, 70352691768,
  70338361718, 70323433795, 70307908124, 70291784832, 70275064046, 70257745896, 70239830511, 70221318023, 70202208563, 70182502264,
  70162199260, 70141299683, 70119803668, 70097711349, 70075022859, 70051738333, 70027857904, 70003381705, 69978309870, 69952642530,
  69926379817, 69899521861, 69872068792, 69844020738, 69815377826, 69786140182, 69756307929, 69725881190, 69694860084, 69663244730,
  69631035245, 69598231745, 69564834350, 69530843177, 69496258339, 69461079947, 69425308108, 69388942925, 69351984498, 69314432922,
  69276288292, 69237550697, 69198220222, 69158296948, 69117780951, 69076672301, 69034971062, 68992677295, 68949791054, 68906312388,
  68862241339, 68817577945, 68772322235, 68726474234, 68680033959, 68633001422, 68585376627, 68537159573, 68488350251, 68438948644,
  68388954728, 68338368468, 68287189824, 68235418745, 68183055172, 68130099036, 68076550259, 68022408754, 67967674423, 67912347158,
  67856426841, 67799913343, 67742806525, 67685106235, 67626812309, 67567924572, 67508442835, 67448366897, 67387696543, 67326431546,
  67264571663, 67202116637, 67139066196, 67075420053, 67011177905, 66946339432, 66880904297, 66814872146, 66748242606, 66681015286,
  66613189775, 66544765641, 66475742434, 66406119680, 66335896884, 66265073526, 66193649063, 66121622927, 66048994521, 65975763223,
  65901928381, 65827489313, 65752445305, 65676795611, 65600539449, 65523676001, 65446204410, 65368123777, 65289433160, 65210131569,
  65130217967, 65049691261, 64968550302, 64886793877, 64804420706, 64721429434, 64637818621, 64553586734, 64468732132, 64383253045,
  64297150866, 64210426972, 64123082720, 64035119810, 63946540091, 63857344850, 63767535354, 63677112828, 63586078505, 63494433599,
  63402179305, 63309316801, 63215847221, 63121771707, 63027091383, 62931807354, 62835920707, 62739432485, 62642343686, 62544655343,
  62446368524, 62347484172, 62248003182, 62147926543, 62047255196, 61945990093, 61844132306, 61741682692, 61638642061, 61535011233,
  61430791066, 61325982343, 61220585827, 61114602263, 61008032376, 60900876874, 60793136473, 60684811872, 60575903720, 60466412647,
  60356339294, 60245684282, 60134448276, 60022631857, 59910235494, 59797259698, 59683704961, 59569572301, 59454861713, 59339573659,
  59223708583, 59107266907, 58990249033, 58872655343, 58754486196, 58635741932, 58516422835, 58396529202, 58276061308, 58155019408,
  58033403734, 57911214496, 57788451846, 57665115950, 57541206952, 57416724973, 57291670111, 57166042403, 57039841901, 56913068632,
  56785722601, 56657803789, 56529312151, 56400247618, 56270610097, 56140399429, 56009615470, 55878258050, 55746326974, 55613822020,
  55480742939, 55347089969, 55212863746, 55078063841, 54942689885, 54806741392, 54670217847, 54533118795, 54395443660, 54257191835,
  54118363239, 53978957199, 53838973010, 53698409933, 53557267198, 53415543999, 53273239497, 53130352917, 52986883348, 52842829843,
  52698191416, 52552967150, 52407155983, 52260756813, 52113768607, 51966190181, 51818020645, 51669258840, 51519903449, 51369953111,
  51219406416, 51068261909, 50916518207, 50764173755, 50611226946, 50457676122, 50303519570, 50148755654, 49993382547, 49837398365,
  49680801162, 49523589132, 49365760307, 49207312351, 49048243176, 48888550552, 48728232045, 48567285387, 48405707971, 48243497411,
  48080650901, 47917165775, 47753039215, 47588268295, 47422850015, 47256781250, 47090058744, 46922679149, 46754638998, 46585934702,
  46416562552, 46246518673, 46075799188, 45904399919, 45732316527, 45559544499, 45386079142, 45211915565, 45037048672, 44861473143,
  44685183422, 44508173697, 44330437946, 44151969762, 43972762412, 43792808810, 43612101481, 43430632519, 43248393547, 43065375657,
  42881569376, 42696964514, 42511550115, 42325314334, 42138244280, 41950325828, 41761543335, 41571879287, 41381313773, 41189822837,
  40997945831, 40805681024, 40613026676, 40420042626, 40226756120, 40033072737, 39838990673, 39644503841, 39449614665, 39254321286,
  39058621823, 38862514377, 38665992640, 38469059063, 38271711685, 38073948525, 37875767581, 37677162307, 37478126074, 37278665924,
  37078788984, 36878474643, 36677716042, 36476529728, 36274908810, 36072855827, 35870392468, 35667482958, 35464120153, 35260306545,
  35056049561, 34851336996, 34646166420, 34440535365, 34234441353, 34027881864, 33820859453, 33613371570, 33405410462, 33196973473,
  32988063191, 32778676927, 32568822602, 32358486833, 32147650634, 31936321943, 31724497877, 31512269129, 31299461395, 31086154958,
  30872346803, 30658033875, 30443213075, 30227881262, 30012035251, 29795671813, 29578781769, 29361367704, 29143426246, 28924953974,
  28705947417, 28486403053, 28266311115, 28045674173, 27824488541, 27602750490, 27380456207, 27157595367, 26934170525, 26710177712,
  26485612868, 26260471881, 26034750572, 25808444692, 25581549921, 25354054940, 25125962217, 24897267209, 24667965292, 24438051761,
  24207521829, 23976458397, 23744929838, 23512754807, 23279942912, 23046473867, 22812342166, 22577557591, 22342099046, 22105960732,
  21869231759, 21631810928, 21393692051, 21154868845, 20915334865, 20675083548, 20434108209, 20192419137, 19949992162, 19706820153,
  19462895786, 19218229607, 18972795927, 18726586946, 18479613363, 18231848229, 17983340728, 17734043990, 17483929748, 17232988985,
  16981212412, 16728590521, 16475134409, 16220813152, 15965616455, 15709533763, 15452554182, 15194689007, 14935904210, 14676187918,
  14415527925, 14153945956, 13891412842, 13627863182, 13363337504, 13097809315, 12831241478, 12563659830, 12295004187, 12025309948,
  11754502691, 11482603590, 11209583824, 10935422540, 10660103795, 10383603282, 10105895488, 9826961477, 9546777574, 9265319237,
  8982562694, 8698475585, 8413053821, 8126242015, 7838008276, 7548318979, 7257138320, 6964428025, 6670148230, 6374255287,
  6076703668, 5777443922, 5476434476, 5173603326, 4868888516, 4562222838, 4253532566, 3942736774, 3629746761, 3314463640,
  2996781460, 2676568650, 2353683647, 2027963581, 1699217844, 1367222483, 1031703688, 692326099, 348662088, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 969 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 839 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118031646 118946620 1000000 tailC_130_1024 839 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 769584691187 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    769584691187 * 914974 ^ 300 ≤ 3 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 969, (runPrimalTours 969 130 1024 300 (gsInitList180 969)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 969) (b := 130) (epsP := 1024) (s_sub_b := 839) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118031646) (bp := 118946620) (p := 914974) (q := 1000000)
    (D := 1000000000) (A := 769584691187) (B := 3) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 969 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 800) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 969 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 799) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 969 170 44000 3 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 799) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 969 170 44000 17 c169_out = c170_out := by
  have ha0 : runPrimalTours 969 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 969 170 44000 17 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 969 170 44000 t c169_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 969 170 44000 14 3 c169_out).trans
        ((congrArg (runPrimalTours 969 170 44000 3) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 969 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 798) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 969 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 969 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 288547628 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 969 W14_D_FIN W14_EPS_172 (runCone 969 w14OuterCone c171_out) = 288547628 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 288547628 D24 (54283443 * 54283443) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 969 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 969 969 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 969 969 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 969, (gsSchedUQ24_180 969 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 969 w14OuterStages = (runPrimalTours 969 171 W14_EPS_172 7 (runPrimalTours 969 170 W14_EPS_172 17 (runPrimalTours 969 169 W14_EPS_172 3 (runPrimalTours 969 130 W14_EPS_PRE 300 (gsInitList180 969))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 969 w14OuterStages = (runPrimalTours 969 171 44000 7 (runPrimalTours 969 170 44000 17 (runPrimalTours 969 169 44000 3 (runPrimalTours 969 130 1024 300 (gsInitList180 969))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 969, (runPrimalTours 969 169 44000 3 (runPrimalTours 969 130 1024 300 (gsInitList180 969))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 969, (runPrimalTours 969 170 44000 17 (runPrimalTours 969 169 44000 3 (runPrimalTours 969 130 1024 300 (gsInitList180 969)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 969 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 969) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 969) (le_refl 969)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 969) (le_refl 969)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 288547628 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 969 W14_D_FIN W14_EPS_172
            (runCone 969 w14OuterCone (gsSchedUQ24_180 969 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 969 W14_D_FIN W14_EPS_172 (runCone 969 w14OuterCone c171_out) := hmono_n
      _ = 288547628 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((288547628 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((54283443 * 54283443 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
