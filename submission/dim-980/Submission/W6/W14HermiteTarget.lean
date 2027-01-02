import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 980` Hermite Multiplier (`gamma = 59998973 / 10000 = 5999.897300`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x1 -> 170x20 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `291906698` (`gamma_exact = 5999.896637 <= 5999.897300`).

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
def W14_GAMMA_NUM : Nat := 59998973
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 20 W14_EPS_172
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
[0, 2472844352, 4940636928, 7403377728, 9861066752, 12313704000, 14761289472, 17203823168, 19641305088, 22073735232,
  24501113600, 26923440192, 29340715008, 31752938048, 34160109312, 36562228800, 38959296512, 41351312448, 43738276608, 46120188992,
  48497049600, 50868858432, 53235615488, 55597320768, 57953974272, 60305576000, 62652125952, 64993624128, 67330070528, 69661465152,
  71987808000, 74309099072, 76625338368, 78936525888, 81242661632, 83543745600, 85839777792, 88130758208, 90416686848, 92697563712,
  94973388800, 97244162112, 99509883648, 101770553408, 104026171392, 106276737600, 108522252032, 110762714688, 112998125568, 115228484672,
  117453792000, 119674047552, 121889251328, 124099403328, 126304503552, 128504552000, 130699548672, 132889493568, 135074386688, 137254228032,
  139429017600, 141598755392, 143763441408, 145923075648, 148077658112, 150227188800, 152371667712, 154511094848, 156645470208, 158774793792,
  160899065600, 163018285632, 165132453888, 167241570368, 169345635072, 171444648000, 173538609152, 175627518528, 177711376128, 179790181952,
  181863936000, 183932638272, 185996288768, 188054887488, 190108434432, 192156929600, 194200372992, 196238764608, 198272104448, 200300392512,
  202323628800, 204341813312, 206354946048, 208363027008, 210366056192, 212364033600, 214356959232, 216344833088, 218327655168, 220305425472,
  222278144000, 224245810752, 226208425728, 228165988928, 230118500352, 232065960000, 234008367872, 235945723968, 237878028288, 239805280832,
  241727481600, 243644630592, 245556727808, 247463773248, 249365766912, 251262708800, 253154598912, 255041437248, 256923223808, 258799958592,
  260671641600, 262538272832, 264399852288, 266256379968, 268107855872, 269954280000, 271795652352, 273631972928, 275463241728, 277289458752,
  279110624000, 280926737472, 282737799168, 284543809088, 286344767232, 288140673600, 289931528192, 291717331008, 293498082048, 295273781312,
  297044428800, 298810024512, 300570568448, 302326060608, 304076500992, 305821889600, 307562226432, 309297511488, 311027744768, 312752926272,
  314473056000, 316188133952, 317898160128, 319603134528, 321303057152, 322997928000, 324687747072, 326372514368, 328052229888, 329726893632,
  331396505600, 333061065792, 334720574208, 336375030848, 338024435712, 339668788800, 341308090112, 342942339648, 344571537408, 346195683392,
  347814777600, 349428820032, 351037810688, 352641749568, 354240636672, 355834472000, 357423255552, 359006987328, 360585667328, 362159295552,
  363727872000, 365291396672, 366849869568, 368403290688, 369951660032, 371494977600, 373033243392, 374566457408, 376094619648, 377617730112,
  379135788800, 380648795712, 382156750848, 383659654208, 385157505792, 386650305600, 388138053632, 389620749888, 391098394368, 392570987072,
  394038528000, 395501017152, 396958454528, 398410840128, 399858173952, 401300456000, 402737686272, 404169864768, 405596991488, 407019066432,
  408436089600, 409848060992, 411254980608, 412656848448, 414053664512, 415445428800, 416832141312, 418213802048, 419590411008, 420961968192,
  422328473600, 423689927232, 425046329088, 426397679168, 427743977472, 429085224000, 430421418752, 431752561728, 433078652928, 434399692352,
  435715680000, 437026615872, 438332499968, 439633332288, 440929112832, 442219841600, 443505518592, 444786143808, 446061717248, 447332238912,
  448597708800, 449858126912, 451113493248, 452363807808, 453609070592, 454849281600, 456084440832, 457314548288, 458539603968, 459759607872,
  460974560000, 462184460352, 463389308928, 464589105728, 465783850752, 466973544000, 468158185472, 469337775168, 470512313088, 471681799232,
  472846233600, 474005616192, 475159947008, 476309226048, 477453453312, 478592628800, 479726752512, 480855824448, 481979844608, 483098812992,
  484212729600, 485321594432, 486425407488, 487524168768, 488617878272, 489706536000, 490790141952, 491868696128, 492942198528, 494010649152,
  495074048000, 496132395072, 497185690368, 498233933888, 499277125632, 500315265600, 501348353792, 502376390208, 503399374848, 504417307712,
  505430188800, 506438018112, 507440795648, 508438521408, 509431195392, 510418817600, 511401388032, 512378906688, 513351373568, 514318788672,
  515281152000, 516238463552, 517190723328, 518137931328, 519080087552, 520017192000, 520949244672, 521876245568, 522798194688, 523715092032,
  524626937600, 525533731392, 526435473408, 527332163648, 528223802112, 529110388800, 529991923712, 530868406848, 531739838208, 532606217792,
  533467545600, 534323821632, 535175045888, 536021218368, 536862339072, 537698408000, 538529425152, 539355390528, 540176304128, 540992165952,
  541802976000, 542608734272, 543409440768, 544205095488, 544995698432, 545781249600, 546561748992, 547337196608, 548107592448, 548872936512,
  549633228800, 550388469312, 551138658048, 551883795008, 552623880192, 553358913600, 554088895232, 554813825088, 555533703168, 556248529472,
  556958304000, 557663026752, 558362697728, 559057316928, 559746884352, 560431400000, 561110863872, 561785275968, 562454636288, 563118944832,
  563778201600, 564432406592, 565081559808, 565725661248, 566364710912, 566998708800, 567627654912, 568251549248, 568870391808, 569484182592,
  570092921600, 570696608832, 571295244288, 571888827968, 572477359872, 573060840000, 573639268352, 574212644928, 574780969728, 575344242752,
  575902464000, 576455633472, 577003751168, 577546817088, 578084831232, 578617793600, 579145704192, 579668563008, 580186370048, 580699125312,
  581206828800, 581709480512, 582207080448, 582699628608, 583187124992, 583669569600, 584146962432, 584619303488, 585086592768, 585548830272,
  586006016000, 586458149952, 586905232128, 587347262528, 587784241152, 588216168000, 588643043072, 589064866368, 589481637888, 589893357632,
  590300025600, 590701641792, 591098206208, 591489718848, 591876179712, 592257588800, 592633946112, 593005251648, 593371505408, 593732707392,
  594088857600, 594439956032, 594786002688, 595126997568, 595462940672, 595793832000, 596119671552, 596440459328, 596756195328, 597066879552,
  597372512000, 597673092672, 597968621568, 598259098688, 598544524032, 598824897600, 599100219392, 599370489408, 599635707648, 599895874112,
  600150988800, 600401051712, 600646062848, 600886022208, 601120929792, 601350785600, 601575589632, 601795341888, 602010042368, 602219691072,
  602424288000, 602623833152, 602818326528, 603007768128, 603192157952, 603371496000, 603545782272, 603715016768, 603879199488, 604038330432,
  604192409600, 604341436992, 604485412608, 604624336448, 604758208512, 604887028800, 605010797312, 605129514048, 605243179008, 605351792192,
  605455353600, 605553863232, 605647321088, 605735727168, 605819081472, 605897384000, 605970634752, 606038833728, 606101980928, 606160076352,
  606213120000, 606261111872, 606304051968, 606341940288, 606374776832, 606402561600, 606425294592, 606442975808, 606455605248, 606463182912,
  606465708800, 606463182912, 606455605248, 606442975808, 606425294592, 606402561600, 606374776832, 606341940288, 606304051968, 606261111872,
  606213120000, 606160076352, 606101980928, 606038833728, 605970634752, 605897384000, 605819081472, 605735727168, 605647321088, 605553863232,
  605455353600, 605351792192, 605243179008, 605129514048, 605010797312, 604887028800, 604758208512, 604624336448, 604485412608, 604341436992,
  604192409600, 604038330432, 603879199488, 603715016768, 603545782272, 603371496000, 603192157952, 603007768128, 602818326528, 602623833152,
  602424288000, 602219691072, 602010042368, 601795341888, 601575589632, 601350785600, 601120929792, 600886022208, 600646062848, 600401051712,
  600150988800, 599895874112, 599635707648, 599370489408, 599100219392, 598824897600, 598544524032, 598259098688, 597968621568, 597673092672,
  597372512000, 597066879552, 596756195328, 596440459328, 596119671552, 595793832000, 595462940672, 595126997568, 594786002688, 594439956032,
  594088857600, 593732707392, 593371505408, 593005251648, 592633946112, 592257588800, 591876179712, 591489718848, 591098206208, 590701641792,
  590300025600, 589893357632, 589481637888, 589064866368, 588643043072, 588216168000, 587784241152, 587347262528, 586905232128, 586458149952,
  586006016000, 585548830272, 585086592768, 584619303488, 584146962432, 583669569600, 583187124992, 582699628608, 582207080448, 581709480512,
  581206828800, 580699125312, 580186370048, 579668563008, 579145704192, 578617793600, 578084831232, 577546817088, 577003751168, 576455633472,
  575902464000, 575344242752, 574780969728, 574212644928, 573639268352, 573060840000, 572477359872, 571888827968, 571295244288, 570696608832,
  570092921600, 569484182592, 568870391808, 568251549248, 567627654912, 566998708800, 566364710912, 565725661248, 565081559808, 564432406592,
  563778201600, 563118944832, 562454636288, 561785275968, 561110863872, 560431400000, 559746884352, 559057316928, 558362697728, 557663026752,
  556958304000, 556248529472, 555533703168, 554813825088, 554088895232, 553358913600, 552623880192, 551883795008, 551138658048, 550388469312,
  549633228800, 548872936512, 548107592448, 547337196608, 546561748992, 545781249600, 544995698432, 544205095488, 543409440768, 542608734272,
  541802976000, 540992165952, 540176304128, 539355390528, 538529425152, 537698408000, 536862339072, 536021218368, 535175045888, 534323821632,
  533467545600, 532606217792, 531739838208, 530868406848, 529991923712, 529110388800, 528223802112, 527332163648, 526435473408, 525533731392,
  524626937600, 523715092032, 522798194688, 521876245568, 520949244672, 520017192000, 519080087552, 518137931328, 517190723328, 516238463552,
  515281152000, 514318788672, 513351373568, 512378906688, 511401388032, 510418817600, 509431195392, 508438521408, 507440795648, 506438018112,
  505430188800, 504417307712, 503399374848, 502376390208, 501348353792, 500315265600, 499277125632, 498233933888, 497185690368, 496132395072,
  495074048000, 494010649152, 492942198528, 491868696128, 490790141952, 489706536000, 488617878272, 487524168768, 486425407488, 485321594432,
  484212729600, 483098812992, 481979844608, 480855824448, 479726752512, 478592628800, 477453453312, 476309226048, 475159947008, 474005616192,
  472846233600, 471681799232, 470512313088, 469337775168, 468158185472, 466973544000, 465783850752, 464589105728, 463389308928, 462184460352,
  460974560000, 459759607872, 458539603968, 457314548288, 456084440832, 454849281600, 453609070592, 452363807808, 451113493248, 449858126912,
  448597708800, 447332238912, 446061717248, 444786143808, 443505518592, 442219841600, 440929112832, 439633332288, 438332499968, 437026615872,
  435715680000, 434399692352, 433078652928, 431752561728, 430421418752, 429085224000, 427743977472, 426397679168, 425046329088, 423689927232,
  422328473600, 420961968192, 419590411008, 418213802048, 416832141312, 415445428800, 414053664512, 412656848448, 411254980608, 409848060992,
  408436089600, 407019066432, 405596991488, 404169864768, 402737686272, 401300456000, 399858173952, 398410840128, 396958454528, 395501017152,
  394038528000, 392570987072, 391098394368, 389620749888, 388138053632, 386650305600, 385157505792, 383659654208, 382156750848, 380648795712,
  379135788800, 377617730112, 376094619648, 374566457408, 373033243392, 371494977600, 369951660032, 368403290688, 366849869568, 365291396672,
  363727872000, 362159295552, 360585667328, 359006987328, 357423255552, 355834472000, 354240636672, 352641749568, 351037810688, 349428820032,
  347814777600, 346195683392, 344571537408, 342942339648, 341308090112, 339668788800, 338024435712, 336375030848, 334720574208, 333061065792,
  331396505600, 329726893632, 328052229888, 326372514368, 324687747072, 322997928000, 321303057152, 319603134528, 317898160128, 316188133952,
  314473056000, 312752926272, 311027744768, 309297511488, 307562226432, 305821889600, 304076500992, 302326060608, 300570568448, 298810024512,
  297044428800, 295273781312, 293498082048, 291717331008, 289931528192, 288140673600, 286344767232, 284543809088, 282737799168, 280926737472,
  279110624000, 277289458752, 275463241728, 273631972928, 271795652352, 269954280000, 268107855872, 266256379968, 264399852288, 262538272832,
  260671641600, 258799958592, 256923223808, 255041437248, 253154598912, 251262708800, 249365766912, 247463773248, 245556727808, 243644630592,
  241727481600, 239805280832, 237878028288, 235945723968, 234008367872, 232065960000, 230118500352, 228165988928, 226208425728, 224245810752,
  222278144000, 220305425472, 218327655168, 216344833088, 214356959232, 212364033600, 210366056192, 208363027008, 206354946048, 204341813312,
  202323628800, 200300392512, 198272104448, 196238764608, 194200372992, 192156929600, 190108434432, 188054887488, 185996288768, 183932638272,
  181863936000, 179790181952, 177711376128, 175627518528, 173538609152, 171444648000, 169345635072, 167241570368, 165132453888, 163018285632,
  160899065600, 158774793792, 156645470208, 154511094848, 152371667712, 150227188800, 148077658112, 145923075648, 143763441408, 141598755392,
  139429017600, 137254228032, 135074386688, 132889493568, 130699548672, 128504552000, 126304503552, 124099403328, 121889251328, 119674047552,
  117453792000, 115228484672, 112998125568, 110762714688, 108522252032, 106276737600, 104026171392, 101770553408, 99509883648, 97244162112,
  94973388800, 92697563712, 90416686848, 88130758208, 85839777792, 83543745600, 81242661632, 78936525888, 76625338368, 74309099072,
  71987808000, 69661465152, 67330070528, 64993624128, 62652125952, 60305576000, 57953974272, 55597320768, 53235615488, 50868858432,
  48497049600, 46120188992, 43738276608, 41351312448, 38959296512, 36562228800, 34160109312, 31752938048, 29340715008, 26923440192,
  24501113600, 22073735232, 19641305088, 17203823168, 14761289472, 12313704000, 9861066752, 7403377728, 4940636928, 2472844352,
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
[0, 352779939, 704840373, 1056181303, 1406802728, 1756704648, 2105887063, 2454349973, 2802093378, 3149117278,
  3495421673, 3841006563, 4185871948, 4530017828, 4873444203, 5216151074, 5558138440, 5899406301, 6239954657, 6579783508,
  6918892854, 7257282695, 7594953031, 7931903862, 8268135188, 8603647009, 8938439325, 9272512136, 9605865443, 9938499245,
  10270413542, 10601608334, 10932083621, 11261839403, 11590875680, 11919192451, 12246789717, 12573667478, 12899825734, 13225264485,
  13549983731, 13873983472, 14197263708, 14519824439, 14841665664, 15162787384, 15483189599, 15802872309, 16121835514, 16440079213,
  16757603407, 17074408096, 17390493279, 17705858957, 18020505130, 18334431797, 18647638959, 18960126616, 19271894767, 19582943413,
  19893272553, 20202882188, 20511772317, 20819942941, 21127394059, 21434125672, 21740137779, 22045430381, 22350003477, 22653857068,
  22956991153, 23259405733, 23561100807, 23862076376, 24162332439, 24461868997, 24760686050, 25058783597, 25356161639, 25652820175,
  25948759206, 26243978731, 26538478751, 26832259266, 27125320275, 27417661779, 27709283778, 28000186271, 28290369259, 28579832742,
  28868576720, 29156601193, 29443906161, 29730491624, 30016357582, 30301504035, 30585930983, 30869638426, 31152626364, 31434894797,
  31716443725, 31997273149, 32277383068, 32556773482, 32835444392, 33113395797, 33390627698, 33667140094, 33942932986, 34218006374,
  34492360257, 34765994636, 35038909511, 35311104881, 35582580747, 35853337109, 36123373967, 36392691321, 36661289171, 36929167517,
  37196326358, 37462765695, 37728485528, 37993485857, 38257766682, 38521328003, 38784169820, 39046292133, 39307694942, 39568378247,
  39828342048, 40087586344, 40346111136, 40603916424, 40861002208, 41117368487, 41373015262, 41627942533, 41882150299, 42135638561,
  42388407318, 42640456570, 42891786318, 43142396561, 43392287299, 43641458532, 43889910260, 44137642483, 44384655201, 44630948413,
  44876522120, 45121376321, 45365511017, 45608926207, 45851621891, 46093598070, 46334854743, 46575391910, 46815209570, 47054307724,
  47292686372, 47530345513, 47767285148, 48003505276, 48239005897, 48473787012, 48707848620, 48941190721, 49173813315, 49405716402,
  49636899981, 49867364053, 50097108618, 50326133675, 50554439225, 50782025268, 51008891803, 51235038831, 51460466351, 51685174364,
  51909162869, 52132431867, 52354981357, 52576811340, 52797921815, 53018312783, 53237984243, 53456936196, 53675168642, 53892681581,
  54109475013, 54325548938, 54540903356, 54755538268, 54969453673, 55182649572, 55395125964, 55606882850, 55817920231, 56028238106,
  56237836476, 56446715340, 56654874699, 56862314554, 57069034904, 57275035750, 57480317092, 57684878930, 57888721265, 58091844096,
  58294247424, 58495931250, 58696895573, 58897140394, 59096665713, 59295471530, 59493557846, 59690924661, 59887571975, 60083499788,
  60278708101, 60473196913, 60666966225, 60860016037, 61052346350, 61243957163, 61434848477, 61625020291, 61814472606, 62003205422,
  62191218739, 62378512557, 62565086876, 62750941695, 62936077015, 63120492836, 63304189158, 63487165981, 63669423304, 63850961128,
  64031779452, 64211878276, 64391257600, 64569917423, 64747857745, 64925078566, 65101579886, 65277361704, 65452424020, 65626766834,
  65800390145, 65973293953, 66145478257, 66316943057, 66487688353, 66657714144, 66827020429, 66995607208, 67163474481, 67330622246,
  67497050504, 67662759254, 67827748495, 67992018227, 68155568449, 68318399160, 68480510361, 68641902050, 68802574227, 68962526891,
  69121760042, 69280273680, 69438067804, 69595142413, 69751497507, 69907133085, 70062049147, 70216245693, 70369722722, 70522480234,
  70674518229, 70825836706, 70976435665, 71126315106, 71275475028, 71423915432, 71571636317, 71718637683, 71864919530, 72010481858,
  72155324668, 72299447959, 72442851732, 72585535986, 72727500722, 72868745940, 73009271641, 73149077825, 73288164493, 73426531645,
  73564179281, 73701107403, 73837316011, 73972805106, 74107574688, 74241624759, 74374955319, 74507566369, 74639457911, 74770629945,
  74901082473, 75030815495, 75159829013, 75288123029, 75415697543, 75542552557, 75668688073, 75794104091, 75918800614, 76042777643,
  76166035179, 76288573224, 76410391779, 76531490846, 76651870426, 76771530521, 76890471133, 77008692263, 77126193912, 77242976082,
  77359038775, 77474381991, 77589005732, 77702909999, 77816094794, 77928560117, 78040305969, 78151332351, 78261639264, 78371226708,
  78480094684, 78588243192, 78695672231, 78802381802, 78908371904, 79013642537, 79118193701, 79222025394, 79325137616, 79427530366,
  79529203642, 79630157443, 79730391767, 79829906612, 79928701977, 80026777860, 80124134258, 80220771169, 80316688591, 80411886521,
  80506364957, 80600123895, 80693163333, 80785483268, 80877083697, 80967964617, 81058126024, 81147567916, 81236290289, 81324293140,
  81411576466, 81498140263, 81583984528, 81669109258, 81753514450, 81837200100, 81920166205, 82002412762, 82083939768, 82164747220,
  82244835115, 82324203451, 82402852224, 82480781432, 82557991073, 82634481145, 82710251645, 82785302571, 82859633922, 82933245696,
  83006137891, 83078310507, 83149763542, 83220496995, 83290510866, 83359805155, 83428379861, 83496234985, 83563370527, 83629786488,
  83695482869, 83760459670, 83824716894, 83888254542, 83951072615, 84013171117, 84074550049, 84135209415, 84195149218, 84254369461,
  84312870148, 84370651282, 84427712868, 84484054911, 84539677415, 84594580385, 84648763827, 84702227746, 84754972148, 84806997039,
  84858302425, 84908888312, 84958754708, 85007901619, 85056329053, 85104037016, 85151025516, 85197294561, 85242844158, 85287674316,
  85331785042, 85375176344, 85417848230, 85459800709, 85501033788, 85541547475, 85581341779, 85620416707, 85658772268, 85696408469,
  85733325317, 85769522820, 85805000986, 85839759821, 85873799331, 85907119523, 85939720403, 85971601976, 86002764247, 86033207220,
  86062930899, 86091935288, 86120220388, 86147786202, 86174632730, 86200759972, 86226167927, 86250856593, 86274825967, 86298076044,
  86320606819, 86342418284, 86363510431, 86383883250, 86403536728, 86422470852, 86440685607, 86458180976, 86474956942, 86491013486,
  86506350589, 86520968231, 86534866390, 86548045045, 86560504175, 86572243757, 86583263768, 86593564187, 86603144991, 86612006157,
  86620147663, 86627569487, 86634271608, 86640254005, 86645516657, 86650059544, 86653882647, 86656985947, 86659369426, 86661033068,
  86661976856, 86662200775, 86661704812, 86660488953, 86658553186, 86655897501, 86652521888, 86648426339, 86643610847, 86638075406,
  86631820012, 86624844662, 86617149354, 86608734088, 86599598865, 86589743687, 86579168559, 86567873486, 86555858475, 86543123535,
  86529668676, 86515493909, 86500599248, 86484984708, 86468650305, 86451596056, 86433821980, 86415328098, 86396114432, 86376181005,
  86355527842, 86334154968, 86312062411, 86289250198, 86265718360, 86241466926, 86216495929, 86190805401, 86164395375, 86137265886,
  86109416970, 86080848662, 86051560999, 86021554019, 85990827760, 85959382260, 85927217559, 85894333696, 85860730710, 85826408641,
  85791367530, 85755607416, 85719128339, 85681930338, 85644013453, 85605377723, 85566023186, 85525949880, 85485157842, 85443647109,
  85401417715, 85358469695, 85314803082, 85270417907, 85225314200, 85179491989, 85132951301, 85085692161, 85037714591, 84989018611,
  84939604239, 84889471490, 84838620376, 84787050906, 84734763086, 84681756919, 84628032403, 84573589534, 84518428303, 84462548697,
  84405950698, 84348634283, 84290599424, 84231846088, 84172374237, 84112183825, 84051274802, 83989647110, 83927300684, 83864235452,
  83800451334, 83735948241, 83670726077, 83604784735, 83538124099, 83470744043, 83402644430, 83333825111, 83264285925, 83194026696,
  83123047237, 83051347343, 82978926794, 82905785351, 82831922795, 82757338923, 82682033551, 82606006510, 82529257648, 82451786828,
  82373593934, 82294678861, 82215041518, 82134681829, 82053599732, 81971795178, 81889268132, 81806018572, 81722046488, 81637351882,
  81551934767, 81465795169, 81378933123, 81291348677, 81203041887, 81114012819, 81024261549, 80933788163, 80842592754, 80750675424,
  80658036283, 80564675448, 80470593044, 80375789203, 80280264064, 80184017771, 80087050474, 79989362329, 79890953498, 79791824145,
  79691974441, 79591404561, 79490114682, 79388104986, 79285375662, 79181926913, 79077758942, 78972871953, 78867266152, 78760941745,
  78653898938, 78546137938, 78437658949, 78328462181, 78218547842, 78107916138, 77996567272, 77884501445, 77771718855, 77658219697,
  77544004162, 77429072437, 77313424705, 77197061144, 77079981928, 76962187225, 76843677197, 76724452000, 76604511785, 76483856697,
  76362486875, 76240402450, 76117603545, 75994090273, 75869862738, 75744921036, 75619265252, 75492895459, 75365811721, 75238014089,
  75109502604, 74980277292, 74850338169, 74719685234, 74588318476, 74456237870, 74323443372, 74189934925, 74055712455, 73920775869,
  73785125060, 73648759899, 73511680242, 73373885922, 73235376753, 73096152529, 72956213020, 72815557974, 72674187116, 72532100146,
  72389296738, 72245776540, 72101539173, 71956584228, 71810911267, 71664519823, 71517409395, 71369579450, 71221029418, 71071758693,
  70921766630, 70771052544, 70619615709, 70467455354, 70314570661, 70160960765, 70006624749, 69851561643, 69695770417, 69539249983,
  69381999187, 69224016806, 69065301544, 68905852027, 68745666796, 68584744299, 68423082885, 68260680794, 68097536143, 67933646916,
  67769010943, 67603625880, 67437489173, 67270602944, 67102969361, 66934590472, 66765468164, 66595604369, 66425000983, 66253660585,
  66081584393, 65908774234, 65735231897, 65560959135, 65385957661, 65210229154, 65033775253, 64856597561, 64678697598, 64500076891,
  64320736931, 64140679171, 63959905025, 63778415870, 63596212996, 63413297705, 63229671259, 63045334883, 62860289762, 62674536993,
  62488077684, 62300912904, 62113043683, 61924471011, 61735195839, 61545219077, 61354541596, 61163164173, 60971087597, 60778312616,
  60584839938, 60390670229, 60195804113, 60000242847, 59803988204, 59607040548, 59409400315, 59211067782, 59012043181, 58812326817,
  58611918831, 58410819318, 58209029058, 58006548047, 57803376233, 57599513516, 57394959748, 57189714731, 56983778217, 56777150040,
  56569829849, 56361817240, 56153111758, 55943713030, 55733620490, 55522833517, 55311351575, 55099173927, 54886300219, 54672729739,
  54458461564, 54243494709, 54027828124, 53811460695, 53594391401, 53376618992, 53158142149, 52938959481, 52719069525, 52498470915,
  52277162034, 52055141188, 51832406600, 51608956676, 51384789608, 51159903100, 50934295186, 50707963711, 50480906251, 50253120599,
  50024604104, 49795354406, 49565368592, 49334643933, 49103177502, 48870966232, 48638006959, 48404296355, 48169830923, 47934607047,
  47698620956, 47461868722, 47224346262, 46986049278, 46746973472, 46507114155, 46266466429, 46025025176, 45782785041, 45539740417,
  45295885435, 45051213935, 44805719455, 44559395204, 44312234124, 44064228658, 43815370833, 43565652221, 43315063893, 43063596368,
  42811239558, 42557982695, 42303814281, 42048721898, 41792692139, 41535710454, 41277760947, 41018826131, 40758886565, 40497920404,
  40235902739, 39972803872, 39709229357, 39445187116, 39180663770, 38915640335, 38650124752, 38384114140, 38117699195, 37850705616,
  37583213690, 37315220404, 37046722706, 36777717500, 36508201649, 36238171970, 35967625238, 35696552277, 35424955675, 35152832063,
  34880178025, 34606990093, 34333264748, 34058992227, 33784175103, 33508809694, 33232892276, 32956419039, 32679379662, 32401776704,
  32123606201, 31844864097, 31565546285, 31285648588, 31005166764, 30724096496, 30442426470, 30160159160, 29877290027, 29593814452,
  29309727735, 29025025095, 28739789438, 28454089142, 28167742869, 27880760231, 27593120949, 27304819522, 27015865738, 26726238509,
  26435932042, 26145035453, 25853447550, 25561162152, 25268172983, 24974473605, 24680057463, 24384917879, 24089065152, 23792475118,
  23495140656, 23197054450, 22898227055, 22598632790, 22298263866, 21997130991, 21695207227, 21392541767, 21089087751, 20784816925,
  20479720283, 20173788547, 19867012221, 19559402415, 19250928218, 18941579348, 18631345265, 18320215088, 18008200129, 17695266374,
  17381401966, 17066594717, 16750866369, 16434187772, 16116493543, 15797824230, 15478153361, 15157443821, 14835721469, 14512926145,
  14189093273, 13864148458, 13538112900, 13210957809, 12882662361, 12553210646, 12222578391, 11890740119, 11557676932, 11223365196,
  10887780412, 10550898855, 10212688214, 9873144453, 9532212241, 9189859749, 8846053418, 8500757515, 8153933846, 7805542630,
  7455540312, 7103881467, 6750516756, 6395404733, 6038473534, 5679661361, 5318901185, 4956119484, 4591235569, 4224161014,
  3854797259, 3483038742, 3108754370, 2731803177, 2352023061, 1969224436, 1583184781, 1193632436, 800235622, 402573874,
  0]

private def eVec130 : List Nat :=
[0, 3950342, 7897104, 11840247, 15779734, 19715525, 23647585, 27575874, 31500355, 35420991,
  39337744, 43250576, 47159450, 51064329, 54965175, 58861951, 62754620, 66643146, 70527491, 74407617,
  78283490, 82155071, 86022324, 89885212, 93743700, 97597750, 101447326, 105292393, 109132913, 112968851,
  116800170, 120626836, 124448811, 128266061, 132078549, 135886239, 139689098, 143487088, 147280174, 151068322,
  154851496, 158629661, 162402782, 166170824, 169933752, 173691531, 177444127, 181191505, 184933630, 188670469,
  192401986, 196128148, 199848920, 203564269, 207274159, 210978558, 214677432, 218370746, 222058467, 225740562,
  229416998, 233087739, 236752755, 240412010, 244065473, 247713109, 251354887, 254990773, 258620735, 262244739,
  265862754, 269474747, 273080686, 276680537, 280274270, 283861851, 287443250, 291018433, 294587370, 298150027,
  301706375, 305256381, 308800014, 312337242, 315868035, 319392360, 322910188, 326421486, 329926225, 333424373,
  336915899, 340400774, 343878966, 347350446, 350815182, 354273145, 357724305, 361168631, 364606094, 368036664,
  371460311, 374877006, 378286719, 381689421, 385085082, 388473673, 391855165, 395229529, 398596737, 401956759,
  405309566, 408655131, 411993424, 415324417, 418648082, 421964391, 425273315, 428574827, 431868899, 435155502,
  438434610, 441706194, 444970228, 448226683, 451475533, 454716750, 457950308, 461176179, 464394336, 467604753,
  470807403, 474002260, 477189297, 480368487, 483539806, 486703225, 489858720, 493006265, 496145834, 499277400,
  502400939, 505516425, 508623833, 511723137, 514814312, 517897333, 520972176, 524038815, 527097225, 530147383,
  533189264, 536222842, 539248094, 542264996, 545273524, 548273653, 551265360, 554248621, 557223413, 560189711,
  563147493, 566096735, 569037414, 571969507, 574892991, 577807842, 580714040, 583611559, 586500379, 589380477,
  592251830, 595114416, 597968214, 600813200, 603649354, 606476653, 609295077, 612104602, 614905209, 617696875,
  620479580, 623253302, 626018021, 628773715, 631520364, 634257947, 636986444, 639705835, 642416098, 645117214,
  647809163, 650491925, 653165480, 655829809, 658484891, 661130707, 663767239, 666394466, 669012369, 671620930,
  674220130, 676809949, 679390369, 681961372, 684522939, 687075052, 689617692, 692150842, 694674483, 697188598,
  699693168, 702188177, 704673606, 707149438, 709615656, 712072244, 714519182, 716956456, 719384047, 721801940,
  724210117, 726608562, 728997259, 731376191, 733745343, 736104698, 738454241, 740793955, 743123826, 745443836,
  747753972, 750054218, 752344558, 754624977, 756895461, 759155994, 761406563, 763647151, 765877746, 768098331,
  770308894, 772509420, 774699895, 776880305, 779050636, 781210875, 783361008, 785501022, 787630903, 789750638,
  791860214, 793959618, 796048837, 798127859, 800196671, 802255260, 804303614, 806341720, 808369568, 810387144,
  812394436, 814391434, 816378125, 818354497, 820320540, 822276242, 824221591, 826156578, 828081189, 829995416,
  831899247, 833792672, 835675680, 837548260, 839410403, 841262098, 843103336, 844934106, 846754399, 848564205,
  850363515, 852152318, 853930607, 855698371, 857455601, 859202289, 860938426, 862664004, 864379012, 866083444,
  867777291, 869460543, 871133195, 872795236, 874446661, 876087460, 877717626, 879337151, 880946029, 882544252,
  884131813, 885708704, 887274919, 888830451, 890375293, 891909439, 893432882, 894945616, 896447635, 897938932,
  899419502, 900889339, 902348436, 903796789, 905234392, 906661239, 908077326, 909482646, 910877195, 912260969,
  913633961, 914996168, 916347585, 917688208, 919018031, 920337052, 921645265, 922942667, 924229254, 925505022,
  926769968, 928024087, 929267378, 930499835, 931721457, 932932239, 934132180, 935321275, 936499524, 937666922,
  938823468, 939969158, 941103992, 942227966, 943341078, 944443328, 945534712, 946615229, 947684878, 948743657,
  949791565, 950828600, 951854762, 952870049, 953874461, 954867997, 955850656, 956822437, 957783340, 958733366,
  959672513, 960600781, 961518171, 962424683, 963320316, 964205072, 965078951, 965941953, 966794079, 967635330,
  968465706, 969285210, 970093842, 970891602, 971678494, 972454518, 973219675, 973973968, 974717399, 975449968,
  976171679, 976882534, 977582534, 978271682, 978949981, 979617434, 980274043, 980919810, 981554739, 982178834,
  982792096, 983394530, 983986139, 984566926, 985136894, 985696049, 986244393, 986781931, 987308666, 987824604,
  988329747, 988824100, 989307669, 989780457, 990242470, 990693712, 991134188, 991563903, 991982862, 992391071,
  992788535, 993175260, 993551251, 993916514, 994271054, 994614878, 994947991, 995270401, 995582112, 995883132,
  996173466, 996453122, 996722106, 996980425, 997228086, 997465096, 997691461, 997907189, 998112288, 998306764,
  998490626, 998663881, 998826536, 998978600, 999120080, 999250984, 999371321, 999481099, 999580325, 999669010,
  999747160, 999814785, 999871893, 999918494, 999954596, 999980208, 999995340, 1000000000, 999994198, 999977944,
  999951246, 999914115, 999866560, 999808591, 999740218, 999661451, 999572300, 999472775, 999362887, 999242646,
  999112062, 998971146, 998819909, 998658361, 998486514, 998304377, 998111963, 997909282, 997696346, 997473165,
  997239752, 996996118, 996742274, 996478232, 996204004, 995919602, 995625038, 995320323, 995005471, 994680493,
  994345401, 994000209, 993644929, 993279573, 992904154, 992518686, 992123181, 991717651, 991302112, 990876574,
  990441053, 989995562, 989540113, 989074721, 988599400, 988114163, 987619024, 987113997, 986599098, 986074339,
  985539735, 984995301, 984441051, 983877000, 983303162, 982719553, 982126187, 981523080, 980910246, 980287700,
  979655459, 979013537, 978361950, 977700713, 977029843, 976349355, 975659264, 974959587, 974250340, 973531539,
  972803200, 972065340, 971317974, 970561120, 969794794, 969019012, 968233791, 967439149, 966635102, 965821667,
  964998860, 964166701, 963325204, 962474389, 961614272, 960744870, 959866202, 958978284, 958081136, 957174773,
  956259215, 955334480, 954400584, 953457547, 952505386, 951544120, 950573767, 949594346, 948605874, 947608371,
  946601855, 945586344, 944561858, 943528415, 942486034, 941434734, 940374533, 939305452, 938227509, 937140723,
  936045113, 934940699, 933827500, 932705536, 931574826, 930435389, 929287246, 928130415, 926964916, 925790770,
  924607996, 923416613, 922216643, 921008103, 919791016, 918565400, 917331277, 916088665, 914837585, 913578058,
  912310103, 911033742, 909748994, 908455880, 907154420, 905844635, 904526545, 903200171, 901865534, 900522654,
  899171552, 897812249, 896444765, 895069121, 893685339, 892293438, 890893442, 889485370, 888069245, 886645089,
  885212923, 883772769, 882324649, 880868587, 879404603, 877932721, 876452963, 874965353, 873469912, 871966665,
  870455633, 868936841, 867410312, 865876068, 864334134, 862784534, 861227290, 859662427, 858089969, 856509939,
  854922362, 853327262, 851724662, 850114588, 848497063, 846872113, 845239760, 843600031, 841952950, 840298540,
  838636828, 836967837, 835291593, 833608121, 831917444, 830219589, 828514581, 826802443, 825083202, 823356883,
  821623510, 819883109, 818135705, 816381324, 814619990, 812851729, 811076566, 809294527, 807505636, 805709920,
  803907403, 802098112, 800282071, 798459305, 796629841, 794793704, 792950918, 791101511, 789245506, 787382930,
  785513807, 783638164, 781756026, 779867418, 777972366, 776070894, 774163030, 772248797, 770328221, 768401328,
  766468142, 764528690, 762582997, 760631088, 758672987, 756708722, 754738315, 752761794, 750779183, 748790507,
  746795792, 744795062, 742788343, 740775659, 738757036, 736732499, 734702072, 732665780, 730623650, 728575704,
  726521968, 724462468, 722397227, 720326270, 718249622, 716167307, 714079351, 711985778, 709886611, 707781876,
  705671597, 703555799, 701434505, 699307740, 697175528, 695037894, 692894860, 690746453, 688592694, 686433609,
  684269222, 682099556, 679924634, 677744482, 675559121, 673368577, 671172873, 668972031, 666766077, 664555032,
  662338921, 660117766, 657891592, 655660436, 653424337, 651183333, 648937461, 646686760, 644431266, 642171016,
  639906046, 637636394, 635362094, 633083184, 630799697, 628511671, 626219138, 623922134, 621620694, 619314852,
  617004640, 614690094, 612371246, 610048130, 607720778, 605389223, 603053496, 600713632, 598369660, 596021613,
  593669522, 591313418, 588953332, 586589295, 584221337, 581849488, 579473779, 577094238, 574710895, 572323780,
  569932922, 567538349, 565140090, 562738173, 560332627, 557923479, 555510757, 553094488, 550674701, 548251421,
  545824676, 543394493, 540960897, 538523916, 536083574, 533639899, 531192915, 528742649, 526289125, 523832368,
  521372403, 518909256, 516442950, 513973509, 511500959, 509025322, 506546623, 504064885, 501580131, 499092385,
  496601669, 494108007, 491611422, 489111934, 486609568, 484104345, 481596287, 479085416, 476571754, 474055321,
  471536140, 469014232, 466489617, 463962316, 461432350, 458899739, 456364504, 453826665, 451286242, 448743255,
  446197724, 443649668, 441099106, 438546058, 435990544, 433432581, 430872189, 428309386, 425744191, 423176623,
  420606700, 418034439, 415459859, 412882978, 410303813, 407722382, 405138702, 402552791, 399964665, 397374343,
  394781840, 392187173, 389590360, 386991416, 384390359, 381787203, 379181967, 376574664, 373965312, 371353926,
  368740522, 366125114, 363507720, 360888354, 358267030, 355643765, 353018573, 350391469, 347762468, 345131583,
  342498831, 339864225, 337229619, 334595013, 331960407, 329325801, 326691195, 324056589, 321421983, 318787377,
  316152771, 313518165, 310883559, 308248953, 305614347, 302979741, 300345135, 297710529, 295075923, 292441317,
  289806711, 287172105, 284537499, 281902893, 279268287, 276633681, 273999075, 271364469, 268729863, 266095257,
  263460651, 260826045, 258191439, 255556833, 252922227, 250287621, 247653015, 245018409, 242383803, 239749197,
  237114591, 234479985, 231845379, 229210773, 226576167, 223941561, 221306955, 218672349, 216037743, 213403137,
  210768531, 208133925, 205499319, 202864713, 200230107, 197595501, 194960895, 192326289, 189691683, 187057077,
  184422471, 181787865, 179153259, 176518653, 173884047, 171249441, 168614835, 165980229, 163345623, 160711017,
  158076411, 155441805, 152807199, 150172593, 147537987, 144903381, 142268775, 139634169, 136999563, 134364957,
  131730350, 129095743, 126461136, 123826529, 121191922, 118557315, 115922708, 113288101, 110653494, 108018887,
  105384280, 102749673, 100115066, 97480459, 94845852, 92211245, 89576638, 86942031, 84307424, 81672817,
  79038210, 76403603, 73768996, 71134389, 68499782, 65865175, 63230568, 60595961, 57961354, 55326747,
  52692140, 50057533, 47422926, 44788319, 42153712, 39519105, 36884498, 34249891, 31615284, 28980677,
  26346070, 23711463, 21076856, 18442249, 15807642, 13173035, 10538428, 7903821, 5269214, 2634607,
  0]

private def u130 : List Nat :=
[0, 352779940, 704840374, 1056181304, 1406802729, 1756704649, 2105887064, 2454349974, 2802093379, 3149117279,
  3495421674, 3841006564, 4185871949, 4530017829, 4873444204, 5216151075, 5558138441, 5899406302, 6239954658, 6579783509,
  6918892855, 7257282696, 7594953032, 7931903863, 8268135189, 8603647010, 8938439326, 9272512137, 9605865444, 9938499246,
  10270413543, 10601608335, 10932083622, 11261839404, 11590875681, 11919192452, 12246789718, 12573667479, 12899825735, 13225264486,
  13549983732, 13873983473, 14197263709, 14519824440, 14841665665, 15162787385, 15483189600, 15802872310, 16121835515, 16440079214,
  16757603408, 17074408097, 17390493280, 17705858958, 18020505131, 18334431798, 18647638960, 18960126617, 19271894768, 19582943414,
  19893272554, 20202882189, 20511772318, 20819942942, 21127394060, 21434125673, 21740137781, 22045430383, 22350003479, 22653857070,
  22956991155, 23259405735, 23561100809, 23862076378, 24162332441, 24461868999, 24760686052, 25058783599, 25356161641, 25652820177,
  25948759208, 26243978733, 26538478753, 26832259268, 27125320277, 27417661781, 27709283780, 28000186273, 28290369261, 28579832744,
  28868576722, 29156601195, 29443906163, 29730491626, 30016357584, 30301504037, 30585930985, 30869638428, 31152626366, 31434894799,
  31716443727, 31997273151, 32277383070, 32556773484, 32835444394, 33113395799, 33390627700, 33667140096, 33942932988, 34218006376,
  34492360259, 34765994638, 35038909513, 35311104883, 35582580749, 35853337111, 36123373969, 36392691323, 36661289173, 36929167519,
  37196326360, 37462765697, 37728485530, 37993485859, 38257766684, 38521328005, 38784169822, 39046292135, 39307694944, 39568378249,
  39828342050, 40087586346, 40346111138, 40603916426, 40861002210, 41117368489, 41373015264, 41627942535, 41882150301, 42135638563,
  42388407321, 42640456573, 42891786321, 43142396564, 43392287302, 43641458535, 43889910263, 44137642486, 44384655204, 44630948416,
  44876522123, 45121376324, 45365511020, 45608926210, 45851621894, 46093598073, 46334854746, 46575391913, 46815209573, 47054307727,
  47292686375, 47530345516, 47767285151, 48003505279, 48239005900, 48473787015, 48707848623, 48941190724, 49173813318, 49405716405,
  49636899984, 49867364056, 50097108621, 50326133678, 50554439228, 50782025271, 51008891806, 51235038834, 51460466354, 51685174367,
  51909162872, 52132431870, 52354981360, 52576811343, 52797921818, 53018312786, 53237984246, 53456936199, 53675168645, 53892681584,
  54109475016, 54325548941, 54540903359, 54755538271, 54969453676, 55182649575, 55395125967, 55606882853, 55817920234, 56028238109,
  56237836479, 56446715343, 56654874702, 56862314557, 57069034907, 57275035753, 57480317095, 57684878933, 57888721268, 58091844099,
  58294247427, 58495931253, 58696895576, 58897140397, 59096665716, 59295471533, 59493557849, 59690924664, 59887571978, 60083499791,
  60278708104, 60473196916, 60666966228, 60860016040, 61052346353, 61243957166, 61434848480, 61625020294, 61814472609, 62003205425,
  62191218742, 62378512561, 62565086880, 62750941699, 62936077019, 63120492840, 63304189162, 63487165985, 63669423308, 63850961132,
  64031779456, 64211878280, 64391257604, 64569917427, 64747857749, 64925078570, 65101579890, 65277361708, 65452424024, 65626766838,
  65800390149, 65973293957, 66145478261, 66316943061, 66487688357, 66657714148, 66827020433, 66995607212, 67163474485, 67330622250,
  67497050508, 67662759258, 67827748499, 67992018231, 68155568453, 68318399164, 68480510365, 68641902054, 68802574231, 68962526895,
  69121760046, 69280273684, 69438067808, 69595142417, 69751497511, 69907133089, 70062049151, 70216245697, 70369722726, 70522480238,
  70674518233, 70825836710, 70976435669, 71126315110, 71275475032, 71423915436, 71571636321, 71718637687, 71864919534, 72010481862,
  72155324672, 72299447963, 72442851736, 72585535990, 72727500726, 72868745944, 73009271645, 73149077829, 73288164497, 73426531649,
  73564179285, 73701107407, 73837316015, 73972805110, 74107574692, 74241624763, 74374955323, 74507566373, 74639457915, 74770629949,
  74901082477, 75030815499, 75159829017, 75288123033, 75415697547, 75542552561, 75668688077, 75794104095, 75918800618, 76042777647,
  76166035183, 76288573228, 76410391783, 76531490850, 76651870430, 76771530525, 76890471137, 77008692267, 77126193916, 77242976086,
  77359038779, 77474381995, 77589005736, 77702910003, 77816094798, 77928560121, 78040305973, 78151332355, 78261639268, 78371226712,
  78480094688, 78588243196, 78695672235, 78802381806, 78908371908, 79013642541, 79118193705, 79222025398, 79325137620, 79427530370,
  79529203646, 79630157447, 79730391771, 79829906616, 79928701981, 80026777864, 80124134262, 80220771173, 80316688595, 80411886525,
  80506364961, 80600123899, 80693163337, 80785483272, 80877083701, 80967964621, 81058126028, 81147567920, 81236290293, 81324293144,
  81411576470, 81498140267, 81583984532, 81669109262, 81753514454, 81837200104, 81920166209, 82002412766, 82083939772, 82164747224,
  82244835119, 82324203455, 82402852228, 82480781436, 82557991077, 82634481149, 82710251649, 82785302575, 82859633926, 82933245700,
  83006137895, 83078310511, 83149763546, 83220496999, 83290510870, 83359805159, 83428379865, 83496234989, 83563370531, 83629786492,
  83695482873, 83760459674, 83824716898, 83888254546, 83951072619, 84013171121, 84074550053, 84135209419, 84195149222, 84254369465,
  84312870152, 84370651286, 84427712872, 84484054915, 84539677419, 84594580389, 84648763831, 84702227750, 84754972152, 84806997043,
  84858302429, 84908888316, 84958754712, 85007901623, 85056329057, 85104037020, 85151025520, 85197294565, 85242844162, 85287674320,
  85331785046, 85375176348, 85417848234, 85459800713, 85501033792, 85541547479, 85581341783, 85620416711, 85658772272, 85696408473,
  85733325321, 85769522824, 85805000990, 85839759825, 85873799335, 85907119527, 85939720407, 85971601980, 86002764251, 86033207224,
  86062930903, 86091935292, 86120220392, 86147786206, 86174632734, 86200759976, 86226167931, 86250856597, 86274825971, 86298076048,
  86320606823, 86342418288, 86363510435, 86383883254, 86403536732, 86422470856, 86440685611, 86458180980, 86474956946, 86491013490,
  86506350593, 86520968235, 86534866394, 86548045049, 86560504179, 86572243761, 86583263772, 86593564191, 86603144995, 86612006161,
  86620147667, 86627569491, 86634271612, 86640254009, 86645516661, 86650059548, 86653882651, 86656985951, 86659369430, 86661033072,
  86661976860, 86662200779, 86661704816, 86660488957, 86658553190, 86655897505, 86652521892, 86648426343, 86643610851, 86638075410,
  86631820016, 86624844666, 86617149358, 86608734092, 86599598869, 86589743691, 86579168563, 86567873490, 86555858479, 86543123539,
  86529668680, 86515493913, 86500599252, 86484984712, 86468650309, 86451596060, 86433821984, 86415328102, 86396114436, 86376181009,
  86355527846, 86334154972, 86312062415, 86289250202, 86265718364, 86241466930, 86216495933, 86190805405, 86164395379, 86137265890,
  86109416974, 86080848666, 86051561003, 86021554023, 85990827764, 85959382264, 85927217563, 85894333700, 85860730714, 85826408645,
  85791367534, 85755607420, 85719128343, 85681930342, 85644013457, 85605377727, 85566023190, 85525949884, 85485157846, 85443647113,
  85401417719, 85358469699, 85314803086, 85270417911, 85225314204, 85179491993, 85132951305, 85085692165, 85037714595, 84989018615,
  84939604243, 84889471494, 84838620380, 84787050910, 84734763090, 84681756923, 84628032407, 84573589538, 84518428307, 84462548701,
  84405950702, 84348634287, 84290599428, 84231846092, 84172374241, 84112183829, 84051274806, 83989647114, 83927300688, 83864235456,
  83800451338, 83735948245, 83670726081, 83604784739, 83538124103, 83470744047, 83402644434, 83333825115, 83264285929, 83194026700,
  83123047241, 83051347347, 82978926798, 82905785355, 82831922799, 82757338927, 82682033555, 82606006514, 82529257652, 82451786832,
  82373593938, 82294678865, 82215041522, 82134681833, 82053599736, 81971795182, 81889268136, 81806018576, 81722046492, 81637351886,
  81551934771, 81465795173, 81378933127, 81291348681, 81203041891, 81114012823, 81024261553, 80933788167, 80842592758, 80750675428,
  80658036287, 80564675452, 80470593048, 80375789207, 80280264068, 80184017775, 80087050478, 79989362333, 79890953502, 79791824149,
  79691974445, 79591404565, 79490114686, 79388104990, 79285375666, 79181926917, 79077758946, 78972871957, 78867266156, 78760941749,
  78653898942, 78546137942, 78437658953, 78328462185, 78218547846, 78107916142, 77996567276, 77884501449, 77771718859, 77658219701,
  77544004166, 77429072441, 77313424709, 77197061148, 77079981932, 76962187229, 76843677201, 76724452004, 76604511789, 76483856701,
  76362486879, 76240402454, 76117603549, 75994090277, 75869862742, 75744921040, 75619265256, 75492895463, 75365811725, 75238014093,
  75109502608, 74980277296, 74850338173, 74719685238, 74588318480, 74456237874, 74323443376, 74189934929, 74055712459, 73920775872,
  73785125063, 73648759902, 73511680245, 73373885925, 73235376756, 73096152532, 72956213023, 72815557977, 72674187119, 72532100149,
  72389296741, 72245776543, 72101539176, 71956584231, 71810911270, 71664519826, 71517409398, 71369579453, 71221029421, 71071758696,
  70921766633, 70771052547, 70619615712, 70467455357, 70314570664, 70160960768, 70006624752, 69851561646, 69695770420, 69539249986,
  69381999190, 69224016809, 69065301547, 68905852030, 68745666799, 68584744302, 68423082888, 68260680797, 68097536146, 67933646919,
  67769010946, 67603625883, 67437489176, 67270602947, 67102969364, 66934590475, 66765468167, 66595604372, 66425000986, 66253660588,
  66081584396, 65908774237, 65735231900, 65560959138, 65385957664, 65210229157, 65033775256, 64856597564, 64678697601, 64500076894,
  64320736934, 64140679174, 63959905028, 63778415873, 63596212999, 63413297708, 63229671262, 63045334886, 62860289765, 62674536996,
  62488077687, 62300912907, 62113043686, 61924471014, 61735195842, 61545219080, 61354541599, 61163164176, 60971087600, 60778312619,
  60584839941, 60390670232, 60195804116, 60000242850, 59803988207, 59607040551, 59409400318, 59211067785, 59012043184, 58812326820,
  58611918834, 58410819321, 58209029061, 58006548050, 57803376236, 57599513519, 57394959751, 57189714734, 56983778220, 56777150043,
  56569829852, 56361817243, 56153111761, 55943713033, 55733620493, 55522833520, 55311351578, 55099173930, 54886300222, 54672729741,
  54458461566, 54243494711, 54027828126, 53811460697, 53594391403, 53376618994, 53158142151, 52938959483, 52719069527, 52498470917,
  52277162036, 52055141190, 51832406602, 51608956678, 51384789610, 51159903102, 50934295188, 50707963713, 50480906253, 50253120601,
  50024604106, 49795354408, 49565368594, 49334643935, 49103177504, 48870966234, 48638006961, 48404296357, 48169830925, 47934607049,
  47698620958, 47461868724, 47224346264, 46986049280, 46746973474, 46507114157, 46266466431, 46025025178, 45782785043, 45539740419,
  45295885437, 45051213937, 44805719457, 44559395206, 44312234126, 44064228660, 43815370835, 43565652223, 43315063895, 43063596370,
  42811239560, 42557982697, 42303814283, 42048721900, 41792692141, 41535710456, 41277760949, 41018826133, 40758886567, 40497920406,
  40235902741, 39972803874, 39709229359, 39445187118, 39180663772, 38915640337, 38650124754, 38384114142, 38117699197, 37850705618,
  37583213692, 37315220406, 37046722708, 36777717502, 36508201651, 36238171972, 35967625240, 35696552279, 35424955677, 35152832065,
  34880178027, 34606990095, 34333264750, 34058992229, 33784175105, 33508809696, 33232892278, 32956419041, 32679379664, 32401776706,
  32123606203, 31844864099, 31565546287, 31285648590, 31005166766, 30724096498, 30442426471, 30160159161, 29877290028, 29593814453,
  29309727736, 29025025096, 28739789439, 28454089143, 28167742870, 27880760232, 27593120950, 27304819523, 27015865739, 26726238510,
  26435932043, 26145035454, 25853447551, 25561162153, 25268172984, 24974473606, 24680057464, 24384917880, 24089065153, 23792475119,
  23495140657, 23197054451, 22898227056, 22598632791, 22298263867, 21997130992, 21695207228, 21392541768, 21089087752, 20784816926,
  20479720284, 20173788548, 19867012222, 19559402416, 19250928219, 18941579349, 18631345266, 18320215089, 18008200130, 17695266375,
  17381401967, 17066594718, 16750866370, 16434187773, 16116493544, 15797824231, 15478153362, 15157443822, 14835721470, 14512926146,
  14189093274, 13864148459, 13538112901, 13210957810, 12882662362, 12553210647, 12222578392, 11890740120, 11557676933, 11223365197,
  10887780413, 10550898856, 10212688215, 9873144454, 9532212242, 9189859750, 8846053419, 8500757516, 8153933847, 7805542631,
  7455540313, 7103881468, 6750516757, 6395404734, 6038473535, 5679661362, 5318901186, 4956119485, 4591235570, 4224161015,
  3854797260, 3483038743, 3108754371, 2731803178, 2352023062, 1969224437, 1583184782, 1193632437, 800235623, 402573875,
  0]

private def c169_out : List Nat :=
[0, 342668106, 684676540, 1026024948, 1366712978, 1706740281, 2046106508, 2384811314, 2722854355, 3060235290,
  3396953778, 3733009482, 4068402067, 4403131199, 4737196546, 5070597778, 5403334568, 5735406590, 6066813520, 6397555036,
  6727630817, 7057040546, 7385783907, 7713860584, 8041270266, 8368012642, 8694087402, 9019494240, 9344232851, 9668302931,
  9991704178, 10314436293, 10636498977, 10957891935, 11278614871, 11598667493, 11918049510, 12236760632, 12554800572, 12872169044,
  13188865764, 13504890449, 13820242818, 14134922593, 14448929495, 14762263249, 15074923580, 15386910216, 15698222885, 16008861318,
  16318825248, 16628114408, 16936728533, 17244667360, 17551930628, 17858518077, 18164429448, 18469664485, 18774222931, 19078104533,
  19381309039, 19683836198, 19985685760, 20286857477, 20587351103, 20887166393, 21186303104, 21484760993, 21782539819, 22079639343,
  22376059328, 22671799537, 22966859734, 23261239687, 23554939163, 23847957931, 24140295761, 24431952425, 24722927697, 25013221351,
  25302833162, 25591762908, 25880010368, 26167575321, 26454457548, 26740656832, 27026172956, 27311005705, 27595154866, 27878620226,
  28161401573, 28443498698, 28724911392, 29005639447, 29285682657, 29565040817, 29843713723, 30121701172, 30399002963, 30675618895,
  30951548770, 31226792389, 31501349555, 31775220073, 32048403749, 32320900389, 32592709801, 32863831794, 33134266178, 33404012764,
  33673071364, 33941441792, 34209123862, 34476117390, 34742422193, 35008038089, 35272964896, 35537202434, 35800750525, 36063608990,
  36325777653, 36587256337, 36848044868, 37108143072, 37367550777, 37626267811, 37884294003, 38141629183, 38398273183, 38654225834,
  38909486971, 39164056427, 39417934038, 39671119641, 39923613072, 40175414170, 40426522773, 40676938722, 40926661858, 41175692024,
  41424029062, 41671672816, 41918623130, 42164879851, 42410442825, 42655311900, 42899486924, 43142967747, 43385754219, 43627846191,
  43869243516, 44109946046, 44349953635, 44589266138, 44827883411, 45065805310, 45303031692, 45539562416, 45775397340, 46010536325,
  46244979231, 46478725919, 46711776252, 46944130093, 47175787307, 47406747758, 47637011311, 47866577833, 48095447192, 48323619255,
  48551093891, 48777870970, 49003950362, 49229331938, 49454015570, 49678001130, 49901288492, 50123877530, 50345768120, 50566960136,
  50787453455, 51007247954, 51226343511, 51444740004, 51662437313, 51879435317, 52095733898, 52311332936, 52526232313, 52740431913,
  52953931618, 53166731312, 53378830881, 53590230209, 53800929183, 54010927689, 54220225615, 54428822849, 54636719279, 54843914794,
  55050409285, 55256202642, 55461294756, 55665685519, 55869374824, 56072362563, 56274648630, 56476232920, 56677115327, 56877295746,
  57076774074, 57275550208, 57473624044, 57670995481, 57867664417, 58063630751, 58258894383, 58453455213, 58647313141, 58840468069,
  59032919899, 59224668534, 59415713876, 59606055829, 59795694297, 59984629186, 60172860400, 60360387845, 60547211428, 60733331055,
  60918746634, 61103458074, 61287465283, 61470768170, 61653366644, 61835260617, 62016449998, 62196934700, 62376714634, 62555789712,
  62734159848, 62911824955, 63088784947, 63265039739, 63440589245, 63615433382, 63789572065, 63963005212, 64135732739, 64307754564,
  64479070606, 64649680783, 64819585014, 64988783220, 65157275320, 65325061236, 65492140889, 65658514200, 65824181092, 65989141488,
  66153395311, 66316942485, 66479782935, 66641916585, 66803343361, 66964063188, 67124075993, 67283381703, 67441980245, 67599871546,
  67757055535, 67913532141, 68069301293, 68224362920, 68378716953, 68532363322, 68685301958, 68837532792, 68989055757, 69139870785,
  69289977808, 69439376760, 69588067574, 69736050184, 69883324525, 70029890532, 70175748139, 70320897283, 70465337899, 70609069924,
  70752093294, 70894407946, 71036013818, 71176910847, 71317098972, 71456578130, 71595348261, 71733409303, 71870761195, 72007403877,
  72143337288, 72278561369, 72413076059, 72546881299, 72679977030, 72812363193, 72944039728, 73075006577, 73205263681, 73334810983,
  73463648424, 73591775946, 73719193491, 73845901003, 73971898424, 74097185696, 74221762764, 74345629570, 74468786058, 74591232172,
  74712967857, 74833993056, 74954307714, 75073911776, 75192805187, 75310987892, 75428459837, 75545220968, 75661271231, 75776610572,
  75891238937, 76005156274, 76118362530, 76230857652, 76342641588, 76453714286, 76564075695, 76673725763, 76782664439, 76890891673,
  76998407414, 77105211613, 77211304220, 77316685185, 77421354460, 77525311997, 77628557747, 77731091663, 77832913697, 77934023803,
  78034421934, 78134108044, 78233082087, 78331344018, 78428893792, 78525731365, 78621856693, 78717269733, 78811970441, 78905958775,
  78999234693, 79091798152, 79183649112, 79274787532, 79365213372, 79454926592, 79543927152, 79632215013, 79719790137, 79806652486,
  79892802023, 79978238710, 80062962510, 80146973388, 80230271308, 80312856234, 80394728132, 80475886967, 80556332705, 80636065312,
  80715084756, 80793391003, 80870984022, 80947863780, 81024030246, 81099483389, 81174223178, 81248249582, 81321562571, 81394162116,
  81466048187, 81537220754, 81607679789, 81677425263, 81746457148, 81814775416, 81882380038, 81949270987, 82015448235, 82080911754,
  82145661517, 82209697497, 82273019667, 82335627999, 82397522466, 82458703040, 82519169695, 82578922403, 82637961136, 82696285866,
  82753896566, 82810793207, 82866975761, 82922444199, 82977198491, 83031238608, 83084564519, 83137176193, 83189073599, 83240256705,
  83290725478, 83340479884, 83389519889, 83437845457, 83485456550, 83532353131, 83578535161, 83624002600, 83668755407, 83712793541,
  83756116959, 83798725618, 83840619475, 83881798486, 83922262607, 83962011794, 84001046003, 84039365190, 84076969311, 84113858321,
  84150032177, 84185490835, 84220234252, 84254262384, 84287575190, 84320172628, 84352054656, 84383221234, 84413672321, 84443407879,
  84472427869, 84500732254, 84528320997, 84555194062, 84581351414, 84606793019, 84631518844, 84655528858, 84678823030, 84701401330,
  84723263730, 84744410203, 84764840722, 84784555262, 84803553800, 84821836313, 84839402779, 84856253179, 84872387494, 84887805707,
  84902507801, 84916493762, 84929763576, 84942317232, 84954154718, 84965276025, 84975681145, 84985370071, 84994342797, 85002599318,
  85010139632, 85016963736, 85023071629, 85028463311, 85033138784, 85037098049, 85040341110, 85042867971, 85044678638, 85045773116,
  85046151413, 85045813536, 85044759493, 85042989294, 85040502949, 85037300468, 85033381863, 85028747145, 85023396326, 85017329418,
  85010546434, 85003047387, 84994832290, 84985901157, 84976254000, 84965890833, 84954811668, 84943016518, 84930505396, 84917278313,
  84903335281, 84888676311, 84873301413, 84857210596, 84840403869, 84822881239, 84804642712, 84785688294, 84766017987, 84745631794,
  84724529716, 84702711751, 84680177896, 84656928145, 84632962491, 84608280924, 84582883432, 84556769999, 84529940608, 84502395237,
  84474133862, 84445156455, 84415462985, 84385053417, 84353927711, 84322085824, 84289527707, 84256253308, 84222262568, 84187555423,
  84152131804, 84115991636, 84079134837, 84041561319, 84003270986, 83964263735, 83924539454, 83884098024, 83842939316, 83801063191,
  83758469501, 83715158086, 83671128774, 83626381381, 83580915708, 83534731570, 83487828796, 83440207229, 83391866722, 83342807143,
  83293028370, 83242530297, 83191312827, 83139375874, 83086719362, 83033343227, 82979247416, 82924431885, 82868896600, 82812641537,
  82755666682, 82697972029, 82639557581, 82580423351, 82520569358, 82459995630, 82398702203, 82336689120, 82273956431, 82210504194,
  82146332472, 82081441336, 82015830861, 81949501130, 81882452231, 81814684256, 81746197304, 81676991477, 81607066883, 81536423633,
  81465061843, 81392981631, 81320183121, 81246666438, 81172431711, 81097479075, 81021808676, 80945420660, 80868315175, 80790492371,
  80711952396, 80632695401, 80552721536, 80472030952, 80390623801, 80308500237, 80225660411, 80142104474, 80057832573, 79972844855,
  79887141463, 79800722540, 79713588225, 79625738654, 79537173959, 79447894270, 79357899712, 79267190406, 79175766469, 79083628013,
  78990775147, 78897207976, 78802926598, 78707931104, 78612221580, 78515798104, 78418660748, 78320809575, 78222244640, 78122965991,
  78022973666, 77922267694, 77820848095, 77718714879, 77615868046, 77512307585, 77408033475, 77303045683, 77197344162, 77090928854,
  76983799687, 76875956577, 76767399423, 76658128112, 76548142514, 76437442484, 76326027860, 76213898463, 76101054096, 75987494544,
  75873219573, 75758228928, 75642522333, 75526099492, 75408960085, 75291103769, 75172530178, 75053238920, 74933229577, 74812501702,
  74691054819, 74568888423, 74446001976, 74322394907, 74198066611, 74073016446, 73947243731, 73820747745, 73693527725, 73565582861,
  73436912296, 73307515122, 73177390376, 73046537037, 72914954023, 72782640185, 72649594300, 72515815067, 72381301099, 72246050913,
  72110062920, 71973335411, 71835866540, 71697654296, 71558700264, 71419006065, 71278573232, 71137403176, 70995497348, 70852857172,
  70709484601, 70565380545, 70420546383, 70274983469, 70128693130, 69981676667, 69833935356, 69685470445, 69536283157, 69386374652,
  69235746099, 69084398640, 68932333391, 68779551439, 68626053846, 68471841608, 68316915732, 68161277196, 68004926951, 67847865919,
  67690094956, 67531614928, 67372426672, 67212530997, 67051928682, 66890620477, 66728607103, 66565889250, 66402467538, 66238342598,
  66073515029, 65907985401, 65741754252, 65574822088, 65407189903, 65238859091, 65069829962, 64900102883, 64729678099, 64558555820,
  64386736313, 64214219719, 64041006144, 63867096220, 63692489976, 63517187406, 63341188465, 63164493072, 62987101107, 62809012410,
  62630226885, 62450744291, 62270564349, 62089686737, 61908111197, 61725837322, 61542864659, 61359192823, 61174821272, 60989749757,
  60803977754, 60617504574, 60430329480, 60242451684, 60053870347, 59864584699, 59674593794, 59483896628, 59292492143, 59100379222,
  58907556822, 58714023704, 58519778566, 58324820043, 58129146906, 57932757760, 57735650832, 57537824600, 57339277394, 57140007334,
  56940012704, 56739291443, 56537841711, 56335661239, 56132747897, 55929099396, 55724713339, 55519587249, 55313718519, 55107104407,
  54899742076, 54691628565, 54482760786, 54273135529, 54062749411, 53851599047, 53639680743, 53426990639, 53213524700, 52999278702,
  52784248220, 52568428622, 52351815043, 52134402380, 51916185267, 51697158125, 51477314982, 51256649537, 51035155129, 50812824702,
  50589650763, 50365625341, 50140739929, 49914985445, 49688352086, 49460829273, 49232405529, 49003068324, 48772803886, 48541596916,
  48309430242, 48076284308, 47842135841, 47607597833, 47372730123, 47137559957, 46901992914, 46666027191, 46429656699, 46192883863,
  45955706824, 45718123702, 45480132596, 45241727199, 45002909962, 44763678924, 44524032104, 44283967500, 44043478566, 43802558673,
  43561214863, 43319454263, 43077256262, 42834614001, 42591544028, 42348039450, 42104102807, 41859755789, 41614962620, 41369716155,
  41124018887, 40877878243, 40631282019, 40384227784, 40136713069, 39888735397, 39640292248, 39391386177, 39142014635, 38892169868,
  38641849220, 38391055278, 38139785355, 37888047370, 37635827942, 37383108083, 37129895733, 36876188007, 36622075599, 36367384205,
  36112194108, 35856502294, 35600305706, 35343601247, 35086385775, 34828656105, 34570409007, 34311635304, 34052337579, 33792512461,
  33532156529, 33271266313, 33009838289, 32747862692, 32485342090, 32222272798, 31958651087, 31694473145, 31429728645, 31164420143,
  30898543670, 30632095167, 30365070521, 30097465552, 29829276012, 29560497581, 29291118940, 29021142557, 28750563889, 28479378312,
  28207581121, 27935167529, 27662220438, 27388808219, 27114749529, 26840053974, 26564701270, 26288685910, 26012017675, 25734675471,
  25456653498, 25178040866, 24898736375, 24618733839, 24338026973, 24056609333, 23774474356, 23491615357, 23208042625, 22923731990,
  22638676322, 22352868296, 22066318458, 21779001118, 21490908477, 21202051234, 20912402441, 20622011280, 20330830882, 20038832980,
  19746008558, 19452348326, 19157842775, 18862503003, 18566298086, 18269217729, 17971251377, 17672388136, 17372639302, 17071970845,
  16770370893, 16467827241, 16164361613, 15859944840, 15554511521, 15248102184, 14940690335, 14632238839, 14322773531, 14012234228,
  13700656329, 13387965412, 13074182651, 12759279225, 12443234281, 12126031877, 11807647705, 11488056251, 11167238581, 10845171019,
  10521829022, 10197188819, 9871218051, 9543912628, 9215217162, 8885099763, 8553526807, 8220462488, 7885868534, 7549705080,
  7211928478, 6872493200, 6531349794, 6188456688, 5843741878, 5497143408, 5148594070, 4798020138, 4445340686, 4090467013,
  3733300233, 3373734394, 3011637924, 2646869262, 2279265537, 1908636141, 1534757120, 1157354665, 776093417, 390545747,
  0]

private def c170_m0 : List Nat :=
[0, 300016502, 599427939, 898234247, 1196435360, 1494031214, 1791021744, 2087406886, 2383186576, 2678360750,
  2972929344, 3266892294, 3560249536, 3853001007, 4145146643, 4436686382, 4727620160, 5017947915, 5307669584, 5596785105,
  5885294415, 6173197452, 6460494154, 6747184460, 7033268307, 7318745634, 7603616380, 7887880484, 8171537884, 8454588520,
  8737032331, 9018869257, 9300099237, 9580722211, 9860738119, 10140146902, 10418948499, 10697142852, 10974729901, 11251709587,
  11528081851, 11803846634, 12079003878, 12353553524, 12627495514, 12900829790, 13173556295, 13445674970, 13717185759, 13988088604,
  14258383448, 14528070234, 14797148905, 15065619405, 15333481678, 15600735667, 15867381317, 16133418572, 16398847376, 16663667674,
  16927879411, 17191482533, 17454476984, 17716862710, 17978639657, 18239807770, 18500366996, 18760317281, 19019658572, 19278390815,
  19536513957, 19794027946, 20050932729, 20307228253, 20562914467, 20817991318, 21072458755, 21326316726, 21579565180, 21832204066,
  22084233333, 22335652930, 22586462807, 22836662914, 23086253200, 23335233616, 23583604113, 23831364641, 24078515151, 24325055595,
  24570985923, 24816306088, 25061016041, 25305115734, 25548605120, 25791484151, 26033752780, 26275410960, 26516458644, 26756895786,
  26996722339, 27235938257, 27474543494, 27712538005, 27949921744, 28186694667, 28422856728, 28658407882, 28893348085, 29127677293,
  29361395462, 29594502547, 29826998506, 30058883295, 30290156870, 30520819189, 30750870209, 30980309888, 31209138183, 31437355052,
  31664960453, 31891954345, 32118336686, 32344107435, 32569266551, 32793813993, 33017749720, 33241073692, 33463785868, 33685886209,
  33907374674, 34128251224, 34348515819, 34568168420, 34787208988, 35005637483, 35223453867, 35440658100, 35657250144, 35873229961,
  36088597512, 36303352759, 36517495664, 36731026189, 36943944297, 37156249949, 37367943108, 37579023737, 37789491798, 37999347254,
  38208590068, 38417220204, 38625237624, 38832642292, 39039434171, 39245613225, 39451179417, 39656132712, 39860473073, 40064200465,
  40267314852, 40469816199, 40671704469, 40872979628, 41073641641, 41273690472, 41473126087, 41671948451, 41870157530, 42067753289,
  42264735694, 42461104711, 42656860306, 42852002446, 43046531097, 43240446226, 43433747800, 43626435785, 43818510149, 44009970860,
  44200817885, 44391051192, 44580670750, 44769676526, 44958068489, 45145846608, 45333010852, 45519561190, 45705497592, 45890820027,
  46075528465, 46259622877, 46443103232, 46625969502, 46808221657, 46989859669, 47170883509, 47351293149, 47531088562, 47710269719,
  47888836593, 48066789157, 48244127384, 48420851248, 48596960722, 48772455780, 48947336397, 49121602548, 49295254208, 49468291351,
  49640713954, 49812521993, 49983715443, 50154294282, 50324258486, 50493608033, 50662342900, 50830463066, 50997968508, 51164859205,
  51331135137, 51496796282, 51661842620, 51826274131, 51990090796, 52153292595, 52315879510, 52477851522, 52639208612, 52799950763,
  52960077957, 53119590177, 53278487407, 53436769630, 53594436830, 53751488991, 53907926097, 54063748134, 54218955087, 54373546942,
  54527523685, 54680885302, 54833631780, 54985763107, 55137279269, 55288180254, 55438466051, 55588136648, 55737192033, 55885632196,
  56033457126, 56180666813, 56327261247, 56473240418, 56618604317, 56763352935, 56907486263, 57051004292, 57193907014, 57336194422,
  57477866507, 57618923263, 57759364682, 57899190757, 58038401481, 58176996848, 58314976852, 58452341486, 58589090744, 58725224621,
  58860743111, 58995646209, 59129933910, 59263606208, 59396663099, 59529104577, 59660930638, 59792141276, 59922736488, 60052716268,
  60182080612, 60310829515, 60438962972, 60566480979, 60693383531, 60819670623, 60945342251, 61070398409, 61194839092, 61318664295,
  61441874012, 61564468238, 61686446967, 61807810192, 61928557907, 62048690105, 62168206779, 62287107921, 62405393524, 62523063578,
  62640118075, 62756557005, 62872380358, 62987588123, 63102180289, 63216156844, 63329517774, 63442263067, 63554392709, 63665906686,
  63776804983, 63887087586, 63996754480, 64105805650, 64214241081, 64322060757, 64429264663, 64535852784, 64641825105, 64747181610,
  64851922284, 64956047112, 65059556080, 65162449173, 65264726377, 65366387678, 65467433063, 65567862518, 65667676031, 65766873589,
  65865455180, 65963420793, 66060770417, 66157504042, 66253621658, 66349123256, 66444008828, 66538278366, 66631931862, 66724969310,
  66817390704, 66909196040, 67000385313, 67090958519, 67180915655, 67270256720, 67358981712, 67447090631, 67534583477, 67621460252,
  67707720958, 67793365597, 67878394174, 67962806693, 68046603160, 68129783582, 68212347966, 68294296320, 68375628653, 68456344976,
  68536445299, 68615929635, 68694797996, 68773050396, 68850686850, 68927707374, 69004111983, 69079900696, 69155073530, 69229630505,
  69303571641, 69376896959, 69449606480, 69521700227, 69593178224, 69664040495, 69734287066, 69803917962, 69872933211, 69941332840,
  70009116877, 70076285352, 70142838294, 70208775735, 70274097706, 70338804239, 70402895367, 70466371123, 70529231542, 70591476659,
  70653106510, 70714121131, 70774520559, 70834304831, 70893473986, 70952028061, 71009967096, 71067291131, 71124000205, 71180094359,
  71235573634, 71290438071, 71344687711, 71398322595, 71451342766, 71503748266, 71555539137, 71606715422, 71657277163, 71707224402,
  71756557182, 71805275546, 71853379536, 71900869194, 71947744563, 71994005684, 72039652599, 72084685350, 72129103977, 72172908521,
  72216099022, 72258675520, 72300638054, 72341986662, 72382721381, 72422842249, 72462349302, 72501242575, 72539522102, 72577187917,
  72614240051, 72650678536, 72686503402, 72721714677, 72756312388, 72790296561, 72823667220, 72856424387, 72888568083, 72920098328,
  72951015138, 72981318529, 73011008514, 73040085104, 73068548307, 73096398130, 73123634577, 73150257648, 73176267343, 73201663657,
  73226446582, 73250616108, 73274172222, 73297114906, 73319444140, 73341159900, 73362262157, 73382750880, 73402626032, 73421887572,
  73440535454, 73458569628, 73475990039, 73492796626, 73508989323, 73524568058, 73539532753, 73553883322, 73567619674, 73580741710,
  73593249323, 73605142399, 73616420813, 73627084432, 73637133132, 73646566799, 73655385329, 73663588630, 73671176619, 73678149223,
  73684506375, 73690248016, 73695374097, 73699884576, 73703779418, 73707058596, 73709722090, 73711769887, 73713201982, 73714018376,
  73714219078, 73713804101, 73712773467, 73711127202, 73708865340, 73705987920, 73702494987, 73698386591, 73693662788, 73688323641,
  73682369218, 73675799592, 73668614840, 73660815045, 73652400294, 73643370678, 73633726293, 73623467240, 73612593621, 73601105545,
  73589003124, 73576286473, 73562955711, 73549010960, 73534452346, 73519279998, 73503494048, 73487094631, 73470081884, 73452455947,
  73434216965, 73415365083, 73395900447, 73375823207, 73355133515, 73333831523, 73311917385, 73289391258, 73266253300, 73242503669,
  73218142526, 73193170031, 73167586346, 73141391634, 73114586059, 73087169783, 73059142971, 73030505787, 73001258395, 72971400959,
  72940933643, 72909856610, 72878170023, 72845874044, 72812968835, 72779454557, 72745331369, 72710599430, 72675258896, 72639309923,
  72602752665, 72565587274, 72527813900, 72489432691, 72450443796, 72410847367, 72370643553, 72329832500, 72288414351, 72246389246,
  72203757320, 72160518705, 72116673529, 72072221919, 72027163998, 71981499884, 71935229689, 71888353522, 71840871487, 71792783680,
  71744090195, 71694791119, 71644886534, 71594376515, 71543261131, 71491540446, 71439214517, 71386283394, 71332747121, 71278605736,
  71223859270, 71168507747, 71112551183, 71055989585, 70998822952, 70941051276, 70882674539, 70823692715, 70764105767, 70703913649,
  70643116306, 70581713673, 70519705674, 70457092223, 70393873223, 70330048567, 70265618134, 70200581793, 70134939399, 70068690796,
  70001835814, 69934374269, 69866305965, 69797630690, 69728348218, 69658458308, 69587960704, 69516855132, 69445141303, 69372818911,
  69299887631, 69226347120, 69152197016, 69077436938, 69002066484, 68926085231, 68849492735, 68772288529, 68694472123, 68616043000,
  68537000620, 68457344415, 68377073788, 68296188115, 68214686740, 68132568977, 68049834104, 67966481366, 67882509969, 67797919081,
  67712707827, 67626875289, 67540420501, 67453342448, 67365640059, 67277312207, 67188357700, 67098775278, 67008563604, 66917721258,
  66826246724, 66734138377, 66641394461, 66548016434, 66454005734, 66359364143, 66264093593, 66168195450, 66071671060, 65974521726,
  65876748757, 65778353444, 65679337059, 65579700855, 65479446042, 65378573836, 65277085434, 65174982015, 65072264740, 64968934723,
  64864993034, 64760440777, 64655279092, 64549508991, 64443131440, 64336147495, 64228558168, 64120364478, 64011567566, 63902168355,
  63792167723, 63681566555, 63570365776, 63458566233, 63346168754, 63233174148, 63119583204, 63005396691, 62890615390, 62775240062,
  62659271417, 62542710146, 62425556951, 62307812514, 62189477560, 62070552730, 61951038550, 61830935590, 61710244400, 61588966059,
  61467100615, 61344648588, 61221610478, 61097986762, 60973777898, 60848984322, 60723606449, 60597644673, 60471099330, 60343970770,
  60216259322, 60087965292, 59959088965, 59829630602, 59699590406, 59568968593, 59437765357, 59305980869, 59173615276, 59040668663,
  58907141131, 58773032755, 58638343588, 58503073657, 58367222964, 58230791487, 58093779179, 57956185925, 57818011627, 57679256159,
  57539919371, 57400001084, 57259501093, 57118419681, 56976757532, 56834514260, 56691689537, 56548282917, 56404293926, 56259722149,
  56114567049, 55968828059, 55822505139, 55675597655, 55528104938, 55380026289, 55231360973, 55082108221, 54932267230, 54781837261,
  54630817439, 54479206850, 54327004545, 54174209640, 54020821106, 53866837875, 53712258948, 53557083172, 53401309691, 53244937379,
  53087964949, 52930391070, 52772214362, 52613433400, 52454046831, 52294053128, 52133450713, 51972237954, 51810413167, 51647974742,
  51484920879, 51321249719, 51156959341, 50992047965, 50826513649, 50660354078, 50493567188, 50326150772, 50158102418, 49989419880,
  49820100570, 49650142125, 49479541757, 49308296819, 49136404511, 48963861926, 48790666081, 48616813867, 48442302043, 48267127277,
  48091286115, 47914774981, 47737590180, 47559727847, 47381184117, 47201954821, 47022035628, 46841422034, 46660109351, 46478092693,
  46295366969, 46111926861, 45927766814, 45742881016, 45557263443, 45370907684, 45183807001, 44995954299, 44807342094, 44617962467,
  44427807026, 44236866845, 44045132428, 43852593561, 43659239258, 43465057638, 43270035770, 43074159481, 42877413071, 42679778959,
  42481237153, 42281763592, 42081902230, 41881651327, 41681070722, 41480187661, 41278907723, 41077229105, 40875145718, 40672659987,
  40469770053, 40266474036, 40062770035, 39858651743, 39654121611, 39449177678, 39243817963, 39038040464, 38831838635, 38625205847,
  38418149142, 38210675647, 38002764751, 37794409595, 37585626726, 37376409253, 37166759715, 36956699801, 36746193736, 36535234376,
  36323824213, 36111970674, 35899661554, 35686894423, 35473666813, 35259976246, 35045820202, 34831201236, 34616116798, 34400559135,
  34184525591, 33968018754, 33751035936, 33533585056, 33315652733, 33097219979, 32878294734, 32658874113, 32439048810, 32218644521,
  31997741529, 31776336819, 31554427336, 31332009981, 31109081613, 30885639047, 30661679054, 30437192456, 30212181836, 29986643823,
  29760574996, 29533971885, 29306830966, 29079142474, 28850908977, 28622126790, 28392792184, 28162901346, 27932443951, 27701422554,
  27469833186, 27237671788, 27004934247, 26771616383, 26537713948, 26303222622, 26068131086, 25832441808, 25596150245, 25359251773,
  25121741687, 24883615200, 24644955213, 24405830099, 24166058514, 23925650064, 23684584464, 23442856209, 23200475079, 22957419980,
  22713685111, 22469359584, 22224342198, 21978626766, 21732207005, 21485076470, 21237228598, 20988656704, 20739371077, 20489347547,
  20238578984, 19987058063, 19734795329, 19481765094, 19227959558, 18973389420, 18718027732, 18461923676, 18205030383, 17947319586,
  17688782269, 17429409142, 17169190696, 16908138029, 16646220217, 16383426965, 16119747718, 15855171582, 15589709853, 15323328501,
  15056015654, 14787759106, 14518580582, 14248450914, 13977304699, 13705182467, 13432057723, 13157893331, 12882715128, 12606462930,
  12329172136, 12050768324, 11771272668, 11490656347, 11208898508, 10925983209, 10641886142, 10356581793, 10070051228, 9782270771,
  9493215879, 9202862781, 8911179118, 8618160799, 8323752438, 8027922144, 7730636293, 7431859079, 7131552230, 6829675880,
  6526186383, 6221038209, 5914181908, 5605575907, 5295148202, 4982836837, 4668574604, 4352287777, 4033895430, 3713308862,
  3390429187, 3065150453, 2737341088, 2406859530, 2073542910, 1737200618, 1397608702, 1054493352, 707519208, 356258642,
  0]

private def c170_out : List Nat :=
[0, 295814940, 591029801, 885644557, 1179659181, 1473073647, 1765887929, 2058102000, 2349715834, 2640729404,
  2931142685, 3220955650, 3510168274, 3798780530, 4086792393, 4374203837, 4661014836, 4947225364, 5232835396, 5517844906,
  5802253868, 6086062257, 6369270047, 6651877214, 6933883731, 7215289574, 7496094717, 7776299136, 8055902805, 8334905699,
  8613307794, 8891109064, 9168309485, 9444909032, 9720907680, 9996305405, 10271102182, 10545297987, 10818892795, 11091886582,
  11364279324, 11636070997, 11907261577, 12177851039, 12447839360, 12717226516, 12986012483, 13254197237, 13521780755, 13788763013,
  14055143988, 14320923656, 14586101994, 14850678979, 15114654588, 15378028797, 15640801584, 15902972926, 16164542800, 16425511183,
  16685878053, 16945643387, 17204807163, 17463369358, 17721329950, 17978688917, 18235446237, 18491601888, 18747155848, 19002108096,
  19256458609, 19510207366, 19763354346, 20015899527, 20267842888, 20519184408, 20769924066, 21020061841, 21269597712, 21518531658,
  21766863659, 22014593694, 22261721742, 22508247783, 22754171798, 22999493765, 23244213665, 23488331478, 23731847185, 23974760765,
  24217072199, 24458781468, 24699888552, 24940393432, 25180296089, 25419596504, 25658294658, 25896390532, 26133884107, 26370775365,
  26607064287, 26842750855, 27077835051, 27312316857, 27546196254, 27779473225, 28012147752, 28244219817, 28475689403, 28706556492,
  28936821067, 29166483110, 29395542604, 29623999532, 29851853877, 30079105623, 30305754752, 30531801248, 30757245094, 30982086273,
  31206324769, 31429960566, 31652993647, 31875423997, 32097251599, 32318476437, 32539098495, 32759117757, 32978534208, 33197347831,
  33415558611, 33633166533, 33850171580, 34066573737, 34282372989, 34497569320, 34712162714, 34926153156, 35139540631, 35352325124,
  35564506618, 35776085099, 35987060551, 36197432959, 36407202308, 36616368582, 36824931766, 37032891845, 37240248803, 37447002625,
  37653153296, 37858700800, 38063645122, 38267986247, 38471724160, 38674858845, 38877390287, 39079318471, 39280643381, 39481365002,
  39681483319, 39880998317, 40079909981, 40278218295, 40475923244, 40673024814, 40869522989, 41065417754, 41260709093, 41455396992,
  41649481436, 41842962410, 42035839899, 42228113889, 42419784364, 42610851310, 42801314712, 42991174556, 43180430827, 43369083511,
  43557132593, 43744578059, 43931419895, 44117658086, 44303292619, 44488323480, 44672750655, 44856574130, 45039793891, 45222409925,
  45404422219, 45585830759, 45766635532, 45946836525, 46126433726, 46305427121, 46483816698, 46661602445, 46838784349, 47015362398,
  47191336579, 47366706882, 47541473294, 47715635804, 47889194400, 48062149071, 48234499807, 48406246596, 48577389428, 48747928292,
  48917863178, 49087194076, 49255920977, 49424043870, 49591562746, 49758477596, 49924788410, 50090495180, 50255597897, 50420096552,
  50583991138, 50747281646, 50909968069, 51072050399, 51233528628, 51394402750, 51554672757, 51714338643, 51873400401, 52031858026,
  52189711511, 52346960850, 52503606038, 52659647070, 52815083940, 52969916644, 53124145177, 53277769534, 53430789711, 53583205705,
  53735017511, 53886225126, 54036828547, 54186827771, 54336222795, 54485013616, 54633200232, 54780782640, 54927760838, 55074134825,
  55219904599, 55365070158, 55509631501, 55653588627, 55796941535, 55939690225, 56081834695, 56223374945, 56364310975, 56504642785,
  56644370375, 56783493745, 56922012895, 57059927825, 57197238536, 57333945028, 57470047302, 57605545359, 57740439199, 57874728823,
  58008414232, 58141495427, 58273972408, 58405845177, 58537113735, 58667778082, 58797838219, 58927294147, 59056145867, 59184393379,
  59312036684, 59439075782, 59565510673, 59691341358, 59816567837, 59941190109, 60065208174, 60188622031, 60311431679, 60433637117,
  60555238343, 60676235356, 60796628153, 60916416732, 61035601089, 61154181221, 61272157125, 61389528795, 61506296227, 61622459415,
  61738018353, 61852973033, 61967323449, 62081069592, 62194211452, 62306749020, 62418682285, 62530011236, 62640735860, 62750856146,
  62860372081, 62969283651, 63077590843, 63185293644, 63292392039, 63398886014, 63504775554, 63610060645, 63714741272, 63818817420,
  63922289075, 64025156222, 64127418847, 64229076935, 64330130471, 64430579442, 64530423834, 64629663633, 64728298825, 64826329398,
  64923755339, 65020576635, 65116793275, 65212405247, 65307412540, 65401815143, 65495613046, 65588806240, 65681394716, 65773378465,
  65864757479, 65955531752, 66045701276, 66135266045, 66224226054, 66312581298, 66400331774, 66487477478, 66574018407, 66659954559,
  66745285933, 66830012529, 66914134347, 66997651388, 67080563653, 67162871146, 67244573870, 67325671828, 67406165026, 67486053470,
  67565337166, 67644016121, 67722090343, 67799559842, 67876424627, 67952684708, 68028340096, 68103390804, 68177836844, 68251678230,
  68324914977, 68397547099, 68469574613, 68540997534, 68611815881, 68682029671, 68751638923, 68820643657, 68889043893, 68956839652,
  69024030955, 69090617825, 69156600285, 69221978358, 69286752068, 69350921440, 69414486500, 69477447273, 69539803786, 69601556066,
  69662704141, 69723248039, 69783187789, 69842523420, 69901254962, 69959382445, 70016905899, 70073825355, 70130140844, 70185852397,
  70240960046, 70295463824, 70349363762, 70402659893, 70455352249, 70507440863, 70558925768, 70609806996, 70660084580, 70709758552,
  70758828945, 70807295791, 70855159123, 70902418972, 70949075370, 70995128349, 71040577940, 71085424173, 71129667078, 71173306686,
  71216343025, 71258776124, 71300606011, 71341832712, 71382456255, 71422476664, 71461893964, 71500708179, 71538919331, 71576527442,
  71613532532, 71649934620, 71685733724, 71720929861, 71755523045, 71789513289, 71822900606, 71855685005, 71887866495, 71919445082,
  71950420770, 71980793562, 72010563458, 72039730456, 72068294552, 72096255739, 72123614008, 72150369346, 72176521739, 72202071169,
  72227017615, 72251361053, 72275101456, 72298238793, 72320773030, 72342704128, 72364032046, 72384756737, 72404878151, 72424396232,
  72443310922, 72461622155, 72479329862, 72496433968, 72512934392, 72528831047, 72544123840, 72558812672, 72572897437, 72586378020,
  72599254300, 72611526147, 72623193423, 72634255978, 72644713674, 72654566381, 72663813979, 72672456361, 72680493429, 72687925092,
  72694751268, 72700971882, 72706586868, 72711596166, 72715999726, 72719797503, 72722989460, 72725575568, 72727555804, 72728930151,
  72729698600, 72729861147, 72729417795, 72728368554, 72726713439, 72724452470, 72721585673, 72718113081, 72714034731, 72709350667,
  72704060938, 72698165598, 72691664705, 72684558323, 72676846519, 72668529366, 72659606940, 72650079321, 72639946593, 72629208844,
  72617866167, 72605918656, 72593366411, 72580209533, 72566448128, 72552082305, 72537112175, 72521537853, 72505359455, 72488577101,
  72471190915, 72453201020, 72434607543, 72415410613, 72395610359, 72375206913, 72354200408, 72332590980, 72310378765, 72287563900,
  72264146524, 72240126776, 72215504797, 72190280728, 72164454710, 72138026885, 72110997396, 72083366384, 72055133992, 72026300362,
  71996865636, 71966829956, 71936193462, 71904956294, 71873118592, 71840680494, 71807642138, 71774003660, 71739765194, 71704926873,
  71669488829, 71633451192, 71596814089, 71559577646, 71521741989, 71483307248, 71444273549, 71404641016, 71364409769, 71323579925,
  71282151596, 71240124893, 71197499920, 71154276782, 71110455578, 71066036404, 71021019350, 70975404502, 70929191940, 70882381738,
  70834973967, 70786968691, 70738365969, 70689165854, 70639368392, 70588973623, 70537981582, 70486392296, 70434205785, 70381422065,
  70328041144, 70274063024, 70219487697, 70164315147, 70108545351, 70052178277, 69995213885, 69937652125, 69879492937, 69820736253,
  69761381995, 69701430075, 69640880394, 69579732842, 69517987301, 69455643639, 69392701714, 69329161371, 69265022443, 69200284750,
  69134948100, 69069012286, 69002477089, 68935342275, 68867607595, 68799272785, 68730337565, 68660801640, 68590664697, 68519926407,
  68448586423, 68376644380, 68304099893, 68230952557, 68157201948, 68082847622, 68007889111, 67932325926, 67856157553, 67779383454,
  67702003066, 67624015798, 67545421031, 67466218119, 67386406383, 67305985114, 67224953569, 67143310970, 67061056501, 66978189307,
  66894708492, 66810613114, 66725902186, 66640574670, 66554629474, 66468065448, 66380881379, 66293075984, 66204647904, 66115595697,
  66025917825, 65935612642, 65844678369, 65753116426, 65660928213, 65568115475, 65474680107, 65380623436, 65285946772, 65190651381,
  65094738536, 64998209491, 64901065482, 64803307727, 64704937399, 64605955679, 64506363729, 64406162693, 64305353696, 64203937819,
  64101916096, 63999289597, 63896059429, 63792226569, 63687791949, 63582756593, 63477121478, 63370887591, 63264056040, 63156627716,
  63048603463, 62939984135, 62830770624, 62720963746, 62610564296, 62499573052, 62387990772, 62275818194, 62163056067, 62049705121,
  61935766037, 61821239474, 61706126105, 61590426581, 61474141597, 61357271764, 61239817580, 61121779584, 61003158297, 60883954770,
  60764169021, 60643801542, 60522852804, 60401323256, 60279213328, 60156523427, 60033253941, 59909405235, 59784977619, 59659971415,
  59534386925, 59408224428, 59281484181, 59154166419, 59026271318, 58897799069, 58768749838, 58639123771, 58508920988, 58378141549,
  58246785529, 58114852978, 57982343923, 57849258366, 57715596284, 57581357631, 57446542333, 57311150252, 57175181265, 57038635222,
  56901511948, 56763811241, 56625532871, 56486677098, 56347244583, 56207234915, 56066647743, 55925482599, 55783738985, 55641416463,
  55498514473, 55355032426, 55210970259, 55066327315, 54921102904, 54775296304, 54628906758, 54481933475, 54334375631, 54186232465,
  54037503080, 53888186542, 53738281879, 53587788187, 53436704416, 53285029477, 53132762349, 52979901860, 52826447133, 52672397021,
  52517750217, 52362505370, 52206661081, 52050215904, 51893168466, 51735517220, 51577260569, 51418396863, 51258924396, 51098841540,
  50938146476, 50776837326, 50614912151, 50452369151, 50289206365, 50125421460, 49961012354, 49795976821, 49630312431, 49464016919,
  49297087681, 49129522334, 48961318073, 48792472234, 48622981999, 48452844444, 48282056568, 48110615244, 47938517215, 47765759131,
  47592337522, 47418248794, 47243489235, 47068054965, 46891942101, 46715146458, 46537663689, 46359489273, 46180618506, 46001046486,
  45820768106, 45639778032, 45458070694, 45275640263, 45092480700, 44908585578, 44723948143, 44538561287, 44352417508, 44165508874,
  43977826976, 43789362874, 43600107058, 43410049298, 43219178593, 43027483048, 42834949717, 42641564413, 42447311421, 42252173147,
  42056129583, 41859156655, 41661795926, 41464045656, 41265965684, 41067583256, 40868803951, 40669625965, 40470043211, 40270058113,
  40069668812, 39868873427, 39667670059, 39466052400, 39264022901, 39061579601, 38858720519, 38655443652, 38451742456, 38247610301,
  38043054229, 37838081367, 37632671104, 37426816581, 37220534345, 37013817505, 36806668600, 36599109319, 36391103887, 36182645160,
  35973735630, 35764382724, 35554574237, 35344307739, 35133580762, 34922390828, 34710735417, 34498617084, 34286033279, 34072976249,
  33859443338, 33645437134, 33430954948, 33216004701, 33000573010, 32784640889, 32568216276, 32351296288, 32133971617, 31916067961,
  31697665602, 31478761525, 31259352675, 31039435953, 30819008218, 30598066285, 30376606925, 30154620959, 29932110972, 29709073592,
  29485505398, 29261402919, 29036762633, 28811574773, 28585841909, 28359560355, 28132726381, 27905336176, 27677379414, 27448858649,
  27219769914, 26990109148, 26759872239, 26529055008, 26297653206, 26065662513, 25833071610, 25599882965, 25366092035, 25131694196,
  24896684743, 24661058889, 24424899535, 24188275054, 23951004101, 23713096284, 23474531317, 23235303694, 22995423196, 22754868729,
  22513634493, 22271809598, 22029292845, 21786078046, 21542158918, 21297529016, 21052181777, 20806110516, 20559325522, 20311802625,
  20063534694, 19814514405, 19564752304, 19314222702, 19062917799, 18810848294, 18557987238, 18304383815, 18049991155, 17794780991,
  17538744306, 17281871811, 17024153998, 16765601964, 16506184785, 16245892166, 15984713552, 15722638049, 15459676952, 15195796233,
  14930984019, 14665228104, 14398550213, 14130921177, 13862275595, 13592653995, 13322029884, 13050366125, 12777688555, 12503936990,
  12229146829, 11953243650, 11676248627, 11398132939, 11118875732, 10838461065, 10556864630, 10274060914, 9990030981, 9704751156,
  9418196897, 9130344432, 8841161401, 8550643715, 8258735987, 7965406326, 7670621107, 7374344526, 7076538309, 6777162592,
  6476173727, 6173526186, 5869170518, 5563065150, 5255138078, 4945327346, 4633565746, 4319779552, 4003887838, 3685801903,
  3365422860, 3042644758, 2717336026, 2389355101, 2058539113, 1724697454, 1387606171, 1046991454, 702517943, 353758010,
  0]

private def c171_out : List Nat :=
[0, 293406665, 586217222, 878431656, 1170049953, 1461072097, 1751498073, 2041327866, 2330561461, 2619198843,
  2907239997, 3194684908, 3481533561, 3767785941, 4053442034, 4338501824, 4622965297, 4906832437, 5190103230, 5472777662,
  5754855717, 6036337381, 6317222639, 6597511477, 6877203880, 7156299833, 7434799322, 7712702332, 7990008848, 8266718856,
  8542832342, 8818349292, 9093269690, 9367593523, 9641320776, 9914451435, 10186985486, 10458922915, 10730263707, 11001007848,
  11271155324, 11540706121, 11809660226, 12078017624, 12345778301, 12612942243, 12879509437, 13145479868, 13410853523, 13675630388,
  13939810450, 14203393695, 14466380109, 14728769679, 14990562391, 15251758232, 15512357189, 15772359248, 16031764396, 16290572620,
  16548783906, 16806398242, 17063415614, 17319836010, 17575659416, 17830885820, 18085515209, 18339547570, 18592982890, 18845821157,
  19098062359, 19349706482, 19600753515, 19851203445, 20101056259, 20350311946, 20598970493, 20847031888, 21094496119, 21341363174,
  21587633041, 21833305709, 22078381165, 22322859398, 22566740396, 22810024148, 23052710642, 23294799867, 23536291812, 23777186465,
  24017483815, 24257183850, 24496286560, 24734791934, 24972699961, 25210010629, 25446723929, 25682839849, 25918358379, 26153279508,
  26387603225, 26621329521, 26854458384, 27086989805, 27318923773, 27550260278, 27780999310, 28011140858, 28240684913, 28469631465,
  28697980504, 28925732020, 29152886003, 29379442443, 29605401331, 29830762657, 30055526412, 30279692586, 30503261169, 30726232152,
  30948605525, 31170381279, 31391559405, 31612139893, 31832122734, 32051507919, 32270295438, 32488485282, 32706077441, 32923071907,
  33139468670, 33355267721, 33570469050, 33785072648, 33999078506, 34212486614, 34425296963, 34637509543, 34849124345, 35060141360,
  35270560578, 35480381989, 35689605584, 35898231354, 36106259288, 36313689377, 36520521611, 36726755981, 36932392476, 37137431087,
  37341871804, 37545714617, 37748959516, 37951606491, 38153655532, 38355106629, 38555959772, 38756214951, 38955872156, 39154931377,
  39353392603, 39551255825, 39748521032, 39945188215, 40141257363, 40336728466, 40531601514, 40725876496, 40919553403, 41112632224,
  41305112950, 41496995570, 41688280074, 41878966453, 42069054696, 42258544793, 42447436735, 42635730511, 42823426112, 43010523528,
  43197022749, 43382923766, 43568226569, 43752931148, 43937037494, 44120545598, 44303455450, 44485767041, 44667480362, 44848595404,
  45029112158, 45209030615, 45388350767, 45567072604, 45745196119, 45922721302, 46099648146, 46275976642, 46451706782, 46626838559,
  46801371964, 46975306990, 47148643629, 47321381874, 47493521718, 47665063154, 47836006174, 48006350772, 48176096941, 48345244675,
  48513793968, 48681744813, 48849097204, 49015851136, 49182006603, 49347563599, 49512522119, 49676882158, 49840643711, 50003806774,
  50166371341, 50328337409, 50489704973, 50650474029, 50810644573, 50970216602, 51129190112, 51287565100, 51445341563, 51602519498,
  51759098902, 51915079773, 52070462108, 52225245905, 52379431162, 52533017878, 52686006051, 52838395679, 52990186761, 53141379297,
  53291973285, 53441968724, 53591365614, 53740163955, 53888363746, 54035964987, 54182967679, 54329371821, 54475177414, 54620384459,
  54764992956, 54909002906, 55052414310, 55195227168, 55337441482, 55479057253, 55620074483, 55760493173, 55900313324, 56039534938,
  56178158017, 56316182562, 56453608575, 56590436058, 56726665012, 56862295440, 56997327343, 57131760723, 57265595582, 57398831921,
  57531469743, 57663509049, 57794949840, 57925792118, 58056035885, 58185681141, 58314727888, 58443176127, 58571025859, 58698277084,
  58824929803, 58950984016, 59076439723, 59201296924, 59325555618, 59449215804, 59572277481, 59694740647, 59816605300, 59937871438,
  60058539059, 60178608158, 60298078732, 60416950777, 60535224288, 60652899259, 60769975684, 60886453556, 61002332867, 61117613609,
  61232295773, 61346379349, 61459864326, 61572750693, 61685038437, 61796727546, 61907818007, 62018309807, 62128202932, 62237497368,
  62346193100, 62454290114, 62561788395, 62668687928, 62774988698, 62880690689, 62985793887, 63090298276, 63194203841, 63297510567,
  63400218439, 63502327442, 63603837562, 63704748784, 63805061094, 63904774478, 64003888922, 64102404413, 64200320938, 64297638485,
  64394357041, 64490476595, 64585997136, 64680918652, 64775241134, 64868964572, 64962088956, 65054614278, 65146540530, 65237867704,
  65328595793, 65418724791, 65508254693, 65597185493, 65685517187, 65773249772, 65860383244, 65946917602, 66032852843, 66118188967,
  66202925974, 66287063864, 66370602639, 66453542300, 66535882851, 66617624295, 66698766636, 66779309879, 66859254031, 66938599097,
  67017345085, 67095492003, 67173039860, 67249988665, 67326338428, 67402089161, 67477240875, 67551793583, 67625747298, 67699102034,
  67771857805, 67844014627, 67915572515, 67986531486, 68056891558, 68126652749, 68195815077, 68264378561, 68332343222, 68399709080,
  68466476155, 68532644470, 68598214047, 68663184908, 68727557077, 68791330577, 68854505434, 68917081672, 68979059316, 69040438392,
  69101218926, 69161400946, 69220984478, 69279969549, 69338356187, 69396144421, 69453334278, 69509925787, 69565918977, 69621313876,
  69676110514, 69730308920, 69783909122, 69836911150, 69889315033, 69941120801, 69992328482, 70042938105, 70092949699, 70142363292,
  70191178913, 70239396589, 70287016348, 70334038218, 70380462225, 70426288395, 70471516755, 70516147329, 70560180142, 70603615218,
  70646452580, 70688692250, 70730334249, 70771378598, 70811825317, 70851674424, 70890925936, 70929579869, 70967636238, 71005095057,
  71041956337, 71078220090, 71113886324, 71148955047, 71183426265, 71217299981, 71250576198, 71283254916, 71315336133, 71346819845,
  71377706045, 71407994725, 71437685874, 71466779478, 71495275521, 71523173983, 71550474842, 71577178073, 71603283648, 71628791536,
  71653701701, 71678014105, 71701728705, 71724845455, 71747364305, 71769285200, 71790608081, 71811332884, 71831459541, 71850987978,
  71869918116, 71888249870, 71905983150, 71923117860, 71939653896, 71955591147, 71970929497, 71985668821, 71999808985, 72013349847,
  72026291256, 72038633069, 72050375152, 72061517381, 72072059642, 72082001831, 72091343855, 72100085626, 72108227066, 72115768104,
  72122708676, 72129048726, 72134788206, 72139927073, 72144465291, 72148402833, 72151739677, 72154475808, 72156611217, 72158145901,
  72159079863, 72159413112, 72159145663, 72158277537, 72156808758, 72154739358, 72152069374, 72148798847, 72144927826, 72140456362,
  72135384511, 72129712334, 72123439897, 72116567269, 72109094523, 72101021736, 72092348989, 72083076367, 72073203958, 72062731854,
  72051660149, 72039988942, 72027718333, 72014848426, 72001379329, 71987311151, 71972644003, 71957377999, 71941513259, 71925049901,
  71907988045, 71890327814, 71872069332, 71853212725, 71833758120, 71813705646, 71793055433, 71771807611, 71749962313, 71727519671,
  71704479819, 71680842890, 71656609020, 71631778343, 71606350993, 71580327106, 71553706816, 71526490258, 71498677566, 71470268874,
  71441264315, 71411664021, 71381468123, 71350676752, 71319290037, 71287308106, 71254731086, 71221559101, 71187792274, 71153430726,
  71118474577, 71082923943, 71046778943, 71010039697, 70972706323, 70934778935, 70896257645, 70857142561, 70817433786, 70777131422,
  70736235564, 70694746308, 70652663745, 70609987961, 70566719037, 70522857049, 70478402069, 70433354163, 70387713391, 70341479810,
  70294653468, 70247234409, 70199222671, 70150618285, 70101421276, 70051631663, 70001249457, 69950274665, 69898707286, 69846547313,
  69793794729, 69740449510, 69686511623, 69631981029, 69576857678, 69521141511, 69464832461, 69407930451, 69350435394, 69292347193,
  69233665742, 69174390923, 69114522608, 69054060659, 68993004925, 68931355244, 68869111440, 68806273326, 68742840702, 68678813354,
  68614191056, 68548973565, 68483160626, 68416751968, 68349747304, 68282146332, 68213948733, 68145154172, 68075762295, 68005772730,
  67935185086, 67863998954, 67792213904, 67719829485, 67646845225, 67573260629, 67499075179, 67424288333, 67348899522, 67272908152,
  67196313601, 67119115218, 67041312322, 66962904200, 66883890107, 66804269262, 66724040848, 66643204008, 66561757844, 66479701416,
  66397033735, 66313753763, 66229860410, 66145352527, 66060228902, 65974488256, 65888129234, 65801150398, 65713550216, 65625327047,
  65536479122, 65447007837, 65356914569, 65266200677, 65174867863, 65082917977, 64990352307, 64897172123, 64803378651, 64708973125,
  64613956760, 64518330754, 64422096286, 64325254491, 64227806513, 64129753477, 64031096489, 63931836639, 63831974970, 63731512482,
  63630450209, 63528789221, 63426530462, 63323674829, 63220223311, 63116176852, 63011536404, 62906303041, 62800477621, 62694060956,
  62587053867, 62479457214, 62371271781, 62262498332, 62153137613, 62043190351, 61932657254, 61821539041, 61709836411, 61597550015,
  61484680483, 61371228458, 61257194563, 61142579463, 61027383742, 60911607869, 60795252356, 60678317696, 60560804910, 60442713992,
  60324045407, 60204799599, 60084976992, 59964577988, 59843602971, 59722052301, 59599926319, 59477225310, 59353949573, 59230099384,
  59105674998, 58980676649, 58855104548, 58728958848, 58602239716, 58474947297, 58347081713, 58218643064, 58089631387, 57960046735,
  57829889137, 57699158599, 57567855102, 57435978602, 57303529032, 57170506300, 57036910248, 56902740732, 56767997584, 56632680610,
  56496789588, 56360324271, 56223284898, 56085672105, 55947485465, 55808724610, 55669389055, 55529478285, 55388991846, 55247929164,
  55106289632, 54964073171, 54821279108, 54677906738, 54533955325, 54389424099, 54244312255, 54098618954, 53952343423, 53805484752,
  53658041994, 53510014165, 53361400348, 53212199481, 53062410464, 52912032265, 52761063701, 52609503882, 52457351651, 52304605692,
  52151264643, 51997327096, 51842791597, 51687656763, 51531921041, 51375582824, 51218640455, 51061092222, 50902936489, 50744171430,
  50584795162, 50424805740, 50264201359, 50102980052, 49941139482, 49778677563, 49615592066, 49451880558, 49287540771, 49122570099,
  48956966157, 48790726140, 48623847382, 48456327065, 48288162266, 48119349984, 47949887095, 47779770344, 47608996383, 47437561747,
  47265462846, 47092695973, 46919257253, 46745142811, 46570348469, 46394869887, 46218702555, 46041841779, 45864282669, 45686020131,
  45507048845, 45327363255, 45146957550, 44965825708, 44783961323, 44601357664, 44418007645, 44233903790, 44049038196, 43863402485,
  43676987751, 43489784519, 43301782602, 43112971044, 42923338000, 42732870581, 42541554662, 42349374600, 42156312882, 41962349598,
  41767460791, 41572185915, 41376523238, 41180471020, 40984089100, 40787404723, 40590323469, 40392843535, 40194958832, 39996671786,
  39797980537, 39598883204, 39399377888, 39199458280, 38999126832, 38798381584, 38597220553, 38395641738, 38193638594, 37991204490,
  37788346470, 37585071660, 37381359448, 37177202976, 36972618792, 36767600003, 36562149149, 36356287920, 36149980540, 35943219865,
  35736008387, 35528353533, 35320243098, 35111674652, 34902645726, 34693153844, 34483196485, 34272776203, 34061890450, 33850531472,
  33638696613, 33426388461, 33213604327, 33000352132, 32786618493, 32572384424, 32357657863, 32142435927, 31926809308, 31710603703,
  31493899396, 31276693371, 31058982572, 30840763902, 30622034219, 30402790338, 30183029030, 29962741116, 29741929180, 29520589851,
  29298719709, 29076315282, 28853373047, 28629883239, 28405848426, 28181264923, 27956129001, 27730436848, 27504178137, 27277355424,
  27049964741, 26822002027, 26593463170, 26364343990, 26134640240, 25904347599, 25673454747, 25441964153, 25209871274, 24977171487,
  24743860086, 24509932284, 24275470982, 24040544553, 23804971652, 23568761887, 23331894972, 23094365401, 22856182955, 22617326540,
  22377790356, 22137663513, 21896844812, 21655328065, 21413106989, 21170175139, 20926525952, 20682152742, 20437065800, 20191240954,
  19944671075, 19697348838, 19449284789, 19200453239, 18950846388, 18700474934, 18449311930, 18197406559, 17944711950, 17691199838,
  17436861205, 17181686762, 16925667001, 16668813019, 16411093891, 16152499323, 15893018761, 15632641309, 15371378264, 15109195596,
  14846081433, 14582023570, 14317043731, 14051112747, 13784165217, 13516241669, 13247315610, 12977349903, 12706370385, 12434316871,
  12161224761, 11887019633, 11611722661, 11335305025, 11057745870, 10779029255, 10499130872, 10218025208, 9935693327, 9652111554,
  9367255346, 9081100933, 8793615954, 8504796320, 8214586643, 7922955033, 7629867866, 7335289336, 7039181171, 6741503506,
  6442212693, 6141263204, 5838605587, 5534198270, 5227969250, 4919856569, 4609793021, 4297704878, 3983511216, 3667123332,
  3348442341, 3027362291, 2703751611, 2377468738, 2048350802, 1716207195, 1380813963, 1041897298, 699121839, 352059958,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 980 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 850 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118267974 119184780 1000000 tailC_130_1024 850 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 785798594630 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    785798594630 * 916806 ^ 300 ≤ 4 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 980, (runPrimalTours 980 130 1024 300 (gsInitList180 980)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 980) (b := 130) (epsP := 1024) (s_sub_b := 850) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118267974) (bp := 119184780) (p := 916806) (q := 1000000)
    (D := 1000000000) (A := 785798594630) (B := 4) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 980 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 811) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 980 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 810) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 980 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 810) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 980 170 44000 20 c169_out = c170_out := by
  have ha0 : runPrimalTours 980 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 980 170 44000 20 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 980 170 44000 t c169_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 980 170 44000 14 6 c169_out).trans
        ((congrArg (runPrimalTours 980 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 980 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 809) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 980 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 980 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 291906698 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 980 W14_D_FIN W14_EPS_172 (runCone 980 w14OuterCone c171_out) = 291906698 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 291906698 D24 (59998973 * 59998973) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 980 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 980 980 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 980 980 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 980, (gsSchedUQ24_180 980 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 980 w14OuterStages = (runPrimalTours 980 171 W14_EPS_172 6 (runPrimalTours 980 170 W14_EPS_172 20 (runPrimalTours 980 169 W14_EPS_172 1 (runPrimalTours 980 130 W14_EPS_PRE 300 (gsInitList180 980))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 980 w14OuterStages = (runPrimalTours 980 171 44000 6 (runPrimalTours 980 170 44000 20 (runPrimalTours 980 169 44000 1 (runPrimalTours 980 130 1024 300 (gsInitList180 980))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 980, (runPrimalTours 980 169 44000 1 (runPrimalTours 980 130 1024 300 (gsInitList180 980))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 980, (runPrimalTours 980 170 44000 20 (runPrimalTours 980 169 44000 1 (runPrimalTours 980 130 1024 300 (gsInitList180 980)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 980 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 980) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 980) (le_refl 980)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 980) (le_refl 980)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 291906698 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 980 W14_D_FIN W14_EPS_172
            (runCone 980 w14OuterCone (gsSchedUQ24_180 980 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 980 W14_D_FIN W14_EPS_172 (runCone 980 w14OuterCone c171_out) := hmono_n
      _ = 291906698 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((291906698 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((59998973 * 59998973 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
