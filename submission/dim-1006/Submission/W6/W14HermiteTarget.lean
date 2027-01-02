import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1006` Hermite Multiplier (`gamma = 76139264 / 10000 = 7613.926400`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x20 -> 171x4` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `299900116` (`gamma_exact = 7613.817298 <= 7613.926400`).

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
def W14_GAMMA_NUM : Nat := 76139264
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 20 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 2538517440, 5071983104, 7600396992, 10123759104, 12642069440, 15155328000, 17663534784, 20166689792, 22664793024,
  25157844480, 27645844160, 30128792064, 32606688192, 35079532544, 37547325120, 40010065920, 42467754944, 44920392192, 47367977664,
  49810511360, 52247993280, 54680423424, 57107801792, 59530128384, 61947403200, 64359626240, 66766797504, 69168916992, 71565984704,
  73958000640, 76344964800, 78726877184, 81103737792, 83475546624, 85842303680, 88204008960, 90560662464, 92912264192, 95258814144,
  97600312320, 99936758720, 102268153344, 104594496192, 106915787264, 109232026560, 111543214080, 113849349824, 116150433792, 118446465984,
  120737446400, 123023375040, 125304251904, 127580076992, 129850850304, 132116571840, 134377241600, 136632859584, 138883425792, 141128940224,
  143369402880, 145604813760, 147835172864, 150060480192, 152280735744, 154495939520, 156706091520, 158911191744, 161111240192, 163306236864,
  165496181760, 167681074880, 169860916224, 172035705792, 174205443584, 176370129600, 178529763840, 180684346304, 182833876992, 184978355904,
  187117783040, 189252158400, 191381481984, 193505753792, 195624973824, 197739142080, 199848258560, 201952323264, 204051336192, 206145297344,
  208234206720, 210318064320, 212396870144, 214470624192, 216539326464, 218602976960, 220661575680, 222715122624, 224763617792, 226807061184,
  228845452800, 230878792640, 232907080704, 234930316992, 236948501504, 238961634240, 240969715200, 242972744384, 244970721792, 246963647424,
  248951521280, 250934343360, 252912113664, 254884832192, 256852498944, 258815113920, 260772677120, 262725188544, 264672648192, 266615056064,
  268552412160, 270484716480, 272411969024, 274334169792, 276251318784, 278163416000, 280070461440, 281972455104, 283869396992, 285761287104,
  287648125440, 289529912000, 291406646784, 293278329792, 295144961024, 297006540480, 298863068160, 300714544064, 302560968192, 304402340544,
  306238661120, 308069929920, 309896146944, 311717312192, 313533425664, 315344487360, 317150497280, 318951455424, 320747361792, 322538216384,
  324324019200, 326104770240, 327880469504, 329651116992, 331416712704, 333177256640, 334932748800, 336683189184, 338428577792, 340168914624,
  341904199680, 343634432960, 345359614464, 347079744192, 348794822144, 350504848320, 352209822720, 353909745344, 355604616192, 357294435264,
  358979202560, 360658918080, 362333581824, 364003193792, 365667753984, 367327262400, 368981719040, 370631123904, 372275476992, 373914778304,
  375549027840, 377178225600, 378802371584, 380421465792, 382035508224, 383644498880, 385248437760, 386847324864, 388441160192, 390029943744,
  391613675520, 393192355520, 394765983744, 396334560192, 397898084864, 399456557760, 401009978880, 402558348224, 404101665792, 405639931584,
  407173145600, 408701307840, 410224418304, 411742476992, 413255483904, 414763439040, 416266342400, 417764193984, 419256993792, 420744741824,
  422227438080, 423705082560, 425177675264, 426645216192, 428107705344, 429565142720, 431017528320, 432464862144, 433907144192, 435344374464,
  436776552960, 438203679680, 439625754624, 441042777792, 442454749184, 443861668800, 445263536640, 446660352704, 448052116992, 449438829504,
  450820490240, 452197099200, 453568656384, 454935161792, 456296615424, 457653017280, 459004367360, 460350665664, 461691912192, 463028106944,
  464359249920, 465685341120, 467006380544, 468322368192, 469633304064, 470939188160, 472240020480, 473535801024, 474826529792, 476112206784,
  477392832000, 478668405440, 479938927104, 481204396992, 482464815104, 483720181440, 484970496000, 486215758784, 487455969792, 488691129024,
  489921236480, 491146292160, 492366296064, 493581248192, 494791148544, 495995997120, 497195793920, 498390538944, 499580232192, 500764873664,
  501944463360, 503119001280, 504288487424, 505452921792, 506612304384, 507766635200, 508915914240, 510060141504, 511199316992, 512333440704,
  513462512640, 514586532800, 515705501184, 516819417792, 517928282624, 519032095680, 520130856960, 521224566464, 522313224192, 523396830144,
  524475384320, 525548886720, 526617337344, 527680736192, 528739083264, 529792378560, 530840622080, 531883813824, 532921953792, 533955041984,
  534983078400, 536006063040, 537023995904, 538036876992, 539044706304, 540047483840, 541045209600, 542037883584, 543025505792, 544008076224,
  544985594880, 545958061760, 546925476864, 547887840192, 548845151744, 549797411520, 550744619520, 551686775744, 552623880192, 553555932864,
  554482933760, 555404882880, 556321780224, 557233625792, 558140419584, 559042161600, 559938851840, 560830490304, 561717076992, 562598611904,
  563475095040, 564346526400, 565212905984, 566074233792, 566930509824, 567781734080, 568627906560, 569469027264, 570305096192, 571136113344,
  571962078720, 572782992320, 573598854144, 574409664192, 575215422464, 576016128960, 576811783680, 577602386624, 578387937792, 579168437184,
  579943884800, 580714280640, 581479624704, 582239916992, 582995157504, 583745346240, 584490483200, 585230568384, 585965601792, 586695583424,
  587420513280, 588140391360, 588855217664, 589564992192, 590269714944, 590969385920, 591664005120, 592353572544, 593038088192, 593717552064,
  594391964160, 595061324480, 595725633024, 596384889792, 597039094784, 597688248000, 598332349440, 598971399104, 599605396992, 600234343104,
  600858237440, 601477080000, 602090870784, 602699609792, 603303297024, 603901932480, 604495516160, 605084048064, 605667528192, 606245956544,
  606819333120, 607387657920, 607950930944, 608509152192, 609062321664, 609610439360, 610153505280, 610691519424, 611224481792, 611752392384,
  612275251200, 612793058240, 613305813504, 613813516992, 614316168704, 614813768640, 615306316800, 615793813184, 616276257792, 616753650624,
  617225991680, 617693280960, 618155518464, 618612704192, 619064838144, 619511920320, 619953950720, 620390929344, 620822856192, 621249731264,
  621671554560, 622088326080, 622500045824, 622906713792, 623308329984, 623704894400, 624096407040, 624482867904, 624864276992, 625240634304,
  625611939840, 625978193600, 626339395584, 626695545792, 627046644224, 627392690880, 627733685760, 628069628864, 628400520192, 628726359744,
  629047147520, 629362883520, 629673567744, 629979200192, 630279780864, 630575309760, 630865786880, 631151212224, 631431585792, 631706907584,
  631977177600, 632242395840, 632502562304, 632757676992, 633007739904, 633252751040, 633492710400, 633727617984, 633957473792, 634182277824,
  634402030080, 634616730560, 634826379264, 635030976192, 635230521344, 635425014720, 635614456320, 635798846144, 635978184192, 636152470464,
  636321704960, 636485887680, 636645018624, 636799097792, 636948125184, 637092100800, 637231024640, 637364896704, 637493716992, 637617485504,
  637736202240, 637849867200, 637958480384, 638062041792, 638160551424, 638254009280, 638342415360, 638425769664, 638504072192, 638577322944,
  638645521920, 638708669120, 638766764544, 638819808192, 638867800064, 638910740160, 638948628480, 638981465024, 639009249792, 639031982784,
  639049664000, 639062293440, 639069871104, 639072396992, 639069871104, 639062293440, 639049664000, 639031982784, 639009249792, 638981465024,
  638948628480, 638910740160, 638867800064, 638819808192, 638766764544, 638708669120, 638645521920, 638577322944, 638504072192, 638425769664,
  638342415360, 638254009280, 638160551424, 638062041792, 637958480384, 637849867200, 637736202240, 637617485504, 637493716992, 637364896704,
  637231024640, 637092100800, 636948125184, 636799097792, 636645018624, 636485887680, 636321704960, 636152470464, 635978184192, 635798846144,
  635614456320, 635425014720, 635230521344, 635030976192, 634826379264, 634616730560, 634402030080, 634182277824, 633957473792, 633727617984,
  633492710400, 633252751040, 633007739904, 632757676992, 632502562304, 632242395840, 631977177600, 631706907584, 631431585792, 631151212224,
  630865786880, 630575309760, 630279780864, 629979200192, 629673567744, 629362883520, 629047147520, 628726359744, 628400520192, 628069628864,
  627733685760, 627392690880, 627046644224, 626695545792, 626339395584, 625978193600, 625611939840, 625240634304, 624864276992, 624482867904,
  624096407040, 623704894400, 623308329984, 622906713792, 622500045824, 622088326080, 621671554560, 621249731264, 620822856192, 620390929344,
  619953950720, 619511920320, 619064838144, 618612704192, 618155518464, 617693280960, 617225991680, 616753650624, 616276257792, 615793813184,
  615306316800, 614813768640, 614316168704, 613813516992, 613305813504, 612793058240, 612275251200, 611752392384, 611224481792, 610691519424,
  610153505280, 609610439360, 609062321664, 608509152192, 607950930944, 607387657920, 606819333120, 606245956544, 605667528192, 605084048064,
  604495516160, 603901932480, 603303297024, 602699609792, 602090870784, 601477080000, 600858237440, 600234343104, 599605396992, 598971399104,
  598332349440, 597688248000, 597039094784, 596384889792, 595725633024, 595061324480, 594391964160, 593717552064, 593038088192, 592353572544,
  591664005120, 590969385920, 590269714944, 589564992192, 588855217664, 588140391360, 587420513280, 586695583424, 585965601792, 585230568384,
  584490483200, 583745346240, 582995157504, 582239916992, 581479624704, 580714280640, 579943884800, 579168437184, 578387937792, 577602386624,
  576811783680, 576016128960, 575215422464, 574409664192, 573598854144, 572782992320, 571962078720, 571136113344, 570305096192, 569469027264,
  568627906560, 567781734080, 566930509824, 566074233792, 565212905984, 564346526400, 563475095040, 562598611904, 561717076992, 560830490304,
  559938851840, 559042161600, 558140419584, 557233625792, 556321780224, 555404882880, 554482933760, 553555932864, 552623880192, 551686775744,
  550744619520, 549797411520, 548845151744, 547887840192, 546925476864, 545958061760, 544985594880, 544008076224, 543025505792, 542037883584,
  541045209600, 540047483840, 539044706304, 538036876992, 537023995904, 536006063040, 534983078400, 533955041984, 532921953792, 531883813824,
  530840622080, 529792378560, 528739083264, 527680736192, 526617337344, 525548886720, 524475384320, 523396830144, 522313224192, 521224566464,
  520130856960, 519032095680, 517928282624, 516819417792, 515705501184, 514586532800, 513462512640, 512333440704, 511199316992, 510060141504,
  508915914240, 507766635200, 506612304384, 505452921792, 504288487424, 503119001280, 501944463360, 500764873664, 499580232192, 498390538944,
  497195793920, 495995997120, 494791148544, 493581248192, 492366296064, 491146292160, 489921236480, 488691129024, 487455969792, 486215758784,
  484970496000, 483720181440, 482464815104, 481204396992, 479938927104, 478668405440, 477392832000, 476112206784, 474826529792, 473535801024,
  472240020480, 470939188160, 469633304064, 468322368192, 467006380544, 465685341120, 464359249920, 463028106944, 461691912192, 460350665664,
  459004367360, 457653017280, 456296615424, 454935161792, 453568656384, 452197099200, 450820490240, 449438829504, 448052116992, 446660352704,
  445263536640, 443861668800, 442454749184, 441042777792, 439625754624, 438203679680, 436776552960, 435344374464, 433907144192, 432464862144,
  431017528320, 429565142720, 428107705344, 426645216192, 425177675264, 423705082560, 422227438080, 420744741824, 419256993792, 417764193984,
  416266342400, 414763439040, 413255483904, 411742476992, 410224418304, 408701307840, 407173145600, 405639931584, 404101665792, 402558348224,
  401009978880, 399456557760, 397898084864, 396334560192, 394765983744, 393192355520, 391613675520, 390029943744, 388441160192, 386847324864,
  385248437760, 383644498880, 382035508224, 380421465792, 378802371584, 377178225600, 375549027840, 373914778304, 372275476992, 370631123904,
  368981719040, 367327262400, 365667753984, 364003193792, 362333581824, 360658918080, 358979202560, 357294435264, 355604616192, 353909745344,
  352209822720, 350504848320, 348794822144, 347079744192, 345359614464, 343634432960, 341904199680, 340168914624, 338428577792, 336683189184,
  334932748800, 333177256640, 331416712704, 329651116992, 327880469504, 326104770240, 324324019200, 322538216384, 320747361792, 318951455424,
  317150497280, 315344487360, 313533425664, 311717312192, 309896146944, 308069929920, 306238661120, 304402340544, 302560968192, 300714544064,
  298863068160, 297006540480, 295144961024, 293278329792, 291406646784, 289529912000, 287648125440, 285761287104, 283869396992, 281972455104,
  280070461440, 278163416000, 276251318784, 274334169792, 272411969024, 270484716480, 268552412160, 266615056064, 264672648192, 262725188544,
  260772677120, 258815113920, 256852498944, 254884832192, 252912113664, 250934343360, 248951521280, 246963647424, 244970721792, 242972744384,
  240969715200, 238961634240, 236948501504, 234930316992, 232907080704, 230878792640, 228845452800, 226807061184, 224763617792, 222715122624,
  220661575680, 218602976960, 216539326464, 214470624192, 212396870144, 210318064320, 208234206720, 206145297344, 204051336192, 201952323264,
  199848258560, 197739142080, 195624973824, 193505753792, 191381481984, 189252158400, 187117783040, 184978355904, 182833876992, 180684346304,
  178529763840, 176370129600, 174205443584, 172035705792, 169860916224, 167681074880, 165496181760, 163306236864, 161111240192, 158911191744,
  156706091520, 154495939520, 152280735744, 150060480192, 147835172864, 145604813760, 143369402880, 141128940224, 138883425792, 136632859584,
  134377241600, 132116571840, 129850850304, 127580076992, 125304251904, 123023375040, 120737446400, 118446465984, 116150433792, 113849349824,
  111543214080, 109232026560, 106915787264, 104594496192, 102268153344, 99936758720, 97600312320, 95258814144, 92912264192, 90560662464,
  88204008960, 85842303680, 83475546624, 81103737792, 78726877184, 76344964800, 73958000640, 71565984704, 69168916992, 66766797504,
  64359626240, 61947403200, 59530128384, 57107801792, 54680423424, 52247993280, 49810511360, 47367977664, 44920392192, 42467754944,
  40010065920, 37547325120, 35079532544, 32606688192, 30128792064, 27645844160, 25157844480, 22664793024, 20166689792, 17663534784,
  15155328000, 12642069440, 10123759104, 7600396992, 5071983104, 2538517440, 0]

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
[0, 362118457, 723517409, 1084196856, 1444156798, 1803397235, 2161918167, 2519719594, 2876801516, 3233163933,
  3588806844, 3943730250, 4297934151, 4651418547, 5004183438, 5356228824, 5707554705, 6058161081, 6408047952, 6757215318,
  7105663179, 7453391535, 7800400386, 8146689732, 8492259573, 8837109909, 9181240740, 9524652066, 9867343887, 10209316204,
  10550569016, 10891102323, 11230916125, 11570010422, 11908385214, 12246040501, 12582976283, 12919192560, 13254689332, 13589466599,
  13923524361, 14256862619, 14589481372, 14921380620, 15252560363, 15583020601, 15912761334, 16241782562, 16570084285, 16897666503,
  17224529216, 17550672424, 17876096127, 18200800325, 18524785019, 18848050208, 19170595892, 19492422071, 19813528745, 20133915914,
  20453583578, 20772531736, 21090760389, 21408269537, 21725059180, 22041129318, 22356479951, 22671111079, 22985022702, 23298214820,
  23610687432, 23922440539, 24233474141, 24543788238, 24853382830, 25162257916, 25470413497, 25777849573, 26084566143, 26390563208,
  26695840768, 27000398822, 27304237371, 27607356415, 27909755953, 28211435986, 28512396513, 28812637535, 29112159051, 29410961062,
  29709043567, 30006406567, 30303050061, 30598974050, 30894178533, 31188663511, 31482428983, 31775474950, 32067801411, 32359408367,
  32650295817, 32940463762, 33229912202, 33518641136, 33806650565, 34093940488, 34380510906, 34666361818, 34951493225, 35235905127,
  35519597523, 35802570414, 36084823800, 36366357680, 36647172055, 36927266925, 37206642290, 37485298150, 37763234505, 38040451355,
  38316948700, 38592726540, 38867784875, 39142123705, 39415743030, 39688642850, 39960823165, 40232283976, 40503025282, 40773047083,
  41042349380, 41310932172, 41578795460, 41845939243, 42112363522, 42378068297, 42643053567, 42907319333, 43170865595, 43433692352,
  43695799605, 43957187354, 44217855599, 44477804340, 44737033577, 44995543310, 45253333538, 45510404262, 45766755482, 46022387198,
  46277299410, 46531492118, 46784965322, 47037719022, 47289753218, 47541067910, 47791663098, 48041538781, 48290694960, 48539131635,
  48786848806, 49033846472, 49280124634, 49525683292, 49770522445, 50014642094, 50258042238, 50500722877, 50742684012, 50983925642,
  51224447767, 51464250387, 51703333502, 51941697112, 52179341217, 52416265816, 52652470910, 52887956498, 53122722581, 53356769158,
  53590096229, 53822703795, 54054591855, 54285760409, 54516209456, 54745938997, 54974949032, 55203239560, 55430810582, 55657662097,
  55883794105, 56109206607, 56333899602, 56557873090, 56781127071, 57003661545, 57225476511, 57446571970, 57666947922, 57886604366,
  58105541303, 58323758733, 58541256655, 58758035070, 58974093977, 59189433377, 59404053269, 59617953654, 59831134531, 60043595901,
  60255337763, 60466360118, 60676662965, 60886246305, 61095110138, 61303254464, 61510679283, 61717384595, 61923370400, 62128636699,
  62333183491, 62537010777, 62740118556, 62942506829, 63144175597, 63345124859, 63545354616, 63744864867, 63943655613, 64141726855,
  64339078592, 64535710825, 64731623554, 64926816779, 65121290501, 65315044719, 65508079434, 65700394647, 65891990357, 66082866565,
  66273023271, 66462460475, 66651178178, 66839176380, 67026455081, 67213014281, 67398853981, 67583974180, 67768374879, 67952056078,
  68135017778, 68317259978, 68498782679, 68679585880, 68859669582, 69039033785, 69217678489, 69395603694, 69572809400, 69749295606,
  69925062313, 70100109521, 70274437230, 70448045440, 70620934150, 70793103361, 70964553072, 71135283283, 71305293994, 71474585204,
  71643156913, 71811009121, 71978141828, 72144555033, 72310248736, 72475222937, 72639477635, 72803012830, 72965828521, 73127924708,
  73289301391, 73449958569, 73609896241, 73769114407, 73927613067, 74085392219, 74242451864, 74398792001, 74554412629, 74709313748,
  74863495357, 75016957455, 75169700043, 75321723119, 75473026683, 75623610734, 75773475272, 75922620297, 76071045808, 76218751804,
  76365738285, 76512005250, 76657552699, 76802380632, 76946489048, 77089877947, 77232547329, 77374497193, 77515727539, 77656238367,
  77796029676, 77935101467, 78073453739, 78211086492, 78347999726, 78484193441, 78619667638, 78754422316, 78888457476, 79021773117,
  79154369240, 79286245845, 79417402933, 79547840504, 79677558559, 79806557098, 79934836121, 80062395630, 80189235625, 80315356107,
  80440757076, 80565438534, 80689400481, 80812642918, 80935165847, 81056969268, 81178053183, 81298417592, 81418062497, 81536987900,
  81655193801, 81772680202, 81889447105, 82005494510, 82120822420, 82235430836, 82349319759, 82462489191, 82574939133, 82686669587,
  82797680554, 82907972036, 83017544035, 83126396552, 83234529588, 83341943145, 83448637225, 83554611828, 83659866956, 83764402610,
  83868218792, 83971315502, 84073692741, 84175350510, 84276288810, 84376507641, 84476007004, 84574786899, 84672847325, 84770188283,
  84866809772, 84962711792, 85057894343, 85152357423, 85246101032, 85339125169, 85431429832, 85523015020, 85613880731, 85704026963,
  85793453715, 85882160985, 85970148770, 86057417068, 86143965877, 86229795194, 86314905017, 86399295342, 86482966167, 86565917489,
  86648149305, 86729661612, 86810454406, 86890527685, 86969881445, 87048515683, 87126430396, 87203625580, 87280101232, 87355857349,
  87430893928, 87505210965, 87578808457, 87651686401, 87723844794, 87795283633, 87866002915, 87936002638, 88005282798, 88073843393,
  88141684421, 88208805880, 88275207767, 88340890080, 88405852818, 88470095979, 88533619561, 88596423564, 88658507986, 88719872826,
  88780518084, 88840443760, 88899649853, 88958136364, 89015903293, 89072950641, 89129278409, 89184886597, 89239775208, 89293944243,
  89347393703, 89400123592, 89452133911, 89503424664, 89553995854, 89603847484, 89652979558, 89701392079, 89749085052, 89796058482,
  89842312373, 89887846730, 89932661559, 89976756865, 90020132654, 90062788932, 90104725705, 90145942979, 90186440762, 90226219060,
  90265277881, 90303617231, 90341237118, 90378137550, 90414318534, 90449780079, 90484522192, 90518544881, 90551848154, 90584432020,
  90616296486, 90647441560, 90677867251, 90707573566, 90736560514, 90764828102, 90792376337, 90819205227, 90845314780, 90870705002,
  90895375899, 90919327478, 90942559745, 90965072705, 90986866363, 91007940723, 91028295789, 91047931565, 91066848052, 91085045253,
  91102523168, 91119281797, 91135321139, 91150641192, 91165241953, 91179123417, 91192285579, 91204728431, 91216451965, 91227456171,
  91237741036, 91247306547, 91256152689, 91264279445, 91271686798, 91278374729, 91284343219, 91289592248, 91294121794, 91297931836,
  91301022353, 91303393322, 91305044720, 91305976526, 91306188717, 91305681270, 91304454163, 91302507374, 91299840882, 91296454666,
  91292348705, 91287522979, 91281977469, 91275712156, 91268727022, 91261022051, 91252597226, 91243452532, 91233587956, 91223003484,
  91211699104, 91199674806, 91186930580, 91173466418, 91159282313, 91144378259, 91128754252, 91112410289, 91095346368, 91077562489,
  91059058653, 91039834862, 91019891121, 90999227435, 90977843811, 90955740258, 90932916786, 90909373406, 90885110132, 90860126979,
  90834423963, 90808001101, 90780858412, 90752995917, 90724413638, 90695111598, 90665089822, 90634348335, 90602887165, 90570706339,
  90537805888, 90504185841, 90469846231, 90434787090, 90399008451, 90362510349, 90325292820, 90287355899, 90248699623, 90209324030,
  90169229158, 90128415045, 90086881731, 90044629255, 90001657656, 89957966974, 89913557250, 89868428523, 89822580833, 89776014219,
  89728728721, 89680724378, 89632001228, 89582559309, 89532398658, 89481519312, 89429921305, 89377604672, 89324569446, 89270815658,
  89216343338, 89161152514, 89105243213, 89048615460, 88991269277, 88933204684, 88874421699, 88814920337, 88754700610, 88693762527,
  88632106094, 88569731314, 88506638185, 88442826703, 88378296859, 88313048640, 88247082028, 88180397000, 88112993528, 88044871579,
  87976031115, 87906472090, 87836194454, 87765198149, 87693483110, 87621049265, 87547896534, 87474024828, 87399434051, 87324124096,
  87248094847, 87171346178, 87093877952, 87015690020, 86936782221, 86857154379, 86776806307, 86695737800, 86613948638, 86531438582,
  86448207413, 86364254928, 86279580943, 86194185289, 86108067814, 86021228381, 85933666874, 85845383188, 85756377232, 85666648930,
  85576198220, 85485025053, 85393129394, 85300511221, 85207170524, 85113107305, 85018321577, 84922813366, 84826582707, 84729629648,
  84631954245, 84533556564, 84434436681, 84334594682, 84234030660, 84132744717, 84030736963, 83928007515, 83824556498, 83720384044,
  83615490292, 83509875386, 83403539476, 83296482718, 83188705274, 83080207308, 82970988991, 82861050498, 82750392006, 82639013697,
  82526915760, 82414098398, 82300561814, 82186306212, 82071331798, 81955638778, 81839227358, 81722097745, 81604250143, 81485684762,
  81366401810, 81246401493, 81125684014, 81004249574, 80882098371, 80759230600, 80635646452, 80511346114, 80386329769, 80260597595,
  80134149766, 80006986450, 79879107809, 79750513999, 79621205171, 79491181470, 79360443035, 79228989997, 79096822479, 78963940594,
  78830344446, 78696034131, 78561009734, 78425271328, 78288818977, 78151652732, 78013772634, 77875178709, 77735870973, 77595849425,
  77455114054, 77313664835, 77171501724, 77028624664, 76885033581, 76740728382, 76595708960, 76449975186, 76303526916, 76156363983,
  76008486201, 75859893364, 75710585242, 75560561583, 75409822112, 75258366529, 75106194508, 74953305697, 74799699717, 74645376159,
  74490334585, 74334574528, 74178095487, 74020896929, 73862978284, 73704338946, 73544978270, 73384895571, 73224090123, 73062561155,
  72900307849, 72737329340, 72573624711, 72409192992, 72244033153, 72078144106, 71911524697, 71744173703, 71576089828, 71407271698,
  71237717854, 71067426744, 70896396717, 70724626013, 70552112749, 70378854909, 70204850323, 70030096647, 69854591327, 69678336485,
  69501334289, 69323586787, 69145095866, 68965863458, 68785891459, 68605182448, 68423737643, 68241558871, 68058647921, 67875006546,
  67690636459, 67505539339, 67319716825, 67133170520, 66945901944, 66757912624, 66569204051, 66379777678, 66189634919, 65998777151,
  65807205664, 65614921760, 65421926701, 65228221712, 65033807978, 64838686596, 64642858674, 64446325281, 64249087447, 64051146162,
  63852502377, 63653157002, 63453110908, 63252364872, 63050919683, 62848776089, 62645934798, 62442396476, 62238161747, 62033231868,
  61827608612, 61621292343, 61414283497, 61206582351, 60998189137, 60789104160, 60579327561, 60368859435, 60157700562, 59945850938,
  59733310511, 59520079181, 59306156800, 59091543170, 58876238043, 58660241253, 58443552449, 58226171227, 58008097132, 57789329791,
  57569868638, 57349713052, 57128862497, 56907316236, 56685073915, 56462134822, 56238498034, 56014162566, 55789127368, 55563391326,
  55336953419, 55109812397, 54881966941, 54653415660, 54424157091, 54194189868, 53963512374, 53732122915, 53500019714, 53267201177,
  53033665496, 52799410375, 52564433848, 52328733760, 52092307687, 51855153422, 51617268314, 51378650003, 51139295576, 50899202304,
  50658367260, 50416787377, 50174459491, 49931380274, 49687546229, 49442953740, 49197599036, 48951478189, 48704587116, 48456921519,
  48208477100, 47959249170, 47709232831, 47458422965, 47206814217, 46954400980, 46701177385, 46447137272, 46192274179, 45936581315,
  45680051622, 45422677543, 45164451105, 44905363880, 44645406939, 44384570801, 44122845378, 43860219902, 43596682875, 43332221879,
  43066823507, 42800473209, 42533155089, 42264851660, 41995543481, 41725208707, 41453822429, 41181354949, 40908411821, 40635000967,
  40361109008, 40086716960, 39811832764, 39536453539, 39260669981, 38984307789, 38707447250, 38430085351, 38152219040, 37873845221,
  37594960757, 37315562465, 37035647120, 36755205546, 36474240331, 36192748106, 35910725455, 35628168910, 35345074952, 35061433818,
  34777248081, 34492514059, 34207228028, 33921386178, 33634978188, 33348006617, 33060467501, 32772356784, 32483670359, 32194404049,
  31904553612, 31614114731, 31323076092, 31031440169, 30739202423, 30446358235, 30152902905, 29858831652, 29564227382, 29269158473,
  28973443587, 28677092336, 28380084441, 28082414401, 27784092004, 27485096162, 27185421082, 26885155880, 26584199364, 26282545353,
  25980187571, 25677119580, 25373334825, 25068826628, 24763605288, 24457646641, 24150943566, 23843488747, 23535292739, 23226329861,
  22916592324, 22606090836, 22294798459, 21982764386, 21669941757, 21356302318, 21041837063, 20726536714, 20410391775, 20093413356,
  19775570546, 19456853063, 19137250367, 18816751577, 18495368005, 18173065637, 17849832616, 17525656754, 17200559793, 16874512583,
  16547449741, 16219411815, 15890372333, 15560294180, 15229203215, 14897039278, 14563837793, 14229524365, 13894120194, 13557596490,
  13219932429, 12881112101, 12541111233, 12199904348, 11857472548, 11513792199, 11168838802, 10822588632, 10475009378, 10126097004,
  9775796179, 9424075074, 9070900130, 8716235614, 8360043332, 8002283503, 7642912572, 7281885114, 6919151790, 6554671154,
  6188371342, 5820190556, 5450061767, 5077911453, 4703658925, 4327215757, 3948483389, 3567356259, 3183703274, 2797383468,
  2408234739, 2016067501, 1620659233, 1221738275, 818972848, 411942487, 0]

private def eVec130 : List Nat :=
[0, 3828229, 7653166, 11474777, 15293026, 19107879, 22919301, 26727256, 30531710, 34332628,
  38129976, 41923718, 45713821, 49500249, 53282969, 57061945, 60837145, 64608532, 68376074, 72139737,
  75899485, 79655286, 83407105, 87154908, 90898662, 94638334, 98373888, 102105293, 105832514, 109555518,
  113274272, 116988742, 120698895, 124404699, 128106119, 131803124, 135495680, 139183754, 142867314, 146546326,
  150220759, 153890580, 157555755, 161216254, 164872043, 168523091, 172169364, 175810832, 179447461, 183079220,
  186706078, 190328002, 193944960, 197556922, 201163855, 204765728, 208362509, 211954167, 215540672, 219121990,
  222698093, 226268948, 229834525, 233394792, 236949720, 240499276, 244043431, 247582155, 251115415, 254643183,
  258165428, 261682119, 265193227, 268698722, 272198572, 275692749, 279181223, 282663964, 286140942, 289612127,
  293077491, 296537003, 299990635, 303438357, 306880140, 310315955, 313745773, 317169565, 320587302, 323998955,
  327404497, 330803897, 334197128, 337584161, 340964969, 344339522, 347707792, 351069753, 354425374, 357774630,
  361117491, 364453930, 367783920, 371107433, 374424441, 377734917, 381038835, 384336166, 387626883, 390910960,
  394188370, 397459086, 400723080, 403980328, 407230800, 410474473, 413711318, 416941310, 420164422, 423380629,
  426589904, 429792222, 432987556, 436175881, 439357171, 442531401, 445698545, 448858577, 452011473, 455157207,
  458295755, 461427090, 464551188, 467668025, 470777576, 473879815, 476974719, 480062263, 483142423, 486215174,
  489280492, 492338353, 495388733, 498431608, 501466955, 504494750, 507514968, 510527587, 513532584, 516529934,
  519519615, 522501603, 525475876, 528442410, 531401183, 534352172, 537295354, 540230707, 543158208, 546077835,
  548989566, 551893378, 554789250, 557677159, 560557084, 563429002, 566292893, 569148734, 571996504, 574836182,
  577667747, 580491177, 583306450, 586113547, 588912447, 591703127, 594485569, 597259751, 600025652, 602783253,
  605532533, 608273471, 611006049, 613730245, 616446040, 619153414, 621852347, 624542820, 627224814, 629898308,
  632563284, 635219722, 637867604, 640506910, 643137622, 645759720, 648373186, 650978002, 653574149, 656161608,
  658740361, 661310391, 663871679, 666424206, 668967956, 671502911, 674029052, 676546362, 679054824, 681554421,
  684045134, 686526948, 688999845, 691463807, 693918819, 696364863, 698801923, 701229983, 703649025, 706059033,
  708459992, 710851885, 713234697, 715608410, 717973010, 720328481, 722674807, 725011972, 727339962, 729658761,
  731968354, 734268725, 736559860, 738841744, 741114362, 743377699, 745631741, 747876474, 750111883, 752337954,
  754554672, 756762024, 758959996, 761148574, 763327744, 765497492, 767657806, 769808671, 771950075, 774082004,
  776204445, 778317385, 780420811, 782514711, 784599071, 786673880, 788739125, 790794793, 792840872, 794877350,
  796904215, 798921455, 800929059, 802927014, 804915308, 806893932, 808862872, 810822118, 812771658, 814711482,
  816641578, 818561936, 820472545, 822373393, 824264472, 826145769, 828017275, 829878980, 831730873, 833572944,
  835405184, 837227583, 839040130, 840842817, 842635633, 844418570, 846191618, 847954768, 849708011, 851451338,
  853184740, 854908208, 856621733, 858325308, 860018924, 861702571, 863376243, 865039931, 866693627, 868337323,
  869971011, 871594683, 873208333, 874811952, 876405533, 877989069, 879562553, 881125977, 882679335, 884222620,
  885755824, 887278942, 888791967, 890294893, 891787712, 893270420, 894743009, 896205474, 897657809, 899100009,
  900532066, 901953977, 903365735, 904767334, 906158771, 907540039, 908911134, 910272051, 911622784, 912963329,
  914293681, 915613837, 916923791, 918223539, 919513077, 920792401, 922061506, 923320390, 924569047, 925807475,
  927035670, 928253629, 929461347, 930658822, 931846051, 933023030, 934189757, 935346228, 936492442, 937628395,
  938754084, 939869508, 940974664, 942069550, 943154164, 944228503, 945292565, 946346350, 947389855, 948423079,
  949446019, 950458675, 951461046, 952453130, 953434926, 954406433, 955367650, 956318576, 957259212, 958189555,
  959109606, 960019364, 960918830, 961808002, 962686880, 963555466, 964413758, 965261758, 966099464, 966926879,
  967744002, 968550834, 969347376, 970133628, 970909592, 971675268, 972430658, 973175763, 973910584, 974635123,
  975349381, 976053360, 976747062, 977430488, 978103640, 978766521, 979419132, 980061476, 980693555, 981315372,
  981926929, 982528229, 983119275, 983700068, 984270613, 984830913, 985380970, 985920787, 986450369, 986969718,
  987478838, 987977733, 988466407, 988944863, 989413105, 989871137, 990318964, 990756589, 991184017, 991601253,
  992008301, 992405165, 992791851, 993168362, 993534705, 993890884, 994236904, 994572770, 994898488, 995214063,
  995519501, 995814807, 996099987, 996375047, 996639992, 996894829, 997139564, 997374202, 997598751, 997813216,
  998017605, 998211923, 998396177, 998570374, 998734521, 998888624, 999032692, 999166730, 999290747, 999404749,
  999508744, 999602740, 999686743, 999760762, 999824805, 999878879, 999922992, 999957152, 999981368, 999995648,
  1000000000, 999994432, 999978954, 999953572, 999918298, 999873138, 999818102, 999753199, 999678438, 999593828,
  999499378, 999395097, 999280996, 999157083, 999023368, 998879861, 998726571, 998563508, 998390682, 998208104,
  998015783, 997813728, 997601952, 997380463, 997149273, 996908391, 996657829, 996397597, 996127706, 995848166,
  995558989, 995260185, 994951765, 994633742, 994306125, 993968926, 993622157, 993265829, 992899954, 992524543,
  992139608, 991745161, 991341213, 990927778, 990504866, 990072490, 989630662, 989179395, 988718701, 988248592,
  987769081, 987280182, 986781905, 986274266, 985757275, 985230947, 984695295, 984150331, 983596069, 983032523,
  982459706, 981877631, 981286312, 980685763, 980075998, 979457030, 978828874, 978191544, 977545053, 976889416,
  976224648, 975550763, 974867774, 974175698, 973474548, 972764340, 972045087, 971316806, 970579511, 969833216,
  969077938, 968313692, 967540492, 966758354, 965967295, 965167328, 964358470, 963540737, 962714144, 961878708,
  961034443, 960181367, 959319495, 958448844, 957569429, 956681267, 955784375, 954878768, 953964464, 953041479,
  952109829, 951169532, 950220604, 949263062, 948296923, 947322204, 946338922, 945347095, 944346739, 943337871,
  942320510, 941294672, 940260375, 939217636, 938166474, 937106905, 936038948, 934962620, 933877938, 932784922,
  931683589, 930573956, 929456042, 928329865, 927195444, 926052795, 924901939, 923742892, 922575673, 921400302,
  920216795, 919025173, 917825452, 916617653, 915401793, 914177892, 912945967, 911706039, 910458125, 909202245,
  907938417, 906666661, 905386996, 904099440, 902804013, 901500734, 900189622, 898870696, 897543976, 896209480,
  894867229, 893517241, 892159536, 890794134, 889421053, 888040314, 886651936, 885255937, 883852339, 882441161,
  881022422, 879596142, 878162342, 876721041, 875272260, 873816020, 872352340, 870881242, 869402746, 867916874,
  866423646, 864923084, 863415209, 861900042, 860377606, 858847920, 857311008, 855766890, 854215590, 852657128,
  851091527, 849518809, 847938996, 846352110, 844758175, 843157212, 841549244, 839934293, 838312382, 836683535,
  835047773, 833405119, 831755597, 830099229, 828436039, 826766049, 825089282, 823405763, 821715513, 820018557,
  818314917, 816604617, 814887680, 813164129, 811433989, 809697282, 807954032, 806204263, 804447997, 802685260,
  800916073, 799140462, 797358448, 795570057, 793775312, 791974236, 790166853, 788353187, 786533261, 784707100,
  782874726, 781036164, 779191438, 777340571, 775483586, 773620508, 771751361, 769876167, 767994951, 766107737,
  764214547, 762315407, 760410339, 758499367, 756582514, 754659806, 752731264, 750796913, 748856776, 746910876,
  744959239, 743001886, 741038841, 739070128, 737095770, 735115792, 733130215, 731139064, 729142361, 727140131,
  725132396, 723119180, 721100506, 719076397, 717046876, 715011966, 712971691, 710926074, 708875137, 706818904,
  704757397, 702690639, 700618653, 698541463, 696459090, 694371558, 692278889, 690181106, 688078231, 685970288,
  683857298, 681739283, 679616268, 677488273, 675355321, 673217434, 671074635, 668926946, 666774388, 664616985,
  662454758, 660287728, 658115918, 655939350, 653758046, 651572027, 649381314, 647185931, 644985897, 642781250,
  640572024, 638358254, 636139977, 633917225, 631690035, 629458439, 627222472, 624982167, 622737558, 620488678,
  618235560, 615978236, 613716739, 611451100, 609181352, 606907527, 604629654, 602347767, 600061895, 597772070,
  595478321, 593180679, 590879174, 588573835, 586264693, 583951775, 581635112, 579314732, 576990664, 574662936,
  572331576, 569996613, 567658073, 565315984, 562970375, 560621271, 558268699, 555912688, 553553261, 551190447,
  548824272, 546454760, 544081937, 541705830, 539326463, 536943862, 534558051, 532169055, 529776899, 527381606,
  524983202, 522581709, 520177152, 517769554, 515358939, 512945330, 510528749, 508109220, 505686766, 503261408,
  500833170, 498402073, 495968140, 493531392, 491091850, 488649537, 486204474, 483756681, 481306180, 478852992,
  476397137, 473938636, 471477509, 469013777, 466547459, 464078575, 461607145, 459133189, 456656727, 454177776,
  451696357, 449212488, 446726189, 444237477, 441746373, 439252893, 436757056, 434258881, 431758386, 429255587,
  426750503, 424243152, 421733551, 419221717, 416707668, 414191420, 411672990, 409152396, 406629653, 404104779,
  401577790, 399048701, 396517530, 393984292, 391449003, 388911678, 386372335, 383830987, 381287651, 378742342,
  376195074, 373645864, 371094725, 368541674, 365986723, 363429889, 360871186, 358310627, 355748228, 353184002,
  350617963, 348050126, 345480504, 342909112, 340335961, 337761067, 335184442, 332606101, 330027760, 327449419,
  324871078, 322292737, 319714396, 317136055, 314557714, 311979373, 309401032, 306822691, 304244350, 301666009,
  299087668, 296509327, 293930986, 291352645, 288774304, 286195962, 283617620, 281039278, 278460936, 275882594,
  273304252, 270725910, 268147568, 265569226, 262990884, 260412542, 257834200, 255255858, 252677516, 250099174,
  247520832, 244942490, 242364148, 239785806, 237207464, 234629122, 232050780, 229472438, 226894096, 224315754,
  221737412, 219159070, 216580728, 214002386, 211424044, 208845702, 206267360, 203689018, 201110676, 198532334,
  195953992, 193375650, 190797308, 188218966, 185640624, 183062282, 180483940, 177905598, 175327256, 172748914,
  170170572, 167592230, 165013888, 162435546, 159857204, 157278862, 154700520, 152122178, 149543836, 146965494,
  144387152, 141808810, 139230468, 136652126, 134073784, 131495442, 128917100, 126338758, 123760416, 121182074,
  118603732, 116025390, 113447048, 110868706, 108290364, 105712022, 103133680, 100555338, 97976996, 95398654,
  92820312, 90241970, 87663628, 85085286, 82506944, 79928602, 77350260, 74771918, 72193576, 69615234,
  67036892, 64458550, 61880208, 59301866, 56723524, 54145182, 51566840, 48988498, 46410156, 43831814,
  41253472, 38675130, 36096788, 33518446, 30940104, 28361762, 25783420, 23205078, 20626736, 18048394,
  15470052, 12891710, 10313368, 7735026, 5156684, 2578342, 0]

private def u130 : List Nat :=
[0, 362118458, 723517410, 1084196857, 1444156799, 1803397236, 2161918168, 2519719595, 2876801517, 3233163934,
  3588806845, 3943730251, 4297934152, 4651418548, 5004183439, 5356228825, 5707554706, 6058161083, 6408047954, 6757215320,
  7105663181, 7453391537, 7800400388, 8146689734, 8492259575, 8837109911, 9181240742, 9524652068, 9867343889, 10209316206,
  10550569018, 10891102325, 11230916127, 11570010424, 11908385217, 12246040504, 12582976286, 12919192563, 13254689335, 13589466602,
  13923524364, 14256862622, 14589481375, 14921380623, 15252560366, 15583020604, 15912761337, 16241782565, 16570084288, 16897666506,
  17224529219, 17550672428, 17876096131, 18200800329, 18524785023, 18848050212, 19170595896, 19492422075, 19813528749, 20133915918,
  20453583582, 20772531740, 21090760393, 21408269541, 21725059184, 22041129322, 22356479955, 22671111083, 22985022707, 23298214825,
  23610687437, 23922440544, 24233474146, 24543788243, 24853382835, 25162257921, 25470413502, 25777849578, 26084566148, 26390563213,
  26695840773, 27000398827, 27304237376, 27607356420, 27909755958, 28211435991, 28512396519, 28812637541, 29112159057, 29410961068,
  29709043573, 30006406573, 30303050067, 30598974056, 30894178539, 31188663517, 31482428989, 31775474956, 32067801417, 32359408373,
  32650295823, 32940463768, 33229912208, 33518641142, 33806650571, 34093940495, 34380510913, 34666361825, 34951493232, 35235905134,
  35519597530, 35802570421, 36084823807, 36366357687, 36647172062, 36927266932, 37206642297, 37485298157, 37763234512, 38040451362,
  38316948707, 38592726547, 38867784882, 39142123712, 39415743038, 39688642858, 39960823173, 40232283984, 40503025290, 40773047091,
  41042349388, 41310932180, 41578795468, 41845939251, 42112363530, 42378068305, 42643053575, 42907319341, 43170865603, 43433692360,
  43695799613, 43957187362, 44217855607, 44477804348, 44737033586, 44995543319, 45253333547, 45510404271, 45766755491, 46022387207,
  46277299419, 46531492127, 46784965331, 47037719031, 47289753227, 47541067919, 47791663107, 48041538790, 48290694969, 48539131644,
  48786848815, 49033846481, 49280124643, 49525683301, 49770522454, 50014642104, 50258042248, 50500722887, 50742684022, 50983925652,
  51224447777, 51464250397, 51703333512, 51941697122, 52179341227, 52416265826, 52652470920, 52887956508, 53122722591, 53356769168,
  53590096239, 53822703805, 54054591865, 54285760419, 54516209466, 54745939007, 54974949042, 55203239570, 55430810593, 55657662108,
  55883794116, 56109206618, 56333899613, 56557873101, 56781127082, 57003661556, 57225476522, 57446571981, 57666947933, 57886604377,
  58105541314, 58323758744, 58541256666, 58758035081, 58974093988, 59189433388, 59404053280, 59617953665, 59831134542, 60043595912,
  60255337774, 60466360129, 60676662977, 60886246317, 61095110150, 61303254476, 61510679295, 61717384607, 61923370412, 62128636711,
  62333183503, 62537010789, 62740118568, 62942506841, 63144175609, 63345124871, 63545354628, 63744864879, 63943655625, 64141726867,
  64339078604, 64535710837, 64731623566, 64926816791, 65121290513, 65315044731, 65508079446, 65700394659, 65891990370, 66082866578,
  66273023284, 66462460488, 66651178191, 66839176393, 67026455094, 67213014294, 67398853994, 67583974193, 67768374892, 67952056091,
  68135017791, 68317259991, 68498782692, 68679585893, 68859669595, 69039033798, 69217678502, 69395603707, 69572809413, 69749295619,
  69925062326, 70100109534, 70274437243, 70448045453, 70620934163, 70793103374, 70964553085, 71135283296, 71305294008, 71474585218,
  71643156927, 71811009135, 71978141842, 72144555047, 72310248750, 72475222951, 72639477649, 72803012844, 72965828535, 73127924722,
  73289301405, 73449958583, 73609896255, 73769114421, 73927613081, 74085392233, 74242451878, 74398792015, 74554412643, 74709313762,
  74863495371, 75016957469, 75169700057, 75321723133, 75473026697, 75623610748, 75773475286, 75922620311, 76071045822, 76218751818,
  76365738299, 76512005264, 76657552713, 76802380646, 76946489063, 77089877962, 77232547344, 77374497208, 77515727554, 77656238382,
  77796029691, 77935101482, 78073453754, 78211086507, 78347999741, 78484193456, 78619667653, 78754422331, 78888457491, 79021773132,
  79154369255, 79286245860, 79417402948, 79547840519, 79677558574, 79806557113, 79934836136, 80062395645, 80189235640, 80315356122,
  80440757091, 80565438549, 80689400496, 80812642933, 80935165862, 81056969283, 81178053198, 81298417607, 81418062512, 81536987915,
  81655193816, 81772680217, 81889447120, 82005494525, 82120822435, 82235430851, 82349319774, 82462489206, 82574939148, 82686669603,
  82797680570, 82907972052, 83017544051, 83126396568, 83234529604, 83341943161, 83448637241, 83554611844, 83659866972, 83764402626,
  83868218808, 83971315518, 84073692757, 84175350526, 84276288826, 84376507657, 84476007020, 84574786915, 84672847341, 84770188299,
  84866809788, 84962711808, 85057894359, 85152357439, 85246101048, 85339125185, 85431429848, 85523015036, 85613880747, 85704026979,
  85793453731, 85882161001, 85970148786, 86057417084, 86143965893, 86229795210, 86314905033, 86399295358, 86482966183, 86565917505,
  86648149321, 86729661628, 86810454422, 86890527701, 86969881461, 87048515699, 87126430412, 87203625596, 87280101248, 87355857365,
  87430893944, 87505210981, 87578808473, 87651686417, 87723844810, 87795283649, 87866002931, 87936002654, 88005282814, 88073843409,
  88141684437, 88208805896, 88275207783, 88340890096, 88405852834, 88470095995, 88533619577, 88596423580, 88658508002, 88719872842,
  88780518100, 88840443776, 88899649869, 88958136380, 89015903309, 89072950657, 89129278425, 89184886613, 89239775224, 89293944259,
  89347393719, 89400123608, 89452133927, 89503424680, 89553995870, 89603847500, 89652979574, 89701392095, 89749085068, 89796058498,
  89842312389, 89887846746, 89932661575, 89976756881, 90020132670, 90062788948, 90104725721, 90145942995, 90186440778, 90226219076,
  90265277897, 90303617247, 90341237134, 90378137566, 90414318550, 90449780095, 90484522208, 90518544897, 90551848170, 90584432036,
  90616296502, 90647441576, 90677867267, 90707573582, 90736560530, 90764828118, 90792376353, 90819205243, 90845314796, 90870705018,
  90895375915, 90919327494, 90942559761, 90965072721, 90986866379, 91007940739, 91028295805, 91047931581, 91066848068, 91085045269,
  91102523184, 91119281813, 91135321155, 91150641208, 91165241969, 91179123433, 91192285595, 91204728447, 91216451981, 91227456187,
  91237741052, 91247306563, 91256152705, 91264279461, 91271686814, 91278374745, 91284343235, 91289592264, 91294121810, 91297931852,
  91301022369, 91303393338, 91305044736, 91305976542, 91306188733, 91305681286, 91304454179, 91302507390, 91299840898, 91296454682,
  91292348721, 91287522995, 91281977485, 91275712172, 91268727038, 91261022067, 91252597242, 91243452548, 91233587972, 91223003500,
  91211699120, 91199674822, 91186930596, 91173466434, 91159282329, 91144378275, 91128754268, 91112410305, 91095346384, 91077562505,
  91059058669, 91039834878, 91019891137, 90999227451, 90977843827, 90955740274, 90932916802, 90909373422, 90885110148, 90860126995,
  90834423979, 90808001117, 90780858428, 90752995933, 90724413654, 90695111614, 90665089838, 90634348351, 90602887181, 90570706355,
  90537805904, 90504185857, 90469846247, 90434787106, 90399008467, 90362510365, 90325292836, 90287355915, 90248699639, 90209324046,
  90169229174, 90128415061, 90086881747, 90044629271, 90001657672, 89957966990, 89913557266, 89868428539, 89822580849, 89776014235,
  89728728737, 89680724394, 89632001244, 89582559325, 89532398674, 89481519327, 89429921320, 89377604687, 89324569461, 89270815673,
  89216343353, 89161152529, 89105243228, 89048615475, 88991269292, 88933204699, 88874421714, 88814920352, 88754700625, 88693762542,
  88632106109, 88569731329, 88506638200, 88442826718, 88378296874, 88313048655, 88247082043, 88180397015, 88112993543, 88044871594,
  87976031130, 87906472105, 87836194469, 87765198164, 87693483125, 87621049280, 87547896549, 87474024843, 87399434066, 87324124111,
  87248094862, 87171346193, 87093877967, 87015690035, 86936782236, 86857154394, 86776806322, 86695737815, 86613948653, 86531438597,
  86448207428, 86364254943, 86279580958, 86194185304, 86108067829, 86021228395, 85933666888, 85845383202, 85756377246, 85666648944,
  85576198234, 85485025067, 85393129408, 85300511235, 85207170538, 85113107319, 85018321591, 84922813380, 84826582721, 84729629662,
  84631954259, 84533556578, 84434436695, 84334594696, 84234030674, 84132744731, 84030736977, 83928007529, 83824556512, 83720384058,
  83615490306, 83509875400, 83403539490, 83296482732, 83188705288, 83080207322, 82970989005, 82861050512, 82750392020, 82639013711,
  82526915774, 82414098412, 82300561828, 82186306226, 82071331811, 81955638791, 81839227371, 81722097758, 81604250156, 81485684775,
  81366401823, 81246401506, 81125684027, 81004249587, 80882098384, 80759230613, 80635646465, 80511346127, 80386329782, 80260597608,
  80134149779, 80006986463, 79879107822, 79750514012, 79621205184, 79491181483, 79360443048, 79228990010, 79096822492, 78963940607,
  78830344459, 78696034144, 78561009747, 78425271341, 78288818990, 78151652745, 78013772647, 77875178722, 77735870985, 77595849437,
  77455114066, 77313664847, 77171501736, 77028624676, 76885033593, 76740728394, 76595708972, 76449975198, 76303526928, 76156363995,
  76008486213, 75859893376, 75710585254, 75560561595, 75409822124, 75258366541, 75106194520, 74953305709, 74799699729, 74645376171,
  74490334597, 74334574540, 74178095499, 74020896941, 73862978296, 73704338958, 73544978282, 73384895583, 73224090135, 73062561166,
  72900307860, 72737329351, 72573624722, 72409193003, 72244033164, 72078144117, 71911524708, 71744173714, 71576089839, 71407271709,
  71237717865, 71067426755, 70896396728, 70724626024, 70552112760, 70378854920, 70204850334, 70030096658, 69854591338, 69678336496,
  69501334300, 69323586798, 69145095877, 68965863469, 68785891470, 68605182459, 68423737654, 68241558881, 68058647931, 67875006556,
  67690636469, 67505539349, 67319716835, 67133170530, 66945901954, 66757912634, 66569204061, 66379777688, 66189634929, 65998777161,
  65807205674, 65614921770, 65421926711, 65228221722, 65033807988, 64838686606, 64642858684, 64446325291, 64249087457, 64051146172,
  63852502387, 63653157012, 63453110918, 63252364882, 63050919693, 62848776098, 62645934807, 62442396485, 62238161756, 62033231877,
  61827608621, 61621292352, 61414283506, 61206582360, 60998189146, 60789104169, 60579327570, 60368859444, 60157700571, 59945850947,
  59733310520, 59520079190, 59306156809, 59091543179, 58876238052, 58660241262, 58443552458, 58226171236, 58008097141, 57789329800,
  57569868647, 57349713060, 57128862505, 56907316244, 56685073923, 56462134830, 56238498042, 56014162574, 55789127376, 55563391334,
  55336953427, 55109812405, 54881966949, 54653415668, 54424157099, 54194189876, 53963512382, 53732122923, 53500019722, 53267201185,
  53033665504, 52799410383, 52564433856, 52328733768, 52092307695, 51855153430, 51617268321, 51378650010, 51139295583, 50899202311,
  50658367267, 50416787384, 50174459498, 49931380281, 49687546236, 49442953747, 49197599043, 48951478196, 48704587123, 48456921526,
  48208477107, 47959249177, 47709232838, 47458422972, 47206814224, 46954400987, 46701177392, 46447137279, 46192274186, 45936581322,
  45680051629, 45422677549, 45164451111, 44905363886, 44645406945, 44384570807, 44122845384, 43860219908, 43596682881, 43332221885,
  43066823513, 42800473215, 42533155095, 42264851666, 41995543487, 41725208713, 41453822435, 41181354955, 40908411827, 40635000973,
  40361109014, 40086716966, 39811832770, 39536453545, 39260669987, 38984307794, 38707447255, 38430085356, 38152219045, 37873845226,
  37594960762, 37315562470, 37035647125, 36755205551, 36474240336, 36192748111, 35910725460, 35628168915, 35345074957, 35061433823,
  34777248086, 34492514064, 34207228033, 33921386183, 33634978193, 33348006622, 33060467506, 32772356789, 32483670364, 32194404054,
  31904553616, 31614114735, 31323076096, 31031440173, 30739202427, 30446358239, 30152902909, 29858831656, 29564227386, 29269158477,
  28973443591, 28677092340, 28380084445, 28082414405, 27784092008, 27485096166, 27185421086, 26885155884, 26584199368, 26282545357,
  25980187575, 25677119584, 25373334829, 25068826632, 24763605291, 24457646644, 24150943569, 23843488750, 23535292742, 23226329864,
  22916592327, 22606090839, 22294798462, 21982764389, 21669941760, 21356302321, 21041837066, 20726536717, 20410391778, 20093413359,
  19775570549, 19456853066, 19137250370, 18816751580, 18495368008, 18173065640, 17849832619, 17525656757, 17200559795, 16874512585,
  16547449743, 16219411817, 15890372335, 15560294182, 15229203217, 14897039280, 14563837795, 14229524367, 13894120196, 13557596492,
  13219932431, 12881112103, 12541111235, 12199904350, 11857472550, 11513792201, 11168838804, 10822588634, 10475009380, 10126097006,
  9775796181, 9424075076, 9070900131, 8716235615, 8360043333, 8002283504, 7642912573, 7281885115, 6919151791, 6554671155,
  6188371343, 5820190557, 5450061768, 5077911454, 4703658926, 4327215758, 3948483390, 3567356260, 3183703275, 2797383469,
  2408234740, 2016067502, 1620659234, 1221738276, 818972849, 411942488, 0]

private def c169_out : List Nat :=
[0, 340569229, 680502523, 1019799599, 1358460177, 1696483975, 2033870714, 2370620114, 2706731897, 3042205785,
  3377041500, 3711238766, 4044797307, 4377716848, 4709997114, 5041637832, 5372638728, 5702999531, 6032719968, 6361799769,
  6690238663, 7018036380, 7345192652, 7671707210, 7997579787, 8322810116, 8647397931, 8971342966, 9294644957, 9617303639,
  9939318749, 10260690025, 10581417204, 10901500025, 11220938227, 11539731550, 11857879736, 12175382525, 12492239659, 12808450882,
  13124015936, 13438934566, 13753206517, 14066831534, 14379809364, 14692139753, 15003822449, 15314857200, 15625243755, 15934981863,
  16244071275, 16552511742, 16860303015, 17167444847, 17473936990, 17779779199, 18084971227, 18389512830, 18693403763, 18996643783,
  19299232647, 19601170112, 19902455937, 20203089881, 20503071703, 20802401164, 21101078025, 21399102048, 21696472995, 21993190629,
  22289254714, 22584665014, 22879421295, 23173523322, 23466970862, 23759763681, 24051901548, 24343384230, 24634211497, 24924383119,
  25213898866, 25502758509, 25790961819, 26078508569, 26365398533, 26651631483, 26937207194, 27222125442, 27506386001, 27789988649,
  28072933162, 28355219317, 28636846893, 28917815669, 29198125425, 29477775941, 29756766998, 30035098377, 30312769860, 30589781231,
  30866132272, 31141822768, 31416852504, 31691221265, 31964928837, 32237975007, 32510359563, 32782082292, 33053142983, 33323541425,
  33593277408, 33862350723, 34130761161, 34398508513, 34665592573, 34932013133, 35197769987, 35462862929, 35727291754, 35991056258,
  36254156237, 36516591488, 36778361809, 37039466997, 37299906851, 37559681171, 37818789756, 38077232407, 38335008926, 38592119113,
  38848562772, 39104339705, 39359449716, 39613892609, 39867668188, 40120776260, 40373216630, 40624989104, 40876093490, 41126529596,
  41376297230, 41625396201, 41873826318, 42121587392, 42368679233, 42615101653, 42860854463, 43105937476, 43350350505, 43594093364,
  43837165867, 44079567828, 44321299063, 44562359388, 44802748619, 45042466574, 45281513070, 45519887925, 45757590958, 45994621988,
  46230980836, 46466667321, 46701681265, 46936022490, 47169690817, 47402686070, 47635008071, 47866656645, 48097631616, 48327932809,
  48557560050, 48786513164, 49014791979, 49242396321, 49469326019, 49695580901, 49921160795, 50146065531, 50370294940, 50593848852,
  50816727098, 51038929509, 51260455918, 51481306158, 51701480062, 51920977465, 52139798200, 52357942103, 52575409009, 52792198755,
  53008311177, 53223746113, 53438503400, 53652582877, 53865984382, 54078707755, 54290752836, 54502119466, 54712807486, 54922816738,
  55132147064, 55340798306, 55548770308, 55756062914, 55962675969, 56168609317, 56373862804, 56578436276, 56782329580, 56985542563,
  57188075072, 57389926956, 57591098064, 57791588245, 57991397349, 58190525226, 58388971727, 58586736704, 58783820009, 58980221494,
  59175941013, 59370978419, 59565333566, 59759006309, 59951996503, 60144304004, 60335928668, 60526870352, 60717128913, 60906704209,
  61095596098, 61283804439, 61471329091, 61658169914, 61844326768, 62029799514, 62214588013, 62398692127, 62582111718, 62764846648,
  62946896781, 63128261980, 63308942109, 63488937033, 63668246616, 63846870723, 64024809220, 64202061974, 64378628850, 64554509716,
  64729704439, 64904212887, 65078034927, 65251170428, 65423619259, 65595381290, 65766456389, 65936844427, 66106545275, 66275558802,
  66443884881, 66611523382, 66778474178, 66944737140, 67110312142, 67275199056, 67439397756, 67602908115, 67765730008, 67927863309,
  68089307894, 68250063637, 68410130414, 68569508102, 68728196577, 68886195716, 69043505396, 69200125495, 69356055891, 69511296463,
  69665847089, 69819707649, 69972878023, 70125358091, 70277147734, 70428246833, 70578655270, 70728372926, 70877399684, 71025735427,
  71173380039, 71320333403, 71466595403, 71612165924, 71757044852, 71901232072, 72044727471, 72187530935, 72329642351, 72471061607,
  72611788591, 72751823192, 72891165298, 73029814800, 73167771588, 73305035552, 73441606584, 73577484575, 73712669417, 73847161003,
  73980959227, 74114063982, 74246475162, 74378192663, 74509216379, 74639546207, 74769182042, 74898123782, 75026371324, 75153924566,
  75280783407, 75406947745, 75532417480, 75657192512, 75781272741, 75904658069, 76027348396, 76149343625, 76270643659, 76391248400,
  76511157752, 76630371619, 76748889905, 76866712516, 76983839356, 77100270332, 77216005350, 77331044316, 77445387138, 77559033723,
  77671983979, 77784237815, 77895795140, 78006655862, 78116819891, 78226287137, 78335057511, 78443130923, 78550507283, 78657186503,
  78763168494, 78868453168, 78973040437, 79076930213, 79180122409, 79282616937, 79384413710, 79485512640, 79585913640, 79685616624,
  79784621504, 79882928194, 79980536606, 80077446654, 80173658250, 80269171308, 80363985740, 80458101458, 80551518375, 80644236403,
  80736255454, 80827575438, 80918196267, 81008117851, 81097340100, 81185862923, 81273686230, 81360809929, 81447233929, 81532958139,
  81617982468, 81702306824, 81785931115, 81868855250, 81951079138, 82032602688, 82113425808, 82193548409, 82272970399, 82351691689,
  82429712189, 82507031810, 82583650464, 82659568062, 82734784516, 82809299739, 82883113645, 82956226147, 83028637160, 83100346600,
  83171354383, 83241660425, 83311264644, 83380166958, 83448367287, 83515865550, 83582661668, 83648755563, 83714147157, 83778836374,
  83842823137, 83906107372, 83968689005, 84030567963, 84091744174, 84152217567, 84211988072, 84271055619, 84329420141, 84387081570,
  84444039840, 84500294886, 84555846644, 84610695051, 84664840045, 84718281564, 84771019549, 84823053940, 84874384679, 84925011708,
  84974934971, 85024154412, 85072669977, 85120481611, 85167589262, 85213992878, 85259692407, 85304687798, 85348979002, 85392565970,
  85435448653, 85477627003, 85519100974, 85559870519, 85599935591, 85639296146, 85677952139, 85715903525, 85753150260, 85789692301,
  85825529605, 85860662128, 85895089828, 85928812662, 85961830588, 85994143564, 86025751548, 86056654497, 86086852369, 86116345122,
  86145132713, 86173215100, 86200592239, 86227264087, 86253230599, 86278491732, 86303047440, 86326897677, 86350042397, 86372481552,
  86394215094, 86415242974, 86435565141, 86455181544, 86474092129, 86492296842, 86509795627, 86526588427, 86542675182, 86558055830,
  86572730309, 86586698553, 86599960494, 86612516062, 86624365184, 86635507784, 86645943784, 86655673102, 86664695653, 86673011349,
  86680620097, 86687521801, 86693716361, 86699203672, 86703983624, 86708056102, 86711420986, 86714078149, 86716027460, 86717268780,
  86717801963, 86717626855, 86716743293, 86715151128, 86712850226, 86709840469, 86706121751, 86701693977, 86696557066, 86690710947,
  86684155561, 86676890860, 86668916808, 86660233379, 86650840558, 86640738340, 86629926731, 86618405747, 86606175414, 86593235767,
  86579586850, 86565228718, 86550161435, 86534385072, 86517899710, 86500705439, 86482802356, 86464190570, 86444870195, 86424841355,
  86404104180, 86382658808, 86360505385, 86337644063, 86314075002, 86289798367, 86264814332, 86239123075, 86212724782, 86185619644,
  86157807858, 86129289628, 86100065163, 86070134677, 86039498390, 86008156526, 85976109315, 85943356991, 85909899796, 85875737974,
  85840871772, 85805301441, 85769027238, 85732049422, 85694368257, 85655984010, 85616896951, 85577107353, 85536615493, 85495421649,
  85453526104, 85410929142, 85367631049, 85323632115, 85278932630, 85233532886, 85187433179, 85140633804, 85093135058, 85044937240,
  84996040649, 84946445585, 84896152349, 84845161243, 84793472570, 84741086631, 84688003729, 84634224165, 84579748241, 84524576259,
  84468708519, 84412145322, 84354886969, 84296933768, 84238286022, 84178944035, 84118908108, 84058178539, 83996755624, 83934639657,
  83871830928, 83808329728, 83744136344, 83679251060, 83613674155, 83547405905, 83480446582, 83412796454, 83344455783, 83275424829,
  83205703845, 83135293079, 83064192775, 82992403171, 82919924500, 82846756988, 82772900856, 82698356320, 82623123590, 82547202870,
  82470594355, 82393298233, 82315314685, 82236643884, 82157285995, 82077241175, 81996509571, 81915091322, 81832986558, 81750195399,
  81666717956, 81582554328, 81497704606, 81412168870, 81325947188, 81239039616, 81151446200, 81063166971, 80974201950, 80884551142,
  80794214542, 80703192129, 80611483868, 80519089709, 80426009587, 80332243421, 80237791114, 80142652551, 80046827601, 79950316113,
  79853117919, 79755232830, 79656660638, 79557401114, 79457454007, 79356819043, 79255495925, 79153484332, 79050783916, 78947394303,
  78843315091, 78738545848, 78633086113, 78526935392, 78420093158, 78312558848, 78204331862, 78095411561, 77985797262, 77875488240,
  77764483721, 77652782880, 77540384840, 77427288663, 77313493348, 77198997824, 77083800944, 76967901475, 76851298088, 76733989345,
  76615973675, 76497252956, 76377829408, 76257705401, 76136882731, 76015363173, 75893148455, 75770240310, 75646640450, 75522350564,
  75397372322, 75271707345, 75145357260, 75018323672, 74890608165, 74762212303, 74633137600, 74503385523, 74372957572, 74241855279,
  74110080047, 73977633229, 73844516268, 73710730558, 73576277499, 73441158611, 73305375195, 73168928500, 73031819784, 72894050341,
  72755621384, 72616534106, 72476789677, 72336389247, 72195333942, 72053624899, 71911263232, 71768250002, 71624586248, 71480273020,
  71335311344, 71189702287, 71043446831, 70896545840, 70749000220, 70600810853, 70451979155, 70302505500, 70152390735, 70001635686,
  69850241154, 69698207919, 69545536735, 69392228335, 69238283428, 69083702664, 68928486705, 68772636189, 68616151729, 68459033916,
  68301283314, 68142900428, 67983885774, 67824239844, 67663963105, 67503055998, 67341518900, 67179352202, 67016556268, 66853131437,
  66689078021, 66524396306, 66359086551, 66193148987, 66026583777, 65859391099, 65691571101, 65523123904, 65354049601, 65184348254,
  65014020418, 64843067047, 64671488017, 64499283262, 64326452596, 64152995801, 63978912719, 63804203068, 63628866534, 63452903330,
  63276313071, 63099095337, 62921249673, 62742775589, 62563672559, 62383940020, 62203577474, 62022584282, 61840959768, 61658703215,
  61475813974, 61292291247, 61108134195, 60923342047, 60737913877, 60551849056, 60365146681, 60177805688, 59989824964, 59801203350,
  59611939635, 59422032683, 59231481181, 59040283762, 58848439006, 58655945437, 58462801653, 58269006060, 58074557003, 57879452765,
  57683691767, 57487272268, 57290192148, 57092449542, 56894042437, 56694968614, 56495226018, 56294812252, 56093725142, 55891962086,
  55689520624, 55486398138, 55282591904, 55078099118, 54872916851, 54667042038, 54460471522, 54253202023, 54045230136, 53836552336,
  53627164927, 53417064210, 53206246180, 52994706669, 52782441333, 52569445641, 52355714865, 52141244067, 51926028081, 51710061501,
  51493338662, 51275853685, 51057600300, 50838571909, 50618761554, 50398161881, 50176765103, 49954562953, 49731546627, 49507706748,
  49283033214, 49057515147, 48831140768, 48603897241, 48375770480, 48146744863, 47916802875, 47685924575, 47454085929, 47221857742,
  46989299853, 46756439508, 46523182286, 46289526384, 46055465713, 45821002698, 45586135480, 45350862179, 45115180894, 44879085318,
  44642577902, 44405656685, 44168319686, 43930564903, 43692385790, 43453775718, 43214741729, 42975290950, 42735402770, 42495070330,
  42254310177, 42013115420, 41771488598, 41529451401, 41286968052, 41044031408, 40800643961, 40556813138, 40312526734, 40067782320,
  39822577426, 39576909575, 39330776247, 39084179997, 38837118275, 38589583329, 38341572502, 38093088381, 37844128279, 37594700115,
  37344790508, 37094380470, 36843477941, 36592080036, 36340277449, 36087895876, 35835015600, 35581633606, 35327746839, 35073352200,
  34818446548, 34563026699, 34307089422, 34050625540, 33793637636, 33536122339, 33278076228, 33019495833, 32760377630, 32500711854,
  32240501073, 31979741602, 31718429712, 31456561590, 31194126911, 30931128230, 30667561578, 30403422896, 30138708071, 29873412923,
  29607533204, 29341064594, 29073995774, 28806329212, 28538060365, 28269184609, 27999697239, 27729593468, 27458956198, 27187853800,
  26916104931, 26643719197, 26370676314, 26096970775, 25822612361, 25547579978, 25271867826, 24995565015, 24718570345, 24440877629,
  24162480584, 23883372765, 23603547609, 23322998431, 23041735520, 22759734706, 22476988859, 22193490654, 21909250636, 21624243117,
  21338460297, 21051912875, 20764573903, 20476492563, 20187621986, 19897933905, 19607419304, 19316068893, 19023873163, 18730843212,
  18436948116, 18142177580, 17846521049, 17549967629, 17252528616, 16954169980, 16654879849, 16354646018, 16053490210, 15751383258,
  15448259759, 15144160243, 14839058215, 14532916539, 14225761052, 13917531570, 13608263492, 13297882396, 12986409456, 12673815851,
  12360080728, 12045188145, 11729113794, 11411832161, 11093324312, 10773566571, 10452534395, 10130204013, 9806543066, 9481547464,
  9155161819, 8827354241, 8498091106, 8167336608, 7835052475, 7501198842, 7165732061, 6828606603, 6489773018, 6149189733,
  5806784744, 5462496095, 5116256578, 4767992467, 4417622836, 4065058984, 3710202025, 3352946007, 2993159358, 2630700517,
  2265406613, 1897087038, 1525517838, 1150425204, 771473776, 388235926, 0]

private def c170_m0 : List Nat :=
[0, 306825233, 613046872, 918664863, 1223679152, 1528089685, 1831896409, 2135099271, 2437698218, 2739693196,
  3041084153, 3341871036, 3642053792, 3941632369, 4240606714, 4538976775, 4836742500, 5133903836, 5430460732, 5726413136,
  6021760997, 6316504263, 6610642882, 6904176803, 7197105975, 7489430348, 7781149870, 8072264490, 8362774158, 8652678823,
  8941978435, 9230672944, 9518762300, 9806246452, 10093125351, 10379398947, 10665067191, 10950130033, 11234587423, 11518439313,
  11801685653, 12084326394, 12366361488, 12647790886, 12928614540, 13208832401, 13488444420, 13767450550, 14045850742, 14323644949,
  14600833123, 14877415217, 15153391183, 15428760973, 15703524541, 15977681839, 16251232821, 16524177439, 16796515648, 17068247400,
  17339372650, 17609891351, 17879803457, 18149108922, 18417807701, 18685899748, 18953385017, 19220263464, 19486535043, 19752199709,
  20017257417, 20281708123, 20545551782, 20808788349, 21071417781, 21333440033, 21594855062, 21855662823, 22115863274, 22375456370,
  22634442069, 22892820327, 23150591102, 23407754350, 23664310029, 23920258097, 24175598511, 24430331230, 24684456211, 24937973413,
  25190882794, 25443184312, 25694877927, 25945963597, 26196441282, 26446310940, 26695572532, 26944226017, 27192271354, 27439708504,
  27686537427, 27932758083, 28178370433, 28423374438, 28667770059, 28911557256, 29154735991, 29397306226, 29639267922, 29880621041,
  30121365545, 30361501396, 30601028557, 30839946991, 31078256660, 31315957527, 31553049555, 31789532708, 32025406950, 32260672244,
  32495328554, 32729375844, 32962814079, 33195643223, 33427863241, 33659474098, 33890475759, 34120868189, 34350651354, 34579825220,
  34808389752, 35036344917, 35263690681, 35490427010, 35716553871, 35942071230, 36166979055, 36391277313, 36614965971, 36838044997,
  37060514359, 37282374025, 37503623962, 37724264139, 37944294525, 38163715088, 38382525797, 38600726621, 38818317529, 39035298490,
  39251669474, 39467430450, 39682581389, 39897122260, 40111053033, 40324373678, 40537084166, 40749184468, 40960674554, 41171554394,
  41381823960, 41591483223, 41800532154, 42008970724, 42216798904, 42424016666, 42630623981, 42836620821, 43042007158, 43246782964,
  43450948210, 43654502869, 43857446913, 44059780314, 44261503044, 44462615076, 44663116382, 44863006934, 45062286706, 45260955670,
  45459013798, 45656461064, 45853297441, 46049522902, 46245137420, 46440140968, 46634533520, 46828315049, 47021485529, 47214044933,
  47405993236, 47597330411, 47788056432, 47978171273, 48167674909, 48356567314, 48544848463, 48732518330, 48919576890, 49106024117,
  49291859987, 49477084475, 49661697557, 49845699207, 50029089402, 50211868117, 50394035328, 50575591012, 50756535144, 50936867701,
  51116588660, 51295697997, 51474195690, 51652081716, 51829356052, 52006018675, 52182069564, 52357508696, 52532336050, 52706551604,
  52880155336, 53053147226, 53225527253, 53397295395, 53568451633, 53738995946, 53908928314, 54078248718, 54246957138, 54415053555,
  54582537949, 54749410303, 54915670597, 55081318814, 55246354935, 55410778943, 55574590820, 55737790550, 55900378115, 56062353499,
  56223716686, 56384467660, 56544606405, 56704132906, 56863047148, 57021349116, 57179038795, 57336116171, 57492581231, 57648433960,
  57803674346, 57958302376, 58112318036, 58265721315, 58418512201, 58570690681, 58722256745, 58873210381, 59023551579, 59173280328,
  59322396618, 59470900439, 59618791782, 59766070637, 59912736996, 60058790850, 60204232190, 60349061009, 60493277299, 60636881053,
  60779872263, 60922250923, 61064017026, 61205170566, 61345711537, 61485639933, 61624955750, 61763658981, 61901749623, 62039227670,
  62176093118, 62312345964, 62447986203, 62583013832, 62717428847, 62851231245, 62984421024, 63116998181, 63248962713, 63380314618,
  63511053894, 63641180538, 63770694550, 63899595927, 64027884668, 64155560772, 64282624237, 64409075062, 64534913247, 64660138790,
  64784751691, 64908751949, 65032139563, 65154914532, 65277076856, 65398626533, 65519563564, 65639887947, 65759599682, 65878698767,
  65997185202, 66115058986, 66232320117, 66348968594, 66465004416, 66580427580, 66695238085, 66809435928, 66923021107, 67035993619,
  67148353461, 67260100629, 67371235119, 67481756927, 67591666048, 67700962477, 67809646208, 67917717234, 68025175548, 68132021142,
  68238254008, 68343874136, 68448881517, 68553276140, 68657057994, 68760227068, 68862783350, 68964726828, 69066057490, 69166775323,
  69266880314, 69366372451, 69465251721, 69563518111, 69661171608, 69758212199, 69854639871, 69950454611, 70045656407, 70140245247,
  70234221118, 70327584009, 70420333908, 70512470803, 70603994684, 70694905541, 70785203363, 70874888141, 70963959865, 71052418528,
  71140264120, 71227496635, 71314116065, 71400122405, 71485515648, 71570295789, 71654462824, 71738016750, 71820957563, 71903285261,
  71984999842, 72066101305, 72146589651, 72226464880, 72305726993, 72384375993, 72462411882, 72539834665, 72616644347, 72692840933,
  72768424429, 72843394843, 72917752182, 72991496456, 73064627674, 73137145848, 73209050988, 73280343107, 73351022219, 73421088337,
  73490541477, 73559381654, 73627608885, 73695223188, 73762224582, 73828613085, 73894388718, 73959551502, 74024101458, 74088038609,
  74151362979, 74214074592, 74276173473, 74337659648, 74398533144, 74458793988, 74518442208, 74577477833, 74635900893, 74693711417,
  74750909437, 74807494985, 74863468093, 74918828794, 74973577122, 75027713111, 75081236796, 75134148212, 75186447396, 75238134384,
  75289209214, 75339671923, 75389522549, 75438761131, 75487387708, 75535402319, 75582805003, 75629595801, 75675774753, 75721341900,
  75766297282, 75810640940, 75854372915, 75897493248, 75940001980, 75981899153, 76023184807, 76063858983, 76103921723, 76143373067,
  76182213056, 76220441729, 76258059127, 76295065290, 76331460257, 76367244067, 76402416758, 76436978368, 76470928934, 76504268492,
  76536997078, 76569114727, 76600621473, 76631517350, 76661802389, 76691476622, 76720540079, 76748992789, 76776834779, 76804066076,
  76830686704, 76856696687, 76882096047, 76906884804, 76931062976, 76954630580, 76977587631, 76999934141, 77021670122, 77042795581,
  77063310525, 77083214957, 77102508879, 77121192289, 77139265183, 77156727554, 77173579392, 77189820684, 77205451413, 77220471560,
  77234881101, 77248680009, 77261868252, 77274445796, 77286412602, 77297768625, 77308513817, 77318648125, 77328171491, 77337083850,
  77345385134, 77353075267, 77360154167, 77366621747, 77372477912, 77377722559, 77382355579, 77386376853, 77389786254, 77392583646,
  77394768901, 77396341901, 77397302539, 77397650720, 77397386358, 77396509374, 77395019699, 77392917271, 77390202036, 77386873948,
  77382932968, 77378379065, 77373212216, 77367432404, 77361039619, 77354033858, 77346415125, 77338183431, 77329338792, 77319881230,
  77309810775, 77299127461, 77287831329, 77275922424, 77263400799, 77250266511, 77236519624, 77222160206, 77207188329, 77191604072,
  77175407517, 77158598750, 77141177862, 77123144949, 77104500109, 77085243446, 77065375066, 77044895080, 77023803601, 77002100747,
  76979786638, 76956861398, 76933325155, 76909178037, 76884420177, 76859051710, 76833072775, 76806483512, 76779284062, 76751474569,
  76723055179, 76694026040, 76664387301, 76634139112, 76603281626, 76571814996, 76539739377, 76507054924, 76473761793, 76439860141,
  76405350126, 76370231906, 76334505639, 76298171484, 76261229599, 76223680143, 76185523273, 76146759148, 76107387924, 76067409758,
  76026824805, 75985633221, 75943835159, 75901430772, 75858420211, 75814803625, 75770581163, 75725752970, 75680319191, 75634279968,
  75587635444, 75540385764, 75492531072, 75444071509, 75395007211, 75345338311, 75295064939, 75244187221, 75192705279, 75140619234,
  75087929202, 75034635296, 74980737622, 74926236283, 74871131375, 74815422991, 74759111217, 74702196134, 74644677817, 74586556336,
  74527831754, 74468504129, 74408573511, 74348039944, 74286903466, 74225164109, 74162821898, 74099876851, 74036328977, 73972178277,
  73907424745, 73842068365, 73776109114, 73709546959, 73642381857, 73574613757, 73506242597, 73437268305, 73367690800, 73297509989,
  73226725769, 73155338026, 73083346634, 73010751455, 72937552339, 72863749122, 72789341629, 72714329670, 72638713042, 72562491527,
  72485664893, 72408232893, 72330195264, 72251551726, 72172301985, 72092445727, 72011982621, 71930912319, 71849234452, 71766948633,
  71684054453, 71600551484, 71516439276, 71431717355, 71346385225, 71260442363, 71173888222, 71086722229, 70998943781, 70910552247,
  70821546965, 70731927242, 70641692352, 70550841532, 70459373982, 70367288864, 70274585298, 70181262359, 70087319075, 69992754424,
  69897567331, 69801756661, 69705321216, 69608259731, 69510570863, 69412253185, 69313305175, 69213725202, 69113511504, 69012665528,
  68911188701, 68809082795, 68706349732, 68602990866, 68499007533, 68394401025, 68289172641, 68183323662, 68076855349, 67969768946,
  67862065652, 67753746672, 67644813195, 67535266389, 67425107404, 67314337346, 67202957274, 67090968283, 66978371502, 66865167935,
  66751358537, 66636944356, 66521926393, 66406305658, 66290083283, 66173260182, 66055837223, 65937815282, 65819195275, 65699978040,
  65580164396, 65459755142, 65338751059, 65217152908, 65094961460, 64972177467, 64848801631, 64724834634, 64600277169, 64475129910,
  64349393573, 64223068791, 64096156082, 63968656007, 63840569108, 63711896455, 63582638089, 63452794521, 63322366243, 63191353724,
  63059757414, 62927577741, 62794815112, 62661469912, 62527542471, 62393033131, 62257942213, 62122270015, 61986016813, 61849182862,
  61711768357, 61573773507, 61435198498, 61296043494, 61156308634, 61015993997, 60875099675, 60733625737, 60591572228, 60448939168,
  60305726552, 60161934351, 60017562510, 59872610908, 59727079439, 59580967972, 59434276348, 59287004382, 59139151862, 58990719065,
  58841706668, 58692114278, 58541941560, 58391188063, 58239853305, 58087936864, 57935438198, 57782356733, 57628692422, 57474444625,
  57319612667, 57164195842, 57008193409, 56851604593, 56694428584, 56536664638, 56378311873, 56219369370, 56059836173, 55899711392,
  55738993993, 55577682901, 55415777111, 55253275465, 55090177101, 54926480886, 54762185529, 54597289692, 54431791990, 54265690992,
  54098985339, 53931673499, 53763753888, 53595224869, 53426084752, 53256331921, 53085964572, 52914980840, 52743378799, 52571156663,
  52398312485, 52224843944, 52050748971, 51876025355, 51700670677, 51524682687, 51348058792, 51170796623, 50992893387, 50814346433,
  50635152956, 50455310043, 50274814707, 50093663833, 49911854176, 49729382398, 49546245042, 49362438526, 49177959149, 48992803043,
  48806966338, 48620444861, 48433234275, 48245330072, 48056727559, 47867421846, 47677407837, 47486680210, 47295233405, 47103061605,
  46910158783, 46716518522, 46522134080, 46326998359, 46131103869, 45934442688, 45737006418, 45538786130, 45339772324, 45139954782,
  44939322512, 44737863630, 44535565201, 44332413048, 44128391466, 43923482871, 43717667267, 43510920588, 43303786108, 43096262087,
  42888408364, 42680252185, 42471699128, 42262747391, 42053390886, 41843632037, 41633468985, 41422899849, 41211922730, 41000531320,
  40788728069, 40576511018, 40363878184, 40150827566, 39937352619, 39723446713, 39509116890, 39294370277, 39079186263, 38863557989,
  38647502002, 38431011411, 38214088754, 37996755722, 37778976539, 37560744061, 37342060780, 37122934123, 36903351885, 36683311636,
  36462810908, 36241847223, 36020418061, 35798525976, 35576168420, 35353337639, 35130030977, 34906251022, 34681995085, 34457271087,
  34232065645, 34006359773, 33780161409, 33553467670, 33326369248, 33098691840, 32870515730, 32641837902, 32412655301, 32182964828,
  31952763342, 31722047658, 31490814547, 31259054830, 31026771092, 30793959961, 30560618016, 30326741786, 30092327749, 29857366138,
  29621859522, 29385804217, 29149196492, 28912032536, 28674302022, 28436007506, 28197145020, 27957710503, 27717699843, 27477108861,
  27235933308, 26994168864, 26751804210, 26508841814, 26265277133, 26021105543, 25776322339, 25530922734, 25284989629, 25038591397,
  24791546693, 24543865125, 24295526407, 24046525033, 23796870784, 23546542566, 23295534579, 23043935933, 22791645429, 22538656879,
  22284964000, 22030560347, 21775439357, 21519594344, 21263035599, 21005738951, 20747697269, 20488903229, 20229367377, 19969064024,
  19707985370, 19446142114, 19183507307, 18920130133, 18655963722, 18390979807, 18125169371, 17858523125, 17591031561, 17322705776,
  17053514846, 16783448476, 16512496111, 16240646856, 15967912008, 15694257538, 15419671573, 15144141907, 14867690265, 14590287478,
  14311868145, 14032472794, 13752074932, 13470637422, 13188186101, 12904660785, 12620096872, 12334419942, 12047651167, 11759761728,
  11470730770, 11180542352, 10889172166, 10596594699, 10302791015, 10007737439, 9711409429, 9413783213, 9114826431, 8814534994,
  8512853514, 8209750102, 7905191132, 7599140800, 7291560832, 6982411364, 6671648748, 6359227456, 6045098037, 5729218918,
  5411518095, 5091933612, 4770398261, 4446838316, 4121172851, 3793313165, 3463160371, 3130608518, 2795526035, 2457771359,
  2117181620, 1773566210, 1426701175, 1076312707, 722065445, 363531761, 0]

private def c170_out : List Nat :=
[0, 303290218, 605980825, 908071798, 1209563114, 1510454750, 1810746683, 2110438891, 2409531351, 2708024041,
  3005916938, 3303210020, 3599903264, 3895996648, 4191490149, 4486383745, 4780677414, 5074371134, 5367464883, 5659958638,
  5951852378, 6243146081, 6533839725, 6823933287, 7113426746, 7402320081, 7690613269, 7978306289, 8265399120, 8551891739,
  8837784125, 9123076257, 9407768113, 9691859672, 9975350913, 10258241814, 10540532354, 10822222512, 11103312267, 11383801597,
  11663690482, 11942978901, 12221666832, 12499754255, 12777241149, 13054127493, 13330413267, 13606098450, 13881183021, 14155666959,
  14429550244, 14702832856, 14975514774, 15247595978, 15519076447, 15789956162, 16060235102, 16329913247, 16598990576, 16867467070,
  17135342709, 17402617473, 17669291342, 17935364296, 18200836316, 18465707382, 18729977474, 18993646573, 19256714659, 19519181713,
  19781047716, 20042312648, 20302976490, 20563039223, 20822500828, 21081361286, 21339620578, 21597278685, 21854335588, 22110791269,
  22366645709, 22621898889, 22876550791, 23130601396, 23384050687, 23636898644, 23889145250, 24140790487, 24391834336, 24642276780,
  24892117800, 25141357379, 25389995500, 25638032144, 25885467294, 26132300933, 26378533043, 26624163608, 26869192609, 27113620030,
  27357445854, 27600670064, 27843292643, 28085313574, 28326732841, 28567550427, 28807766316, 29047380492, 29286392938, 29524803638,
  29762612576, 29999819736, 30236425102, 30472428658, 30707830389, 30942630279, 31176828313, 31410424475, 31643418750, 31875811123,
  32107601578, 32338790101, 32569376677, 32799361291, 33028743928, 33257524574, 33485703214, 33713279834, 33940254420, 34166626957,
  34392397432, 34617565830, 34842132137, 35066096340, 35289458425, 35512218378, 35734376185, 35955931833, 36176885309, 36397236600,
  36616985692, 36836132572, 37054677227, 37272619645, 37489959812, 37706697715, 37922833342, 38138366680, 38353297717, 38567626440,
  38781352837, 38994476895, 39206998602, 39418917946, 39630234914, 39840949494, 40051061675, 40260571444, 40469478789, 40677783698,
  40885486159, 41092586160, 41299083689, 41504978734, 41710271284, 41914961326, 42119048849, 42322533840, 42525416288, 42727696181,
  42929373507, 43130448253, 43330920408, 43530789961, 43730056899, 43928721210, 44126782882, 44324241903, 44521098261, 44717351945,
  44913002942, 45108051240, 45302496827, 45496339691, 45689579821, 45882217204, 46074251828, 46265683681, 46456512751, 46646739026,
  46836362494, 47025383143, 47213800961, 47401615936, 47588828056, 47775437309, 47961443683, 48146847167, 48331647748, 48515845415,
  48699440156, 48882431960, 49064820814, 49246606707, 49427789628, 49608369565, 49788346506, 49967720440, 50146491356, 50324659242,
  50502224088, 50679185882, 50855544614, 51031300272, 51206452846, 51381002324, 51554948697, 51728291954, 51901032084, 52073169077,
  52244702923, 52415633612, 52585961134, 52755685479, 52924806638, 53093324601, 53261239358, 53428550901, 53595259220, 53761364307,
  53926866152, 54091764747, 54256060084, 54419752154, 54582840949, 54745326462, 54907208684, 55068487608, 55229163226, 55389235532,
  55548704518, 55707570177, 55865832503, 56023491489, 56180547129, 56336999416, 56492848345, 56648093911, 56802736107, 56956774929,
  57110210371, 57263042429, 57415271098, 57566896373, 57717918251, 57868336727, 58018151797, 58167363458, 58315971707, 58463976540,
  58611377955, 58758175948, 58904370518, 59049961661, 59194949376, 59339333661, 59483114514, 59626291934, 59768865919, 59910836469,
  60052203582, 60192967258, 60333127497, 60472684298, 60611637661, 60749987586, 60887734073, 61024877123, 61161416736, 61297352913,
  61432685655, 61567414963, 61701540838, 61835063282, 61967982296, 62100297882, 62232010041, 62363118776, 62493624088, 62623525979,
  62752824452, 62881519508, 63009611150, 63137099381, 63263984203, 63390265618, 63515943628, 63641018237, 63765489446, 63889357258,
  64012621676, 64135282702, 64257340338, 64378794587, 64499645451, 64619892932, 64739537032, 64858577753, 64977015096, 65094849064,
  65212079657, 65328706877, 65444730724, 65560151200, 65674968305, 65789182038, 65902792400, 66015799390, 66128203007, 66240003250,
  66351200117, 66461793606, 66571783715, 66681170440, 66789953777, 66898133722, 67005710269, 67112683413, 67219053148, 67324819466,
  67429982359, 67534541819, 67638497836, 67741850400, 67844599500, 67946745124, 68048287261, 68149225899, 68249561026, 68349292628,
  68448420693, 68546945207, 68644866157, 68742183529, 68838897309, 68935007484, 69030514040, 69125416963, 69219716240, 69313411857,
  69406503800, 69498992056, 69590876612, 69682157455, 69772834573, 69862907954, 69952377585, 70041243455, 70129505553, 70217163868,
  70304218389, 70390669107, 70476516012, 70561759096, 70646398350, 70730433766, 70813865337, 70896693056, 70978916917, 71060536915,
  71141553045, 71221965303, 71301773686, 71380978190, 71459578814, 71537575556, 71614968415, 71691757391, 71767942485, 71843523699,
  71918501035, 71992874496, 72066644085, 72139809807, 72212371668, 72284329673, 72355683830, 72426434146, 72496580629, 72566123289,
  72635062135, 72703397178, 72771128430, 72838255903, 72904779610, 72970699565, 73036015782, 73100728277, 73164837066, 73228342166,
  73291243594, 73353541368, 73415235507, 73476326031, 73536812960, 73596696316, 73655976120, 73714652394, 73772725161, 73830194445,
  73887060270, 73943322660, 73998981641, 74054037239, 74108489481, 74162338394, 74215584005, 74268226343, 74320265436, 74371701313,
  74422534004, 74472763538, 74522389946, 74571413259, 74619833508, 74667650724, 74714864938, 74761476182, 74807484489, 74852889890,
  74897692418, 74941892105, 74985488983, 75028483085, 75070874443, 75112663089, 75153849056, 75194432376, 75234413080, 75273791200,
  75312566768, 75350739814, 75388310370, 75425278465, 75461644130, 75497407393, 75532568284, 75567126830, 75601083059, 75634436998,
  75667188672, 75699338106, 75730885325, 75761830351, 75792173207, 75821913913, 75851052490, 75879588955, 75907523327, 75934855620,
  75961585850, 75987714029, 76013240168, 76038164276, 76062486361, 76086206430, 76109324485, 76131840529, 76153754561, 76175066579,
  76195776577, 76215884548, 76235390482, 76254294366, 76272596185, 76290295920, 76307393550, 76323889049, 76339782390, 76355073542,
  76369762469, 76383849132, 76397333488, 76410215490, 76422495088, 76434172225, 76445246841, 76455718870, 76465588242, 76474854881,
  76483518705, 76491579626, 76499037551, 76505892380, 76512144005, 76517792312, 76522837178, 76527278472, 76531116054, 76534349775,
  76536979495, 76539005083, 76540426419, 76541243394, 76541455909, 76541063872, 76540067200, 76538465818, 76536259657, 76533448658,
  76530032768, 76526011942, 76521386142, 76516155337, 76510319502, 76503878621, 76496832682, 76489181681, 76480925619, 76472064505,
  76462598352, 76452527180, 76441851013, 76430569883, 76418683825, 76406192883, 76393097103, 76379396539, 76365091247, 76350181289,
  76334666732, 76318547646, 76301824106, 76284496191, 76266563984, 76248027571, 76228887043, 76209142494, 76188794020, 76167841723,
  76146285706, 76124126077, 76101362946, 76077996426, 76054026631, 76029453679, 76004277693, 75978498796, 75952117112, 75925132767,
  75897545890, 75869356612, 75840565064, 75811171379, 75781175692, 75750578139, 75719378857, 75687577984, 75655175658, 75622172019,
  75588567206, 75554361360, 75519554621, 75484147130, 75448139027, 75411530453, 75374321548, 75336512452, 75298103303, 75259094240,
  75219485401, 75179276923, 75138468941, 75097061589, 75055055000, 75012449306, 74969244636, 74925441118, 74881038878, 74836038040,
  74790438728, 74744241071, 74697445192, 74650051214, 74602059255, 74553469430, 74504281850, 74454496622, 74404113850, 74353133637,
  74301556080, 74249381273, 74196609304, 74143240257, 74089274210, 74034711237, 73979551406, 73923794779, 73867441412, 73810491357,
  73752944658, 73694801354, 73636061477, 73576725053, 73516792100, 73456262632, 73395136655, 73333414169, 73271095164, 73208179623,
  73144667520, 73080558822, 73015853486, 72950551461, 72884652685, 72818157088, 72751064590, 72683375101, 72615088520, 72546204736,
  72476723628, 72406645063, 72335968896, 72264694971, 72192823119, 72120353158, 72047284894, 71973618118, 71899352610, 71824488132,
  71749024434, 71672961251, 71596298301, 71519035286, 71441171893, 71362707790, 71283642628, 71203976039, 71123707637, 71042837016,
  70961363749, 70879287390, 70796607470, 70713323497, 70629434956, 70544941307, 70459841984, 70374136396, 70287823921, 70200903911,
  70113375686, 70025238534, 69936491711, 69847134436, 69757165892, 69666585222, 69575391527, 69483583865, 69391161246, 69298122631,
  69204466925, 69110192977, 69015299571, 68919785423, 68823649172, 68726889374, 68629504489, 68531492869, 68432852734, 68333585500,
  68233692564, 68133175667, 68032036701, 67930276990, 67827897840, 67724900515, 67621286283, 67517056396, 67412212087, 67306754570,
  67200685016, 67094004601, 66986714485, 66878815809, 66770309695, 66661197220, 66551479416, 66441157350, 66330232125, 66218704715,
  66106576050, 65993847151, 65880518992, 65766592556, 65652068949, 65536949059, 65421233727, 65304923804, 65188020179, 65070523665,
  64952435055, 64833755124, 64714484627, 64594624299, 64474174887, 64353137118, 64231511669, 64109299198, 63986500374, 63863115847,
  63739146308, 63614592366, 63489454516, 63363733295, 63237429221, 63110543341, 62983075673, 62855026705, 62726396905, 62597186721,
  62467396579, 62337026885, 62206078023, 62074550357, 61942444193, 61809759852, 61676497633, 61542657812, 61408240645, 61273246363,
  61137675141, 61001527167, 60864802605, 60727501598, 60589624265, 60451170663, 60312140864, 60172534917, 60032352846, 59891594650,
  59750260305, 59608349762, 59465862946, 59322799716, 59179159946, 59034943486, 58890150157, 58744779755, 58598832049, 58452307296,
  58305206155, 58157528213, 58009273117, 57860440397, 57711029552, 57561040143, 57410471609, 57259323357, 57107595323, 56955286848,
  56802397240, 56648925774, 56494871692, 56340234202, 56185012476, 56029205753, 55872813133, 55715833680, 55558266421, 55400110449,
  55241364713, 55082028121, 54922099652, 54761578131, 54600462679, 54438752148, 54276445229, 54113540569, 53950036767, 53785932375,
  53621226019, 53455916150, 53290001169, 53123479424, 52956349208, 52788608891, 52620256653, 52451290613, 52281708831, 52111509506,
  51940690675, 51769250002, 51597185405, 51424494656, 51251175323, 51077225140, 50902641500, 50727422020, 50551563893, 50375064453,
  50197920881, 50020130250, 49841689559, 49662595679, 49482845351, 49302435224, 49121361827, 48939621564, 48757210722, 48574125418,
  48390361769, 48205915589, 48020782528, 47834958064, 47648437492, 47461215909, 47273288205, 47084649046, 46895292859, 46705213815,
  46514405873, 46322862605, 46130577257, 45937542717, 45743751483, 45549195621, 45353866722, 45157755844, 44960853475, 44763149384,
  44564632569, 44365291134, 44165112131, 43964081372, 43762183141, 43559399842, 43355711467, 43151093940, 42946088612, 42740693743,
  42534969172, 42328942144, 42122518239, 41915695654, 41708468300, 41500838603, 41292804703, 41084364719, 40875516752, 40666254493,
  40456580394, 40246492495, 40035988813, 39825067347, 39613721552, 39401944797, 39189744126, 38977126665, 38764071802, 38550572679,
  38336645844, 38122284404, 37907490899, 37692287019, 37476636988, 37260533662, 37043979533, 36826982028, 36609528942, 36391617845,
  36173246268, 35954411735, 35735111725, 35515348792, 35295120388, 35074418759, 34853241249, 34631590446, 34409463661, 34186868815,
  33963792525, 33740215805, 33516146593, 33291582006, 33066612736, 32841064480, 32615017521, 32388468845, 32161415395, 31933854074,
  31705781740, 31477195208, 31248091249, 31018460684, 30788306097, 30557624117, 30326411324, 30094664246, 29862379360, 29629546901,
  29396169437, 29162243283, 28927764710, 28692729906, 28457128544, 28220963180, 27984229845, 27746924480, 27509042972, 27270581141,
  27031534740, 26791899448, 26551663945, 26310830700, 26069395170, 25827352732, 25584698680, 25341428227, 25097624274, 24853355194,
  24608439642, 24362887225, 24116677659, 23869805437, 23622280340, 23374081274, 23125202439, 22875732945, 22625571593, 22374712195,
  22123148468, 21870873967, 21617882129, 21364166268, 21109736675, 20854569178, 20598656648, 20341991760, 20084585060, 19826410858,
  19567461356, 19307747251, 19047241596, 18785993574, 18523956314, 18261101551, 17997420267, 17732903173, 17467540761, 17201344128,
  16934282349, 16666345130, 16397521917, 16127801814, 15857196118, 15585670799, 15313213985, 15039813471, 14765490981, 14490217346,
  14213927165, 13936660966, 13658392255, 13379083897, 13098761728, 12817365563, 12534930802, 12251383023, 11966743400, 11680983112,
  11394081306, 11106022040, 10816781006, 10526332691, 10234658159, 9941733735, 9647534876, 9352037812, 9055210182, 8757047897,
  8457495569, 8156521308, 7854091490, 7550170309, 7244719493, 6937699177, 6629065713, 6318773573, 6006773305, 5693023337,
  5377451666, 5059996334, 4740590135, 4419159341, 4095623028, 3769892493, 3441868851, 3111446150, 2778492819, 2442867295,
  2104406708, 1762920450, 1418184567, 1069925251, 717807141, 361402609, 0]

private def c171_out : List Nat :=
[0, 301606747, 602616980, 903030681, 1202847832, 1502068416, 1800692414, 2098719809, 2396150583, 2692984718,
  2989222196, 3284863000, 3579907112, 3874354515, 4168205191, 4461459122, 4754116291, 5046176681, 5337640274, 5628507052,
  5918776999, 6208450097, 6497526328, 6786005676, 7073888123, 7361173652, 7647862245, 7933953886, 8219448557, 8504346242,
  8788646923, 9072350584, 9355457207, 9637966775, 9919879272, 10201194680, 10481912983, 10762034164, 11041558206, 11320485093,
  11598814807, 11876547333, 12153682653, 12430220751, 12706161610, 12981505213, 13256251545, 13530400588, 13803952326, 14076906743,
  14349263823, 14621023549, 14892185905, 15162750874, 15432718441, 15702088589, 15970861302, 16239036564, 16506614359, 16773594671,
  17039977484, 17305762782, 17570950549, 17835540769, 18099533427, 18362928507, 18625725993, 18887925869, 19149528120, 19410532730,
  19670939684, 19930748966, 20189960561, 20448574454, 20706590629, 20964009071, 21220829765, 21477052696, 21732677849, 21987705208,
  22242134759, 22495966487, 22749200377, 23001836414, 23253874583, 23505314870, 23756157260, 24006401738, 24256048290, 24505096902,
  24753547559, 25001400247, 25248654952, 25495311660, 25741370356, 25986831027, 26231693659, 26475958237, 26719624748, 26962693178,
  27205163514, 27447035742, 27688309848, 27928985819, 28169063642, 28408543303, 28647424789, 28885708087, 29123393184, 29360480067,
  29596968722, 29832859138, 30068151301, 30302845198, 30536940817, 30770438146, 31003337172, 31235637882, 31467340265, 31698444308,
  31928949999, 32158857325, 32388166275, 32616876837, 32844988999, 33072502749, 33299418076, 33525734968, 33751453413, 33976573400,
  34201094917, 34425017953, 34648342497, 34871068538, 35093196064, 35314725065, 35535655529, 35755987445, 35975720803, 36194855592,
  36413391800, 36631329418, 36848668434, 37065408838, 37281550619, 37497093767, 37712038271, 37926384121, 38140131307, 38353279818,
  38565829643, 38777780773, 38989133197, 39199886905, 39410041886, 39619598130, 39828555628, 40036914368, 40244674341, 40451835536,
  40658397943, 40864361552, 41069726353, 41274492335, 41478659488, 41682227802, 41885197266, 42087567869, 42289339602, 42490512454,
  42691086414, 42891061472, 43090437617, 43289214839, 43487393127, 43684972470, 43881952858, 44078334280, 44274116725, 44469300183,
  44663884643, 44857870094, 45051256525, 45244043925, 45436232283, 45627821589, 45818811831, 46009202999, 46198995082, 46388188069,
  46576781949, 46764776711, 46952172344, 47138968837, 47325166179, 47510764359, 47695763367, 47880163192, 48063963822, 48247165247,
  48429767457, 48611770440, 48793174186, 48973978684, 49154183923, 49333789893, 49512796584, 49691203985, 49869012085, 50046220875,
  50222830344, 50398840482, 50574251278, 50749062723, 50923274807, 51096887520, 51269900852, 51442314793, 51614129334, 51785344466,
  51955960179, 52125976464, 52295393311, 52464210712, 52632428658, 52800047140, 52967066150, 53133485679, 53299305718, 53464526260,
  53629147296, 53793168818, 53956590819, 54119413291, 54281636226, 54443259617, 54604283457, 54764707739, 54924532457, 55083757603,
  55242383171, 55400409155, 55557835548, 55714662345, 55870889539, 56026517125, 56181545098, 56335973452, 56489802182, 56643031284,
  56795660752, 56947690582, 57099120770, 57249951311, 57400182202, 57549813439, 57698845018, 57847276936, 57995109189, 58142341775,
  58288974690, 58435007932, 58580441498, 58725275386, 58869509594, 59013144120, 59156178962, 59298614119, 59440449589, 59581685371,
  59722321463, 59862357865, 60001794575, 60140631593, 60278868919, 60416506552, 60553544492, 60689982739, 60825821292, 60961060152,
  61095699319, 61229738793, 61363178575, 61496018665, 61628259064, 61759899772, 61890940790, 62021382119, 62151223759, 62280465712,
  62409107978, 62537150559, 62664593455, 62791436667, 62917680196, 63043324042, 63168368207, 63292812691, 63416657495, 63539902620,
  63662548066, 63784593833, 63906039922, 64026886332, 64147133064, 64266780117, 64385827491, 64504275186, 64622123200, 64739371532,
  64856020181, 64972069144, 65087518420, 65202368006, 65316617899, 65430268096, 65543318594, 65655769388, 65767620473, 65878871844,
  65989523496, 66099575421, 66209027613, 66317880064, 66426132766, 66533785709, 66640838883, 66747292278, 66853145881, 66958399681,
  67063053665, 67167107819, 67270562129, 67373416582, 67475671162, 67577325855, 67678380645, 67778835517, 67878690456, 67977945445,
  68076600469, 68174655512, 68272110557, 68368965589, 68465220592, 68560875550, 68655930447, 68750385268, 68844239997, 68937494619,
  69030149119, 69122203483, 69213657696, 69304511744, 69394765614, 69484419292, 69573472766, 69661926023, 69749779052, 69837031841,
  69923684379, 70009736655, 70095188660, 70180040385, 70264291821, 70347942960, 70430993794, 70513444317, 70595294523, 70676544405,
  70757193960, 70837243183, 70916692070, 70995540619, 71073788827, 71151436694, 71228484219, 71304931401, 71380778242, 71456024744,
  71530670909, 71604716740, 71678162241, 71751007416, 71823252271, 71894896812, 71965941046, 72036384981, 72106228626, 72175471989,
  72244115081, 72312157912, 72379600494, 72446442839, 72512684960, 72578326870, 72643368584, 72707810117, 72771651485, 72834892705,
  72897533793, 72959574768, 73021015648, 73081856452, 73142097200, 73201737912, 73260778609, 73319219313, 73377060046, 73434300830,
  73490941689, 73546982647, 73602423729, 73657264959, 73711506362, 73765147965, 73818189794, 73870631875, 73922474236, 73973716904,
  74024359907, 74074403273, 74123847031, 74172691209, 74220935836, 74268580941, 74315626553, 74362072702, 74407919417, 74453166727,
  74497814662, 74541863251, 74585312524, 74628162509, 74670413236, 74712064733, 74753117029, 74793570153, 74833424132, 74872678994,
  74911334766, 74949391475, 74986849147, 75023707807, 75059967481, 75095628193, 75130689966, 75165152823, 75199016786, 75232281876,
  75264948113, 75297015516, 75328484102, 75359353889, 75389624892, 75419297124, 75448370599, 75476845328, 75504721320, 75531998584,
  75558677126, 75584756951, 75610238061, 75635120457, 75659404138, 75683089101, 75706175340, 75728662847, 75750551611, 75771841620,
  75792532858, 75812625306, 75832118944, 75851013747, 75869309687, 75887006734, 75904104854, 75920604009, 75936504157, 75951805253,
  75966507247, 75980610086, 75994113711, 76007018060, 76019323065, 76031028654, 76042134748, 76052641263, 76062548111, 76071855195,
  76080562413, 76088669656, 76096176808, 76103083745, 76109390334, 76115096435, 76120201897, 76124706579, 76128610348, 76131913080,
  76134614662, 76136714993, 76138213980, 76139111537, 76139407587, 76139102060, 76138194894, 76136686034, 76134575432, 76131863048,
  76128548848, 76124632805, 76120114899, 76114995116, 76109273449, 76102949896, 76096024463, 76088497160, 76080368003, 76071637014,
  76062304220, 76052369654, 76041833355, 76030695366, 76018955736, 76006614519, 75993671773, 75980127561, 75965981950, 75951235011,
  75935886819, 75919937454, 75903386998, 75886235537, 75868483162, 75850129966, 75831176046, 75811621501, 75791466435, 75770710953,
  75749355165, 75727399182, 75704843118, 75681687089, 75657931216, 75633575619, 75608620421, 75583065746, 75556911721, 75530158474,
  75502806134, 75474854832, 75446304700, 75417155871, 75387408479, 75357062659, 75326118547, 75294576279, 75262435992, 75229697822,
  75196361907, 75162428384, 75127897390, 75092769061, 75057043535, 75020720947, 74983801432, 74946285125, 74908172160, 74869462669,
  74830156785, 74790254637, 74749756354, 74708662063, 74666971890, 74624685958, 74581804389, 74538327302, 74494254817, 74449587058,
  74404324145, 74358466195, 74312013321, 74264965634, 74217323241, 74169086244, 74120254742, 74070828833, 74020808610, 73970194162,
  73918985573, 73867182921, 73814786281, 73761795720, 73708211302, 73654033085, 73599261121, 73543895456, 73487936131, 73431383179,
  73374236628, 73316496499, 73258162806, 73199235558, 73139714757, 73079600397, 73018892466, 72957590941, 72895695793, 72833206983,
  72770124465, 72706448183, 72642178073, 72577314059, 72511856058, 72445803975, 72379157706, 72311917137, 72244082142, 72175652585,
  72106628318, 72037009180, 71966795000, 71895985593, 71824580761, 71752580293, 71679983964, 71606791536, 71533002755, 71458617353,
  71383635046, 71308055535, 71231878503, 71155103617, 71077730526, 70999758861, 70921188234, 70842018238, 70762248445, 70681878407,
  70600907655, 70519335696, 70437162015, 70354386072, 70271007302, 70187025113, 70102438885, 70017247970, 69931451689, 69845049332,
  69758040157, 69670423385, 69582198202, 69493363753, 69403919144, 69313863436, 69223195643, 69131914730, 69040019609, 68947509134,
  68854382096, 68760637217, 68666273146, 68571288447, 68475681591, 68379450940, 68282594726, 68185114351, 68087011196, 67988286625,
  67888942344, 67788980209, 67688401512, 67587207527, 67485399485, 67382978624, 67279946164, 67176303307, 67072051236, 66967191092,
  66861724022, 66755651156, 66648973604, 66541692460, 66433808772, 66325323543, 66216237813, 66106552655, 65996269017, 65885387801,
  65773910000, 65661836562, 65549168443, 65435906721, 65322052258, 65207605869, 65092568380, 64976940655, 64860723481, 64743917627,
  64626523843, 64508542859, 64389975388, 64270822152, 64151083854, 64030761148, 63909854669, 63788365063, 63666292957, 63543639020,
  63420403839, 63296587887, 63172191680, 63047215714, 62921661013, 62795527575, 62668815869, 62541526342, 62413659422, 62285215515,
  62156195007, 62026598262, 61896425625, 61765677384, 61634353840, 61502455274, 61369981944, 61236934087, 61103311918, 60969115593,
  60834345283, 60699001135, 60563083275, 60426591805, 60289526766, 60151888214, 60013676182, 59874890678, 59735531686, 59595599167,
  59455093056, 59314013263, 59172359633, 59030132027, 58887330279, 58743954197, 58600003563, 58455478133, 58310378148, 58164704248,
  58018456009, 57871633065, 57724234933, 57576261103, 57427711123, 57278584421, 57128880394, 56978598965, 56827739464, 56676301189,
  56524283407, 56371685349, 56218506214, 56064745166, 55910401435, 55755474112, 55599962254, 55443864879, 55287181073, 55129909777,
  54972049893, 54813600391, 54654560091, 54494928106, 54334703281, 54173884302, 54012469810, 53850458400, 53687848620, 53524639090,
  53360828258, 53196414521, 53031396224, 52865771657, 52699539186, 52532696989, 52365243183, 52197175827, 52028493117, 51859193090,
  51689273411, 51518731995, 51347566617, 51175774845, 51003354413, 50830302717, 50656617376, 50482295585, 50307334682, 50131731851,
  49955484170, 49778588641, 49601042142, 49422841420, 49243983129, 49064463806, 48884279864, 48703427597, 48521903133, 48339702598,
  48156821816, 47973256450, 47789001992, 47604053749, 47418406834, 47232056154, 47044996392, 46857221994, 46668727150, 46479505841,
  46289551662, 46098857884, 45907417423, 45715222805, 45522266129, 45328539018, 45134032569, 44938737309, 44742643052, 44545738844,
  44348012842, 44149452158, 43950042670, 43749768736, 43548612846, 43346555090, 43143571514, 42940201869, 42736444423, 42532297436,
  42327820747, 42123041602, 41917865579, 41712290876, 41506311404, 41299929589, 41093143571, 40885951469, 40678351384, 40470337007,
  40261910790, 40053070773, 39843814973, 39634141389, 39424043476, 39213514603, 39002561814, 38791192235, 38579385254, 38367134014,
  38154455061, 37941341504, 37727795881, 37513839883, 37299437734, 37084582290, 36869276043, 36653526420, 36437321216, 36220658001,
  36003534307, 35785947656, 35567895528, 35349380477, 35130399955, 34910946208, 34691016580, 34470613659, 34249734756, 34028387792,
  33806559384, 33584230546, 33361409216, 33138092511, 32914371123, 32690070749, 32465271673, 32239970879, 32014165311, 31787851872,
  31561027420, 31333688770, 31105832693, 30877450010, 30648543305, 30419109207, 30189144296, 29958645100, 29727608096, 29496023519,
  29263893937, 29031215665, 28797984974, 28564198052, 28329844572, 28094927090, 27859441638, 27623384155, 27386750529, 27149536580,
  26911738061, 26673350651, 26434363030, 26194777668, 25954590020, 25713795464, 25472389294, 25230366723, 24987810652, 24744789454,
  24501121784, 24256817250, 24011855566, 23766231226, 23519954011, 23273002827, 23025371874, 22777150262, 22528236792, 22278625276,
  22028309431, 21777282812, 21525538856, 21273070877, 21019889166, 20765969551, 20511304903, 20255887897, 19999729079, 19742802760,
  19485101140, 19226634917, 18967377144, 18707377004, 18446587626, 18184980745, 17922547343, 17659278131, 17395163601, 17130214850,
  16864400953, 16597711616, 16330136285, 16061664064, 15792306250, 15522028813, 15250819881, 14978667249, 14705592641, 14431566888,
  14156524589, 13880506272, 13603485444, 13325424968, 13046350681, 12766202398, 12485015519, 12202715623, 11919323882, 11634811477,
  11349157553, 11062346169, 10774353017, 10485152584, 10194725934, 9903049392, 9610098415, 9315849233, 9020269485, 8723355082,
  8425050636, 8125324257, 7824142321, 7521469022, 7217266088, 6911493654, 6604108072, 6295063814, 5984311428, 5671809342,
  5357485553, 5041278103, 4723119786, 4402936874, 4080648443, 3756165791, 3429390031, 3100215212, 2768509763, 2434132121,
  2096919416, 1756681040, 1413193039, 1066181605, 715311377, 360154727, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1006 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 876 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118797261 119718170 1000000 tailC_130_1024 876 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 824783893293 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    824783893293 * 920909 ^ 300 ≤ 16 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 16 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1006, (runPrimalTours 1006 130 1024 300 (gsInitList180 1006)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1006) (b := 130) (epsP := 1024) (s_sub_b := 876) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118797261) (bp := 119718170) (p := 920909) (q := 1000000)
    (D := 1000000000) (A := 824783893293) (B := 16) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1006 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 837) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1006 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 836) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1006 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 836) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1006 170 44000 20 c169_out = c170_out := by
  have ha0 : runPrimalTours 1006 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1006 170 44000 20 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1006 170 44000 t c169_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 1006 170 44000 14 6 c169_out).trans
        ((congrArg (runPrimalTours 1006 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1006 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 835) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1006 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1006 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 299900116 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1006 W14_D_FIN W14_EPS_172 (runCone 1006 w14OuterCone c171_out) = 299900116 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 299900116 D24 (76139264 * 76139264) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1006 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1006 1006 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1006 1006 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1006, (gsSchedUQ24_180 1006 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1006 w14OuterStages = (runPrimalTours 1006 171 W14_EPS_172 4 (runPrimalTours 1006 170 W14_EPS_172 20 (runPrimalTours 1006 169 W14_EPS_172 3 (runPrimalTours 1006 130 W14_EPS_PRE 300 (gsInitList180 1006))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1006 w14OuterStages = (runPrimalTours 1006 171 44000 4 (runPrimalTours 1006 170 44000 20 (runPrimalTours 1006 169 44000 3 (runPrimalTours 1006 130 1024 300 (gsInitList180 1006))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1006, (runPrimalTours 1006 169 44000 3 (runPrimalTours 1006 130 1024 300 (gsInitList180 1006))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1006, (runPrimalTours 1006 170 44000 20 (runPrimalTours 1006 169 44000 3 (runPrimalTours 1006 130 1024 300 (gsInitList180 1006)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1006 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1006) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1006) (le_refl 1006)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1006) (le_refl 1006)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 299900116 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1006 W14_D_FIN W14_EPS_172
            (runCone 1006 w14OuterCone (gsSchedUQ24_180 1006 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1006 W14_D_FIN W14_EPS_172 (runCone 1006 w14OuterCone c171_out) := hmono_n
      _ = 299900116 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((299900116 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((76139264 * 76139264 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
