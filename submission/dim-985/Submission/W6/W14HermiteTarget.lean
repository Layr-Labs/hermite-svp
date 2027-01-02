import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 985` Hermite Multiplier (`gamma = 62829596 / 10000 = 6282.959600`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x15 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `293453507` (`gamma_exact = 6282.957081 <= 6282.959600`).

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
def W14_GAMMA_NUM : Nat := 62829596
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 15 W14_EPS_172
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
[0, 2485473792, 4965895808, 7441266048, 9911584512, 12376851200, 14837066112, 17292229248, 19742340608, 22187400192,
  24627408000, 27062364032, 29492268288, 31917120768, 34336921472, 36751670400, 39161367552, 41566012928, 43965606528, 46360148352,
  48749638400, 51134076672, 53513463168, 55887797888, 58257080832, 60621312000, 62980491392, 65334619008, 67683694848, 70027718912,
  72366691200, 74700611712, 77029480448, 79353297408, 81672062592, 83985776000, 86294437632, 88598047488, 90896605568, 93190111872,
  95478566400, 97761969152, 100040320128, 102313619328, 104581866752, 106845062400, 109103206272, 111356298368, 113604338688, 115847327232,
  118085264000, 120318148992, 122545982208, 124768763648, 126986493312, 129199171200, 131406797312, 133609371648, 135806894208, 137999364992,
  140186784000, 142369151232, 144546466688, 146718730368, 148885942272, 151048102400, 153205210752, 155357267328, 157504272128, 159646225152,
  161783126400, 163914975872, 166041773568, 168163519488, 170280213632, 172391856000, 174498446592, 176599985408, 178696472448, 180787907712,
  182874291200, 184955622912, 187031902848, 189103131008, 191169307392, 193230432000, 195286504832, 197337525888, 199383495168, 201424412672,
  203460278400, 205491092352, 207516854528, 209537564928, 211553223552, 213563830400, 215569385472, 217569888768, 219565340288, 221555740032,
  223541088000, 225521384192, 227496628608, 229466821248, 231431962112, 233392051200, 235347088512, 237297074048, 239242007808, 241181889792,
  243116720000, 245046498432, 246971225088, 248890899968, 250805523072, 252715094400, 254619613952, 256519081728, 258413497728, 260302861952,
  262187174400, 264066435072, 265940643968, 267809801088, 269673906432, 271532960000, 273386961792, 275235911808, 277079810048, 278918656512,
  280752451200, 282581194112, 284404885248, 286223524608, 288037112192, 289845648000, 291649132032, 293447564288, 295240944768, 297029273472,
  298812550400, 300590775552, 302363948928, 304132070528, 305895140352, 307653158400, 309406124672, 311154039168, 312896901888, 314634712832,
  316367472000, 318095179392, 319817835008, 321535438848, 323247990912, 324955491200, 326657939712, 328355336448, 330047681408, 331734974592,
  333417216000, 335094405632, 336766543488, 338433629568, 340095663872, 341752646400, 343404577152, 345051456128, 346693283328, 348330058752,
  349961782400, 351588454272, 353210074368, 354826642688, 356438159232, 358044624000, 359646036992, 361242398208, 362833707648, 364419965312,
  366001171200, 367577325312, 369148427648, 370714478208, 372275476992, 373831424000, 375382319232, 376928162688, 378468954368, 380004694272,
  381535382400, 383061018752, 384581603328, 386097136128, 387607617152, 389113046400, 390613423872, 392108749568, 393599023488, 395084245632,
  396564416000, 398039534592, 399509601408, 400974616448, 402434579712, 403889491200, 405339350912, 406784158848, 408223915008, 409658619392,
  411088272000, 412512872832, 413932421888, 415346919168, 416756364672, 418160758400, 419560100352, 420954390528, 422343628928, 423727815552,
  425106950400, 426481033472, 427850064768, 429214044288, 430572972032, 431926848000, 433275672192, 434619444608, 435958165248, 437291834112,
  438620451200, 439944016512, 441262530048, 442575991808, 443884401792, 445187760000, 446486066432, 447779321088, 449067523968, 450350675072,
  451628774400, 452901821952, 454169817728, 455432761728, 456690653952, 457943494400, 459191283072, 460434019968, 461671705088, 462904338432,
  464131920000, 465354449792, 466571927808, 467784354048, 468991728512, 470194051200, 471391322112, 472583541248, 473770708608, 474952824192,
  476129888000, 477301900032, 478468860288, 479630768768, 480787625472, 481939430400, 483086183552, 484227884928, 485364534528, 486496132352,
  487622678400, 488744172672, 489860615168, 490972005888, 492078344832, 493179632000, 494275867392, 495367051008, 496453182848, 497534262912,
  498610291200, 499681267712, 500747192448, 501808065408, 502863886592, 503914656000, 504960373632, 506001039488, 507036653568, 508067215872,
  509092726400, 510113185152, 511128592128, 512138947328, 513144250752, 514144502400, 515139702272, 516129850368, 517114946688, 518094991232,
  519069984000, 520039924992, 521004814208, 521964651648, 522919437312, 523869171200, 524813853312, 525753483648, 526688062208, 527617588992,
  528542064000, 529461487232, 530375858688, 531285178368, 532189446272, 533088662400, 533982826752, 534871939328, 535756000128, 536635009152,
  537508966400, 538377871872, 539241725568, 540100527488, 540954277632, 541802976000, 542646622592, 543485217408, 544318760448, 545147251712,
  545970691200, 546789078912, 547602414848, 548410699008, 549213931392, 550012112000, 550805240832, 551593317888, 552376343168, 553154316672,
  553927238400, 554695108352, 555457926528, 556215692928, 556968407552, 557716070400, 558458681472, 559196240768, 559928748288, 560656204032,
  561378608000, 562095960192, 562808260608, 563515509248, 564217706112, 564914851200, 565606944512, 566293986048, 566975975808, 567652913792,
  568324800000, 568991634432, 569653417088, 570310147968, 570961827072, 571608454400, 572250029952, 572886553728, 573518025728, 574144445952,
  574765814400, 575382131072, 575993395968, 576599609088, 577200770432, 577796880000, 578387937792, 578973943808, 579554898048, 580130800512,
  580701651200, 581267450112, 581828197248, 582383892608, 582934536192, 583480128000, 584020668032, 584556156288, 585086592768, 585611977472,
  586132310400, 586647591552, 587157820928, 587662998528, 588163124352, 588658198400, 589148220672, 589633191168, 590113109888, 590587976832,
  591057792000, 591522555392, 591982267008, 592436926848, 592886534912, 593331091200, 593770595712, 594205048448, 594634449408, 595058798592,
  595478096000, 595892341632, 596301535488, 596705677568, 597104767872, 597498806400, 597887793152, 598271728128, 598650611328, 599024442752,
  599393222400, 599756950272, 600115626368, 600469250688, 600817823232, 601161344000, 601499812992, 601833230208, 602161595648, 602484909312,
  602803171200, 603116381312, 603424539648, 603727646208, 604025700992, 604318704000, 604606655232, 604889554688, 605167402368, 605440198272,
  605707942400, 605970634752, 606228275328, 606480864128, 606728401152, 606970886400, 607208319872, 607440701568, 607668031488, 607890309632,
  608107536000, 608319710592, 608526833408, 608728904448, 608925923712, 609117891200, 609304806912, 609486670848, 609663483008, 609835243392,
  610001952000, 610163608832, 610320213888, 610471767168, 610618268672, 610759718400, 610896116352, 611027462528, 611153756928, 611274999552,
  611391190400, 611502329472, 611608416768, 611709452288, 611805436032, 611896368000, 611982248192, 612063076608, 612138853248, 612209578112,
  612275251200, 612335872512, 612391442048, 612441959808, 612487425792, 612527840000, 612563202432, 612593513088, 612618771968, 612638979072,
  612654134400, 612664237952, 612669289728, 612669289728, 612664237952, 612654134400, 612638979072, 612618771968, 612593513088, 612563202432,
  612527840000, 612487425792, 612441959808, 612391442048, 612335872512, 612275251200, 612209578112, 612138853248, 612063076608, 611982248192,
  611896368000, 611805436032, 611709452288, 611608416768, 611502329472, 611391190400, 611274999552, 611153756928, 611027462528, 610896116352,
  610759718400, 610618268672, 610471767168, 610320213888, 610163608832, 610001952000, 609835243392, 609663483008, 609486670848, 609304806912,
  609117891200, 608925923712, 608728904448, 608526833408, 608319710592, 608107536000, 607890309632, 607668031488, 607440701568, 607208319872,
  606970886400, 606728401152, 606480864128, 606228275328, 605970634752, 605707942400, 605440198272, 605167402368, 604889554688, 604606655232,
  604318704000, 604025700992, 603727646208, 603424539648, 603116381312, 602803171200, 602484909312, 602161595648, 601833230208, 601499812992,
  601161344000, 600817823232, 600469250688, 600115626368, 599756950272, 599393222400, 599024442752, 598650611328, 598271728128, 597887793152,
  597498806400, 597104767872, 596705677568, 596301535488, 595892341632, 595478096000, 595058798592, 594634449408, 594205048448, 593770595712,
  593331091200, 592886534912, 592436926848, 591982267008, 591522555392, 591057792000, 590587976832, 590113109888, 589633191168, 589148220672,
  588658198400, 588163124352, 587662998528, 587157820928, 586647591552, 586132310400, 585611977472, 585086592768, 584556156288, 584020668032,
  583480128000, 582934536192, 582383892608, 581828197248, 581267450112, 580701651200, 580130800512, 579554898048, 578973943808, 578387937792,
  577796880000, 577200770432, 576599609088, 575993395968, 575382131072, 574765814400, 574144445952, 573518025728, 572886553728, 572250029952,
  571608454400, 570961827072, 570310147968, 569653417088, 568991634432, 568324800000, 567652913792, 566975975808, 566293986048, 565606944512,
  564914851200, 564217706112, 563515509248, 562808260608, 562095960192, 561378608000, 560656204032, 559928748288, 559196240768, 558458681472,
  557716070400, 556968407552, 556215692928, 555457926528, 554695108352, 553927238400, 553154316672, 552376343168, 551593317888, 550805240832,
  550012112000, 549213931392, 548410699008, 547602414848, 546789078912, 545970691200, 545147251712, 544318760448, 543485217408, 542646622592,
  541802976000, 540954277632, 540100527488, 539241725568, 538377871872, 537508966400, 536635009152, 535756000128, 534871939328, 533982826752,
  533088662400, 532189446272, 531285178368, 530375858688, 529461487232, 528542064000, 527617588992, 526688062208, 525753483648, 524813853312,
  523869171200, 522919437312, 521964651648, 521004814208, 520039924992, 519069984000, 518094991232, 517114946688, 516129850368, 515139702272,
  514144502400, 513144250752, 512138947328, 511128592128, 510113185152, 509092726400, 508067215872, 507036653568, 506001039488, 504960373632,
  503914656000, 502863886592, 501808065408, 500747192448, 499681267712, 498610291200, 497534262912, 496453182848, 495367051008, 494275867392,
  493179632000, 492078344832, 490972005888, 489860615168, 488744172672, 487622678400, 486496132352, 485364534528, 484227884928, 483086183552,
  481939430400, 480787625472, 479630768768, 478468860288, 477301900032, 476129888000, 474952824192, 473770708608, 472583541248, 471391322112,
  470194051200, 468991728512, 467784354048, 466571927808, 465354449792, 464131920000, 462904338432, 461671705088, 460434019968, 459191283072,
  457943494400, 456690653952, 455432761728, 454169817728, 452901821952, 451628774400, 450350675072, 449067523968, 447779321088, 446486066432,
  445187760000, 443884401792, 442575991808, 441262530048, 439944016512, 438620451200, 437291834112, 435958165248, 434619444608, 433275672192,
  431926848000, 430572972032, 429214044288, 427850064768, 426481033472, 425106950400, 423727815552, 422343628928, 420954390528, 419560100352,
  418160758400, 416756364672, 415346919168, 413932421888, 412512872832, 411088272000, 409658619392, 408223915008, 406784158848, 405339350912,
  403889491200, 402434579712, 400974616448, 399509601408, 398039534592, 396564416000, 395084245632, 393599023488, 392108749568, 390613423872,
  389113046400, 387607617152, 386097136128, 384581603328, 383061018752, 381535382400, 380004694272, 378468954368, 376928162688, 375382319232,
  373831424000, 372275476992, 370714478208, 369148427648, 367577325312, 366001171200, 364419965312, 362833707648, 361242398208, 359646036992,
  358044624000, 356438159232, 354826642688, 353210074368, 351588454272, 349961782400, 348330058752, 346693283328, 345051456128, 343404577152,
  341752646400, 340095663872, 338433629568, 336766543488, 335094405632, 333417216000, 331734974592, 330047681408, 328355336448, 326657939712,
  324955491200, 323247990912, 321535438848, 319817835008, 318095179392, 316367472000, 314634712832, 312896901888, 311154039168, 309406124672,
  307653158400, 305895140352, 304132070528, 302363948928, 300590775552, 298812550400, 297029273472, 295240944768, 293447564288, 291649132032,
  289845648000, 288037112192, 286223524608, 284404885248, 282581194112, 280752451200, 278918656512, 277079810048, 275235911808, 273386961792,
  271532960000, 269673906432, 267809801088, 265940643968, 264066435072, 262187174400, 260302861952, 258413497728, 256519081728, 254619613952,
  252715094400, 250805523072, 248890899968, 246971225088, 245046498432, 243116720000, 241181889792, 239242007808, 237297074048, 235347088512,
  233392051200, 231431962112, 229466821248, 227496628608, 225521384192, 223541088000, 221555740032, 219565340288, 217569888768, 215569385472,
  213563830400, 211553223552, 209537564928, 207516854528, 205491092352, 203460278400, 201424412672, 199383495168, 197337525888, 195286504832,
  193230432000, 191169307392, 189103131008, 187031902848, 184955622912, 182874291200, 180787907712, 178696472448, 176599985408, 174498446592,
  172391856000, 170280213632, 168163519488, 166041773568, 163914975872, 161783126400, 159646225152, 157504272128, 155357267328, 153205210752,
  151048102400, 148885942272, 146718730368, 144546466688, 142369151232, 140186784000, 137999364992, 135806894208, 133609371648, 131406797312,
  129199171200, 126986493312, 124768763648, 122545982208, 120318148992, 118085264000, 115847327232, 113604338688, 111356298368, 109103206272,
  106845062400, 104581866752, 102313619328, 100040320128, 97761969152, 95478566400, 93190111872, 90896605568, 88598047488, 86294437632,
  83985776000, 81672062592, 79353297408, 77029480448, 74700611712, 72366691200, 70027718912, 67683694848, 65334619008, 62980491392,
  60621312000, 58257080832, 55887797888, 53513463168, 51134076672, 48749638400, 46360148352, 43965606528, 41566012928, 39161367552,
  36751670400, 34336921472, 31917120768, 29492268288, 27062364032, 24627408000, 22187400192, 19742340608, 17292229248, 14837066112,
  12376851200, 9911584512, 7441266048, 4965895808, 2485473792, 0]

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
[0, 354575746, 708431987, 1061568723, 1413985954, 1765683680, 2116661901, 2466920617, 2816459828, 3165279534,
  3513379736, 3860760433, 4207421625, 4553363312, 4898585494, 5243088171, 5586871343, 5929935010, 6272279172, 6613903829,
  6954808981, 7294994629, 7634460772, 7973207410, 8311234543, 8648542171, 8985130294, 9320998912, 9656148025, 9990577633,
  10324287736, 10657278334, 10989549427, 11321101015, 11651933098, 11982045676, 12311438749, 12640112317, 12968066380, 13295300938,
  13621815991, 13947611539, 14272687582, 14597044120, 14920681153, 15243598681, 15565796704, 15887275222, 16208034235, 16528073742,
  16847393744, 17165994241, 17483875233, 17801036720, 18117478701, 18433201177, 18748204148, 19062487613, 19376051573, 19688896028,
  20001020977, 20312426421, 20623112360, 20933078793, 21242325721, 21550853143, 21858661060, 22165749471, 22472118377, 22777767777,
  23082697672, 23386908061, 23690398945, 23993170323, 24295222196, 24596554563, 24897167425, 25197060781, 25496234632, 25794688977,
  26092423817, 26389439151, 26685734980, 26981311304, 27276168122, 27570305435, 27863723242, 28156421544, 28448400341, 28739659632,
  29030199418, 29320019699, 29609120474, 29897501744, 30185163509, 30472105769, 30758328524, 31043831774, 31328615519, 31612679759,
  31896024494, 32178649724, 32460555449, 32741741669, 33022208384, 33301955594, 33580983300, 33859291501, 34136880197, 34413749389,
  34689899076, 34965329259, 35240039937, 35514031111, 35787302781, 36059854946, 36331687607, 36602800764, 36873194416, 37142868564,
  37411823208, 37680058348, 37947573984, 38214370116, 38480446743, 38745803866, 39010441485, 39274359600, 39537558211, 39800037318,
  40061796921, 40322837020, 40583157615, 40842758706, 41101640293, 41359802375, 41617244953, 41873968027, 42129971597, 42385255663,
  42639820224, 42893665281, 43146790833, 43399196881, 43650883424, 43901850463, 44152097997, 44401626027, 44650434552, 44898523572,
  45145893087, 45392543097, 45638473602, 45883684602, 46128176096, 46371948085, 46615000568, 46857333546, 47098947018, 47339840984,
  47580015444, 47819470399, 48058205847, 48296221789, 48533518225, 48770095155, 49005952578, 49241090495, 49475508905, 49709207808,
  49942187205, 50174447095, 50405987478, 50636808354, 50866909723, 51096291584, 51324953938, 51552896785, 51780120124, 52006623956,
  52232408281, 52457473098, 52681818408, 52905444210, 53128350505, 53350537292, 53572004571, 53792752343, 54012780608, 54232089365,
  54450678615, 54668548357, 54885698592, 55102129320, 55317840541, 55532832255, 55747104462, 55960657162, 56173490355, 56385604042,
  56596998223, 56807672897, 57017628065, 57226863728, 57435379885, 57643176537, 57850253683, 58056611324, 58262249461, 58467168093,
  58671367221, 58874846845, 59077606965, 59279647582, 59480968695, 59681570305, 59881452413, 60080615018, 60279058121, 60476781722,
  60673785821, 60870070419, 61065635516, 61260481112, 61454607207, 61648013802, 61840700896, 62032668490, 62223916584, 62414445179,
  62604254274, 62793343870, 62981713966, 63169364563, 63356295661, 63542507260, 63727999360, 63912771961, 64096825062, 64280158664,
  64462772767, 64644667371, 64825842476, 65006298081, 65186034186, 65365050792, 65543347898, 65720925504, 65897783609, 66073922213,
  66249341316, 66424040918, 66598021018, 66771281616, 66943822712, 67115644305, 67286746395, 67457128981, 67626792063, 67795735641,
  67963959714, 68131464281, 68298249342, 68464314897, 68629660944, 68794287484, 68958194516, 69121382039, 69283850053, 69445598557,
  69606627550, 69766937032, 69926527003, 70085397462, 70243548408, 70400979841, 70557691761, 70713684167, 70868957058, 71023510434,
  71177344294, 71330458638, 71482853466, 71634528777, 71785484571, 71935720848, 72085237607, 72234034848, 72382112571, 72529470775,
  72676109461, 72822028628, 72967228276, 73111708405, 73255469015, 73398510107, 73540831680, 73682433734, 73823316270, 73963479288,
  74102922788, 74241646771, 74379651237, 74516936187, 74653501621, 74789347539, 74924473943, 75058880833, 75192568210, 75325536074,
  75457784427, 75589313269, 75720122601, 75850212425, 75979582741, 76108233551, 76236164855, 76363376655, 76489868953, 76615641749,
  76740695045, 76865028843, 76988643143, 77111537948, 77233713258, 77355169076, 77475905403, 77595922240, 77715219589, 77833797451,
  77951655828, 78068794722, 78185214134, 78300914065, 78415894517, 78530155492, 78643696990, 78756519013, 78868621562, 78980004639,
  79090668244, 79200612378, 79309837042, 79418342237, 79526127963, 79633194221, 79739541010, 79845168331, 79950076184, 80054264568,
  80157733483, 80260482929, 80362512904, 80463823408, 80564414440, 80664285998, 80763438081, 80861870687, 80959583814, 81056577461,
  81152851626, 81248406306, 81343241499, 81437357203, 81530753415, 81623430133, 81715387353, 81806625073, 81897143290, 81986942001,
  82076021203, 82164380892, 82252021066, 82338941721, 82425142854, 82510624462, 82595386541, 82679429088, 82762752100, 82845355574,
  82927239506, 83008403893, 83088848732, 83168574020, 83247579754, 83325865931, 83403432549, 83480279604, 83556407094, 83631815017,
  83706503371, 83780472153, 83853721361, 83926250994, 83998061050, 84069151527, 84139522425, 84209173742, 84278105477, 84346317630,
  84413810201, 84480583189, 84546636595, 84611970419, 84676584662, 84740479325, 84803654408, 84866109914, 84927845843, 84988862198,
  85049158982, 85108736196, 85167593844, 85225731929, 85283150454, 85339849423, 85395828839, 85451088707, 85505629032, 85559449818,
  85612551070, 85664932794, 85716594995, 85767537679, 85817760851, 85867264519, 85916048688, 85964113366, 86011458559, 86058084275,
  86103990520, 86149177302, 86193644629, 86237392508, 86280420948, 86322729956, 86364319540, 86405189708, 86445340469, 86484771830,
  86523483799, 86561476385, 86598749595, 86635303438, 86671137921, 86706253051, 86740648836, 86774325284, 86807282401, 86839520193,
  86871038667, 86901837829, 86931917684, 86961278237, 86989919492, 87017841453, 87045044123, 87071527505, 87097291601, 87122336411,
  87146661935, 87170268172, 87193155120, 87215322776, 87236771135, 87257500192, 87277509939, 87296800368, 87315371469, 87333223229,
  87350355635, 87366768672, 87382462323, 87397436571, 87411691397, 87425226782, 87438042706, 87450139147, 87461516084, 87472173496,
  87482111360, 87491329653, 87499828354, 87507607439, 87514666887, 87521006675, 87526626781, 87531527184, 87535707863, 87539168797,
  87541909966, 87543931351, 87545232933, 87545814694, 87545676618, 87544818688, 87543240889, 87540943207, 87537925630, 87534188145,
  87529730742, 87524553411, 87518656144, 87512038934, 87504701775, 87496644663, 87487867595, 87478370569, 87468153585, 87457216644,
  87445559748, 87433182902, 87420086111, 87406269382, 87391732724, 87376476147, 87360499662, 87343803283, 87326387025, 87308250903,
  87289394936, 87269819142, 87249523542, 87228508158, 87206773013, 87184318132, 87161143540, 87137249265, 87112635334, 87087301778,
  87061248626, 87034475911, 87006983665, 86978771921, 86949840714, 86920190080, 86889820054, 86858730673, 86826921975, 86794393998,
  86761146780, 86727180361, 86692494780, 86657090076, 86620966289, 86584123460, 86546561628, 86508280833, 86469281114, 86429562511,
  86389125063, 86347968808, 86306093784, 86263500028, 86220187577, 86176156465, 86131406727, 86085938396, 86039751503, 85992846078,
  85945222149, 85896879743, 85847818885, 85798039597, 85747541899, 85696325809, 85644391342, 85591738510, 85538367322, 85484277784,
  85429469899, 85373943665, 85317699078, 85260736129, 85203054805, 85144655088, 85085536955, 85025700378, 84965145324, 84903871755,
  84841879625, 84779168884, 84715739474, 84651591330, 84586724380, 84521138544, 84454833733, 84387809851, 84320066791, 84251604437,
  84182422663, 84112521332, 84041900295, 83970559390, 83898498443, 83825717266, 83752215654, 83677993387, 83603050226, 83527385952,
  83451000362, 83373893272, 83296064513, 83217513933, 83138241395, 83058246783, 82977529992, 82896090931, 82813929524, 82731045709,
  82647439437, 82563110673, 82478059395, 82392285593, 82305789269, 82218570436, 82130629120, 82041965356, 81952579192, 81862470684,
  81771639898, 81680086910, 81587811806, 81494814679, 81401095631, 81306654772, 81211492219, 81115608097, 81019002538, 80921675681,
  80823627670, 80724858655, 80625368792, 80525158243, 80424227172, 80322575750, 80220204152, 80117112555, 80013301141, 79908770099,
  79803519632, 79697549943, 79590861236, 79483453717, 79375327592, 79266483067, 79156920349, 79046639642, 78935641156, 78823925099,
  78711491677, 78598341093, 78484473548, 78369889240, 78254588364, 78138571111, 78021837668, 77904388218, 77786222939, 77667342005,
  77547745584, 77427433838, 77306406923, 77184664990, 77062208184, 76939036644, 76815150501, 76690549878, 76565234888, 76439205635,
  76312462215, 76185004713, 76056833202, 75927947746, 75798348396, 75668035193, 75537008163, 75405267322, 75272812669, 75139644193,
  75005761869, 74871165653, 74735855488, 74599831300, 74463092996, 74325640469, 74187473590, 74048592215, 73908996177, 73768685290,
  73627659348, 73485918121, 73343461357, 73200288781, 73056400093, 72911794967, 72766473051, 72620433966, 72473677303, 72326202624,
  72178009462, 72029097316, 71879465653, 71729113903, 71578041460, 71426247679, 71273731875, 71120493322, 70966531249, 70811844838,
  70656433224, 70500295490, 70343430665, 70185837721, 70027515569, 69868463055, 69708678956, 69548161976, 69386910741, 69224923792,
  69062199577, 68898736445, 68734532636, 68569586267, 68403895322, 68237457631, 68070270850, 67902332425, 67733644478, 67564209177,
  67394028570, 67223104544, 67051439031, 66879033927, 66705891811, 66532013901, 66357402024, 66182057969, 66005983489, 65829180297,
  65651650072, 65473394453, 65294415043, 65114713362, 64934290937, 64753149259, 64571289781, 64388713917, 64205423044, 64021418452,
  63836701443, 63651273279, 63465135185, 63278288346, 63090733859, 62902472832, 62713506334, 62523835395, 62333461005, 62142384115,
  61950605635, 61758126436, 61564947294, 61371069000, 61176492301, 60981217905, 60785246478, 60588578644, 60391215660, 60193159299,
  59994409925, 59794967974, 59594833723, 59394007404, 59192489322, 58990279618, 58787378387, 58583786409, 58379503680, 58174530148,
  57968865713, 57762510227, 57555463492, 57347725260, 57139295365, 56930173456, 56720359129, 56509851929, 56298651483, 56086757225,
  55874168533, 55660884873, 55446905507, 55232230081, 55016857883, 54800787990, 54584019417, 54366551114, 54148381967, 53929510955,
  53709936828, 53489658267, 53268673881, 53046982207, 52824581879, 52601471280, 52377648716, 52153112410, 51927860768, 51701891982,
  51475203756, 51247794124, 51019660931, 50790801753, 50561214383, 50330896170, 50099844754, 49868057222, 49635530845, 49402262696,
  49168249708, 48933488717, 48697976395, 48461709245, 48224683651, 47986895842, 47748341890, 47509017712, 47268919010, 47028041486,
  46786380451, 46543931007, 46300688036, 46056646183, 45811799841, 45566143141, 45319669923, 45072373725, 44824247756, 44575284958,
  44325477774, 44074818231, 43823297901, 43570907855, 43317638612, 43063480084, 42808421503, 42552451370, 42295557269, 42037725792,
  41778942389, 41519191164, 41258454630, 40996713346, 40733945467, 40470126084, 40205225499, 39939849266, 39674005307, 39407680243,
  39140855089, 38873537788, 38605725458, 38337508795, 38068713498, 37799419854, 37529624850, 37259325434, 36988518510, 36717200941,
  36445369544, 36173021094, 35900146415, 35626748095, 35352822765, 35078367009, 34803377359, 34527850295, 34251776056, 33975157214,
  33697990087, 33420270951, 33141995996, 32863154901, 32583750225, 32303778004, 32023234182, 31742114652, 31460415237, 31178131695,
  30895259709, 30611787965, 30327718937, 30043048086, 29757770793, 29471882358, 29185378000, 28898340625, 28610838611, 28322690620,
  28033906264, 27744465264, 27454362119, 27163606617, 26872177670, 26580069485, 26287371178, 25993981557, 25699894441, 25405103554,
  25109602458, 24813384598, 24516443296, 24218788850, 23920397098, 23621260918, 23321372994, 23020743881, 22719347898, 22417177256,
  22114242663, 21810517181, 21506050003, 21200794269, 20894721725, 20587823365, 20280089911, 19971511867, 19662100343, 19351824428,
  19040673840, 18728638039, 18415706144, 18101889467, 17787153993, 17471487867, 17154878900, 16837348834, 16518868519, 16199372572,
  15878901541, 15557428954, 15234917696, 14911393626, 14586796584, 14261161994, 13934415461, 13606578185, 13277621375, 12947524209,
  12616270776, 12283836803, 11950196813, 11615331908, 11279218454, 10941831952, 10603148677, 10263136318, 9921790839, 9579056909,
  9234902699, 8889294650, 8542197029, 8193571642, 7843378708, 7491574672, 7138114109, 6782947680, 6426033939, 6067301022,
  5706687131, 5344125237, 4979541818, 4612856185, 4243979912, 3872814439, 3499254204, 3123168114, 2744415203, 2362833369,
  1978233026, 1590391653, 1199037590, 803839058, 404375592, 0]

private def eVec130 : List Nat :=
[0, 3926273, 7849023, 11768213, 15683806, 19595765, 23504051, 27408628, 31309460, 35206508,
  39099735, 42989106, 46874582, 50756128, 54633706, 58507280, 62376814, 66242270, 70103613, 73960806,
  77813813, 81662598, 85507124, 89347356, 93183258, 97014794, 100841927, 104664623, 108482846, 112296560,
  116105730, 119910319, 123710294, 127505619, 131296258, 135082176, 138863339, 142639712, 146411259, 150177946,
  153939738, 157696601, 161448501, 165195402, 168937270, 172674071, 176405772, 180132337, 183853732, 187569925,
  191280881, 194986566, 198686946, 202381989, 206071660, 209755925, 213434753, 217108109, 220775960, 224438273,
  228095015, 231746154, 235391656, 239031489, 242665620, 246294016, 249916645, 253533475, 257144473, 260749607,
  264348845, 267942155, 271529506, 275110864, 278686199, 282255478, 285818671, 289375745, 292926670, 296471414,
  300009945, 303542233, 307068247, 310587956, 314101328, 317608333, 321108941, 324603121, 328090842, 331572075,
  335046788, 338514951, 341976536, 345431510, 348879846, 352321512, 355756479, 359184717, 362606198, 366020891,
  369428767, 372829798, 376223953, 379611204, 382991521, 386364877, 389731242, 393090588, 396442886, 399788107,
  403126224, 406457208, 409781031, 413097664, 416407080, 419709252, 423004150, 426291748, 429572019, 432844934,
  436110466, 439368588, 442619273, 445862493, 449098223, 452326434, 455547101, 458760196, 461965693, 465163566,
  468353788, 471536333, 474711175, 477878288, 481037646, 484189223, 487332993, 490468931, 493597011, 496717208,
  499829496, 502933851, 506030247, 509118659, 512199063, 515271433, 518335745, 521391974, 524440096, 527480087,
  530511921, 533535576, 536551027, 539558250, 542557221, 545547917, 548530313, 551504387, 554470115, 557427473,
  560376439, 563316990, 566249102, 569172752, 572087918, 574994578, 577892708, 580782286, 583663290, 586535697,
  589399487, 592254635, 595101122, 597938924, 600768020, 603588389, 606400009, 609202859, 611996917, 614782163,
  617558575, 620326133, 623084816, 625834602, 628575472, 631307405, 634030381, 636744379, 639449380, 642145362,
  644832307, 647510195, 650179005, 652838719, 655489317, 658130779, 660763086, 663386219, 666000160, 668604888,
  671200387, 673786635, 676363616, 678931311, 681489701, 684038768, 686578494, 689108861, 691629852, 694141447,
  696643630, 699136384, 701619690, 704093531, 706557891, 709012751, 711458096, 713893908, 716320170, 718736866,
  721143979, 723541493, 725929392, 728307659, 730676278, 733035234, 735384510, 737724090, 740053960, 742374104,
  744684505, 746985150, 749276022, 751557107, 753828390, 756089855, 758341489, 760583277, 762815204, 765037256,
  767249418, 769451677, 771644018, 773826428, 775998892, 778161398, 780313931, 782456479, 784589027, 786711562,
  788824072, 790926544, 793018964, 795101320, 797173600, 799235790, 801287878, 803329853, 805361701, 807383412,
  809394972, 811396370, 813387594, 815368634, 817339476, 819300111, 821250526, 823190711, 825120654, 827040345,
  828949773, 830848927, 832737796, 834616371, 836484641, 838342595, 840190224, 842027518, 843854466, 845671059,
  847477288, 849273143, 851058614, 852833693, 854598370, 856352635, 858096481, 859829898, 861552878, 863265412,
  864967491, 866659108, 868340253, 870010920, 871671099, 873320783, 874959965, 876588636, 878206789, 879814417,
  881411512, 882998068, 884574076, 886139531, 887694424, 889238751, 890772503, 892295675, 893808259, 895310251,
  896801643, 898282430, 899752606, 901212164, 902661100, 904099407, 905527081, 906944115, 908350505, 909746246,
  911131332, 912505758, 913869521, 915222614, 916565035, 917896777, 919217838, 920528212, 921827896, 923116886,
  924395177, 925662767, 926919651, 928165826, 929401289, 930626036, 931840063, 933043369, 934235951, 935417804,
  936588927, 937749317, 938898971, 940037887, 941166064, 942283498, 943390187, 944486130, 945571325, 946645770,
  947709464, 948762404, 949804591, 950836021, 951856695, 952866612, 953865769, 954854167, 955831805, 956798682,
  957754798, 958700152, 959634745, 960558575, 961471643, 962373949, 963265494, 964146276, 965016298, 965875559,
  966724061, 967561803, 968388786, 969205013, 970010483, 970805197, 971589159, 972362367, 973124825, 973876533,
  974617494, 975347710, 976067181, 976775911, 977473902, 978161155, 978837673, 979503460, 980158516, 980802846,
  981436452, 982059336, 982671502, 983272954, 983863694, 984443726, 985013053, 985571678, 986119607, 986656842,
  987183387, 987699246, 988204424, 988698925, 989182753, 989655912, 990118408, 990570245, 991011427, 991441960,
  991861848, 992271097, 992669712, 993057698, 993435061, 993801806, 994157939, 994503466, 994838392, 995162723,
  995476466, 995779627, 996072211, 996354226, 996625677, 996886572, 997136918, 997376719, 997605985, 997824722,
  998032936, 998230636, 998417828, 998594519, 998760718, 998916432, 999061669, 999196436, 999320742, 999434593,
  999538000, 999630969, 999713509, 999785629, 999847337, 999898641, 999939551, 999970074, 999990221, 1000000000,
  999999420, 999988490, 999967220, 999935619, 999893696, 999841462, 999778925, 999706095, 999622983, 999529598,
  999425951, 999312051, 999187909, 999053535, 998908939, 998754132, 998589125, 998413928, 998228553, 998033009,
  997827308, 997611460, 997385478, 997149372, 996903154, 996646835, 996380426, 996103939, 995817387, 995520779,
  995214130, 994897449, 994570751, 994234046, 993887347, 993530667, 993164017, 992787411, 992400860, 992004379,
  991597979, 991181674, 990755477, 990319400, 989873457, 989417662, 988952027, 988476567, 987991295, 987496224,
  986991369, 986476743, 985952361, 985418236, 984874382, 984320815, 983757548, 983184595, 982601973, 982009694,
  981407774, 980796228, 980175070, 979544316, 978903981, 978254079, 977594628, 976925640, 976247133, 975559122,
  974861623, 974154650, 973438221, 972712350, 971977055, 971232351, 970478254, 969714781, 968941948, 968159771,
  967368267, 966567453, 965757345, 964937960, 964109315, 963271427, 962424313, 961567990, 960702475, 959827785,
  958943939, 958050952, 957148843, 956237630, 955317329, 954387959, 953449538, 952502082, 951545611, 950580142,
  949605693, 948622283, 947629930, 946628651, 945618465, 944599392, 943571448, 942534653, 941489026, 940434584,
  939371347, 938299334, 937218563, 936129054, 935030824, 933923894, 932808283, 931684009, 930551092, 929409552,
  928259406, 927100676, 925933380, 924757537, 923573168, 922380292, 921178928, 919969097, 918750817, 917524109,
  916288993, 915045489, 913793616, 912533394, 911264844, 909987985, 908702839, 907409423, 906107760, 904797869,
  903479771, 902153486, 900819033, 899476435, 898125710, 896766880, 895399964, 894024985, 892641961, 891250915,
  889851866, 888444835, 887029845, 885606916, 884176070, 882737329, 881290713, 879836246, 878373948, 876903843,
  875425953, 873940299, 872446904, 870945792, 869436984, 867920504, 866396375, 864864619, 863325259, 861778320,
  860223824, 858661794, 857092255, 855515229, 853930741, 852338813, 850739471, 849132738, 847518637, 845897194,
  844268431, 842632374, 840989045, 839338471, 837680674, 836015680, 834343513, 832664197, 830977757, 829284217,
  827583603, 825875938, 824161248, 822439557, 820710890, 818975272, 817232727, 815483281, 813726959, 811963785,
  810193784, 808416982, 806633403, 804843073, 803046016, 801242257, 799431822, 797614735, 795791022, 793960708,
  792123817, 790280376, 788430408, 786573940, 784710995, 782841600, 780965780, 779083559, 777194962, 775300016,
  773398744, 771491171, 769577324, 767657226, 765730904, 763798381, 761859683, 759914835, 757963862, 756006789,
  754043640, 752074441, 750099216, 748117991, 746130790, 744137637, 742138559, 740133578, 738122721, 736106011,
  734083474, 732055134, 730021016, 727981143, 725935541, 723884235, 721827248, 719764604, 717696330, 715622447,
  713542982, 711457957, 709367398, 707271329, 705169772, 703062754, 700950297, 698832426, 696709164, 694580535,
  692446564, 690307273, 688162687, 686012830, 683857724, 681697395, 679531864, 677361155, 675185293, 673004300,
  670818199, 668627014, 666430769, 664229485, 662023187, 659811897, 657595639, 655374434, 653148322, 650917339,
  648681524, 646440914, 644195545, 641945455, 639690678, 637431252, 635167213, 632898595, 630625434, 628347764,
  626065622, 623779040, 621488054, 619192696, 616893001, 614589002, 612280732, 609968224, 607651511, 605330625,
  603005597, 600676461, 598343246, 596005986, 593664711, 591319451, 588970238, 586617102, 584260072, 581899180,
  579534455, 577165926, 574793622, 572417573, 570037807, 567654353, 565267239, 562876494, 560482145, 558084220,
  555682747, 553277753, 550869264, 548457309, 546041913, 543623103, 541200905, 538775346, 536346450, 533914245,
  531478755, 529040005, 526598021, 524152828, 521704450, 519252911, 516798237, 514340450, 511879576, 509415637,
  506948658, 504478662, 502005672, 499529710, 497050801, 494568966, 492084228, 489596610, 487106133, 484612819,
  482116691, 479617770, 477116078, 474611635, 472104463, 469594584, 467082017, 464566783, 462048903, 459528398,
  457005287, 454479591, 451951330, 449420522, 446887188, 444351348, 441813020, 439272223, 436728977, 434183301,
  431635213, 429084731, 426531875, 423976662, 421419110, 418859238, 416297063, 413732604, 411165877, 408596900,
  406025690, 403452265, 400876642, 398298837, 395718867, 393136749, 390552500, 387966136, 385377672, 382787127,
  380194514, 377599850, 375003152, 372404434, 369803712, 367201002, 364596319, 361989678, 359381093, 356770581,
  354158156, 351543833, 348927625, 346309548, 343689617, 341067845, 338444247, 335820649, 333197051, 330573453,
  327949855, 325326257, 322702659, 320079061, 317455463, 314831865, 312208267, 309584669, 306961071, 304337473,
  301713875, 299090277, 296466679, 293843081, 291219483, 288595885, 285972287, 283348689, 280725091, 278101493,
  275477895, 272854296, 270230697, 267607098, 264983499, 262359900, 259736301, 257112702, 254489103, 251865504,
  249241905, 246618306, 243994707, 241371108, 238747509, 236123910, 233500311, 230876712, 228253113, 225629514,
  223005915, 220382316, 217758717, 215135118, 212511519, 209887920, 207264321, 204640722, 202017123, 199393524,
  196769925, 194146326, 191522727, 188899128, 186275529, 183651930, 181028331, 178404732, 175781133, 173157534,
  170533935, 167910336, 165286737, 162663138, 160039539, 157415940, 154792341, 152168742, 149545143, 146921544,
  144297945, 141674346, 139050747, 136427148, 133803549, 131179950, 128556351, 125932752, 123309153, 120685554,
  118061955, 115438356, 112814757, 110191158, 107567559, 104943960, 102320361, 99696762, 97073163, 94449564,
  91825965, 89202366, 86578767, 83955168, 81331569, 78707970, 76084371, 73460772, 70837173, 68213574,
  65589975, 62966376, 60342777, 57719178, 55095579, 52471980, 49848381, 47224782, 44601183, 41977584,
  39353985, 36730386, 34106787, 31483188, 28859589, 26235990, 23612391, 20988792, 18365193, 15741594,
  13117995, 10494396, 7870797, 5247198, 2623599, 0]

private def u130 : List Nat :=
[0, 354575747, 708431988, 1061568724, 1413985955, 1765683681, 2116661902, 2466920618, 2816459829, 3165279535,
  3513379737, 3860760434, 4207421626, 4553363313, 4898585495, 5243088172, 5586871344, 5929935011, 6272279173, 6613903830,
  6954808982, 7294994630, 7634460773, 7973207411, 8311234544, 8648542172, 8985130295, 9320998913, 9656148026, 9990577634,
  10324287737, 10657278335, 10989549428, 11321101016, 11651933099, 11982045677, 12311438750, 12640112318, 12968066381, 13295300939,
  13621815992, 13947611540, 14272687583, 14597044121, 14920681154, 15243598682, 15565796705, 15887275223, 16208034236, 16528073743,
  16847393745, 17165994242, 17483875234, 17801036722, 18117478703, 18433201179, 18748204150, 19062487615, 19376051575, 19688896030,
  20001020979, 20312426423, 20623112362, 20933078795, 21242325723, 21550853145, 21858661062, 22165749473, 22472118379, 22777767779,
  23082697674, 23386908063, 23690398947, 23993170325, 24295222198, 24596554565, 24897167427, 25197060783, 25496234634, 25794688979,
  26092423819, 26389439153, 26685734982, 26981311306, 27276168124, 27570305437, 27863723244, 28156421546, 28448400343, 28739659634,
  29030199420, 29320019701, 29609120476, 29897501746, 30185163511, 30472105771, 30758328526, 31043831776, 31328615521, 31612679761,
  31896024496, 32178649726, 32460555451, 32741741671, 33022208386, 33301955596, 33580983302, 33859291503, 34136880199, 34413749391,
  34689899079, 34965329262, 35240039940, 35514031114, 35787302784, 36059854949, 36331687610, 36602800767, 36873194419, 37142868567,
  37411823211, 37680058351, 37947573987, 38214370119, 38480446746, 38745803869, 39010441488, 39274359603, 39537558214, 39800037321,
  40061796924, 40322837023, 40583157618, 40842758709, 41101640296, 41359802378, 41617244956, 41873968030, 42129971600, 42385255666,
  42639820227, 42893665284, 43146790836, 43399196884, 43650883427, 43901850466, 44152098000, 44401626030, 44650434555, 44898523575,
  45145893090, 45392543100, 45638473605, 45883684605, 46128176099, 46371948088, 46615000571, 46857333549, 47098947021, 47339840987,
  47580015447, 47819470402, 48058205850, 48296221792, 48533518228, 48770095158, 49005952581, 49241090498, 49475508908, 49709207811,
  49942187208, 50174447098, 50405987481, 50636808357, 50866909727, 51096291588, 51324953942, 51552896789, 51780120128, 52006623960,
  52232408285, 52457473102, 52681818412, 52905444214, 53128350509, 53350537296, 53572004575, 53792752347, 54012780612, 54232089369,
  54450678619, 54668548361, 54885698596, 55102129324, 55317840545, 55532832259, 55747104466, 55960657166, 56173490359, 56385604046,
  56596998227, 56807672901, 57017628069, 57226863732, 57435379889, 57643176541, 57850253687, 58056611328, 58262249465, 58467168097,
  58671367225, 58874846849, 59077606969, 59279647586, 59480968699, 59681570309, 59881452417, 60080615022, 60279058125, 60476781726,
  60673785825, 60870070423, 61065635520, 61260481116, 61454607211, 61648013806, 61840700900, 62032668494, 62223916588, 62414445183,
  62604254278, 62793343874, 62981713970, 63169364567, 63356295665, 63542507264, 63727999364, 63912771965, 64096825066, 64280158668,
  64462772771, 64644667375, 64825842480, 65006298085, 65186034190, 65365050796, 65543347902, 65720925508, 65897783613, 66073922217,
  66249341320, 66424040922, 66598021022, 66771281620, 66943822716, 67115644309, 67286746400, 67457128986, 67626792068, 67795735646,
  67963959719, 68131464286, 68298249347, 68464314902, 68629660949, 68794287489, 68958194521, 69121382044, 69283850058, 69445598562,
  69606627555, 69766937037, 69926527008, 70085397467, 70243548413, 70400979846, 70557691766, 70713684172, 70868957063, 71023510439,
  71177344299, 71330458643, 71482853471, 71634528782, 71785484576, 71935720853, 72085237612, 72234034853, 72382112576, 72529470780,
  72676109466, 72822028633, 72967228281, 73111708410, 73255469020, 73398510112, 73540831685, 73682433739, 73823316275, 73963479293,
  74102922793, 74241646776, 74379651242, 74516936192, 74653501626, 74789347544, 74924473948, 75058880838, 75192568215, 75325536079,
  75457784432, 75589313274, 75720122606, 75850212430, 75979582746, 76108233556, 76236164860, 76363376660, 76489868958, 76615641754,
  76740695050, 76865028848, 76988643148, 77111537953, 77233713263, 77355169081, 77475905408, 77595922245, 77715219594, 77833797456,
  77951655833, 78068794727, 78185214139, 78300914070, 78415894522, 78530155497, 78643696995, 78756519018, 78868621567, 78980004644,
  79090668249, 79200612383, 79309837047, 79418342242, 79526127968, 79633194226, 79739541015, 79845168336, 79950076189, 80054264573,
  80157733488, 80260482934, 80362512909, 80463823413, 80564414445, 80664286003, 80763438086, 80861870692, 80959583819, 81056577466,
  81152851631, 81248406311, 81343241504, 81437357208, 81530753420, 81623430138, 81715387358, 81806625078, 81897143295, 81986942006,
  82076021208, 82164380897, 82252021071, 82338941726, 82425142859, 82510624467, 82595386546, 82679429093, 82762752105, 82845355579,
  82927239511, 83008403898, 83088848737, 83168574025, 83247579759, 83325865936, 83403432554, 83480279609, 83556407099, 83631815022,
  83706503376, 83780472158, 83853721366, 83926250999, 83998061055, 84069151532, 84139522430, 84209173747, 84278105482, 84346317635,
  84413810206, 84480583194, 84546636600, 84611970424, 84676584667, 84740479330, 84803654413, 84866109919, 84927845848, 84988862203,
  85049158987, 85108736201, 85167593849, 85225731934, 85283150459, 85339849428, 85395828844, 85451088712, 85505629037, 85559449823,
  85612551075, 85664932799, 85716595000, 85767537684, 85817760856, 85867264524, 85916048693, 85964113371, 86011458564, 86058084280,
  86103990525, 86149177307, 86193644634, 86237392513, 86280420953, 86322729961, 86364319545, 86405189713, 86445340474, 86484771835,
  86523483804, 86561476390, 86598749600, 86635303443, 86671137926, 86706253056, 86740648841, 86774325289, 86807282406, 86839520198,
  86871038672, 86901837834, 86931917689, 86961278242, 86989919497, 87017841458, 87045044128, 87071527510, 87097291606, 87122336416,
  87146661940, 87170268177, 87193155125, 87215322781, 87236771140, 87257500197, 87277509944, 87296800373, 87315371474, 87333223234,
  87350355640, 87366768677, 87382462328, 87397436576, 87411691402, 87425226787, 87438042711, 87450139152, 87461516089, 87472173501,
  87482111365, 87491329658, 87499828359, 87507607444, 87514666892, 87521006680, 87526626786, 87531527189, 87535707868, 87539168802,
  87541909971, 87543931356, 87545232938, 87545814699, 87545676623, 87544818693, 87543240894, 87540943212, 87537925635, 87534188150,
  87529730747, 87524553416, 87518656149, 87512038939, 87504701780, 87496644668, 87487867600, 87478370574, 87468153590, 87457216649,
  87445559753, 87433182907, 87420086116, 87406269387, 87391732729, 87376476152, 87360499667, 87343803288, 87326387030, 87308250908,
  87289394941, 87269819147, 87249523547, 87228508163, 87206773018, 87184318137, 87161143545, 87137249270, 87112635339, 87087301783,
  87061248631, 87034475916, 87006983670, 86978771926, 86949840719, 86920190085, 86889820059, 86858730678, 86826921980, 86794394003,
  86761146785, 86727180366, 86692494785, 86657090081, 86620966294, 86584123465, 86546561633, 86508280838, 86469281119, 86429562516,
  86389125068, 86347968813, 86306093789, 86263500033, 86220187582, 86176156470, 86131406732, 86085938401, 86039751508, 85992846083,
  85945222154, 85896879748, 85847818890, 85798039602, 85747541904, 85696325814, 85644391347, 85591738515, 85538367327, 85484277789,
  85429469904, 85373943670, 85317699083, 85260736134, 85203054810, 85144655093, 85085536960, 85025700383, 84965145329, 84903871760,
  84841879630, 84779168889, 84715739479, 84651591335, 84586724385, 84521138549, 84454833738, 84387809856, 84320066796, 84251604442,
  84182422668, 84112521337, 84041900300, 83970559395, 83898498448, 83825717271, 83752215659, 83677993392, 83603050231, 83527385957,
  83451000367, 83373893277, 83296064518, 83217513938, 83138241400, 83058246788, 82977529997, 82896090936, 82813929529, 82731045714,
  82647439442, 82563110678, 82478059400, 82392285598, 82305789274, 82218570441, 82130629125, 82041965361, 81952579197, 81862470689,
  81771639903, 81680086915, 81587811811, 81494814684, 81401095636, 81306654777, 81211492224, 81115608102, 81019002543, 80921675686,
  80823627675, 80724858660, 80625368797, 80525158248, 80424227177, 80322575755, 80220204157, 80117112560, 80013301146, 79908770104,
  79803519637, 79697549948, 79590861241, 79483453722, 79375327597, 79266483072, 79156920354, 79046639647, 78935641161, 78823925104,
  78711491682, 78598341098, 78484473553, 78369889245, 78254588369, 78138571116, 78021837672, 77904388222, 77786222943, 77667342009,
  77547745588, 77427433842, 77306406927, 77184664994, 77062208188, 76939036648, 76815150505, 76690549882, 76565234892, 76439205639,
  76312462219, 76185004717, 76056833206, 75927947750, 75798348400, 75668035197, 75537008167, 75405267326, 75272812673, 75139644197,
  75005761873, 74871165657, 74735855492, 74599831304, 74463093000, 74325640473, 74187473594, 74048592219, 73908996181, 73768685294,
  73627659352, 73485918125, 73343461361, 73200288785, 73056400097, 72911794971, 72766473055, 72620433970, 72473677307, 72326202628,
  72178009466, 72029097320, 71879465657, 71729113907, 71578041464, 71426247683, 71273731879, 71120493326, 70966531253, 70811844842,
  70656433228, 70500295494, 70343430669, 70185837725, 70027515573, 69868463059, 69708678960, 69548161980, 69386910745, 69224923796,
  69062199581, 68898736449, 68734532640, 68569586271, 68403895326, 68237457635, 68070270854, 67902332429, 67733644482, 67564209181,
  67394028574, 67223104548, 67051439035, 66879033931, 66705891815, 66532013905, 66357402028, 66182057973, 66005983493, 65829180301,
  65651650076, 65473394457, 65294415047, 65114713366, 64934290941, 64753149263, 64571289785, 64388713921, 64205423048, 64021418456,
  63836701447, 63651273283, 63465135188, 63278288349, 63090733862, 62902472835, 62713506337, 62523835398, 62333461008, 62142384118,
  61950605638, 61758126439, 61564947297, 61371069003, 61176492304, 60981217908, 60785246481, 60588578647, 60391215663, 60193159302,
  59994409928, 59794967977, 59594833726, 59394007407, 59192489325, 58990279621, 58787378390, 58583786412, 58379503683, 58174530151,
  57968865716, 57762510230, 57555463495, 57347725263, 57139295368, 56930173459, 56720359132, 56509851932, 56298651486, 56086757228,
  55874168536, 55660884876, 55446905510, 55232230084, 55016857886, 54800787993, 54584019420, 54366551117, 54148381970, 53929510958,
  53709936831, 53489658270, 53268673884, 53046982210, 52824581882, 52601471283, 52377648719, 52153112413, 51927860771, 51701891985,
  51475203759, 51247794127, 51019660934, 50790801756, 50561214386, 50330896173, 50099844757, 49868057225, 49635530848, 49402262699,
  49168249711, 48933488720, 48697976398, 48461709248, 48224683654, 47986895845, 47748341893, 47509017715, 47268919013, 47028041489,
  46786380454, 46543931010, 46300688039, 46056646185, 45811799843, 45566143143, 45319669925, 45072373727, 44824247758, 44575284960,
  44325477776, 44074818233, 43823297903, 43570907857, 43317638614, 43063480086, 42808421505, 42552451372, 42295557271, 42037725794,
  41778942391, 41519191166, 41258454632, 40996713348, 40733945469, 40470126086, 40205225501, 39939849268, 39674005309, 39407680245,
  39140855091, 38873537790, 38605725460, 38337508797, 38068713500, 37799419856, 37529624852, 37259325436, 36988518512, 36717200943,
  36445369546, 36173021096, 35900146417, 35626748097, 35352822767, 35078367011, 34803377361, 34527850297, 34251776058, 33975157216,
  33697990089, 33420270953, 33141995998, 32863154903, 32583750227, 32303778006, 32023234184, 31742114654, 31460415239, 31178131697,
  30895259711, 30611787967, 30327718939, 30043048088, 29757770795, 29471882360, 29185378002, 28898340627, 28610838613, 28322690622,
  28033906266, 27744465266, 27454362121, 27163606619, 26872177672, 26580069487, 26287371180, 25993981559, 25699894443, 25405103555,
  25109602459, 24813384599, 24516443297, 24218788851, 23920397099, 23621260919, 23321372995, 23020743882, 22719347899, 22417177257,
  22114242664, 21810517182, 21506050004, 21200794270, 20894721726, 20587823366, 20280089912, 19971511868, 19662100344, 19351824429,
  19040673841, 18728638040, 18415706145, 18101889468, 17787153994, 17471487868, 17154878901, 16837348835, 16518868520, 16199372573,
  15878901542, 15557428955, 15234917697, 14911393627, 14586796585, 14261161995, 13934415462, 13606578186, 13277621376, 12947524210,
  12616270777, 12283836804, 11950196814, 11615331909, 11279218455, 10941831953, 10603148678, 10263136319, 9921790840, 9579056910,
  9234902700, 8889294651, 8542197030, 8193571643, 7843378709, 7491574673, 7138114110, 6782947681, 6426033940, 6067301023,
  5706687132, 5344125238, 4979541819, 4612856186, 4243979913, 3872814440, 3499254205, 3123168115, 2744415204, 2362833370,
  1978233027, 1590391654, 1199037591, 803839059, 404375593, 0]

private def c169_out : List Nat :=
[0, 333026521, 665417107, 997171476, 1328289347, 1658770439, 1988614472, 2317821167, 2646390245, 2974321428,
  3301614438, 3628269000, 3954284837, 4279661674, 4604399237, 4928497252, 5251955445, 5574773545, 5896951279, 6218488377,
  6539384568, 6859639583, 7179253152, 7498225008, 7816554883, 8134242509, 8451287621, 8767689953, 9083449241, 9398565220,
  9713037627, 10026866199, 10340050674, 10652590790, 10964486287, 11275736905, 11586342385, 11896302468, 12205616896, 12514285411,
  12822307757, 13129683679, 13436412921, 13742495228, 14047930347, 14352718024, 14656858007, 14960350044, 15263193884, 15565389277,
  15866935973, 16167833723, 16468082278, 16767681391, 17066630815, 17364930303, 17662579610, 17959578491, 18255926701, 18551623997,
  18846670136, 19141064875, 19434807973, 19727899189, 20020338283, 20312125015, 20603259146, 20893740438, 21183568653, 21472743555,
  21761264907, 22049132474, 22336346021, 22622905314, 22908810119, 23194060203, 23478655335, 23762595282, 24045879814, 24328508701,
  24610481713, 24891798621, 25172459197, 25452463213, 25731810443, 26010500660, 26288533639, 26565909155, 26842626984, 27118686902,
  27394088686, 27668832114, 27942916964, 28216343016, 28489110049, 28761217843, 29032666180, 29303454841, 29573583608, 29843052264,
  30111860593, 30380008379, 30647495407, 30914321462, 31180486331, 31445989800, 31710831657, 31975011690, 32238529687, 32501385438,
  32763578732, 33025109360, 33285977114, 33546181785, 33805723165, 34064601048, 34322815227, 34580365497, 34837251652, 35093473488,
  35349030801, 35603923388, 35858151046, 36111713573, 36364610767, 36616842428, 36868408355, 37119308349, 37369542211, 37619109742,
  37868010745, 38116245022, 38363812377, 38610712614, 38856945537, 39102510951, 39347408663, 39591638478, 39835200204, 40078093648,
  40320318618, 40561874923, 40802762372, 41042980775, 41282529942, 41521409685, 41759619815, 41997160145, 42234030487, 42470230655,
  42705760463, 42940619725, 43174808257, 43408325875, 43641172394, 43873347632, 44104851406, 44335683535, 44565843837, 44795332131,
  45024148237, 45252291975, 45479763167, 45706561634, 45932687199, 46158139684, 46382918912, 46607024708, 46830456896, 47053215301,
  47275299748, 47496710064, 47717446076, 47937507611, 48156894497, 48375606563, 48593643638, 48811005551, 49027692133, 49243703215,
  49459038628, 49673698204, 49887681776, 50100989177, 50313620241, 50525574802, 50736852695, 50947453756, 51157377820, 51366624724,
  51575194306, 51783086403, 51990300853, 52196837495, 52402696169, 52607876715, 52812378973, 53016202784, 53219347991, 53421814435,
  53623601959, 53824710407, 54025139622, 54224889449, 54423959733, 54622350319, 54820061054, 55017091784, 55213442356, 55409112618,
  55604102418, 55798411605, 55992040028, 56184987536, 56377253980, 56568839211, 56759743080, 56949965439, 57139506140, 57328365036,
  57516541980, 57704036826, 57890849428, 58076979640, 58262427318, 58447192317, 58631274493, 58814673702, 58997389801, 59179422648,
  59360772100, 59541438015, 59721420251, 59900718668, 60079333124, 60257263480, 60434509595, 60611071330, 60786948546, 60962141105,
  61136648868, 61310471697, 61483609455, 61656062004, 61827829208, 61998910931, 62169307037, 62339017390, 62508041856, 62676380299,
  62844032586, 63010998583, 63177278157, 63342871174, 63507777502, 63671997009, 63835529564, 63998375035, 64160533292, 64322004204,
  64482787641, 64642883474, 64802291574, 64961011813, 65119044063, 65276388195, 65433044083, 65589011601, 65744290622, 65898881020,
  66052782670, 66205995448, 66358519230, 66510353891, 66661499309, 66811955361, 66961721925, 67110798879, 67259186102, 67406883473,
  67553890872, 67700208180, 67845835277, 67990772045, 68135018366, 68278574123, 68421439199, 68563613477, 68705096842, 68845889178,
  68985990371, 69125400306, 69264118870, 69402145949, 69539481431, 69676125204, 69812077157, 69947337179, 70081905159, 70215780987,
  70348964555, 70481455753, 70613254473, 70744360608, 70874774050, 71004494693, 71133522430, 71261857157, 71389498768, 71516447158,
  71642702224, 71768263861, 71893131967, 72017306440, 72140787177, 72263574077, 72385667038, 72507065960, 72627770743, 72747781287,
  72867097492, 72985719260, 73103646492, 73220879089, 73337416954, 73453259990, 73568408100, 73682861186, 73796619153, 73909681904,
  74022049343, 74133721375, 74244697905, 74354978837, 74464564077, 74573453529, 74681647100, 74789144694, 74895946218, 75002051577,
  75107460677, 75212173423, 75316189722, 75419509479, 75522132600, 75624058990, 75725288555, 75825821200, 75925656829, 76024795347,
  76123236659, 76220980668, 76318027278, 76414376391, 76510027910, 76604981737, 76699237774, 76792795923, 76885656086, 76977818164,
  77069282059, 77160047673, 77250114908, 77339483665, 77428153847, 77516125356, 77603398095, 77689971966, 77775846873, 77861022720,
  77945499411, 78029276851, 78112354944, 78194733597, 78276412715, 78357392206, 78437671977, 78517251936, 78596131993, 78674312056,
  78751792037, 78828571846, 78904651395, 78980030597, 79054709366, 79128687616, 79201965263, 79274542222, 79346418411, 79417593748,
  79488068151, 79557841541, 79626913838, 79695284964, 79762954842, 79829923396, 79896190550, 79961756231, 80026620365, 80090782880,
  80154243705, 80217002770, 80279060006, 80340415344, 80401068718, 80461020061, 80520269309, 80578816397, 80636661262, 80693803841,
  80750244074, 80805981899, 80861017258, 80915350091, 80968980340, 81021907949, 81074132861, 81125655021, 81176474373, 81226590864,
  81276004441, 81324715050, 81372722640, 81420027159, 81466628557, 81512526783, 81557721787, 81602213519, 81646001931, 81689086974,
  81731468599, 81773146759, 81814121405, 81854392490, 81893959967, 81932823787, 81970983904, 82008440270, 82045192837, 82081241557,
  82116586382, 82151227264, 82185164154, 82218397003, 82250925762, 82282750380, 82313870806, 82344286989, 82373998876, 82403006414,
  82431309548, 82458908223, 82485802382, 82511991967, 82537476919, 82562257176, 82586332676, 82609703355, 82632369146, 82654329982,
  82675585792, 82696136503, 82715982040, 82735122326, 82753557280, 82771286819, 82788310856, 82804629302, 82820242063, 82835149043,
  82849350140, 82862845249, 82875634261, 82887717061, 82899093530, 82909763543, 82919726970, 82928983673, 82937533509, 82945376328,
  82952511971, 82958940271, 82964661075, 82969674243, 82973979653, 82977577195, 82980466770, 82982648291, 82984121684, 82984886885,
  82984943842, 82984292514, 82982932870, 82980864892, 82978088570, 82974603907, 82970410913, 82965509610, 82959900029, 82953582211,
  82946556205, 82938822071, 82930379877, 82921229699, 82911371622, 82900805740, 82889532157, 82877550984, 82864862340, 82851466351,
  82837363151, 82822552881, 82807035690, 82790811734, 82773881174, 82756244179, 82737900924, 82718851590, 82699096365, 82678635442,
  82657469020, 82635597304, 82613020505, 82589738839, 82565752526, 82541061792, 82515666868, 82489567991, 82462765400, 82435259340,
  82407050058, 82378137807, 82348522842, 82318205423, 82287185814, 82255464280, 82223041092, 82189916521, 82156090843, 82121564337,
  82086337283, 82050409964, 82013782665, 81976455673, 81938429277, 81899703768, 81860279438, 81820156581, 81779335492, 81737816466,
  81695599801, 81652685793, 81609074741, 81564766943, 81519762699, 81474062306, 81427666064, 81380574270, 81332787223, 81284305219,
  81235128556, 81185257531, 81134692449, 81083433610, 81031481314, 80978835859, 80925497539, 80871466648, 80816743475, 80761328308,
  80705221434, 80648423137, 80590933697, 80532753391, 80473882491, 80414321266, 80354069980, 80293128893, 80231498260, 80169178332,
  80106169354, 80042471567, 79978085205, 79913010498, 79847247670, 79780796937, 79713658513, 79645832605, 79577319413, 79508119130,
  79438231940, 79367658022, 79296397545, 79224450672, 79151817556, 79078498341, 79004493163, 78929802150, 78854425418, 78778363075,
  78701615217, 78624181933, 78546063299, 78467259381, 78387770232, 78307595894, 78226736396, 78145191756, 78062961977, 77980047050,
  77896446951, 77812161642, 77727191071, 77641535170, 77555193855, 77468167027, 77380454568, 77292056343, 77202972200, 77113201966,
  77022745451, 76931602444, 76839772713, 76747256004, 76654052041, 76560160525, 76465581130, 76370313507, 76274357279, 76177712042,
  76080377361, 75982352772, 75883637779, 75784231852, 75684134425, 75583344896, 75481862623, 75379686921, 75276817061, 75173252268,
  75068991715, 74964034521, 74858379746, 74752026386, 74644973369, 74537219544, 74428763676, 74319604435, 74209740379, 74099169935,
  73987894977, 73875917723, 73763240539, 73649865218, 73535793532, 73421027206, 73305567970, 73189417533, 73072577581, 72955049780,
  72836835749, 72717937112, 72598355471, 72478092407, 72357149480, 72235528203, 72113230039, 71990256485, 71866609071, 71742289196,
  71617298211, 71491637556, 71365308621, 71238312805, 71110651625, 70982326378, 70853338312, 70723688681, 70593378776, 70462409808,
  70330782967, 70198499421, 70065560317, 69931966779, 69797719940, 69662820912, 69527270754, 69391070503, 69254221204, 69116723882,
  68978579602, 68839789343, 68700353967, 68560274376, 68419551451, 68278186605, 68136180210, 67993533111, 67850246130, 67706320067,
  67561755698, 67416553777, 67270715033, 67124240173, 66977129845, 66829384708, 66681005398, 66531992526, 66382346680, 66232068423,
  66081158257, 65929616697, 65777444231, 65624641324, 65471208415, 65317145880, 65162454107, 65007133458, 64851184270, 64694606853,
  64537401490, 64379568438, 64221107927, 64062020117, 63902305184, 63741963275, 63580994508, 63419398974, 63257176734, 63094328339,
  62930854742, 62766755818, 62602031498, 62436681594, 62270705887, 62104104217, 61936876299, 61769021817, 61600540983, 61431433410,
  61261698676, 61091336324, 60920345862, 60748726763, 60576478461, 60403600457, 60230092110, 60055952742, 59881181635, 59705778137,
  59529741449, 59353070730, 59175765208, 58997823955, 58819246340, 58640031458, 58460178243, 58279685581, 58098552311, 57916777221,
  57734359173, 57551296852, 57367588890, 57183233865, 56998230298, 56812576787, 56626271737, 56439313490, 56251700328, 56063430670,
  55874502773, 55684914517, 55494664034, 55303749311, 55112168126, 54919918424, 54726997806, 54533404096, 54339134690, 54144187127,
  53948558788, 53752246947, 53555248799, 53357561412, 53159181722, 52960106569, 52760332672, 52559856625, 52358674901, 52156783802,
  51954179628, 51750858374, 51546815869, 51342047768, 51136549540, 50930316454, 50723343571, 50515625724, 50307157506, 50097933250,
  49887947076, 49677192713, 49465663561, 49253352660, 49040252657, 48826355762, 48611653707, 48396137688, 48179798325, 47962625516,
  47744608381, 47525735140, 47305992956, 47085367741, 46863843872, 46641403834, 46418027684, 46193691387, 45968965549, 45743910009,
  45518552013, 45292797139, 45066643585, 44840085263, 44613124597, 44385759728, 44157988775, 43929809839, 43701216611, 43472211543,
  43242792675, 43012958024, 42782705589, 42552028825, 42320921101, 42089389461, 41857441031, 41625055199, 41392225108, 41158967304,
  40925274896, 40691150422, 40456615573, 40221634573, 39986200278, 39750315180, 39513986706, 39277202651, 39039960585, 38802258040,
  38564092538, 38325461559, 38086367657, 37846808284, 37606775686, 37366267207, 37125285435, 36883827681, 36641901866, 36399494607,
  36156586918, 35913186737, 35669291181, 35424990942, 35180111717, 34934733790, 34688854145, 34442469726, 34195577436, 33948174133,
  33700256632, 33451821704, 33202860170, 32953374615, 32703361666, 32452817904, 32201739857, 31950124002, 31697960574, 31445252141,
  31191995018, 30938185476, 30683819703, 30428887372, 30173391039, 29917326736, 29660690402, 29403477925, 29145685125, 28887307755,
  28628341494, 28368775022, 28108610809, 27847844311, 27586470904, 27324485883, 27061884461, 26798749539, 26535149490, 26270902969,
  26006019584, 25740479049, 25474275858, 25207419792, 24939889757, 24671679953, 24402879490, 24133387169, 23863196802, 23592302106,
  23320696636, 23048373829, 22775326999, 22501566437, 22227067971, 21951824472, 21675828615, 21399090946, 21121585776, 20843305305,
  20564260231, 20284423607, 20003844616, 19722476387, 19440290655, 19157278402, 18873430339, 18588736958, 18303209356, 18016816608,
  17729548420, 17441394238, 17152343166, 16862406501, 16571550213, 16279762430, 15987030947, 15693377488, 15398772884, 15103151734,
  14806554566, 14508954887, 14210315560, 13910662422, 13609935288, 13308169558, 13005290811, 12701320219, 12396228963, 12089996188,
  11782605953, 11474033950, 11164254666, 10853249165, 10540993772, 10227463944, 9912635911, 9596477312, 9278984058, 8960100761,
  8639795531, 8318034744, 7994782594, 7670000809, 7343649524, 7015685091, 6686061982, 6354730745, 6021649809, 5686747169,
  5349960868, 5011223700, 4670461937, 4327594655, 3982533152, 3635178541, 3285424871, 2933140571, 2578184078, 2220392522,
  1859575295, 1495508443, 1127918158, 756469079, 380733578, 0]

private def c170_m0 : List Nat :=
[0, 299889423, 599175759, 897858958, 1195938970, 1493415746, 1790289237, 2086559393, 2382226166, 2677289506,
  2971749364, 3265605691, 3558858439, 3851507559, 4143553003, 4434994722, 4725832668, 5016066793, 5305697049, 5594723389,
  5883145764, 6170964127, 6458178430, 6744788626, 7030794668, 7316196508, 7600994100, 7885187396, 8168776350, 8451760915,
  8734141045, 9015916693, 9297087813, 9577654359, 9857616285, 10136973545, 10415726093, 10693873883, 10971416870, 11248355009,
  11524688255, 11800416562, 12075539886, 12350058181, 12623971403, 12897279508, 13169982451, 13442080187, 13713572673, 13984459865,
  14254741718, 14524418189, 14793489235, 15061954812, 15329814877, 15597069387, 15863718298, 16129761568, 16395199155, 16660031015,
  16924257107, 17187877388, 17450891816, 17713300349, 17975102945, 18236299563, 18496890161, 18756874699, 19016253135, 19275025428,
  19533191537, 19790751421, 20047705041, 20304052355, 20559793324, 20814927908, 21069456067, 21323377761, 21576692951, 21829401597,
  22081503661, 22332999103, 22583887885, 22834169968, 23083845314, 23332913884, 23581375640, 23829230545, 24076478561, 24323119650,
  24569153774, 24814580897, 25059400982, 25303613992, 25547219890, 25790218639, 26032610204, 26274394548, 26515571635, 26756141430,
  26996103897, 27235459001, 27474206706, 27712346978, 27949879782, 28186805083, 28423122846, 28658833037, 28893935623, 29128430569,
  29362317841, 29595597406, 29828269231, 30060333282, 30291789527, 30522637932, 30752878465, 30982511093, 31211535784, 31439952506,
  31667761227, 31894961915, 32121554538, 32347539065, 32572915464, 32797683705, 33021843756, 33245395586, 33468339165, 33690674462,
  33912401447, 34133520089, 34354030359, 34573932226, 34793225661, 35011910634, 35229987115, 35447455075, 35664314484, 35880565314,
  36096207535, 36311241118, 36525666034, 36739482255, 36952689751, 37165288494, 37377278456, 37588659608, 37799431922, 38009595369,
  38219149921, 38428095550, 38636432229, 38844159929, 39051278622, 39257788280, 39463688876, 39668980382, 39873662770, 40077736013,
  40281200084, 40484054955, 40686300599, 40887936989, 41088964097, 41289381897, 41489190362, 41688389465, 41886979179, 42084959478,
  42282330335, 42479091724, 42675243618, 42870785991, 43065718818, 43260042072, 43453755727, 43646859758, 43839354139, 44031238844,
  44222513849, 44413179128, 44603234656, 44792680408, 44981516359, 45169742485, 45357358761, 45544365163, 45730761666, 45916548247,
  46101724882, 46286291548, 46470248221, 46653594877, 46836331494, 47018458049, 47199974519, 47380880882, 47561177115, 47740863196,
  47919939104, 48098404817, 48276260313, 48453505571, 48630140570, 48806165290, 48981579710, 49156383810, 49330577570, 49504160970,
  49677133990, 49849496611, 50021248815, 50192390582, 50362921894, 50532842733, 50702153081, 50870852920, 51038942233, 51206421003,
  51373289213, 51539546846, 51705193886, 51870230317, 52034656123, 52198471289, 52361675800, 52524269641, 52686252798, 52847625256,
  53008387001, 53168538020, 53328078299, 53487007826, 53645326587, 53803034571, 53960131765, 54116618157, 54272493736, 54427758491,
  54582412411, 54736455485, 54889887703, 55042709055, 55194919531, 55346519122, 55497507819, 55647885613, 55797652496, 55946808459,
  56095353495, 56243287595, 56390610753, 56537322961, 56683424213, 56828914502, 56973793821, 57118062165, 57261719528, 57404765904,
  57547201289, 57689025677, 57830239063, 57970841443, 58110832812, 58250213166, 58388982501, 58527140814, 58664688101, 58801624358,
  58937949583, 59073663772, 59208766922, 59343259031, 59477140095, 59610410113, 59743069082, 59875116999, 60006553862, 60137379669,
  60267594418, 60397198107, 60526190734, 60654572296, 60782342792, 60909502219, 61036050575, 61161987858, 61287314066, 61412029196,
  61536133246, 61659626213, 61782508094, 61904778886, 62026438586, 62147487190, 62267924695, 62387751096, 62506966390, 62625570571,
  62743563635, 62860945576, 62977716388, 63093876065, 63209424600, 63324361985, 63438688212, 63552403273, 63665507158, 63777999857,
  63889881359, 64001151653, 64111810726, 64221858567, 64331295162, 64440120498, 64548334561, 64655937337, 64762928812, 64869308972,
  64975077803, 65080235290, 65184781418, 65288716172, 65392039538, 65494751502, 65596852049, 65698341165, 65799218836, 65899485048,
  65999139787, 66098183040, 66196614794, 66294435037, 66391643756, 66488240940, 66584226577, 66679600656, 66774363167, 66868514100,
  66962053446, 67054981196, 67147297342, 67239001876, 67330094792, 67420576083, 67510445744, 67599703770, 67688350156, 67776384899,
  67863807997, 67950619447, 68036819249, 68122407402, 68207383906, 68291748762, 68375501973, 68458643541, 68541173470, 68623091765,
  68704398430, 68785093472, 68865176898, 68944648716, 69023508935, 69101757564, 69179394613, 69256420094, 69332834019, 69408636401,
  69483827254, 69558406593, 69632374433, 69705730791, 69778475684, 69850609131, 69922131150, 69993041761, 70063340984, 70133028842,
  70202105356, 70270570549, 70338424445, 70405667069, 70472298446, 70538318602, 70603727564, 70668525359, 70732712016, 70796287563,
  70859252030, 70921605447, 70983347845, 71044479256, 71104999712, 71164909246, 71224207891, 71282895681, 71340972651, 71398438835,
  71455294269, 71511538989, 71567173032, 71622196434, 71676609232, 71730411464, 71783603168, 71836184381, 71888155142, 71939515489,
  71990265461, 72040405097, 72089934436, 72138853516, 72187162376, 72234861056, 72281949593, 72328428027, 72374296396, 72419554739,
  72464203093, 72508241496, 72551669986, 72594488599, 72636697372, 72678296341, 72719285542, 72759665009, 72799434777, 72838594878,
  72877145346, 72915086212, 72952417508, 72989139263, 73025251506, 73060754264, 73095647565, 73129931433, 73163605893, 73196670967,
  73229126676, 73260973039, 73292210074, 73322837798, 73352856225, 73382265367, 73411065234, 73439255835, 73466837175, 73493809259,
  73520172088, 73545925660, 73571069972, 73595605017, 73619530786, 73642847266, 73665554442, 73687652295, 73709140803, 73730019940,
  73750289676, 73769949978, 73789000808, 73807442124, 73825273881, 73842496027, 73859108507, 73875111259, 73890504218, 73905287312,
  73919460463, 73933023587, 73945976594, 73958319386, 73970051859, 73981173900, 73991685389, 74001586196, 74010876182, 74019555217,
  74027623181, 74035079964, 74041925468, 74048159605, 74053782294, 74058793462, 74063193045, 74066980987, 74070157239, 74072721760,
  74074674517, 74076015482, 74076744637, 74076861970, 74076367475, 74075261153, 74073543011, 74071213064, 74068271332, 74064717841,
  74060552622, 74055775714, 74050387160, 74044387008, 74037775315, 74030552141, 74022717551, 74014271615, 74005214409, 73995546011,
  73985266506, 73974375983, 73962874533, 73950762252, 73938039241, 73924705604, 73910761449, 73896206886, 73881042030, 73865266999,
  73848881914, 73831886899, 73814282081, 73796067589, 73777243554, 73757810114, 73737767406, 73717115568, 73695854742, 73673985070,
  73651506697, 73628419769, 73604724435, 73580420843, 73555509144, 73529989490, 73503862034, 73477126928, 73449784327, 73421834386,
  73393277260, 73364113104, 73334342074, 73303964325, 73272980013, 73241389293, 73209192320, 73176389249, 73142980232, 73108965423,
  73074344974, 73039119035, 73003287757, 72966851287, 72929809772, 72892163357, 72853912186, 72815056400, 72775596138, 72735531540,
  72694862749, 72653589906, 72611713148, 72569232608, 72526148418, 72482460704, 72438169589, 72393275192, 72347777632, 72301677022,
  72254973471, 72207667083, 72159757958, 72111246189, 72062131866, 72012415072, 71962095886, 71911174380, 71859650621, 71807524669,
  71754796579, 71701466398, 71647534168, 71592999923, 71537863693, 71482125500, 71425785359, 71368843276, 71311299250, 71253153271,
  71194405322, 71135055375, 71075103395, 71014549337, 70953393146, 70891634758, 70829274098, 70766311082, 70702745614, 70638577588,
  70573806888, 70508433385, 70442456938, 70375877394, 70308694587, 70240908339, 70172518456, 70103524734, 70033926951, 69963724873,
  69892918250, 69821506816, 69749490289, 69676868371, 69603640746, 69529807081, 69455367024, 69380320204, 69304666231, 69228404693,
  69151535160, 69074057179, 68995970273, 68917273943, 68837967664, 68758050886, 68677523033, 68596383500, 68514631653, 68432266827,
  68349288327, 68265695423, 68181487351, 68096663308, 68011222453, 67925163903, 67838486731, 67751189962, 67663272572, 67574733482,
  67485571555, 67395785592, 67305374323, 67214336403, 67122670403, 67030374798, 66937447955, 66843888109, 66749696703, 66654875160,
  66559425247, 66463348882, 66366647415, 66269322177, 66171374457, 66072805550, 65973616733, 65873809263, 65773384379, 65672343277,
  65570687158, 65468417206, 65365534586, 65262040445, 65157935883, 65053221957, 64947899757, 64841970409, 64735434912, 64628294219,
  64520549373, 64412201372, 64303251222, 64193700051, 64083548770, 63972798243, 63861449343, 63749502981, 63636959993, 63523821193,
  63410087378, 63295759325, 63180837791, 63065323544, 62949217332, 62832519854, 62715231789, 62597353827, 62478886637, 62359830933,
  62240187344, 62119956385, 61999138614, 61877734568, 61755745316, 61633170895, 61510011813, 61386268558, 61261941597, 61137031376,
  61011538320, 60885462833, 60758805297, 60631566039, 60503745398, 60375343691, 60246361214, 60116798240, 59986655021, 59855931749,
  59724628630, 59592745847, 59460283560, 59327241907, 59193620962, 59059420816, 58924641535, 58789283160, 58653345709, 58516829174,
  58379733524, 58242058700, 58103804579, 57964971053, 57825557987, 57685565220, 57544992564, 57403839804, 57262107215, 57119795471,
  56976904176, 56833432994, 56689381469, 56544749118, 56399535516, 56253740119, 56107362350, 55960402160, 55812858905, 55664731909,
  55516020463, 55366723824, 55216841214, 55066371821, 54915314899, 54763669563, 54611434891, 54458609925, 54305193774, 54151185400,
  53996583726, 53841387745, 53685596296, 53529208516, 53372223269, 53214639261, 53056455153, 52897669558, 52738281041, 52578288242,
  52417689627, 52256483610, 52094668551, 51932242758, 51769204614, 51605552311, 51441283982, 51276397701, 51110891678, 50944763964,
  50778012237, 50610634426, 50442628317, 50273991490, 50104721691, 49934816326, 49764273025, 49593088993, 49421261576, 49248787967,
  49075665252, 48901890441, 48727460418, 48552371935, 48376621653, 48200206112, 48023121729, 47845364802, 47666931461, 47487817833,
  47308019743, 47127532853, 46946352653, 46764474448, 46581893347, 46398604251, 46214601837, 46029880543, 45844434550, 45658257829,
  45471343962, 45283686205, 45095277459, 44906110231, 44716176598, 44525468161, 44333975988, 44141690578, 43948601711, 43754698394,
  43559968741, 43364399815, 43167977437, 42970685902, 42772507624, 42573422604, 42373406776, 42173003147, 41972209977, 41771087105,
  41569661777, 41367839571, 41165618685, 40962993031, 40759965033, 40556532832, 40352694547, 40148448279, 39943787719, 39738715319,
  39533229119, 39327327136, 39121007369, 38914263273, 38707088218, 38499489246, 38291473484, 38083020321, 37874122898, 37664797762,
  37455038022, 37244846216, 37034244035, 36823195703, 36611694076, 36399741646, 36187345840, 35974494453, 35761185055, 35547415178,
  35333182344, 35118484033, 34903322799, 34687696094, 34471596164, 34255020353, 34037971249, 33820446163, 33602453016, 33383978425,
  33165003404, 32945535891, 32725573003, 32505205432, 32284258875, 32062813616, 31840866639, 31618414889, 31395455267, 31171984632,
  30947999799, 30723497539, 30498468673, 30272915786, 30046835506, 29820224412, 29593079033, 29365395847, 29137165087, 28908389322,
  28679064868, 28449187994, 28218754889, 27987755226, 27756191561, 27524059926, 27291356260, 27058076451, 26824216320, 26589771618,
  26354738025, 26119104221, 25882872676, 25646038846, 25408598107, 25170545754, 24931877000, 24692674746, 24453007365, 24212693512,
  23971742795, 23730134928, 23487864405, 23244941007, 23001343640, 22757066504, 22512198709, 22266639056, 22020381357, 21773419329,
  21525746527, 21277356388, 21028242226, 20778414332, 20527848535, 20276537704, 20024474515, 19771669514, 19518097012, 19263749209,
  19008636803, 18752732847, 18496086524, 18238650964, 17980397900, 17721318315, 17461402920, 17200642207, 16939047273, 16676587194,
  16413251675, 16149030161, 15883911757, 15617907760, 15350984140, 15083129025, 14814330210, 14544609419, 14273937483, 14002249001,
  13729584501, 13455917490, 13181210831, 12905490361, 12628695895, 12350862833, 12071916754, 11791878830, 11510720242, 11228420135,
  10944962568, 10660323233, 10374476617, 10087403784, 9799081059, 9509483899, 9218588534, 8926362603, 8632802017, 8337851388,
  8041478827, 7743650708, 7444331227, 7143482110, 6841063493, 6537031728, 6231341287, 5923942719, 5614794451, 5303824479,
  4990970847, 4676166347, 4359337253, 4040402639, 3719273804, 3395851861, 3070030859, 2741679227, 2410655402, 2076796514,
  1739911955, 1399777771, 1056120154, 708603743, 356800910, 0]

private def c170_out : List Nat :=
[0, 299135660, 597669118, 895600332, 1192929258, 1489655854, 1785780078, 2081301887, 2376221238, 2670538089,
  2964252398, 3257364123, 3549873222, 3841779653, 4133083374, 4423784343, 4713882519, 5003377861, 5292270326, 5580559874,
  5868246463, 6155330053, 6441810602, 6727688069, 7012962414, 7297633596, 7581701574, 7865166308, 8148027757, 8430285882,
  8711940642, 8992991997, 9273439907, 9553284332, 9832525232, 10111162568, 10389196301, 10666626391, 10943452798, 11219675484,
  11495294409, 11770309535, 12044720823, 12318528234, 12591731729, 12864331270, 13136326819, 13407718337, 13678505786, 13948689129,
  14218268327, 14487243343, 14755614139, 15023380678, 15290542922, 15557100834, 15823054377, 16088403514, 16353148208, 16617288422,
  16880824120, 17143755265, 17406081821, 17667803752, 17928921022, 18189433595, 18449341435, 18708644506, 18967342773, 19225436201,
  19482924755, 19739808399, 19996087098, 20251760818, 20506829524, 20761293182, 21015151757, 21268405215, 21521053522, 21773096644,
  22024534548, 22275367200, 22525594566, 22775216613, 23024233308, 23272644618, 23520450510, 23767650952, 24014245911, 24260235355,
  24505619251, 24750397568, 24994570273, 25238137335, 25481098723, 25723454405, 25965204350, 26206348526, 26446886903, 26686819450,
  26926146137, 27164866933, 27402981807, 27640490730, 27877393672, 28113690603, 28349381493, 28584466313, 28818945034, 29052817626,
  29286084060, 29518744308, 29750798341, 29982246130, 30213087648, 30443322865, 30672951754, 30901974287, 31130390436, 31358200174,
  31585403473, 31812000306, 32037990646, 32263374465, 32488151737, 32712322435, 32935886532, 33158844002, 33381194819, 33602938957,
  33824076389, 34044607089, 34264531032, 34483848192, 34702558543, 34920662060, 35138158717, 35355048489, 35571331351, 35787007278,
  36002076245, 36216538227, 36430393199, 36643641136, 36856282014, 37068315808, 37279742493, 37490562045, 37700774440, 37910379653,
  38119377660, 38327768436, 38535551958, 38742728201, 38949297141, 39155258754, 39360613016, 39565359903, 39769499392, 39973031458,
  40175956078, 40378273228, 40579982885, 40781085025, 40981579624, 41181466659, 41380746107, 41579417944, 41777482147, 41974938693,
  42171787559, 42368028722, 42563662159, 42758687847, 42953105764, 43146915887, 43340118193, 43532712660, 43724699265, 43916077987,
  44106848803, 44297011691, 44486566630, 44675513597, 44863852571, 45051583531, 45238706455, 45425221322, 45611128110, 45796426799,
  45981117368, 46165199797, 46348674065, 46531540151, 46713798036, 46895447699, 47076489121, 47256922282, 47436747162, 47615963742,
  47794572004, 47972571928, 48149963496, 48326746689, 48502921489, 48678487877, 48853445836, 49027795349, 49201536397, 49374668964,
  49547193033, 49719108587, 49890415609, 50061114083, 50231203994, 50400685325, 50569558061, 50737822186, 50905477686, 51072524546,
  51238962751, 51404792287, 51570013140, 51734625296, 51898628742, 52062023464, 52224809450, 52386986687, 52548555162, 52709514864,
  52869865780, 53029607899, 53188741210, 53347265702, 53505181364, 53662488186, 53819186157, 53975275268, 54130755509, 54285626870,
  54439889343, 54593542919, 54746587590, 54899023347, 55050850182, 55202068088, 55352677057, 55502677083, 55652068158, 55800850276,
  55949023431, 56096587616, 56243542826, 56389889055, 56535626298, 56680754550, 56825273807, 56969184063, 57112485315, 57255177558,
  57397260788, 57538735002, 57679600196, 57819856367, 57959503512, 58098541629, 58236970714, 58374790765, 58512001780, 58648603756,
  58784596691, 58919980584, 59054755433, 59188921236, 59322477991, 59455425697, 59587764353, 59719493957, 59850614508, 59981126005,
  60111028447, 60240321832, 60369006159, 60497081427, 60624547635, 60751404782, 60877652866, 61003291886, 61128321840, 61252742727,
  61376554545, 61499757292, 61622350966, 61744335564, 61865711084, 61986477523, 62106634878, 62226183145, 62345122321, 62463452402,
  62581173383, 62698285259, 62814788025, 62930681674, 63045966201, 63160641598, 63274707858, 63388164972, 63501012931, 63613251726,
  63724881345, 63835901778, 63946313013, 64056115038, 64165307840, 64273891406, 64381865723, 64489230777, 64595986554, 64702133039,
  64807670219, 64912598078, 65016916603, 65120625779, 65223725591, 65326216025, 65428097066, 65529368700, 65630030913, 65730083691,
  65829527020, 65928360887, 66026585279, 66124200183, 66221205587, 66317601478, 66413387846, 66508564678, 66603131965, 66697089696,
  66790437861, 66883176452, 66975305460, 67066824877, 67157734696, 67248034910, 67337725513, 67426806500, 67515277866, 67603139607,
  67690391720, 67777034202, 67863067052, 67948490269, 68033303852, 68117507802, 68201102120, 68284086809, 68366461871, 68448227310,
  68529383131, 68609929339, 68689865940, 68769192942, 68847910352, 68926018179, 69003516433, 69080405124, 69156684263, 69232353862,
  69307413935, 69381864495, 69455705556, 69528937134, 69601559246, 69673571908, 69744975139, 69815768957, 69885953381, 69955528432,
  70024494131, 70092850500, 70160597561, 70227735338, 70294263854, 70360183135, 70425493206, 70490194093, 70554285823, 70617768424,
  70680641924, 70742906351, 70804561736, 70865608108, 70926045498, 70985873938, 71045093459, 71103704094, 71161705876, 71219098838,
  71275883014, 71332058439, 71387625148, 71442583175, 71496932556, 71550673327, 71603805524, 71656329184, 71708244343, 71759551038,
  71810249305, 71860339182, 71909820706, 71958693914, 72006958842, 72054615528, 72101664009, 72148104322, 72193936503, 72239160589,
  72283776615, 72327784618, 72371184633, 72413976695, 72456160839, 72497737099, 72538705508, 72579066099, 72618818904, 72657963954,
  72696501280, 72734430912, 72771752878, 72808467207, 72844573925, 72880073057, 72914964628, 72949248661, 72982925178, 73015994199,
  73048455743, 73080309827, 73111556467, 73142195677, 73172227468, 73201651851, 73230468834, 73258678422, 73286280620, 73313275428,
  73339662846, 73365442870, 73390615494, 73415180709, 73439138503, 73462488862, 73485231767, 73507367197, 73528895127, 73549815529,
  73570128371, 73589833617, 73608931227, 73627421156, 73645303356, 73662577773, 73679244349, 73695303021, 73710753720, 73725596371,
  73739830894, 73753457203, 73766475204, 73778884798, 73790685877, 73801878326, 73812462022, 73822436832, 73831802615, 73840559238,
  73848706578, 73856244522, 73863172970, 73869491830, 73875201019, 73880300462, 73884790091, 73888669847, 73891939678, 73894599540,
  73896649396, 73898089217, 73898918981, 73899138672, 73898748281, 73897747807, 73896137254, 73893916632, 73891085959, 73887645258,
  73883594557, 73878933890, 73873663298, 73867782826, 73861292526, 73854192456, 73846482677, 73838163256, 73829234265, 73819695780,
  73809547881, 73798790653, 73787424185, 73775448570, 73762863904, 73749670288, 73735867826, 73721456625, 73706436796, 73690808453,
  73674571714, 73657726699, 73640273531, 73622212336, 73603543242, 73584266383, 73564381891, 73543889901, 73522790551, 73501083980,
  73478770328, 73455849739, 73432322356, 73408188325, 73383447793, 73358100907, 73332147816, 73305588670, 73278423619, 73250652814,
  73222276407, 73193294548, 73163707390, 73133515084, 73102717782, 73071315635, 73039308794, 73006697409, 72973481630, 72939661606,
  72905237485, 72870209414, 72834577538, 72798342002, 72761502948, 72724060518, 72686014850, 72647366083, 72608114351, 72568259790,
  72527802540, 72486742737, 72445080514, 72402816001, 72359949324, 72316480606, 72272409967, 72227737521, 72182463382, 72136587660,
  72090110460, 72043031882, 71995352022, 71947070969, 71898188808, 71848705619, 71798621476, 71747936448, 71696650597, 71644763979,
  71592276645, 71539188639, 71485499997, 71431210751, 71376320925, 71320830538, 71264739600, 71208048114, 71150756074, 71092863467,
  71034370270, 70975276453, 70915581976, 70855286790, 70794390836, 70732894045, 70670796340, 70608097631, 70544797819, 70480896794,
  70416394435, 70351290609, 70285585172, 70219277966, 70152368821, 70084857554, 70016743969, 69948027856, 69878708991, 69808787135,
  69738262033, 69667133416, 69595400997, 69523064475, 69450123530, 69376577824, 69302427001, 69227670687, 69152308487, 69076339986,
  68999764749, 68922582318, 68844792214, 68766393933, 68687386947, 68607770701, 68527544615, 68446708080, 68365260458, 68283201081,
  68200529249, 68117244229, 68033345251, 67948831510, 67863702160, 67777956314, 67691593041, 67604611363, 67517010251, 67428788623,
  67339945338, 67250479192, 67160388912, 67069673149, 66978330470, 66886359346, 66793758141, 66700525085, 66606661614, 66512169144,
  66417049437, 66321304403, 66224935385, 66127943709, 66030330657, 65932097517, 65833245559, 65733776034, 65633690176, 65532989172,
  65431674219, 65329746494, 65227207156, 65124057344, 65020298154, 64915930636, 64810955874, 64705374988, 64599188971, 64492398769,
  64385005421, 64277009918, 64168413260, 64059216569, 63949420751, 63839026664, 63728035175, 63616447190, 63504263538, 63391485028,
  63278112451, 63164146579, 63049588163, 62934437966, 62818696730, 62702365149, 62585443896, 62467933656, 62349835093, 62231148915,
  62111875746, 61992016096, 61871570517, 61750539542, 61628924234, 61506724625, 61383941218, 61260574496, 61136624921, 61012092934,
  60886978955, 60761283382, 60635006594, 60508148911, 60380710668, 60252692178, 60124093731, 59994915596, 59865158020, 59734821190,
  59603905307, 59472410550, 59340337075, 59207685014, 59074454438, 58940645432, 58806258057, 58671292351, 58535748327, 58399625973,
  58262925252, 58125646103, 57987788397, 57849352021, 57710336837, 57570742679, 57430569355, 57289816646, 57148484822, 57006574554,
  56864085441, 56721017142, 56577369198, 56433141122, 56288332485, 56142942738, 55996971300, 55850418119, 55703282547, 55555563904,
  55407261476, 55258374516, 55108902244, 54958843843, 54808198562, 54656965514, 54505143773, 54352732376, 54199730429, 54046136890,
  53891950679, 53737170785, 53581796043, 53425825586, 53269258275, 53112092813, 52954327856, 52795962014, 52636993849, 52477421997,
  52317244921, 52156461030, 51995068683, 51833066182, 51670451908, 51507224049, 51343380736, 51178920038, 51013840163, 50848139158,
  50681814697, 50514864707, 50347286969, 50179079061, 50010238726, 49840763367, 49670650610, 49499897657, 49328501851, 49156460382,
  48983770332, 48810428709, 48636432393, 48461778134, 48286462590, 48110482298, 47933833671, 47756513004, 47578516424, 47399840056,
  47220479722, 47040431080, 46859689618, 46678250638, 46496109246, 46313260340, 46129698594, 45945418444, 45760414068, 45574679434,
  45388208121, 45200993383, 45013028117, 44824304828, 44634815591, 44444552003, 44253505130, 44061665468, 43869022795, 43675566115,
  43481283540, 43286162130, 43090187703, 42893344552, 42695615087, 42496979308, 42297413146, 42097459183, 41897115679, 41696442473,
  41495466811, 41294094272, 41092323053, 40890147065, 40687568733, 40484586198, 40281197580, 40077400978, 39873190085, 39668567352,
  39463530818, 39258078502, 39052208402, 38845913972, 38639188583, 38432039277, 38224473181, 38016469684, 37808021927, 37599146457,
  37389836383, 37180094244, 36969941730, 36759343064, 36548291103, 36336788339, 36124842199, 35912440478, 35699580747, 35486260536,
  35272477368, 35058228723, 34843517156, 34628340117, 34412689854, 34196563710, 33979964272, 33762888853, 33545345372, 33327320448,
  33108795093, 32889777247, 32670264025, 32450346121, 32229849231, 32008853638, 31787356328, 31565354244, 31342844288, 31119823319,
  30896288153, 30672235559, 30447656360, 30222553139, 29996922525, 29770761097, 29544065385, 29316831865, 29089050772, 28860724674,
  28631849886, 28402422679, 28172439240, 27941889244, 27710775246, 27479093277, 27246839278, 27014009136, 26780598671, 26546603635,
  26312019708, 26076835571, 25841053692, 25604669528, 25367678455, 25130075768, 24891856680, 24653104093, 24413886378, 24174022192,
  23933521141, 23692362941, 23450542085, 23208068354, 22964920654, 22721093185, 22476675057, 22231565070, 21985757037, 21739244675,
  21492021539, 21244081066, 20995416571, 20746038343, 20495922212, 20245061048, 19993447526, 19741092191, 19487969355, 19234071218,
  18979408479, 18723954190, 18467757533, 18210771639, 17952968241, 17694338323, 17434872595, 17174561548, 16913416280, 16651405867,
  16388520014, 16124748166, 15860079429, 15594525099, 15328051146, 15060645698, 14792296550, 14523025425, 14252803156, 13981564341,
  13709349508, 13436132163, 13161875170, 12886604366, 12610259567, 12332876172, 12054379759, 11774791502, 11494082580, 11212232140,
  10929224240, 10645034572, 10359637622, 10073014456, 9785141398, 9495993905, 9205548206, 8913771942, 8620661023, 8326160061,
  8030237166, 7732858714, 7433988899, 7133589449, 6831620499, 6528038401, 6222797626, 5915848724, 5607150122, 5296629816,
  4984225850, 4669871016, 4353491588, 4035006640, 3714327471, 3391355195, 3065983860, 2738081894, 2407507736, 2074098515,
  1737663623, 1397979106, 1054771155, 707704410, 356351243, 0]

private def c171_out : List Nat :=
[0, 295029268, 589462229, 883298866, 1176539163, 1469183103, 1761230670, 2052681848, 2343536620, 2633794970,
  2923456881, 3212522338, 3500991324, 3788863823, 4076139819, 4362819295, 4648902236, 4934388625, 5219278447, 5503571685,
  5787268323, 6070368346, 6352871738, 6634778482, 6916088563, 7196801965, 7476918672, 7756438669, 8035361940, 8313688469,
  8591418240, 8868551238, 9145087447, 9421026852, 9696369437, 9971115187, 10245264087, 10518816121, 10791771273, 11064129529,
  11335890873, 11607055290, 11877622765, 12147593282, 12416966827, 12685743385, 12953922940, 13221505478, 13488490984, 13754879443,
  14020670840, 14285865160, 14550462389, 14814462512, 15077865515, 15340671383, 15602880101, 15864491656, 16125506032, 16385923216,
  16645743193, 16904965949, 17163591470, 17421619742, 17679050751, 17935884483, 18192120924, 18447760060, 18702801878, 18957246364,
  19211093504, 19464343285, 19716995693, 19969050715, 20220508337, 20471368547, 20721631331, 20971296675, 21220364567, 21468834994,
  21716707943, 21963983401, 22210661355, 22456741793, 22702224702, 22947110069, 23191397883, 23435088130, 23678180798, 23920675875,
  24162573349, 24403873208, 24644575440, 24884680033, 25124186975, 25363096254, 25601407859, 25839121778, 26076237999, 26312756511,
  26548677303, 26784000363, 27018725680, 27252853243, 27486383041, 27719315062, 27951649296, 28183385732, 28414524359, 28645065167,
  28875008144, 29104353281, 29333100566, 29561249989, 29788801540, 30015755209, 30242110985, 30467868858, 30693028818, 30917590854,
  31141554957, 31364921117, 31587689324, 31809859568, 32031431839, 32252406127, 32472782423, 32692560716, 32911740997, 33130323257,
  33348307486, 33565693674, 33782481811, 33998671888, 34214263896, 34429257824, 34643653663, 34857451404, 35070651037, 35283252552,
  35495255940, 35706661191, 35917468296, 36127677244, 36337288027, 36546300634, 36754715055, 36962531281, 37169749302, 37376369108,
  37582390689, 37787814035, 37992639137, 38196865984, 38400494567, 38603524875, 38805956898, 39007790626, 39209026050, 39409663159,
  39609701942, 39809142390, 40007984493, 40206228240, 40403873621, 40600920626, 40797369245, 40993219468, 41188471284, 41383124683,
  41577179655, 41770636190, 41963494277, 42155753907, 42347415069, 42538477753, 42728941949, 42918807647, 43108074837, 43296743509,
  43484813653, 43672285259, 43859158317, 44045432817, 44231108750, 44416186106, 44600664875, 44784545048, 44967826615, 45150509567,
  45332593895, 45514079589, 45694966640, 45875255039, 46054944777, 46234035845, 46412528235, 46590421938, 46767716945, 46944413248,
  47120510838, 47296009707, 47470909848, 47645211252, 47818913911, 47992017818, 48164522965, 48336429345, 48507736951, 48678445775,
  48848555811, 49018067052, 49186979491, 49355293122, 49523007938, 49690123934, 49856641103, 50022559439, 50187878937, 50352599592,
  50516721398, 50680244350, 50843168443, 51005493673, 51167220035, 51328347524, 51488876137, 51648805869, 51808136717, 51966868677,
  52125001745, 52282535919, 52439471195, 52595807571, 52751545044, 52906683611, 53061223271, 53215164021, 53368505859, 53521248784,
  53673392794, 53824937888, 53975884064, 54126231322, 54275979661, 54425129080, 54573679579, 54721631158, 54868983817, 55015737555,
  55161892373, 55307448272, 55452405252, 55596763313, 55740522457, 55883682684, 56026243996, 56168206394, 56309569879, 56450334453,
  56590500117, 56730066873, 56869034723, 57007403668, 57145173711, 57282344853, 57418917097, 57554890445, 57690264898, 57825040460,
  57959217132, 58092794916, 58225773815, 58358153831, 58489934966, 58621117222, 58751700601, 58881685106, 59011070738, 59139857499,
  59268045390, 59395634414, 59522624571, 59649015863, 59774808291, 59900001856, 60024596559, 60148592399, 60271989378, 60394787495,
  60516986749, 60638587140, 60759588666, 60879991326, 60999795118, 61119000040, 61237606089, 61355613262, 61473021554, 61589830961,
  61706041478, 61821653100, 61936665820, 62051079630, 62164894523, 62278110491, 62390727523, 62502745609, 62614164739, 62724984901,
  62835206083, 62944828272, 63053851456, 63162275621, 63270100754, 63377326841, 63483953867, 63589981818, 63695410680, 63800240438,
  63904471078, 64008102585, 64111134944, 64213568140, 64315402159, 64416636987, 64517272609, 64617309011, 64716746179, 64815584100,
  64913822760, 65011462146, 65108502246, 65204943046, 65300784535, 65396026702, 65490669535, 65584713023, 65678157157, 65771001926,
  65863247322, 65954893335, 66045939958, 66136387183, 66226235003, 66315483412, 66404132404, 66492181974, 66579632118, 66666482831,
  66752734111, 66838385956, 66923438363, 67007891332, 67091744862, 67174998954, 67257653609, 67339708829, 67421164617, 67502020975,
  67582277908, 67661935421, 67740993520, 67819452211, 67897311501, 67974571398, 68051231910, 68127293047, 68202754819, 68277617237,
  68351880312, 68425544057, 68498608485, 68571073609, 68642939445, 68714206007, 68784873311, 68854941374, 68924410213, 68993279846,
  69061550291, 69129221568, 69196293697, 69262766698, 69328640592, 69393915401, 69458591147, 69522667853, 69586145542, 69649024238,
  69711303966, 69772984751, 69834066618, 69894549593, 69954433703, 70013718974, 70072405434, 70130493110, 70187982031, 70244872225,
  70301163720, 70356856545, 70411950730, 70466446303, 70520343295, 70573641735, 70626341652, 70678443076, 70729946037, 70780850565,
  70831156690, 70880864441, 70929973848, 70978484940, 71026397746, 71073712295, 71120428616, 71166546737, 71212066686, 71256988490,
  71301312176, 71345037771, 71388165300, 71430694789, 71472626262, 71513959742, 71554695253, 71594832816, 71634372453, 71673314184,
  71711658028, 71749404002, 71786552124, 71823102409, 71859054871, 71894409523, 71929166376, 71963325440, 71996886722, 72029850230,
  72062215968, 72093983938, 72125154142, 72155726578, 72185701243, 72215078131, 72243857233, 72272038540, 72299622038, 72326607712,
  72352995543, 72378785509, 72403977586, 72428571747, 72452567960, 72475966191, 72498766402, 72520968552, 72542572594, 72563578479,
  72583986153, 72603795558, 72623006630, 72641619302, 72659633500, 72677049146, 72693866156, 72710084440, 72725703902, 72740724440,
  72755145944, 72768968298, 72782191377, 72794815048, 72806839170, 72818263592, 72829088172, 72839312777, 72848937283, 72857961576,
  72866385554, 72874209124, 72881432199, 72888054702, 72894076561, 72899497714, 72904318106, 72908537688, 72912156418, 72915174262,
  72917591193, 72919407189, 72920622236, 72921236326, 72921249456, 72920661630, 72919472858, 72917683156, 72915292544, 72912301048,
  72908708701, 72904515539, 72899721605, 72894326948, 72888331619, 72881735676, 72874539181, 72866742199, 72858344800, 72849347058,
  72839749052, 72829550862, 72818752574, 72807354277, 72795356063, 72782758027, 72769560268, 72755762887, 72741365990, 72726369684,
  72710774079, 72694579287, 72677785423, 72660392607, 72642400958, 72623810597, 72604621646, 72584834231, 72564448478, 72543464516,
  72521882473, 72499702480, 72476924669, 72453549172, 72429576122, 72405005654, 72379837902, 72354073002, 72327711088, 72300752297,
  72273196763, 72245044622, 72216296010, 72186951061, 72157009910, 72126472690, 72095339534, 72063610574, 72031285941, 71998365765,
  71964850174, 71930739296, 71896033256, 71860732177, 71824836181, 71788345389, 71751259918, 71713579886, 71675305415, 71636436623,
  71596973625, 71556916533, 71516265456, 71475020499, 71433181762, 71390749343, 71347723337, 71304103836, 71259890927, 71215084691,
  71169685206, 71123692544, 71077106771, 71029927948, 70982156132, 70933791372, 70884833713, 70835283194, 70785139846, 70734403695,
  70683074760, 70631153053, 70578638581, 70525531344, 70471831335, 70417538539, 70362652932, 70307174482, 70251103149, 70194438885,
  70137181632, 70079331322, 70020887880, 69961851219, 69902221243, 69841997846, 69781180911, 69719770311, 69657765908, 69595167552,
  69531975080, 69468188319, 69403807081, 69338831167, 69273260364, 69207094445, 69140333170, 69072976283, 69005023514, 68936474576,
  68867329169, 68797586974, 68727247655, 68656310860, 68584776218, 68512643338, 68439911811, 68366581208, 68292651079, 68218120952,
  68142990333, 68067258705, 67990925525, 67913990226, 67836452214, 67758310868, 67679565537, 67600215541, 67520260167, 67439698671,
  67358530273, 67276754155, 67194369462, 67111375296, 67027770717, 66943554738, 66858726321, 66773284376, 66687227754, 66600555245,
  66513265570, 66425357374, 66336829220, 66247679576, 66157906803, 66067509132, 65976487958, 65884844661, 65792580600, 65699697478,
  65606197146, 65512080892, 65417349987, 65322005659, 65226049141, 65129481650, 65032304384, 64934518524, 64836125205, 64737125572,
  64637520750, 64537311847, 64436499952, 64335086111, 64233071323, 64130456623, 64027243082, 63923431645, 63819023210, 63714018766,
  63608419258, 63502225639, 63395438984, 63288060151, 63180089952, 63071529210, 62962378785, 62852639462, 62742312005, 62631397162,
  62519895660, 62407808207, 62295135523, 62181878309, 62068037215, 61953612873, 61838605926, 61723016998, 61606846754, 61490095779,
  61372764543, 61254853558, 61136363318, 61017294844, 60897648132, 60777423646, 60656621832, 60535243113, 60413287894, 60290756557,
  60167649465, 60043966958, 59919709322, 59794876856, 59669469837, 59543488521, 59416933143, 59289803914, 59162100987, 59033824531,
  58904974691, 58775551589, 58645555325, 58514985938, 58383843481, 58252127983, 58119839451, 57986977867, 57853543188, 57719535347,
  57584954251, 57449799744, 57314071683, 57177769900, 57040894201, 56903444365, 56765420145, 56626821781, 56487649910, 56347904105,
  56207583998, 56066689105, 55925218911, 55783172964, 55640550688, 55497351479, 55353575257, 55209221350, 55064289054, 54918777633,
  54772686317, 54626014302, 54478760750, 54330924887, 54182505804, 54033502555, 53883914156, 53733739691, 53582978099, 53431628279,
  53279689200, 53127159679, 52974038828, 52820325489, 52666018347, 52511116040, 52355617161, 52199520256, 52042823943, 51885526668,
  51727626826, 51569122760, 51410012758, 51250295185, 51089968215, 50929029966, 50767478493, 50605311991, 50442528494, 50279125665,
  50115101419, 49950453527, 49785179556, 49619277239, 49452743970, 49285577364, 49117774617, 48949333064, 48780249887, 48610522162,
  48440146890, 48269120947, 48097441078, 47925103936, 47752106055, 47578443847, 47404113605, 47229111454, 47053433519, 46877075622,
  46700033425, 46522302417, 46343877905, 46164755000, 45984928607, 45804393407, 45623143844, 45441174108, 45258478177, 45075049645,
  44890881781, 44705967500, 44520299327, 44333869358, 44146669216, 43958689995, 43769922222, 43580355709, 43389979500, 43198781751,
  43006749572, 42813868839, 42620123909, 42425497271, 42229969014, 42033515181, 41836675279, 41639447576, 41441830332, 41243883386,
  41045633984, 40846987704, 40647942744, 40448493016, 40248640944, 40048384669, 39847722310, 39646651968, 39445167334, 39243270860,
  39040960586, 38838234529, 38635090688, 38431522518, 38227523389, 38023100343, 37818260507, 37612983270, 37407261773, 37201112563,
  36994528749, 36787512869, 36580086614, 36372214208, 36163888507, 35955112003, 35745892123, 35536216662, 35326083190, 35115489239,
  34904432331, 34692909946, 34480924638, 34268473859, 34055549855, 33842149970, 33628276792, 33413927632, 33199110411, 32983811746,
  32768012651, 32551721064, 32334934102, 32117742457, 31899971826, 31681702493, 31462931442, 31243655618, 31023871922, 30803577213,
  30582768306, 30361441972, 30139589032, 29917212071, 29694307717, 29470872549, 29246903096, 29022395836, 28797341002, 28571741163,
  28345592635, 28118891687, 27891634508, 27663810771, 27435423032, 27206467323, 26976939583, 26746835700, 26516151495, 26284882719,
  26053025052, 25820567175, 25587511556, 25353853652, 25119588839, 24884712412, 24649219584, 24413193256, 24176701801, 23939563874,
  23701789083, 23463357142, 23224262545, 22984515073, 22744093632, 22502992422, 22261300553, 22018916826, 21775835053, 21532048951,
  21287552075, 21042337862, 20796399626, 20549747658, 20302357787, 20054222882, 19805335619, 19555706544, 19305309968, 19054138091,
  18802201612, 18549473582, 18296003185, 18041743551, 17786666413, 17530762754, 17274023285, 17016438498, 16758019490, 16498735337,
  16238575744, 15977530156, 15715587678, 15452759607, 15189011914, 14924332725, 14658709836, 14392164971, 14124668961, 13856156405,
  13586667831, 13316176746, 13044646013, 12772101469, 12498482929, 12223825793, 11948055640, 11671193642, 11393210980, 11114086799,
  10833805158, 10552341749, 10269671059, 9985774152, 9700627353, 9414206119, 9126486680, 8837436675, 8547052015, 8255277312,
  7962080677, 7667428484, 7371284929, 7073611738, 6774369047, 6473513208, 6170998693, 5866776051, 5560803709, 5253009663,
  4943331957, 4631703383, 4318050215, 4002291527, 3684338618, 3364092601, 3041447525, 2716271819, 2388423920, 2057740958,
  1724032325, 1387074067, 1046592376, 702251891, 353624984, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 985 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 855 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118372851 119290470 1000000 tailC_130_1024 855 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 793222668556 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    793222668556 * 917619 ^ 300 ≤ 5 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 985, (runPrimalTours 985 130 1024 300 (gsInitList180 985)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 985) (b := 130) (epsP := 1024) (s_sub_b := 855) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118372851) (bp := 119290470) (p := 917619) (q := 1000000)
    (D := 1000000000) (A := 793222668556) (B := 5) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 985 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 816) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 985 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 815) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 985 170 44000 1 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 815) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 985 170 44000 15 c169_out = c170_out := by
  have ha0 : runPrimalTours 985 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 985 170 44000 15 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 985 170 44000 t c169_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 985 170 44000 14 1 c169_out).trans
        ((congrArg (runPrimalTours 985 170 44000 1) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 985 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 814) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 985 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 985 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 293453507 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 985 W14_D_FIN W14_EPS_172 (runCone 985 w14OuterCone c171_out) = 293453507 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 293453507 D24 (62829596 * 62829596) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 985 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 985 985 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 985 985 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 985, (gsSchedUQ24_180 985 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 985 w14OuterStages = (runPrimalTours 985 171 W14_EPS_172 8 (runPrimalTours 985 170 W14_EPS_172 15 (runPrimalTours 985 169 W14_EPS_172 3 (runPrimalTours 985 130 W14_EPS_PRE 300 (gsInitList180 985))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 985 w14OuterStages = (runPrimalTours 985 171 44000 8 (runPrimalTours 985 170 44000 15 (runPrimalTours 985 169 44000 3 (runPrimalTours 985 130 1024 300 (gsInitList180 985))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 985, (runPrimalTours 985 169 44000 3 (runPrimalTours 985 130 1024 300 (gsInitList180 985))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 985, (runPrimalTours 985 170 44000 15 (runPrimalTours 985 169 44000 3 (runPrimalTours 985 130 1024 300 (gsInitList180 985)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 985 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 985) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 985) (le_refl 985)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 985) (le_refl 985)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 293453507 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 985 W14_D_FIN W14_EPS_172
            (runCone 985 w14OuterCone (gsSchedUQ24_180 985 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 985 W14_D_FIN W14_EPS_172 (runCone 985 w14OuterCone c171_out) := hmono_n
      _ = 293453507 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((293453507 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((62829596 * 62829596 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
