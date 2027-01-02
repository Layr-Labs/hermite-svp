import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1014` Hermite Multiplier (`gamma = 81980508 / 10000 = 8198.050800`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x24 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `302380854` (`gamma_exact = 8198.050776 <= 8198.050800`).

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
def W14_GAMMA_NUM : Nat := 81980508
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 24 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 2558724544, 5112397312, 7661018304, 10204587520, 12743104960, 15276570624, 17804984512, 20328346624, 22846656960,
  25359915520, 27868122304, 30371277312, 32869380544, 35362432000, 37850431680, 40333379584, 42811275712, 45284120064, 47751912640,
  50214653440, 52672342464, 55124979712, 57572565184, 60015098880, 62452580800, 64885010944, 67312389312, 69734715904, 72151990720,
  74564213760, 76971385024, 79373504512, 81770572224, 84162588160, 86549552320, 88931464704, 91308325312, 93680134144, 96046891200,
  98408596480, 100765249984, 103116851712, 105463401664, 107804899840, 110141346240, 112472740864, 114799083712, 117120374784, 119436614080,
  121747801600, 124053937344, 126355021312, 128651053504, 130942033920, 133227962560, 135508839424, 137784664512, 140055437824, 142321159360,
  144581829120, 146837447104, 149088013312, 151333527744, 153573990400, 155809401280, 158039760384, 160265067712, 162485323264, 164700527040,
  166910679040, 169115779264, 171315827712, 173510824384, 175700769280, 177885662400, 180065503744, 182240293312, 184410031104, 186574717120,
  188734351360, 190888933824, 193038464512, 195182943424, 197322370560, 199456745920, 201586069504, 203710341312, 205829561344, 207943729600,
  210052846080, 212156910784, 214255923712, 216349884864, 218438794240, 220522651840, 222601457664, 224675211712, 226743913984, 228807564480,
  230866163200, 232919710144, 234968205312, 237011648704, 239050040320, 241083380160, 243111668224, 245134904512, 247153089024, 249166221760,
  251174302720, 253177331904, 255175309312, 257168234944, 259156108800, 261138930880, 263116701184, 265089419712, 267057086464, 269019701440,
  270977264640, 272929776064, 274877235712, 276819643584, 278756999680, 280689304000, 282616556544, 284538757312, 286455906304, 288368003520,
  290275048960, 292177042624, 294073984512, 295965874624, 297852712960, 299734499520, 301611234304, 303482917312, 305349548544, 307211128000,
  309067655680, 310919131584, 312765555712, 314606928064, 316443248640, 318274517440, 320100734464, 321921899712, 323738013184, 325549074880,
  327355084800, 329156042944, 330951949312, 332742803904, 334528606720, 336309357760, 338085057024, 339855704512, 341621300224, 343381844160,
  345137336320, 346887776704, 348633165312, 350373502144, 352108787200, 353839020480, 355564201984, 357284331712, 358999409664, 360709435840,
  362414410240, 364114332864, 365809203712, 367499022784, 369183790080, 370863505600, 372538169344, 374207781312, 375872341504, 377531849920,
  379186306560, 380835711424, 382480064512, 384119365824, 385753615360, 387382813120, 389006959104, 390626053312, 392240095744, 393849086400,
  395453025280, 397051912384, 398645747712, 400234531264, 401818263040, 403396943040, 404970571264, 406539147712, 408102672384, 409661145280,
  411214566400, 412762935744, 414306253312, 415844519104, 417377733120, 418905895360, 420429005824, 421947064512, 423460071424, 424968026560,
  426470929920, 427968781504, 429461581312, 430949329344, 432432025600, 433909670080, 435382262784, 436849803712, 438312292864, 439769730240,
  441222115840, 442669449664, 444111731712, 445548961984, 446981140480, 448408267200, 449830342144, 451247365312, 452659336704, 454066256320,
  455468124160, 456864940224, 458256704512, 459643417024, 461025077760, 462401686720, 463773243904, 465139749312, 466501202944, 467857604800,
  469208954880, 470555253184, 471896499712, 473232694464, 474563837440, 475889928640, 477210968064, 478526955712, 479837891584, 481143775680,
  482444608000, 483740388544, 485031117312, 486316794304, 487597419520, 488872992960, 490143514624, 491408984512, 492669402624, 493924768960,
  495175083520, 496420346304, 497660557312, 498895716544, 500125824000, 501350879680, 502570883584, 503785835712, 504995736064, 506200584640,
  507400381440, 508595126464, 509784819712, 510969461184, 512149050880, 513323588800, 514493074944, 515657509312, 516816891904, 517971222720,
  519120501760, 520264729024, 521403904512, 522538028224, 523667100160, 524791120320, 525910088704, 527024005312, 528132870144, 529236683200,
  530335444480, 531429153984, 532517811712, 533601417664, 534679971840, 535753474240, 536821924864, 537885323712, 538943670784, 539996966080,
  541045209600, 542088401344, 543126541312, 544159629504, 545187665920, 546210650560, 547228583424, 548241464512, 549249293824, 550252071360,
  551249797120, 552242471104, 553230093312, 554212663744, 555190182400, 556162649280, 557130064384, 558092427712, 559049739264, 560001999040,
  560949207040, 561891363264, 562828467712, 563760520384, 564687521280, 565609470400, 566526367744, 567438213312, 568345007104, 569246749120,
  570143439360, 571035077824, 571921664512, 572803199424, 573679682560, 574551113920, 575417493504, 576278821312, 577135097344, 577986321600,
  578832494080, 579673614784, 580509683712, 581340700864, 582166666240, 582987579840, 583803441664, 584614251712, 585420009984, 586220716480,
  587016371200, 587806974144, 588592525312, 589373024704, 590148472320, 590918868160, 591684212224, 592444504512, 593199745024, 593949933760,
  594695070720, 595435155904, 596170189312, 596900170944, 597625100800, 598344978880, 599059805184, 599769579712, 600474302464, 601173973440,
  601868592640, 602558160064, 603242675712, 603922139584, 604596551680, 605265912000, 605930220544, 606589477312, 607243682304, 607892835520,
  608536936960, 609175986624, 609809984512, 610438930624, 611062824960, 611681667520, 612295458304, 612904197312, 613507884544, 614106520000,
  614700103680, 615288635584, 615872115712, 616450544064, 617023920640, 617592245440, 618155518464, 618713739712, 619266909184, 619815026880,
  620358092800, 620896106944, 621429069312, 621956979904, 622479838720, 622997645760, 623510401024, 624018104512, 624520756224, 625018356160,
  625510904320, 625998400704, 626480845312, 626958238144, 627430579200, 627897868480, 628360105984, 628817291712, 629269425664, 629716507840,
  630158538240, 630595516864, 631027443712, 631454318784, 631876142080, 632292913600, 632704633344, 633111301312, 633512917504, 633909481920,
  634300994560, 634687455424, 635068864512, 635445221824, 635816527360, 636182781120, 636543983104, 636900133312, 637251231744, 637597278400,
  637938273280, 638274216384, 638605107712, 638930947264, 639251735040, 639567471040, 639878155264, 640183787712, 640484368384, 640779897280,
  641070374400, 641355799744, 641636173312, 641911495104, 642181765120, 642446983360, 642707149824, 642962264512, 643212327424, 643457338560,
  643697297920, 643932205504, 644162061312, 644386865344, 644606617600, 644821318080, 645030966784, 645235563712, 645435108864, 645629602240,
  645819043840, 646003433664, 646182771712, 646357057984, 646526292480, 646690475200, 646849606144, 647003685312, 647152712704, 647296688320,
  647435612160, 647569484224, 647698304512, 647822073024, 647940789760, 648054454720, 648163067904, 648266629312, 648365138944, 648458596800,
  648547002880, 648630357184, 648708659712, 648781910464, 648850109440, 648913256640, 648971352064, 649024395712, 649072387584, 649115327680,
  649153216000, 649186052544, 649213837312, 649236570304, 649254251520, 649266880960, 649274458624, 649276984512, 649274458624, 649266880960,
  649254251520, 649236570304, 649213837312, 649186052544, 649153216000, 649115327680, 649072387584, 649024395712, 648971352064, 648913256640,
  648850109440, 648781910464, 648708659712, 648630357184, 648547002880, 648458596800, 648365138944, 648266629312, 648163067904, 648054454720,
  647940789760, 647822073024, 647698304512, 647569484224, 647435612160, 647296688320, 647152712704, 647003685312, 646849606144, 646690475200,
  646526292480, 646357057984, 646182771712, 646003433664, 645819043840, 645629602240, 645435108864, 645235563712, 645030966784, 644821318080,
  644606617600, 644386865344, 644162061312, 643932205504, 643697297920, 643457338560, 643212327424, 642962264512, 642707149824, 642446983360,
  642181765120, 641911495104, 641636173312, 641355799744, 641070374400, 640779897280, 640484368384, 640183787712, 639878155264, 639567471040,
  639251735040, 638930947264, 638605107712, 638274216384, 637938273280, 637597278400, 637251231744, 636900133312, 636543983104, 636182781120,
  635816527360, 635445221824, 635068864512, 634687455424, 634300994560, 633909481920, 633512917504, 633111301312, 632704633344, 632292913600,
  631876142080, 631454318784, 631027443712, 630595516864, 630158538240, 629716507840, 629269425664, 628817291712, 628360105984, 627897868480,
  627430579200, 626958238144, 626480845312, 625998400704, 625510904320, 625018356160, 624520756224, 624018104512, 623510401024, 622997645760,
  622479838720, 621956979904, 621429069312, 620896106944, 620358092800, 619815026880, 619266909184, 618713739712, 618155518464, 617592245440,
  617023920640, 616450544064, 615872115712, 615288635584, 614700103680, 614106520000, 613507884544, 612904197312, 612295458304, 611681667520,
  611062824960, 610438930624, 609809984512, 609175986624, 608536936960, 607892835520, 607243682304, 606589477312, 605930220544, 605265912000,
  604596551680, 603922139584, 603242675712, 602558160064, 601868592640, 601173973440, 600474302464, 599769579712, 599059805184, 598344978880,
  597625100800, 596900170944, 596170189312, 595435155904, 594695070720, 593949933760, 593199745024, 592444504512, 591684212224, 590918868160,
  590148472320, 589373024704, 588592525312, 587806974144, 587016371200, 586220716480, 585420009984, 584614251712, 583803441664, 582987579840,
  582166666240, 581340700864, 580509683712, 579673614784, 578832494080, 577986321600, 577135097344, 576278821312, 575417493504, 574551113920,
  573679682560, 572803199424, 571921664512, 571035077824, 570143439360, 569246749120, 568345007104, 567438213312, 566526367744, 565609470400,
  564687521280, 563760520384, 562828467712, 561891363264, 560949207040, 560001999040, 559049739264, 558092427712, 557130064384, 556162649280,
  555190182400, 554212663744, 553230093312, 552242471104, 551249797120, 550252071360, 549249293824, 548241464512, 547228583424, 546210650560,
  545187665920, 544159629504, 543126541312, 542088401344, 541045209600, 539996966080, 538943670784, 537885323712, 536821924864, 535753474240,
  534679971840, 533601417664, 532517811712, 531429153984, 530335444480, 529236683200, 528132870144, 527024005312, 525910088704, 524791120320,
  523667100160, 522538028224, 521403904512, 520264729024, 519120501760, 517971222720, 516816891904, 515657509312, 514493074944, 513323588800,
  512149050880, 510969461184, 509784819712, 508595126464, 507400381440, 506200584640, 504995736064, 503785835712, 502570883584, 501350879680,
  500125824000, 498895716544, 497660557312, 496420346304, 495175083520, 493924768960, 492669402624, 491408984512, 490143514624, 488872992960,
  487597419520, 486316794304, 485031117312, 483740388544, 482444608000, 481143775680, 479837891584, 478526955712, 477210968064, 475889928640,
  474563837440, 473232694464, 471896499712, 470555253184, 469208954880, 467857604800, 466501202944, 465139749312, 463773243904, 462401686720,
  461025077760, 459643417024, 458256704512, 456864940224, 455468124160, 454066256320, 452659336704, 451247365312, 449830342144, 448408267200,
  446981140480, 445548961984, 444111731712, 442669449664, 441222115840, 439769730240, 438312292864, 436849803712, 435382262784, 433909670080,
  432432025600, 430949329344, 429461581312, 427968781504, 426470929920, 424968026560, 423460071424, 421947064512, 420429005824, 418905895360,
  417377733120, 415844519104, 414306253312, 412762935744, 411214566400, 409661145280, 408102672384, 406539147712, 404970571264, 403396943040,
  401818263040, 400234531264, 398645747712, 397051912384, 395453025280, 393849086400, 392240095744, 390626053312, 389006959104, 387382813120,
  385753615360, 384119365824, 382480064512, 380835711424, 379186306560, 377531849920, 375872341504, 374207781312, 372538169344, 370863505600,
  369183790080, 367499022784, 365809203712, 364114332864, 362414410240, 360709435840, 358999409664, 357284331712, 355564201984, 353839020480,
  352108787200, 350373502144, 348633165312, 346887776704, 345137336320, 343381844160, 341621300224, 339855704512, 338085057024, 336309357760,
  334528606720, 332742803904, 330951949312, 329156042944, 327355084800, 325549074880, 323738013184, 321921899712, 320100734464, 318274517440,
  316443248640, 314606928064, 312765555712, 310919131584, 309067655680, 307211128000, 305349548544, 303482917312, 301611234304, 299734499520,
  297852712960, 295965874624, 294073984512, 292177042624, 290275048960, 288368003520, 286455906304, 284538757312, 282616556544, 280689304000,
  278756999680, 276819643584, 274877235712, 272929776064, 270977264640, 269019701440, 267057086464, 265089419712, 263116701184, 261138930880,
  259156108800, 257168234944, 255175309312, 253177331904, 251174302720, 249166221760, 247153089024, 245134904512, 243111668224, 241083380160,
  239050040320, 237011648704, 234968205312, 232919710144, 230866163200, 228807564480, 226743913984, 224675211712, 222601457664, 220522651840,
  218438794240, 216349884864, 214255923712, 212156910784, 210052846080, 207943729600, 205829561344, 203710341312, 201586069504, 199456745920,
  197322370560, 195182943424, 193038464512, 190888933824, 188734351360, 186574717120, 184410031104, 182240293312, 180065503744, 177885662400,
  175700769280, 173510824384, 171315827712, 169115779264, 166910679040, 164700527040, 162485323264, 160265067712, 158039760384, 155809401280,
  153573990400, 151333527744, 149088013312, 146837447104, 144581829120, 142321159360, 140055437824, 137784664512, 135508839424, 133227962560,
  130942033920, 128651053504, 126355021312, 124053937344, 121747801600, 119436614080, 117120374784, 114799083712, 112472740864, 110141346240,
  107804899840, 105463401664, 103116851712, 100765249984, 98408596480, 96046891200, 93680134144, 91308325312, 88931464704, 86549552320,
  84162588160, 81770572224, 79373504512, 76971385024, 74564213760, 72151990720, 69734715904, 67312389312, 64885010944, 62452580800,
  60015098880, 57572565184, 55124979712, 52672342464, 50214653440, 47751912640, 45284120064, 42811275712, 40333379584, 37850431680,
  35362432000, 32869380544, 30371277312, 27868122304, 25359915520, 22846656960, 20328346624, 17804984512, 15276570624, 12743104960,
  10204587520, 7661018304, 5112397312, 2558724544, 0]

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
[0, 364992004, 729264502, 1092817495, 1455650983, 1817764966, 2179159444, 2539834417, 2899789885, 3259025847,
  3617542304, 3975339256, 4332416703, 4688774645, 5044413082, 5399332014, 5753531441, 6107011363, 6459771780, 6811812692,
  7163134099, 7513736000, 7863618396, 8212781287, 8561224673, 8908948554, 9255952930, 9602237801, 9947803167, 10292649028,
  10636775384, 10980182235, 11322869581, 11664837422, 12006085758, 12346614590, 12686423917, 13025513739, 13363884056, 13701534868,
  14038466175, 14374677977, 14710170274, 15044943066, 15378996353, 15712330135, 16044944412, 16376839184, 16708014452, 17038470215,
  17368206473, 17697223226, 18025520474, 18353098217, 18679956455, 19006095188, 19331514416, 19656214139, 19980194357, 20303455070,
  20625996279, 20947817983, 21268920182, 21589302876, 21908966065, 22227909749, 22546133928, 22863638602, 23180423771, 23496489435,
  23811835594, 24126462247, 24440369395, 24753557038, 25066025176, 25377773809, 25688802937, 25999112560, 26308702678, 26617573290,
  26925724397, 27233155999, 27539868096, 27845860687, 28151133773, 28455687354, 28759521430, 29062636000, 29365031065, 29666706624,
  29967662678, 30267899227, 30567416270, 30866213808, 31164291840, 31461650367, 31758289388, 32054208904, 32349408915, 32643889420,
  32937650420, 33230691914, 33523013903, 33814616386, 34105499364, 34395662836, 34685106803, 34973831264, 35261836220, 35549121670,
  35835687615, 36121534054, 36406660988, 36691068416, 36974756339, 37257724756, 37539973668, 37821503075, 38102312976, 38382403372,
  38661774263, 38940425648, 39218357528, 39495569903, 39772062773, 40047836138, 40322889998, 40597224353, 40870839203, 41143734548,
  41415910388, 41687366723, 41958103553, 42228120878, 42497418699, 42765997015, 43033855826, 43300995133, 43567414935, 43833115232,
  44098096025, 44362357313, 44625899097, 44888721377, 45150824152, 45412207423, 45672871190, 45932815453, 46192040211, 46450545465,
  46708331215, 46965397461, 47221744203, 47477371441, 47732279175, 47986467404, 48239936129, 48492685350, 48744715067, 48996025280,
  49246615989, 49496487194, 49745638895, 49994071092, 50241783785, 50488776973, 50735050657, 50980604837, 51225439513, 51469554684,
  51712950351, 51955626514, 52197583172, 52438820326, 52679337975, 52919136119, 53158214759, 53396573894, 53634213524, 53871133649,
  54107334269, 54342815384, 54577576994, 54811619098, 55044941697, 55277544790, 55509428378, 55740592460, 55971037036, 56200762107,
  56429767672, 56658053731, 56885620283, 57112467329, 57338594869, 57564002902, 57788691429, 58012660449, 58235909962, 58458439969,
  58680250469, 58901341462, 59121712948, 59341364927, 59560297398, 59778510362, 59996003819, 60212777769, 60428832211, 60644167146,
  60858782573, 61072678493, 61285854905, 61498311810, 61710049207, 61921067097, 62131365479, 62340944354, 62549803721, 62757943581,
  62965363933, 63172064778, 63378046116, 63583307947, 63787850271, 63991673088, 64194776398, 64397160202, 64598824499, 64799769290,
  64999994575, 65199500354, 65398286627, 65596353394, 65793700656, 65990328412, 66186236664, 66381425411, 66575894653, 66769644391,
  66962674625, 67154985355, 67346576582, 67537448305, 67727600525, 67917033243, 68105746458, 68293740171, 68481014382, 68667569092,
  68853404300, 69038520007, 69222916213, 69406592918, 69589550123, 69771787828, 69953306032, 70134104737, 70314183942, 70493543647,
  70672183853, 70850104559, 71027305766, 71203787474, 71379549683, 71554592393, 71728915604, 71902519316, 72075403528, 72247568241,
  72419013455, 72589739170, 72759745385, 72929032101, 73097599317, 73265447033, 73432575249, 73598983964, 73764673178, 73929642891,
  74093893103, 74257423813, 74420235021, 74582326727, 74743698930, 74904351630, 75064284826, 75223498518, 75381992706, 75539767389,
  75696822566, 75853158237, 76008774402, 76163671060, 76317848210, 76471305852, 76624043985, 76776062609, 76927361723, 77077941327,
  77227801420, 77376942001, 77525363070, 77673064626, 77820046669, 77966309199, 78111852215, 78256675716, 78400779702, 78544164172,
  78686829126, 78828774564, 78970000485, 79110506889, 79250293776, 79389361145, 79527708996, 79665337329, 79802246143, 79938435439,
  80073905216, 80208655474, 80342686213, 80475997433, 80608589135, 80740461318, 80871613983, 81002047129, 81131760757, 81260754868,
  81389029461, 81516584537, 81643420097, 81769536141, 81894932670, 82019609684, 82143567184, 82266805171, 82389323645, 82511122608,
  82632202060, 82752562002, 82872202436, 82991123362, 83109324782, 83226806697, 83343569108, 83459612016, 83574935422, 83689539328,
  83803423736, 83916588647, 84029034062, 84140759983, 84251766411, 84362053348, 84471620795, 84580468754, 84688597226, 84796006213,
  84902695717, 85008665739, 85113916280, 85218447342, 85322258927, 85425351035, 85527723668, 85629376828, 85730310515, 85830524730,
  85930019474, 86028794748, 86126850553, 86224186889, 86320803757, 86416701157, 86511879088, 86606337551, 86700076546, 86793096072,
  86885396128, 86976976713, 87067837827, 87157979469, 87247401637, 87336104330, 87424087546, 87511351284, 87597895541, 87683720316,
  87768825606, 87853211409, 87936877723, 88019824545, 88102051873, 88183559703, 88264348033, 88344416860, 88423766181, 88502395993,
  88580306292, 88657497076, 88733968341, 88809720084, 88884752302, 88959064991, 89032658148, 89105531770, 89177685854, 89249120396,
  89319835393, 89389830842, 89459106740, 89527663084, 89595499871, 89662617099, 89729014764, 89794692865, 89859651398, 89923890362,
  89987409754, 90050209572, 90112289815, 90173650481, 90234291568, 90294213076, 90353415003, 90411897348, 90469660111, 90526703292,
  90583026891, 90638630907, 90693515341, 90747680194, 90801125467, 90853851160, 90905857276, 90957143816, 91007710782, 91057558176,
  91106686001, 91155094259, 91202782954, 91249752089, 91296001668, 91341531694, 91386342172, 91430433107, 91473804503, 91516456365,
  91558388699, 91599601510, 91640094804, 91679868587, 91718922865, 91757257645, 91794872933, 91831768736, 91867945062, 91903401917,
  91938139309, 91972157246, 92005455736, 92038034786, 92069894404, 92101034598, 92131455376, 92161156747, 92190138718, 92218401298,
  92245944494, 92272768315, 92298872768, 92324257861, 92348923602, 92372869998, 92396097056, 92418604783, 92440393185, 92461462269,
  92481812041, 92501442506, 92520353669, 92538545534, 92556018105, 92572771386, 92588805378, 92604120084, 92618715504, 92632591638,
  92645748485, 92658186043, 92669904309, 92680903278, 92691182945, 92700743302, 92709584341, 92717706052, 92725108422, 92731791438,
  92737755085, 92742999346, 92747524204, 92751329641, 92754415636, 92756782170, 92758429221, 92759356768, 92759564790, 92759053264,
  92757822168, 92755871479, 92753201175, 92749811233, 92745701631, 92740872348, 92735323361, 92729054650, 92722066194, 92714357973,
  92705929968, 92696782160, 92686914531, 92676327065, 92665019745, 92652992556, 92640245485, 92626778518, 92612591643, 92597684850,
  92582058129, 92565711472, 92548644872, 92530858323, 92512351821, 92493125363, 92473178947, 92452512573, 92431126242, 92409019956,
  92386193720, 92362647539, 92338381420, 92313395372, 92287689405, 92261263530, 92234117761, 92206252113, 92177666602, 92148361245,
  92118336061, 92087591071, 92056126297, 92023941762, 91991037491, 91957413509, 91923069844, 91888006524, 91852223578, 91815721037,
  91778498932, 91740557296, 91701896162, 91662515565, 91622415541, 91581596125, 91540057354, 91497799266, 91454821899, 91411125291,
  91366709482, 91321574511, 91275720417, 91229147241, 91181855022, 91133843800, 91085113615, 91035664506, 90985496513, 90934609675,
  90883004030, 90830679616, 90777636471, 90723874630, 90669394128, 90614195000, 90558277279, 90501640996, 90444286181, 90386212863,
  90327421067, 90267910819, 90207682141, 90146735053, 90085069573, 90022685716, 89959583494, 89895762916, 89831223988, 89765966713,
  89699991090, 89633297113, 89565884774, 89497754060, 89428904953, 89359337430, 89289051463, 89218047019, 89146324060, 89073882541,
  89000722410, 88926843610, 88852246076, 88776929736, 88700894510, 88624140309, 88546667037, 88468474587, 88389562843, 88309931679,
  88229580958, 88148510531, 88066720237, 87984209901, 87900979334, 87817028332, 87732356675, 87646964124, 87560850460, 87474015480,
  87386459000, 87298180851, 87209180881, 87119458953, 87029014951, 86937848770, 86845960319, 86753349522, 86660016317, 86565960655,
  86471182501, 86375681833, 86279458641, 86182512927, 86084844704, 85986453998, 85887340844, 85787505290, 85686947392, 85585667216,
  85483664839, 85380940345, 85277493828, 85173325390, 85068435141, 84962823198, 84856489686, 84749434737, 84641658490, 84533161089,
  84423942684, 84314003431, 84203343492, 84091963032, 83979862221, 83867041233, 83753500246, 83639239442, 83524259010, 83408559153,
  83292140074, 83175001977, 83057145068, 82938569553, 82819275638, 82699263530, 82578533433, 82457085557, 82334920110, 82212037298,
  82088437324, 81964120390, 81839086692, 81713336426, 81586869783, 81459686950, 81331788110, 81203173441, 81073843117, 80943797306,
  80813036170, 80681559866, 80549368543, 80416462347, 80282841417, 80148505884, 80013455871, 79877691491, 79741212848, 79604020038,
  79466113146, 79327492246, 79188157400, 79048108660, 78907346067, 78765869648, 78623679417, 78480775374, 78337157508, 78192825794,
  78047780188, 77902020633, 77755547055, 77608359361, 77460457444, 77311841175, 77162510410, 77012464982, 76861704705, 76710229373,
  76558038756, 76405132602, 76251510636, 76097172558, 75942118042, 75786346736, 75629858261, 75472652208, 75314728139, 75156085587,
  74996724051, 74836642998, 74675841858, 74514320025, 74352076854, 74189111660, 74025423717, 73861012254, 73695876453, 73530015449,
  73363428325, 73196114111, 73028071777, 72859300235, 72689798331, 72519564842, 72348598472, 72176897847, 72004461508, 71831287903,
  71657375381, 71482722182, 71307326423, 71131186088, 70954299007, 70776662837, 70598275022, 70419137685, 70239252994, 70058622997,
  69877249581, 69695134678, 69512280184, 69328688678, 69144361379, 68959300112, 68773506667, 68586982797, 68399730215, 68211750600,
  68023045591, 67833616791, 67643465720, 67452593905, 67261002837, 67068693969, 66875668715, 66681928452, 66487474470, 66292308071,
  66096430517, 65899843033, 65702546804, 65504542927, 65305832510, 65106416622, 64906296293, 64705472513, 64503946233, 64301718363,
  64098789774, 63895161243, 63690833559, 63485807470, 63280083684, 63073662867, 62866545643, 62658733269, 62450227518, 62241028754,
  62031137413, 61820553772, 61609278063, 61397310591, 61184651497, 60971300876, 60757259508, 60542527389, 60327104467, 60110990642,
  59894185766, 59676689641, 59458502019, 59239622734, 59020051435, 58799787718, 58578831128, 58357181292, 58134837644, 57911799563,
  57688066513, 57463637757, 57238512941, 57012691353, 56786172070, 56558954107, 56331036414, 56102417877, 55873097475, 55643073959,
  55412346008, 55180912232, 54948771168, 54715921450, 54482361462, 54248089508, 54013103812, 53777402780, 53540984604, 53303846988,
  53065987966, 52827405383, 52588096815, 52348060055, 52107292452, 51865791646, 51623554724, 51380578957, 51136861418, 50892399040,
  50647188659, 50401226947, 50154510407, 49907035423, 49658798224, 49409794882, 49160021314, 48909473222, 48658146308, 48406035883,
  48153137049, 47899444688, 47644953445, 47389657713, 47133551623, 46876629015, 46618883427, 46360308068, 46100895880, 45840639307,
  45579530374, 45317560654, 45054721218, 44791002585, 44526394667, 44260886696, 43994467174, 43727123683, 43458842816, 43189610023,
  42919409408, 42648223484, 42376032810, 42102815542, 41828546769, 41553196794, 41277371171, 41001077822, 40724303368, 40447028825,
  40169262134, 39891000414, 39612334361, 39333089674, 39053346640, 38773102246, 38492353440, 38211097126, 37929330167, 37647049380,
  37364251540, 37080927471, 36797079761, 36512705041, 36227799895, 35942360855, 35656384402, 35369860773, 35082792541, 34795176025,
  34507007499, 34218283154, 33928992669, 33639138603, 33348716992, 33057723781, 32766154861, 32474006056, 32181273124, 31887951748,
  31594030615, 31299512197, 31004391956, 30708665273, 30412327448, 30115373700, 29817886935, 29519935531, 29221338150, 28922104404,
  28622214014, 28321661479, 28020456587, 27718578250, 27416020675, 27112872978, 26809033967, 26504497461, 26199257184, 25893306698,
  25586639448, 25279248757, 24971144922, 24662303780, 24352718210, 24042380896, 23731302393, 23419457020, 23106836988, 22793453005,
  22479278133, 22164361565, 21848656442, 21532134508, 21214786758, 20896603914, 20577576480, 20257715566, 19936990261, 19615390283,
  19292905092, 18969523807, 18645257740, 18320072877, 17993957361, 17666899004, 17338919548, 17009989843, 16680044506, 16349124085,
  16017202108, 15684241460, 15350268000, 15015221568, 14679137588, 14341941665, 14003654999, 13664248800, 13323702244, 12981999421,
  12639116058, 12295026678, 11949712383, 11603149539, 11255313647, 10906180982, 10555719233, 10203924364, 9850741044, 9496137444,
  9140080006, 8782532996, 8423458219, 8062815895, 7700562469, 7336652516, 6971036697, 6603673566, 6234491259, 5863427978,
  5490416694, 5115383885, 4738248862, 4358923200, 3977308337, 3593298713, 3206763233, 2817560932, 2425529708, 2030479975,
  1632189212, 1230385759, 824737838, 414824982, 0]

private def eVec130 : List Nat :=
[0, 3792134, 7581059, 11366741, 15149146, 18928240, 22703989, 26476358, 30245314, 34010822,
  37772849, 41531362, 45286325, 49037706, 52785472, 56529587, 60270020, 64006736, 67739702, 71468885,
  75194252, 78915770, 82633405, 86347124, 90056895, 93762684, 97464459, 101162187, 104855835, 108545370,
  112230761, 115911974, 119588978, 123261739, 126930225, 130594405, 134254246, 137909716, 141560783, 145207415,
  148849580, 152487247, 156120383, 159748957, 163372938, 166992293, 170606992, 174217003, 177822294, 181422835,
  185018595, 188609541, 192195644, 195776872, 199353195, 202924581, 206491000, 210052421, 213608814, 217160148,
  220706393, 224247518, 227783493, 231314289, 234839874, 238360219, 241875293, 245385068, 248889512, 252388598,
  255882293, 259370570, 262853398, 266330749, 269802592, 273268899, 276729640, 280184787, 283634310, 287078180,
  290516368, 293948846, 297375584, 300796555, 304211730, 307621079, 311024576, 314422191, 317813896, 321199663,
  324579464, 327953271, 331321057, 334682792, 338038450, 341388003, 344731423, 348068683, 351399756, 354724613,
  358043228, 361355574, 364661623, 367961349, 371254725, 374541723, 377822318, 381096482, 384364188, 387625411,
  390880124, 394128301, 397369915, 400604941, 403833351, 407055121, 410270224, 413478635, 416680328, 419875277,
  423063456, 426244841, 429419406, 432587125, 435747974, 438901927, 442048959, 445189046, 448322163, 451448284,
  454567385, 457679442, 460784430, 463882325, 466973102, 470056738, 473133207, 476202487, 479264553, 482319381,
  485366948, 488407230, 491440203, 494465843, 497484129, 500495035, 503498539, 506494618, 509483249, 512464409,
  515438075, 518404224, 521362833, 524313881, 527257344, 530193200, 533121428, 536042004, 538954906, 541860113,
  544757603, 547647354, 550529344, 553403551, 556269955, 559128532, 561979263, 564822126, 567657100, 570484163,
  573303296, 576114476, 578917683, 581712896, 584500095, 587279260, 590050369, 592813403, 595568341, 598315164,
  601053851, 603784382, 606506737, 609220898, 611926843, 614624555, 617314012, 619995196, 622668088, 625332668,
  627988918, 630636818, 633276349, 635907494, 638530232, 641144547, 643750418, 646347828, 648936759, 651517191,
  654089109, 656652492, 659207324, 661753586, 664291262, 666820332, 669340781, 671852590, 674355742, 676850221,
  679336008, 681813087, 684281441, 686741054, 689191908, 691633987, 694067274, 696491754, 698907410, 701314225,
  703712183, 706101270, 708481468, 710852761, 713215135, 715568574, 717913061, 720248582, 722575122, 724892665,
  727201196, 729500700, 731791162, 734072568, 736344903, 738608151, 740862300, 743107334, 745343238, 747570000,
  749787604, 751996038, 754195286, 756385335, 758566172, 760737782, 762900153, 765053272, 767197123, 769331696,
  771456976, 773572950, 775679607, 777776932, 779864913, 781943538, 784012795, 786072670, 788123152, 790164228,
  792195887, 794218117, 796230905, 798234240, 800228110, 802212504, 804187410, 806152817, 808108714, 810055090,
  811991933, 813919232, 815836977, 817745158, 819643763, 821532782, 823412204, 825282019, 827142218, 828992789,
  830833723, 832665011, 834486641, 836298605, 838100892, 839893494, 841676401, 843449604, 845213093, 846966859,
  848710894, 850445188, 852169733, 853884520, 855589541, 857284787, 858970249, 860645920, 862311791, 863967854,
  865614101, 867250525, 868877117, 870493870, 872100776, 873697829, 875285020, 876862342, 878429789, 879987353,
  881535027, 883072804, 884600678, 886118643, 887626690, 889124815, 890613011, 892091271, 893559590, 895017961,
  896466378, 897904837, 899333330, 900751853, 902160400, 903558965, 904947543, 906326130, 907694719, 909053307,
  910401887, 911740456, 913069008, 914387539, 915696045, 916994521, 918282963, 919561367, 920829728, 922088042,
  923336307, 924574517, 925802670, 927020762, 928228789, 929426748, 930614635, 931792448, 932960184, 934117838,
  935265410, 936402895, 937530292, 938647597, 939754809, 940851924, 941938941, 943015857, 944082671, 945139380,
  946185983, 947222477, 948248862, 949265135, 950271295, 951267342, 952253272, 953229086, 954194782, 955150360,
  956095818, 957031156, 957956373, 958871468, 959776441, 960671292, 961556021, 962430626, 963295109, 964149469,
  964993706, 965827820, 966651813, 967465683, 968269433, 969063061, 969846570, 970619960, 971383231, 972136385,
  972879423, 973612347, 974335156, 975047853, 975750440, 976442917, 977125287, 977797551, 978459712, 979111770,
  979753729, 980385590, 981007356, 981619029, 982220611, 982812105, 983393514, 983964841, 984526087, 985077257,
  985618354, 986149379, 986670338, 987181232, 987682066, 988172842, 988653565, 989124239, 989584866, 990035452,
  990475999, 990906512, 991326996, 991737454, 992137891, 992528312, 992908720, 993279121, 993639519, 993989920,
  994330328, 994660748, 994981186, 995291646, 995592134, 995882655, 996163215, 996433820, 996694475, 996945186,
  997185959, 997416800, 997637714, 997848709, 998049790, 998240964, 998422237, 998593616, 998755107, 998906717,
  999048452, 999180321, 999302330, 999414485, 999516794, 999609265, 999691904, 999764719, 999827718, 999880908,
  999924297, 999957893, 999981703, 999995736, 1000000000, 999994503, 999979252, 999954257, 999919526, 999875068,
  999820890, 999757002, 999683412, 999600129, 999507163, 999404522, 999292215, 999170251, 999038641, 998897392,
  998746515, 998586019, 998415914, 998236209, 998046914, 997848039, 997639594, 997421589, 997194034, 996956940,
  996710316, 996454172, 996188520, 995913370, 995628732, 995334617, 995031036, 994718000, 994395518, 994063604,
  993722266, 993371518, 993011369, 992641831, 992262915, 991874634, 991476998, 991070019, 990653708, 990228079,
  989793141, 989348908, 988895391, 988432603, 987960555, 987479261, 986988731, 986488979, 985980018, 985461859,
  984934516, 984398002, 983852328, 983297509, 982733557, 982160485, 981578307, 980987035, 980386684, 979777266,
  979158796, 978531286, 977894751, 977249204, 976594659, 975931131, 975258632, 974577178, 973886782, 973187458,
  972479222, 971762088, 971036069, 970301181, 969557438, 968804855, 968043448, 967273230, 966494216, 965706423,
  964909864, 964104556, 963290513, 962467752, 961636286, 960796133, 959947306, 959089823, 958223699, 957348950,
  956465591, 955573638, 954673109, 953764018, 952846381, 951920216, 950985538, 950042364, 949090710, 948130593,
  947162029, 946185036, 945199628, 944205825, 943203641, 942193095, 941174203, 940146982, 939111449, 938067622,
  937015517, 935955152, 934886545, 933809712, 932724671, 931631439, 930530035, 929420475, 928302778, 927176961,
  926043041, 924901038, 923750968, 922592849, 921426700, 920252538, 919070382, 917880250, 916682160, 915476129,
  914262177, 913040322, 911810582, 910572976, 909327521, 908074237, 906813141, 905544254, 904267592, 902983175,
  901691022, 900391151, 899083581, 897768331, 896445420, 895114866, 893776689, 892430907, 891077540, 889716606,
  888348125, 886972115, 885588596, 884197588, 882799108, 881393176, 879979813, 878559036, 877130865, 875695320,
  874252421, 872802186, 871344638, 869879794, 868407676, 866928304, 865441699, 863947880, 862446869, 860938686,
  859423352, 857900889, 856371317, 854834657, 853290932, 851740161, 850182367, 848617571, 847045795, 845467060,
  843881389, 842288803, 840689324, 839082974, 837469775, 835849750, 834222920, 832589308, 830948937, 829301828,
  827648003, 825987487, 824320300, 822646467, 820966008, 819278948, 817585308, 815885112, 814178383, 812465142,
  810745414, 809019221, 807286586, 805547531, 803802081, 802050258, 800292085, 798527585, 796756781, 794979697,
  793196356, 791406780, 789610993, 787809018, 786000878, 784186596, 782366197, 780539702, 778707135, 776868520,
  775023879, 773173236, 771316614, 769454037, 767585526, 765711107, 763830801, 761944632, 760052624, 758154799,
  756251181, 754341792, 752426657, 750505797, 748579237, 746646999, 744709107, 742765582, 740816450, 738861732,
  736901451, 734935631, 732964294, 730987464, 729005162, 727017413, 725024239, 723025663, 721021707, 719012395,
  716997749, 714977791, 712952545, 710922033, 708886277, 706845300, 704799126, 702747775, 700691271, 698629636,
  696562892, 694491062, 692414168, 690332232, 688245276, 686153323, 684056395, 681954513, 679847700, 677735977,
  675619367, 673497892, 671371573, 669240432, 667104491, 664963772, 662818295, 660668084, 658513158, 656353541,
  654189253, 652020315, 649846749, 647668576, 645485818, 643298495, 641106629, 638910255, 636709407, 634504120,
  632294427, 630080364, 627861962, 625639257, 623412280, 621181065, 618945645, 616706051, 614462316, 612214471,
  609962549, 607706580, 605446596, 603182628, 600914706, 598642861, 596367122, 594087520, 591804085, 589516846,
  587225832, 584931073, 582632596, 580330432, 578024607, 575715151, 573402091, 571085454, 568765270, 566441563,
  564114363, 561783695, 559449587, 557112065, 554771154, 552426882, 550079274, 547728355, 545374151, 543016688,
  540655991, 538292083, 535924991, 533554738, 531181349, 528804848, 526425259, 524042606, 521656912, 519268200,
  516876495, 514481818, 512084193, 509683642, 507280188, 504873854, 502464661, 500052631, 497637786, 495220149,
  492799739, 490376580, 487950691, 485522094, 483090809, 480656858, 478220261, 475781038, 473339209, 470894795,
  468447815, 465998289, 463546237, 461091678, 458634631, 456175116, 453713151, 451248756, 448781948, 446312747,
  443841171, 441367239, 438890967, 436412375, 433931481, 431448301, 428962854, 426475156, 423985226, 421493081,
  418998737, 416502211, 414003521, 411502682, 408999712, 406494626, 403987441, 401478174, 398966840, 396453455,
  393938034, 391420595, 388901151, 386379719, 383856313, 381330950, 378803643, 376274409, 373743261, 371210215,
  368675285, 366138485, 363599830, 361059335, 358517013, 355972879, 353426945, 350879228, 348329739, 345778492,
  343225502, 340670781, 338114344, 335556202, 332996369, 330434859, 327873349, 325311839, 322750329, 320188819,
  317627309, 315065799, 312504289, 309942779, 307381269, 304819759, 302258249, 299696739, 297135229, 294573719,
  292012209, 289450699, 286889189, 284327679, 281766169, 279204659, 276643149, 274081639, 271520129, 268958619,
  266397109, 263835599, 261274089, 258712579, 256151069, 253589559, 251028049, 248466539, 245905029, 243343519,
  240782009, 238220499, 235658989, 233097479, 230535969, 227974459, 225412949, 222851439, 220289929, 217728419,
  215166909, 212605399, 210043889, 207482379, 204920869, 202359359, 199797849, 197236339, 194674829, 192113319,
  189551809, 186990299, 184428789, 181867279, 179305769, 176744259, 174182748, 171621237, 169059726, 166498215,
  163936704, 161375193, 158813682, 156252171, 153690660, 151129149, 148567638, 146006127, 143444616, 140883105,
  138321594, 135760083, 133198572, 130637061, 128075550, 125514039, 122952528, 120391017, 117829506, 115267995,
  112706484, 110144973, 107583462, 105021951, 102460440, 99898929, 97337418, 94775907, 92214396, 89652885,
  87091374, 84529863, 81968352, 79406841, 76845330, 74283819, 71722308, 69160797, 66599286, 64037775,
  61476264, 58914753, 56353242, 53791731, 51230220, 48668709, 46107198, 43545687, 40984176, 38422665,
  35861154, 33299643, 30738132, 28176621, 25615110, 23053599, 20492088, 17930577, 15369066, 12807555,
  10246044, 7684533, 5123022, 2561511, 0]

private def u130 : List Nat :=
[0, 364992005, 729264503, 1092817496, 1455650984, 1817764967, 2179159445, 2539834418, 2899789886, 3259025848,
  3617542305, 3975339257, 4332416705, 4688774647, 5044413084, 5399332016, 5753531443, 6107011365, 6459771782, 6811812694,
  7163134101, 7513736002, 7863618398, 8212781289, 8561224676, 8908948557, 9255952933, 9602237804, 9947803170, 10292649031,
  10636775387, 10980182238, 11322869584, 11664837425, 12006085761, 12346614594, 12686423921, 13025513743, 13363884060, 13701534872,
  14038466179, 14374677981, 14710170278, 15044943070, 15378996357, 15712330139, 16044944416, 16376839189, 16708014457, 17038470220,
  17368206478, 17697223231, 18025520479, 18353098222, 18679956460, 19006095193, 19331514421, 19656214144, 19980194362, 20303455075,
  20625996285, 20947817989, 21268920188, 21589302882, 21908966071, 22227909755, 22546133934, 22863638608, 23180423777, 23496489441,
  23811835600, 24126462253, 24440369402, 24753557045, 25066025183, 25377773816, 25688802944, 25999112567, 26308702685, 26617573297,
  26925724404, 27233156006, 27539868103, 27845860694, 28151133780, 28455687362, 28759521438, 29062636008, 29365031073, 29666706632,
  29967662686, 30267899235, 30567416278, 30866213816, 31164291848, 31461650375, 31758289396, 32054208913, 32349408924, 32643889429,
  32937650429, 33230691923, 33523013912, 33814616395, 34105499373, 34395662845, 34685106812, 34973831273, 35261836229, 35549121679,
  35835687624, 36121534064, 36406660998, 36691068426, 36974756349, 37257724766, 37539973678, 37821503085, 38102312986, 38382403382,
  38661774273, 38940425658, 39218357538, 39495569913, 39772062784, 40047836149, 40322890009, 40597224364, 40870839214, 41143734559,
  41415910399, 41687366734, 41958103564, 42228120889, 42497418710, 42765997026, 43033855837, 43300995144, 43567414947, 43833115244,
  44098096037, 44362357325, 44625899109, 44888721389, 45150824164, 45412207435, 45672871202, 45932815465, 46192040223, 46450545477,
  46708331227, 46965397473, 47221744215, 47477371454, 47732279188, 47986467417, 48239936142, 48492685363, 48744715080, 48996025293,
  49246616002, 49496487207, 49745638908, 49994071105, 50241783798, 50488776986, 50735050670, 50980604850, 51225439527, 51469554698,
  51712950365, 51955626528, 52197583186, 52438820340, 52679337989, 52919136133, 53158214773, 53396573908, 53634213538, 53871133663,
  54107334283, 54342815398, 54577577008, 54811619113, 55044941712, 55277544805, 55509428393, 55740592475, 55971037051, 56200762122,
  56429767687, 56658053746, 56885620298, 57112467344, 57338594884, 57564002917, 57788691444, 58012660464, 58235909977, 58458439984,
  58680250485, 58901341478, 59121712964, 59341364943, 59560297414, 59778510378, 59996003835, 60212777785, 60428832227, 60644167162,
  60858782589, 61072678509, 61285854921, 61498311826, 61710049223, 61921067113, 62131365495, 62340944371, 62549803738, 62757943598,
  62965363950, 63172064795, 63378046133, 63583307964, 63787850288, 63991673105, 64194776415, 64397160219, 64598824516, 64799769307,
  64999994592, 65199500371, 65398286644, 65596353411, 65793700673, 65990328429, 66186236682, 66381425429, 66575894671, 66769644409,
  66962674643, 67154985373, 67346576600, 67537448323, 67727600543, 67917033261, 68105746476, 68293740189, 68481014400, 68667569110,
  68853404318, 69038520025, 69222916231, 69406592936, 69589550141, 69771787846, 69953306051, 70134104756, 70314183961, 70493543666,
  70672183872, 70850104578, 71027305785, 71203787493, 71379549702, 71554592412, 71728915623, 71902519335, 72075403547, 72247568260,
  72419013474, 72589739189, 72759745404, 72929032120, 73097599336, 73265447052, 73432575268, 73598983983, 73764673198, 73929642911,
  74093893123, 74257423833, 74420235041, 74582326747, 74743698950, 74904351650, 75064284846, 75223498538, 75381992726, 75539767409,
  75696822586, 75853158257, 76008774422, 76163671080, 76317848230, 76471305872, 76624044005, 76776062629, 76927361743, 77077941347,
  77227801440, 77376942021, 77525363090, 77673064647, 77820046690, 77966309220, 78111852236, 78256675737, 78400779723, 78544164193,
  78686829147, 78828774585, 78970000506, 79110506910, 79250293797, 79389361166, 79527709017, 79665337350, 79802246164, 79938435460,
  80073905237, 80208655495, 80342686234, 80475997454, 80608589156, 80740461339, 80871614004, 81002047150, 81131760778, 81260754889,
  81389029482, 81516584558, 81643420119, 81769536163, 81894932692, 82019609706, 82143567206, 82266805193, 82389323667, 82511122630,
  82632202082, 82752562024, 82872202458, 82991123384, 83109324804, 83226806719, 83343569130, 83459612038, 83574935444, 83689539350,
  83803423758, 83916588669, 84029034084, 84140760005, 84251766433, 84362053370, 84471620817, 84580468776, 84688597248, 84796006235,
  84902695739, 85008665761, 85113916302, 85218447364, 85322258949, 85425351057, 85527723690, 85629376850, 85730310537, 85830524752,
  85930019496, 86028794771, 86126850576, 86224186912, 86320803780, 86416701180, 86511879111, 86606337574, 86700076569, 86793096095,
  86885396151, 86976976736, 87067837850, 87157979492, 87247401660, 87336104353, 87424087569, 87511351307, 87597895564, 87683720339,
  87768825629, 87853211432, 87936877746, 88019824568, 88102051896, 88183559726, 88264348056, 88344416883, 88423766204, 88502396016,
  88580306315, 88657497099, 88733968364, 88809720107, 88884752325, 88959065014, 89032658171, 89105531793, 89177685877, 89249120419,
  89319835416, 89389830865, 89459106763, 89527663107, 89595499894, 89662617122, 89729014787, 89794692888, 89859651421, 89923890385,
  89987409777, 90050209595, 90112289838, 90173650504, 90234291591, 90294213099, 90353415026, 90411897371, 90469660134, 90526703315,
  90583026914, 90638630930, 90693515364, 90747680217, 90801125490, 90853851183, 90905857299, 90957143839, 91007710805, 91057558199,
  91106686024, 91155094282, 91202782977, 91249752112, 91296001691, 91341531717, 91386342195, 91430433130, 91473804526, 91516456388,
  91558388722, 91599601533, 91640094827, 91679868610, 91718922888, 91757257668, 91794872956, 91831768759, 91867945085, 91903401940,
  91938139332, 91972157269, 92005455759, 92038034809, 92069894427, 92101034621, 92131455399, 92161156770, 92190138741, 92218401321,
  92245944517, 92272768338, 92298872791, 92324257884, 92348923625, 92372870021, 92396097079, 92418604806, 92440393208, 92461462292,
  92481812064, 92501442529, 92520353692, 92538545557, 92556018128, 92572771409, 92588805401, 92604120107, 92618715527, 92632591661,
  92645748508, 92658186066, 92669904332, 92680903301, 92691182968, 92700743325, 92709584364, 92717706075, 92725108445, 92731791461,
  92737755108, 92742999369, 92747524227, 92751329664, 92754415659, 92756782193, 92758429244, 92759356791, 92759564813, 92759053287,
  92757822191, 92755871502, 92753201198, 92749811256, 92745701654, 92740872371, 92735323384, 92729054673, 92722066217, 92714357996,
  92705929991, 92696782183, 92686914554, 92676327088, 92665019768, 92652992579, 92640245508, 92626778541, 92612591666, 92597684873,
  92582058152, 92565711495, 92548644895, 92530858346, 92512351844, 92493125386, 92473178970, 92452512596, 92431126265, 92409019979,
  92386193743, 92362647562, 92338381443, 92313395395, 92287689428, 92261263553, 92234117784, 92206252136, 92177666625, 92148361268,
  92118336084, 92087591094, 92056126320, 92023941785, 91991037514, 91957413532, 91923069867, 91888006547, 91852223601, 91815721060,
  91778498954, 91740557318, 91701896184, 91662515587, 91622415563, 91581596147, 91540057376, 91497799288, 91454821921, 91411125313,
  91366709504, 91321574533, 91275720439, 91229147263, 91181855044, 91133843822, 91085113637, 91035664528, 90985496535, 90934609697,
  90883004052, 90830679638, 90777636493, 90723874652, 90669394150, 90614195022, 90558277301, 90501641018, 90444286203, 90386212885,
  90327421089, 90267910841, 90207682163, 90146735075, 90085069595, 90022685738, 89959583516, 89895762938, 89831224010, 89765966735,
  89699991112, 89633297134, 89565884795, 89497754081, 89428904974, 89359337451, 89289051484, 89218047040, 89146324081, 89073882562,
  89000722431, 88926843631, 88852246097, 88776929757, 88700894531, 88624140330, 88546667058, 88468474608, 88389562864, 88309931700,
  88229580979, 88148510552, 88066720258, 87984209922, 87900979355, 87817028353, 87732356696, 87646964145, 87560850481, 87474015501,
  87386459021, 87298180872, 87209180902, 87119458974, 87029014971, 86937848790, 86845960339, 86753349542, 86660016337, 86565960675,
  86471182521, 86375681853, 86279458661, 86182512947, 86084844724, 85986454018, 85887340864, 85787505310, 85686947412, 85585667236,
  85483664859, 85380940365, 85277493848, 85173325410, 85068435161, 84962823218, 84856489706, 84749434757, 84641658510, 84533161109,
  84423942704, 84314003450, 84203343511, 84091963051, 83979862240, 83867041252, 83753500265, 83639239461, 83524259029, 83408559172,
  83292140093, 83175001996, 83057145087, 82938569572, 82819275657, 82699263549, 82578533452, 82457085576, 82334920129, 82212037317,
  82088437343, 81964120409, 81839086711, 81713336445, 81586869802, 81459686969, 81331788128, 81203173459, 81073843135, 80943797324,
  80813036188, 80681559884, 80549368561, 80416462365, 80282841435, 80148505902, 80013455889, 79877691509, 79741212866, 79604020056,
  79466113164, 79327492264, 79188157418, 79048108678, 78907346085, 78765869666, 78623679435, 78480775392, 78337157526, 78192825811,
  78047780205, 77902020650, 77755547072, 77608359378, 77460457461, 77311841192, 77162510427, 77012464999, 76861704722, 76710229390,
  76558038773, 76405132619, 76251510653, 76097172575, 75942118059, 75786346753, 75629858278, 75472652225, 75314728156, 75156085604,
  74996724068, 74836643014, 74675841874, 74514320041, 74352076870, 74189111676, 74025423733, 73861012270, 73695876469, 73530015465,
  73363428341, 73196114127, 73028071793, 72859300251, 72689798347, 72519564858, 72348598488, 72176897863, 72004461524, 71831287919,
  71657375397, 71482722197, 71307326438, 71131186103, 70954299022, 70776662852, 70598275037, 70419137700, 70239253009, 70058623012,
  69877249596, 69695134693, 69512280199, 69328688693, 69144361394, 68959300127, 68773506682, 68586982812, 68399730230, 68211750615,
  68023045606, 67833616805, 67643465734, 67452593919, 67261002851, 67068693983, 66875668729, 66681928466, 66487474484, 66292308085,
  66096430531, 65899843047, 65702546818, 65504542941, 65305832524, 65106416636, 64906296307, 64705472527, 64503946247, 64301718377,
  64098789787, 63895161256, 63690833572, 63485807483, 63280083697, 63073662880, 62866545656, 62658733282, 62450227531, 62241028767,
  62031137426, 61820553785, 61609278076, 61397310604, 61184651510, 60971300889, 60757259521, 60542527402, 60327104479, 60110990654,
  59894185778, 59676689653, 59458502031, 59239622746, 59020051447, 58799787730, 58578831140, 58357181304, 58134837656, 57911799575,
  57688066525, 57463637769, 57238512953, 57012691365, 56786172082, 56558954119, 56331036425, 56102417888, 55873097486, 55643073970,
  55412346019, 55180912243, 54948771179, 54715921461, 54482361473, 54248089519, 54013103823, 53777402791, 53540984615, 53303846999,
  53065987977, 52827405394, 52588096826, 52348060066, 52107292462, 51865791656, 51623554734, 51380578967, 51136861428, 50892399050,
  50647188669, 50401226957, 50154510417, 49907035433, 49658798234, 49409794892, 49160021324, 48909473232, 48658146318, 48406035893,
  48153137059, 47899444698, 47644953454, 47389657722, 47133551632, 46876629024, 46618883436, 46360308077, 46100895889, 45840639316,
  45579530383, 45317560663, 45054721227, 44791002594, 44526394676, 44260886705, 43994467183, 43727123692, 43458842825, 43189610031,
  42919409416, 42648223492, 42376032818, 42102815550, 41828546777, 41553196802, 41277371179, 41001077830, 40724303376, 40447028833,
  40169262142, 39891000422, 39612334369, 39333089682, 39053346648, 38773102254, 38492353447, 38211097133, 37929330174, 37647049387,
  37364251547, 37080927478, 36797079768, 36512705048, 36227799902, 35942360862, 35656384409, 35369860780, 35082792548, 34795176032,
  34507007506, 34218283161, 33928992676, 33639138609, 33348716998, 33057723787, 32766154867, 32474006062, 32181273130, 31887951754,
  31594030621, 31299512203, 31004391962, 30708665279, 30412327454, 30115373706, 29817886941, 29519935537, 29221338156, 28922104410,
  28622214019, 28321661484, 28020456592, 27718578255, 27416020680, 27112872983, 26809033972, 26504497466, 26199257189, 25893306703,
  25586639453, 25279248762, 24971144927, 24662303785, 24352718215, 24042380901, 23731302398, 23419457024, 23106836992, 22793453009,
  22479278137, 22164361569, 21848656446, 21532134512, 21214786762, 20896603918, 20577576484, 20257715570, 19936990265, 19615390287,
  19292905096, 18969523811, 18645257744, 18320072881, 17993957364, 17666899007, 17338919551, 17009989846, 16680044509, 16349124088,
  16017202111, 15684241463, 15350268003, 15015221571, 14679137591, 14341941668, 14003655002, 13664248803, 13323702247, 12981999424,
  12639116061, 12295026680, 11949712385, 11603149541, 11255313649, 10906180984, 10555719235, 10203924366, 9850741046, 9496137446,
  9140080008, 8782532998, 8423458221, 8062815897, 7700562471, 7336652518, 6971036699, 6603673568, 6234491260, 5863427979,
  5490416695, 5115383886, 4738248863, 4358923201, 3977308338, 3593298714, 3206763234, 2817560933, 2425529709, 2030479976,
  1632189213, 1230385760, 824737839, 414824983, 0]

private def c170_m0 : List Nat :=
[0, 312673364, 624739433, 936198125, 1247049358, 1557293048, 1866929114, 2175957474, 2484378045, 2792190746,
  3099395496, 3405992213, 3711980816, 4017361224, 4322133357, 4626297134, 4929852474, 5232799298, 5535137526, 5836867078,
  6137987874, 6438499835, 6738402882, 7037696936, 7336381919, 7634457752, 7931924356, 8228781654, 8525029567, 8820668018,
  9115696929, 9410116223, 9703925823, 9997125652, 10289715633, 10581695689, 10873065745, 11163825724, 11453975550, 11743515148,
  12032444442, 12320763356, 12608471816, 12895569746, 13182057072, 13467933720, 13753199615, 14037854683, 14321898850, 14605332043,
  14888154188, 15170365212, 15451965041, 15732953603, 16013330825, 16293096635, 16572250961, 16850793730, 17128724871, 17406044313,
  17682751984, 17958847812, 18234331727, 18509203658, 18783463535, 19057111287, 19330146845, 19602570138, 19874381097, 20145579653,
  20416165736, 20686139278, 20955500210, 21224248463, 21492383969, 21759906660, 22026816468, 22293113326, 22558797166, 22823867921,
  23088325525, 23352169911, 23615401012, 23878018762, 24140023096, 24401413947, 24662191251, 24922354942, 25181904955, 25440841225,
  25699163688, 25956872280, 26213966937, 26470447595, 26726314191, 26981566661, 27236204943, 27490228973, 27743638690, 27996434031,
  28248614934, 28500181338, 28751133181, 29001470402, 29251192940, 29500300735, 29748793726, 29996671853, 30243935056, 30490583276,
  30736616453, 30982034528, 31226837443, 31471025139, 31714597558, 31957554641, 32199896332, 32441622572, 32682733305, 32923228474,
  33163108022, 33402371893, 33641020031, 33879052380, 34116468884, 34353269489, 34589454139, 34825022780, 35059975358, 35294311818,
  35528032107, 35761136171, 35993623956, 36225495410, 36456750480, 36687389114, 36917411260, 37146816865, 37375605878, 37603778248,
  37831333924, 38058272855, 38284594991, 38510300281, 38735388675, 38959860124, 39183714579, 39406951990, 39629572308, 39851575485,
  40072961472, 40293730222, 40513881687, 40733415819, 40952332571, 41170631895, 41388313745, 41605378075, 41821824838, 42037653989,
  42252865481, 42467459269, 42681435308, 42894793552, 43107533957, 43319656478, 43531161071, 43742047692, 43952316297, 44161966842,
  44370999283, 44579413577, 44787209681, 44994387552, 45200947147, 45406888424, 45612211340, 45816915853, 46021001921, 46224469502,
  46427318555, 46629549038, 46831160910, 47032154129, 47232528655, 47432284447, 47631421464, 47829939665, 48027839011, 48225119461,
  48421780976, 48617823516, 48813247041, 49008051512, 49202236890, 49395803136, 49588750211, 49781078077, 49972786695, 50163876027,
  50354346035, 50544196681, 50733427928, 50922039738, 51110032074, 51297404899, 51484158177, 51670291871, 51855805945, 52040700363,
  52224975089, 52408630087, 52591665323, 52774080761, 52955876367, 53137052105, 53317607942, 53497543844, 53676859777, 53855555707,
  54033631602, 54211087428, 54387923153, 54564138744, 54739734170, 54914709398, 55089064397, 55262799136, 55435913585, 55608407712,
  55780281488, 55951534883, 56122167867, 56292180411, 56461572486, 56630344063, 56798495114, 56966025612, 57132935529, 57299224837,
  57464893510, 57629941521, 57794368845, 57958175455, 58121361326, 58283926434, 58445870753, 58607194259, 58767896929, 58927978739,
  59087439666, 59246279687, 59404498779, 59562096921, 59719074091, 59875430268, 60031165432, 60186279561, 60340772636, 60494644638,
  60647895547, 60800525344, 60952534011, 61103921530, 61254687883, 61404833054, 61554357025, 61703259780, 61851541304, 61999201580,
  62146240594, 62292658331, 62438454776, 62583629915, 62728183735, 62872116223, 63015427366, 63158117152, 63300185568, 63441632603,
  63582458246, 63722662486, 63862245313, 64001206716, 64139546686, 64277265213, 64414362288, 64550837903, 64686692049, 64821924719,
  64956535904, 65090525598, 65223893793, 65356640483, 65488765661, 65620269321, 65751151458, 65881412066, 66011051140, 66140068674,
  66268464664, 66396239106, 66523391995, 66649923328, 66775833100, 66901121308, 67025787949, 67149833019, 67273256515, 67396058434,
  67518238774, 67639797531, 67760734703, 67881050288, 68000744283, 68119816686, 68238267494, 68356096705, 68473304317, 68589890327,
  68705854733, 68821197532, 68935918722, 69050018300, 69163496263, 69276352608, 69388587331, 69500200430, 69611191900, 69721561738,
  69831309939, 69940436498, 70048941411, 70156824672, 70264086275, 70370726213, 70476744480, 70582141068, 70686915968, 70791069172,
  70894600670, 70997510452, 71099798508, 71201464828, 71302509400, 71402932214, 71502733258, 71601912520, 71700469989, 71798405653,
  71895719501, 71992411521, 72088481702, 72183930032, 72278756500, 72372961095, 72466543806, 72559504623, 72651843536, 72743560535,
  72834655610, 72925128753, 73014979955, 73104209208, 73192816504, 73280801836, 73368165198, 73454906584, 73541025989, 73626523408,
  73711398838, 73795652275, 73879283716, 73962293160, 74044680606, 74126446053, 74207589502, 74288110954, 74368010412, 74447287878,
  74525943356, 74603976851, 74681388368, 74758177914, 74834345496, 74909891122, 74984814801, 75059116543, 75132796360, 75205854263,
  75278290265, 75350104380, 75421296622, 75491867007, 75561815552, 75631142275, 75699847194, 75767930328, 75835391698, 75902231325,
  75968449231, 76034045440, 76099019976, 76163372864, 76227104131, 76290213803, 76352701908, 76414568475, 76475813534, 76536437115,
  76596439249, 76655819969, 76714579309, 76772717302, 76830233983, 76887129388, 76943403553, 76999056515, 77054088313, 77108498985,
  77162288571, 77215457111, 77268004646, 77319931218, 77371236869, 77421921642, 77471985581, 77521428731, 77570251136, 77618452842,
  77666033895, 77712994342, 77759334229, 77805053604, 77850152515, 77894631010, 77938489138, 77981726948, 78024344489, 78066341810,
  78107718961, 78148475992, 78188612952, 78228129892, 78267026861, 78305303910, 78342961088, 78379998446, 78416416033, 78452213898,
  78487392091, 78521950661, 78555889657, 78589209127, 78621909119, 78653989680, 78685450858, 78716292698, 78746515246, 78776118547,
  78805102645, 78833467583, 78861213403, 78888340147, 78914847855, 78940736566, 78966006318, 78990657147, 79014689089, 79038102178,
  79060896446, 79083071924, 79104628641, 79125566625, 79145885901, 79165586492, 79184668420, 79203131705, 79220976363, 79238202409,
  79254809856, 79270798713, 79286168987, 79300920683, 79315053801, 79328568340, 79341464295, 79353741658, 79365400416, 79376440554,
  79386862053, 79396664889, 79405849034, 79414414456, 79422361119, 79429688981, 79436397996, 79442488112, 79447959271, 79452811410,
  79457044460, 79460658345, 79463652982, 79466028282, 79467784146, 79468920469, 79469437135, 79469334021, 79468611011, 79467268000,
  79465304894, 79462721610, 79459518075, 79455694224, 79451250001, 79446185357, 79440500251, 79434194651, 79427268532, 79419721876,
  79411554674, 79402766923, 79393358627, 79383329798, 79372680454, 79361410619, 79349520324, 79337009606, 79323878509, 79310127082,
  79295755380, 79280763464, 79265151401, 79248919264, 79232067132, 79214595087, 79196503218, 79177791618, 79158460384, 79138509619,
  79117939429, 79096749925, 79074941221, 79052513437, 79029466694, 79005801120, 78981516844, 78956613999, 78931092721, 78904953151,
  78878195433, 78850819712, 78822826136, 78794214856, 78764986028, 78735139809, 78704676357, 78673595832, 78641898396, 78609584213,
  78576653450, 78543106274, 78508942854, 78474163360, 78438767964, 78402756838, 78366130155, 78328888089, 78291030815, 78252558508,
  78213471343, 78173769496, 78133453143, 78092522459, 78050977620, 78008818800, 77966046174, 77922659916, 77878660199, 77834047195,
  77788821075, 77742982009, 77696530166, 77649465713, 77601788816, 77553499638, 77504598340, 77455085083, 77404960027, 77354223336,
  77302875170, 77250915688, 77198345043, 77145163387, 77091370867, 77036967627, 76981953807, 76926329545, 76870094976, 76813250229,
  76755795429, 76697730696, 76639056145, 76579771885, 76519878021, 76459374652, 76398261871, 76336539765, 76274208415, 76211267897,
  76147718278, 76083559621, 76018791981, 75953415408, 75887429946, 75820835629, 75753632485, 75685820533, 75617399784, 75548370241,
  75478731897, 75408484738, 75337628739, 75266163866, 75194090075, 75121407313, 75048115515, 74974214606, 74899704502, 74824585106,
  74748856310, 74672517994, 74595570025, 74518012257, 74439844533, 74361066680, 74281678514, 74201679834, 74121070425, 74039850058,
  73958018488, 73875575453, 73792520676, 73708853860, 73624574693, 73539682844, 73454177961, 73368059675, 73281327595, 73193981310,
  73106020387, 73017444370, 72928252780, 72838445112, 72748020837, 72656979397, 72565320209, 72473042658, 72380146100, 72286629859,
  72192493225, 72097735454, 72002355763, 71906353331, 71809727295, 71712476747, 71614600732, 71516098246, 71416968230, 71317209567,
  71216821077, 71115801510, 71014149540, 70911863758, 70808942659, 70705384629, 70601187923, 70496354016, 70390884365, 70284780770,
  70178045182, 70070678983, 69962683538, 69854060167, 69744810197, 69634934936, 69524435674, 69413313681, 69301570184, 69189206416,
  69076223591, 68962622905, 68848405535, 68733572613, 68618125224, 68502064489, 68385391565, 68268107479, 68150213214, 68031709842,
  67912598391, 67792879895, 67672555512, 67551626181, 67430092794, 67307956253, 67185217497, 67061877389, 66937936773, 66813396471,
  66688257289, 66562520011, 66436185432, 66309254327, 66181727422, 66053605423, 65924889045, 65795578986, 65665675984, 65535180695,
  65404093659, 65272415460, 65140146662, 65007288358, 64873840611, 64739803953, 64605178898, 64469965938, 64334165544, 64197778165,
  64060804229, 63923244143, 63785098257, 63646366935, 63507050518, 63367149325, 63226663653, 63085593777, 62943939912, 62801702288,
  62658881111, 62515476564, 62371488807, 62226917937, 62081764067, 61936027286, 61789707657, 61642805220, 61495319990, 61347251956,
  61198601082, 61049367266, 60899550421, 60749150434, 60598167165, 60446600447, 60294450087, 60141716379, 59988400019, 59834500631,
  59680017899, 59524951389, 59369300636, 59213065237, 59056244666, 58898838367, 58740846311, 58582267874, 58423102399, 58263349196,
  58103007542, 57942076678, 57780555811, 57618444213, 57455741019, 57292445326, 57128556193, 56964072748, 56798993972, 56633318807,
  56467046263, 56300175198, 56132704765, 55964633848, 55795961170, 55626685409, 55456805196, 55286319114, 55115225820, 54943523797,
  54771211476, 54598287235, 54424749398, 54250596365, 54075826345, 53900437488, 53724427883, 53547795758, 53370539180, 53192655842,
  53014143691, 52835000527, 52655223948, 52474811715, 52293761250, 52112070198, 51929735780, 51746755358, 51563126140, 51378845227,
  51193909645, 51008316292, 50822061937, 50635143254, 50447556799, 50259299004, 50070366180, 49880754472, 49690460023, 49499478672,
  49307806095, 49115437796, 48922369094, 48728595112, 48534110767, 48338910747, 48142989506, 47946341239, 47748959929, 47550839173,
  47351972240, 47152352044, 46951971106, 46750821516, 46548894888, 46346182304, 46142674275, 45938360595, 45733230283, 45527271467,
  45320471222, 45112815382, 44904288254, 44694872264, 44484547427, 44273289688, 44061644148, 43849609067, 43637244284, 43424577045,
  43211512929, 42998050133, 42784182568, 42569912659, 42355238547, 42140158352, 41924670173, 41708767703, 41492453393, 41275725282,
  41058581389, 40841019712, 40623033705, 40404616739, 40185775856, 39966518183, 39746823109, 39526683775, 39306116728, 39085115077,
  38863681361, 38641837269, 38419547026, 38196803488, 37973609147, 37749971430, 37525878132, 37301326823, 37076315035, 36850840290,
  36624900068, 36398496924, 36171628308, 35944286467, 35716468745, 35488177730, 35259410734, 35030175676, 34800459175, 34570242243,
  34339532820, 34108328021, 33876718540, 33644530073, 33411842903, 33178654015, 32944960354, 32710758821, 32476046275, 32240819531,
  32005075360, 31768804583, 31532009785, 31294687594, 31056834589, 30818447300, 30579522203, 30340049532, 30100031857, 29859465492,
  29618346708, 29376671692, 29134430119, 28891624544, 28648250998, 28404305422, 28159783703, 27914681661, 27668995048, 27422719544,
  27175843830, 26928370374, 26680294633, 26431611983, 26182317719, 25932407054, 25681962889, 25431053597, 25179497834, 24927305206,
  24674455428, 24420942994, 24166777686, 23911938408, 23656419361, 23400309655, 23143508091, 22886008481, 22627804542, 22368889829,
  22109257779, 21848901707, 21587831902, 21326024194, 21063471453, 20800166353, 20536119441, 20271305028, 20005715314, 19739360998,
  19472215132, 19204326898, 18935649427, 18666154452, 18395832956, 18124675651, 17852673027, 17579836182, 17306134192, 17031556762,
  16756093337, 16479733023, 16202487116, 15924321586, 15645224561, 15365183835, 15084221133, 14802307287, 14519376894, 14235470483,
  13950561561, 13664612991, 13377650610, 13089614234, 12800539262, 12510351272, 12219071438, 11926670939, 11633128922, 11338429444,
  11042548199, 10745459672, 10447144928, 10147580292, 9846741222, 9544603946, 9241136104, 8936333607, 8630141068, 8322526596,
  8013456567, 7702895175, 7390804148, 7077143620, 6761869944, 6444937592, 6126297113, 5805906934, 5483695051, 5159599508,
  4833553097, 4505482092, 4175305567, 3842934821, 3508270967, 3171208055, 2831614512, 2489348776, 2144247978, 1796121508,
  1444745414, 1089845886, 731087564, 368042820, 0]

private def c170_out : List Nat :=
[0, 305424682, 610250071, 914476147, 1218102889, 1521130277, 1823558291, 2125386911, 2426616116, 2727245887,
  3027276203, 3326707044, 3625538390, 3923770221, 4221402517, 4518435259, 4814868426, 5110701999, 5405935958, 5700570283,
  5994604955, 6288039954, 6580875261, 6873110856, 7164746719, 7455782832, 7746219174, 8036055727, 8325292471, 8613929387,
  8901966456, 9189403659, 9476240976, 9762478389, 10048115878, 10333153425, 10617591010, 10901428615, 11184666221, 11467303809,
  11749341360, 12030778856, 12311616278, 12591853607, 12871490825, 13150527913, 13428964852, 13706801624, 13984038211, 14260674594,
  14536710755, 14812146676, 15086982339, 15361217725, 15634852816, 15907887594, 16180322041, 16452156139, 16723389870, 16994023216,
  17264056159, 17533488681, 17802320764, 18070552391, 18338183544, 18605214206, 18871644359, 19137473985, 19402703067, 19667331587,
  19931359528, 20194786873, 20457613604, 20719839705, 20981465158, 21242489946, 21502914052, 21762737459, 22021960150, 22280582108,
  22538603316, 22796023758, 23052843417, 23309062276, 23564680318, 23819697528, 24074113888, 24327929383, 24581143996, 24833757711,
  25085770511, 25337182381, 25587993305, 25838203266, 26087812249, 26336820238, 26585227217, 26833033171, 27080238084, 27326841940,
  27572844724, 27818246420, 28063047014, 28307246490, 28550844833, 28793842028, 29036238060, 29278032914, 29519226575, 29759819029,
  29999810261, 30239200256, 30477989000, 30716176478, 30953762677, 31190747582, 31427131179, 31662913454, 31898094392, 32132673981,
  32366652206, 32600029054, 32832804511, 33064978563, 33296551197, 33527522400, 33757892159, 33987660460, 34216827291, 34445392638,
  34673356489, 34900718831, 35127479651, 35353638937, 35579196676, 35804152856, 36028507464, 36252260488, 36475411916, 36697961736,
  36919909936, 37141256504, 37362001429, 37582144698, 37801686300, 38020626224, 38238964457, 38456700989, 38673835808, 38890368903,
  39106300263, 39321629877, 39536357734, 39750483822, 39964008131, 40176930650, 40389251369, 40600970276, 40812087361, 41022602613,
  41232516022, 41441827578, 41650537270, 41858645087, 42066151019, 42273055056, 42479357188, 42685057404, 42890155694, 43094652047,
  43298546454, 43501838904, 43704529387, 43906617893, 44108104411, 44308988932, 44509271445, 44708951940, 44908030406, 45106506833,
  45304381211, 45501653530, 45698323779, 45894391948, 46089858026, 46284722004, 46478983870, 46672643614, 46865701226, 47058156696,
  47250010013, 47441261166, 47631910145, 47821956939, 48011401538, 48200243931, 48388484108, 48576122058, 48763157771, 48949591236,
  49135422443, 49320651381, 49505278039, 49689302408, 49872724476, 50055544233, 50237761669, 50419376773, 50600389535, 50780799945,
  50960607992, 51139813666, 51318416957, 51496417855, 51673816350, 51850612431, 52026806089, 52202397313, 52377386094, 52551772422,
  52725556287, 52898737680, 53071316591, 53243293011, 53414666930, 53585438339, 53755607229, 53925173591, 54094137416, 54262498695,
  54430257419, 54597413580, 54763967169, 54929918178, 55095266599, 55260012423, 55424155643, 55587696251, 55750634239, 55912969600,
  56074702327, 56235832412, 56396359848, 56556284628, 56715606746, 56874326195, 57032442969, 57189957062, 57346868467, 57503177179,
  57658883192, 57813986501, 57968487100, 58122384985, 58275680150, 58428372591, 58580462303, 58731949282, 58882833524, 59033115025,
  59182793781, 59331869789, 59480343046, 59628213548, 59775481292, 59922146276, 60068208498, 60213667955, 60358524645, 60502778566,
  60646429716, 60789478094, 60931923699, 61073766529, 61215006584, 61355643863, 61495678366, 61635110092, 61773939042, 61912165215,
  62049788612, 62186809233, 62323227079, 62459042150, 62594254448, 62728863974, 62862870729, 62996274714, 63129075931, 63261274382,
  63392870069, 63523862994, 63654253159, 63784040566, 63913225218, 64041807117, 64169786265, 64297162666, 64423936322, 64550107236,
  64675675411, 64800640850, 64925003556, 65048763532, 65171920780, 65294475304, 65416427107, 65537776192, 65658522562, 65778666220,
  65898207169, 66017145411, 66135480950, 66253213788, 66370343927, 66486871370, 66602796119, 66718118175, 66832837541, 66946954219,
  67060468209, 67173379513, 67285688132, 67397394066, 67508497316, 67618997881, 67728895761, 67838190954, 67946883460, 68054973276,
  68162460400, 68269344830, 68375626562, 68481305591, 68586381913, 68690855523, 68794726414, 68897994580, 69000660013, 69102722704,
  69204182644, 69305039823, 69405294231, 69504945856, 69603994687, 69702440712, 69800283919, 69897524296, 69994161829, 70090196505,
  70185628311, 70280457234, 70374683260, 70468306376, 70561326568, 70653743822, 70745558125, 70836769463, 70927377823, 71017383192,
  71106785556, 71195584904, 71283781222, 71371374499, 71458364722, 71544751880, 71630535962, 71715716957, 71800294855, 71884269646,
  71967641321, 72050409871, 72132575287, 72214137562, 72295096688, 72375452659, 72455205469, 72534355112, 72612901583, 72690844878,
  72768184994, 72844921927, 72921055676, 72996586239, 73071513615, 73145837804, 73219558807, 73292676625, 73365191260, 73437102715,
  73508410994, 73579116101, 73649218041, 73718716821, 73787612446, 73855904925, 73923594265, 73990680476, 74057163567, 74123043549,
  74188320433, 74252994231, 74317064955, 74380532620, 74443397240, 74505658829, 74567317404, 74628372981, 74688825577, 74748675211,
  74807921900, 74866565665, 74924606525, 74982044501, 75038879614, 75095111886, 75150741340, 75205767999, 75260191887, 75314013028,
  75367231448, 75419847172, 75471860226, 75523270636, 75574078430, 75624283636, 75673886282, 75722886396, 75771284008, 75819079147,
  75866271843, 75912862127, 75958850028, 76004235578, 76049018808, 76093199749, 76136778432, 76179754889, 76222129152, 76263901252,
  76305071222, 76345639093, 76385604898, 76424968667, 76463730433, 76501890227, 76539448081, 76576404025, 76612758091, 76648510308,
  76683660707, 76718209318, 76752156170, 76785501291, 76818244710, 76850386454, 76881926550, 76912865023, 76943201900, 76972937204,
  77002070959, 77030603187, 77058533910, 77085863148, 77112590920, 77138717244, 77164242136, 77189165612, 77213487685, 77237208367,
  77260327669, 77282845599, 77304762165, 77326077371, 77346791221, 77366903716, 77386414854, 77405324632, 77423633044, 77441340082,
  77458445736, 77474949991, 77490852832, 77506154239, 77520854189, 77534952658, 77548449616, 77561345031, 77573638867, 77585331084,
  77596421639, 77606910484, 77616797567, 77626082831, 77634766215, 77642847652, 77650327072, 77657204397, 77663479545, 77669152428,
  77674222950, 77678691011, 77682556503, 77685819309, 77688479307, 77690536365, 77691990342, 77692841088, 77693088462, 77692732332,
  77691772576, 77690209086, 77688041761, 77685270509, 77681895245, 77677915893, 77673332384, 77668144657, 77662352658, 77655956342,
  77648955669, 77641350607, 77633141131, 77624327222, 77614908869, 77604886066, 77594258813, 77583027118, 77571190993, 77558750456,
  77545705531, 77532056248, 77517802642, 77502944754, 77487482631, 77471416325, 77454745891, 77437471389, 77419592886, 77401110450,
  77382024155, 77362334079, 77342040303, 77321142913, 77299641998, 77277537651, 77254829968, 77231519048, 77207604993, 77183087910,
  77157967908, 77132245098, 77105919594, 77078991512, 77051460974, 77023328101, 76994593017, 76965255846, 76935316716, 76904775755,
  76873633095, 76841888867, 76809543205, 76776596243, 76743048116, 76708898962, 76674148917, 76638798120, 76602846709, 76566294823,
  76529142601, 76491390182, 76453037706, 76414085311, 76374533137, 76334381322, 76293630003, 76252279318, 76210329402, 76167780391,
  76124632420, 76080885621, 76036540126, 75991596065, 75946053566, 75899912756, 75853173759, 75805836697, 75757901694, 75709368876,
  75660238366, 75610510285, 75560184749, 75509261872, 75457741764, 75405624532, 75352910277, 75299599100, 75245691098, 75191186362,
  75136084980, 75080387034, 75024092601, 74967201752, 74909714555, 74851631070, 74792951353, 74733675453, 74673803414, 74613335272,
  74552271059, 74490610798, 74428354507, 74365502198, 74302053876, 74238009538, 74173369174, 74108132765, 74042300285, 73975871698,
  73908846960, 73841226018, 73773008810, 73704195264, 73634785298, 73564778821, 73494175731, 73422975915, 73351179250, 73278785603,
  73205794827, 73132206764, 73058021244, 72983238083, 72907857086, 72831878043, 72755300732, 72678124915, 72600350339, 72521976737,
  72443003827, 72363431310, 72283258870, 72202486174, 72121112872, 72039138595, 71956562955, 71873385544, 71789605935, 71705223680,
  71620238308, 71534649326, 71448456218, 71361658442, 71274255431, 71186246592, 71097631303, 71008408913, 70918578741, 70828140074,
  70737092166, 70645434236, 70553165464, 70460284992, 70366791921, 70272685306, 70177964156, 70082627430, 69986674033, 69890102812,
  69792912549, 69695101959, 69596669681, 69497614268, 69397934179, 69297627765, 69196693244, 69095132030, 68992945517, 68890135445,
  68786703702, 68682651611, 68577980475, 68472691555, 68366786119, 68260265415, 68153130674, 68045383107, 67937023883, 67828054177,
  67718475146, 67608287928, 67497493644, 67386093368, 67274088130, 67161478995, 67048267064, 66934453309, 66820038658, 66705024129,
  66589410694, 66473199335, 66356391155, 66238987040, 66120987829, 66002394371, 65883207554, 65763428188, 65643057064, 65522094955,
  65400542614, 65278400774, 65155670180, 65032351558, 64908445582, 64783952909, 64658874205, 64533210118, 64406961338, 64280128472,
  64152712012, 64024712495, 63896130436, 63766966881, 63637221845, 63506895815, 63375989257, 63244502617, 63112436320, 62979790769,
  62846566348, 62712763417, 62578382282, 62443423262, 62307886653, 62171772731, 62035081749, 61897813938, 61759969470, 61621548531,
  61482551284, 61342977870, 61202828407, 61062102950, 60920801569, 60778924312, 60636471201, 60493442234, 60349837385, 60205656603,
  60060899812, 59915566869, 59769657648, 59623171995, 59476109731, 59328470651, 59180254521, 59031461598, 58882092538, 58732146928,
  58581624413, 58430524520, 58278846749, 58126590658, 57973755684, 57820341234, 57666347242, 57511773048, 57356617958, 57200881246,
  57044562153, 56887659885, 56730173613, 56572102574, 56413445867, 56254202555, 56094371663, 55933952283, 55772943363, 55611343809,
  55449152599, 55286368556, 55122990801, 54959018184, 54794449396, 54629283081, 54463517837, 54297152215, 54130184840, 53962614162,
  53794438581, 53625656443, 53456266040, 53286265741, 53115653724, 52944428107, 52772586949, 52600128448, 52427050640, 52253351188,
  52079028008, 51904078871, 51728501345, 51552293161, 51375451712, 51197974614, 51019859059, 50841102380, 50661701756, 50481654259,
  50300956887, 50119606511, 49937599870, 49754933612, 49571604264, 49387608230, 49202941796, 49017601078, 48831582192, 48644880950,
  48457493001, 48269413823, 48080638710, 47891162757, 47700980854, 47510087665, 47318477617, 47126144879, 46933083410, 46739286781,
  46544748236, 46349460663, 46153416559, 45956607989, 45759026542, 45560663276, 45361508677, 45161552515, 44960783786, 44759190593,
  44556759987, 44353477779, 44149328252, 43944293810, 43738354443, 43531486075, 43324229906, 43116584196, 42908608784, 42700330915,
  42491656169, 42282582743, 42073104548, 41863224010, 41652939269, 41442248444, 41231149636, 41019636536, 40807711596, 40595372856,
  40382618333, 40169446026, 39955849390, 39741821794, 39527370282, 39312501980, 39097196276, 38881446312, 38665268636, 38448656355,
  38231612009, 38014157288, 37796256416, 37577902249, 37359097278, 37139848932, 36920145005, 36699983067, 36479360649, 36258275274,
  36036724423, 35814710649, 35592231404, 35369278934, 35145850583, 34921948939, 34697571313, 34472725626, 34247398495, 34021570934,
  33795250881, 33568435453, 33341215342, 33113416245, 32885118445, 32656318928, 32427014637, 32197202475, 31966879300, 31736041927,
  31504687127, 31272805721, 31040400293, 30807467472, 30574003837, 30340005918, 30105470191, 29870386891, 29634758586, 29398581591,
  29161852177, 28924566532, 28686714329, 28448298124, 28209313948, 27969757742, 27729625393, 27488912721, 27247615479, 27005729346,
  26763243002, 26520158916, 26276472545, 26032179265, 25787274371, 25541753077, 25295698283, 25049178362, 24802011969, 24554208711,
  24305748304, 24056625241, 23806849303, 23556399396, 23305269720, 23053549385, 22801137192, 22548026953, 22294212385, 22039687043,
  21784444364, 21528477662, 21271797228, 21014378890, 20756215519, 20497299790, 20237642249, 19977217206, 19716016863, 19454051917,
  19191295421, 18927796558, 18663508457, 18398402853, 18132470728, 17865702793, 17598089540, 17329642066, 17060329446, 16790141386,
  16519067332, 16247096388, 15974239851, 15700463691, 15425756036, 15150104681, 14873531350, 14596006874, 14317465852, 14037948812,
  13757429260, 13475870061, 13193297050, 12909650044, 12624964442, 12339165822, 12052275358, 11764264229, 11475111582, 11184801475,
  10893309600, 10600610444, 10306685071, 10011509806, 9715060106, 9417312201, 9118233730, 8817820604, 8516017435, 8212792333,
  7908111674, 7601939652, 7294237995, 6984966838, 6674082533, 6361539552, 6047288443, 5731287634, 5413465122, 5093758949,
  4772101909, 4448420274, 4122633120, 3794651744, 3464377261, 3131703719, 2796499547, 2458623182, 2117911754, 1774174655,
  1427187931, 1076677774, 722308823, 363653450, 0]

private def c171_out : List Nat :=
[0, 304155113, 607713551, 910675295, 1213040326, 1514808625, 1815980173, 2116554951, 2416532941, 2715914124,
  3014698481, 3312885993, 3610476642, 3907470409, 4203867276, 4499667224, 4794870235, 5089476290, 5383485371, 5676897460,
  5969712538, 6261930588, 6553551591, 6844575528, 7135002382, 7424832135, 7714064768, 8002700264, 8290738605, 8578179772,
  8865023748, 9151270515, 9436920056, 9721972352, 10006427386, 10290285140, 10573545596, 10856208737, 11138274545, 11419743002,
  11700614091, 11980887795, 12260564096, 12539642977, 12818124421, 13096008410, 13373294926, 13649983953, 13926075473, 14201569470,
  14476465926, 14750764824, 15024466147, 15297569878, 15570076000, 15841984496, 16113295349, 16384008542, 16654124059, 16923641883,
  17192561997, 17460884384, 17728609028, 17995735912, 18262265020, 18528196335, 18793529840, 19058265520, 19322403357, 19585943336,
  19848885440, 20111229654, 20372975960, 20634124343, 20894674787, 21154627276, 21413981794, 21672738325, 21930896853, 22188457362,
  22445419836, 22701784260, 22957550618, 23212718895, 23467289075, 23721261142, 23974635082, 24227410879, 24479588517, 24731167981,
  24982149257, 25232532329, 25482317182, 25731503801, 25980092171, 26228082278, 26475474106, 26722267641, 26968462869, 27214059774,
  27459058343, 27703458561, 27947260413, 28190463885, 28433068963, 28675075633, 28916483881, 29157293693, 29397505055, 29637117953,
  29876132374, 30114548303, 30352365728, 30589584634, 30826205008, 31062226837, 31297650108, 31532474807, 31766700921, 32000328438,
  32233357344, 32465787626, 32697619272, 32928852269, 33159486604, 33389522265, 33618959239, 33847797514, 34076037077, 34303677916,
  34530720020, 34757163376, 34983007972, 35208253796, 35432900836, 35656949081, 35880398519, 36103249138, 36325500927, 36547153874,
  36768207968, 36988663197, 37208519551, 37427777018, 37646435587, 37864495247, 38081955987, 38298817797, 38515080665, 38730744581,
  38945809533, 39160275512, 39374142506, 39587410505, 39800079499, 40012149477, 40223620429, 40434492344, 40644765212, 40854439023,
  41063513766, 41271989431, 41479866008, 41687143487, 41893821858, 42099901110, 42305381233, 42510262217, 42714544052, 42918226728,
  43121310234, 43323794560, 43525679696, 43726965632, 43927652358, 44127739863, 44327228137, 44526117169, 44724406949, 44922097467,
  45119188712, 45315680674, 45511573343, 45706866708, 45901560758, 46095655483, 46289150872, 46482046915, 46674343601, 46866040919,
  47057138858, 47247637408, 47437536559, 47626836299, 47815536618, 48003637505, 48191138949, 48378040939, 48564343465, 48750046516,
  48935150081, 49119654149, 49303558710, 49486863753, 49669569267, 49851675241, 50033181665, 50214088528, 50394395820, 50574103529,
  50753211646, 50931720160, 51109629060, 51286938336, 51463647977, 51639757974, 51815268316, 51990178992, 52164489993, 52338201309,
  52511312929, 52683824844, 52855737044, 53027049519, 53197762260, 53367875257, 53537388500, 53706301981, 53874615690, 54042329618,
  54209443756, 54375958095, 54541872626, 54707187341, 54871902231, 55036017288, 55199532503, 55362447869, 55524763377, 55686479020,
  55847594790, 56008110679, 56168026680, 56327342786, 56486058990, 56644175285, 56801691665, 56958608122, 57114924651, 57270641245,
  57425757898, 57580274604, 57734191358, 57887508154, 58040224987, 58192341851, 58343858742, 58494775655, 58645092585, 58794809528,
  58943926480, 59092443436, 59240360393, 59387677347, 59534394295, 59680511234, 59826028160, 59970945070, 60115261962, 60258978834,
  60402095683, 60544612506, 60686529302, 60827846069, 60968562806, 61108679511, 61248196183, 61387112820, 61525429422, 61663145988,
  61800262517, 61936779009, 62072695464, 62208011881, 62342728261, 62476844603, 62610360908, 62743277176, 62875593408, 63007309604,
  63138425765, 63268941892, 63398857986, 63528174047, 63656890077, 63785006077, 63912522048, 64039437991, 64165753908, 64291469800,
  64416585668, 64541101513, 64665017337, 64788333141, 64911048926, 65033164694, 65154680446, 65275596182, 65395911904, 65515627613,
  65634743309, 65753258994, 65871174667, 65988490329, 66105205981, 66221321622, 66336837252, 66451752870, 66566068476, 66679784068,
  66792899646, 66905415207, 67017330750, 67128646272, 67239361770, 67349477241, 67458992681, 67567908085, 67676223449, 67783938768,
  67891054035, 67997569244, 68103484388, 68208799458, 68313514446, 68417629342, 68521144135, 68624058814, 68726373368, 68828087784,
  68929202048, 69029716148, 69129630070, 69228943799, 69327657321, 69425770621, 69523283684, 69620196495, 69716509038, 69812221297,
  69907333257, 70001844903, 70095756219, 70189067189, 70281777797, 70373888028, 70465397867, 70556307299, 70646616308, 70736324880,
  70825433001, 70913940657, 71001847834, 71089154518, 71175860696, 71261966356, 71347471486, 71432376074, 71516680108, 71600383578,
  71683486474, 71765988786, 71847890504, 71929191620, 72009892127, 72089992016, 72169491281, 72248389916, 72326687915, 72404385274,
  72481481988, 72557978054, 72633873469, 72709168230, 72783862337, 72857955789, 72931448585, 73004340727, 73076632216, 73148323054,
  73219413244, 73289902790, 73359791696, 73429079968, 73497767611, 73565854632, 73633341039, 73700226840, 73766512043, 73832196658,
  73897280696, 73961764167, 74025647084, 74088929459, 74151611305, 74213692636, 74275173467, 74336053812, 74396333688, 74456013112,
  74515092100, 74573570671, 74631448843, 74688726635, 74745404067, 74801481159, 74856957932, 74911834407, 74966110606, 75019786552,
  75072862268, 75125337778, 75177213105, 75228488274, 75279163310, 75329238238, 75378713085, 75427587876, 75475862637, 75523537395,
  75570612178, 75617087012, 75662961925, 75708236945, 75752912099, 75796987416, 75840462923, 75883338648, 75925614619, 75967290864,
  76008367411, 76048844288, 76088721522, 76127999141, 76166677171, 76204755640, 76242234574, 76279113999, 76315393942, 76351074427,
  76386155479, 76420637122, 76454519380, 76487802275, 76520485830, 76552570066, 76584055003, 76614940661, 76645227059, 76674914214,
  76704002142, 76732490859, 76760380378, 76787670713, 76814361874, 76840453872, 76865946715, 76890840409, 76915134960, 76938830370,
  76961926641, 76984423773, 77006321763, 77027620606, 77048320295, 77068420821, 77087922172, 77106824333, 77125127288, 77142831017,
  77159935498, 77176440704, 77192346607, 77207653175, 77222360373, 77236468161, 77249976496, 77262885332, 77275194618, 77286904299,
  77298014316, 77308524604, 77318435095, 77327745714, 77336456383, 77344567016, 77352077523, 77358987806, 77365297762, 77371007282,
  77376116247, 77380624532, 77384532004, 77387838521, 77390543931, 77392648091, 77394150868, 77395052137, 77395351784, 77395049707,
  77394145811, 77392640010, 77390532225, 77387822386, 77384510430, 77380596301, 77376079950, 77370961336, 77365240425, 77358917189,
  77351991607, 77344463664, 77336333353, 77327600672, 77318265624, 77308328220, 77297788476, 77286646412, 77274902056, 77262555440,
  77249606601, 77236055583, 77221902435, 77207147209, 77191789964, 77175830762, 77159269669, 77142106757, 77124342100, 77105975777,
  77087007870, 77067438466, 77047267655, 77026495529, 77005122186, 76983147724, 76960572247, 76937395861, 76913618675, 76889240800,
  76864262349, 76838683438, 76812504189, 76785724722, 76758345159, 76730365625, 76701786247, 76672607152, 76642828470, 76612450331,
  76581472868, 76549896214, 76517720504, 76484945872, 76451572454, 76417600386, 76383029806, 76347860850, 76312093656, 76275728361,
  76238765102, 76201204017, 76163045242, 76124288914, 76084935168, 76044984139, 76004435961, 75963290767, 75921548689, 75879209857,
  75836274401, 75792742448, 75748614124, 75703889553, 75658568857, 75612652156, 75566139570, 75519031223, 75471327236, 75423027726,
  75374132808, 75324642592, 75274557186, 75223876693, 75172601212, 75120730841, 75068265675, 75015205802, 74961551307, 74907302269,
  74852458763, 74797020857, 74740988616, 74684362098, 74627141356, 74569326437, 74510917381, 74451914223, 74392316991, 74332125707,
  74271340386, 74209961038, 74147987665, 74085420262, 74022258817, 73958503309, 73894153708, 73829209977, 73763672071, 73697539934,
  73630813503, 73563492703, 73495577451, 73427067654, 73357963208, 73288263999, 73217969903, 73147080784, 73075596495, 73003516877,
  72930841759, 72857570956, 72783704272, 72709241496, 72634182405, 72558526761, 72482274311, 72405424788, 72327977909, 72249933375,
  72171290871, 72092050064, 72012210604, 71931772123, 71850734234, 71769096531, 71686858586, 71604019953, 71520580164, 71436538727,
  71351895128, 71266648827, 71180799260, 71094345836, 71007287937, 70919624915, 70831356092, 70742480760, 70652998176, 70562907563,
  70472208108, 70380898957, 70288979217, 70196447949, 70103304170, 70009546845, 69915174887, 69820187150, 69724582427, 69628359441,
  69531516842, 69434053195, 69335966971, 69237256534, 69137920117, 69037959124, 68937374939, 68836168928, 68734342800, 68631898412,
  68528837059, 68425160018, 68320868522, 68215963811, 68110447108, 68004319617, 67897582524, 67790236971, 67682284107, 67573725065,
  67464560958, 67354792881, 67244421884, 67133448974, 67021875191, 66909701612, 66796929186, 66683558817, 66569591501, 66455028187,
  66339869834, 66224117522, 66107772115, 65990834431, 65873305297, 65755185579, 65636476066, 65517177530, 65397290721, 65276816373,
  65155755200, 65034107926, 64911875256, 64789057847, 64665656335, 64541671368, 64417103575, 64291953626, 64166222111, 64039909504,
  63913016324, 63785543068, 63657490762, 63528859407, 63399649472, 63269861407, 63139495641, 63008552583, 62877032620, 62744936118,
  62612263423, 62479014826, 62345190629, 62210791115, 62075816544, 61940267154, 61804143162, 61667444726, 61530172018, 61392325187,
  61253904361, 61114909643, 60975341076, 60835198718, 60694482603, 60553192741, 60411329118, 60268891695, 60125880410, 59982295174,
  59838135835, 59693402253, 59548094265, 59402211681, 59255754285, 59108721833, 58961114568, 58812933131, 58664177100, 58514846111,
  58364939683, 58214457306, 58063398530, 57911762784, 57759549468, 57606758504, 57453389225, 57299440931, 57144912889, 56989804333,
  56834114462, 56677842442, 56520987504, 56363548741, 56205525210, 56046915931, 55887719992, 55727936335, 55567563863, 55406601548,
  55245048211, 55082902967, 54920164661, 54756831981, 54592903570, 54428378023, 54263253889, 54097529790, 53931204176, 53764275444,
  53596741940, 53428601956, 53259853860, 53090495830, 52920525985, 52749942385, 52578743227, 52406926549, 52234490017, 52061431548,
  51887748917, 51713439694, 51538501615, 51362932076, 51186728697, 51009888675, 50832409349, 50654287903, 50475521417, 50296106894,
  50116041213, 49935321122, 49753943277, 49571904215, 49389200350, 49205827978, 49021783228, 48837062226, 48651660798, 48465574608,
  48278799148, 48091329728, 47903161461, 47714289255, 47524707793, 47334411523, 47143394636, 46951651114, 46759174553, 46565958225,
  46371995047, 46177277546, 45981797821, 45785547498, 45588517673, 45390698875, 45192080919, 44992652852, 44792402831, 44591317970,
  44389384147, 44186585721, 43982905183, 43778322625, 43572814093, 43366919491, 43160637088, 42953965144, 42746963498, 42539659396,
  42331958417, 42123858758, 41915354330, 41706447558, 41497136583, 41287419525, 41077294483, 40866755150, 40655803977, 40444439003,
  40232658247, 40020459707, 39807836837, 39594783008, 39381305262, 39167410726, 38953078789, 38738302592, 38523098683, 38307460169,
  38091389590, 37874908636, 37657981531, 37440601130, 37222769926, 37004495346, 36785765186, 36566577015, 36346928364, 36126816756,
  35906239671, 35685199664, 35463694186, 35241715483, 35019260899, 34796333022, 34572929163, 34349057242, 34124703878, 33899850083,
  33674503797, 33448662135, 33222415791, 32995590461, 32768266428, 32540440678, 32312110154, 32083271759, 31853922351, 31624058745,
  31393677711, 31162770072, 30931338411, 30699379357, 30466889489, 30233865337, 30000303377, 29766193844, 29531539306, 29296336078,
  29060580431, 28824268553, 28587390117, 28349947679, 28111937270, 27873354831, 27634196249, 27394457344, 27154133868, 26913221501,
  26671708924, 26429598605, 26186886001, 25943566488, 25699635361, 25455087833, 25210006806, 24964460651, 24718268025, 24471438534,
  24223951894, 23975802598, 23727000427, 23477524287, 23227368378, 22976621810, 22725183383, 22473046911, 22220206109, 21966654533,
  21712385620, 21457392685, 21201686017, 20945241446, 20688051842, 20430109880, 20171426106, 19911974830, 19651748253, 19390757074,
  19128974345, 18866449248, 18603134914, 18339003076, 18074044718, 17808250550, 17541611063, 17274137355, 17005798502, 16736584209,
  16466483921, 16195486744, 15923603974, 15650801581, 15377067693, 15102390105, 14826790541, 14550239832, 14272672577, 13994129304,
  13714583519, 13433998087, 13152398843, 12869725604, 12586013769, 12301188916, 12015272219, 11728234857, 11440055977, 11150719637,
  10860201529, 10568476139, 10275524533, 9981323035, 9685847102, 9389072963, 9090968259, 8791528900, 8490699498, 8188448163,
  7884741271, 7579543016, 7272815126, 6964517736, 6654607198, 6343037984, 6029760642, 5714733600, 5397884854, 5079152448,
  4758469174, 4435761306, 4110947918, 3783940309, 3454639593, 3122939818, 2788709412, 2451806814, 2112069153, 1769305821,
  1423292864, 1073756473, 720361289, 362679683, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1014 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 884 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118952319 119874430 1000000 tailC_130_1024 884 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 836966759854 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    836966759854 * 922111 ^ 300 ≤ 23 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 23 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1014, (runPrimalTours 1014 130 1024 300 (gsInitList180 1014)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1014) (b := 130) (epsP := 1024) (s_sub_b := 884) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118952319) (bp := 119874430) (p := 922111) (q := 1000000)
    (D := 1000000000) (A := 836966759854) (B := 23) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1014 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 844) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1014 170 44000 10 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 844) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1014 170 44000 24 u130 = c170_out := by
  have ha0 : runPrimalTours 1014 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1014 170 44000 24 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1014 170 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 1014 170 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 1014 170 44000 10) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1014 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 843) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1014 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1014 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 302380854 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1014 W14_D_FIN W14_EPS_172 (runCone 1014 w14OuterCone c171_out) = 302380854 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 302380854 D24 (81980508 * 81980508) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1014 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1014 1014 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1014 1014 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1014, (gsSchedUQ24_180 1014 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1014 w14OuterStages = (runPrimalTours 1014 171 W14_EPS_172 3 (runPrimalTours 1014 170 W14_EPS_172 24 (runPrimalTours 1014 130 W14_EPS_PRE 300 (gsInitList180 1014)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1014 w14OuterStages = (runPrimalTours 1014 171 44000 3 (runPrimalTours 1014 170 44000 24 (runPrimalTours 1014 130 1024 300 (gsInitList180 1014)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1014, (runPrimalTours 1014 170 44000 24 (runPrimalTours 1014 130 1024 300 (gsInitList180 1014))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1014 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1014) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1014) (le_refl 1014)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1014) (le_refl 1014)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 302380854 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1014 W14_D_FIN W14_EPS_172
            (runCone 1014 w14OuterCone (gsSchedUQ24_180 1014 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1014 W14_D_FIN W14_EPS_172 (runCone 1014 w14OuterCone c171_out) := hmono_n
      _ = 302380854 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((302380854 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((81980508 * 81980508 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
