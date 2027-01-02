import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1013` Hermite Multiplier (`gamma = 81239139 / 10000 = 8123.913900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x24 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `302076033` (`gamma_exact = 8123.913873 <= 8123.913900`).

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
def W14_GAMMA_NUM : Nat := 81239139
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
[0, 2556198656, 5107345536, 7653440640, 10194483968, 12730475520, 15261415296, 17787303296, 20308139520, 22823923968,
  25334656640, 27840337536, 30340966656, 32836544000, 35327069568, 37812543360, 40292965376, 42768335616, 45238654080, 47703920768,
  50164135680, 52619298816, 55069410176, 57514469760, 59954477568, 62389433600, 64819337856, 67244190336, 69663991040, 72078739968,
  74488437120, 76893082496, 79292676096, 81687217920, 84076707968, 86461146240, 88840532736, 91214867456, 93584150400, 95948381568,
  98307560960, 100661688576, 103010764416, 105354788480, 107693760768, 110027681280, 112356550016, 114680366976, 116999132160, 119312845568,
  121621507200, 123925117056, 126223675136, 128517181440, 130805635968, 133089038720, 135367389696, 137640688896, 139908936320, 142172131968,
  144430275840, 146683367936, 148931408256, 151174396800, 153412333568, 155645218560, 157873051776, 160095833216, 162313562880, 164526240768,
  166733866880, 168936441216, 171133963776, 173326434560, 175513853568, 177696220800, 179873536256, 182045799936, 184213011840, 186375171968,
  188532280320, 190684336896, 192831341696, 194973294720, 197110195968, 199242045440, 201368843136, 203490589056, 205607283200, 207718925568,
  209825516160, 211927054976, 214023542016, 216114977280, 218201360768, 220282692480, 222358972416, 224430200576, 226496376960, 228557501568,
  230613574400, 232664595456, 234710564736, 236751482240, 238787347968, 240818161920, 242843924096, 244864634496, 246880293120, 248890899968,
  250896455040, 252896958336, 254892409856, 256882809600, 258868157568, 260848453760, 262823698176, 264793890816, 266759031680, 268719120768,
  270674158080, 272624143616, 274569077376, 276508959360, 278443789568, 280373568000, 282298294656, 284217969536, 286132592640, 288042163968,
  289946683520, 291846151296, 293740567296, 295629931520, 297514243968, 299393504640, 301267713536, 303136870656, 305000976000, 306860029568,
  308714031360, 310562981376, 312406879616, 314245726080, 316079520768, 317908263680, 319731954816, 321550594176, 323364181760, 325172717568,
  326976201600, 328774633856, 330568014336, 332356343040, 334139619968, 335917845120, 337691018496, 339459140096, 341222209920, 342980227968,
  344733194240, 346481108736, 348223971456, 349961782400, 351694541568, 353422248960, 355144904576, 356862508416, 358575060480, 360282560768,
  361985009280, 363682406016, 365374750976, 367062044160, 368744285568, 370421475200, 372093613056, 373760699136, 375422733440, 377079715968,
  378731646720, 380378525696, 382020352896, 383657128320, 385288851968, 386915523840, 388537143936, 390153712256, 391765228800, 393371693568,
  394973106560, 396569467776, 398160777216, 399747034880, 401328240768, 402904394880, 404475497216, 406041547776, 407602546560, 409158493568,
  410709388800, 412255232256, 413796023936, 415331763840, 416862451968, 418388088320, 419908672896, 421424205696, 422934686720, 424440115968,
  425940493440, 427435819136, 428926093056, 430411315200, 431891485568, 433366604160, 434836670976, 436301686016, 437761649280, 439216560768,
  440666420480, 442111228416, 443550984576, 444985688960, 446415341568, 447839942400, 449259491456, 450673988736, 452083434240, 453487827968,
  454887169920, 456281460096, 457670698496, 459054885120, 460434019968, 461808103040, 463177134336, 464541113856, 465900041600, 467253917568,
  468602741760, 469946514176, 471285234816, 472618903680, 473947520768, 475271086080, 476589599616, 477903061376, 479211471360, 480514829568,
  481813136000, 483106390656, 484394593536, 485677744640, 486955843968, 488228891520, 489496887296, 490759831296, 492017723520, 493270563968,
  494518352640, 495761089536, 496998774656, 498231408000, 499458989568, 500681519360, 501898997376, 503111423616, 504318798080, 505521120768,
  506718391680, 507910610816, 509097778176, 510279893760, 511456957568, 512628969600, 513795929856, 514957838336, 516114695040, 517266499968,
  518413253120, 519554954496, 520691604096, 521823201920, 522949747968, 524071242240, 525187684736, 526299075456, 527405414400, 528506701568,
  529602936960, 530694120576, 531780252416, 532861332480, 533937360768, 535008337280, 536074262016, 537135134976, 538190956160, 539241725568,
  540287443200, 541328109056, 542363723136, 543394285440, 544419795968, 545440254720, 546455661696, 547466016896, 548471320320, 549471571968,
  550466771840, 551456919936, 552442016256, 553422060800, 554397053568, 555366994560, 556331883776, 557291721216, 558246506880, 559196240768,
  560140922880, 561080553216, 562015131776, 562944658560, 563869133568, 564788556800, 565702928256, 566612247936, 567516515840, 568415731968,
  569309896320, 570199008896, 571083069696, 571962078720, 572836035968, 573704941440, 574568795136, 575427597056, 576281347200, 577130045568,
  577973692160, 578812286976, 579645830016, 580474321280, 581297760768, 582116148480, 582929484416, 583737768576, 584541000960, 585339181568,
  586132310400, 586920387456, 587703412736, 588481386240, 589254307968, 590022177920, 590784996096, 591542762496, 592295477120, 593043139968,
  593785751040, 594523310336, 595255817856, 595983273600, 596705677568, 597423029760, 598135330176, 598842578816, 599544775680, 600241920768,
  600934014080, 601621055616, 602303045376, 602979983360, 603651869568, 604318704000, 604980486656, 605637217536, 606288896640, 606935523968,
  607577099520, 608213623296, 608845095296, 609471515520, 610092883968, 610709200640, 611320465536, 611926678656, 612527840000, 613123949568,
  613715007360, 614301013376, 614881967616, 615457870080, 616028720768, 616594519680, 617155266816, 617710962176, 618261605760, 618807197568,
  619347737600, 619883225856, 620413662336, 620939047040, 621459379968, 621974661120, 622484890496, 622990068096, 623490193920, 623985267968,
  624475290240, 624960260736, 625440179456, 625915046400, 626384861568, 626849624960, 627309336576, 627763996416, 628213604480, 628658160768,
  629097665280, 629532118016, 629961518976, 630385868160, 630805165568, 631219411200, 631628605056, 632032747136, 632431837440, 632825875968,
  633214862720, 633598797696, 633977680896, 634351512320, 634720291968, 635084019840, 635442695936, 635796320256, 636144892800, 636488413568,
  636826882560, 637160299776, 637488665216, 637811978880, 638130240768, 638443450880, 638751609216, 639054715776, 639352770560, 639645773568,
  639933724800, 640216624256, 640494471936, 640767267840, 641035011968, 641297704320, 641555344896, 641807933696, 642055470720, 642297955968,
  642535389440, 642767771136, 642995101056, 643217379200, 643434605568, 643646780160, 643853902976, 644055974016, 644252993280, 644444960768,
  644631876480, 644813740416, 644990552576, 645162312960, 645329021568, 645490678400, 645647283456, 645798836736, 645945338240, 646086787968,
  646223185920, 646354532096, 646480826496, 646602069120, 646718259968, 646829399040, 646935486336, 647036521856, 647132505600, 647223437568,
  647309317760, 647390146176, 647465922816, 647536647680, 647602320768, 647662942080, 647718511616, 647769029376, 647814495360, 647854909568,
  647890272000, 647920582656, 647945841536, 647966048640, 647981203968, 647991307520, 647996359296, 647996359296, 647991307520, 647981203968,
  647966048640, 647945841536, 647920582656, 647890272000, 647854909568, 647814495360, 647769029376, 647718511616, 647662942080, 647602320768,
  647536647680, 647465922816, 647390146176, 647309317760, 647223437568, 647132505600, 647036521856, 646935486336, 646829399040, 646718259968,
  646602069120, 646480826496, 646354532096, 646223185920, 646086787968, 645945338240, 645798836736, 645647283456, 645490678400, 645329021568,
  645162312960, 644990552576, 644813740416, 644631876480, 644444960768, 644252993280, 644055974016, 643853902976, 643646780160, 643434605568,
  643217379200, 642995101056, 642767771136, 642535389440, 642297955968, 642055470720, 641807933696, 641555344896, 641297704320, 641035011968,
  640767267840, 640494471936, 640216624256, 639933724800, 639645773568, 639352770560, 639054715776, 638751609216, 638443450880, 638130240768,
  637811978880, 637488665216, 637160299776, 636826882560, 636488413568, 636144892800, 635796320256, 635442695936, 635084019840, 634720291968,
  634351512320, 633977680896, 633598797696, 633214862720, 632825875968, 632431837440, 632032747136, 631628605056, 631219411200, 630805165568,
  630385868160, 629961518976, 629532118016, 629097665280, 628658160768, 628213604480, 627763996416, 627309336576, 626849624960, 626384861568,
  625915046400, 625440179456, 624960260736, 624475290240, 623985267968, 623490193920, 622990068096, 622484890496, 621974661120, 621459379968,
  620939047040, 620413662336, 619883225856, 619347737600, 618807197568, 618261605760, 617710962176, 617155266816, 616594519680, 616028720768,
  615457870080, 614881967616, 614301013376, 613715007360, 613123949568, 612527840000, 611926678656, 611320465536, 610709200640, 610092883968,
  609471515520, 608845095296, 608213623296, 607577099520, 606935523968, 606288896640, 605637217536, 604980486656, 604318704000, 603651869568,
  602979983360, 602303045376, 601621055616, 600934014080, 600241920768, 599544775680, 598842578816, 598135330176, 597423029760, 596705677568,
  595983273600, 595255817856, 594523310336, 593785751040, 593043139968, 592295477120, 591542762496, 590784996096, 590022177920, 589254307968,
  588481386240, 587703412736, 586920387456, 586132310400, 585339181568, 584541000960, 583737768576, 582929484416, 582116148480, 581297760768,
  580474321280, 579645830016, 578812286976, 577973692160, 577130045568, 576281347200, 575427597056, 574568795136, 573704941440, 572836035968,
  571962078720, 571083069696, 570199008896, 569309896320, 568415731968, 567516515840, 566612247936, 565702928256, 564788556800, 563869133568,
  562944658560, 562015131776, 561080553216, 560140922880, 559196240768, 558246506880, 557291721216, 556331883776, 555366994560, 554397053568,
  553422060800, 552442016256, 551456919936, 550466771840, 549471571968, 548471320320, 547466016896, 546455661696, 545440254720, 544419795968,
  543394285440, 542363723136, 541328109056, 540287443200, 539241725568, 538190956160, 537135134976, 536074262016, 535008337280, 533937360768,
  532861332480, 531780252416, 530694120576, 529602936960, 528506701568, 527405414400, 526299075456, 525187684736, 524071242240, 522949747968,
  521823201920, 520691604096, 519554954496, 518413253120, 517266499968, 516114695040, 514957838336, 513795929856, 512628969600, 511456957568,
  510279893760, 509097778176, 507910610816, 506718391680, 505521120768, 504318798080, 503111423616, 501898997376, 500681519360, 499458989568,
  498231408000, 496998774656, 495761089536, 494518352640, 493270563968, 492017723520, 490759831296, 489496887296, 488228891520, 486955843968,
  485677744640, 484394593536, 483106390656, 481813136000, 480514829568, 479211471360, 477903061376, 476589599616, 475271086080, 473947520768,
  472618903680, 471285234816, 469946514176, 468602741760, 467253917568, 465900041600, 464541113856, 463177134336, 461808103040, 460434019968,
  459054885120, 457670698496, 456281460096, 454887169920, 453487827968, 452083434240, 450673988736, 449259491456, 447839942400, 446415341568,
  444985688960, 443550984576, 442111228416, 440666420480, 439216560768, 437761649280, 436301686016, 434836670976, 433366604160, 431891485568,
  430411315200, 428926093056, 427435819136, 425940493440, 424440115968, 422934686720, 421424205696, 419908672896, 418388088320, 416862451968,
  415331763840, 413796023936, 412255232256, 410709388800, 409158493568, 407602546560, 406041547776, 404475497216, 402904394880, 401328240768,
  399747034880, 398160777216, 396569467776, 394973106560, 393371693568, 391765228800, 390153712256, 388537143936, 386915523840, 385288851968,
  383657128320, 382020352896, 380378525696, 378731646720, 377079715968, 375422733440, 373760699136, 372093613056, 370421475200, 368744285568,
  367062044160, 365374750976, 363682406016, 361985009280, 360282560768, 358575060480, 356862508416, 355144904576, 353422248960, 351694541568,
  349961782400, 348223971456, 346481108736, 344733194240, 342980227968, 341222209920, 339459140096, 337691018496, 335917845120, 334139619968,
  332356343040, 330568014336, 328774633856, 326976201600, 325172717568, 323364181760, 321550594176, 319731954816, 317908263680, 316079520768,
  314245726080, 312406879616, 310562981376, 308714031360, 306860029568, 305000976000, 303136870656, 301267713536, 299393504640, 297514243968,
  295629931520, 293740567296, 291846151296, 289946683520, 288042163968, 286132592640, 284217969536, 282298294656, 280373568000, 278443789568,
  276508959360, 274569077376, 272624143616, 270674158080, 268719120768, 266759031680, 264793890816, 262823698176, 260848453760, 258868157568,
  256882809600, 254892409856, 252896958336, 250896455040, 248890899968, 246880293120, 244864634496, 242843924096, 240818161920, 238787347968,
  236751482240, 234710564736, 232664595456, 230613574400, 228557501568, 226496376960, 224430200576, 222358972416, 220282692480, 218201360768,
  216114977280, 214023542016, 211927054976, 209825516160, 207718925568, 205607283200, 203490589056, 201368843136, 199242045440, 197110195968,
  194973294720, 192831341696, 190684336896, 188532280320, 186375171968, 184213011840, 182045799936, 179873536256, 177696220800, 175513853568,
  173326434560, 171133963776, 168936441216, 166733866880, 164526240768, 162313562880, 160095833216, 157873051776, 155645218560, 153412333568,
  151174396800, 148931408256, 146683367936, 144430275840, 142172131968, 139908936320, 137640688896, 135367389696, 133089038720, 130805635968,
  128517181440, 126223675136, 123925117056, 121621507200, 119312845568, 116999132160, 114680366976, 112356550016, 110027681280, 107693760768,
  105354788480, 103010764416, 100661688576, 98307560960, 95948381568, 93584150400, 91214867456, 88840532736, 86461146240, 84076707968,
  81687217920, 79292676096, 76893082496, 74488437120, 72078739968, 69663991040, 67244190336, 64819337856, 62389433600, 59954477568,
  57514469760, 55069410176, 52619298816, 50164135680, 47703920768, 45238654080, 42768335616, 40292965376, 37812543360, 35327069568,
  32836544000, 30340966656, 27840337536, 25334656640, 22823923968, 20308139520, 17787303296, 15261415296, 12730475520, 10194483968,
  7653440640, 5107345536, 2556198656, 0]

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
[0, 364632806, 728546107, 1091739903, 1454214194, 1815968980, 2177004261, 2537320037, 2896916307, 3255793072,
  3613950332, 3971388087, 4328106337, 4684105082, 5039384322, 5393944057, 5747784287, 6100905012, 6453306232, 6804987947,
  7155950156, 7506192860, 7855716059, 8204519753, 8552603942, 8899968626, 9246613805, 9592539479, 9937745648, 10282232312,
  10625999471, 10969047125, 11311375274, 11652983918, 11993873058, 12334042693, 12673492823, 13012223448, 13350234568, 13687526183,
  14024098293, 14359950898, 14695083998, 15029497593, 15363191683, 15696166268, 16028421348, 16359956924, 16690772995, 17020869561,
  17350246622, 17678904178, 18006842229, 18334060775, 18660559816, 18986339352, 19311399383, 19635739909, 19959360930, 20282262447,
  20604444459, 20925906966, 21246649968, 21566673465, 21885977457, 22204561944, 22522426926, 22839572403, 23155998375, 23471704842,
  23786691803, 24100959259, 24414507210, 24727335656, 25039444597, 25350834033, 25661503964, 25971454390, 26280685310, 26589196725,
  26896988635, 27204061040, 27510413939, 27816047333, 28120961222, 28425155606, 28728630484, 29031385857, 29333421724, 29634738086,
  29935334943, 30235212294, 30534370140, 30832808480, 31130527315, 31427526644, 31723806468, 32019366787, 32314207600, 32608328908,
  32901730710, 33194413007, 33486375798, 33777619084, 34068142864, 34357947139, 34647031908, 34935397172, 35223042930, 35509969183,
  35796175930, 36081663172, 36366430908, 36650479139, 36933807864, 37216417084, 37498306799, 37779477008, 38059927712, 38339658911,
  38618670604, 38896962792, 39174535475, 39451388653, 39727522326, 40002936494, 40277631157, 40551606315, 40824861968, 41097398116,
  41369214759, 41640311897, 41910689530, 42180347659, 42449286283, 42717505402, 42985005017, 43251785127, 43517845732, 43783186833,
  44047808429, 44311710521, 44574893109, 44837356192, 45099099771, 45360123846, 45620428417, 45880013483, 46138879045, 46397025103,
  46654451657, 46911158707, 47167146253, 47422414295, 47676962832, 47930791865, 48183901394, 48436291419, 48687961940, 48938912957,
  49189144470, 49438656479, 49687448984, 49935521985, 50182875481, 50429509473, 50675423961, 50920618945, 51165094424, 51408850399,
  51651886870, 51894203836, 52135801298, 52376679255, 52616837707, 52856276655, 53094996098, 53332996036, 53570276469, 53806837397,
  54042678820, 54277800738, 54512203150, 54745886057, 54978849458, 55211093354, 55442617744, 55673422628, 55903508007, 56132873880,
  56361520247, 56589447107, 56816654461, 57043142309, 57268910650, 57493959485, 57718288813, 57941898634, 58164788949, 58386959757,
  58608411058, 58829142852, 59049155139, 59268447918, 59487021190, 59704874955, 59922009213, 60138423963, 60354119206, 60569094941,
  60783351169, 60996887889, 61209705102, 61421802807, 61633181005, 61843839695, 62053778878, 62262998553, 62471498721, 62679279381,
  62886340534, 63092682180, 63298304319, 63503206951, 63707390076, 63910853694, 64113597806, 64315622411, 64516927510, 64717513103,
  64917379190, 65116525771, 65314952846, 65512660416, 65709648480, 65905917040, 66101466095, 66296295645, 66490405691, 66683796233,
  66876467271, 67068418806, 67259650837, 67450163365, 67639956391, 67829029914, 68017383935, 68205018454, 68391933472, 68578128988,
  68763605003, 68948361517, 69132398530, 69315716043, 69498314056, 69680192568, 69861351581, 70041791094, 70221511107, 70400511621,
  70578792635, 70756354150, 70933196166, 71109318683, 71284721701, 71459405220, 71633369240, 71806613760, 71979138781, 72150944303,
  72322030326, 72492396849, 72662043873, 72830971397, 72999179421, 73166667945, 73333436968, 73499486490, 73664816511, 73829427031,
  73993318049, 74156489565, 74318941579, 74480674090, 74641687098, 74801980602, 74961554602, 75120409098, 75278544089, 75435959574,
  75592655553, 75748632026, 75903888992, 76058426450, 76212244400, 76365342841, 76517721773, 76669381195, 76820321107, 76970541508,
  77120042397, 77268823774, 77416885638, 77564227989, 77710850827, 77856754151, 78001937960, 78146402254, 78290147032, 78433172294,
  78575478040, 78717064269, 78857930981, 78998078176, 79137505853, 79276214012, 79414202653, 79551471775, 79688021379, 79823851464,
  79958962030, 80093353077, 80227024605, 80359976615, 80492209106, 80623722079, 80754515533, 80884589469, 81013943888, 81142578789,
  81270494173, 81397690041, 81524166393, 81649923230, 81774960552, 81899278360, 82022876655, 82145755437, 82267914708, 82389354468,
  82510074718, 82630075460, 82749356694, 82867918422, 82985760645, 83102883364, 83219286580, 83334970294, 83449934508, 83564179224,
  83677704443, 83790510166, 83902596395, 84013963131, 84124610376, 84234538131, 84343746398, 84452235178, 84560004473, 84667054285,
  84773384615, 84878995464, 84983886834, 85088058727, 85191511143, 85294244084, 85396257552, 85497551547, 85598126070, 85697981122,
  85797116704, 85895532817, 85993229461, 86090206637, 86186464345, 86282002584, 86376821355, 86470920658, 86564300492, 86656960856,
  86748901749, 86840123171, 86930625121, 87020407597, 87109470598, 87197814122, 87285438168, 87372342733, 87458527816, 87543993414,
  87628739525, 87712766147, 87796073277, 87878660913, 87960529051, 88041677689, 88122106824, 88201816453, 88280806573, 88359077180,
  88436628272, 88513459845, 88589571896, 88664964422, 88739637419, 88813590884, 88886824814, 88959339206, 89031134056, 89102209361,
  89172565118, 89242201324, 89311117976, 89379315071, 89446792607, 89513550580, 89579588989, 89644907830, 89709507102, 89773386802,
  89836546928, 89898987479, 89960708453, 90021709848, 90081991664, 90141553899, 90200396552, 90258519623, 90315923112, 90372607019,
  90428571343, 90483816085, 90538341246, 90592146827, 90645232828, 90697599252, 90749246100, 90800173374, 90850381076, 90899869209,
  90948637775, 90996686778, 91044016221, 91090626108, 91136516442, 91181687228, 91226138471, 91269870175, 91312882345, 91355174987,
  91396748106, 91437601708, 91477735799, 91517150385, 91555845473, 91593821069, 91631077180, 91667613814, 91703430977, 91738528677,
  91772906922, 91806565720, 91839505078, 91871725004, 91903225506, 91934006592, 91964068271, 91993410550, 92022033438, 92049936942,
  92077121071, 92103585832, 92129331233, 92154357282, 92178663986, 92202251352, 92225119387, 92247268097, 92268697489, 92289407569,
  92309398342, 92328669813, 92347221986, 92365054865, 92382168454, 92398562754, 92414237768, 92429193496, 92443429938, 92456947093,
  92469744959, 92481823533, 92493182810, 92503822785, 92513743450, 92522944797, 92531426816, 92539189494, 92546232818, 92552556773,
  92558161342, 92563046508, 92567212253, 92570658556, 92573385398, 92575392757, 92576680612, 92577248942, 92577097724, 92576226936,
  92574636555, 92572326559, 92569296925, 92565547631, 92561078656, 92555889977, 92549981574, 92543353426, 92536005513, 92527937816,
  92519150316, 92509642995, 92499415837, 92488468825, 92476801944, 92464415181, 92451308522, 92437481955, 92422935470, 92407669057,
  92391682708, 92374976416, 92357550175, 92339403981, 92320537831, 92300951723, 92280645657, 92259619634, 92237873656, 92215407728,
  92192221855, 92168316044, 92143690304, 92118344645, 92092279078, 92065493617, 92037988277, 92009763074, 91980818025, 91951153149,
  91920768467, 91889664001, 91857839774, 91825295811, 91792032137, 91758048780, 91723345768, 91687923130, 91651780897, 91614919100,
  91577337772, 91539036946, 91500016657, 91460276941, 91419817833, 91378639370, 91336741590, 91294124531, 91250788231, 91206732730,
  91161958067, 91116464281, 91070251413, 91023319502, 90975668588, 90927298711, 90878209910, 90828402225, 90777875695, 90726630358,
  90674666252, 90621983415, 90568581882, 90514461688, 90459622868, 90404065455, 90347789480, 90290794973, 90233081963, 90174650475,
  90115500535, 90055632165, 89995045385, 89933740213, 89871716664, 89808974750, 89745514480, 89681335860, 89616438893, 89550823578,
  89484489909, 89417437878, 89349667472, 89281178673, 89211971458, 89142045799, 89071401663, 89000039012, 88927957801, 88855157978,
  88781639486, 88707402260, 88632446228, 88556771310, 88480377417, 88403264453, 88325432311, 88246880875, 88167610019, 88087619606,
  88006909487, 87925479501, 87843329473, 87760459214, 87676868520, 87592557171, 87507524928, 87421771572, 87335296900, 87248100728,
  87160182887, 87071543225, 86982181605, 86892097911, 86801292038, 86709763895, 86617513406, 86524540509, 86430845155, 86336427309,
  86241286949, 86145424065, 86048838659, 85951530744, 85853500346, 85754747500, 85655272254, 85555074664, 85454154796, 85352512727,
  85250148541, 85147062332, 85043254202, 84938724261, 84833472626, 84727499422, 84620804781, 84513388842, 84405251749, 84296393652,
  84186814707, 84076515076, 83965494924, 83853754421, 83741293741, 83628113062, 83514212566, 83399592442, 83284252893, 83168194122,
  83051416333, 82933919732, 82815704525, 82696770918, 82577119118, 82456749329, 82335661761, 82213856622, 82091334118, 81968094452,
  81844137826, 81719464436, 81594074478, 81467968143, 81341145618, 81213607086, 81085352725, 80956382709, 80826697206, 80696296378,
  80565180382, 80433349367, 80300803479, 80167542857, 80033567632, 79898877927, 79763473855, 79627355520, 79490523018, 79352976434,
  79214715842, 79075741304, 78936052872, 78795650587, 78654534476, 78512704553, 78370160818, 78226903260, 78082931854, 77938246556,
  77792847309, 77646734039, 77499906653, 77352365044, 77204109083, 77055138626, 76905453506, 76755053537, 76603938513, 76452108204,
  76299562358, 76146300700, 75992322930, 75837628722, 75682217724, 75526089557, 75369243812, 75211680051, 75053397807, 74894396579,
  74734675834, 74574235002, 74413073477, 74251190614, 74088585728, 73925258093, 73761206938, 73596431445, 73430930749, 73264703933,
  73097750027, 72930068001, 72761656767, 72592515171, 72422641990, 72252035928, 72080695611, 71908619580, 71735806283, 71562254069,
  71387961178, 71212925727, 71037145700, 70860618927, 70683343065, 70505315558, 70326538529, 70147014146, 69966744457, 69785731349,
  69603976754, 69421482568, 69238251370, 69054284379, 68869583420, 68684150283, 68497986721, 68311094447, 68123475140, 67935130439,
  67746061947, 67556271184, 67365759677, 67174528917, 66982580357, 66789915411, 66596535456, 66402441782, 66207635691, 66012118445,
  65815891269, 65618955348, 65421311779, 65222961670, 65023906090, 64824146069, 64623682597, 64422516625, 64220649063, 64018080782,
  63814812559, 63610845183, 63406179402, 63200815924, 62994755415, 62787998499, 62580546433, 62372400990, 62163562534, 61954031501,
  61743808168, 61532892767, 61321285603, 61108986817, 60895996504, 60682315444, 60467943633, 60252881019, 60037127502, 59820682934,
  59603547117, 59385719803, 59167200826, 58947989835, 58728086426, 58507490144, 58286200616, 58064217276, 57841539503, 57618166761,
  57394098313, 57169333805, 56943872525, 56717713550, 56490855895, 56263298510, 56035040281, 55806080187, 55576416979, 55346049336,
  55114975868, 54883195112, 54650705702, 54417506022, 54183594376, 53948968988, 53713628264, 53477570396, 53240793088, 53003294374,
  52765072099, 52526123839, 52286447387, 52046040092, 51804899594, 51563022980, 51320407521, 51077050290, 50832948220, 50588098147,
  50342496743, 50096140511, 49849025835, 49601148944, 49352505910, 49103092650, 48852904866, 48601938260, 48350188143, 48097649617,
  47844317564, 47590186629, 47335251205, 47079505423, 46822943123, 46565557843, 46307342792, 46048290912, 45788394647, 45527646022,
  45266036610, 45003557482, 44740199157, 44475951547, 44210803884, 43944744670, 43677761487, 43409840928, 43140968443, 42871128136,
  42600302520, 42328472154, 42055615194, 41781706729, 41506717062, 41231251747, 40955318706, 40678904560, 40401990325, 40124583942,
  39846682530, 39568376785, 39289492406, 39010109680, 38730225594, 38449837096, 38168941090, 37887534439, 37605613960, 37323176428,
  37040212667, 36756725265, 36472710853, 36188166015, 35903087283, 35617471138, 35331307817, 35044599893, 34757343685, 34469535467,
  34181171430, 33892241253, 33602747495, 33312686192, 33022053289, 32730844677, 32439056180, 32146683556, 31853722488, 31560161663,
  31266003553, 30971243620, 30675877245, 30379899728, 30083306288, 29786179831, 29488588735, 29190351662, 28891478224, 28591948142,
  28291755915, 27990911331, 27689393302, 27387196035, 27084408646, 26780929943, 26476753745, 26171873776, 25866283598, 25559976656,
  25252946273, 24945202746, 24636721912, 24327496650, 24017519644, 23706801449, 23395316384, 23083056660, 22770032985, 22456218421,
  22141662161, 21826317346, 21510155720, 21193168278, 20875345742, 20556678616, 20237178010, 19916813013, 19595573343, 19273448460,
  18950427483, 18626521724, 18301697169, 17975941961, 17649243912, 17321624764, 16993055367, 16663470338, 16332910225, 16001348556,
  15668748216, 15335135064, 15000448940, 14664725268, 14327889653, 13989963295, 13650917404, 13310731156, 12969388641, 12626865586,
  12283136514, 11938182527, 11591979991, 11244504407, 10895732050, 10545630609, 10194196048, 9841373036, 9487129744, 9131432614,
  8774245912, 8415531443, 8055249427, 7693356309, 7329806664, 6964551153, 6597548330, 6228726331, 5858023358, 5485372382,
  5110699881, 4733925166, 4354959812, 3973705257, 3590055941, 3203880769, 2815038776, 2423367860, 2028678435, 1630747980,
  1229304835, 824017222, 414464674, 0]

private def eVec130 : List Nat :=
[0, 3796612, 7590006, 11380147, 15167000, 18950531, 22730706, 26507491, 30280852, 34050755,
  37817166, 41580050, 45339375, 49095105, 52847209, 56595651, 60340399, 64081418, 67818676, 71552139,
  75281774, 79007547, 82729425, 86447375, 90161364, 93871360, 97577328, 101279237, 104977053, 108670743,
  112360276, 116045619, 119726738, 123403602, 127076178, 130744433, 134408336, 138067855, 141722957, 145373610,
  149019782, 152661442, 156298557, 159931096, 163559027, 167182319, 170800939, 174414857, 178024041, 181628460,
  185228083, 188822877, 192412813, 195997859, 199577985, 203153159, 206723350, 210288528, 213848662, 217403722,
  220953677, 224498497, 228038151, 231572609, 235101840, 238625816, 242144505, 245657877, 249165904, 252668554,
  256165799, 259657608, 263143952, 266624801, 270100126, 273569898, 277034088, 280492665, 283945602, 287392869,
  290834436, 294270276, 297700360, 301124658, 304543142, 307955783, 311362554, 314763425, 318158369, 321547357,
  324930360, 328307352, 331678303, 335043187, 338401975, 341754639, 345101152, 348441486, 351775614, 355103508,
  358425142, 361740487, 365049517, 368352205, 371648523, 374938445, 378221944, 381498993, 384769565, 388033635,
  391291175, 394542160, 397786562, 401024356, 404255516, 407480015, 410697827, 413908928, 417113290, 420310889,
  423501698, 426685692, 429862847, 433033135, 436196533, 439353015, 442502555, 445645130, 448780714, 451909282,
  455030809, 458145272, 461252645, 464352903, 467446024, 470531982, 473610753, 476682313, 479746638, 482803705,
  485853488, 488895966, 491931114, 494958908, 497979325, 500992342, 503997935, 506996082, 509986759, 512969943,
  515945612, 518913742, 521874311, 524827296, 527772675, 530710426, 533640525, 536562951, 539477682, 542384695,
  545283969, 548175481, 551059211, 553935135, 556803234, 559663484, 562515866, 565360357, 568196936, 571025583,
  573846276, 576658994, 579463716, 582260423, 585049092, 587829704, 590602238, 593366674, 596122992, 598871171,
  601611191, 604343033, 607066677, 609782102, 612489289, 615188219, 617878872, 620561229, 623235270, 625900977,
  628558329, 631207309, 633847897, 636480075, 639103824, 641719125, 644325959, 646924309, 649514157, 652095483,
  654668269, 657232499, 659788153, 662335215, 664873666, 667403489, 669924666, 672437179, 674941013, 677436149,
  679922569, 682400259, 684869199, 687329374, 689780767, 692223361, 694657140, 697082087, 699498186, 701905421,
  704303775, 706693233, 709073779, 711445397, 713808071, 716161785, 718506525, 720842275, 723169018, 725486741,
  727795429, 730095065, 732385635, 734667125, 736939520, 739202804, 741456965, 743701986, 745937855, 748164556,
  750382076, 752590400, 754789516, 756979408, 759160064, 761331469, 763493611, 765646475, 767790050, 769924320,
  772049274, 774164898, 776271180, 778368107, 780455666, 782533844, 784602629, 786662009, 788711972, 790752505,
  792783596, 794805234, 796817406, 798820100, 800813306, 802797011, 804771205, 806735875, 808691011, 810636601,
  812572635, 814499101, 816415989, 818323288, 820220987, 822109076, 823987544, 825856382, 827715578, 829565123,
  831405007, 833235220, 835055752, 836866593, 838667734, 840459166, 842240878, 844012862, 845775109, 847527609,
  849270354, 851003334, 852726541, 854439966, 856143601, 857837437, 859521466, 861195680, 862860069, 864514628,
  866159346, 867794217, 869419233, 871034387, 872639670, 874235075, 875820595, 877396223, 878961952, 880517774,
  882063683, 883599671, 885125733, 886641862, 888148050, 889644292, 891130582, 892606913, 894073279, 895529673,
  896976092, 898412527, 899838975, 901255428, 902661883, 904058332, 905444772, 906821197, 908187602, 909543981,
  910890331, 912226645, 913552921, 914869152, 916175336, 917471466, 918757540, 920033552, 921299499, 922555377,
  923801183, 925036911, 926262560, 927478124, 928683602, 929878988, 931064281, 932239477, 933404574, 934559567,
  935704454, 936839234, 937963902, 939078456, 940182895, 941277215, 942361415, 943435493, 944499445, 945553272,
  946596969, 947630537, 948653973, 949667276, 950670445, 951663477, 952646372, 953619129, 954581747, 955534225,
  956476562, 957408757, 958330809, 959242719, 960144486, 961036109, 961917588, 962788923, 963650114, 964501162,
  965342066, 966172826, 966993443, 967803918, 968604251, 969394442, 970174492, 970944403, 971704175, 972453810,
  973193308, 973922670, 974641898, 975350994, 976049959, 976738795, 977417503, 978086085, 978744543, 979392880,
  980031097, 980659196, 981277180, 981885052, 982482813, 983070467, 983648016, 984215463, 984772811, 985320062,
  985857221, 986384290, 986901272, 987408171, 987904990, 988391733, 988868404, 989335007, 989791544, 990238021,
  990674441, 991100808, 991517127, 991923402, 992319638, 992705839, 993082009, 993448154, 993804278, 994150386,
  994486483, 994812575, 995128666, 995434762, 995730868, 996016990, 996293133, 996559303, 996815506, 997061747,
  997298033, 997524370, 997740763, 997947219, 998143745, 998330347, 998507030, 998673803, 998830671, 998977642,
  999114721, 999241917, 999359237, 999466687, 999564274, 999652007, 999729892, 999797937, 999856150, 999904538,
  999943109, 999971871, 999990832, 1000000000, 999999383, 999988990, 999968828, 999938906, 999899233, 999849818,
  999790668, 999721792, 999643200, 999554901, 999456902, 999349215, 999231847, 999104808, 998968107, 998821754,
  998665758, 998500129, 998324876, 998140010, 997945540, 997741476, 997527828, 997304607, 997071821, 996829483,
  996577601, 996316187, 996045250, 995764802, 995474854, 995175415, 994866497, 994548110, 994220266, 993882975,
  993536249, 993180100, 992814537, 992439573, 992055219, 991661487, 991258388, 990845933, 990424136, 989993007,
  989552558, 989102802, 988643751, 988175417, 987697812, 987210948, 986714838, 986209495, 985694931, 985171158,
  984638191, 984096040, 983544721, 982984245, 982414625, 981835875, 981248009, 980651039, 980044979, 979429842,
  978805643, 978172395, 977530111, 976878806, 976218494, 975549188, 974870902, 974183652, 973487451, 972782314,
  972068255, 971345288, 970613428, 969872691, 969123090, 968364640, 967597358, 966821256, 966036351, 965242658,
  964440192, 963628968, 962809002, 961980310, 961142905, 960296806, 959442026, 958578582, 957706490, 956825765,
  955936424, 955038482, 954131956, 953216862, 952293217, 951361035, 950420335, 949471132, 948513443, 947547285,
  946572674, 945589627, 944598161, 943598292, 942590038, 941573416, 940548442, 939515134, 938473509, 937423584,
  936365376, 935298904, 934224183, 933141233, 932050069, 930950711, 929843175, 928727479, 927603641, 926471679,
  925331610, 924183453, 923027226, 921862946, 920690632, 919510301, 918321972, 917125663, 915921393, 914709179,
  913489041, 912260995, 911025062, 909781259, 908529605, 907270118, 906002817, 904727722, 903444849, 902154219,
  900855849, 899549760, 898235969, 896914496, 895585359, 894248577, 892904170, 891552156, 890192555, 888825386,
  887450667, 886068418, 884678658, 883281407, 881876683, 880464506, 879044895, 877617870, 876183451, 874741656,
  873292506, 871836021, 870372221, 868901126, 867422757, 865937134, 864444278, 862944209, 861436948, 859922517,
  858400935, 856872226, 855336408, 853793505, 852243537, 850686526, 849122494, 847551462, 845973451, 844388485,
  842796584, 841197771, 839592067, 837979496, 836360078, 834733838, 833100795, 831460974, 829814397, 828161085,
  826501062, 824834351, 823160973, 821480952, 819794311, 818101071, 816401257, 814694890, 812981994, 811262592,
  809536707, 807804362, 806065579, 804320382, 802568794, 800810838, 799046538, 797275915, 795498995, 793715799,
  791926351, 790130674, 788328792, 786520727, 784706504, 782886145, 781059673, 779227112, 777388485, 775543816,
  773693127, 771836442, 769973784, 768105177, 766230644, 764350208, 762463892, 760571720, 758673715, 756769899,
  754860297, 752944932, 751023826, 749097003, 747164487, 745226299, 743282464, 741333004, 739377943, 737417303,
  735451108, 733479380, 731502143, 729519420, 727531233, 725537605, 723538560, 721534120, 719524308, 717509147,
  715488659, 713462867, 711431794, 709395463, 707353896, 705307115, 703255144, 701198005, 699135720, 697068311,
  694995802, 692918214, 690835569, 688747891, 686655200, 684557520, 682454872, 680347279, 678234762, 676117344,
  673995047, 671867891, 669735900, 667599095, 665457498, 663311130, 661160013, 659004169, 656843619, 654678384,
  652508487, 650333948, 648154790, 645971032, 643782697, 641589805, 639392392, 637190493, 634984141, 632773371,
  630558218, 628338714, 626114894, 623886790, 621654436, 619417864, 617177106, 614932196, 612683164, 610430042,
  608172863, 605911656, 603646454, 601377286, 599104184, 596827178, 594546297, 592261571, 589973031, 587680705,
  585384622, 583084812, 580781303, 578474123, 576163301, 573848865, 571530843, 569209261, 566884148, 564555531,
  562223436, 559887891, 557548922, 555206555, 552860817, 550511733, 548159328, 545803630, 543444663, 541082451,
  538717021, 536348396, 533976602, 531601663, 529223603, 526842445, 524458215, 522070935, 519680629, 517287320,
  514891031, 512491785, 510089606, 507684515, 505276534, 502865687, 500451996, 498035481, 495616165, 493194069,
  490769215, 488341624, 485911317, 483478315, 481042639, 478604308, 476163344, 473719768, 471273598, 468824855,
  466373558, 463919728, 461463384, 459004545, 456543230, 454079459, 451613250, 449144622, 446673594, 444200184,
  441724410, 439246291, 436765845, 434283089, 431798041, 429310720, 426821141, 424329324, 421835285, 419339041,
  416840609, 414340006, 411837248, 409332353, 406825336, 404316214, 401805004, 399291720, 396776380, 394258999,
  391739592, 389218176, 386694765, 384169376, 381642023, 379112721, 376581485, 374048331, 371513273, 368976325,
  366437503, 363896820, 361354291, 358809931, 356263752, 353715770, 351165998, 348614449, 346061139, 343506079,
  340949283, 338390766, 335830540, 333268618, 330705014, 328141410, 325577806, 323014202, 320450598, 317886994,
  315323390, 312759786, 310196182, 307632578, 305068974, 302505370, 299941766, 297378162, 294814558, 292250954,
  289687350, 287123746, 284560142, 281996538, 279432934, 276869330, 274305726, 271742122, 269178518, 266614914,
  264051310, 261487706, 258924102, 256360498, 253796894, 251233290, 248669685, 246106080, 243542475, 240978870,
  238415265, 235851660, 233288055, 230724450, 228160845, 225597240, 223033635, 220470030, 217906425, 215342820,
  212779215, 210215610, 207652005, 205088400, 202524795, 199961190, 197397585, 194833980, 192270375, 189706770,
  187143165, 184579560, 182015955, 179452350, 176888745, 174325140, 171761535, 169197930, 166634325, 164070720,
  161507115, 158943510, 156379905, 153816300, 151252695, 148689090, 146125485, 143561880, 140998275, 138434670,
  135871065, 133307460, 130743855, 128180250, 125616645, 123053040, 120489435, 117925830, 115362225, 112798620,
  110235015, 107671410, 105107805, 102544200, 99980595, 97416990, 94853385, 92289780, 89726175, 87162570,
  84598965, 82035360, 79471755, 76908150, 74344545, 71780940, 69217335, 66653730, 64090125, 61526520,
  58962915, 56399310, 53835705, 51272100, 48708495, 46144890, 43581285, 41017680, 38454075, 35890470,
  33326865, 30763260, 28199655, 25636050, 23072445, 20508840, 17945235, 15381630, 12818025, 10254420,
  7690815, 5127210, 2563605, 0]

private def u130 : List Nat :=
[0, 364632807, 728546108, 1091739904, 1454214195, 1815968981, 2177004262, 2537320038, 2896916308, 3255793073,
  3613950333, 3971388088, 4328106338, 4684105084, 5039384324, 5393944059, 5747784289, 6100905014, 6453306234, 6804987949,
  7155950158, 7506192862, 7855716061, 8204519755, 8552603944, 8899968629, 9246613808, 9592539482, 9937745651, 10282232315,
  10625999474, 10969047128, 11311375277, 11652983921, 11993873061, 12334042696, 12673492826, 13012223452, 13350234572, 13687526187,
  14024098297, 14359950902, 14695084002, 15029497597, 15363191687, 15696166272, 16028421352, 16359956928, 16690772999, 17020869565,
  17350246627, 17678904183, 18006842234, 18334060780, 18660559821, 18986339357, 19311399388, 19635739914, 19959360935, 20282262452,
  20604444464, 20925906971, 21246649974, 21566673471, 21885977463, 22204561950, 22522426932, 22839572409, 23155998381, 23471704848,
  23786691809, 24100959265, 24414507216, 24727335662, 25039444603, 25350834040, 25661503971, 25971454397, 26280685317, 26589196732,
  26896988642, 27204061047, 27510413946, 27816047340, 28120961229, 28425155613, 28728630491, 29031385864, 29333421731, 29634738094,
  29935334951, 30235212302, 30534370148, 30832808488, 31130527323, 31427526652, 31723806476, 32019366795, 32314207608, 32608328916,
  32901730718, 33194413015, 33486375807, 33777619093, 34068142873, 34357947148, 34647031917, 34935397181, 35223042939, 35509969192,
  35796175939, 36081663181, 36366430917, 36650479148, 36933807873, 37216417093, 37498306809, 37779477018, 38059927722, 38339658921,
  38618670614, 38896962802, 39174535485, 39451388663, 39727522336, 40002936504, 40277631167, 40551606325, 40824861978, 41097398126,
  41369214770, 41640311908, 41910689541, 42180347670, 42449286294, 42717505413, 42985005028, 43251785138, 43517845743, 43783186844,
  44047808440, 44311710532, 44574893120, 44837356203, 45099099782, 45360123858, 45620428429, 45880013495, 46138879057, 46397025115,
  46654451669, 46911158719, 47167146265, 47422414307, 47676962844, 47930791877, 48183901406, 48436291431, 48687961952, 48938912969,
  49189144482, 49438656492, 49687448997, 49935521998, 50182875494, 50429509486, 50675423974, 50920618958, 51165094437, 51408850412,
  51651886883, 51894203849, 52135801311, 52376679268, 52616837720, 52856276668, 53094996111, 53332996050, 53570276483, 53806837411,
  54042678834, 54277800752, 54512203164, 54745886071, 54978849472, 55211093368, 55442617758, 55673422642, 55903508021, 56132873894,
  56361520261, 56589447121, 56816654475, 57043142324, 57268910665, 57493959500, 57718288828, 57941898649, 58164788964, 58386959772,
  58608411073, 58829142867, 59049155154, 59268447933, 59487021205, 59704874970, 59922009228, 60138423978, 60354119221, 60569094956,
  60783351184, 60996887905, 61209705118, 61421802823, 61633181021, 61843839711, 62053778894, 62262998569, 62471498737, 62679279397,
  62886340550, 63092682196, 63298304335, 63503206967, 63707390092, 63910853710, 64113597822, 64315622427, 64516927526, 64717513119,
  64917379207, 65116525788, 65314952863, 65512660433, 65709648497, 65905917057, 66101466112, 66296295662, 66490405708, 66683796250,
  66876467288, 67068418823, 67259650854, 67450163382, 67639956408, 67829029931, 68017383952, 68205018471, 68391933489, 68578129005,
  68763605020, 68948361535, 69132398548, 69315716061, 69498314074, 69680192586, 69861351599, 70041791112, 70221511125, 70400511639,
  70578792653, 70756354168, 70933196184, 71109318701, 71284721719, 71459405238, 71633369258, 71806613778, 71979138799, 72150944321,
  72322030344, 72492396867, 72662043891, 72830971416, 72999179440, 73166667964, 73333436987, 73499486509, 73664816530, 73829427050,
  73993318068, 74156489584, 74318941598, 74480674109, 74641687117, 74801980621, 74961554621, 75120409117, 75278544108, 75435959593,
  75592655572, 75748632045, 75903889011, 76058426469, 76212244419, 76365342860, 76517721792, 76669381214, 76820321126, 76970541528,
  77120042417, 77268823794, 77416885658, 77564228009, 77710850847, 77856754171, 78001937980, 78146402274, 78290147052, 78433172314,
  78575478060, 78717064289, 78857931001, 78998078196, 79137505873, 79276214032, 79414202673, 79551471795, 79688021399, 79823851484,
  79958962050, 80093353097, 80227024625, 80359976635, 80492209126, 80623722099, 80754515553, 80884589489, 81013943908, 81142578810,
  81270494194, 81397690062, 81524166414, 81649923251, 81774960573, 81899278381, 82022876676, 82145755458, 82267914729, 82389354489,
  82510074739, 82630075481, 82749356715, 82867918443, 82985760666, 83102883385, 83219286601, 83334970315, 83449934529, 83564179245,
  83677704464, 83790510187, 83902596416, 84013963152, 84124610397, 84234538152, 84343746419, 84452235199, 84560004494, 84667054306,
  84773384636, 84878995485, 84983886855, 85088058748, 85191511164, 85294244105, 85396257573, 85497551568, 85598126092, 85697981144,
  85797116726, 85895532839, 85993229483, 86090206659, 86186464367, 86282002606, 86376821377, 86470920680, 86564300514, 86656960878,
  86748901771, 86840123193, 86930625143, 87020407619, 87109470620, 87197814144, 87285438190, 87372342755, 87458527838, 87543993436,
  87628739547, 87712766169, 87796073299, 87878660935, 87960529073, 88041677711, 88122106846, 88201816475, 88280806595, 88359077202,
  88436628294, 88513459867, 88589571918, 88664964444, 88739637441, 88813590906, 88886824836, 88959339228, 89031134078, 89102209383,
  89172565140, 89242201346, 89311117998, 89379315093, 89446792629, 89513550602, 89579589011, 89644907852, 89709507124, 89773386824,
  89836546950, 89898987501, 89960708475, 90021709870, 90081991686, 90141553921, 90200396574, 90258519645, 90315923134, 90372607041,
  90428571365, 90483816107, 90538341268, 90592146849, 90645232850, 90697599274, 90749246122, 90800173396, 90850381098, 90899869231,
  90948637797, 90996686800, 91044016243, 91090626130, 91136516464, 91181687250, 91226138493, 91269870197, 91312882367, 91355175009,
  91396748128, 91437601730, 91477735821, 91517150407, 91555845495, 91593821091, 91631077202, 91667613836, 91703430999, 91738528699,
  91772906944, 91806565742, 91839505100, 91871725026, 91903225528, 91934006614, 91964068293, 91993410572, 92022033460, 92049936964,
  92077121093, 92103585854, 92129331255, 92154357304, 92178664008, 92202251374, 92225119409, 92247268119, 92268697511, 92289407591,
  92309398364, 92328669835, 92347222008, 92365054887, 92382168476, 92398562776, 92414237790, 92429193518, 92443429960, 92456947115,
  92469744981, 92481823555, 92493182832, 92503822807, 92513743472, 92522944819, 92531426838, 92539189516, 92546232840, 92552556795,
  92558161364, 92563046530, 92567212275, 92570658578, 92573385420, 92575392779, 92576680634, 92577248964, 92577097746, 92576226958,
  92574636577, 92572326581, 92569296947, 92565547653, 92561078678, 92555889999, 92549981596, 92543353448, 92536005535, 92527937838,
  92519150338, 92509643017, 92499415859, 92488468847, 92476801966, 92464415203, 92451308544, 92437481977, 92422935492, 92407669079,
  92391682730, 92374976438, 92357550197, 92339404003, 92320537853, 92300951745, 92280645679, 92259619656, 92237873678, 92215407750,
  92192221877, 92168316066, 92143690326, 92118344667, 92092279100, 92065493639, 92037988299, 92009763096, 91980818047, 91951153171,
  91920768489, 91889664023, 91857839796, 91825295833, 91792032159, 91758048802, 91723345790, 91687923152, 91651780919, 91614919122,
  91577337794, 91539036968, 91500016678, 91460276962, 91419817854, 91378639391, 91336741611, 91294124552, 91250788252, 91206732751,
  91161958088, 91116464302, 91070251434, 91023319523, 90975668609, 90927298732, 90878209931, 90828402246, 90777875716, 90726630379,
  90674666273, 90621983436, 90568581903, 90514461709, 90459622889, 90404065476, 90347789501, 90290794994, 90233081984, 90174650496,
  90115500556, 90055632186, 89995045406, 89933740234, 89871716685, 89808974771, 89745514501, 89681335881, 89616438914, 89550823599,
  89484489930, 89417437899, 89349667493, 89281178694, 89211971478, 89142045819, 89071401683, 89000039032, 88927957821, 88855157998,
  88781639506, 88707402280, 88632446248, 88556771330, 88480377437, 88403264473, 88325432331, 88246880895, 88167610039, 88087619626,
  88006909507, 87925479521, 87843329493, 87760459234, 87676868540, 87592557191, 87507524948, 87421771592, 87335296920, 87248100748,
  87160182907, 87071543245, 86982181625, 86892097931, 86801292058, 86709763915, 86617513426, 86524540528, 86430845174, 86336427328,
  86241286968, 86145424084, 86048838678, 85951530763, 85853500365, 85754747519, 85655272273, 85555074683, 85454154815, 85352512746,
  85250148560, 85147062351, 85043254221, 84938724280, 84833472645, 84727499441, 84620804800, 84513388861, 84405251768, 84296393671,
  84186814726, 84076515095, 83965494943, 83853754440, 83741293760, 83628113080, 83514212584, 83399592460, 83284252911, 83168194140,
  83051416351, 82933919750, 82815704543, 82696770936, 82577119136, 82456749347, 82335661779, 82213856640, 82091334136, 81968094470,
  81844137844, 81719464454, 81594074496, 81467968161, 81341145636, 81213607104, 81085352743, 80956382727, 80826697224, 80696296396,
  80565180400, 80433349384, 80300803496, 80167542874, 80033567649, 79898877944, 79763473872, 79627355537, 79490523035, 79352976451,
  79214715859, 79075741321, 78936052889, 78795650604, 78654534493, 78512704570, 78370160835, 78226903277, 78082931871, 77938246573,
  77792847326, 77646734056, 77499906670, 77352365061, 77204109100, 77055138642, 76905453522, 76755053553, 76603938529, 76452108220,
  76299562374, 76146300716, 75992322946, 75837628738, 75682217740, 75526089573, 75369243828, 75211680067, 75053397823, 74894396595,
  74734675850, 74574235018, 74413073493, 74251190630, 74088585744, 73925258109, 73761206954, 73596431460, 73430930764, 73264703948,
  73097750042, 72930068016, 72761656782, 72592515186, 72422642005, 72252035943, 72080695626, 71908619595, 71735806298, 71562254084,
  71387961193, 71212925742, 71037145715, 70860618942, 70683343080, 70505315573, 70326538544, 70147014161, 69966744471, 69785731363,
  69603976768, 69421482582, 69238251384, 69054284393, 68869583434, 68684150297, 68497986735, 68311094461, 68123475154, 67935130453,
  67746061961, 67556271198, 67365759691, 67174528931, 66982580371, 66789915425, 66596535470, 66402441796, 66207635704, 66012118458,
  65815891282, 65618955361, 65421311792, 65222961683, 65023906103, 64824146082, 64623682610, 64422516638, 64220649076, 64018080795,
  63814812572, 63610845196, 63406179415, 63200815937, 62994755428, 62787998512, 62580546446, 62372401003, 62163562546, 61954031513,
  61743808180, 61532892779, 61321285615, 61108986829, 60895996516, 60682315456, 60467943645, 60252881031, 60037127514, 59820682946,
  59603547129, 59385719815, 59167200838, 58947989847, 58728086438, 58507490156, 58286200628, 58064217287, 57841539514, 57618166772,
  57394098324, 57169333816, 56943872536, 56717713561, 56490855906, 56263298521, 56035040292, 55806080198, 55576416990, 55346049347,
  55114975879, 54883195123, 54650705713, 54417506033, 54183594387, 53948968998, 53713628274, 53477570406, 53240793098, 53003294384,
  52765072109, 52526123849, 52286447397, 52046040102, 51804899604, 51563022990, 51320407531, 51077050300, 50832948230, 50588098157,
  50342496753, 50096140521, 49849025845, 49601148954, 49352505919, 49103092659, 48852904875, 48601938269, 48350188152, 48097649626,
  47844317573, 47590186638, 47335251214, 47079505432, 46822943132, 46565557852, 46307342801, 46048290921, 45788394656, 45527646031,
  45266036619, 45003557491, 44740199165, 44475951555, 44210803892, 43944744678, 43677761495, 43409840936, 43140968451, 42871128144,
  42600302528, 42328472162, 42055615202, 41781706737, 41506717070, 41231251755, 40955318714, 40678904568, 40401990333, 40124583949,
  39846682537, 39568376792, 39289492413, 39010109687, 38730225601, 38449837103, 38168941097, 37887534446, 37605613967, 37323176435,
  37040212674, 36756725272, 36472710860, 36188166022, 35903087290, 35617471145, 35331307824, 35044599899, 34757343691, 34469535473,
  34181171436, 33892241259, 33602747501, 33312686198, 33022053295, 32730844683, 32439056186, 32146683562, 31853722494, 31560161669,
  31266003559, 30971243626, 30675877251, 30379899734, 30083306294, 29786179836, 29488588740, 29190351667, 28891478229, 28591948147,
  28291755920, 27990911336, 27689393307, 27387196040, 27084408651, 26780929948, 26476753750, 26171873781, 25866283603, 25559976661,
  25252946278, 24945202751, 24636721917, 24327496654, 24017519648, 23706801453, 23395316388, 23083056664, 22770032989, 22456218425,
  22141662165, 21826317350, 21510155724, 21193168282, 20875345746, 20556678620, 20237178014, 19916813017, 19595573347, 19273448464,
  18950427486, 18626521727, 18301697172, 17975941964, 17649243915, 17321624767, 16993055370, 16663470341, 16332910228, 16001348559,
  15668748219, 15335135067, 15000448943, 14664725271, 14327889656, 13989963298, 13650917407, 13310731159, 12969388643, 12626865588,
  12283136516, 11938182529, 11591979993, 11244504409, 10895732052, 10545630611, 10194196050, 9841373038, 9487129746, 9131432616,
  8774245914, 8415531445, 8055249429, 7693356311, 7329806666, 6964551155, 6597548331, 6228726332, 5858023359, 5485372383,
  5110699882, 4733925167, 4354959813, 3973705258, 3590055942, 3203880770, 2815038777, 2423367861, 2028678436, 1630747981,
  1229304836, 824017223, 414464675, 0]

private def c170_m0 : List Nat :=
[0, 312332058, 624056848, 935174288, 1245684296, 1555586789, 1864881686, 2173568904, 2481648362, 2789119978,
  3095983671, 3402239360, 3707886964, 4012926403, 4317357596, 4621180463, 4924394924, 5227000898, 5528998306, 5830387069,
  6131167107, 6431338342, 6730900694, 7029854085, 7328198436, 7625933669, 7923059706, 8219576469, 8515483880, 8810781861,
  9105470336, 9399549227, 9693018457, 9985877950, 10278127629, 10569767418, 10860797240, 11151217020, 11441026682, 11730226151,
  12018815351, 12306794207, 12594162644, 12880920588, 13167067964, 13452604698, 13737530715, 14021845942, 14305550305, 14588643731,
  14871126147, 15152997479, 15434257654, 15714906600, 15994944245, 16274370516, 16553185341, 16831388649, 17108980368, 17385960427,
  17662328754, 17938085279, 18213229930, 18487762638, 18761683332, 19034991942, 19307688398, 19579772631, 19851244571, 20122104149,
  20392351296, 20661985944, 20931008024, 21199417467, 21467214206, 21734398173, 22000969300, 22266927520, 22532272766, 22797004971,
  23061124068, 23324629991, 23587522674, 23849802051, 24111468056, 24372520624, 24632959689, 24892785187, 25151997053, 25410595222,
  25668579630, 25925950213, 26182706908, 26438849651, 26694378379, 26949293028, 27203593537, 27457279842, 27710351882, 27962809594,
  28214652917, 28465881789, 28716496149, 28966495937, 29215881091, 29464651551, 29712807257, 29960348150, 30207274169, 30453585256,
  30699281351, 30944362395, 31188828330, 31432679098, 31675914640, 31918534899, 32160539818, 32401929339, 32642703406, 32882861961,
  33122404949, 33361332313, 33599643998, 33837339948, 34074420108, 34310884423, 34546732838, 34781965299, 35016581752, 35250582143,
  35483966418, 35716734524, 35948886408, 36180422017, 36411341299, 36641644201, 36871330672, 37100400660, 37328854114, 37556690983,
  37783911215, 38010514761, 38236501570, 38461871592, 38686624777, 38910761076, 39134280440, 39357182820, 39579468167, 39801136433,
  40022187570, 40242621530, 40462438265, 40681637728, 40900219872, 41118184650, 41335532016, 41552261923, 41768374325, 41983869177,
  42198746433, 42413006047, 42626647974, 42839672170, 43052078590, 43263867189, 43475037923, 43685590748, 43895525621, 44104842497,
  44313541334, 44521622088, 44729084716, 44935929175, 45142155423, 45347763417, 45552753115, 45757124475, 45960877455, 46164012013,
  46366528108, 46568425698, 46769704742, 46970365199, 47170407028, 47369830189, 47568634641, 47766820343, 47964387256, 48161335340,
  48357664554, 48553374860, 48748466218, 48942938588, 49136791932, 49330026210, 49522641385, 49714637417, 49906014269, 50096771902,
  50286910278, 50476429360, 50665329111, 50853609493, 51041270469, 51228312003, 51414734058, 51600536597, 51785719585, 51970282986,
  52154226764, 52337550884, 52520255310, 52702340008, 52883804943, 53064650081, 53244875388, 53424480830, 53603466373, 53781831984,
  53959577630, 54136703279, 54313208898, 54489094455, 54664359918, 54839005255, 55013030436, 55186435429, 55359220204, 55531384731,
  55702928979, 55873852919, 56044156522, 56213839759, 56382902601, 56551345019, 56719166986, 56886368474, 57052949456, 57218909905,
  57384249795, 57548969099, 57713067791, 57876545846, 58039403239, 58201639945, 58363255940, 58524251200, 58684625701, 58844379420,
  59003512335, 59162024422, 59319915660, 59477186027, 59633835502, 59789864064, 59945271692, 60100058367, 60254224068, 60407768777,
  60560692475, 60712995143, 60864676763, 61015737317, 61166176788, 61315995159, 61465192414, 61613768537, 61761723512, 61909057324,
  62055769958, 62201861400, 62347331635, 62492180650, 62636408432, 62780014967, 62923000244, 63065364250, 63207106973, 63348228402,
  63488728527, 63628607336, 63767864820, 63906500968, 64044515771, 64181909220, 64318681307, 64454832023, 64590361359, 64725269308,
  64859555863, 64993221016, 65126264761, 65258687091, 65390488000, 65521667482, 65652225532, 65782162144, 65911477313, 66040171034,
  66168243303, 66295694115, 66422523467, 66548731354, 66674317773, 66799282720, 66923626191, 67047348184, 67170448695, 67292927722,
  67414785262, 67536021312, 67656635869, 67776628931, 67896000495, 68014750559, 68132879120, 68250386176, 68367271724, 68483535762,
  68599178287, 68714199297, 68828598788, 68942376758, 69055533203, 69168068120, 69279981506, 69391273356, 69501943667, 69611992434,
  69721419652, 69830225316, 69938409421, 70045971960, 70152912927, 70259232314, 70364930114, 70470006319, 70574460919, 70678293905,
  70781505267, 70884094994, 70986063076, 71087409501, 71188134259, 71288237338, 71387718726, 71486578412, 71584816383, 71682432628,
  71779427136, 71875799895, 71971550893, 72066680119, 72161187562, 72255073211, 72348337055, 72440979084, 72532999289, 72624397659,
  72715174186, 72805328861, 72894861676, 72983772623, 73072061694, 73159728884, 73246774186, 73333197595, 73418999106, 73504178716,
  73588736420, 73672672217, 73755986104, 73838678080, 73920748145, 74002196299, 74083022543, 74163226879, 74242809310, 74321769840,
  74400108473, 74477825215, 74554920072, 74631393051, 74707244160, 74782473408, 74857080805, 74931066362, 75004430090, 75077172003,
  75149292114, 75220790437, 75291666988, 75361921784, 75431554842, 75500566180, 75568955818, 75636723776, 75703870075, 75770394738,
  75836297787, 75901579247, 75966239143, 76030277500, 76093694346, 76156489708, 76218663615, 76280216096, 76341147182, 76401456904,
  76461145295, 76520212387, 76578658215, 76636482813, 76693686216, 76750268461, 76806229585, 76861569626, 76916288623, 76970386615,
  77023863642, 77076719745, 77128954965, 77180569345, 77231562928, 77281935757, 77331687877, 77380819332, 77429330168, 77477220431,
  77524490167, 77571139423, 77617168246, 77662576684, 77707364786, 77751532599, 77795080173, 77838007556, 77880314798, 77922001948,
  77963069056, 78003516172, 78043343345, 78082550625, 78121138062, 78159105706, 78196453607, 78233181814, 78269290377, 78304779344,
  78339648765, 78373898688, 78407529162, 78440540234, 78472931952, 78504704362, 78535857510, 78566391442, 78596306202, 78625601834,
  78654278381, 78682335886, 78709774389, 78736593931, 78762794551, 78788376286, 78813339173, 78837683247, 78861408542, 78884515090,
  78907002922, 78928872066, 78950122550, 78970754400, 78990767638, 79010162286, 79028938363, 79047095886, 79064634870, 79081555327,
  79097857266, 79113540695, 79128605617, 79143052034, 79156879943, 79170089340, 79182680215, 79194652557, 79206006350, 79216741574,
  79226858206, 79236356218, 79245235578, 79253496249, 79261138189, 79268161352, 79274565685, 79280351131, 79285517627, 79290065103,
  79293993483, 79297302685, 79299992618, 79302063184, 79303514277, 79304345782, 79304557575, 79304149540, 79303121572, 79301473577,
  79299205472, 79296317184, 79292808647, 79288679805, 79283930609, 79278561018, 79272570999, 79265960528, 79258729587, 79250878166,
  79242406262, 79233313879, 79223601029, 79213267729, 79202314003, 79190739883, 79178545405, 79165730613, 79152295556, 79138240289,
  79123564873, 79108269374, 79092353865, 79075818424, 79058663135, 79040888085, 79022493367, 79003479079, 78983845323, 78963592205,
  78942719836, 78921228330, 78899117806, 78876388386, 78853040197, 78829073368, 78804488032, 78779284325, 78753462387, 78727022362,
  78699964395, 78672288634, 78643995230, 78615084340, 78585556119, 78555410725, 78524648318, 78493269060, 78461273116, 78428660651,
  78395431832, 78361586829, 78327125811, 78292048950, 78256356417, 78220048386, 78183125031, 78145586526, 78107433046, 78068664767,
  78029281863, 77989284511, 77948672885, 77907447161, 77865607514, 77823154118, 77780087146, 77736406772, 77692113167, 77647206503,
  77601686949, 77555554674, 77508809845, 77461452627, 77413483183, 77364901675, 77315708263, 77265903107, 77215486371, 77164458215,
  77112818796, 77060568270, 77007706786, 76954234493, 76900151533, 76845458047, 76790154172, 76734240043, 76677715789, 76620581535,
  76562837401, 76504483502, 76445519946, 76385946838, 76325764277, 76264972356, 76203571162, 76141560776, 76078941273, 76015712721,
  75951875182, 75887428711, 75822373358, 75756709165, 75690436168, 75623554394, 75556063862, 75487964583, 75419256560, 75349939786,
  75280014246, 75209479915, 75138336759, 75066584735, 74994223788, 74921253854, 74847674858, 74773486714, 74698689327, 74623282588,
  74547266376, 74470640559, 74393404991, 74315559514, 74237103956, 74158038131, 74078361839, 73998074865, 73917176980, 73835667938,
  73753547477, 73670815320, 73587471171, 73503514716, 73418945624, 73333763544, 73247968106, 73161558919, 73074535572, 72986897632,
  72898644643, 72809776125, 72720291574, 72630190459, 72539472224, 72448136284, 72356182025, 72263608803, 72170415941, 72076602730,
  71982168424, 71887112242, 71791433361, 71695130919, 71598204007, 71500651671, 71402472906, 71303666653, 71204231795, 71104167151,
  71003471472, 70902143432, 70800181621, 70697584534, 70594350557, 70490477944, 70385968171, 70280822695, 70175043315, 70068631982,
  69961590077, 69853918966, 69745619968, 69636694410, 69527143600, 69416968827, 69306171362, 69194752430, 69082713265, 68970055081,
  68856779073, 68742886419, 68628378249, 68513255649, 68397519740, 68281171678, 68164212490, 68046643159, 67928464757, 67809678311,
  67690284855, 67570285547, 67449681326, 67328473084, 67206661722, 67084248179, 66961233318, 66837617983, 66713402996, 66588589162,
  66463177265, 66337168100, 66210562443, 66083361018, 65955564531, 65827173698, 65698189215, 65568611821, 65438442172, 65307680808,
  65176328312, 65044385248, 64911852709, 64778730757, 64645019926, 64510720728, 64375833655, 64240359178, 64104297746, 63967649787,
  63830415707, 63692595856, 63554190598, 63415200274, 63275625203, 63135465682, 62994721986, 62853394329, 62711482941, 62568988028,
  62425909773, 62282248335, 62138003812, 61993176317, 61847765937, 61701772737, 61555196756, 61408038008, 61260296482, 61111972143,
  60963064888, 60813574630, 60663501256, 60512844626, 60361604573, 60209780903, 60057373910, 59904384290, 59750811668, 59596655727,
  59441916032, 59286592119, 59130683584, 58974189902, 58817110516, 58659445397, 58501193921, 58342355431, 58182929236, 58022914613,
  57862310804, 57701117015, 57539332518, 57376956448, 57213987901, 57050425938, 56886269685, 56721518124, 56556170195, 56390224909,
  56223681124, 56056537994, 55888794401, 55720449069, 55551500675, 55381947851, 55211789179, 55041023316, 54869648745, 54697663896,
  54525067148, 54351856825, 54178031326, 54003588860, 53828527578, 53652845568, 53476541058, 53299612115, 53122056432, 52943871955,
  52765056485, 52585607619, 52405523119, 52224800406, 52043437125, 51861430497, 51678777884, 51495476493, 51311523426, 51126915708,
  50941650238, 50755723784, 50569133021, 50381874504, 50193944664, 50005339814, 49816056098, 49626089658, 49435436333, 49244091800,
  49052051562, 48859310939, 48665865053, 48471708820, 48276836930, 48081243836, 47884923732, 47687870602, 47490078043, 47291539323,
  47092247356, 46892194664, 46691373336, 46489774986, 46287390696, 46084210977, 45880225622, 45675423651, 45469793191, 45263321318,
  45055993865, 44847795140, 44638707568, 44428711164, 44217781874, 44006464783, 43794758151, 43582721817, 43370383027, 43157647359,
  42944513011, 42730973894, 42517032434, 42302686771, 42087935024, 41872775294, 41657201272, 41441215410, 41224815748, 41008000303,
  40790767074, 40573109516, 40355020998, 40136508564, 39917579340, 39698212714, 39478401829, 39258163231, 39037490029, 38816384761,
  38594869118, 38372907324, 38150492235, 37927626343, 37704317075, 37480552226, 37256329366, 37031646027, 36806499731, 36580887958,
  36354813262, 36128273095, 35901259703, 35673770430, 35445807864, 35217369316, 34988462707, 34759074654, 34529186171, 34298805196,
  34067928846, 33836647813, 33604787794, 33372429073, 33139568634, 32906203421, 32672330337, 32437946240, 32203047945, 31967632223,
  31731689895, 31495223545, 31258229802, 31020705246, 30782646405, 30544049756, 30304905534, 30065216307, 29824978390, 29584188054,
  29342841487, 29100928362, 28858451235, 28615406138, 28371789010, 28127595739, 27882822145, 27637463981, 27391516926, 27144969660,
  26897824653, 26650077360, 26401723159, 26152757344, 25903175128, 25653059412, 25402478569, 25151251254, 24899387075, 24646865746,
  24393681761, 24139844901, 23885334072, 23630143474, 23374362217, 23117889102, 22860717941, 22602842451, 22344256187, 22084952586,
  21824924962, 21564183606, 21302704346, 21040480053, 20777503402, 20513784939, 20249298975, 19984037710, 19718011842, 19451194424,
  19183634639, 18915285616, 18646119090, 18376126043, 18105297186, 17833623011, 17561114615, 17287741073, 17013492091, 16738357115,
  16462325249, 16185407790, 15907570708, 15628802131, 15349089854, 15068455601, 14786870203, 14504268259, 14220690297, 13936109824,
  13650489703, 13363855771, 13076147843, 12787401319, 12497541778, 12206590392, 11914518342, 11621304773, 11326933744, 11031380947,
  10734620869, 10436634574, 10137398387, 9836887765, 9535078938, 9231939545, 8927465497, 8621601406, 8314315382, 8005573801,
  7695340857, 7383578278, 7070246199, 6755300972, 6438697069, 6120385038, 5800323307, 5478439873, 5154672778, 4828954816,
  4501212259, 4171364183, 3839321886, 3504986481, 3168252017, 2828986923, 2487049636, 2142277286, 1794479265, 1443431619,
  1088860540, 730430667, 367714372, 0]

private def c170_out : List Nat :=
[0, 305109668, 609620058, 913531149, 1216842921, 1519555354, 1821668428, 2123182122, 2424096417, 2724411292,
  3024126728, 3323242704, 3621759201, 3919676198, 4216993676, 4513711616, 4809829997, 5105348800, 5400268005, 5694587593,
  5988307544, 6281427838, 6573948456, 6865869379, 7157190588, 7447912063, 7738033785, 8027555734, 8316477892, 8604800239,
  8892522756, 9179645424, 9466168225, 9752091139, 10037414147, 10322137231, 10606260371, 10889783549, 11172706746, 11455029943,
  11736753122, 12017876264, 12298399351, 12578322363, 12857645283, 13136368092, 13414490771, 13692013303, 13968935668, 14245257849,
  14520979827, 14796101585, 15070623104, 15344544365, 15617865351, 15890586044, 16162706426, 16434226479, 16705146185, 16975465526,
  17245184484, 17514303042, 17782821182, 18050738887, 18318056138, 18584772919, 18850889211, 19116404998, 19381320262, 19645634985,
  19909349150, 20172462741, 20434975740, 20696888129, 20958199892, 21218911012, 21479021472, 21738531255, 21997440344, 22255748722,
  22513456373, 22770563280, 23027069426, 23282974795, 23538279370, 23792983135, 24047086074, 24300588170, 24553489408, 24805789771,
  25057489243, 25308587808, 25559085450, 25808982153, 26058277902, 26306972681, 26555066474, 26802559265, 27049451039, 27295741781,
  27541431476, 27786520108, 28031007662, 28274894123, 28518179476, 28760863706, 29002946798, 29244428737, 29485309509, 29725589099,
  29965267492, 30204344674, 30442820631, 30680695349, 30917968813, 31154641009, 31390711923, 31626181542, 31861049851, 32095316837,
  32328982486, 32562046785, 32794509720, 33026371278, 33257631445, 33488290208, 33718347554, 33947803471, 34176657945, 34404910963,
  34632562513, 34859612582, 35086061157, 35311908226, 35537153777, 35761797797, 35985840274, 36209281196, 36432120551, 36654358327,
  36875994512, 37097029094, 37317462062, 37537293404, 37756523108, 37975151163, 38193177558, 38410602282, 38627425323, 38843646670,
  39059266312, 39274284238, 39488700437, 39702514898, 39915727610, 40128338563, 40340347746, 40551755148, 40762560759, 40972764568,
  41182366565, 41391366739, 41599765080, 41807561578, 42014756222, 42221349002, 42427339908, 42632728929, 42837516055, 43041701276,
  43245284582, 43448265963, 43650645408, 43852422907, 44053598450, 44254172027, 44454143627, 44653513240, 44852280856, 45050446465,
  45248010056, 45444971619, 45641331144, 45837088620, 46032244037, 46226797384, 46420748651, 46614097828, 46806844904, 46998989869,
  47190532712, 47381473422, 47571811990, 47761548404, 47950682654, 48139214730, 48327144621, 48514472317, 48701197807, 48887321080,
  49072842126, 49257760934, 49442077494, 49625791796, 49808903829, 49991413583, 50173321047, 50354626211, 50535329064, 50715429597,
  50894927799, 51073823659, 51252117168, 51429808315, 51606897091, 51783383485, 51959267488, 52134549090, 52309228280, 52483305050,
  52656779389, 52829651288, 53001920738, 53173587729, 53344652252, 53515114298, 53684973857, 53854230921, 54022885481, 54190937528,
  54358387054, 54525234050, 54691478508, 54857120420, 55022159777, 55186596572, 55350430797, 55513662444, 55676291505, 55838317974,
  55999741843, 56160563105, 56320781753, 56480397781, 56639411182, 56797821949, 56955630077, 57112835559, 57269438390, 57425438564,
  57580836075, 57735630919, 57889823090, 58043412583, 58196399393, 58348783516, 58500564948, 58651743685, 58802319722, 58952293056,
  59101663684, 59250431602, 59398596807, 59546159296, 59693119067, 59839476117, 59985230443, 60130382044, 60274930917, 60418877061,
  60562220475, 60704961157, 60847099106, 60988634322, 61129566803, 61269896550, 61409623561, 61548747837, 61687269378, 61825188184,
  61962504256, 62099217594, 62235328199, 62370836072, 62505741214, 62640043626, 62773743310, 62906840267, 63039334500, 63171226010,
  63302514799, 63433200869, 63563284222, 63692764861, 63821642789, 63949918007, 64077590519, 64204660327, 64331127434, 64456991843,
  64582253557, 64706912579, 64830968912, 64954422559, 65077273523, 65199521806, 65321167412, 65442210344, 65562650605, 65682488197,
  65801723124, 65920355388, 66038384991, 66155811937, 66272636227, 66388857864, 66504476849, 66619493185, 66733906873, 66847717914,
  66960926309, 67073532060, 67185535166, 67296935628, 67407733446, 67517928619, 67627521146, 67736511026, 67844898257, 67952682836,
  68059864761, 68166444028, 68272420633, 68377794571, 68482565837, 68586734424, 68690300326, 68793263535, 68895624042, 68997381838,
  69098536913, 69199089257, 69299038858, 69398385705, 69497129786, 69595271089, 69692809601, 69789745309, 69886078200, 69981808261,
  70076935478, 70171459838, 70265381327, 70358699932, 70451415638, 70543528433, 70635038302, 70725945233, 70816249212, 70905950226,
  70995048263, 71083543309, 71171435353, 71258724383, 71345410387, 71431493354, 71516973274, 71601850135, 71686123929, 71769794645,
  71852862275, 71935326810, 72017188243, 72098446566, 72179101773, 72259153857, 72338602813, 72417448636, 72495691321, 72573330865,
  72650367266, 72726800521, 72802630628, 72877857587, 72952481397, 73026502059, 73099919575, 73172733946, 73244945175, 73316553266,
  73387558224, 73457960053, 73527758759, 73596954349, 73665546830, 73733536211, 73800922500, 73867705707, 73933885843, 73999462918,
  74064436945, 74128807937, 74192575907, 74255740869, 74318302838, 74380261830, 74441617862, 74502370950, 74562521113, 74622068369,
  74681012737, 74739354238, 74797092892, 74854228720, 74910761745, 74966691988, 75022019473, 75076744224, 75130866265, 75184385621,
  75237302318, 75289616382, 75341327839, 75392436717, 75442943043, 75492846845, 75542148152, 75590846993, 75638943398, 75686437396,
  75733329018, 75779618294, 75825305254, 75870389930, 75914872353, 75958752555, 76002030567, 76044706420, 76086780147, 76128251779,
  76169121348, 76209388886, 76249054425, 76288117996, 76326579630, 76364439359, 76401697214, 76438353226, 76474407425, 76509859841,
  76544710504, 76578959443, 76612606687, 76645652263, 76678096199, 76709938522, 76741179257, 76771818430, 76801856065, 76831292186,
  76860126815, 76888359973, 76915991681, 76943021957, 76969450820, 76995278285, 77020504368, 77045129083, 77069152441, 77092574453,
  77115395128, 77137614472, 77159232490, 77180249186, 77200664560, 77220478612, 77239691337, 77258302730, 77276312783, 77293721485,
  77310528822, 77326734777, 77342339332, 77357342464, 77371744147, 77385544353, 77398743049, 77411340199, 77423335764, 77434729699,
  77445521957, 77455712486, 77465301229, 77474288124, 77482673105, 77490456101, 77497637035, 77504215824, 77510192380, 77515566609,
  77520338409, 77524507671, 77528074280, 77531038113, 77533399038, 77535156914, 77536311591, 77536862927, 77536810791, 77536155062,
  77534895630, 77533032395, 77530565264, 77527494152, 77523818983, 77519539689, 77514656208, 77509168487, 77503076479, 77496380146,
  77489079455, 77481174381, 77472664905, 77463551016, 77453832707, 77443509979, 77432582839, 77421051300, 77408915379, 77396175101,
  77382830495, 77368881596, 77354328446, 77339171091, 77323409582, 77307043975, 77290074331, 77272500715, 77254323196, 77235541848,
  77216156749, 77196167980, 77175575626, 77154379776, 77132580523, 77110177963, 77087172196, 77063563323, 77039351451, 77014536689,
  76989119148, 76963098942, 76936476187, 76909251005, 76881423516, 76852993844, 76823962114, 76794328453, 76764092990, 76733255855,
  76701817181, 76669777101, 76637135749, 76603893260, 76570049771, 76535605420, 76500560344, 76464914682, 76428668572, 76391822154,
  76354375567, 76316328950, 76277682442, 76238436181, 76198590306, 76158144954, 76117100263, 76075456369, 76033213407, 75990371511,
  75946930814, 75902891447, 75858253541, 75813017223, 75767182620, 75720749856, 75673719054, 75626090337, 75577863831, 75529039659,
  75479617942, 75429598796, 75378982335, 75327768669, 75275957903, 75223550140, 75170545481, 75116944022, 75062745855, 75007951067,
  74952559740, 74896571951, 74839987772, 74782807269, 74725030503, 74666657530, 74607688398, 74548123152, 74487961828, 74427204457,
  74365851063, 74303901663, 74241356269, 74178214886, 74114477511, 74050144134, 73985214737, 73919689292, 73853567764, 73786850109,
  73719536273, 73651626195, 73583119802, 73514017013, 73444317736, 73374021869, 73303129299, 73231639903, 73159553548, 73086870087,
  73013589362, 72939711203, 72865235426, 72790161836, 72714490223, 72638220364, 72561352021, 72483884942, 72405818859, 72327153490,
  72247888536, 72168023681, 72087558593, 72006492920, 71924826294, 71842558327, 71759688611, 71676216719, 71592142202, 71507464590,
  71422183389, 71336298083, 71249808131, 71162712965, 71075011992, 70986704590, 70897790108, 70808267865, 70718137148, 70627397211,
  70536047272, 70444086512, 70351514073, 70258329055, 70164530513, 70070117457, 69975088845, 69879443583, 69783180516, 69686298428,
  69588796033, 69490671969, 69391924790, 69292552955, 69192554815, 69091928588, 68990675687, 68888797507, 68786295787, 68683172415,
  68579428714, 68475065987, 68370085495, 68264488505, 68158276266, 68051450008, 67944010944, 67835960241, 67727299074, 67618028600,
  67508149957, 67397664266, 67286572601, 67174875991, 67062575502, 66949672234, 66836167160, 66722061207, 66607355393, 66492050690,
  66376148080, 66259648666, 66142553334, 66024862923, 65906578281, 65787700296, 65668229779, 65548167520, 65427514292, 65306270848,
  65184437921, 65062016256, 64939006579, 64815409564, 64691225867, 64566456155, 64441101075, 64315161317, 64188637489, 64061530083,
  63933839634, 63805566658, 63676712201, 63547276278, 63417259376, 63286661961, 63155484478, 63023727352, 62891390987, 62758475766,
  62624982049, 62490910142, 62356260364, 62221033012, 62085228360, 61948846662, 61811888148, 61674352991, 61536241377, 61397553469,
  61258289407, 61118449309, 60978033230, 60837041241, 60695473388, 60553329694, 60410610158, 60267314753, 60123443427, 59978996105,
  59833972644, 59688372917, 59542196771, 59395444026, 59248114477, 59100207890, 58951724522, 58802665030, 58653028999, 58502816075,
  58352025786, 58200657630, 58048711166, 57896185831, 57743081032, 57589396702, 57435132181, 57280286776, 57124859761, 56968850376,
  56812257826, 56655081284, 56497319986, 56338973031, 56180039482, 56020518364, 55860408769, 55699709644, 55538419897, 55376538504,
  55214064289, 55050996373, 54887333605, 54723074675, 54558218229, 54392762865, 54226707133, 54060049658, 53892788890, 53724923229,
  53556451021, 53387370558, 53217680208, 53047378150, 52876462503, 52704931324, 52532782812, 52360015002, 52186625558, 52012612395,
  51837973285, 51662705794, 51486807656, 51310276262, 51133109228, 50955303746, 50776857148, 50597766614, 50418029217, 50237641954,
  50056601695, 49874905180, 49692549057, 49509529853, 49325843972, 49141487699, 48956457151, 48770748443, 48584357387, 48397279633,
  48209510659, 48021045757, 47831880024, 47642008350, 47451425398, 47260125595, 47068103110, 46875351902, 46681865542, 46487637273,
  46292659984, 46096926172, 45900427902, 45703156763, 45505103812, 45306259537, 45106613706, 44906155315, 44704872467, 44502752214,
  44299780367, 44095941208, 43891217141, 43685588157, 43479030179, 43272084400, 43064749080, 42857084058, 42649116579, 42440752223,
  42231989187, 42022821382, 41813251234, 41603276883, 41392896448, 41182108029, 40970905319, 40759290769, 40547262419, 40334818286,
  40121956369, 39908670123, 39694952917, 39480811795, 39266253883, 39051258569, 38835818995, 38619951709, 38403649818, 38186915862,
  37969771531, 37752181049, 37534137272, 37315642691, 37096704735, 36877311198, 36657459650, 36437147622, 36216372637, 35995132176,
  35773428792, 35551259937, 35328617857, 35105499896, 34881908642, 34657841406, 34433306109, 34208289368, 33982772196, 33756762533,
  33530257495, 33303347774, 33075859067, 32847871657, 32619382530, 32390388629, 32160886857, 31930874072, 31700347089, 31469302678,
  31237731662, 31005636624, 30773014193, 30539860948, 30306173419, 30071948082, 29837175172, 29601857257, 29365990652, 29129571628,
  28892596373, 28655054560, 28416948745, 28178274959, 27939029143, 27699207184, 27458804902, 27217818050, 26976242306, 26734066352,
  26491292656, 26247916675, 26003933785, 25759339281, 25514128377, 25268383973, 25022174442, 24775318439, 24527825571, 24279675554,
  24030862881, 23781397333, 23531257816, 23280438530, 23029028585, 22776926782, 22524126933, 22270622754, 22016407802, 21761475512,
  21505819200, 21249449155, 20992341207, 20734488226, 20475882887, 20216535736, 19956421083, 19695531129, 19433876573, 19171430467,
  18908241993, 18644264282, 18379469067, 18113847332, 17847389787, 17580086924, 17311949840, 17042947610, 16773069940, 16502306275,
  16230645721, 15958099574, 15684633804, 15410236539, 15134895574, 14858632633, 14581418547, 14303187915, 14023981265, 13743772103,
  13462523294, 13180260673, 12896924057, 12612548845, 12327060615, 12040480541, 11752779802, 11463937545, 11173937828, 10882756343,
  10590367577, 10296752594, 10001887719, 9705748409, 9408310894, 9109542813, 8809440077, 8507947298, 8205032586, 7900662317,
  7594800685, 7287409418, 6978448651, 6667874736, 6355642145, 6041701426, 5726011007, 5408498885, 5089103102, 4767756451,
  4444385206, 4118908441, 3791237455, 3461273362, 3128910210, 2794016427, 2456450452, 2116049414, 1772622705, 1425946371,
  1075746604, 721688043, 363343060, 0]

private def c171_out : List Nat :=
[0, 303844830, 607092996, 909744479, 1211799260, 1513257320, 1814118640, 2114383202, 2414050987, 2713121976,
  3011596151, 3309473493, 3606753984, 3903437605, 4199524338, 4495014164, 4789907065, 5084203022, 5377902018, 5671004034,
  5963509052, 6255417053, 6546728020, 6837441935, 7127558779, 7417078535, 7706001184, 7994326709, 8282055091, 8569186313,
  8855720357, 9141657206, 9426996841, 9711739245, 9995884400, 10279432289, 10562382894, 10844736197, 11126492181, 11407650828,
  11688212121, 11968176043, 12247542576, 12526311703, 12804483407, 13082057670, 13359034475, 13635413805, 13911195643, 14186379972,
  14460966775, 14734956034, 15008347733, 15281141855, 15553338383, 15824937300, 16095938589, 16366342233, 16636148216, 16905356521,
  17173967131, 17441980030, 17709395201, 17976212628, 18242432294, 18508054183, 18773078278, 19037504563, 19301333022, 19564563639,
  19827196397, 20089231280, 20350668272, 20611507358, 20871748521, 21131391745, 21390437014, 21648884313, 21906733625, 22163984935,
  22420638227, 22676693486, 22932150696, 23187009842, 23441270908, 23694933879, 23947998739, 24200465474, 24452334068, 24703604505,
  24954276771, 25204350851, 25453826730, 25702704393, 25950983825, 26198665012, 26445747938, 26692232590, 26938118952, 27183407010,
  27428096750, 27672188158, 27915681219, 28158575919, 28400872244, 28642570180, 28883669712, 29124170827, 29364073512, 29603377752,
  29842083534, 30080190844, 30317699669, 30554609995, 30790921809, 31026635098, 31261749849, 31496266048, 31730183683, 31963502740,
  32196223207, 32428345070, 32659868318, 32890792937, 33121118915, 33350846240, 33579974899, 33808504880, 34036436170, 34263768758,
  34490502631, 34716637778, 34942174186, 35167111844, 35391450740, 35615190862, 35838332199, 36060874739, 36282818471, 36504163383,
  36724909464, 36945056703, 37164605089, 37383554610, 37601905256, 37819657016, 38036809878, 38253363832, 38469318868, 38684674974,
  38899432140, 39113590355, 39327149609, 39540109891, 39752471191, 39964233498, 40175396802, 40385961092, 40595926359, 40805292592,
  41014059781, 41222227915, 41429796985, 41636766980, 41843137890, 42048909705, 42254082414, 42458656008, 42662630476, 42866005808,
  43068781994, 43270959024, 43472536887, 43673515574, 43873895074, 44073675376, 44272856470, 44471438346, 44669420994, 44866804403,
  45063588562, 45259773462, 45455359091, 45650345439, 45844732496, 46038520251, 46231708693, 46424297812, 46616287597, 46807678037,
  46998469122, 47188660841, 47378253183, 47567246137, 47755639693, 47943433840, 48130628567, 48317223864, 48503219719, 48688616122,
  48873413062, 49057610528, 49241208510, 49424206997, 49606605978, 49788405442, 49969605379, 50150205778, 50330206629, 50509607921,
  50688409643, 50866611785, 51044214337, 51221217288, 51397620628, 51573424347, 51748628434, 51923232879, 52097237673, 52270642805,
  52443448265, 52615654044, 52787260132, 52958266519, 53128673196, 53298480153, 53467687381, 53636294870, 53804302612, 53971710597,
  54138518817, 54304727263, 54470335926, 54635344798, 54799753870, 54963563134, 55126772582, 55289382206, 55451391998, 55612801951,
  55773612057, 55933822309, 56093432699, 56252443220, 56410853866, 56568664629, 56725875504, 56882486483, 57038497561, 57193908731,
  57348719988, 57502931326, 57656542739, 57809554222, 57961965770, 58113777378, 58264989041, 58415600755, 58565612515, 58715024317,
  58863836157, 59012048031, 59159659936, 59306671867, 59453083822, 59598895798, 59744107791, 59888719799, 60032731820, 60176143851,
  60318955890, 60461167935, 60602779984, 60743792035, 60884204087, 61024016139, 61163228190, 61301840239, 61439852285, 61577264327,
  61714076365, 61850288398, 61985900427, 62120912451, 62255324470, 62389136485, 62522348496, 62654960503, 62786972507, 62918384509,
  63049196510, 63179408510, 63309020511, 63438032513, 63566444517, 63694256525, 63821468538, 63948080557, 64074092584, 64199504619,
  64324316664, 64448528720, 64572140789, 64695152872, 64817564970, 64939377084, 65060589215, 65181201364, 65301213532, 65420625720,
  65539437929, 65657650159, 65775262410, 65892274683, 66008686977, 66124499292, 66239711628, 66354323984, 66468336358, 66581748750,
  66694561157, 66806773578, 66918386010, 67029398450, 67139810895, 67249623341, 67358835784, 67467448218, 67575460639, 67682873040,
  67789685415, 67895897756, 68001510055, 68106522304, 68210934492, 68314746609, 68417958644, 68520570585, 68622582420, 68723994135,
  68824805717, 68925017153, 69024628428, 69123639527, 69222050435, 69319861138, 69417071620, 69513681865, 69609691858, 69705101584,
  69799911026, 69894120169, 69987728998, 70080737496, 70173145648, 70264953439, 70356160854, 70446767878, 70536774496, 70626180694,
  70714986457, 70803191772, 70890796625, 70977801004, 71064204895, 71150008287, 71235211167, 71319813525, 71403815349, 71487216630,
  71570017357, 71652217522, 71733817115, 71814816129, 71895214556, 71975012390, 72054209624, 72132806253, 72210802271, 72288197675,
  72364992461, 72441186626, 72516780168, 72591773086, 72666165379, 72739957047, 72813148090, 72885738510, 72957728310, 73029117492,
  73099906060, 73170094018, 73239681371, 73308668126, 73377054289, 73444839867, 73512024868, 73578609302, 73644593177, 73709976505,
  73774759296, 73838941562, 73902523315, 73965504569, 74027885337, 74089665634, 74150845476, 74211424878, 74271403856, 74330782428,
  74389560612, 74447738426, 74505315890, 74562293023, 74618669845, 74674446377, 74729622640, 74784198656, 74838174448, 74891550039,
  74944325452, 74996500711, 75048075841, 75099050867, 75149425814, 75199200707, 75248375573, 75296950438, 75344925329, 75392300272,
  75439075295, 75485250426, 75530825692, 75575801120, 75620176739, 75663952576, 75707128660, 75749705018, 75791681678, 75833058668,
  75873836016, 75914013749, 75953591894, 75992570479, 76030949530, 76068729074, 76105909137, 76142489745, 76178470923, 76213852696,
  76248635087, 76282818121, 76316401820, 76349386206, 76381771300, 76413557123, 76444743694, 76475331032, 76505319154, 76534708076,
  76563497814, 76591688382, 76619279792, 76646272056, 76672665183, 76698459182, 76723654059, 76748249819, 76772246465, 76795643999,
  76818442420, 76840641726, 76862241911, 76883242969, 76903644890, 76923447663, 76942651273, 76961255703, 76979260933, 76996666941,
  77013473701, 77029681184, 77045289358, 77060298187, 77074707632, 77088517651, 77101728196, 77114339217, 77126350659, 77137762462,
  77148574562, 77158786891, 77168399374, 77177411932, 77185824479, 77193636925, 77200849174, 77207461121, 77213472656, 77218883662,
  77223694014, 77227903578, 77231512212, 77234519764, 77236926091, 77238731060, 77239934546, 77240536435, 77240536624, 77239935019,
  77238731534, 77236926090, 77234518616, 77231509049, 77227897334, 77223683421, 77218867270, 77213448846, 77207428121, 77200805074,
  77193579691, 77185751964, 77177321891, 77168289475, 77158654727, 77148417663, 77137578303, 77126136675, 77114092810, 77101446746,
  77088198527, 77074348201, 77059895821, 77044841445, 77029185135, 77012926958, 76996066985, 76978605291, 76960541954, 76941877056,
  76922610684, 76902742928, 76882273880, 76861203638, 76839532300, 76817259970, 76794386753, 76770912759, 76746838098, 76722162884,
  76696887233, 76671011266, 76644535104, 76617458868, 76589782684, 76561506677, 76532630976, 76503155710, 76473081009, 76442407006,
  76411133834, 76379261627, 76346790520, 76313720649, 76280052150, 76245785160, 76210919816, 76175456255, 76139394615, 76102735033,
  76065477646, 76027622590, 75989170002, 75950120017, 75910472770, 75870228395, 75829387025, 75787948792, 75745913827, 75703282258,
  75660054213, 75616229818, 75571809196, 75526792470, 75481179759, 75434971184, 75388166869, 75340766934, 75292771496, 75244180670,
  75194994566, 75145213292, 75094836951, 75043865642, 74992299463, 74940138509, 74887382868, 74834032624, 74780087857, 74725548642,
  74670415047, 74614687136, 74558364968, 74501448595, 74443938064, 74385833415, 74327134684, 74267841898, 74207955079, 74147474242,
  74086399396, 74024730544, 73962467682, 73899610796, 73836159866, 73772114862, 73707475747, 73642242475, 73576414991, 73509993230,
  73442977119, 73375366574, 73307161503, 73238361801, 73168967354, 73098978038, 73028393718, 72957214246, 72885439462, 72813069196,
  72740103263, 72666541467, 72592383596, 72517629428, 72442278724, 72366331232, 72289786684, 72212644798, 72134905274, 72056567797,
  71977632034, 71898097636, 71817964234, 71737231441, 71655898850, 71573966035, 71491432549, 71408297923, 71324561666, 71240223264,
  71155282177, 71069737840, 70983589663, 70896837027, 70809479284, 70721515757, 70632945737, 70543768482, 70453983214, 70363589120,
  70272585347, 70180971000, 70088745142, 69995906788, 69902454904, 69808388402, 69713706138, 69618406903, 69522489421, 69425952342,
  69328794230, 69231013557, 69132608686, 69033577851, 68933922455, 68833643882, 68732743498, 68631223012, 68529084281, 68426328600,
  68322957245, 68218971450, 68114372455, 68009161482, 67903339736, 67796908402, 67689868622, 67582221546, 67473968306, 67365110014,
  67255647766, 67145582613, 67034915560, 66923647648, 66811779953, 66699313425, 66586248968, 66472587577, 66358330201, 66243477800,
  66128031452, 66011992023, 65895360329, 65778137198, 65660323496, 65541920012, 65422927517, 65303346763, 65183178482, 65062423388,
  64941082205, 64819155639, 64696644346, 64573548962, 64449870135, 64325608494, 64200764710, 64075339371, 63949332952, 63822745971,
  63695578927, 63567832844, 63439507724, 63310604036, 63181122229, 63051062732, 62920425954, 62789212282, 62657422083, 62525055702,
  62392113429, 62258595568, 62124502400, 61989834186, 61854591164, 61718773550, 61582381503, 61445415194, 61307874773, 61169760367,
  61031072080, 60891809955, 60751974049, 60611564396, 60470581006, 60329023865, 60186892935, 60044188152, 59900909429, 59757056612,
  59612629562, 59467628116, 59322052083, 59175901247, 59029175365, 58881874680, 58733999833, 58585550401, 58436526020, 58286926209,
  58136750458, 57985998318, 57834669217, 57682762555, 57530278255, 57377215648, 57223574035, 57069352683, 56914550825, 56759167661,
  56603202357, 56446654143, 56289522113, 56131805324, 55973502796, 55814613616, 55655136726, 55495071030, 55334415499, 55173168954,
  55011330510, 54848899013, 54685873150, 54522251563, 54358032849, 54193215556, 54027798306, 53861779548, 53695157680, 53527931048,
  53360097944, 53191656735, 53022605600, 52852942658, 52682665968, 52511773728, 52340263975, 52168134376, 51995382848, 51822007165,
  51648004897, 51473373780, 51298111211, 51122214809, 50945681771, 50768509435, 50590694987, 50412235506, 50233127995, 50053369333,
  49872956268, 49691885456, 49510153434, 49327756616, 49144691297, 48960953606, 48776539670, 48591445315, 48405666204, 48219197830,
  48032035502, 47844174334, 47655609233, 47466334883, 47276345731, 47085635968, 46894199577, 46702030153, 46509120968, 46315464939,
  46121054594, 45925882031, 45729938875, 45533216224, 45335704606, 45137393835, 44938272959, 44738330135, 44537552477, 44335925863,
  44133434652, 43930061335, 43725786003, 43520584703, 43314997333, 43109022162, 42902657450, 42695963036, 42488966166, 42281572419,
  42073779992, 41865582796, 41656983256, 41447979513, 41238569687, 41028751877, 40818519776, 40607875835, 40396818093, 40185344569,
  39973453261, 39761137623, 39548391026, 39335220512, 39121633208, 38907608503, 38693139538, 38478242860, 38262911578, 38047148231,
  37830974508, 37614354634, 37397281465, 37179757493, 36961790145, 36743367216, 36524486276, 36305144857, 36085340481, 35865070628,
  35644337853, 35423139606, 35201468134, 34979320781, 34756700135, 34533603508, 34310038819, 34085992687, 33861446124, 33636407070,
  33410872640, 33184933528, 32958415430, 32731398629, 32503880110, 32275856818, 32047325654, 31818283477, 31588727102, 31358653300,
  31128052892, 30896928463, 30665276641, 30433094005, 30200377085, 29967122357, 29733320055, 29498972749, 29264076753, 29028628338,
  28792623691, 28556052487, 28318917281, 28081214104, 27842938896, 27604087545, 27364655872, 27124639628, 26884034493, 26642829148,
  26401026061, 26158620689, 25915608408, 25671984513, 25427744217, 25182970421, 24937731498, 24691846104, 24445323845, 24198144436,
  23950302371, 23701807432, 23452638523, 23202789845, 22952350508, 22701219313, 22449390072, 22196856502, 21943612158, 21689650477,
  21434964774, 21179565338, 20923427999, 20666545626, 20408910895, 20150534352, 19891390308, 19631470963, 19370787016, 19109311519,
  18847093654, 18584086552, 18320261946, 18055610819, 17790123883, 17523791628, 17256625152, 16988593531, 16719686470, 16449893414,
  16179203469, 15907627931, 15635132770, 15361706114, 15087335757, 14812043424, 14535799946, 14258539922, 13980303880, 13701065327,
  13420787126, 13139495114, 12857129107, 12573724504, 12289206883, 12003597418, 11716867288, 11428995640, 11139966531, 10849755654,
  10558337496, 10265693121, 9971798854, 9676630153, 9380163246, 9082365773, 8783233645, 8482711475, 8180767372, 7877367712,
  7572476689, 7266056031, 6958065872, 6648462565, 6337200582, 6024230472, 5709510662, 5392969148, 5074543974, 4754167932,
  4431767296, 4107261140, 3780560763, 3451567278, 3120174735, 2786251561, 2449656194, 2110225765, 1767769664, 1422063939,
  1072834780, 719746827, 362372452, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1013 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 883 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118933098 119855060 1000000 tailC_130_1024 883 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 835438369796 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    835438369796 * 921962 ^ 300 ≤ 22 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 22 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1013, (runPrimalTours 1013 130 1024 300 (gsInitList180 1013)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1013) (b := 130) (epsP := 1024) (s_sub_b := 883) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118933098) (bp := 119855060) (p := 921962) (q := 1000000)
    (D := 1000000000) (A := 835438369796) (B := 22) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1013 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 843) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1013 170 44000 10 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 843) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1013 170 44000 24 u130 = c170_out := by
  have ha0 : runPrimalTours 1013 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1013 170 44000 24 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1013 170 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 1013 170 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 1013 170 44000 10) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1013 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 842) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1013 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1013 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 302076033 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1013 W14_D_FIN W14_EPS_172 (runCone 1013 w14OuterCone c171_out) = 302076033 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 302076033 D24 (81239139 * 81239139) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1013 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1013 1013 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1013 1013 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1013, (gsSchedUQ24_180 1013 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1013 w14OuterStages = (runPrimalTours 1013 171 W14_EPS_172 3 (runPrimalTours 1013 170 W14_EPS_172 24 (runPrimalTours 1013 130 W14_EPS_PRE 300 (gsInitList180 1013)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1013 w14OuterStages = (runPrimalTours 1013 171 44000 3 (runPrimalTours 1013 170 44000 24 (runPrimalTours 1013 130 1024 300 (gsInitList180 1013)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1013, (runPrimalTours 1013 170 44000 24 (runPrimalTours 1013 130 1024 300 (gsInitList180 1013))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1013 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1013) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1013) (le_refl 1013)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1013) (le_refl 1013)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 302076033 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1013 W14_D_FIN W14_EPS_172
            (runCone 1013 w14OuterCone (gsSchedUQ24_180 1013 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1013 W14_D_FIN W14_EPS_172 (runCone 1013 w14OuterCone c171_out) := hmono_n
      _ = 302076033 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((302076033 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((81239139 * 81239139 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
