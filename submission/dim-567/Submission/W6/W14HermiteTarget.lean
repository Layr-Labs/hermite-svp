import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 567` Hermite Multiplier (`gamma = 1538839 / 10000 = 153.883900`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x5 -> 170x3 -> 171x1 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `168986763` (`gamma_exact = 153.883834 <= 153.883900`).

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
def W14_GAMMA_NUM : Nat := 1538839
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 5 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 22 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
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
[0, 1429652608, 2854253440, 4273802496, 5688299776, 7097745280, 8502139008, 9901480960, 11295771136, 12685009536,
  14069196160, 15448331008, 16822414080, 18191445376, 19555424896, 20914352640, 22268228608, 23617052800, 24960825216, 26299545856,
  27633214720, 28961831808, 30285397120, 31603910656, 32917372416, 34225782400, 35529140608, 36827447040, 38120701696, 39408904576,
  40692055680, 41970155008, 43243202560, 44511198336, 45774142336, 47032034560, 48284875008, 49532663680, 50775400576, 52013085696,
  53245719040, 54473300608, 55695830400, 56913308416, 58125734656, 59333109120, 60535431808, 61732702720, 62924921856, 64112089216,
  65294204800, 66471268608, 67643280640, 68810240896, 69972149376, 71129006080, 72280811008, 73427564160, 74569265536, 75705915136,
  76837512960, 77964059008, 79085553280, 80201995776, 81313386496, 82419725440, 83521012608, 84617248000, 85708431616, 86794563456,
  87875643520, 88951671808, 90022648320, 91088573056, 92149446016, 93205267200, 94256036608, 95301754240, 96342420096, 97378034176,
  98408596480, 99434107008, 100454565760, 101469972736, 102480327936, 103485631360, 104485883008, 105481082880, 106471230976, 107456327296,
  108436371840, 109411364608, 110381305600, 111346194816, 112306032256, 113260817920, 114210551808, 115155233920, 116094864256, 117029442816,
  117958969600, 118883444608, 119802867840, 120717239296, 121626558976, 122530826880, 123430043008, 124324207360, 125213319936, 126097380736,
  126976389760, 127850347008, 128719252480, 129583106176, 130441908096, 131295658240, 132144356608, 132988003200, 133826598016, 134660141056,
  135488632320, 136312071808, 137130459520, 137943795456, 138752079616, 139555312000, 140353492608, 141146621440, 141934698496, 142717723776,
  143495697280, 144268619008, 145036488960, 145799307136, 146557073536, 147309788160, 148057451008, 148800062080, 149537621376, 150270128896,
  150997584640, 151719988608, 152437340800, 153149641216, 153856889856, 154559086720, 155256231808, 155948325120, 156635366656, 157317356416,
  157994294400, 158666180608, 159333015040, 159994797696, 160651528576, 161303207680, 161949835008, 162591410560, 163227934336, 163859406336,
  164485826560, 165107195008, 165723511680, 166334776576, 166940989696, 167542151040, 168138260608, 168729318400, 169315324416, 169896278656,
  170472181120, 171043031808, 171608830720, 172169577856, 172725273216, 173275916800, 173821508608, 174362048640, 174897536896, 175427973376,
  175953358080, 176473691008, 176988972160, 177499201536, 178004379136, 178504504960, 178999579008, 179489601280, 179974571776, 180454490496,
  180929357440, 181399172608, 181863936000, 182323647616, 182778307456, 183227915520, 183672471808, 184111976320, 184546429056, 184975830016,
  185400179200, 185819476608, 186233722240, 186642916096, 187047058176, 187446148480, 187840187008, 188229173760, 188613108736, 188991991936,
  189365823360, 189734603008, 190098330880, 190457006976, 190810631296, 191159203840, 191502724608, 191841193600, 192174610816, 192502976256,
  192826289920, 193144551808, 193457761920, 193765920256, 194069026816, 194367081600, 194660084608, 194948035840, 195230935296, 195508782976,
  195781578880, 196049323008, 196312015360, 196569655936, 196822244736, 197069781760, 197312267008, 197549700480, 197782082176, 198009412096,
  198231690240, 198448916608, 198661091200, 198868214016, 199070285056, 199267304320, 199459271808, 199646187520, 199828051456, 200004863616,
  200176624000, 200343332608, 200504989440, 200661594496, 200813147776, 200959649280, 201101099008, 201237496960, 201368843136, 201495137536,
  201616380160, 201732571008, 201843710080, 201949797376, 202050832896, 202146816640, 202237748608, 202323628800, 202404457216, 202480233856,
  202550958720, 202616631808, 202677253120, 202732822656, 202783340416, 202828806400, 202869220608, 202904583040, 202934893696, 202960152576,
  202980359680, 202995515008, 203005618560, 203010670336, 203010670336, 203005618560, 202995515008, 202980359680, 202960152576, 202934893696,
  202904583040, 202869220608, 202828806400, 202783340416, 202732822656, 202677253120, 202616631808, 202550958720, 202480233856, 202404457216,
  202323628800, 202237748608, 202146816640, 202050832896, 201949797376, 201843710080, 201732571008, 201616380160, 201495137536, 201368843136,
  201237496960, 201101099008, 200959649280, 200813147776, 200661594496, 200504989440, 200343332608, 200176624000, 200004863616, 199828051456,
  199646187520, 199459271808, 199267304320, 199070285056, 198868214016, 198661091200, 198448916608, 198231690240, 198009412096, 197782082176,
  197549700480, 197312267008, 197069781760, 196822244736, 196569655936, 196312015360, 196049323008, 195781578880, 195508782976, 195230935296,
  194948035840, 194660084608, 194367081600, 194069026816, 193765920256, 193457761920, 193144551808, 192826289920, 192502976256, 192174610816,
  191841193600, 191502724608, 191159203840, 190810631296, 190457006976, 190098330880, 189734603008, 189365823360, 188991991936, 188613108736,
  188229173760, 187840187008, 187446148480, 187047058176, 186642916096, 186233722240, 185819476608, 185400179200, 184975830016, 184546429056,
  184111976320, 183672471808, 183227915520, 182778307456, 182323647616, 181863936000, 181399172608, 180929357440, 180454490496, 179974571776,
  179489601280, 178999579008, 178504504960, 178004379136, 177499201536, 176988972160, 176473691008, 175953358080, 175427973376, 174897536896,
  174362048640, 173821508608, 173275916800, 172725273216, 172169577856, 171608830720, 171043031808, 170472181120, 169896278656, 169315324416,
  168729318400, 168138260608, 167542151040, 166940989696, 166334776576, 165723511680, 165107195008, 164485826560, 163859406336, 163227934336,
  162591410560, 161949835008, 161303207680, 160651528576, 159994797696, 159333015040, 158666180608, 157994294400, 157317356416, 156635366656,
  155948325120, 155256231808, 154559086720, 153856889856, 153149641216, 152437340800, 151719988608, 150997584640, 150270128896, 149537621376,
  148800062080, 148057451008, 147309788160, 146557073536, 145799307136, 145036488960, 144268619008, 143495697280, 142717723776, 141934698496,
  141146621440, 140353492608, 139555312000, 138752079616, 137943795456, 137130459520, 136312071808, 135488632320, 134660141056, 133826598016,
  132988003200, 132144356608, 131295658240, 130441908096, 129583106176, 128719252480, 127850347008, 126976389760, 126097380736, 125213319936,
  124324207360, 123430043008, 122530826880, 121626558976, 120717239296, 119802867840, 118883444608, 117958969600, 117029442816, 116094864256,
  115155233920, 114210551808, 113260817920, 112306032256, 111346194816, 110381305600, 109411364608, 108436371840, 107456327296, 106471230976,
  105481082880, 104485883008, 103485631360, 102480327936, 101469972736, 100454565760, 99434107008, 98408596480, 97378034176, 96342420096,
  95301754240, 94256036608, 93205267200, 92149446016, 91088573056, 90022648320, 88951671808, 87875643520, 86794563456, 85708431616,
  84617248000, 83521012608, 82419725440, 81313386496, 80201995776, 79085553280, 77964059008, 76837512960, 75705915136, 74569265536,
  73427564160, 72280811008, 71129006080, 69972149376, 68810240896, 67643280640, 66471268608, 65294204800, 64112089216, 62924921856,
  61732702720, 60535431808, 59333109120, 58125734656, 56913308416, 55695830400, 54473300608, 53245719040, 52013085696, 50775400576,
  49532663680, 48284875008, 47032034560, 45774142336, 44511198336, 43243202560, 41970155008, 40692055680, 39408904576, 38120701696,
  36827447040, 35529140608, 34225782400, 32917372416, 31603910656, 30285397120, 28961831808, 27633214720, 26299545856, 24960825216,
  23617052800, 22268228608, 20914352640, 19555424896, 18191445376, 16822414080, 15448331008, 14069196160, 12685009536, 11295771136,
  9901480960, 8502139008, 7097745280, 5688299776, 4273802496, 2854253440, 1429652608, 0]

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

private def tailC_172_44000 : List Nat :=
[50593546, 50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153,
  49829983, 49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762,
  48839834, 48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395,
  47816652, 47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293,
  46685646, 46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998,
  45489553, 45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065,
  44213610, 44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831,
  42826092, 42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628,
  41320552, 41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920,
  39877523, 39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218,
  38023290, 37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114,
  35918725, 35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451,
  33420760, 33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316,
  30479114, 30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246,
  26908643, 26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458,
  22285115, 21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020,
  15571384, 14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640,
  2499038]

private def sStar130 : List Nat :=
[0, 204624364, 408529195, 611714497, 814180276, 1015926538, 1216953289, 1417260535, 1616848283, 1815716539,
  2013865311, 2211294605, 2408004429, 2603994790, 2799265696, 2993817154, 3187649172, 3380761758, 3573154921, 3764828668,
  3955783007, 4146017947, 4335533495, 4524329660, 4712406449, 4899763870, 5086401931, 5272320640, 5457520004, 5642000030,
  5825760725, 6008802096, 6191124149, 6372726889, 6553610322, 6733774453, 6913219287, 7091944827, 7269951076, 7447238037,
  7623805711, 7799654099, 7974783201, 8149193017, 8322883544, 8495854778, 8668106716, 8839639351, 9010452677, 9180546685,
  9349921364, 9518576703, 9686512688, 9853729304, 10020226534, 10186004361, 10351062766, 10515401730, 10679021232, 10841921252,
  11004101768, 11165562758, 11326304200, 11486326072, 11645628351, 11804211015, 11962074041, 12119217408, 12275641093, 12431345075,
  12586329332, 12740593844, 12894138592, 13046963555, 13199068715, 13350454055, 13501119557, 13651065205, 13800290985, 13948796882,
  14096582883, 14243648977, 14389995153, 14535621401, 14680527713, 14824714082, 14968180502, 15110926969, 15252953480, 15394260033,
  15534846627, 15674713264, 15813859947, 15952286679, 16089993466, 16226980315, 16363247235, 16498794236, 16633621330, 16767728530,
  16901115850, 17033783307, 17165730918, 17296958703, 17427466682, 17557254877, 17686323311, 17814672008, 17942300995, 18069210298,
  18195399946, 18320869968, 18445620395, 18569651258, 18692962590, 18815554425, 18937426797, 19058579741, 19179013294, 19298727492,
  19417722373, 19535997975, 19653554336, 19770391495, 19886509492, 20001908367, 20116588159, 20230548908, 20343790654, 20456313437,
  20568117297, 20679202273, 20789568404, 20899215728, 21008144283, 21116354106, 21223845233, 21330617700, 21436671541, 21542006788,
  21646623473, 21750521627, 21853701277, 21956162450, 22057905170, 22158929460, 22259235341, 22358822829, 22457691940, 22555842686,
  22653275076, 22749989117, 22845984810, 22941262155, 23035821147, 23129661777, 23222784031, 23315187892, 23406873337, 23497840339,
  23588088864, 23677618873, 23766430322, 23854523160, 23941897328, 24028552762, 24114489390, 24199707132, 24284205900, 24367985596,
  24451046115, 24533387340, 24615009145, 24695911393, 24776093935, 24855556609, 24934299241, 25012321642, 25089623609, 25166204920,
  25242065338, 25317204642, 25391622631, 25465319119, 25538293939, 25610546938, 25682077979, 25752886946, 25822973734, 25892338252,
  25960980424, 26028900187, 26096097494, 26162572309, 26228324610, 26293354386, 26357661640, 26421246386, 26484108648, 26546248463,
  26607665877, 26668360947, 26728333740, 26787584331, 26846112805, 26903919256, 26961003786, 27017366505, 27073007531, 27127926988,
  27182125008, 27235601729, 27288357296, 27340391859, 27391705575, 27442298604, 27492171112, 27541323269, 27589755249, 27637467231,
  27684459395, 27730731932, 27776285043, 27821118932, 27865233804, 27908629864, 27951307318, 27993266372, 28034507232, 28075030104,
  28114835197, 28153922719, 28192292875, 28229945870, 28266881904, 28303101175, 28338603877, 28373390202, 28407460338, 28440814467,
  28473452767, 28505375412, 28536582570, 28567074403, 28596851067, 28625912712, 28654259484, 28681891522, 28708808958, 28735011913,
  28760500502, 28785274828, 28809334986, 28832681062, 28855313130, 28877231253, 28898435482, 28918925857, 28938702406, 28957765143,
  28976114069, 28993749172, 29010670426, 29026877789, 29042371202, 29057150592, 29071215867, 29084566918, 29097203618, 29109125821,
  29120333362, 29130826054, 29140603690, 29149666041, 29158012855, 29165643857, 29172558747, 29178757200, 29184238863, 29189003356,
  29193050272, 29196379172, 29198989588, 29200881021, 29202052936, 29202504764, 29202235899, 29201245696, 29199533471, 29197098497,
  29193940002, 29190057170, 29185449135, 29180114980, 29174053734, 29167264369, 29159745795, 29151496859, 29142516338, 29132802937,
  29122355281, 29111171910, 29099251274, 29086591721, 29073191490, 29059048700, 29044161333, 29028527221, 29012144019, 28995009172,
  28977124804, 28958493082, 28939116054, 28918995606, 28898133672, 28876532147, 28854193610, 28831119279, 28807310981, 28782770505,
  28757499603, 28731499990, 28704773343, 28677321303, 28649145472, 28620247369, 28590628523, 28560290424, 28529234524, 28497462238,
  28464974943, 28431773930, 28397860499, 28363235914, 28327901398, 28291858137, 28255107228, 28217649779, 28179486859, 28140619498,
  28101048687, 28060775375, 28019800474, 27978124854, 27935749291, 27892674575, 27848901455, 27804430638, 27759262790, 27713398535,
  27666839129, 27619586346, 27571640551, 27523002179, 27473671506, 27423648765, 27372934261, 27321528135, 27269430482, 27216642082,
  27163162931, 27108992977, 27054132121, 26998580213, 26942337056, 26885402403, 26827776087, 26769457756, 26710447008, 26650743386,
  26590346519, 26529255840, 26467470727, 26404990645, 26341814857, 26277943009, 26213374389, 26148108075, 26082143080, 26015478355,
  25948112786, 25880045353, 25811274805, 25741799823, 25671619016, 25600730920, 25529134170, 25456827150, 25383808164, 25310075437,
  25235627373, 25160462166, 25084577519, 25007971466, 24930641851, 24852586251, 24773802460, 24694287825, 24614039987, 24533056033,
  24451333235, 24368868664, 24285659255, 24201701842, 24116993099, 24031529527, 23945307511, 23858323281, 23770572907, 23682052307,
  23592757183, 23502683238, 23411825782, 23320179917, 23227740524, 23134502249, 23040459485, 22945606363, 22849936723, 22753444103,
  22656121712, 22557962492, 22458958887, 22359102923, 22258386171, 22156799703, 22054334038, 21950979089, 21846724086, 21741557532,
  21635467009, 21528439111, 21420459287, 21311511640, 21201578684, 21090640978, 20978676678, 20865660873, 20751563867, 20636991212,
  20521950832, 20406429346, 20290407771, 20173894048, 20056885297, 19939472212, 19821480494, 19702990428, 19583999003, 19464503165,
  19344499820, 19223985829, 19102958011, 18981413139, 18859342038, 18736747296, 18613625545, 18489973367, 18365787296, 18241063811,
  18115793150, 17989977886, 17863614338, 17736698780, 17609227404, 17481189888, 17352588791, 17223420149, 17093679906, 16963363954,
  16832468118, 16700988154, 16568919747, 16436251582, 16302986132, 16169118859, 16034645145, 15899560289, 15763859509, 15627625713,
  15490927278, 15353582865, 15215602087, 15076964665, 14937665099, 14797713176, 14657087808, 14515783201, 14373888472, 14231302429,
  14088018891, 13944031582, 13799334065, 13653919784, 13507782061, 13360931194, 13213343021, 13065010420, 12915926074, 12766100539,
  12615508135, 12464141071, 12312010056, 12159088152, 12005424552, 11850972397, 11695703431, 11539608649, 11382678774, 11224904309,
  11066296364, 10906824027, 10746477018, 10585244795, 10423116479, 10260103380, 10096171485, 9931308938, 9765503550, 9598777063,
  9431100326, 9262407957, 9092740505, 8922071496, 8750363816, 8577643325, 8403849861, 8229018850, 8053075895, 7876042198,
  7697888967, 7518595379, 7338145525, 7156515131, 6973678719, 6789617393, 6604307518, 6417724594, 6229844897, 6040636117,
  5850094216, 5658163864, 5464813232, 5270008762, 5073714720, 4875892911, 4676503555, 4475503098, 4272846114, 4068483264,
  3862373101, 3654443763, 3444633450, 3232875134, 3019095294, 2803213240, 2585140546, 2364778651, 2142021995, 1916739483,
  1688790151, 1458011895, 1224215131, 987177337, 746626853, 502231900, 253572013, 0]

private def eVec130 : List Nat :=
[0, 7884191, 15746665, 23587227, 31405684, 39201843, 46975514, 54726507, 62454634, 70159709,
  77841544, 85499956, 93134762, 100745779, 108332827, 115895726, 123434298, 130948366, 138437754, 145902288,
  153341796, 160756104, 168145042, 175508442, 182846135, 190157954, 197443734, 204703311, 211936521, 219143203,
  226323196, 233476343, 240602483, 247701462, 254773124, 261817314, 268833881, 275822672, 282783538, 289716329,
  296620898, 303497099, 310344786, 317163816, 323954046, 330715335, 337447543, 344150532, 350824163, 357468301,
  364082810, 370667558, 377222411, 383747239, 390241912, 396706302, 403140280, 409543722, 415916502, 422258498,
  428569588, 434849651, 441098567, 447316220, 453502491, 459657267, 465780433, 471871877, 477931487, 483959155,
  489954770, 495918228, 501849421, 507748245, 513614599, 519448379, 525249486, 531017821, 536753287, 542455788,
  548125229, 553761517, 559364559, 564934266, 570470549, 575973319, 581442490, 586877978, 592279698, 597647569,
  602981509, 608281439, 613547282, 618778959, 623976397, 629139520, 634268256, 639362534, 644422284, 649447438,
  654437928, 659393687, 664314653, 669200760, 674051949, 678868157, 683649326, 688395398, 693106316, 697782025,
  702422471, 707027601, 711597365, 716131711, 720630592, 725093959, 729521767, 733913971, 738270527, 742591392,
  746876526, 751125889, 755339441, 759517147, 763658969, 767764872, 771834824, 775868792, 779866744, 783828650,
  787754482, 791644213, 795497814, 799315263, 803096533, 806841603, 810550451, 814223057, 817859400, 821459463,
  825023228, 828550681, 832041805, 835496587, 838915014, 842297076, 845642761, 848952061, 852224967, 855461472,
  858661570, 861825256, 864952526, 868043377, 871097808, 874115817, 877097405, 880042574, 882951325, 885823662,
  888659588, 891459111, 894222235, 896948967, 899639317, 902293294, 904910907, 907492168, 910037088, 912545682,
  915017962, 917453944, 919853643, 922217077, 924544262, 926835217, 929089962, 931308516, 933490902, 935637141,
  937747255, 939821270, 941859212, 943861108, 945826990, 947756888, 949650835, 951508867, 953331019, 955117330,
  956867839, 958582587, 960261617, 961904971, 963512697, 965084840, 966621449, 968122574, 969588264, 971018573,
  972413554, 973773261, 975097751, 976387081, 977641309, 978860495, 980044700, 981193985, 982308414, 983388051,
  984432960, 985443209, 986418865, 987359995, 988266670, 989138959, 989976933, 990780666, 991550229, 992285697,
  992987146, 993654650, 994288286, 994888131, 995454265, 995986766, 996485713, 996951187, 997383271, 997782045,
  998147592, 998479996, 998779341, 999045713, 999279195, 999479875, 999647839, 999783175, 999885970, 999956313,
  999994293, 1000000000, 999973523, 999914954, 999824384, 999701903, 999547605, 999361583, 999143928, 998894735,
  998614098, 998302111, 997958868, 997584466, 997178999, 996742564, 996275257, 995777174, 995248413, 994689071,
  994099245, 993479034, 992828535, 992147848, 991437071, 990696303, 989925644, 989125193, 988295049, 987435314,
  986546087, 985627468, 984679559, 983702461, 982696273, 981661098, 980597037, 979504192, 978382663, 977232554,
  976053965, 974846999, 973611759, 972348346, 971056863, 969737412, 968390096, 967015018, 965612280, 964181985,
  962724236, 961239136, 959726788, 958187294, 956620758, 955027283, 953406972, 951759927, 950086252, 948386050,
  946659424, 944906477, 943127311, 941322031, 939490738, 937633536, 935750527, 933841815, 931907502, 929947691,
  927962577, 925952356, 923917221, 921857363, 919772972, 917664238, 915531347, 913374485, 911193837, 908989586,
  906761913, 904510998, 902237020, 899940157, 897620585, 895278478, 892914009, 890527351, 888118675, 885688149,
  883235942, 880762220, 878267149, 875750894, 873213617, 870655480, 868076643, 865477266, 862857507, 860217522,
  857557467, 854877496, 852177763, 849458420, 846719617, 843961504, 841184230, 838387942, 835572786, 832738907,
  829886451, 827015558, 824126372, 821219032, 818293680, 815350452, 812389487, 809410921, 806414890, 803401527,
  800370967, 797323341, 794258780, 791177416, 788079377, 784964791, 781833786, 778686488, 775523023, 772343514,
  769148085, 765936859, 762709958, 759467501, 756209608, 752936399, 749647990, 746344500, 743026043, 739692735,
  736344691, 732982023, 729604844, 726213266, 722807399, 719387354, 715953240, 712505164, 709043234, 705567556,
  702078237, 698575382, 695059094, 691529476, 687986632, 684430664, 680861671, 677279754, 673685013, 670077546,
  666457451, 662824826, 659179767, 655522368, 651852726, 648170935, 644477087, 640771276, 637053593, 633324131,
  629582979, 625830228, 622065966, 618290283, 614503266, 610705002, 606895578, 603075079, 599243592, 595401200,
  591547987, 587684037, 583809432, 579924254, 576028584, 572122503, 568206092, 564279429, 560342594, 556395665,
  552438719, 548471833, 544495085, 540508549, 536512301, 532506416, 528490968, 524466030, 520431676, 516397322,
  512362968, 508328614, 504294260, 500259906, 496225552, 492191198, 488156844, 484122490, 480088136, 476053782,
  472019428, 467985074, 463950720, 459916366, 455882012, 451847658, 447813304, 443778950, 439744596, 435710242,
  431675888, 427641534, 423607180, 419572826, 415538472, 411504118, 407469764, 403435410, 399401056, 395366702,
  391332348, 387297994, 383263640, 379229286, 375194932, 371160578, 367126224, 363091870, 359057516, 355023162,
  350988808, 346954454, 342920100, 338885746, 334851392, 330817038, 326782684, 322748330, 318713976, 314679622,
  310645268, 306610914, 302576560, 298542206, 294507852, 290473498, 286439144, 282404790, 278370436, 274336082,
  270301728, 266267374, 262233020, 258198666, 254164312, 250129958, 246095604, 242061250, 238026896, 233992542,
  229958188, 225923834, 221889480, 217855126, 213820772, 209786418, 205752064, 201717710, 197683356, 193649002,
  189614648, 185580294, 181545940, 177511586, 173477232, 169442878, 165408524, 161374170, 157339816, 153305462,
  149271108, 145236754, 141202400, 137168046, 133133692, 129099338, 125064984, 121030630, 116996276, 112961922,
  108927568, 104893214, 100858860, 96824506, 92790152, 88755798, 84721444, 80687090, 76652736, 72618382,
  68584028, 64549674, 60515320, 56480966, 52446612, 48412258, 44377904, 40343550, 36309195, 32274840,
  28240485, 24206130, 20171775, 16137420, 12103065, 8068710, 4034355, 0]

private def u130 : List Nat :=
[0, 204624365, 408529196, 611714498, 814180277, 1015926539, 1216953290, 1417260536, 1616848284, 1815716540,
  2013865312, 2211294606, 2408004430, 2603994791, 2799265697, 2993817155, 3187649173, 3380761759, 3573154922, 3764828669,
  3955783008, 4146017948, 4335533496, 4524329661, 4712406450, 4899763871, 5086401932, 5272320641, 5457520005, 5642000031,
  5825760726, 6008802097, 6191124150, 6372726890, 6553610323, 6733774454, 6913219288, 7091944828, 7269951077, 7447238038,
  7623805712, 7799654100, 7974783202, 8149193018, 8322883545, 8495854779, 8668106717, 8839639352, 9010452678, 9180546686,
  9349921365, 9518576704, 9686512689, 9853729305, 10020226535, 10186004362, 10351062767, 10515401731, 10679021233, 10841921253,
  11004101769, 11165562759, 11326304201, 11486326073, 11645628352, 11804211016, 11962074042, 12119217409, 12275641094, 12431345076,
  12586329333, 12740593845, 12894138594, 13046963557, 13199068717, 13350454057, 13501119559, 13651065207, 13800290987, 13948796884,
  14096582885, 14243648979, 14389995155, 14535621403, 14680527715, 14824714084, 14968180504, 15110926971, 15252953482, 15394260035,
  15534846629, 15674713266, 15813859949, 15952286681, 16089993468, 16226980317, 16363247237, 16498794238, 16633621332, 16767728532,
  16901115852, 17033783309, 17165730920, 17296958705, 17427466684, 17557254879, 17686323313, 17814672010, 17942300997, 18069210300,
  18195399948, 18320869970, 18445620397, 18569651260, 18692962592, 18815554427, 18937426799, 19058579743, 19179013296, 19298727494,
  19417722375, 19535997977, 19653554338, 19770391497, 19886509494, 20001908369, 20116588161, 20230548910, 20343790656, 20456313439,
  20568117299, 20679202275, 20789568406, 20899215730, 21008144285, 21116354108, 21223845235, 21330617702, 21436671543, 21542006790,
  21646623475, 21750521629, 21853701279, 21956162452, 22057905172, 22158929462, 22259235343, 22358822831, 22457691942, 22555842688,
  22653275078, 22749989119, 22845984812, 22941262157, 23035821149, 23129661779, 23222784033, 23315187894, 23406873339, 23497840341,
  23588088866, 23677618875, 23766430324, 23854523162, 23941897330, 24028552764, 24114489392, 24199707134, 24284205902, 24367985598,
  24451046117, 24533387342, 24615009147, 24695911395, 24776093937, 24855556611, 24934299243, 25012321644, 25089623611, 25166204922,
  25242065340, 25317204644, 25391622633, 25465319121, 25538293941, 25610546940, 25682077981, 25752886948, 25822973736, 25892338254,
  25960980426, 26028900189, 26096097496, 26162572311, 26228324612, 26293354388, 26357661642, 26421246388, 26484108650, 26546248465,
  26607665879, 26668360949, 26728333742, 26787584333, 26846112807, 26903919258, 26961003788, 27017366507, 27073007533, 27127926990,
  27182125010, 27235601731, 27288357298, 27340391861, 27391705577, 27442298606, 27492171114, 27541323271, 27589755251, 27637467233,
  27684459397, 27730731934, 27776285045, 27821118934, 27865233806, 27908629866, 27951307320, 27993266374, 28034507234, 28075030106,
  28114835199, 28153922721, 28192292877, 28229945872, 28266881906, 28303101177, 28338603879, 28373390204, 28407460340, 28440814469,
  28473452769, 28505375414, 28536582572, 28567074405, 28596851069, 28625912714, 28654259486, 28681891524, 28708808960, 28735011915,
  28760500504, 28785274830, 28809334988, 28832681064, 28855313132, 28877231255, 28898435484, 28918925859, 28938702408, 28957765145,
  28976114071, 28993749174, 29010670428, 29026877791, 29042371204, 29057150594, 29071215869, 29084566920, 29097203620, 29109125823,
  29120333364, 29130826056, 29140603692, 29149666043, 29158012857, 29165643859, 29172558749, 29178757202, 29184238865, 29189003358,
  29193050274, 29196379174, 29198989590, 29200881023, 29202052938, 29202504766, 29202235901, 29201245698, 29199533473, 29197098499,
  29193940004, 29190057172, 29185449137, 29180114982, 29174053736, 29167264371, 29159745797, 29151496861, 29142516340, 29132802939,
  29122355283, 29111171912, 29099251276, 29086591723, 29073191492, 29059048702, 29044161335, 29028527223, 29012144021, 28995009174,
  28977124806, 28958493084, 28939116056, 28918995608, 28898133674, 28876532149, 28854193612, 28831119281, 28807310983, 28782770507,
  28757499605, 28731499992, 28704773345, 28677321305, 28649145474, 28620247371, 28590628525, 28560290426, 28529234526, 28497462240,
  28464974945, 28431773932, 28397860501, 28363235916, 28327901400, 28291858139, 28255107230, 28217649781, 28179486861, 28140619500,
  28101048689, 28060775377, 28019800476, 27978124856, 27935749293, 27892674577, 27848901457, 27804430640, 27759262792, 27713398537,
  27666839131, 27619586348, 27571640553, 27523002181, 27473671508, 27423648767, 27372934263, 27321528137, 27269430484, 27216642084,
  27163162933, 27108992979, 27054132123, 26998580215, 26942337058, 26885402405, 26827776089, 26769457758, 26710447010, 26650743388,
  26590346521, 26529255842, 26467470729, 26404990647, 26341814859, 26277943011, 26213374391, 26148108077, 26082143082, 26015478357,
  25948112788, 25880045355, 25811274807, 25741799825, 25671619018, 25600730922, 25529134172, 25456827152, 25383808166, 25310075439,
  25235627375, 25160462168, 25084577521, 25007971468, 24930641853, 24852586253, 24773802462, 24694287827, 24614039989, 24533056035,
  24451333237, 24368868666, 24285659257, 24201701844, 24116993101, 24031529529, 23945307513, 23858323283, 23770572909, 23682052309,
  23592757185, 23502683240, 23411825784, 23320179919, 23227740526, 23134502251, 23040459487, 22945606365, 22849936725, 22753444105,
  22656121714, 22557962494, 22458958889, 22359102925, 22258386173, 22156799705, 22054334040, 21950979091, 21846724088, 21741557534,
  21635467011, 21528439113, 21420459289, 21311511642, 21201578686, 21090640980, 20978676680, 20865660875, 20751563869, 20636991214,
  20521950834, 20406429348, 20290407773, 20173894050, 20056885298, 19939472213, 19821480495, 19702990429, 19583999004, 19464503166,
  19344499821, 19223985830, 19102958012, 18981413140, 18859342039, 18736747297, 18613625546, 18489973368, 18365787297, 18241063812,
  18115793151, 17989977887, 17863614339, 17736698781, 17609227405, 17481189889, 17352588792, 17223420150, 17093679907, 16963363955,
  16832468119, 16700988155, 16568919748, 16436251583, 16302986133, 16169118860, 16034645146, 15899560290, 15763859510, 15627625714,
  15490927279, 15353582866, 15215602088, 15076964666, 14937665100, 14797713177, 14657087809, 14515783202, 14373888473, 14231302430,
  14088018892, 13944031583, 13799334066, 13653919785, 13507782062, 13360931195, 13213343022, 13065010421, 12915926075, 12766100540,
  12615508136, 12464141072, 12312010057, 12159088153, 12005424553, 11850972398, 11695703432, 11539608650, 11382678775, 11224904310,
  11066296365, 10906824028, 10746477019, 10585244796, 10423116480, 10260103381, 10096171486, 9931308939, 9765503551, 9598777064,
  9431100327, 9262407958, 9092740506, 8922071497, 8750363817, 8577643326, 8403849862, 8229018851, 8053075896, 7876042199,
  7697888968, 7518595380, 7338145526, 7156515132, 6973678720, 6789617394, 6604307519, 6417724595, 6229844898, 6040636118,
  5850094217, 5658163865, 5464813233, 5270008763, 5073714721, 4875892912, 4676503556, 4475503099, 4272846115, 4068483265,
  3862373102, 3654443764, 3444633451, 3232875135, 3019095295, 2803213241, 2585140547, 2364778652, 2142021996, 1916739484,
  1688790152, 1458011896, 1224215132, 987177338, 746626854, 502231901, 253572014, 0]

private def c169_out : List Nat :=
[0, 176103484, 351590147, 526459912, 700712702, 874348440, 1047367051, 1219768460, 1391552591, 1562719370,
  1733268723, 1903200576, 2072514856, 2241211488, 2409290399, 2576751516, 2743594765, 2909820072, 3075427363, 3240416564,
  3404787600, 3568540396, 3731674877, 3894190967, 4056088590, 4217367668, 4378028123, 4538069875, 4697492845, 4856296952,
  5014482114, 5172048247, 5328995266, 5485323085, 5641031616, 5796120769, 5950590454, 6104440577, 6257671042, 6410281753,
  6562272609, 6713643509, 6864394347, 7014525017, 7164035408, 7312925407, 7461194897, 7608843758, 7755871867, 7902279097,
  8048065316, 8193230389, 8337774177, 8481696534, 8624997311, 8767676353, 8909733500, 9051168585, 9191981436, 9332171874,
  9471739712, 9610684755, 9749006802, 9886705640, 10023781069, 10160232901, 10296060961, 10431265084, 10565845115, 10699800909,
  10833132330, 10965839252, 11097921557, 11229379136, 11360211889, 11490419726, 11620002563, 11748960327, 11877292950, 12005000375,
  12132082550, 12258539432, 12384370986, 12509577183, 12634158001, 12758113425, 12881443448, 13004148068, 13126227293, 13247681135,
  13368509612, 13488712749, 13608290577, 13727243132, 13845570456, 13963272595, 14080349602, 14196801533, 14312628451, 14427830422,
  14542407518, 14656359815, 14769687393, 14882390336, 14994468733, 15105922677, 15216752264, 15326957594, 15436538770, 15545495901,
  15653829097, 15761538470, 15868624137, 15975086216, 16080924828, 16186140097, 16290732148, 16394701111, 16498047115, 16600770292,
  16702870777, 16804348704, 16905204211, 17005437436, 17105048519, 17204037599, 17302404818, 17400150318, 17497274242, 17593776733,
  17689657934, 17784917988, 17879557039, 17973575230, 18066972704, 18159749604, 18251906071, 18343442247, 18434358272, 18524654285,
  18614330425, 18703386827, 18791823627, 18879640962, 18966838972, 19053417795, 19139377566, 19224718418, 19309440480, 19393543879,
  19477028739, 19559895179, 19642143318, 19723773272, 19804785152, 19885179065, 19964955113, 20044113393, 20122653999, 20200577018,
  20277882534, 20354570625, 20430641362, 20506094812, 20580931036, 20655150088, 20728752017, 20801736865, 20874104669, 20945855459,
  21016989259, 21087506084, 21157405942, 21226688833, 21295354749, 21363403674, 21430835582, 21497650438, 21563848199, 21629428812,
  21694392214, 21758738333, 21822467084, 21885578375, 21948072101, 22009948147, 22071206384, 22131846673, 22191868861, 22251272783,
  22310058260, 22368225100, 22425773097, 22482702031, 22539011666, 22594701751, 22649772018, 22704222185, 22758051950, 22811260995,
  22863848984, 22915815561, 22967160351, 23017882958, 23067982967, 23117459940, 23166313417, 23214542913, 23262147919, 23309127901,
  23355482298, 23401210520, 23446311949, 23490785936, 23534631800, 23577848827, 23620436267, 23662393332, 23703719196, 23744412990,
  23784473801, 23823900668, 23862692580, 23900848472, 23938367220, 23975247635, 24011488461, 24047088363, 24082045923, 24116359625,
  24150027844, 24183048823, 24215424087, 24247155505, 24278245098, 24308694314, 24338504584, 24367677294, 24396213836, 24424115582,
  24451383885, 24478020080, 24504025455, 24529401306, 24554148910, 24578269523, 24601764384, 24624634685, 24646881571, 24668506222,
  24689509854, 24709893554, 24729658361, 24748805407, 24767335775, 24785250557, 24802550968, 24819238003, 24835312610, 24850775745,
  24865628402, 24879871498, 24893505930, 24906532574, 24918952288, 24930765908, 24941974282, 24952578237, 24962578549, 24971975974,
  24980771279, 24988965210, 24996558557, 25003552024, 25009946199, 25015741715, 25020939182, 25025539745, 25029543510, 25032951057,
  25035762946, 25037979714, 25039601878, 25040629932, 25041064349, 25040905580, 25040154019, 25038810072, 25036874125, 25034346539,
  25031227654, 25027517786, 25023217193, 25018326144, 25012844887, 25006773646, 25000112620, 24992861947, 24985021778, 24976592241,
  24967573438, 24957965447, 24947768321, 24936982086, 24925606744, 24913642229, 24901088490, 24887945450, 24874213005, 24859891024,
  24844979347, 24829478307, 24813388639, 24796710001, 24779442110, 24761584563, 24743136929, 24724098836, 24704469791, 24684249267,
  24663437269, 24642033204, 24620036444, 24597446329, 24574262164, 24550483219, 24526108730, 24501137998, 24475570184, 24449404412,
  24422639770, 24395275411, 24367310342, 24338743531, 24309574013, 24279800672, 24249422687, 24218438966, 24186848257, 24154649260,
  24121840629, 24088420969, 24054388960, 24019743106, 23984481858, 23948603616, 23912106724, 23874989602, 23837250478, 23798887521,
  23759898839, 23720282678, 23680037123, 23639159884, 23597648923, 23555502058, 23512716899, 23469291225, 23425222471, 23380508296,
  23335145934, 23289132759, 23242465991, 23195142744, 23147160052, 23098514825, 23049203840, 22999223780, 22948571209, 22897242565,
  22845234166, 22792542162, 22739162700, 22685091623, 22630324610, 22574857166, 22518684611, 22461802066, 22404204445, 22345886434,
  22286842481, 22227066774, 22166553290, 22105295615, 22043287007, 21980520365, 21916988195, 21852682568, 21787595078, 21721716782,
  21655038163, 21587548983, 21519238227, 21450093980, 21380103271, 21309251881, 21237524053, 21164902140, 21091366069, 21016891675,
  20942027740, 20866834103, 20791338010, 20715445039, 20639153388, 20562456969, 20485358206, 20407855240, 20329946190, 20251629157,
  20172897832, 20093754667, 20014197702, 19934224954, 19853834422, 19773019561, 19691773740, 19610104003, 19528017476, 19445493548,
  19362525360, 19279129459, 19195298954, 19111036383, 19026363437, 18941244340, 18855671948, 18769648753, 18683182182, 18596260030,
  18508879867, 18421039225, 18332735626, 18243966550, 18154734551, 18065037081, 17974866386, 17884219810, 17793099941, 17701504090,
  17609440178, 17516894822, 17423849036, 17330310758, 17236277105, 17141838769, 17046821447, 16951305423, 16855287681, 16758765166,
  16661734779, 16564193379, 16466137781, 16367564756, 16268465125, 16168841473, 16068690427, 15968008568, 15866792424, 15765038473,
  15662736948, 15559890418, 15456495198, 15352547559, 15248043689, 15142973261, 15037338831, 14931136431, 14824362000, 14717011426,
  14609080530, 14500565063, 14391460705, 14281756136, 14171453826, 14060549231, 13949037727, 13836914609, 13724175090, 13610902071,
  13497163925, 13382779307, 13267757825, 13152079193, 13035737905, 12918743742, 12801075610, 12682727709, 12563789149, 12444158731,
  12323830267, 12202797474, 12081053907, 11958593003, 11835408076, 11711509417, 11586872854, 11461491258, 11335357304, 11208481538,
  11080838271, 10952419703, 10823236532, 10693261811, 10562544723, 10431038397, 10298714568, 10165564218, 10031578058, 9896746580,
  9761080881, 9624550036, 9487143752, 9348851473, 9209662304, 9069587542, 8928593157, 8786667277, 8643797697, 8500006141,
  8355263440, 8209504193, 8062768928, 7915031152, 7766253728, 7616462493, 7465597262, 7313693435, 7160676591, 7006567902,
  6851338549, 6694967677, 6537439345, 6378729245, 6218811864, 6057668266, 5895274776, 5731606851, 5566640721, 5400344025,
  5232712674, 5063691280, 4893247954, 4721349070, 4547958824, 4373038942, 4196549560, 4018447030, 3838685824, 3657216490,
  3473997457, 3288956720, 3102032322, 2913157057, 2722257198, 2529251819, 2334052219, 2136559511, 1936667744, 1734245347,
  1529150757, 1321221104, 1110265780, 896060831, 678332449, 456745273, 230871675, 0]

private def c170_out : List Nat :=
[0, 171882372, 343163269, 513842684, 683920608, 853397033, 1022271951, 1190545352, 1358217227, 1525287566,
  1691756359, 1857623595, 2022889262, 2187553347, 2351615838, 2515076721, 2677935981, 2840193602, 3001849567, 3162903859,
  3323356458, 3483207344, 3642456495, 3801103889, 3959149500, 4116593303, 4273435269, 4429675370, 4585313573, 4740349846,
  4894784153, 5048616456, 5201846716, 5354474890, 5506500934, 5657924800, 5808746439, 5958965798, 6108582821, 6257597449,
  6406009620, 6553819268, 6701026324, 6847630716, 6993632366, 7139031194, 7283827115, 7428020039, 7571609871, 7714596512,
  7856979858, 7998759799, 8139936219, 8280508996, 8420478002, 8559843102, 8698604155, 8836761010, 8974313510, 9111261488,
  9247604769, 9383343186, 9518476582, 9653004812, 9786927742, 9920245247, 10052957212, 10185063528, 10316564097, 10447458827,
  10577747635, 10707430445, 10836507190, 10964977809, 11092842249, 11220100464, 11346752415, 11472798070, 11598237404, 11723070398,
  11847297039, 11970917322, 12093931245, 12216338815, 12338140043, 12459334946, 12579923548, 12699905879, 12819281973, 12938051869,
  13056215611, 13173773249, 13290724836, 13407070430, 13522810093, 13637943892, 13752471898, 13866394185, 13979710831, 14092421918,
  14204527532, 14316027761, 14426922699, 14537212441, 14646897086, 14755976734, 14864451490, 14972321463, 15079586762, 15186247498,
  15292303785, 15397755739, 15502603478, 15606847121, 15710486790, 15813522608, 15915954698, 16017783187, 16119008200, 16219629866,
  16319648313, 16419063670, 16517876067, 16616085634, 16713692502, 16810696801, 16907098662, 17002898216, 17098095593, 17192690923,
  17286684335, 17380075959, 17472865922, 17565054351, 17656641373, 17747627112, 17838011692, 17927795234, 18016977859, 18105559685,
  18193540829, 18280921408, 18367701543, 18453881351, 18539460948, 18624440446, 18708819953, 18792599574, 18875779410, 18958359559,
  19040340118, 19121721179, 19202502829, 19282685152, 19362268226, 19441252125, 19519636916, 19597422664, 19674609425, 19751197252,
  19827186191, 19902576283, 19977367562, 20051560056, 20125153787, 20198148770, 20270545014, 20342342523, 20413541292, 20484141308,
  20554142551, 20623544993, 20692348596, 20760553315, 20828159096, 20895165876, 20961573581, 21027382128, 21092591426, 21157201371,
  21221211850, 21284622739, 21347433905, 21409645200, 21471256467, 21532267535, 21592678220, 21652488327, 21711697646, 21770305954,
  21828313014, 21885718575, 21942522369, 21998724115, 22054323514, 22109320251, 22163713994, 22217504394, 22270691083, 22323273674,
  22375251760, 22426624915, 22477392692, 22527554623, 22577110215, 22626058954, 22674400300, 22722133687, 22769258524, 22815774191,
  22861680039, 22906975388, 22951659529, 22995731716, 23039191171, 23082037077, 23124268578, 23165884776, 23206884730, 23247267452,
  23287031902, 23326176989, 23364701561, 23402604405, 23439884237, 23476539699, 23512569348, 23547971646, 23582744947, 23616887471,
  23650400649, 23683285890, 23715544949, 23747179731, 23778191573, 23808581794, 23838351670, 23867502483, 23896035497, 23923951957,
  23951253091, 23977940080, 24004014115, 24029476368, 24054327991, 24078570119, 24102203840, 24125230199, 24147650275, 24169465182,
  24190675908, 24211283393, 24231288669, 24250692723, 24269496549, 24287701265, 24305307770, 24322316916, 24338729566, 24354546620,
  24369768902, 24384397216, 24398432348, 24411875064, 24424726110, 24436986244, 24448656203, 24459736676, 24470228331, 24480131847,
  24489447884, 24498177144, 24506320248, 24513877699, 24520850045, 24527237815, 24533042066, 24538262825, 24542900591, 24546955842,
  24550429035, 24553320607, 24555630973, 24557360527, 24558509642, 24559078635, 24559067836, 24558477552, 24557308071, 24555559656,
  24553232549, 24550326934, 24546843007, 24542780943, 24538140893, 24532922985, 24527127285, 24520753875, 24513802812, 24506274129,
  24498167834, 24489483912, 24480222322, 24470382997, 24459965806, 24448970632, 24437397331, 24425245735, 24412515647, 24399206845,
  24385319594, 24370854561, 24355811342, 24340189592, 24323988848, 24307208618, 24289848470, 24271907852, 24253386179, 24234283394,
  24214598847, 24194331853, 24173481695, 24152047622, 24130028850, 24107424559, 24084233995, 24060456266, 24036090444, 24011135562,
  23985590721, 23959454878, 23932726948, 23905405916, 23877490615, 23848980174, 23819873451, 23790169144, 23759865908, 23728962348,
  23697457024, 23665348568, 23632635439, 23599316044, 23565388737, 23530851819, 23495703666, 23459942465, 23423566342, 23386573363,
  23348961733, 23310729497, 23271874325, 23232394140, 23192286722, 23151549645, 23110180649, 23068177134, 23025536723, 22982256615,
  22938334150, 22893766515, 22848550790, 22802683979, 22756162960, 22708984480, 22661145193, 22612641634, 22563470213, 22513627223,
  22463108788, 22411911029, 22360029766, 22307460656, 22254199182, 22200240644, 22145580145, 22090212582, 22034132625, 21977334707,
  21919813004, 21861561481, 21802573715, 21742842957, 21682362102, 21621123652, 21559119679, 21496341778, 21432781013, 21368427878,
  21303272147, 21237302822, 21170508013, 21102874777, 21034388930, 20965034762, 20894794682, 20823648687, 20751572705, 20679108922,
  20606255598, 20533072572, 20459587090, 20385704731, 20311423692, 20236737884, 20161649732, 20086157377, 20010258939, 19933952517,
  19857231804, 19780099251, 19702552897, 19624590761, 19546210841, 19467406591, 19388171382, 19308512257, 19228436341, 19147923024,
  19066965447, 18985580158, 18903760264, 18821508305, 18738845971, 18655737486, 18572175705, 18488163121, 18403707161, 18318795621,
  18233426070, 18147596039, 18061303051, 17974544586, 17887323199, 17799636341, 17711476258, 17622840294, 17533731037, 17444145798,
  17354092497, 17263557753, 17172522578, 17080994912, 16988971871, 16896544147, 16803537437, 16710032024, 16616024894, 16521512990,
  16426493215, 16330962427, 16234917441, 16138355027, 16041266008, 15943652967, 15845512533, 15746841285, 15647635753, 15547892413,
  15447601500, 15346765582, 15245380974, 15143443947, 15040950689, 14937890873, 14834267055, 14730075266, 14625311447, 14519971485,
  14414051200, 14307546345, 14200452598, 14092758641, 13984466942, 13875572958, 13766072065, 13655959558, 13545230651, 13433968244,
  13322240709, 13209866703, 13096855832, 12983187812, 12868857136, 12753873585, 12638216065, 12521878776, 12404950828, 12287331021,
  12169013169, 12049990987, 11930258032, 11809807739, 11688633424, 11566745376, 11444119425, 11320748441, 11196625099, 11071759945,
  10946127289, 10819719332, 10692546773, 10564582664, 10435876187, 10306380473, 10176067255, 10044927517, 9912951969, 9780131102,
  9646476014, 9511955781, 9376560108, 9240278440, 9103099883, 8965035733, 8826051960, 8686136692, 8545277724, 8403496780,
  8260764691, 8117016056, 7972291403, 7826564238, 7679797426, 7532016802, 7383162183, 7233268968, 7082262735, 6930164658,
  6776945916, 6622585656, 6467067936, 6310368448, 6152461678, 5993328692, 5832945814, 5671288501, 5508332982, 5344046898,
  5178426159, 5011415377, 4842982662, 4673094390, 4501714755, 4328805485, 4154326715, 3978234797, 3800484203, 3621025481,
  3439817059, 3256786934, 3071873148, 2885008494, 2696119246, 2505124478, 2311935489, 2116453393, 1918572238, 1718160452,
  1515076474, 1309157433, 1100212721, 888018384, 672300613, 452724049, 228861063, 0]

private def c171_out : List Nat :=
[0, 171110577, 341622867, 511536867, 680852574, 849569983, 1017689090, 1185209889, 1352132375, 1518456542,
  1684182384, 1849309893, 2013839061, 2177769878, 2341102335, 2503836422, 2665972126, 2827509435, 2988448335, 3148788810,
  3308530844, 3467674419, 3626219516, 3784166114, 3941514190, 4098263720, 4254414679, 4409967038, 4564920767, 4719275834,
  4873032206, 5026189845, 5178748713, 5330708769, 5482069968, 5632832264, 5782995607, 5932559945, 6081525221, 6229891377,
  6377658349, 6524826072, 6671394476, 6817363487, 6962733027, 7107503013, 7251673359, 7395243973, 7538214759, 7680585615,
  7822356433, 7963527101, 8104097499, 8244067502, 8383436978, 8522205787, 8660373782, 8797940808, 8934906701, 9071271288,
  9207034405, 9342195897, 9476755620, 9610713443, 9744069243, 9876822905, 10008974323, 10140523398, 10271470040, 10401814166,
  10531555701, 10660694578, 10789230737, 10917164125, 11044494695, 11171222409, 11297347234, 11422869144, 11547788119, 11672104146,
  11795817218, 11918927334, 12041434498, 12163338719, 12284640014, 12405338405, 12525433920, 12644926590, 12763816453, 12882103551,
  12999787931, 13116869644, 13233348745, 13349225294, 13464499355, 13579170995, 13693240286, 13806707304, 13919572127, 14031834837,
  14143495519, 14254554263, 14365011161, 14474866308, 14584119801, 14692771740, 14800822231, 14908271379, 15015119290, 15121366075,
  15227011845, 15332056713, 15436500794, 15540344206, 15643587066, 15746229494, 15848271611, 15949713538, 16050555399, 16150797316,
  16250439415, 16349481819, 16447924654, 16545768045, 16643012118, 16739656998, 16835702810, 16931149680, 17025997731, 17120247088,
  17213897874, 17306950211, 17399404221, 17491260025, 17582517741, 17673177487, 17763239379, 17852703531, 17941570056, 18029839064,
  18117510667, 18204584980, 18291062114, 18376942179, 18462225280, 18546911520, 18631000997, 18714493807, 18797390041, 18879689789,
  18961393138, 19042500169, 19123010959, 19202925581, 19282244101, 19360966581, 19439093078, 19516623644, 19593558325, 19669897161,
  19745640186, 19820787428, 19895338908, 19969294643, 20042654641, 20115418905, 20187587432, 20259160212, 20330137226, 20400518447,
  20470303840, 20539493363, 20608086964, 20676084582, 20743486148, 20810291583, 20876500798, 20942113695, 21007130164, 21071550087,
  21135373334, 21198599766, 21261229229, 21323261560, 21384696582, 21445534107, 21505773933, 21565415844, 21624459613, 21682904997,
  21740751738, 21797999565, 21854648190, 21910697309, 21966146603, 22020995735, 22075244350, 22128892075, 22181938518, 22234383269,
  22286225896, 22337465947, 22388102950, 22438136408, 22487565802, 22536390588, 22584610197, 22632224033, 22679231473, 22725631864,
  22771424524, 22816608738, 22861183759, 22905148805, 22948503056, 22991245654, 23033375699, 23074892247, 23115794308, 23156080841,
  23195750753, 23234802892, 23273236043, 23311048922, 23348240171, 23384808348, 23420751915, 23456069227, 23490758508, 23524821163,
  23558258579, 23591072483, 23623264753, 23654836704, 23685789632, 23716124789, 23745843436, 23774946814, 23803436146, 23831312637,
  23858577449, 23885231750, 23911276690, 23936713402, 23961542999, 23985766550, 24009385079, 24032399645, 24054811343, 24076621140,
  24097829958, 24118438811, 24138448665, 24157860497, 24176675404, 24194894268, 24212517923, 24229547214, 24245983024, 24261826160,
  24277077409, 24291737539, 24305807300, 24319287422, 24332178647, 24344481696, 24356197241, 24367325935, 24377868442, 24387825407,
  24397197517, 24405985376, 24414189474, 24421810346, 24428848505, 24435304992, 24441179823, 24446473483, 24451186436, 24455319127,
  24458871979, 24461845395, 24464239756, 24466055422, 24467292698, 24467951902, 24468033330, 24467537257, 24466463936, 24464813597,
  24462586413, 24459782570, 24456402231, 24452445537, 24447912606, 24442803494, 24437118273, 24430856990, 24424019669, 24416606309,
  24408616885, 24400051348, 24390909622, 24381191567, 24370897058, 24360025944, 24348578048, 24336553166, 24323951067, 24310772007,
  24297016641, 24282684557, 24267775404, 24252288714, 24236223989, 24219580792, 24202358563, 24184556714, 24166175180, 24147213306,
  24127670402, 24107545748, 24086838590, 24065548138, 24043673570, 24021214128, 23998168917, 23974537006, 23950317425, 23925509274,
  23900111506, 23874123035, 23847542844, 23820369765, 23792602923, 23764241176, 23735283221, 23705727712, 23675573255, 23644818410,
  23613461809, 23581501912, 23548937127, 23515765811, 23481986265, 23447596868, 23412595808, 23376981215, 23340751157, 23303903843,
  23266437320, 23228349264, 23189637602, 23150300118, 23110334393, 23069738171, 23028508859, 22986644086, 22944141058, 22900997124,
  22857209477, 22812775207, 22767691326, 22721954722, 22675562152, 22628510282, 22580795657, 22532414701, 22483363718, 22433638846,
  22383236220, 22332151675, 22280380883, 22227919346, 22174762381, 22120905110, 22066342451, 22011069094, 21955079496, 21898367856,
  21840928165, 21782754027, 21723838721, 21664175174, 21603755921, 21542573068, 21480618250, 21417882570, 21354356566, 21290030060,
  21224892107, 21158930873, 21092133478, 21024485809, 20955972233, 20886575247, 20816274951, 20745047399, 20673433778, 20601432356,
  20529041393, 20456320728, 20383297607, 20309877608, 20236058929, 20161835482, 20087209691, 20012179697, 19936743619, 19860899558,
  19784641206, 19707971014, 19630887021, 19553387245, 19475469685, 19397127796, 19318354948, 19239158183, 19159544628, 19079493672,
  18998998456, 18918075527, 18836717994, 18754928396, 18672728422, 18590082297, 18506982877, 18423432654, 18339439055, 18254989875,
  18170082684, 18084715014, 17998884387, 17912588283, 17825829257, 17738604759, 17650907036, 17562733432, 17474086535, 17384963656,
  17295372716, 17205300332, 17114727518, 17023662212, 16932101531, 16840136167, 16747591817, 16654548765, 16561003995, 16466954452,
  16372397037, 16277328609, 16181745983, 16085645930, 15989019271, 15891868591, 15794190518, 15695981631, 15597238459, 15497957480,
  15398128927, 15297755370, 15196833123, 15095358456, 14993327558, 14890730103, 14787568645, 14683839217, 14579537758, 14474660156,
  14369202232, 14263159737, 14156528351, 14049296755, 13941467417, 13833035794, 13723997262, 13614347116, 13504080569, 13393280522,
  13282015348, 13170103702, 13057555192, 12944349532, 12830481216, 12715960025, 12600764865, 12484889936, 12368424348, 12251266902,
  12133411410, 12014851589, 11895580994, 11775593062, 11654881108, 11533455421, 11411291831, 11288383207, 11164722225, 11040319431,
  10915149136, 10789203540, 10662493342, 10534991593, 10406747477, 10277714124, 10147863267, 10017185889, 9885672701, 9753314195,
  9620121468, 9486063596, 9351130284, 9215310977, 9078594781, 8940992991, 8802471579, 8663018672, 8522622064, 8381303480,
  8239033751, 8095747476, 7951485183, 7806220379, 7659915927, 7512597664, 7364205406, 7214774551, 7064230679, 6912594963,
  6759838582, 6605940682, 6450885322, 6294648194, 6137203785, 5978533159, 5818612641, 5657417689, 5494924531, 5331100807,
  5165942428, 4999394006, 4831423652, 4661997740, 4491080466, 4318633556, 4144617146, 3968987588, 3791699354, 3612702993,
  3431956932, 3249389167, 3064937742, 2878535449, 2690108562, 2499576155, 2306849527, 2111829791, 1914410996, 1714461571,
  1511839953, 1306383272, 1097900920, 886168943, 670913533, 451799329, 228398703, 0]

private def c172_m0 : List Nat :=
[0, 168990433, 337389920, 505198480, 672416132, 839042893, 1005078780, 1170523809, 1335377994, 1499641349,
  1663313886, 1826395617, 1988886551, 2150786697, 2312096063, 2472814654, 2632942473, 2792479524, 2951425807, 3109781321,
  3267546063, 3424720028, 3581303208, 3737295595, 3892697177, 4047507940, 4201727867, 4355356940, 4508395137, 4660842434,
  4812698803, 4963964214, 5114638633, 5264722024, 5414214346, 5563115555, 5711425604, 5859144441, 6006272011, 6152808254,
  6298753105, 6444106496, 6588868353, 6733038597, 6876617144, 7019603904, 7161998782, 7303801676, 7445012479, 7585631075,
  7725657342, 7865091150, 8003932362, 8142180831, 8279836401, 8416898925, 8553368264, 8689244289, 8824526878, 8959215920,
  9093311315, 9226812970, 9359720801, 9492034731, 9623754690, 9754880616, 9885412453, 10015350152, 10144693671, 10273442975,
  10401598036, 10529158831, 10656125343, 10782497563, 10908275485, 11033459111, 11158048449, 11282043510, 11405444312, 11528250878,
  11650463235, 11772081417, 11893105462, 12013535414, 12133371320, 12252613233, 12371261209, 12489315308, 12606775595, 12723642138,
  12839915009, 12955594283, 13070680038, 13185172357, 13299071326, 13412377032, 13525089567, 13637209025, 13748735504, 13859669104,
  13970009926, 14079758075, 14188913657, 14297476783, 14405447564, 14512826113, 14619612544, 14725806972, 14831409515, 14936420291,
  15040839421, 15144667025, 15247903226, 15350548146, 15452601908, 15554064637, 15654936457, 15755217493, 15854907870, 15954007713,
  16052517147, 16150436296, 16247765286, 16344504240, 16440653281, 16536212532, 16631182115, 16725562150, 16819352758, 16912554057,
  17005166164, 17097189194, 17188623262, 17279468479, 17369724955, 17459392799, 17548472116, 17636963013, 17724865600, 17812179982,
  17898906263, 17985044543, 18070594918, 18155557481, 18239932320, 18323719520, 18406919165, 18489531334, 18571556101, 18652993536,
  18733843704, 18814106664, 18893782471, 18972871173, 19051372814, 19129287432, 19206615059, 19283355721, 19359509438, 19435076223,
  19510056082, 19584449016, 19658255020, 19731474081, 19804106180, 19876151289, 19947609373, 20018480387, 20088764280, 20158460991,
  20227570451, 20296092580, 20364027290, 20431374484, 20498134054, 20564305882, 20629889839, 20694885786, 20759293575, 20823113044,
  20886344019, 20948986315, 21011039735, 21072504067, 21133379088, 21193664561, 21253360234, 21312465841, 21370981102, 21428905720,
  21486239384, 21542981765, 21599132519, 21654691283, 21709657676, 21764031299, 21817811733, 21870998540, 21923591261, 21975589417,
  22026992504, 22077799997, 22128011346, 22177625976, 22226643285, 22275062645, 22322883398, 22370104858, 22416726306, 22462746991,
  22508166127, 22552982893, 22597196427, 22640805828, 22683810151, 22726208405, 22767999550, 22809182493, 22849756084, 22889719111,
  22929070294, 22967808279, 23005931630, 23043438817, 23080328204, 23116598026, 23152249651, 23187284428, 23221703689, 23255508748,
  23288701258, 23321283023, 23353255286, 23384619272, 23415376165, 23445527155, 23475073415, 23504016100, 23532356347, 23560095250,
  23587233911, 23613773413, 23639714823, 23665059189, 23689807515, 23713960761, 23737519922, 23760486029, 23782859987, 23804642656,
  23825834987, 23846437885, 23866452265, 23885879163, 23904719400, 23922973752, 23940643004, 23957727980, 23974229429, 23990148080,
  24005484644, 24020239814, 24034414264, 24048008679, 24061023724, 24073460017, 24085318156, 24096598751, 24107302392, 24117429712,
  24126981263, 24135957483, 24144358854, 24152185837, 24159439419, 24166119568, 24172226718, 24177761284, 24182723660, 24187114220,
  24190933317, 24194181284, 24196858434, 24198965023, 24200501323, 24201467582, 24201864029, 24201690870, 24200948290, 24199636416,
  24197755389, 24195305328, 24192286330, 24188698469, 24184541758, 24179816225, 24174521876, 24168658691, 24162226628, 24155225621,
  24147655578, 24139516385, 24130807860, 24121529839, 24111682131, 24101264519, 24090276761, 24078718588, 24066590215, 24053892252,
  24040624253, 24026785829, 24012376475, 23997395659, 23981842907, 23965717626, 23949019192, 23931747504, 23913901872, 23895481575,
  23876485859, 23856913936, 23836764987, 23816038156, 23794732654, 23772847555, 23750381897, 23727334682, 23703704977, 23679491707,
  23654693758, 23629310083, 23603339485, 23576781061, 23549633640, 23521895893, 23493566447, 23464643883, 23435126735, 23405013609,
  23374302940, 23342993113, 23311082460, 23278569260, 23245451867, 23211728447, 23177397108, 23142455898, 23106903002, 23070736446,
  23033953889, 22996553237, 22958532255, 22919888505, 22880619714, 22840723271, 22800196787, 22759037455, 22717242606, 22674809419,
  22631734968, 22588016253, 22543650148, 22498633398, 22452962657, 22406634461, 22359645222, 22311991236, 22263668632, 22214673537,
  22165001780, 22114649028, 22063610777, 22011882342, 21959458843, 21906335196, 21852506092, 21797965990, 21742709092, 21686729393,
  21630020505, 21572575715, 21514387959, 21455449786, 21395753318, 21335290206, 21274051575, 21212027986, 21149209290, 21085584574,
  21021142040, 20955868853, 20889750949, 20822772753, 20754916833, 20686163371, 20616488526, 20546429316, 20475984037, 20405150957,
  20333928336, 20262376013, 20190521233, 20118269576, 20045619239, 19972564133, 19899106684, 19825245032, 19750977296, 19676301577,
  19601211566, 19525709715, 19449794064, 19373462630, 19296713412, 19219539865, 19141935358, 19063906935, 18985461722, 18906579107,
  18827252232, 18747497645, 18667308453, 18586687196, 18505655564, 18424177781, 18342246703, 18259864821, 18177039564, 18093758726,
  18010019877, 17925820548, 17841158262, 17756030500, 17670439815, 17584383659, 17497854278, 17410849016, 17323370461, 17235415924,
  17146993326, 17058089284, 16968684812, 16878787848, 16788395509, 16697598487, 16606222479, 16514347768, 16421971340, 16329090138,
  16235701065, 16141800979, 16047386695, 15952454983, 15856996666, 15761014327, 15664504595, 15567464049, 15469889219, 15371776581,
  15273116370, 15173911154, 15074157248, 14973850923, 14872988367, 14771559253, 14669566137, 14567005050, 14463871933, 14360162673,
  14255873090, 14150998937, 14045535893, 13939472638, 13832811641, 13725548359, 13617678168, 13509196363, 13400098158, 13290466453,
  13180369621, 13069626317, 12958246148, 12846208830, 12733508856, 12620156007, 12506129189, 12391422602, 12276125356, 12160136252,
  12043449102, 11926057623, 11807955370, 11689135780, 11569592167, 11449334822, 11328339573, 11206599291, 11084106651, 10960872199,
  10836870245, 10712092990, 10586551133, 10460217726, 10333141952, 10205276940, 10076594425, 9947085389, 9816740543, 9685550379,
  9553525994, 9420636463, 9286871492, 9152220527, 9016672672, 8880239224, 8742886153, 8604601587, 8465373321, 8325223079,
  8184121692, 8042003759, 7898909808, 7754813345, 7609677235, 7463527313, 7316303396, 7168040883, 7018665352, 6868197977,
  6716609937, 6563880379, 6409993361, 6254924575, 6098648508, 5941146224, 5782394048, 5622367437, 5461042621, 5298387239,
  5134397202, 4969017122, 4802215109, 4633957539, 4464208606, 4292930038, 4120081970, 3945620754, 3769500862, 3591672842,
  3412095122, 3230695699, 3047412615, 2862178663, 2674920117, 2485556052, 2293997765, 2100146371, 1903895918, 1705114835,
  1503661559, 1299373220, 1092059210, 881495575, 667408507, 449462645, 227230361, 0]

private def c172_out : List Nat :=
[0, 168986829, 337382726, 505187709, 672401797, 839025008, 1005057358, 1170498864, 1335349540, 1499609399,
  1663278455, 1826356718, 1988844199, 2150740906, 2312046846, 2472762025, 2632886447, 2792420115, 2951363030, 3109715190,
  3267476592, 3424647232, 3581227102, 3737216193, 3892614494, 4047421991, 4201638667, 4355264504, 4508299480, 4660743570,
  4812596748, 4963858983, 5114530241, 5264610486, 5414099677, 5562997771, 5711304720, 5859020473, 6006144974, 6152678163,
  6298619976, 6443970345, 6588729195, 6732896448, 6876472020, 7019455821, 7161847756, 7303647723, 7444855614, 7585471314,
  7725494701, 7864925646, 8003764010, 8142009648, 8279662403, 8416722128, 8553188684, 8689061942, 8824341781, 8959028089,
  9093120766, 9226619720, 9359524867, 9491836129, 9623553437, 9754676728, 9885205946, 10015141043, 10144481977, 10273228713,
  10401381222, 10528939481, 10655903475, 10782273193, 10908048630, 11033229788, 11157816674, 11281809301, 11405207685, 11528011850,
  11650221823, 11771837638, 11892859333, 12013286952, 12133120542, 12252360156, 12371005850, 12489057684, 12606515723, 12723380035,
  12839650691, 12955327767, 13070411342, 13184901498, 13298798321, 13412101898, 13524812321, 13636929684, 13748454085, 13859385624,
  13969724402, 14079470524, 14188624096, 14297185230, 14405154036, 14512530627, 14619315116, 14725507620, 14831108256, 14936117142,
  15040534399, 15144360147, 15247594509, 15350237607, 15452289564, 15553750505, 15654620554, 15754899836, 15854588476, 15953686599,
  16052194330, 16150111794, 16247439115, 16344176417, 16440323823, 16535881456, 16630849438, 16725227890, 16819016931, 16912216680,
  17004827254, 17096848768, 17188281336, 17279125071, 17369380082, 17459046477, 17548124363, 17636613845, 17724515034, 17811828035,
  17898552952, 17984689884, 18070238928, 18155200176, 18239573717, 18323359636, 18406558017, 18489168938, 18571192474, 18652628695,
  18733477665, 18813739444, 18893414086, 18972501640, 19051002149, 19128915652, 19206242180, 19282981760, 19359134411, 19434700146,
  19509678972, 19584070889, 19657875892, 19731093969, 19803725100, 19875769257, 19947226405, 20018096500, 20088379490, 20158075314,
  20227183902, 20295705176, 20363639047, 20430985418, 20497744181, 20563915217, 20629498399, 20694493587, 20758900633, 20822719374,
  20885949637, 20948591237, 21010643976, 21072107644, 21132982016, 21193266856, 21252961912, 21312066917, 21370581592, 21428505640,
  21485838749, 21542580591, 21598730821, 21654289076, 21709254976, 21763628121, 21817408093, 21870594453, 21923186743, 21975184482,
  22026587168, 22077394275, 22127605253, 22177219527, 22226236496, 22274655530, 22322475973, 22369697137, 22416318304, 22462338724,
  22507757610, 22552574140, 22596787453, 22640396648, 22683400780, 22725798858, 22767589841, 22808772637, 22849346096, 22889309005,
  22928660085, 22967397982, 23005521259, 23043028386, 23079917728, 23116187519, 23151839127, 23186873902, 23221293175, 23255098259,
  23288290809, 23320872627, 23352844957, 23384209025, 23414966013, 23445117112, 23474663494, 23503606315, 23531946711, 23559685776,
  23586824612, 23613364303, 23639305914, 23664650494, 23689399048, 23713552534, 23737111948, 23760078321, 23782452557, 23804235516,
  23825428150, 23846031363, 23866046070, 23885473307, 23904313896, 23922568612, 23940238240, 23957323604, 23973825453, 23989744516,
  24005081504, 24019837109, 24034012006, 24047606879, 24060622394, 24073059169, 24084917801, 24096198900, 24106903056, 24117030903,
  24126582992, 24135559761, 24143961691, 24151789244, 24159043407, 24165724148, 24171831901, 24177367080, 24182330080, 24186721274,
  24190541016, 24193789638, 24196467453, 24198574718, 24200111703, 24201078658, 24201475811, 24201303368, 24200561514, 24199250376,
  24197370095, 24194920790, 24191902558, 24188315472, 24184159546, 24179434808, 24174141262, 24168278890, 24161847650, 24154847475,
  24147278274, 24139139931, 24130432266, 24121155114, 24111308283, 24100891558, 24089904696, 24078347428, 24066219968, 24053522928,
  24040255860, 24026418376, 24012009971, 23997030112, 23981478326, 23965354019, 23948656568, 23931385872, 23913541240, 23895121951,
  23876127251, 23856556353, 23836408436, 23815682646, 23794378193, 23772494151, 23750029558, 23726983416, 23703354792, 23679142611,
  23654345758, 23628963187, 23602993701, 23576436397, 23549290103, 23521553491, 23493225188, 23464303774, 23434787783, 23404675822,
  23373966325, 23342657677, 23310748211, 23278236205, 23245120013, 23211397801, 23177067677, 23142127689, 23106576022, 23070410703,
  23033629389, 22996229987, 22958210262, 22919567776, 22880300256, 22840405091, 22799879892, 22758721851, 22716928299, 22674496416,
  22631423276, 22587705878, 22543341097, 22498325678, 22452656274, 22406329421, 22359341531, 22311688901, 22263367659, 22214373932,
  22164703549, 22114352177, 22063315313, 22011588271, 21959166171, 21906043928, 21852216235, 21797677550, 21742422075, 21686443805,
  21629736351, 21572293001, 21514106691, 21455169970, 21395474959, 21335013310, 21273776147, 21211754032, 21148936816, 21085313585,
  21020872542, 20955600851, 20889484448, 20822507759, 20754653351, 20685901406, 20616228084, 20546170397, 20475726641, 20404895084,
  20333673986, 20262123186, 20190269929, 20118019795, 20045370981, 19972317398, 19898861472, 19825001343, 19750735130, 19676060934,
  19600972446, 19525472118, 19449557990, 19373228079, 19296480384, 19219308360, 19141705376, 19063678476, 18985234786, 18906353694,
  18827028342, 18747275278, 18667087609, 18586467875, 18505437766, 18423961506, 18342031951, 18259651593, 18176827859, 18093548544,
  18009811218, 17925613412, 17840952650, 17755826411, 17670237249, 17584182616, 17497654758, 17410651019, 17323173987, 17235220973,
  17146799898, 17057897379, 16968494430, 16878598989, 16788208173, 16697412674, 16606038189, 16514165001, 16421790096, 16328910417,
  16235522867, 16141624304, 16047211543, 15952281355, 15856824561, 15760843745, 15664335536, 15567296514, 15469723207, 15371612092,
  15272953404, 15173749711, 15073997328, 14973692526, 14872831493, 14771403902, 14669412309, 14566852745, 14463721151, 14360013414,
  14255725354, 14150852724, 14045391203, 13939329471, 13832669997, 13725408238, 13617539571, 13509059290, 13399962608, 13290332426,
  13180237117, 13069495336, 12958116690, 12846080895, 12733382444, 12620031118, 12506005823, 12391300759, 12276005036, 12160017455,
  12043331828, 11925941872, 11807841142, 11689023075, 11569480985, 11449225163, 11328231437, 11206492678, 11084001561, 10960768632,
  10836768201, 10711992470, 10586452136, 10460120252, 10333046001, 10205182512, 10076501520, 9946994007, 9816650684, 9685462043,
  9553439181, 9420551173, 9286787725, 9152138283, 9016591951, 8880160026, 8742808478, 8604525435, 8465298692, 8325149973,
  8184050109, 8041933699, 7898841271, 7754746331, 7609611744, 7463463346, 7316240952, 7167979962, 7018605954, 6868140102,
  6716553585, 6563825550, 6409940055, 6254872792, 6098598248, 5941097487, 5782346834, 5622321746, 5460998453, 5298344594,
  5134356080, 4968977523, 4802177033, 4633920986, 4464173576, 4292896531, 4120049986, 3945590293, 3769471924, 3591645427,
  3412069230, 3230671330, 3047389769, 2862157341, 2674900318, 2485537776, 2293981012, 2100131141, 1903882211, 1705102651,
  1503650898, 1299364082, 1092051595, 881489483, 667403938, 449459599, 227228838, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 567 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 437 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99150432 99919040 1000000 tailC_130_1024 437 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 291516387378 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    291516387378 * 768608 ^ 100 ≤ 2 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 567, (runPrimalTours 567 130 1024 100 (gsInitList180 567)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 567) (b := 130) (epsP := 1024) (s_sub_b := 437) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99150432) (bp := 99919040) (p := 768608) (q := 1000000)
    (D := 1000000000) (A := 291516387378) (B := 2) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 567 169 44000 5 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 398) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 567 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 397) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 567 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 396) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 567 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 395) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 567 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 395) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 567 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 567 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 567 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 567 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 567 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 567 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 567 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 567 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 168986763 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 567 W14_D_FIN W14_EPS_172 (runCone 567 w14OuterCone c172_out) = 168986763 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 168986763 D24 (1538839 * 1538839) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 567 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 567 567 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 567 567 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 567, (gsSchedUQ24_180 567 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 567 w14OuterStages = (runPrimalTours 567 172 W14_EPS_172 22 (runPrimalTours 567 171 W14_EPS_172 1 (runPrimalTours 567 170 W14_EPS_172 3 (runPrimalTours 567 169 W14_EPS_172 5 (runPrimalTours 567 130 W14_EPS_PRE 100 (gsInitList180 567)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 567 w14OuterStages = (runPrimalTours 567 172 44000 22 (runPrimalTours 567 171 44000 1 (runPrimalTours 567 170 44000 3 (runPrimalTours 567 169 44000 5 (runPrimalTours 567 130 1024 100 (gsInitList180 567)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 567, (runPrimalTours 567 169 44000 5 (runPrimalTours 567 130 1024 100 (gsInitList180 567))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 567, (runPrimalTours 567 170 44000 3 (runPrimalTours 567 169 44000 5 (runPrimalTours 567 130 1024 100 (gsInitList180 567)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 567, (runPrimalTours 567 171 44000 1 (runPrimalTours 567 170 44000 3 (runPrimalTours 567 169 44000 5 (runPrimalTours 567 130 1024 100 (gsInitList180 567))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 567 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 567) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 567) (le_refl 567)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 567) (le_refl 567)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 168986763 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 567 W14_D_FIN W14_EPS_172
            (runCone 567 w14OuterCone (gsSchedUQ24_180 567 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 567 W14_D_FIN W14_EPS_172 (runCone 567 w14OuterCone c172_out) := hmono_n
      _ = 168986763 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((168986763 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1538839 * 1538839 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
