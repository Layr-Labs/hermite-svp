import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 605` Hermite Multiplier (`gamma = 2144449 / 10000 = 214.444900`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x7 -> 171x3 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `180121789` (`gamma_exact = 214.443784 <= 214.444900`).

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
def W14_GAMMA_NUM : Nat := 2144449
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 19 W14_EPS_172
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
[0, 1525636352, 3046220928, 4561753728, 6072234752, 7577664000, 9078041472, 10573367168, 12063641088, 13548863232,
  15029033600, 16504152192, 17974219008, 19439234048, 20899197312, 22354108800, 23803968512, 25248776448, 26688532608, 28123236992,
  29552889600, 30977490432, 32397039488, 33811536768, 35220982272, 36625376000, 38024717952, 39419008128, 40808246528, 42192433152,
  43571568000, 44945651072, 46314682368, 47678661888, 49037589632, 50391465600, 51740289792, 53084062208, 54422782848, 55756451712,
  57085068800, 58408634112, 59727147648, 61040609408, 62349019392, 63652377600, 64950684032, 66243938688, 67532141568, 68815292672,
  70093392000, 71366439552, 72634435328, 73897379328, 75155271552, 76408112000, 77655900672, 78898637568, 80136322688, 81368956032,
  82596537600, 83819067392, 85036545408, 86248971648, 87456346112, 88658668800, 89855939712, 91048158848, 92235326208, 93417441792,
  94594505600, 95766517632, 96933477888, 98095386368, 99252243072, 100404048000, 101550801152, 102692502528, 103829152128, 104960749952,
  106087296000, 107208790272, 108325232768, 109436623488, 110542962432, 111644249600, 112740484992, 113831668608, 114917800448, 115998880512,
  117074908800, 118145885312, 119211810048, 120272683008, 121328504192, 122379273600, 123424991232, 124465657088, 125501271168, 126531833472,
  127557344000, 128577802752, 129593209728, 130603564928, 131608868352, 132609120000, 133604319872, 134594467968, 135579564288, 136559608832,
  137534601600, 138504542592, 139469431808, 140429269248, 141384054912, 142333788800, 143278470912, 144218101248, 145152679808, 146082206592,
  147006681600, 147926104832, 148840476288, 149749795968, 150654063872, 151553280000, 152447444352, 153336556928, 154220617728, 155099626752,
  155973584000, 156842489472, 157706343168, 158565145088, 159418895232, 160267593600, 161111240192, 161949835008, 162783378048, 163611869312,
  164435308800, 165253696512, 166067032448, 166875316608, 167678548992, 168476729600, 169269858432, 170057935488, 170840960768, 171618934272,
  172391856000, 173159725952, 173922544128, 174680310528, 175433025152, 176180688000, 176923299072, 177660858368, 178393365888, 179120821632,
  179843225600, 180560577792, 181272878208, 181980126848, 182682323712, 183379468800, 184071562112, 184758603648, 185440593408, 186117531392,
  186789417600, 187456252032, 188118034688, 188774765568, 189426444672, 190073072000, 190714647552, 191351171328, 191982643328, 192609063552,
  193230432000, 193846748672, 194458013568, 195064226688, 195665388032, 196261497600, 196852555392, 197438561408, 198019515648, 198595418112,
  199166268800, 199732067712, 200292814848, 200848510208, 201399153792, 201944745600, 202485285632, 203020773888, 203551210368, 204076595072,
  204596928000, 205112209152, 205622438528, 206127616128, 206627741952, 207122816000, 207612838272, 208097808768, 208577727488, 209052594432,
  209522409600, 209987172992, 210446884608, 210901544448, 211351152512, 211795708800, 212235213312, 212669666048, 213099067008, 213523416192,
  213942713600, 214356959232, 214766153088, 215170295168, 215569385472, 215963424000, 216352410752, 216736345728, 217115228928, 217489060352,
  217857840000, 218221567872, 218580243968, 218933868288, 219282440832, 219625961600, 219964430592, 220297847808, 220626213248, 220949526912,
  221267788800, 221580998912, 221889157248, 222192263808, 222490318592, 222783321600, 223071272832, 223354172288, 223632019968, 223904815872,
  224172560000, 224435252352, 224692892928, 224945481728, 225193018752, 225435504000, 225672937472, 225905319168, 226132649088, 226354927232,
  226572153600, 226784328192, 226991451008, 227193522048, 227390541312, 227582508800, 227769424512, 227951288448, 228128100608, 228299860992,
  228466569600, 228628226432, 228784831488, 228936384768, 229082886272, 229224336000, 229360733952, 229492080128, 229618374528, 229739617152,
  229855808000, 229966947072, 230073034368, 230174069888, 230270053632, 230360985600, 230446865792, 230527694208, 230603470848, 230674195712,
  230739868800, 230800490112, 230856059648, 230906577408, 230952043392, 230992457600, 231027820032, 231058130688, 231083389568, 231103596672,
  231118752000, 231128855552, 231133907328, 231133907328, 231128855552, 231118752000, 231103596672, 231083389568, 231058130688, 231027820032,
  230992457600, 230952043392, 230906577408, 230856059648, 230800490112, 230739868800, 230674195712, 230603470848, 230527694208, 230446865792,
  230360985600, 230270053632, 230174069888, 230073034368, 229966947072, 229855808000, 229739617152, 229618374528, 229492080128, 229360733952,
  229224336000, 229082886272, 228936384768, 228784831488, 228628226432, 228466569600, 228299860992, 228128100608, 227951288448, 227769424512,
  227582508800, 227390541312, 227193522048, 226991451008, 226784328192, 226572153600, 226354927232, 226132649088, 225905319168, 225672937472,
  225435504000, 225193018752, 224945481728, 224692892928, 224435252352, 224172560000, 223904815872, 223632019968, 223354172288, 223071272832,
  222783321600, 222490318592, 222192263808, 221889157248, 221580998912, 221267788800, 220949526912, 220626213248, 220297847808, 219964430592,
  219625961600, 219282440832, 218933868288, 218580243968, 218221567872, 217857840000, 217489060352, 217115228928, 216736345728, 216352410752,
  215963424000, 215569385472, 215170295168, 214766153088, 214356959232, 213942713600, 213523416192, 213099067008, 212669666048, 212235213312,
  211795708800, 211351152512, 210901544448, 210446884608, 209987172992, 209522409600, 209052594432, 208577727488, 208097808768, 207612838272,
  207122816000, 206627741952, 206127616128, 205622438528, 205112209152, 204596928000, 204076595072, 203551210368, 203020773888, 202485285632,
  201944745600, 201399153792, 200848510208, 200292814848, 199732067712, 199166268800, 198595418112, 198019515648, 197438561408, 196852555392,
  196261497600, 195665388032, 195064226688, 194458013568, 193846748672, 193230432000, 192609063552, 191982643328, 191351171328, 190714647552,
  190073072000, 189426444672, 188774765568, 188118034688, 187456252032, 186789417600, 186117531392, 185440593408, 184758603648, 184071562112,
  183379468800, 182682323712, 181980126848, 181272878208, 180560577792, 179843225600, 179120821632, 178393365888, 177660858368, 176923299072,
  176180688000, 175433025152, 174680310528, 173922544128, 173159725952, 172391856000, 171618934272, 170840960768, 170057935488, 169269858432,
  168476729600, 167678548992, 166875316608, 166067032448, 165253696512, 164435308800, 163611869312, 162783378048, 161949835008, 161111240192,
  160267593600, 159418895232, 158565145088, 157706343168, 156842489472, 155973584000, 155099626752, 154220617728, 153336556928, 152447444352,
  151553280000, 150654063872, 149749795968, 148840476288, 147926104832, 147006681600, 146082206592, 145152679808, 144218101248, 143278470912,
  142333788800, 141384054912, 140429269248, 139469431808, 138504542592, 137534601600, 136559608832, 135579564288, 134594467968, 133604319872,
  132609120000, 131608868352, 130603564928, 129593209728, 128577802752, 127557344000, 126531833472, 125501271168, 124465657088, 123424991232,
  122379273600, 121328504192, 120272683008, 119211810048, 118145885312, 117074908800, 115998880512, 114917800448, 113831668608, 112740484992,
  111644249600, 110542962432, 109436623488, 108325232768, 107208790272, 106087296000, 104960749952, 103829152128, 102692502528, 101550801152,
  100404048000, 99252243072, 98095386368, 96933477888, 95766517632, 94594505600, 93417441792, 92235326208, 91048158848, 89855939712,
  88658668800, 87456346112, 86248971648, 85036545408, 83819067392, 82596537600, 81368956032, 80136322688, 78898637568, 77655900672,
  76408112000, 75155271552, 73897379328, 72634435328, 71366439552, 70093392000, 68815292672, 67532141568, 66243938688, 64950684032,
  63652377600, 62349019392, 61040609408, 59727147648, 58408634112, 57085068800, 55756451712, 54422782848, 53084062208, 51740289792,
  50391465600, 49037589632, 47678661888, 46314682368, 44945651072, 43571568000, 42192433152, 40808246528, 39419008128, 38024717952,
  36625376000, 35220982272, 33811536768, 32397039488, 30977490432, 29552889600, 28123236992, 26688532608, 25248776448, 23803968512,
  22354108800, 20899197312, 19439234048, 17974219008, 16504152192, 15029033600, 13548863232, 12063641088, 10573367168, 9078041472,
  7577664000, 6072234752, 4561753728, 3046220928, 1525636352, 0]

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
[0, 218234205, 435748862, 652543968, 868619520, 1083975515, 1298611950, 1512528823, 1725726131, 1938203872,
  2149962043, 2361000642, 2571319668, 2780919118, 2989798991, 3197959286, 3405400001, 3612121135, 3818122688, 4023404659,
  4227967047, 4431809853, 4634933077, 4837336719, 5039020779, 5239985259, 5440230160, 5639755483, 5838561230, 6036647403,
  6234014004, 6430661036, 6626588501, 6821796403, 7016284745, 7210053531, 7403102765, 7595432451, 7787042593, 7977933196,
  8168104265, 8357555806, 8546287824, 8734300325, 8921593315, 9108166800, 9294020787, 9479155282, 9663570293, 9847265826,
  10030241889, 10212498489, 10394035633, 10574853330, 10754951587, 10934330412, 11112989813, 11290929799, 11468150377, 11644651555,
  11820433342, 11995495745, 12169838773, 12343462433, 12516366733, 12688551681, 12860017284, 13030763549, 13200790483, 13370098093,
  13538686385, 13706555364, 13873705036, 14040135406, 14205846479, 14370838258, 14535110746, 14698663946, 14861497859, 15023612486,
  15185007827, 15345683881, 15505640646, 15664878119, 15823396296, 15981195170, 16138274735, 16294634982, 16450275900, 16605197478,
  16759399702, 16912882556, 17065646025, 17217690091, 17369014735, 17519619938, 17669505679, 17818671938, 17967118693, 18114845922,
  18261853603, 18408141714, 18553710232, 18698559135, 18842688400, 18986098005, 19128787929, 19270758150, 19412008646, 19552539397,
  19692350383, 19831441585, 19969812984, 20107464563, 20244396304, 20380608191, 20516100210, 20650872346, 20784924586, 20918256919,
  21050869333, 21182761820, 21313934371, 21444386979, 21574119638, 21703132344, 21831425093, 21958997884, 22085850717, 22211983593,
  22337396514, 22462089485, 22586062511, 22709315599, 22831848758, 22953661998, 23074755331, 23195128770, 23314782329, 23433716025,
  23551929875, 23669423899, 23786198117, 23902252550, 24017587222, 24132202158, 24246097383, 24359272925, 24471728812, 24583465073,
  24694481739, 24804778841, 24914356412, 25023214486, 25131353097, 25238772280, 25345472072, 25451452509, 25556713628, 25661255468,
  25765078068, 25868181466, 25970565702, 26072230815, 26173176846, 26273403834, 26372911819, 26471700841, 26569770940, 26667122155,
  26763754524, 26859668087, 26954862881, 27049338943, 27143096309, 27236135015, 27328455094, 27420056580, 27510939504, 27601103896,
  27690549785, 27779277197, 27867286156, 27954576685, 28041148804, 28127002531, 28212137881, 28296554866, 28380253495, 28463233774,
  28545495706, 28627039290, 28707864521, 28787971390, 28867359883, 28946029983, 29023981667, 29101214907, 29177729671, 29253525919,
  29328603607, 29402962683, 29476603090, 29549524763, 29621727630, 29693211611, 29763976617, 29834022552, 29903349309, 29971956773,
  30039844817, 30107013303, 30173462083, 30239190996, 30304199867, 30368488507, 30432056712, 30494904262, 30557030919, 30618436462,
  30679120689, 30739083416, 30798324474, 30856843711, 30914640990, 30971716196, 31028069223, 31083699980, 31138608391, 31192794393,
  31246257939, 31298998993, 31351017532, 31402313547, 31452887040, 31502738025, 31551866526, 31600272580, 31647956233, 31694917542,
  31741156574, 31786673404, 31831468117, 31875540807, 31918891576, 31961520534, 32003427799, 32044613495, 32085077754, 32124820714,
  32163842520, 32202143322, 32239723277, 32276582545, 32312721292, 32348139688, 32382837907, 32416816127, 32450074530, 32482613306,
  32514432656, 32545532784, 32575913894, 32605576193, 32634519885, 32662745178, 32690252277, 32717041387, 32743112718, 32768466478,
  32793102873, 32817022107, 32840224380, 32862709890, 32884478831, 32905531395, 32925867769, 32945488137, 32964392676, 32982581560,
  33000054956, 33016813027, 33032855930, 33048183814, 33062796825, 33076695102, 33089878776, 33102347970, 33114102797, 33125143362,
  33135469759, 33145082074, 33153980381, 33162164743, 33169635211, 33176391825, 33182434613, 33187763589, 33192378754, 33196280096,
  33199467589, 33201941191, 33203700843, 33204746472, 33205077986, 33204695276, 33203598215, 33201786657, 33199260436, 33196019367,
  33192063242, 33187391832, 33182004885, 33175902126, 33169083255, 33161547946, 33153295848, 33144326580, 33134639734, 33124234873,
  33113111528, 33101269200, 33088707354, 33075425421, 33061422795, 33046698831, 33031252845, 33015084109, 32998191853, 32980575259,
  32962233462, 32943165546, 32923370539, 32902847412, 32881595077, 32859612380, 32836898098, 32813450935, 32789269517, 32764352385,
  32738697987, 32712304673, 32685170681, 32657294130, 32628673002, 32599305129, 32569188166, 32538319558, 32506701428, 32474335945,
  32441225156, 32407370947, 32372775251, 32337439964, 32301367665, 32264559573, 32227017514, 32188743277, 32149738614, 32110005240,
  32069544832, 32028359030, 31986449437, 31943817573, 31900464966, 31856393106, 31811603445, 31766097398, 31719876342, 31672941568,
  31625294376, 31576936030, 31527867753, 31478090731, 31427606061, 31376414851, 31324518170, 31271917048, 31218612475, 31164605402,
  31109896740, 31054487358, 30998378034, 30941569557, 30884062675, 30825858097, 30766956488, 30707358471, 30647065304, 30586078760,
  30524399203, 30462027070, 30398962636, 30335206134, 30270757869, 30205617982, 30139786568, 30073264407, 30006051495, 29938147780,
  29869553163, 29800267494, 29730290576, 29659622162, 29588262084, 29516209992, 29443465483, 29370028100, 29295897471, 29221073031,
  29145554157, 29069340314, 28992430765, 28914825156, 28836522775, 28757522699, 28677823943, 28597425457, 28516326127, 28434524932,
  28352020623, 28268811879, 28184897310, 28100275453, 28014944942, 27928904161, 27842151414, 27754684926, 27666503101, 27577604132,
  27487985724, 27397645909, 27306582533, 27214793172, 27122275620, 27029027224, 26935045625, 26840327910, 26744871351, 26648673019,
  26551729848, 26454038674, 26355596169, 26256398836, 26156443059, 26055725068, 25954240933, 25851986572, 25748957687, 25645149980,
  25540558763, 25435179137, 25329005983, 25222033947, 25114257422, 25005670539, 24896267138, 24786040757, 24674984605, 24563091624,
  24450354258, 24336764532, 24222314019, 24106993790, 23990794364, 23873705653, 23755716889, 23636816574, 23516992290, 23396230630,
  23274517045, 23151835637, 23028168920, 22903497453, 22777799392, 22651049826, 22523219059, 22394912643, 22266138501, 22136883254,
  22007127918, 21876880434, 21746137921, 21614991075, 21483265595, 21351041768, 21218316581, 21085086982, 20951349876, 20817102124,
  20682340545, 20547061912, 20411257050, 20274928547, 20138073035, 20000687096, 19862767263, 19724310017, 19585305595, 19445756570,
  19305659261, 19165009942, 19023804805, 18882033527, 18739698669, 18596796266, 18453322262, 18309272549, 18164642952, 18019429227,
  17873627059, 17727225133, 17580225922, 17432624888, 17284417412, 17135598795, 16986164254, 16836196696, 16685764499, 16534686325,
  16382971786, 16230600603, 16077567276, 15923881592, 15769522463, 15614484095, 15458855605, 15302535801, 15145518502, 14987797432,
  14829366154, 14670218111, 14510346627, 14349761999, 14188440064, 14026373701, 13863555594, 13699996298, 13535670133, 13370569308,
  13204704532, 13038048867, 12870651506, 12702465590, 12533462863, 12363634320, 12192970683, 12021462456, 11849120749, 11675914651,
  11501833881, 11326867897, 11151005820, 10974258960, 10796593304, 10617996996, 10438457847, 10257997598, 10076587100, 9894160970,
  9710759757, 9526356987, 9340915546, 9154461293, 8966934068, 8778369295, 8588692579, 8397925121, 8206038129, 8013010780,
  7818827165, 7623463010, 7426892837, 7229097750, 7030054114, 6829737429, 6628123971, 6425181429, 6220905767, 6015241654,
  5808157261, 5599619030, 5389591227, 5178035657, 4964912540, 4750178322, 4533787576, 4315690965, 4095847041, 3874183942,
  3650639868, 3425147791, 3197634190, 2968018375, 2736211920, 2502116264, 2265625847, 2026609574, 1784926481, 1540414464,
  1292883938, 1042112383, 787828137, 529699423, 267305774, 0]

private def eVec130 : List Nat :=
[0, 7234834, 14452213, 21651976, 28833962, 35998011, 43143963, 50271659, 57380943, 64471658,
  71543647, 78596757, 85630833, 92645722, 99641272, 106617332, 113573752, 120510383, 127427075, 134323683,
  141200058, 148056056, 154891531, 161706341, 168500341, 175273391, 182025349, 188756076, 195465432, 202153279,
  208819480, 215463899, 222086400, 228686849, 235265114, 241821060, 248354557, 254865475, 261353683, 267819053,
  274261458, 280680770, 287076865, 293449616, 299798901, 306124597, 312426581, 318704732, 324958932, 331189059,
  337394998, 343576629, 349733839, 355866510, 361974529, 368057783, 374116159, 380149546, 386157834, 392140914,
  398098676, 404031014, 409937820, 415818991, 421674420, 427504004, 433307641, 439085230, 444836668, 450561857,
  456260697, 461933092, 467578943, 473198156, 478790635, 484356286, 489895016, 495406733, 500891346, 506348764,
  511778899, 517181663, 522556967, 527904726, 533224853, 538517266, 543781879, 549018611, 554227379, 559408104,
  564560705, 569685104, 574781222, 579848983, 584888310, 589899130, 594881367, 599834949, 604759804, 609655861,
  614523049, 619361300, 624170546, 628950719, 633701753, 638423584, 643116147, 647779379, 652413218, 657017603,
  661592475, 666137773, 670653440, 675139418, 679595653, 684022088, 688418671, 692785347, 697122064, 701428773,
  705705423, 709951964, 714168350, 718354533, 722510466, 726636107, 730731409, 734796331, 738830830, 742834866,
  746808399, 750751389, 754663800, 758545593, 762396733, 766217185, 770006915, 773765890, 777494078, 781191449,
  784857971, 788493615, 792098355, 795672162, 799215011, 802726875, 806207731, 809657556, 813076327, 816464022,
  819820622, 823146106, 826440456, 829703655, 832935685, 836136530, 839306176, 842444609, 845551815, 848627782,
  851672500, 854685957, 857668144, 860619052, 863538674, 866427002, 869284032, 872109757, 874904173, 877667277,
  880399066, 883099539, 885768694, 888406532, 891013054, 893588260, 896132154, 898644739, 901126019, 903575999,
  905994684, 908382081, 910738197, 913063040, 915356620, 917618945, 919850027, 922049876, 924218505, 926355925,
  928462151, 930537197, 932581077, 934593807, 936575404, 938525885, 940445268, 942333570, 944190813, 946017014,
  947812196, 949576378, 951309585, 953011837, 954683159, 956323575, 957933109, 959511787, 961059634, 962576678,
  964062945, 965518465, 966943264, 968337373, 969700822, 971033640, 972335859, 973607511, 974848627, 976059242,
  977239390, 978389107, 979508431, 980597400, 981656054, 982684435, 983682583, 984650544, 985588360, 986496078,
  987373744, 988221405, 989039111, 989826912, 990584857, 991312999, 992011391, 992680085, 993319138, 993928603,
  994508538, 995059000, 995580047, 996071738, 996534133, 996967293, 997371279, 997746153, 998091978, 998408818,
  998696738, 998955802, 999186078, 999387630, 999560528, 999704838, 999820629, 999907970, 999966932, 999997585,
  1000000000, 999974248, 999920403, 999838535, 999728720, 999591031, 999425542, 999232327, 999011464, 998763026,
  998487091, 998183736, 997853037, 997495073, 997109920, 996697659, 996258368, 995792125, 995299011, 994779106,
  994232490, 993659244, 993059449, 992433187, 991780538, 991101586, 990396412, 989665099, 988907730, 988124389,
  987315158, 986480122, 985619363, 984732967, 983821018, 982883601, 981920800, 980932700, 979919386, 978880945,
  977817461, 976729021, 975615709, 974477613, 973314819, 972127412, 970915480, 969679109, 968418386, 967133397,
  965824230, 964490971, 963133708, 961752528, 960347519, 958918767, 957466360, 955990386, 954490932, 952968086,
  951421935, 949852568, 948260071, 946644533, 945006042, 943344684, 941660548, 939953722, 938224294, 936472351,
  934697980, 932901271, 931082310, 929241185, 927377983, 925492794, 923585703, 921656799, 919706169, 917733900,
  915740080, 913724796, 911688135, 909630185, 907551033, 905450765, 903329469, 901187231, 899024212, 896840573,
  894636472, 892412066, 890167512, 887902964, 885618576, 883314501, 880990891, 878647895, 876285663, 873904343,
  871504081, 869085024, 866647315, 864191098, 861716517, 859223711, 856712821, 854183987, 851637346, 849073035,
  846491190, 843891946, 841275437, 838641796, 835991155, 833323643, 830639392, 827938529, 825221183, 822487480,
  819737547, 816971507, 814189486, 811391605, 808577987, 805748753, 802904023, 800043917, 797168551, 794278045,
  791372514, 788452074, 785516840, 782566925, 779602442, 776623504, 773630222, 770622705, 767601064, 764565407,
  761515841, 758452475, 755375414, 752284763, 749180627, 746063110, 742932314, 739788342, 736631295, 733461274,
  730278378, 727082707, 723874359, 720653431, 717420020, 714174222, 710916132, 707645845, 704363455, 701069055,
  697762738, 694444594, 691114715, 687773191, 684420112, 681055566, 677679642, 674292428, 670894010, 667484474,
  664063906, 660632391, 657190012, 653736855, 650273000, 646798532, 643313531, 639818078, 636312254, 632796139,
  629269811, 625733350, 622186833, 618630337, 615063940, 611487717, 607901745, 604306097, 600700849, 597086075,
  593461847, 589828239, 586185322, 582533168, 578871848, 575201433, 571521993, 567833597, 564136313, 560430211,
  556715359, 552991822, 549259669, 545518966, 541769778, 538012170, 534246208, 530471956, 526689477, 522898834,
  519100091, 515293310, 511478553, 507655880, 503825354, 499987033, 496140979, 492294925, 488448871, 484602817,
  480756763, 476910709, 473064655, 469218601, 465372547, 461526493, 457680439, 453834385, 449988331, 446142277,
  442296223, 438450169, 434604115, 430758061, 426912007, 423065953, 419219899, 415373845, 411527791, 407681737,
  403835683, 399989629, 396143575, 392297521, 388451467, 384605413, 380759359, 376913305, 373067251, 369221197,
  365375143, 361529089, 357683035, 353836981, 349990927, 346144873, 342298819, 338452765, 334606711, 330760657,
  326914603, 323068549, 319222495, 315376441, 311530387, 307684333, 303838279, 299992225, 296146171, 292300117,
  288454063, 284608009, 280761955, 276915901, 273069847, 269223793, 265377739, 261531685, 257685631, 253839577,
  249993523, 246147469, 242301415, 238455361, 234609307, 230763253, 226917199, 223071145, 219225091, 215379037,
  211532983, 207686929, 203840875, 199994821, 196148767, 192302713, 188456659, 184610605, 180764551, 176918497,
  173072443, 169226389, 165380335, 161534281, 157688227, 153842173, 149996119, 146150065, 142304011, 138457957,
  134611903, 130765849, 126919795, 123073741, 119227687, 115381633, 111535579, 107689525, 103843471, 99997417,
  96151363, 92305309, 88459255, 84613201, 80767147, 76921093, 73075039, 69228985, 65382931, 61536877,
  57690823, 53844769, 49998715, 46152660, 42306605, 38460550, 34614495, 30768440, 26922385, 23076330,
  19230275, 15384220, 11538165, 7692110, 3846055, 0]

private def u130 : List Nat :=
[0, 218234206, 435748863, 652543969, 868619521, 1083975517, 1298611952, 1512528825, 1725726133, 1938203875,
  2149962046, 2361000645, 2571319671, 2780919121, 2989798995, 3197959290, 3405400005, 3612121139, 3818122693, 4023404664,
  4227967052, 4431809858, 4634933082, 4837336725, 5039020785, 5239985265, 5440230166, 5639755490, 5838561237, 6036647410,
  6234014011, 6430661043, 6626588509, 6821796411, 7016284753, 7210053539, 7403102773, 7595432460, 7787042602, 7977933205,
  8168104274, 8357555815, 8546287834, 8734300335, 8921593325, 9108166810, 9294020797, 9479155293, 9663570304, 9847265837,
  10030241900, 10212498500, 10394035645, 10574853342, 10754951599, 10934330424, 11112989825, 11290929812, 11468150390, 11644651568,
  11820433355, 11995495758, 12169838787, 12343462447, 12516366747, 12688551695, 12860017298, 13030763564, 13200790498, 13370098108,
  13538686400, 13706555379, 13873705051, 14040135422, 14205846495, 14370838274, 14535110762, 14698663962, 14861497876, 15023612503,
  15185007844, 15345683898, 15505640663, 15664878136, 15823396314, 15981195188, 16138274753, 16294635000, 16450275918, 16605197496,
  16759399721, 16912882575, 17065646044, 17217690110, 17369014754, 17519619957, 17669505699, 17818671958, 17967118713, 18114845942,
  18261853623, 18408141734, 18553710252, 18698559156, 18842688421, 18986098026, 19128787950, 19270758171, 19412008667, 19552539419,
  19692350405, 19831441607, 19969813006, 20107464585, 20244396326, 20380608213, 20516100233, 20650872369, 20784924609, 20918256942,
  21050869356, 21182761843, 21313934394, 21444387002, 21574119662, 21703132368, 21831425117, 21958997908, 22085850741, 22211983617,
  22337396538, 22462089510, 22586062536, 22709315624, 22831848783, 22953662023, 23074755356, 23195128795, 23314782354, 23433716050,
  23551929901, 23669423925, 23786198143, 23902252576, 24017587248, 24132202184, 24246097409, 24359272951, 24471728839, 24583465100,
  24694481766, 24804778868, 24914356439, 25023214513, 25131353124, 25238772307, 25345472099, 25451452536, 25556713656, 25661255496,
  25765078096, 25868181494, 25970565730, 26072230843, 26173176874, 26273403862, 26372911847, 26471700869, 26569770968, 26667122184,
  26763754553, 26859668116, 26954862910, 27049338972, 27143096338, 27236135044, 27328455123, 27420056609, 27510939533, 27601103925,
  27690549814, 27779277227, 27867286186, 27954576715, 28041148834, 28127002561, 28212137911, 28296554896, 28380253525, 28463233804,
  28545495736, 28627039320, 28707864551, 28787971420, 28867359913, 28946030014, 29023981698, 29101214938, 29177729702, 29253525950,
  29328603638, 29402962714, 29476603121, 29549524794, 29621727661, 29693211642, 29763976648, 29834022583, 29903349340, 29971956804,
  30039844848, 30107013334, 30173462114, 30239191027, 30304199899, 30368488539, 30432056744, 30494904294, 30557030951, 30618436494,
  30679120721, 30739083448, 30798324506, 30856843743, 30914641022, 30971716228, 31028069255, 31083700012, 31138608423, 31192794425,
  31246257971, 31298999025, 31351017564, 31402313579, 31452887072, 31502738057, 31551866558, 31600272612, 31647956265, 31694917574,
  31741156606, 31786673436, 31831468149, 31875540839, 31918891608, 31961520566, 32003427831, 32044613527, 32085077786, 32124820746,
  32163842552, 32202143354, 32239723309, 32276582577, 32312721324, 32348139720, 32382837939, 32416816159, 32450074562, 32482613338,
  32514432688, 32545532816, 32575913926, 32605576225, 32634519917, 32662745210, 32690252309, 32717041419, 32743112750, 32768466510,
  32793102905, 32817022139, 32840224412, 32862709922, 32884478863, 32905531427, 32925867801, 32945488169, 32964392708, 32982581592,
  33000054988, 33016813059, 33032855962, 33048183846, 33062796857, 33076695134, 33089878808, 33102348002, 33114102829, 33125143394,
  33135469791, 33145082106, 33153980413, 33162164775, 33169635243, 33176391857, 33182434645, 33187763621, 33192378786, 33196280128,
  33199467621, 33201941223, 33203700875, 33204746504, 33205078018, 33204695308, 33203598247, 33201786689, 33199260467, 33196019398,
  33192063273, 33187391863, 33182004916, 33175902157, 33169083286, 33161547977, 33153295879, 33144326611, 33134639765, 33124234904,
  33113111559, 33101269231, 33088707385, 33075425452, 33061422826, 33046698862, 33031252876, 33015084140, 32998191884, 32980575289,
  32962233492, 32943165576, 32923370569, 32902847442, 32881595107, 32859612410, 32836898128, 32813450965, 32789269547, 32764352415,
  32738698017, 32712304703, 32685170711, 32657294160, 32628673032, 32599305158, 32569188195, 32538319587, 32506701457, 32474335974,
  32441225185, 32407370976, 32372775280, 32337439993, 32301367694, 32264559602, 32227017543, 32188743306, 32149738643, 32110005268,
  32069544860, 32028359058, 31986449465, 31943817601, 31900464994, 31856393134, 31811603473, 31766097426, 31719876370, 31672941596,
  31625294404, 31576936058, 31527867780, 31478090758, 31427606088, 31376414878, 31324518197, 31271917075, 31218612502, 31164605429,
  31109896767, 31054487385, 30998378061, 30941569583, 30884062701, 30825858123, 30766956514, 30707358497, 30647065330, 30586078786,
  30524399229, 30462027096, 30398962662, 30335206160, 30270757894, 30205618007, 30139786593, 30073264432, 30006051520, 29938147805,
  29869553188, 29800267519, 29730290601, 29659622187, 29588262108, 29516210016, 29443465507, 29370028124, 29295897495, 29221073055,
  29145554181, 29069340338, 28992430789, 28914825180, 28836522798, 28757522722, 28677823966, 28597425480, 28516326150, 28434524955,
  28352020646, 28268811902, 28184897333, 28100275476, 28014944964, 27928904183, 27842151436, 27754684948, 27666503123, 27577604154,
  27487985746, 27397645931, 27306582555, 27214793193, 27122275641, 27029027245, 26935045646, 26840327931, 26744871372, 26648673040,
  26551729869, 26454038695, 26355596189, 26256398856, 26156443079, 26055725088, 25954240953, 25851986592, 25748957707, 25645150000,
  25540558782, 25435179156, 25329006002, 25222033966, 25114257441, 25005670558, 24896267157, 24786040776, 24674984624, 24563091642,
  24450354276, 24336764550, 24222314037, 24106993808, 23990794382, 23873705671, 23755716907, 23636816591, 23516992307, 23396230647,
  23274517062, 23151835654, 23028168937, 22903497470, 22777799409, 22651049842, 22523219075, 22394912659, 22266138517, 22136883270,
  22007127934, 21876880450, 21746137937, 21614991091, 21483265610, 21351041783, 21218316596, 21085086997, 20951349891, 20817102139,
  20682340560, 20547061927, 20411257064, 20274928561, 20138073049, 20000687110, 19862767277, 19724310031, 19585305609, 19445756584,
  19305659274, 19165009955, 19023804818, 18882033540, 18739698682, 18596796279, 18453322275, 18309272562, 18164642964, 18019429239,
  17873627071, 17727225145, 17580225934, 17432624900, 17284417424, 17135598807, 16986164265, 16836196707, 16685764510, 16534686336,
  16382971797, 16230600614, 16077567287, 15923881603, 15769522473, 15614484105, 15458855615, 15302535811, 15145518512, 14987797442,
  14829366164, 14670218121, 14510346636, 14349762008, 14188440073, 14026373710, 13863555603, 13699996307, 13535670142, 13370569317,
  13204704540, 13038048875, 12870651514, 12702465598, 12533462871, 12363634328, 12192970691, 12021462464, 11849120757, 11675914658,
  11501833888, 11326867904, 11151005827, 10974258967, 10796593311, 10617997003, 10438457854, 10257997604, 10076587106, 9894160976,
  9710759763, 9526356993, 9340915552, 9154461299, 8966934074, 8778369300, 8588692584, 8397925126, 8206038134, 8013010785,
  7818827170, 7623463015, 7426892842, 7229097754, 7030054118, 6829737433, 6628123975, 6425181433, 6220905771, 6015241658,
  5808157265, 5599619033, 5389591230, 5178035660, 4964912543, 4750178325, 4533787579, 4315690968, 4095847044, 3874183944,
  3650639870, 3425147793, 3197634192, 2968018377, 2736211922, 2502116266, 2265625849, 2026609575, 1784926482, 1540414465,
  1292883939, 1042112384, 787828138, 529699424, 267305775, 0]

private def c170_out : List Nat :=
[0, 184686897, 368767020, 552240327, 735106776, 917366327, 1099018940, 1280064578, 1460503203, 1640334779,
  1819559271, 1998176644, 2176186866, 2353589904, 2530385728, 2706574307, 2882155612, 3057129614, 3231496286, 3405255602,
  3578407535, 3750952061, 3922889155, 4094218794, 4264940955, 4435055615, 4604562754, 4773462350, 4941754383, 5109438833,
  5276515681, 5442984908, 5608846496, 5774100426, 5938746681, 6102785243, 6266216095, 6429039221, 6591254603, 6752862225,
  6913862070, 7074254122, 7234038364, 7393214779, 7551783350, 7709744061, 7867096895, 8023841833, 8179978859, 8335507953,
  8490429097, 8644742272, 8798447458, 8951544635, 9104033781, 9255914874, 9407187892, 9557852810, 9707909604, 9857358247,
  10006198713, 10154430973, 10302054998, 10449070756, 10595478215, 10741277340, 10886468096, 11031050445, 11175024347, 11318389760,
  11461146641, 11603294944, 11744834621, 11885765621, 12026087890, 12165801373, 12304906011, 12443401742, 12581288501, 12718566221,
  12855234829, 12991294250, 13126744406, 13261585213, 13395816584, 13529438428, 13662450649, 13794853146, 13926645813, 14057828539,
  14188401208, 14318363696, 14447715875, 14576457609, 14704588755, 14832109163, 14959018676, 15085317126, 15211004338, 15336080145,
  15460544391, 15584396930, 15707637631, 15830266369, 15952283030, 16073687508, 16194479705, 16314659531, 16434226905, 16553181755,
  16671524014, 16789253625, 16906370538, 17022874710, 17138766105, 17254044695, 17368710458, 17482763379, 17596203449, 17709030667,
  17821245036, 17932846567, 18043835275, 18154211183, 18263974321, 18373124722, 18481662426, 18589587478, 18696899928, 18803599830,
  18909687245, 19015162236, 19120024872, 19224275226, 19327913375, 19430939400, 19533353387, 19635155424, 19736345604, 19836924024,
  19936890783, 20036245985, 20134989736, 20233122145, 20330643324, 20427553390, 20523852460, 20619540654, 20714618095, 20809084906,
  20902941214, 20996187148, 21088822838, 21180848415, 21272264013, 21363069767, 21453265813, 21542852287, 21631829328, 21720197075,
  21807955667, 21895105244, 21981645947, 22067577917, 22152901294, 22237616219, 22321722833, 22405221277, 22488111690, 22570394211,
  22652068980, 22733136134, 22813595811, 22893448146, 22972693273, 23051331325, 23129362434, 23206786729, 23283604339, 23359815392,
  23435420020, 23510418353, 23584810517, 23658596636, 23731776830, 23804351216, 23876319908, 23947683015, 24018440645, 24088592903,
  24158139889, 24227081698, 24295418421, 24363150144, 24430276947, 24496798905, 24562716090, 24628028565, 24692736390, 24756839618,
  24820338296, 24883232464, 24945522158, 25007207405, 25068288227, 25128764641, 25188636655, 25247904269, 25306567477, 25364626262,
  25422080601, 25478930462, 25535175804, 25590816576, 25645852719, 25700284163, 25754110830, 25807332630, 25859949463, 25911961219,
  25963367777, 26014169004, 26064364756, 26113954876, 26162939193, 26211317526, 26259089679, 26306255443, 26352814594, 26398766895,
  26444112092, 26488849917, 26532980085, 26576502296, 26619416231, 26661721555, 26703417914, 26744504934, 26784982224, 26824849371,
  26864105942, 26902751482, 26940785513, 26978207534, 27015017020, 27051213420, 27086796155, 27121764620, 27156118180, 27189856170,
  27222977894, 27255482621, 27287369586, 27318637987, 27349286982, 27379315687, 27408723175, 27437508472, 27465670554, 27493208342,
  27520120699, 27546406426, 27572064254, 27597092838, 27621490750, 27645256465, 27668388352, 27690884646, 27712746805, 27733976267,
  27754574815, 27774544381, 27793886330, 27812602009, 27830692721, 27848159775, 27865004463, 27881228056, 27896831809, 27911816930,
  27926184636, 27939936124, 27953072573, 27965595144, 27977504952, 27988803066, 27999490591, 28009568667, 28019038306, 28027900473,
  28036156226, 28043806576, 28050852542, 28057295266, 28063135672, 28068374636, 28073013044, 28077051821, 28080491814, 28083333851,
  28085578741, 28087227274, 28088280219, 28088738357, 28088602448, 28087873203, 28086551313, 28084637480, 28082132387, 28079036758,
  28075351234, 28071076342, 28066212652, 28060760713, 28054721605, 28048095377, 28040882548, 28033083618, 28024699065, 28015729346,
  28006174898, 27996036135, 27985313451, 27974007184, 27962117683, 27949645277, 27936590272, 27922952953, 27908733581, 27893932360,
  27878549506, 27862585212, 27846039650, 27828912966, 27811205247, 27792916592, 27774047078, 27754596757, 27734565656, 27713953778,
  27692761101, 27670987577, 27648633092, 27625697547, 27602180818, 27578082753, 27553403174, 27528141876, 27502299142, 27475875657,
  27448871034, 27421284946, 27393116947, 27364366562, 27335033376, 27305116853, 27274616426, 27243532056, 27211863107, 27179608912,
  27146768771, 27113341949, 27079327677, 27044725153, 27009533638, 26973752256, 26937380094, 26900416202, 26862859698, 26824709552,
  26785964696, 26746624130, 26706686703, 26666151558, 26625017569, 26583283450, 26540947869, 26498009447, 26454466758, 26410318450,
  26365562996, 26320198817, 26274224283, 26227637708, 26180437483, 26132621808, 26084188824, 26035136612, 25985463390, 25935167216,
  25884245775, 25832697004, 25780518696, 25727708438, 25674263984, 25620182748, 25565462365, 25510100048, 25454093151, 25397438873,
  25340134307, 25282176470, 25223562253, 25164288416, 25104351625, 25043748428, 24982475249, 24920528392, 24857903993, 24794598186,
  24730606803, 24665925513, 24600549812, 24534475012, 24467696227, 24400208366, 24332006111, 24263083908, 24193435943, 24123056194,
  24051938249, 23980075370, 23907460463, 23834086043, 23759944192, 23685026517, 23609324093, 23532827424, 23455526296, 23377409722,
  23298465822, 23218681665, 23138043078, 23056534361, 22974137934, 22890833804, 22806597910, 22721974215, 22636960979, 22551618041,
  22465972647, 22379930376, 22293489424, 22206643704, 22119395640, 22031743373, 21943685022, 21855218688, 21766338063, 21677045598,
  21587339332, 21497217284, 21406677451, 21315713289, 21224318168, 21132499130, 21040263302, 20947590073, 20854472584, 20760927382,
  20666947576, 20572535705, 20477713458, 20382445060, 20286723367, 20190550871, 20093934999, 19996863546, 19899334082, 19801344139,
  19702891239, 19603972862, 19504591563, 19404744792, 19304424796, 19203628919, 19102359749, 19000614597, 18898401384, 18795706727,
  18692511640, 18588824061, 18484641107, 18380053470, 18274886848, 18169221523, 18063054480, 17956382664, 17849202976, 17741512275,
  17633307376, 17524585050, 17415336118, 17305563165, 17195262819, 17084431659, 16973066214, 16861162962, 16748712136, 16635716306,
  16522171786, 16408074846, 16293421675, 16178201947, 16062418216, 15946066515, 15829142783, 15711642908, 15593562711, 15474897943,
  15355644284, 15235790415, 15115338804, 14994284908, 14872624103, 14750351684, 14627462864, 14504040544, 14380153097, 14255619178,
  14130448395, 14004620462, 13878129873, 13750986409, 13623168976, 13494671774, 13365583913, 13235804194, 13105326429, 12974144335,
  12842251467, 12709641262, 12576307035, 12442259075, 12307473212, 12171942315, 12035659060, 11898633993, 11760841425, 11622273556,
  11482941085, 11342817063, 11201950674, 11060295048, 10917821918, 10774522267, 10630386806, 10485406027, 10339591027, 10192910882,
  10045355297, 9896913717, 9747575248, 9597351185, 9446207500, 9294132320, 9141113439, 8987172582, 8832280580, 8676372032,
  8519487466, 8361600389, 8202673664, 8042733128, 7881718597, 7719665470, 7556499325, 7392241336, 7226862682, 7060342509,
  6892664876, 6723805475, 6553738793, 6382445894, 6209903103, 6036085878, 5860970447, 5684524450, 5506743798, 5327573103,
  5146980476, 4964932291, 4781392744, 4596323561, 4409684878, 4221433047, 4031522540, 3839903906, 3646535572, 3451345534,
  3254271836, 3055247270, 2854198110, 2651043430, 2445694529, 2238052520, 2028011452, 1815439754, 1600195863, 1382116909,
  1161012284, 936658035, 708780352, 477043875, 241020976, 0]

private def c171_out : List Nat :=
[0, 182059452, 363520841, 544384160, 724649405, 904316571, 1083385655, 1261856653, 1439729564, 1617004385,
  1793681116, 1969759756, 2145240305, 2320122765, 2494407137, 2668093422, 2841181624, 3013671745, 3185563789, 3356857759,
  3527553661, 3697651498, 3867151276, 4036053001, 4204356678, 4372062313, 4539169912, 4705679482, 4871591029, 5036904560,
  5201620081, 5365737600, 5529257123, 5692178656, 5854502207, 6016227781, 6177355385, 6337885026, 6497816709, 6657150439,
  6815886222, 6974024062, 7131563964, 7288505932, 7444849968, 7600596075, 7755744255, 7910294510, 8064246839, 8217601242,
  8370357718, 8522516264, 8674076876, 8825039550, 8975404280, 9125171059, 9274339878, 9422910727, 9570883595, 9718258469,
  9865035334, 10011214174, 10156794971, 10301777704, 10446162351, 10589948888, 10733137288, 10875727522, 11017719559, 11159113365,
  11299908903, 11440106134, 11579705016, 11718705503, 11857107547, 11994911096, 12132116094, 12268722483, 12404730200, 12540139178,
  12674949347, 12809160631, 12942772951, 13075786222, 13208200354, 13340015254, 13471230820, 13601846948, 13731863525, 13861280433,
  13990097546, 14118314733, 14245931853, 14372948759, 14499365294, 14625181292, 14750396596, 14875011059, 14999024542, 15122436917,
  15245248068, 15367457887, 15489066275, 15610073140, 15730478398, 15850281973, 15969483797, 16088083809, 16206081954, 16323478186,
  16440272465, 16556464758, 16672055038, 16787043286, 16901429488, 17015213636, 17128395729, 17240975771, 17352953773, 17464329750,
  17575103723, 17685275719, 17794845771, 17903813916, 18012180198, 18119944663, 18227107364, 18333668358, 18439627705, 18544985470,
  18649741721, 18753896532, 18857449979, 18960402143, 19062753107, 19164502958, 19265651787, 19366199688, 19466146758, 19565493096,
  19664238806, 19762383992, 19859928761, 19956873226, 20053217499, 20148961694, 20244105928, 20338650319, 20432594986, 20525940052,
  20618685639, 20710831872, 20802378876, 20893326778, 20983675706, 21073425788, 21162577153, 21251129931, 21339084251, 21426440244,
  21513198041, 21599357772, 21684919567, 21769883556, 21854249869, 21938018635, 22021189983, 22103764040, 22185740932, 22267120786,
  22347903726, 22428089875, 22507679355, 22586672285, 22665068784, 22742868968, 22820072951, 22896680848, 22972692777, 23048108853,
  23122929189, 23197153894, 23270783072, 23343816826, 23416255255, 23488098452, 23559346511, 23629999521, 23700057566, 23769520725,
  23838389074, 23906662682, 23974341613, 24041425927, 24107915678, 24173810914, 24239111678, 24303818006, 24367929929, 24431447471,
  24494370649, 24556699474, 24618433952, 24679574081, 24740119853, 24800071251, 24859428251, 24918190820, 24976358917, 25033932492,
  25090911487, 25147295834, 25203085456, 25258280266, 25312880168, 25366885055, 25420294809, 25473109303, 25525328398, 25576951944,
  25627979779, 25678411728, 25728247605, 25777487210, 25826130329, 25874176736, 25921626191, 25968478438, 26014733207, 26060390213,
  26105449154, 26149909712, 26193771553, 26237034323, 26279697653, 26321761153, 26363224414, 26404087007, 26444348483, 26484008372,
  26523066180, 26561521390, 26599373461, 26636621827, 26673265894, 26709305042, 26744738622, 26779565954, 26813786328, 26847399000,
  26880403191, 26912798085, 26944582828, 26975756523, 27006318232, 27036266968, 27065601696, 27094321327, 27122424714, 27149910648,
  27176777851, 27203024971, 27228650572, 27253653124, 27278030989, 27301782400, 27324908762, 27347411463, 27369291872, 27390551699,
  27411192806, 27431216489, 27450624028, 27469416659, 27487595625, 27505162151, 27522117443, 27538462691, 27554199039, 27569327639,
  27583849626, 27597766115, 27611078204, 27623786947, 27635893351, 27647398460, 27658303353, 27668608982, 27678316253, 27687426165,
  27695939669, 27703857726, 27711181418, 27717911613, 27724049130, 27729594799, 27734549488, 27738913989, 27742689074, 27745875498,
  27748473996, 27750485284, 27751910089, 27752749119, 27753003031, 27752672465, 27751758071, 27750260479, 27748180363, 27745518314,
  27742274808, 27738450366, 27734045488, 27729061202, 27723497510, 27717354885, 27710633777, 27703334618, 27695457819, 27687003769,
  27677972836, 27668365369, 27658181659, 27647422012, 27636086711, 27624176019, 27611690176, 27598629401, 27584993854, 27570783708,
  27555999115, 27540640205, 27524707082, 27508199792, 27491118394, 27473462924, 27455233394, 27436429791, 27417052079, 27397100197,
  27376574059, 27355473513, 27333798423, 27311548626, 27288723934, 27265324132, 27241348979, 27216798720, 27191673998, 27165974391,
  27139699537, 27112848958, 27085422145, 27057418649, 27028837902, 26999679304, 26969942780, 26939627665, 26908733259, 26877258831,
  26845203617, 26812566818, 26779347601, 26745545198, 26711158705, 26676187180, 26640629645, 26604485188, 26567752754, 26530431247,
  26492519641, 26454016757, 26414921712, 26375233354, 26334950371, 26294071407, 26252595060, 26210519880, 26167844491, 26124567343,
  26080686835, 26036201315, 25991109076, 25945408487, 25899097727, 25852174918, 25804638120, 25756485532, 25707715193, 25658324771,
  25608312184, 25557675208, 25506411414, 25454518540, 25401993984, 25348835366, 25295039885, 25240604880, 25185527538, 25129804939,
  25073434088, 25016411866, 24958735021, 24900400211, 24841403974, 24781742725, 24721412761, 24660410212, 24598731206, 24536371570,
  24473326969, 24409592897, 24345164664, 24280037384, 24214205967, 24147665097, 24080409223, 24012432538, 23943729024, 23874292279,
  23804115575, 23733191831, 23661513575, 23589072907, 23515861454, 23441870314, 23367090016, 23291510376, 23215120442, 23137908373,
  23059861283, 22980965052, 22901204040, 22820560739, 22739015241, 22656543594, 22573685878, 22490440361, 22406805303, 22322840543,
  22238573326, 22153909232, 22068846458, 21983378915, 21897509029, 21811234940, 21724554767, 21637466611, 21549964163, 21462049875,
  21373721787, 21284977916, 21195816261, 21106230277, 21016213333, 20925772473, 20834914823, 20743619771, 20651880459, 20559713435,
  20467111806, 20374078112, 20280634043, 20186743823, 20092400308, 19997605990, 19902368296, 19806675021, 19710523735, 19613911969,
  19516837247, 19419297048, 19321293926, 19222825333, 19123883515, 19024465816, 18924574824, 18824207850, 18723372815, 18622056336,
  18520239427, 18417930026, 18315125250, 18211915791, 18108127346, 18003840198, 17899051333, 17793757694, 17687956184, 17581643661,
  17474816940, 17367472792, 17259602038, 17151207262, 17042285093, 16932832111, 16822844844, 16712319769, 16601247121, 16489629468,
  16377463125, 16264744363, 16151469370, 16037627819, 15923222266, 15808248742, 15692703188, 15576581491, 15459879471, 15342592881,
  15224717400, 15106241708, 14987168274, 14867492555, 14747209928, 14626315687, 14504805045, 14382760903, 14260251634, 14137095893,
  14013303288, 13888853533, 13763741122, 13637975836, 13511536581, 13384417557, 13256707874, 13128306333, 12999206746, 12869402830,
  12738888140, 12607656113, 12475700063, 12343030281, 12209622595, 12075469876, 11940564799, 11804917910, 11668503520, 11531313829,
  11393359535, 11254613691, 11115125480, 10974848031, 10833753079, 10691831606, 10549074323, 10405471722, 10261034900, 10115732932,
  9969555524, 9822492122, 9674531830, 9525685945, 9375920437, 9225223434, 9073582731, 8921020052, 8767506228, 8612975858,
  8457469470, 8300960570, 8143412023, 7984849665, 7825213311, 7664538361, 7502750393, 7339870581, 7175870105, 7010728110,
  6844428655, 6676947432, 6508258928, 6338344207, 6167179594, 5994740546, 5821003293, 5645935474, 5469533000, 5291740483,
  5112526033, 4931856026, 4749694656, 4566003651, 4380743146, 4193869493, 4005337164, 3815096707, 3623106550, 3429294690,
  3233599169, 3035952781, 2836281798, 2634505296, 2430534572, 2224270741, 2015607851, 1804414331, 1590548618, 1373847842,
  1154121395, 931145323, 704645818, 474287519, 239642798, 0]

private def c172_m0 : List Nat :=
[0, 180128761, 359665677, 538610767, 716964050, 894725547, 1071895278, 1248473265, 1424459529, 1599854092,
  1774656977, 1948868206, 2122487802, 2295515789, 2467952191, 2639797032, 2811050337, 2981712130, 3151782436, 3321261280,
  3490148687, 3658444683, 3826149293, 3993262542, 4159784456, 4325715060, 4491054379, 4655802438, 4819959263, 4983524878,
  5146499308, 5308882577, 5470674710, 5631875730, 5792485661, 5952504525, 6111932345, 6270769143, 6429014940, 6586669757,
  6743733613, 6900206528, 7056088521, 7211379609, 7366079808, 7520189135, 7673707604, 7826635229, 7978972022, 8130717994,
  8281873155, 8432437514, 8582411078, 8731793852, 8880585841, 9028787047, 9176397471, 9323417111, 9469845965, 9615684027,
  9760931291, 9905587747, 10049653383, 10193128186, 10336012139, 10478305223, 10620007416, 10761118694, 10901639030, 11041568394,
  11180906751, 11319654065, 11457810296, 11595375400, 11732349329, 11868732031, 12004523451, 12139723530, 12274332202, 12408349399,
  12541775048, 12674609069, 12806851379, 12938501887, 13069560498, 13200027111, 13329901617, 13459183902, 13587873844, 13715971312,
  13843476169, 13970388269, 14096707455, 14222433580, 14347566506, 14472106103, 14596052249, 14719404833, 14842163755, 14964328923,
  15085900252, 15206877666, 15327261094, 15447050474, 15566245750, 15684846874, 15802853803, 15920266503, 16037084944, 16153309104,
  16268938967, 16383974523, 16498415767, 16612262701, 16725515331, 16838173670, 16950237735, 17061707549, 17172583140, 17282864541,
  17392551791, 17501644933, 17610144015, 17718049089, 17825360212, 17932077443, 18038200848, 18143730494, 18248666453, 18353008801,
  18456757616, 18559912980, 18662474979, 18764443701, 18865819238, 18966601684, 19066791136, 19166387694, 19265391460, 19363802539,
  19461621037, 19558847065, 19655480733, 19751522155, 19846971444, 19941828716, 20036094089, 20129767681, 20222849612, 20315340004,
  20407238978, 20498546657, 20589263164, 20679388624, 20768923161, 20857866900, 20946219966, 21033982484, 21121154578, 21207736374,
  21293727996, 21379129569, 21463941215, 21548163057, 21631795217, 21714837816, 21797290973, 21879154808, 21960429437, 22041114976,
  22121211538, 22200719236, 22279638180, 22357968478, 22435710235, 22512863559, 22589428558, 22665405340, 22740794007, 22815594659,
  22889807393, 22963432301, 23036469472, 23108918991, 23180780941, 23252055402, 23322742448, 23392842149, 23462354569, 23531279768,
  23599617800, 23667368714, 23734532555, 23801109359, 23867099159, 23932501981, 23997317845, 24061546763, 24125188743, 24188243785,
  24250711884, 24312593027, 24373887195, 24434594360, 24494714487, 24554247532, 24613193443, 24671552159, 24729323611, 24786507720,
  24843104397, 24899113545, 24954535057, 25009368814, 25063614687, 25117272539, 25170342220, 25222823568, 25274716410, 25326020561,
  25376735823, 25426861985, 25476398824, 25525346102, 25573703568, 25621470956, 25668647985, 25715234360, 25761229768, 25806633882,
  25851446356, 25895666828, 25939294917, 25982330224, 26024772330, 26066620797, 26107875167, 26148534959, 26188599671, 26228068777,
  26266941727, 26305217947, 26342896834, 26379977760, 26416460068, 26452343071, 26487626051, 26522308256, 26556388901, 26589867164,
  26622742184, 26655013059, 26686678845, 26717738551, 26748191136, 26778035508, 26807270517, 26835894950, 26863907529, 26891306899,
  26918091623, 26944260172, 26969810910, 26994742072, 27019055026, 27042751121, 27065831689, 27088298044, 27110151840, 27131394880,
  27152028407, 27172053647, 27191471784, 27210284008, 27228491491, 27246095389, 27263096839, 27279496934, 27295296777, 27310497451,
  27325100023, 27339105541, 27352515010, 27365329389, 27377549673, 27389176893, 27400211955, 27410655718, 27420509133, 27429773105,
  27438448550, 27446536504, 27454037788, 27460953177, 27467283457, 27473029452, 27478191911, 27482771563, 27486769119, 27490185272,
  27493020696, 27495276076, 27496952078, 27498049319, 27498568398, 27498509924, 27497874487, 27496662721, 27494875177, 27492512294,
  27489574553, 27486062416, 27481976870, 27477317882, 27472085887, 27466281300, 27459904515, 27452955906, 27445435826, 27437344608,
  27428682565, 27419449954, 27409647045, 27399274088, 27388331310, 27376818919, 27364737099, 27352085978, 27338865696, 27325076373,
  27310718106, 27295790968, 27280294973, 27264230149, 27247596500, 27230394009, 27212622633, 27194282305, 27175372935, 27155894407,
  27135846540, 27115229170, 27094042106, 27072285131, 27049958003, 27027060453, 27003592696, 26979555343, 26954947947, 26929770119,
  26904021355, 26877701122, 26850808947, 26823344236, 26795306366, 26766695236, 26737510155, 26707750402, 26677415224, 26646503833,
  26615015409, 26582949098, 26550304109, 26517079517, 26483274360, 26448887640, 26413918424, 26378365637, 26342228165, 26305504961,
  26268194828, 26230296863, 26191809895, 26152732596, 26113063592, 26072801464, 26031944746, 25990492045, 25948441795, 25905792381,
  25862542136, 25818689338, 25774232342, 25729169313, 25683498360, 25637217530, 25590325009, 25542818823, 25494696630, 25445956337,
  25396595709, 25346612308, 25296003860, 25244767756, 25192901606, 25140402602, 25087268076, 25033495207, 24979081069, 24924022662,
  24868316860, 24811960408, 24754949961, 24697282053, 24638953097, 24579959390, 24520297060, 24459962234, 24398950741, 24337258248,
  24274880252, 24211812068, 24148048815, 24083585409, 24018416542, 23952536672, 23885940002, 23818620526, 23750571856, 23681787280,
  23612259734, 23541981766, 23470945499, 23399142583, 23326564144, 23253200743, 23179042231, 23104077694, 23028295336, 22951682320,
  22874224583, 22795906550, 22716710789, 22636617481, 22555602786, 22474203727, 22392418598, 22310245668, 22227683197, 22144791024,
  22061596395, 21978004889, 21894014703, 21809619748, 21724822449, 21639620947, 21554013362, 21467997793, 21381567933, 21294726233,
  21207470732, 21119799449, 21031710382, 20943196985, 20854252629, 20764884356, 20675099293, 20584876829, 20494210105, 20403115668,
  20311586627, 20219625521, 20127254039, 20034436406, 19941165478, 19847443747, 19753278640, 19658657952, 19563579253, 19468040075,
  19372037940, 19275570328, 19178639794, 19081243788, 18983374557, 18885029445, 18786211040, 18686916654, 18587154206, 18486910315,
  18386165993, 18284929180, 18183196991, 18081060120, 17978344263, 17875129703, 17771413425, 17667192374, 17562463451, 17457223515,
  17351469381, 17245197820, 17138399653, 17031077465, 16923227884, 16814847489, 16705932810, 16596480323, 16486480262, 16375935197,
  16264841442, 16153195268, 16040992862, 15928223899, 15814890934, 15700989998, 15586517032, 15471467923, 15355838491, 15239624488,
  15122821594, 15005418490, 14887417644, 14768814513, 14649604473, 14529782819, 14409344764, 14288373209, 14166936527, 14044853374,
  13922133356, 13798756188, 13674716364, 13550023666, 13424656998, 13298610561, 13171973465, 13044644511, 12916617511, 12787886182,
  12658444079, 12528284639, 12397401177, 12265803982, 12133468884, 12000388753, 11866556263, 11731981961, 11596640158, 11460523054,
  11323641348, 11185968092, 11047552468, 10908347607, 10768325242, 10627476356, 10485791661, 10343261647, 10199897412, 10055668032,
  9910563212, 9764572397, 9617684693, 9469911396, 9321218476, 9171594061, 9021025945, 8869535853, 8717094617, 8563636834,
  8409203033, 8253766721, 8097290761, 7939800990, 7781237224, 7621634862, 7460919482, 7299112258, 7136184369, 6972114962,
  6806888094, 6640479459, 6472863542, 6304021408, 6133929382, 5962562922, 5789898256, 5615903024, 5440573137, 5263853208,
  5085711346, 4906113927, 4725025145, 4542406728, 4358218810, 4172417744, 3984958002, 3795790133, 3604872564, 3412133291,
  3217510358, 3020936557, 2822338162, 2621634247, 2418736111, 2213544867, 2005954565, 1795833632, 1583040506, 1367412318,
  1148758458, 926854974, 701428056, 472142344, 238570210, 0]

private def c172_out : List Nat :=
[0, 180122450, 359653075, 538591895, 716938929, 894694197, 1071857721, 1248429521, 1424409619, 1599798038,
  1774594799, 1948799926, 2122413442, 2295435371, 2467865737, 2639704564, 2810951876, 2981607698, 3151672055, 3321144973,
  3490026476, 3658316590, 3826015341, 3993122754, 4159638854, 4325563667, 4490897218, 4655639533, 4819790636, 4983350553,
  5146319308, 5308696926, 5470483431, 5631678847, 5792283197, 5952296504, 6111718791, 6270550079, 6428790391, 6586439746,
  6743498165, 6899965668, 7055842272, 7211127996, 7365822856, 7519926868, 7673440047, 7826362406, 7978693958, 8130434714,
  8281584684, 8432143877, 8582112300, 8731489959, 8880276858, 9028472999, 9176078383, 9323093009, 9469516874, 9615349973,
  9760592299, 9905243842, 10049304592, 10192774534, 10335653652, 10477941927, 10619639338, 10760745860, 10901261465, 11041186124,
  11180519803, 11319262465, 11457414070, 11594974574, 11731943930, 11868322086, 12004108986, 12139304571, 12273908777, 12407921534,
  12541342769, 12674172404, 12806410354, 12938056529, 13069110834, 13199573168, 13329443422, 13458721482, 13587407226, 13715500523,
  13843001236, 13969909219, 14096224316, 14221946379, 14347075270, 14471610859, 14595553025, 14718901656, 14841656653, 14963817923,
  15085385382, 15206358953, 15326738566, 15446524158, 15565715674, 15684313065, 15802316289, 15919725312, 16036540104, 16152760643,
  16268386912, 16383418902, 16497856608, 16611700031, 16724949178, 16837604062, 16949664700, 17061131114, 17172003333, 17282281390,
  17391965324, 17501055178, 17609550999, 17717452840, 17824760757, 17931474811, 18037595066, 18143121590, 18248054455, 18352393737,
  18456139514, 18559291868, 18661850885, 18763816653, 18865189263, 18965968809, 19066155389, 19165749103, 19264750053, 19363158343,
  19460974080, 19558197375, 19654828338, 19750867082, 19846313721, 19941168371, 20035431149, 20129102174, 20222181566, 20314669446,
  20406565935, 20497871157, 20588585235, 20678708293, 20768240455, 20857181847, 20945532593, 21033292818, 21120462648, 21207042207,
  21293031619, 21378431009, 21463240499, 21547460213, 21631090272, 21714130797, 21796581907, 21878443722, 21959716358, 22040399931,
  22120494554, 22200000340, 22278917399, 22357245839, 22434985765, 22512137284, 22588700506, 22664675537, 22740062480, 22814861435,
  22889072498, 22962695762, 23035731316, 23108179244, 23180039630, 23251312553, 23321998087, 23392096302, 23461607263, 23530531029,
  23598867655, 23666617189, 23733779676, 23800355153, 23866343651, 23931745197, 23996559811, 24060787506, 24124428288, 24187482158,
  24249949111, 24311829134, 24373122207, 24433828304, 24493947388, 24553479415, 24612424334, 24670782084, 24728552595, 24785735788,
  24842331575, 24898339858, 24953760530, 25008593472, 25062838556, 25116495643, 25169564584, 25222045217, 25273937369, 25325240855,
  25375955477, 25426081024, 25475617272, 25524563984, 25572920909, 25620687780, 25667864317, 25714450224, 25760445189, 25805848884,
  25850660964, 25894881066, 25938508809, 25981543794, 26023985603, 26065833797, 26107087917, 26147747483, 26187811993, 26227280921,
  26266153717, 26304429806, 26342108586, 26379189429, 26415671677, 26451554644, 26486837611, 26521519827, 26555600506, 26589078826,
  26621953926, 26654224905, 26685890817, 26716950672, 26747403430, 26777247998, 26806483225, 26835107899, 26863120741, 26890520397,
  26917305430, 26943474311, 26969025403, 26993956942, 27018270295, 27041966811, 27065047822, 27087514642, 27109368925, 27130612473,
  27151246530, 27171272322, 27190691031, 27209503849, 27227711947, 27245316481, 27262318587, 27278719360, 27294519901, 27309721294,
  27324324605, 27338330882, 27351741130, 27364556308, 27376777411, 27388405470, 27399441390, 27409886030, 27419740342, 27429005231,
  27437681612, 27445770520, 27453272777, 27460189159, 27466520451, 27472267476, 27477430983, 27482011702, 27486010343, 27489427599,
  27492264145, 27494520664, 27496197823, 27497296239, 27497816510, 27497759246, 27497125037, 27495914516, 27494128235, 27491766631,
  27488830186, 27485319363, 27481235147, 27476577507, 27471346876, 27465543669, 27459168281, 27452221085, 27444702435, 27436612663,
  27427952082, 27418720948, 27408919533, 27398548085, 27387606833, 27376095983, 27364015720, 27351366171, 27338147477, 27324359757,
  27310003107, 27295077602, 27279583255, 27263520093, 27246888122, 27229687323, 27211917654, 27193579048, 27174671414, 27155194636,
  27135148534, 27114532943, 27093347672, 27071592505, 27049267199, 27026371485, 27002905577, 26978870087, 26954264567, 26929088629,
  26903341769, 26877023453, 26850133208, 26822670441, 26794634528, 26766025368, 26736842270, 26707084514, 26676751345, 26645841976,
  26614355587, 26582291323, 26549648394, 26516425875, 26482622803, 26448238180, 26413271074, 26377720409, 26341585071, 26304864013,
  26267556039, 26229660244, 26191175458, 26152100353, 26112433555, 26072173644, 26031319155, 25989868694, 25947820696, 25905173546,
  25861925575, 25818075063, 25773620364, 25728559644, 25682891010, 25636612510, 25589722330, 25542218496, 25494098666, 25445360747,
  25396002503, 25346021497, 25295415455, 25244181767, 25192318043, 25139821476, 25086689397, 25032918985, 24978507315, 24923451386,
  24867748072, 24811394119, 24754386180, 24696720790, 24638394362, 24579403192, 24519743409, 24459411141, 24398402215, 24336712299,
  24274336889, 24211271300, 24147510652, 24083049860, 24017883616, 23952006379, 23885412351, 23818095527, 23750049517, 23681267610,
  23611742742, 23541467462, 23470433891, 23398633680, 23326057955, 23252697277, 23178541496, 23103579699, 23027800089, 22951189830,
  22873734858, 22795419599, 22716226620, 22636136103, 22555124207, 22473727946, 22391945616, 22309775485, 22227215813, 22144326439,
  22061134609, 21977545901, 21893558513, 21809166357, 21724371857, 21639173154, 21553568367, 21467555597, 21381128535, 21294289633,
  21207036931, 21119368446, 21031282177, 20942771579, 20853830022, 20764464548, 20674682284, 20584462619, 20493798694, 20402707056,
  20311180814, 20219222506, 20126853823, 20034038989, 19940770860, 19847051928, 19752889620, 19658271731, 19563195831, 19467659452,
  19371660116, 19275195303, 19178267567, 19080874360, 18983007928, 18884665615, 18785850009, 18686558421, 18586798772, 18486557679,
  18385816156, 18284582141, 18182852751, 18080718678, 17978005619, 17874793858, 17771080379, 17666862127, 17562136003, 17456898866,
  17351147531, 17244878769, 17138083401, 17030764012, 16922917230, 16814539634, 16705627753, 16596178065, 16486180803, 16375638536,
  16264547579, 16152904203, 16040704596, 15927938431, 15814608264, 15700710127, 15586239959, 15471193648, 15355567015, 15239355811,
  15122555716, 15005155410, 14887157363, 14768557031, 14649349790, 14529530935, 14409095679, 14288126923, 14166693040, 14044612685,
  13921895466, 13798521097, 13674484072, 13549794172, 13424430303, 13298386665, 13171752368, 13044426213, 12916402012, 12787673482,
  12658234178, 12528077537, 12397196873, 12265602477, 12133270178, 12000192845, 11866363154, 11731791651, 11596452647, 11460338342,
  11323459434, 11185788976, 11047376151, 10908174088, 10768154522, 10627308435, 10485626538, 10343099323, 10199737887, 10055511306,
  9910409285, 9764421269, 9617536363, 9469765864, 9321075742, 9171454125, 9020888808, 8869401515, 8716963077, 8563508093,
  8409077091, 8253643578, 8097170417, 7939683445, 7781122477, 7621522913, 7460810332, 7299005906, 7136080816, 6972014207,
  6806790138, 6640384301, 6472771183, 6303931848, 6133842621, 5962478959, 5789817092, 5615824659, 5440497571, 5263780440,
  5085641377, 4906046756, 4724960773, 4542345154, 4358160035, 4172361768, 3984904825, 3795739755, 3604824985, 3412088511,
  3217468377, 3020897375, 2822301779, 2621600663, 2418705326, 2213516881, 2005929377, 1795811243, 1583020916, 1367395526,
  1148744465, 926843779, 701419660, 472136747, 238567412, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 605 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 475 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102433224 103227280 1000000 tailC_130_1024 475 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 327174358662 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    327174358662 * 794056 ^ 100 ≤ 32 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 32 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 605, (runPrimalTours 605 130 1024 100 (gsInitList180 605)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 605) (b := 130) (epsP := 1024) (s_sub_b := 475) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102433224) (bp := 103227280) (p := 794056) (q := 1000000)
    (D := 1000000000) (A := 327174358662) (B := 32) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 605 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 435) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 605 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 434) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 605 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 433) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 605 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 433) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 605 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 605 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 605 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 605 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 605 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 605 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 605 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 605 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 180121789 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 605 W14_D_FIN W14_EPS_172 (runCone 605 w14OuterCone c172_out) = 180121789 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 180121789 D24 (2144449 * 2144449) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 605 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 605 605 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 605 605 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 605, (gsSchedUQ24_180 605 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 605 w14OuterStages = (runPrimalTours 605 172 W14_EPS_172 19 (runPrimalTours 605 171 W14_EPS_172 3 (runPrimalTours 605 170 W14_EPS_172 7 (runPrimalTours 605 130 W14_EPS_PRE 100 (gsInitList180 605))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 605 w14OuterStages = (runPrimalTours 605 172 44000 19 (runPrimalTours 605 171 44000 3 (runPrimalTours 605 170 44000 7 (runPrimalTours 605 130 1024 100 (gsInitList180 605))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 605, (runPrimalTours 605 170 44000 7 (runPrimalTours 605 130 1024 100 (gsInitList180 605))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 605, (runPrimalTours 605 171 44000 3 (runPrimalTours 605 170 44000 7 (runPrimalTours 605 130 1024 100 (gsInitList180 605)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 605 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 605) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 605) (le_refl 605)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 605) (le_refl 605)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 180121789 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 605 W14_D_FIN W14_EPS_172
            (runCone 605 w14OuterCone (gsSchedUQ24_180 605 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 605 W14_D_FIN W14_EPS_172 (runCone 605 w14OuterCone c172_out) := hmono_n
      _ = 180121789 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((180121789 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2144449 * 2144449 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
