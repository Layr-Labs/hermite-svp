import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 561` Hermite Multiplier (`gamma = 1460512 / 10000 = 146.051200`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x4 -> 170x2 -> 171x3 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `167232978` (`gamma_exact = 146.047385 <= 146.051200`).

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
def W14_GAMMA_NUM : Nat := 1460512
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 4 W14_EPS_172
  , .primal 170 2 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1414497280, 2823942784, 4228336512, 5627678464, 7021968640, 8411207040, 9795393664, 11174528512, 12548611584,
  13917642880, 15281622400, 16640550144, 17994426112, 19343250304, 20687022720, 22025743360, 23359412224, 24688029312, 26011594624,
  27330108160, 28643569920, 29951979904, 31255338112, 32553644544, 33846899200, 35135102080, 36418253184, 37696352512, 38969400064,
  40237395840, 41500339840, 42758232064, 44011072512, 45258861184, 46501598080, 47739283200, 48971916544, 50199498112, 51422027904,
  52639505920, 53851932160, 55059306624, 56261629312, 57458900224, 58651119360, 59838286720, 61020402304, 62197466112, 63369478144,
  64536438400, 65698346880, 66855203584, 68007008512, 69153761664, 70295463040, 71432112640, 72563710464, 73690256512, 74811750784,
  75928193280, 77039584000, 78145922944, 79247210112, 80343445504, 81434629120, 82520760960, 83601841024, 84677869312, 85748845824,
  86814770560, 87875643520, 88931464704, 89982234112, 91027951744, 92068617600, 93104231680, 94134793984, 95160304512, 96180763264,
  97196170240, 98206525440, 99211828864, 100212080512, 101207280384, 102197428480, 103182524800, 104162569344, 105137562112, 106107503104,
  107072392320, 108032229760, 108987015424, 109936749312, 110881431424, 111821061760, 112755640320, 113685167104, 114609642112, 115529065344,
  116443436800, 117352756480, 118257024384, 119156240512, 120050404864, 120939517440, 121823578240, 122702587264, 123576544512, 124445449984,
  125309303680, 126168105600, 127021855744, 127870554112, 128714200704, 129552795520, 130386338560, 131214829824, 132038269312, 132856657024,
  133669992960, 134478277120, 135281509504, 136079690112, 136872818944, 137660896000, 138443921280, 139221894784, 139994816512, 140762686464,
  141525504640, 142283271040, 143035985664, 143783648512, 144526259584, 145263818880, 145996326400, 146723782144, 147446186112, 148163538304,
  148875838720, 149583087360, 150285284224, 150982429312, 151674522624, 152361564160, 153043553920, 153720491904, 154392378112, 155059212544,
  155720995200, 156377726080, 157029405184, 157676032512, 158317608064, 158954131840, 159585603840, 160212024064, 160833392512, 161449709184,
  162060974080, 162667187200, 163268348544, 163864458112, 164455515904, 165041521920, 165622476160, 166198378624, 166769229312, 167335028224,
  167895775360, 168451470720, 169002114304, 169547706112, 170088246144, 170623734400, 171154170880, 171679555584, 172199888512, 172715169664,
  173225399040, 173730576640, 174230702464, 174725776512, 175215798784, 175700769280, 176180688000, 176655554944, 177125370112, 177590133504,
  178049845120, 178504504960, 178954113024, 179398669312, 179838173824, 180272626560, 180702027520, 181126376704, 181545674112, 181959919744,
  182369113600, 182773255680, 183172345984, 183566384512, 183955371264, 184339306240, 184718189440, 185092020864, 185460800512, 185824528384,
  186183204480, 186536828800, 186885401344, 187228922112, 187567391104, 187900808320, 188229173760, 188552487424, 188870749312, 189183959424,
  189492117760, 189795224320, 190093279104, 190386282112, 190674233344, 190957132800, 191234980480, 191507776384, 191775520512, 192038212864,
  192295853440, 192548442240, 192795979264, 193038464512, 193275897984, 193508279680, 193735609600, 193957887744, 194175114112, 194387288704,
  194594411520, 194796482560, 194993501824, 195185469312, 195372385024, 195554248960, 195731061120, 195902821504, 196069530112, 196231186944,
  196387792000, 196539345280, 196685846784, 196827296512, 196963694464, 197095040640, 197221335040, 197342577664, 197458768512, 197569907584,
  197675994880, 197777030400, 197873014144, 197963946112, 198049826304, 198130654720, 198206431360, 198277156224, 198342829312, 198403450624,
  198459020160, 198509537920, 198555003904, 198595418112, 198630780544, 198661091200, 198686350080, 198706557184, 198721712512, 198731816064,
  198736867840, 198736867840, 198731816064, 198721712512, 198706557184, 198686350080, 198661091200, 198630780544, 198595418112, 198555003904,
  198509537920, 198459020160, 198403450624, 198342829312, 198277156224, 198206431360, 198130654720, 198049826304, 197963946112, 197873014144,
  197777030400, 197675994880, 197569907584, 197458768512, 197342577664, 197221335040, 197095040640, 196963694464, 196827296512, 196685846784,
  196539345280, 196387792000, 196231186944, 196069530112, 195902821504, 195731061120, 195554248960, 195372385024, 195185469312, 194993501824,
  194796482560, 194594411520, 194387288704, 194175114112, 193957887744, 193735609600, 193508279680, 193275897984, 193038464512, 192795979264,
  192548442240, 192295853440, 192038212864, 191775520512, 191507776384, 191234980480, 190957132800, 190674233344, 190386282112, 190093279104,
  189795224320, 189492117760, 189183959424, 188870749312, 188552487424, 188229173760, 187900808320, 187567391104, 187228922112, 186885401344,
  186536828800, 186183204480, 185824528384, 185460800512, 185092020864, 184718189440, 184339306240, 183955371264, 183566384512, 183172345984,
  182773255680, 182369113600, 181959919744, 181545674112, 181126376704, 180702027520, 180272626560, 179838173824, 179398669312, 178954113024,
  178504504960, 178049845120, 177590133504, 177125370112, 176655554944, 176180688000, 175700769280, 175215798784, 174725776512, 174230702464,
  173730576640, 173225399040, 172715169664, 172199888512, 171679555584, 171154170880, 170623734400, 170088246144, 169547706112, 169002114304,
  168451470720, 167895775360, 167335028224, 166769229312, 166198378624, 165622476160, 165041521920, 164455515904, 163864458112, 163268348544,
  162667187200, 162060974080, 161449709184, 160833392512, 160212024064, 159585603840, 158954131840, 158317608064, 157676032512, 157029405184,
  156377726080, 155720995200, 155059212544, 154392378112, 153720491904, 153043553920, 152361564160, 151674522624, 150982429312, 150285284224,
  149583087360, 148875838720, 148163538304, 147446186112, 146723782144, 145996326400, 145263818880, 144526259584, 143783648512, 143035985664,
  142283271040, 141525504640, 140762686464, 139994816512, 139221894784, 138443921280, 137660896000, 136872818944, 136079690112, 135281509504,
  134478277120, 133669992960, 132856657024, 132038269312, 131214829824, 130386338560, 129552795520, 128714200704, 127870554112, 127021855744,
  126168105600, 125309303680, 124445449984, 123576544512, 122702587264, 121823578240, 120939517440, 120050404864, 119156240512, 118257024384,
  117352756480, 116443436800, 115529065344, 114609642112, 113685167104, 112755640320, 111821061760, 110881431424, 109936749312, 108987015424,
  108032229760, 107072392320, 106107503104, 105137562112, 104162569344, 103182524800, 102197428480, 101207280384, 100212080512, 99211828864,
  98206525440, 97196170240, 96180763264, 95160304512, 94134793984, 93104231680, 92068617600, 91027951744, 89982234112, 88931464704,
  87875643520, 86814770560, 85748845824, 84677869312, 83601841024, 82520760960, 81434629120, 80343445504, 79247210112, 78145922944,
  77039584000, 75928193280, 74811750784, 73690256512, 72563710464, 71432112640, 70295463040, 69153761664, 68007008512, 66855203584,
  65698346880, 64536438400, 63369478144, 62197466112, 61020402304, 59838286720, 58651119360, 57458900224, 56261629312, 55059306624,
  53851932160, 52639505920, 51422027904, 50199498112, 48971916544, 47739283200, 46501598080, 45258861184, 44011072512, 42758232064,
  41500339840, 40237395840, 38969400064, 37696352512, 36418253184, 35135102080, 33846899200, 32553644544, 31255338112, 29951979904,
  28643569920, 27330108160, 26011594624, 24688029312, 23359412224, 22025743360, 20687022720, 19343250304, 17994426112, 16640550144,
  15281622400, 13917642880, 12548611584, 11174528512, 9795393664, 8411207040, 7021968640, 5627678464, 4228336512, 2823942784,
  1414497280, 0]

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
[0, 202476503, 404233508, 605271022, 805589051, 1005187602, 1204066683, 1402226301, 1599666464, 1796387179,
  1992388455, 2187670299, 2382232719, 2576075723, 2769199319, 2961603516, 3153288321, 3344253743, 3534499789, 3724026468,
  3912833787, 4100921753, 4288290374, 4474939657, 4660869609, 4846080237, 5030571547, 5214343545, 5397396236, 5579729625,
  5761343716, 5942238513, 6122414019, 6301870237, 6480607168, 6658624813, 6835923173, 7012502246, 7188362030, 7363502522,
  7537923717, 7711625610, 7884608193, 8056871458, 8228415394, 8399239990, 8569345232, 8738731105, 8907397592, 9075344676,
  9242572338, 9409080559, 9574869318, 9739938595, 9904288368, 10067918615, 10230829315, 10393020444, 10554491980, 10715243901,
  10875276185, 11034588809, 11193181751, 11351054990, 11508208505, 11664642275, 11820356280, 11975350500, 12129624918, 12283179515,
  12436014274, 12588129180, 12739524217, 12890199371, 13040154630, 13189389981, 13337905414, 13485700919, 13632776488, 13779132114,
  13924767791, 14069683515, 14213879283, 14357355093, 14500110945, 14642146839, 14783462779, 14924058768, 15063934812, 15203090918,
  15341527095, 15479243353, 15616239704, 15752516161, 15888072739, 16022909453, 16157026322, 16290423364, 16423100600, 16555058052,
  16686295743, 16816813697, 16946611941, 17075690501, 17204049406, 17331688685, 17458608369, 17584808490, 17710289080, 17835050172,
  17959091801, 18082414002, 18205016812, 18326900267, 18448064405, 18568509264, 18688234882, 18807241299, 18925528553, 19043096685,
  19159945734, 19276075740, 19391486743, 19506178783, 19620151900, 19733406133, 19845941521, 19957758102, 20068855914, 20179234994,
  20288895379, 20397837103, 20506060201, 20613564705, 20720350648, 20826418059, 20931766966, 21036397396, 21140309374, 21243502922,
  21345978060, 21447734805, 21548773173, 21649093176, 21748694824, 21847578122, 21945743072, 22043189674, 22139917923, 22235927810,
  22331219321, 22425792439, 22519647141, 22612783400, 22705201182, 22796900448, 22887881154, 22978143249, 23067686675, 23156511367,
  23244617252, 23332004251, 23418672276, 23504621229, 23589851005, 23674361487, 23758152549, 23841224054, 23923575853, 24005207784,
  24086119673, 24166311331, 24245782555, 24324533124, 24402562799, 24479871360, 24556458606, 24632324352, 24707468429, 24781890685,
  24855590983, 24928569207, 25000825252, 25072359027, 25143170456, 25213259477, 25282626041, 25351270113, 25419191671, 25486390705,
  25552867216, 25618621219, 25683652739, 25747961811, 25811548482, 25874412809, 25936554859, 25997974707, 26058672438, 26118648146,
  26177901934, 26236433910, 26294244193, 26351332907, 26407700184, 26463346162, 26518270986, 26572474807, 26625957780, 26678720066,
  26730761831, 26782083245, 26832684482, 26882565721, 26931727143, 26980168937, 27027891306, 27074894452, 27121178581, 27166743898,
  27211590609, 27255718920, 27299129037, 27341821166, 27383795516, 27425052295, 27465591709, 27505413961, 27544519252, 27582907780,
  27620579740, 27657535322, 27693774715, 27729298101, 27764105658, 27798197560, 27831573975, 27864235065, 27896180986, 27927411888,
  27957927917, 27987729212, 28016815905, 28045188118, 28072845964, 28099789547, 28126018963, 28151534296, 28176335621, 28200423001,
  28223796487, 28246456119, 28268401925, 28289633919, 28310152102, 28329956462, 28349046974, 28367423594, 28385086265, 28402034912,
  28418269444, 28433789752, 28448595709, 28462687170, 28476063968, 28488725917, 28500672810, 28511904418, 28522420490, 28532220750,
  28541304898, 28549672608, 28557323528, 28564257278, 28570473451, 28575971608, 28580751282, 28584811972, 28588153144, 28590774229,
  28592674621, 28593853676, 28594310708, 28594044991, 28593055753, 28591342178, 28588903400, 28585738502, 28581846513, 28577226405,
  28571877088, 28565797409, 28558986145, 28551442001, 28543163602, 28534149488, 28524398109, 28513907813, 28502676839, 28490703306,
  28477985197, 28464520342, 28450306397, 28435340807, 28419625696, 28403163231, 28385955460, 28368004269, 28349311592, 28329879324,
  28309710044, 28288804970, 28267165929, 28244794710, 28221693065, 28197862709, 28173305319, 28148022536, 28122015962, 28095287117,
  28067837528, 28039668686, 28010782043, 27981179014, 27950860976, 27919829220, 27888085047, 27855629719, 27822464460, 27788590456,
  27754008804, 27718720612, 27682726950, 27646028847, 27608627293, 27570523239, 27531717595, 27492211232, 27452004926, 27411099467,
  27369495604, 27327194044, 27284195453, 27240500455, 27196110307, 27151026781, 27105250243, 27058781128, 27011619713, 26963766229,
  26915220982, 26865984113, 26816055717, 26765436575, 26714126682, 26662125986, 26609434387, 26556051737, 26501977838, 26447212442,
  26391755383, 26335606310, 26278764819, 26221230454, 26163002844, 26104081422, 26044465566, 25984154742, 25923148211, 25861445620,
  25799046258, 25735949201, 25672153463, 25607657995, 25542461683, 25476563507, 25409962216, 25342656491, 25274644941, 25205926102,
  25136498610, 25066360847, 24995511119, 24923947649, 24851668842, 24778672892, 24704957502, 24630520706, 24555360349, 24479474007,
  24402859473, 24325514095, 24247435515, 24168620818, 24089067277, 24008771964, 23927731812, 23845943656, 23763404170, 23680109856,
  23596057097, 23511242124, 23425661007, 23339309665, 23252183798, 23164279110, 23075590911, 22986114303, 22895844167, 22804775149,
  22712901643, 22620217778, 22526717395, 22432394033, 22337240900, 22241250938, 22144416590, 22046729883, 21948182389, 21848765179,
  21748468772, 21647283080, 21545197334, 21442200037, 21338278771, 21233420130, 21127609563, 21020831173, 20913067475, 20804299026,
  20694503983, 20583657436, 20471729687, 20359326290, 20246455167, 20133102939, 20019250621, 19904906156, 19790066662, 19674822835,
  19559000374, 19442679565, 19325857397, 19208530816, 19090696728, 18972351994, 18853493433, 18734117818, 18614215975, 18493790490,
  18372837996, 18251355075, 18129338261, 18006784033, 17883682630, 17760036624, 17635842333, 17511096032, 17385793913, 17259925654,
  17133493814, 17006494429, 16878923443, 16750776748, 16622050169, 16492739463, 16362840313, 16232341405, 16101245212, 15969547197,
  15837242740, 15704327141, 15570795619, 15436731080, 15302201902, 15167026746, 15031215225, 14894747060, 14757616751, 14619834085,
  14481377974, 14342242624, 14202517153, 14062100367, 13920986086, 13779168034, 13636639774, 13493394750, 13349426284, 13204744674,
  13059325758, 12913162414, 12766247326, 12618591048, 12470167901, 12320970095, 12171008337, 12020255690, 11868761347, 11716478449,
  11563378741, 11409453217, 11254692599, 11099087391, 10942648703, 10785345623, 10627167871, 10468104905, 10308145846, 10147302005,
  9985539367, 9822846077, 9659209946, 9494652716, 9329145237, 9162622126, 8995123931, 8826624180, 8657085757, 8486534523,
  8314910317, 8142248563, 7968474865, 7793610425, 7617626451, 7440502120, 7262221523, 7082760386, 6902093232, 6720201163,
  6537060545, 6352646879, 6166936439, 5979896916, 5791524272, 5601763177, 5410581803, 5217946590, 5023821805, 4828169253,
  4630949155, 4432117955, 4231630228, 4029436635, 3825495730, 3619735649, 3412094593, 3202505535, 2990894952, 2777182155,
  2561278718, 2343086081, 2122498682, 1899385427, 1673605352, 1444996353, 1213368846, 978500309, 740119082, 497893386,
  251402756, 0]

private def eVec130 : List Nat :=
[0, 7997072, 15971632, 23923479, 31852415, 39758242, 47640763, 55499783, 63335108, 71146547,
  78933906, 86696998, 94435632, 102149623, 109838783, 117502929, 125141878, 132755446, 140343455, 147905724,
  155442075, 162952333, 170436322, 177893867, 185324797, 192728940, 200106126, 207456187, 214778955, 222074265,
  229341953, 236581853, 243793806, 250977651, 258133227, 265260378, 272358947, 279428779, 286469719, 293481616,
  300464318, 307417675, 314341539, 321235762, 328100199, 334934706, 341739138, 348513354, 355257215, 361970579,
  368653311, 375305272, 381926329, 388516348, 395075197, 401602744, 408098860, 414563418, 420996290, 427397352,
  433766479, 440103550, 446408444, 452681040, 458921222, 465128872, 471303876, 477446119, 483555490, 489631877,
  495675172, 501685266, 507662052, 513605427, 519515286, 525391528, 531234051, 537042756, 542817546, 548558325,
  554264997, 559937470, 565575651, 571179449, 576748777, 582283546, 587783669, 593249063, 598679645, 604075331,
  609436042, 614761699, 620052225, 625307542, 630527578, 635712257, 640861509, 645975262, 651053449, 656096001,
  661102851, 666073936, 671009192, 675908556, 680771968, 685599369, 690390701, 695145906, 699864931, 704547720,
  709194223, 713804386, 718378162, 722915501, 727416355, 731880680, 736308431, 740699565, 745054039, 749371813,
  753652849, 757897107, 762104552, 766275148, 770408860, 774505657, 778565505, 782588376, 786574240, 790523069,
  794434836, 798309516, 802147085, 805947520, 809710799, 813436902, 817125809, 820777502, 824391964, 827969179,
  831509132, 835011811, 838477202, 841905295, 845296079, 848649546, 851965687, 855244496, 858485968, 861690097,
  864856881, 867986317, 871078403, 874133141, 877150530, 880130572, 883073271, 885978630, 888846655, 891677351,
  894470726, 897226788, 899945546, 902627010, 905271192, 907878102, 910447755, 912980164, 915475344, 917933311,
  920354083, 922737676, 925084110, 927393404, 929665579, 931900657, 934098662, 936259621, 938383561, 940470512,
  942520506, 944533576, 946509755, 948449082, 950351593, 952217329, 954046331, 955838640, 957594303, 959313364,
  960995871, 962641872, 964251417, 965824559, 967361349, 968861842, 970326093, 971754159, 973146099, 974501971,
  975821836, 977105756, 978353794, 979566013, 980742480, 981883260, 982988420, 984058030, 985092158, 986090876,
  987054254, 987982366, 988875286, 989733087, 990555845, 991343636, 992096538, 992814629, 993497988, 994146694,
  994760829, 995340474, 995885711, 996396623, 996873295, 997315810, 997724254, 998098712, 998439273, 998746022,
  999019048, 999258440, 999464287, 999636679, 999775706, 999881460, 999954032, 999993514, 1000000000, 999973582,
  999914355, 999822412, 999697848, 999540760, 999351242, 999129391, 998875303, 998589076, 998270807, 997920594,
  997538535, 997124729, 996679274, 996202271, 995693820, 995154019, 994582970, 993980773, 993347529, 992683339,
  991988306, 991262530, 990506114, 989719161, 988901772, 988054052, 987176101, 986268025, 985329926, 984361908,
  983364075, 982336531, 981279379, 980192725, 979076672, 977931326, 976756791, 975553171, 974320572, 973059100,
  971768858, 970449952, 969102488, 967726571, 966322306, 964889800, 963429157, 961940483, 960423884, 958879466,
  957307334, 955707594, 954080352, 952425714, 950743785, 949034672, 947298479, 945535314, 943745280, 941928485,
  940085033, 938215031, 936318584, 934395797, 932446873, 930472014, 928471418, 926445283, 924393807, 922317183,
  920215606, 918089267, 915938357, 913763065, 911563578, 909340083, 907092764, 904821805, 902527386, 900209690,
  897868894, 895505177, 893118714, 890709682, 888278252, 885824599, 883348892, 880851301, 878331995, 875791141,
  873228904, 870645449, 868040939, 865415536, 862769400, 860102693, 857415570, 854708190, 851980709, 849233280,
  846466058, 843679195, 840872841, 838047147, 835202262, 832338333, 829455506, 826553927, 823633741, 820695090,
  817738116, 814762961, 811769763, 808758663, 805729797, 802683303, 799619316, 796537970, 793439399, 790323736,
  787191112, 784041657, 780875501, 777692773, 774493599, 771278107, 768046422, 764798668, 761534970, 758255449,
  754960228, 751649426, 748323165, 744981563, 741624738, 738252807, 734865887, 731464092, 728047537, 724616335,
  721170600, 717710443, 714235974, 710747305, 707244544, 703727800, 700197180, 696652791, 693094739, 689523129,
  685938065, 682339651, 678727990, 675103183, 671465331, 667814536, 664150895, 660474509, 656785475, 653083891,
  649369853, 645643457, 641904797, 638153969, 634391066, 630616181, 626829405, 623030831, 619220549, 615398650,
  611565222, 607720354, 603864135, 599996651, 596117989, 592228236, 588327476, 584415795, 580493275, 576560002,
  572616056, 568661521, 564696478, 560721008, 556735190, 552739105, 548732832, 544716448, 540690032, 536653661,
  532607411, 528551358, 524485579, 520419800, 516354021, 512288242, 508222463, 504156684, 500090905, 496025126,
  491959347, 487893568, 483827789, 479762010, 475696231, 471630452, 467564673, 463498894, 459433115, 455367336,
  451301557, 447235778, 443169999, 439104220, 435038441, 430972662, 426906883, 422841104, 418775325, 414709546,
  410643767, 406577988, 402512209, 398446430, 394380651, 390314872, 386249093, 382183314, 378117535, 374051756,
  369985977, 365920198, 361854419, 357788640, 353722860, 349657080, 345591300, 341525520, 337459740, 333393960,
  329328180, 325262400, 321196620, 317130840, 313065060, 308999280, 304933500, 300867720, 296801940, 292736160,
  288670380, 284604600, 280538820, 276473040, 272407260, 268341480, 264275700, 260209920, 256144140, 252078360,
  248012580, 243946800, 239881020, 235815240, 231749460, 227683680, 223617900, 219552120, 215486340, 211420560,
  207354780, 203289000, 199223220, 195157440, 191091660, 187025880, 182960100, 178894320, 174828540, 170762760,
  166696980, 162631200, 158565420, 154499640, 150433860, 146368080, 142302300, 138236520, 134170740, 130104960,
  126039180, 121973400, 117907620, 113841840, 109776060, 105710280, 101644500, 97578720, 93512940, 89447160,
  85381380, 81315600, 77249820, 73184040, 69118260, 65052480, 60986700, 56920920, 52855140, 48789360,
  44723580, 40657800, 36592020, 32526240, 28460460, 24394680, 20328900, 16263120, 12197340, 8131560,
  4065780, 0]

private def u130 : List Nat :=
[0, 202476504, 404233509, 605271023, 805589052, 1005187603, 1204066684, 1402226302, 1599666465, 1796387180,
  1992388456, 2187670300, 2382232720, 2576075724, 2769199320, 2961603517, 3153288322, 3344253744, 3534499790, 3724026469,
  3912833788, 4100921754, 4288290375, 4474939658, 4660869610, 4846080238, 5030571548, 5214343546, 5397396237, 5579729626,
  5761343717, 5942238514, 6122414020, 6301870238, 6480607169, 6658624814, 6835923174, 7012502247, 7188362031, 7363502523,
  7537923718, 7711625611, 7884608194, 8056871459, 8228415395, 8399239991, 8569345233, 8738731106, 8907397593, 9075344677,
  9242572339, 9409080560, 9574869319, 9739938596, 9904288369, 10067918616, 10230829316, 10393020445, 10554491981, 10715243902,
  10875276186, 11034588810, 11193181752, 11351054991, 11508208506, 11664642276, 11820356281, 11975350501, 12129624919, 12283179516,
  12436014275, 12588129181, 12739524218, 12890199372, 13040154631, 13189389982, 13337905415, 13485700920, 13632776489, 13779132115,
  13924767792, 14069683516, 14213879284, 14357355094, 14500110946, 14642146840, 14783462780, 14924058769, 15063934813, 15203090919,
  15341527096, 15479243354, 15616239705, 15752516162, 15888072740, 16022909454, 16157026323, 16290423365, 16423100601, 16555058053,
  16686295744, 16816813698, 16946611942, 17075690502, 17204049407, 17331688686, 17458608370, 17584808491, 17710289081, 17835050173,
  17959091802, 18082414003, 18205016813, 18326900268, 18448064406, 18568509265, 18688234883, 18807241300, 18925528554, 19043096686,
  19159945735, 19276075741, 19391486744, 19506178784, 19620151901, 19733406134, 19845941522, 19957758103, 20068855915, 20179234995,
  20288895380, 20397837104, 20506060202, 20613564706, 20720350649, 20826418060, 20931766967, 21036397397, 21140309375, 21243502923,
  21345978061, 21447734806, 21548773174, 21649093177, 21748694825, 21847578123, 21945743073, 22043189675, 22139917924, 22235927811,
  22331219322, 22425792440, 22519647142, 22612783401, 22705201183, 22796900449, 22887881155, 22978143250, 23067686676, 23156511368,
  23244617253, 23332004252, 23418672277, 23504621230, 23589851006, 23674361488, 23758152550, 23841224055, 23923575854, 24005207785,
  24086119674, 24166311332, 24245782556, 24324533125, 24402562800, 24479871361, 24556458607, 24632324353, 24707468430, 24781890686,
  24855590984, 24928569208, 25000825253, 25072359028, 25143170457, 25213259478, 25282626042, 25351270114, 25419191672, 25486390706,
  25552867217, 25618621220, 25683652740, 25747961812, 25811548483, 25874412810, 25936554860, 25997974708, 26058672439, 26118648147,
  26177901935, 26236433911, 26294244194, 26351332908, 26407700185, 26463346163, 26518270987, 26572474808, 26625957781, 26678720067,
  26730761832, 26782083246, 26832684483, 26882565722, 26931727144, 26980168938, 27027891307, 27074894453, 27121178582, 27166743899,
  27211590610, 27255718921, 27299129038, 27341821167, 27383795517, 27425052296, 27465591710, 27505413962, 27544519253, 27582907781,
  27620579741, 27657535323, 27693774716, 27729298102, 27764105659, 27798197561, 27831573976, 27864235066, 27896180987, 27927411889,
  27957927918, 27987729213, 28016815906, 28045188119, 28072845965, 28099789548, 28126018964, 28151534297, 28176335622, 28200423002,
  28223796488, 28246456120, 28268401926, 28289633920, 28310152103, 28329956463, 28349046975, 28367423595, 28385086266, 28402034913,
  28418269445, 28433789753, 28448595710, 28462687171, 28476063969, 28488725918, 28500672811, 28511904419, 28522420491, 28532220751,
  28541304899, 28549672609, 28557323529, 28564257279, 28570473452, 28575971609, 28580751283, 28584811973, 28588153145, 28590774230,
  28592674622, 28593853677, 28594310709, 28594044992, 28593055754, 28591342179, 28588903401, 28585738503, 28581846514, 28577226406,
  28571877089, 28565797410, 28558986146, 28551442002, 28543163603, 28534149489, 28524398110, 28513907814, 28502676840, 28490703307,
  28477985198, 28464520343, 28450306398, 28435340808, 28419625697, 28403163232, 28385955461, 28368004270, 28349311593, 28329879325,
  28309710045, 28288804971, 28267165930, 28244794711, 28221693066, 28197862710, 28173305320, 28148022537, 28122015963, 28095287118,
  28067837529, 28039668687, 28010782044, 27981179015, 27950860977, 27919829221, 27888085048, 27855629720, 27822464461, 27788590457,
  27754008805, 27718720613, 27682726951, 27646028848, 27608627294, 27570523240, 27531717596, 27492211233, 27452004927, 27411099468,
  27369495605, 27327194045, 27284195454, 27240500456, 27196110308, 27151026782, 27105250244, 27058781129, 27011619714, 26963766230,
  26915220983, 26865984114, 26816055718, 26765436576, 26714126683, 26662125987, 26609434388, 26556051738, 26501977839, 26447212443,
  26391755384, 26335606311, 26278764820, 26221230455, 26163002845, 26104081423, 26044465567, 25984154743, 25923148212, 25861445621,
  25799046259, 25735949202, 25672153464, 25607657996, 25542461684, 25476563508, 25409962217, 25342656492, 25274644942, 25205926103,
  25136498611, 25066360848, 24995511120, 24923947650, 24851668843, 24778672893, 24704957503, 24630520707, 24555360350, 24479474008,
  24402859474, 24325514096, 24247435516, 24168620819, 24089067278, 24008771965, 23927731813, 23845943657, 23763404171, 23680109857,
  23596057098, 23511242125, 23425661008, 23339309666, 23252183799, 23164279111, 23075590912, 22986114304, 22895844168, 22804775150,
  22712901644, 22620217779, 22526717396, 22432394034, 22337240901, 22241250939, 22144416591, 22046729884, 21948182390, 21848765180,
  21748468773, 21647283081, 21545197335, 21442200038, 21338278772, 21233420131, 21127609564, 21020831174, 20913067476, 20804299027,
  20694503984, 20583657437, 20471729688, 20359326291, 20246455168, 20133102940, 20019250622, 19904906157, 19790066663, 19674822836,
  19559000375, 19442679566, 19325857398, 19208530817, 19090696729, 18972351995, 18853493434, 18734117819, 18614215976, 18493790491,
  18372837997, 18251355076, 18129338262, 18006784034, 17883682631, 17760036625, 17635842334, 17511096033, 17385793914, 17259925655,
  17133493815, 17006494430, 16878923444, 16750776749, 16622050170, 16492739464, 16362840314, 16232341406, 16101245213, 15969547198,
  15837242741, 15704327142, 15570795620, 15436731081, 15302201903, 15167026747, 15031215226, 14894747061, 14757616752, 14619834086,
  14481377975, 14342242625, 14202517154, 14062100368, 13920986087, 13779168035, 13636639775, 13493394751, 13349426285, 13204744675,
  13059325759, 12913162415, 12766247327, 12618591049, 12470167902, 12320970096, 12171008338, 12020255691, 11868761348, 11716478450,
  11563378742, 11409453218, 11254692600, 11099087392, 10942648704, 10785345624, 10627167872, 10468104906, 10308145847, 10147302006,
  9985539368, 9822846078, 9659209947, 9494652717, 9329145238, 9162622127, 8995123932, 8826624181, 8657085758, 8486534524,
  8314910318, 8142248564, 7968474866, 7793610426, 7617626452, 7440502121, 7262221524, 7082760387, 6902093233, 6720201164,
  6537060546, 6352646880, 6166936440, 5979896917, 5791524273, 5601763178, 5410581804, 5217946591, 5023821806, 4828169254,
  4630949156, 4432117956, 4231630229, 4029436636, 3825495731, 3619735650, 3412094594, 3202505536, 2990894953, 2777182156,
  2561278719, 2343086082, 2122498683, 1899385428, 1673605353, 1444996354, 1213368847, 978500310, 740119083, 497893387,
  251402757, 0]

private def c169_out : List Nat :=
[0, 176832406, 353039067, 528619845, 703574603, 877903204, 1051605513, 1224681394, 1397130712, 1568953333,
  1740149124, 1910717950, 2080659679, 2249974177, 2418661312, 2586720950, 2754152959, 2920957205, 3087133555, 3252681876,
  3417602034, 3581893895, 3745557324, 3908592185, 4070998343, 4232775661, 4393924000, 4554443222, 4714333188, 4873593756,
  5032224783, 5190226126, 5347597639, 5504339175, 5660450585, 5815931718, 5970782421, 6125002538, 6278591912, 6431550382,
  6583877785, 6735573955, 6886638722, 7037071915, 7186873357, 7336042868, 7484580264, 7632485357, 7779757955, 7926397859,
  8072404868, 8217778773, 8362519360, 8506626409, 8650099693, 8792938978, 8935144022, 9076714573, 9217650393, 9357951256,
  9497616950, 9636647275, 9775042041, 9912801069, 10049924189, 10186411242, 10322262078, 10457476558, 10592054552, 10725995940,
  10859300610, 10991968459, 11123999394, 11255393330, 11386150190, 11516269906, 11645752418, 11774597673, 11902805627, 12030376243,
  12157309492, 12283605352, 12409263809, 12534284856, 12658668493, 12782414726, 12905523568, 13027995038, 13149829162, 13271025971,
  13391585501, 13511507796, 13630792903, 13749440875, 13867451772, 13984825656, 14101562597, 14217662667, 14333125946, 14447952516,
  14562142463, 14675695879, 14788612858, 14900893502, 15012537913, 15123546197, 15233918464, 15343654827, 15452755401, 15561220305,
  15669049662, 15776243595, 15882802232, 15988725702, 16094014136, 16198667668, 16302686433, 16406070569, 16508820214, 16610935509,
  16712416595, 16813263615, 16913476713, 17013056033, 17112001721, 17210313922, 17307992783, 17405038450, 17501451070, 17597230789,
  17692377754, 17786892110, 17880774003, 17974023578, 18066640978, 18158626347, 18249979826, 18340701558, 18430791691, 18520250371,
  18609077741, 18697273942, 18784839112, 18871773387, 18958076899, 19043749778, 19128792153, 19213204150, 19296985890, 19380137491,
  19462659066, 19544550724, 19625812570, 19706444704, 19786447222, 19865820213, 19944563763, 20022677951, 20100162851, 20177018532,
  20253245056, 20328842479, 20403810853, 20478150223, 20551860627, 20624942095, 20697394651, 20769218311, 20840413082, 20910978964,
  20980915948, 21050224016, 21118903140, 21186953285, 21254374406, 21321166447, 21387329342, 21452863015, 21517767381, 21582042341,
  21645687787, 21708703597, 21771089637, 21832845761, 21893971809, 21954467609, 22014332975, 22073567705, 22132171584, 22190144380,
  22247485847, 22304195722, 22360273724, 22415719556, 22470532902, 22524713428, 22578260779, 22631174581, 22683454441, 22735099942,
  22786110645, 22836486088, 22886225784, 22935329221, 22983795859, 23031625132, 23078816444, 23125369169, 23171282648, 23216556191,
  23261189070, 23305180521, 23348529740, 23391235883, 23433298059, 23474715331, 23515486713, 23555611162, 23595087579, 23633914799,
  23672091589, 23709616640, 23746488556, 23782705847, 23818266913, 23853170020, 23887416756, 23921009055, 23953948999, 23986238100,
  24017877850, 24048869696, 24079215092, 24108915470, 24137972245, 24166386810, 24194160515, 24221294714, 24247790743, 24273649918,
  24298873535, 24323462844, 24347419049, 24370743387, 24393437131, 24415501423, 24436937360, 24457746129, 24477928869, 24497486728,
  24516420976, 24534732662, 24552422788, 24569492365, 24585942440, 24601773984, 24616987947, 24631585258, 24645566826, 24658933541,
  24671686302, 24683825987, 24695353424, 24706269419, 24716574791, 24726270335, 24735356891, 24743835214, 24751705941, 24758969753,
  24765627311, 24771679807, 24777127395, 24781970704, 24786210341, 24789846891, 24792880917, 24795312961, 24797143542, 24798373157,
  24799002247, 24799031264, 24798460638, 24797290777, 24795522065, 24793154863, 24790189472, 24786626207, 24782465359, 24777707195,
  24772351959, 24766399831, 24759851005, 24752705652, 24744963916, 24736625918, 24727691751, 24718161484, 24708035160, 24697312755,
  24685994258, 24674079633, 24661568816, 24648461716, 24634758213, 24620458680, 24605563892, 24590073545, 24573987395, 24557305079,
  24540026204, 24522150436, 24503677320, 24484606367, 24464937620, 24444670523, 24423804485, 24402338883, 24380273059, 24357606320,
  24334337938, 24310467249, 24285993451, 24260915704, 24235233130, 24208944918, 24182050111, 24154547710, 24126436787, 24097716258,
  24068385338, 24038442968, 24007887929, 23976718956, 23944934736, 23912533908, 23879515184, 23845877101, 23811618143, 23776736742,
  23741231274, 23705100192, 23668341755, 23630954164, 23592935558, 23554284216, 23514998253, 23475075409, 23434513677, 23393310906,
  23351464738, 23308972980, 23265833098, 23222042781, 23177599292, 23132500035, 23086742259, 23040323106, 22993239641, 22945488802,
  22897067395, 22847972131, 22798199602, 22747746274, 22696608495, 22644782441, 22592264287, 22539049903, 22485134995, 22430515096,
  22375185553, 22319141513, 22262377917, 22204889478, 22146670670, 22087715708, 22028018594, 21967572941, 21906372032, 21844408792,
  21781675752, 21718165008, 21653868179, 21588776347, 21522880021, 21456168987, 21388632254, 21320257933, 21251033076, 21180943487,
  21109973434, 21038105294, 20965319018, 20891590464, 20817472369, 20743024572, 20668274319, 20593127189, 20517581379, 20441630800,
  20365277877, 20288520751, 20211357542, 20133786349, 20055800865, 19977403541, 19898592416, 19819365509, 19739720818, 19659651797,
  19579151817, 19498227920, 19416887233, 19335109145, 19252886797, 19170236736, 19087152071, 19003635341, 18919708236, 18835334979,
  18750508427, 18665231072, 18579510341, 18493334029, 18406699707, 18319604905, 18232047146, 18144023910, 18055537752, 17966586123,
  17877161269, 17787260534, 17696886505, 17606036495, 17514718423, 17422918908, 17330618962, 17237826525, 17144538712, 17050846217,
  16956574736, 16861804552, 16766532651, 16670755976, 16574471429, 16477675870, 16380366113, 16282538928, 16184185138, 16085307326,
  15985902121, 15885966102, 15785495799, 15684487688, 15582932004, 15480831315, 15378181936, 15274980138, 15171222108, 15066897521,
  14962008932, 14856552372, 14750523782, 14643919049, 14536733993, 14428964366, 14320605848, 14211647120, 14102090650, 13991931895,
  13881166231, 13769788953, 13657795274, 13545268096, 13432275790, 13318637013, 13204361371, 13089428580, 12973833133, 12857584811,
  12740662520, 12623060460, 12504867741, 12385983163, 12266400540, 12146113587, 12025115860, 11903400796, 11780961710, 11657808891,
  11533918169, 11409282414, 11283894301, 11157764375, 11030866948, 10903194220, 10774756890, 10645528010, 10515556762, 10384796277,
  10253218288, 10120813779, 9987573460, 9853487822, 9718567963, 9582782959, 9446122515, 9308576076, 9170132748, 9030803827,
  8890555283, 8749375244, 8607251505, 8464205790, 8320208930, 8175195524, 8029206100, 7882214164, 7734182580, 7585137185,
  7435017795, 7283859809, 7131588805, 6978225957, 6823742444, 6668117413, 6511334922, 6353370663, 6194199122, 6033801365,
  5872153716, 5709231632, 5545011342, 5379460487, 5212574977, 5044299424, 4874601938, 4703448895, 4530804489, 4356630448,
  4180886907, 4003530218, 3824514853, 3643791360, 3461318167, 3277023270, 3090844713, 2902715288, 2712561269, 2520301730,
  2325847970, 2129101103, 1929955177, 1728278620, 1523929871, 1316746059, 1106536576, 893077468, 676094926, 455253591,
  230125834, 0]

private def c170_out : List Nat :=
[0, 171921920, 343235855, 513941759, 684039586, 853529289, 1022410821, 1190684135, 1358349183, 1525405918,
  1691854291, 1857694253, 2022925754, 2187548744, 2351563172, 2514968986, 2677766133, 2839954559, 3001534209, 3162505027,
  3322866955, 3482619935, 3641763906, 3800298807, 3958224574, 4115541142, 4272248444, 4428346411, 4583834972, 4738714054,
  4892983582, 5046643477, 5199693660, 5352134047, 5503964552, 5655185086, 5805795558, 5955795872, 6105185929, 6253965627,
  6402134859, 6549693516, 6696641483, 6842978641, 6988704867, 7133820032, 7278324003, 7422216640, 7565497799, 7708167329,
  7850225072, 7991670863, 8132504531, 8272725897, 8412334772, 8551330958, 8689714269, 8827484529, 8964641576, 9101185256,
  9237115426, 9372431951, 9507134704, 9641223569, 9774698436, 9907559205, 10039805784, 10171438089, 10302456043, 10432859578,
  10562648633, 10691823154, 10820383095, 10948328416, 11075659085, 11202375077, 11328476372, 11453962957, 11578834826, 11703091978,
  11826734421, 11949762168, 12072175237, 12193973651, 12315157440, 12435726639, 12555681287, 12675021429, 12793747113, 12911858393,
  13029355328, 13146237981, 13262506418, 13378160710, 13493200932, 13607627164, 13721439488, 13834637990, 13947222761, 14059193893,
  14170551481, 14281295627, 14391426434, 14500944005, 14609848448, 14718139872, 14825818390, 14932884116, 15039337166, 15145177658,
  15250405712, 15355021450, 15459024994, 15562416469, 15665196001, 15767363716, 15868919741, 15969864205, 16070197237, 16169918966,
  16269029522, 16367529035, 16465417635, 16562695452, 16659362615, 16755419254, 16850865498, 16945701475, 17039927312, 17133543136,
  17226549073, 17318945246, 17410731778, 17501908791, 17592476404, 17682434738, 17771783917, 17860524063, 17948655295, 18036177730,
  18123091480, 18209396656, 18295093364, 18380181706, 18464661785, 18548533700, 18631797544, 18714453406, 18796501372, 18877941521,
  18958773929, 19038998666, 19118615797, 19197625382, 19276027476, 19353822126, 19431009376, 19507589261, 19583561812, 19658927053,
  19733685003, 19807835674, 19881379070, 19954315189, 20026644020, 20098365544, 20169479735, 20239986558, 20309885968, 20379177913,
  20447862330, 20515939148, 20583408286, 20650269652, 20716523144, 20782168650, 20847206048, 20911635203, 20975455969, 21038668188,
  21101271688, 21163266287, 21224651787, 21285427978, 21345594636, 21405151523, 21464098384, 21522434951, 21580160939, 21637276047,
  21693779957, 21749672332, 21804952819, 21859621045, 21913676618, 21967119126, 22019948136, 22072163193, 22123763821, 22174749520,
  22225119764, 22274874003, 22324011661, 22372532132, 22420434784, 22467718952, 22514383941, 22560429022, 22605853432, 22650656370,
  22694836995, 22738394427, 22781327739, 22823635959, 22865318065, 22906372980, 22946799570, 22986596637, 23025762915, 23064297062,
  23102197652, 23139463163, 23176091965, 23212082297, 23247435633, 23282153429, 23316237484, 23349689746, 23382511598, 23414704402,
  23446269478, 23477208152, 23507521731, 23537211503, 23566278737, 23594724659, 23622550500, 23649757475, 23676346777, 23702319583,
  23727677023, 23752420182, 23776550179, 23800068170, 23822975181, 23845272194, 23866960281, 23888040467, 23908513786, 23928381394,
  23947644230, 23966303185, 23984359159, 24001813092, 24018665844, 24034918258, 24050571157, 24065625344, 24080081602, 24093940726,
  24107203491, 24119870620, 24131942818, 24143420801, 24154305264, 24164596945, 24174296499, 24183404465, 24191921426, 24199847945,
  24207185115, 24213932996, 24220092121, 24225663003, 24230646132, 24235041978, 24238850990, 24242073595, 24244710199, 24246761151,
  24248226814, 24249107529, 24249403613, 24249115363, 24248243053, 24246786897, 24244747124, 24242123939, 24238917525, 24235128040,
  24230755582, 24225800262, 24220262167, 24214141361, 24207437883, 24200151746, 24192282939, 24183831425, 24174797102, 24165179882,
  24154979650, 24144196266, 24132829563, 24120879346, 24108345909, 24095229947, 24081531084, 24067249002, 24052383267, 24036933413,
  24020899036, 24004279611, 23987074579, 23969283912, 23950906984, 23931943138, 23912391683, 23892251895, 23871523014, 23850204247,
  23828294866, 23805794004, 23782700758, 23759014187, 23734733417, 23709857430, 23684385165, 23658315633, 23631647690, 23604380490,
  23576512916, 23548043690, 23518971489, 23489294944, 23459012637, 23428123225, 23396625189, 23364516960, 23331796916, 23298463380,
  23264514751, 23229949238, 23194764990, 23158960095, 23122532781, 23085481115, 23047802789, 23009495748, 22970557794, 22930986522,
  22890779694, 22849934731, 22808449277, 22766320553, 22723545920, 22680122585, 22636047650, 22591318139, 22545930950, 22499882851,
  22453170516, 22405790501, 22357739236, 22309013033, 22259608036, 22209520386, 22158745923, 22107280322, 22055119087, 22002257536,
  21948690792, 21894413770, 21839421160, 21783707414, 21727266725, 21670093078, 21612180069, 21553520966, 21494108682, 21433935738,
  21372994224, 21311275753, 21248771407, 21185471696, 21121366413, 21056444578, 20990694317, 20924102706, 20856655578, 20788337239,
  20719130115, 20649014220, 20577965500, 20506528979, 20434702917, 20362547153, 20290088933, 20217233836, 20143980058, 20070321512,
  19996260622, 19921795529, 19846924352, 19771645192, 19695951741, 19619846450, 19543327358, 19466392484, 19389039825, 19311262837,
  19233054890, 19154423026, 19075374372, 18995888317, 18915958002, 18835599974, 18754807342, 18673582645, 18591947572, 18509866348,
  18427331829, 18344346507, 18260917809, 18177033530, 18092691240, 18007888471, 17922622745, 17836891542, 17750697417, 17664037820,
  17576904998, 17489296295, 17401214299, 17312656321, 17223630282, 17134122799, 17044114886, 16953614481, 16862618701, 16771218239,
  16679238791, 16586760640, 16493780771, 16400296129, 16306303615, 16211800088, 16116782363, 16021247211, 15925185453, 15828599674,
  15731486502, 15633842516, 15535664245, 15436948167, 15337684515, 15237875859, 15137518513, 15036608748, 14935142751, 14833110197,
  14730513641, 14627349114, 14523612556, 14419299855, 14314406832, 14208929238, 14102862753, 13996196058, 13888931621, 13781064899,
  13672591268, 13563506023, 13453804377, 13343569231, 13232868958, 13121522213, 13009538604, 12896897845, 12783594430, 12669638140,
  12555007881, 12439697853, 12323797166, 12207204621, 12089914030, 11971919110, 11853213416, 11733790385, 11613643332, 11492782546,
  11371183857, 11248840134, 11125744053, 11001906160, 10877300766, 10751920071, 10625774774, 10498837926, 10371158711, 10242690259,
  10113404303, 9983291826, 9852343539, 9720549934, 9587922108, 9454429137, 9320060726, 9184806320, 9048655025, 8911618136,
  8773661625, 8634773619, 8494941912, 8354188229, 8212483401, 8069762027, 7926064635, 7781364732, 7635625181, 7488871819,
  7341044462, 7192178509, 7042199538, 6891128723, 6738937243, 6585604244, 6431113785, 6275441558, 6118562050, 5960456325,
  5801100708, 5640470657, 5478542400, 5315283577, 5150690099, 4984706579, 4817301126, 4648440115, 4478087742, 4306205733,
  4132754224, 3957689567, 3780966234, 3602534774, 3422353614, 3240350750, 3056464226, 2870626834, 2682764848, 2492797342,
  2300635615, 2106180780, 1909326886, 1709942362, 1507885645, 1302993865, 1095076414, 883909339, 669218830, 450669527,
  227833802, 0]

private def c171_out : List Nat :=
[0, 168957340, 337317494, 505080457, 672246224, 838814788, 1004786141, 1170160275, 1334937180, 1499116846,
  1662699261, 1825684412, 1988072285, 2149862864, 2311056132, 2471652069, 2631650656, 2791051870, 2949855687, 3108062082,
  3265671026, 3422682489, 3579096440, 3734912843, 3890131662, 4044752858, 4198776388, 4352202207, 4505030268, 4657260520,
  4808892909, 4959927378, 5110363866, 5260202309, 5409442639, 5558084784, 5706128668, 5853574210, 6000421326, 6146669926,
  6292319915, 6437371194, 6581823658, 6725677195, 6868931689, 7011587016, 7153643046, 7295099642, 7435956659, 7576213945,
  7715871338, 7854928667, 7993385770, 8131242495, 8268498699, 8405154249, 8541209024, 8676662912, 8811515809, 8945767619,
  9079418253, 9212467631, 9344915680, 9476762334, 9608007535, 9738651232, 9868693381, 9998133944, 10126972891, 10255210198,
  10382845847, 10509879826, 10636312130, 10762142760, 10887371721, 11011999025, 11136024689, 11259448736, 11382271195, 11504492101,
  11626111492, 11747129411, 11867545907, 11987361033, 12106574846, 12225187407, 12343198782, 12460609039, 12577418252, 12693626497,
  12809233855, 12924240409, 13038646247, 13152451459, 13265656138, 13378260382, 13490264289, 13601667961, 13712471502, 13822675021,
  13932278628, 14041282433, 14149686549, 14257491092, 14364696178, 14471301926, 14577308456, 14682715890, 14787524350, 14891733960,
  14995344844, 15098357128, 15200770938, 15302586401, 15403803644, 15504422794, 15604443980, 15703867329, 15802692968, 15900921025,
  15998551627, 16095584900, 16192020970, 16287859962, 16383102000, 16477747207, 16571795706, 16665247617, 16758103059, 16850362149,
  16942025003, 17033091735, 17123562456, 17213437279, 17302716320, 17391399692, 17479487505, 17566979865, 17653876876, 17740178637,
  17825885244, 17910996789, 17995513364, 18079435055, 18162761944, 18245494109, 18327631622, 18409174551, 18490122959, 18570476902,
  18650236433, 18729401598, 18807972437, 18885948985, 18963331271, 19040119316, 19116313136, 19191912740, 19266918132, 19341329309,
  19415146260, 19488368967, 19560997403, 19633031533, 19704471315, 19775316698, 19845567621, 19915224015, 19984285801, 20052752890,
  20120625184, 20187902575, 20254584944, 20320672161, 20386164087, 20451060569, 20515361443, 20579066534, 20642175653, 20704688599,
  20766605156, 20827925098, 20888648182, 20948774151, 21008302733, 21067233642, 21125566574, 21183301211, 21240437216, 21296974235,
  21352911896, 21408249808, 21462987561, 21517124725, 21570660850, 21623595463, 21675928070, 21727658153, 21778785169, 21829308550,
  21879227702, 21928542004, 21977250804, 22025353422, 22072849147, 22119737233, 22166016900, 22211687331, 22256747670, 22301197021,
  22345034442, 22388258947, 22430869499, 22472865008, 22514244326, 22555006243, 22595149480, 22634672684, 22673574417, 22711853149,
  22749507240, 22786534923, 22822937602, 22858716665, 22893873480, 22928409758, 22962327360, 22995627582, 23028311704, 23060380961,
  23091836596, 23122679834, 23152911881, 23182533926, 23211547113, 23239952595, 23267751505, 23294944959, 23321534054, 23347519843,
  23372903335, 23397685572, 23421867633, 23445450470, 23468434989, 23490822188, 23512613018, 23533808441, 23554409538, 23574417176,
  23593832174, 23612655362, 23630887608, 23648529704, 23665582422, 23682046516, 23697922721, 23713211753, 23727914339, 23742031186,
  23755562952, 23768510275, 23780873806, 23792654175, 23803852055, 23814468037, 23824502597, 23833956256, 23842829513, 23851123397,
  23858837909, 23865973521, 23872530685, 23878509831, 23883911370, 23888735691, 23892983163, 23896654133, 23899748893, 23902267748,
  23904210982, 23905578857, 23906371613, 23906589468, 23906232582, 23905301129, 23903795260, 23901715104, 23899060767, 23895832293,
  23892029741, 23887653147, 23882702523, 23877177857, 23871079111, 23864406225, 23857159112, 23849337620, 23840941613, 23831970928,
  23822425376, 23812304743, 23801608787, 23790337753, 23778492284, 23766071958, 23753076413, 23739505170, 23725357720, 23710633615,
  23695332286, 23679453133, 23662996081, 23645960463, 23628345581, 23610150704, 23591375066, 23572017869, 23552078280, 23531555531,
  23510448717, 23488756896, 23466479090, 23443614388, 23420161733, 23396120030, 23371488252, 23346265221, 23320450054, 23294041597,
  23267038540, 23239439526, 23211243152, 23182447969, 23153052600, 23123055495, 23092455054, 23061249624, 23029437497, 22997017043,
  22963986441, 22930343813, 22896087218, 22861214855, 22825724763, 22789614610, 22752882314, 22715525651, 22677542192, 22638929674,
  22599685495, 22559807275, 22519292214, 22478137650, 22436340769, 22393898653, 22350808305, 22307066606, 22262670305, 22217616059,
  22171900406, 22125519761, 22078470421, 22030748516, 21982350174, 21933271221, 21883507323, 21833053973, 21781906481, 21730059962,
  21677509324, 21624249252, 21570274195, 21515578345, 21460155685, 21403999813, 21347104000, 21289461165, 21231063837, 21171904115,
  21111973625, 21051263466, 20989764167, 20927465544, 20864356644, 20800425627, 20735659606, 20670044461, 20603564552, 20536202371,
  20467938010, 20398747517, 20329170954, 20259206590, 20188852685, 20118169078, 20047183015, 19975800075, 19904018455, 19831832066,
  19759243333, 19686250397, 19612851378, 19539044375, 19464823081, 19390189947, 19315143012, 19239680295, 19163799794, 19087494963,
  19010759173, 18933599466, 18856022969, 18778009071, 18699550913, 18620665042, 18541344567, 18461592027, 18381429111, 18300820044,
  18219757682, 18138244517, 18056287976, 17973875854, 17891005721, 17807675109, 17723881540, 17639622494, 17554900526, 17469713086,
  17384052421, 17297915875, 17211306036, 17124220215, 17036666333, 16948631007, 16860095251, 16771067003, 16681543380, 16591615075,
  16501107784, 16410101790, 16318594078, 16226581593, 16134061236, 16041029866, 15947484298, 15853421303, 15758831702, 15663718080,
  15568077065, 15471905236, 15375199123, 15277955202, 15180163707, 15081827208, 14982942019, 14883504411, 14783510571, 14682950174,
  14581825775, 14480133405, 14377869004, 14275028460, 14171607594, 14067602157, 13963007829, 13857813291, 13752021011, 13645626446,
  13538624972, 13431011884, 13322782395, 13214019406, 13104791290, 12994916703, 12884405251, 12773236649, 12661405391, 12548921259,
  12435763157, 12321925286, 12207496756, 12092376368, 11976557934, 11860035171, 11742801634, 11624850760, 11506175864, 11386787235,
  11266660703, 11145789137, 11024165213, 10901799477, 10778666240, 10654757702, 10530084562, 10404619872, 10278412814, 10151416519,
  10023602720, 9894962400, 9765486270, 9635164822, 9504009153, 9371988339, 9239092085, 9105309836, 8970630698, 8835065967,
  8698581613, 8561165764, 8422806214, 8283524688, 8143292017, 8002042800, 7859817565, 7716589819, 7572322425, 7427041220,
  7280686020, 7133292224, 6984785410, 6835186752, 6684467429, 6532606588, 6379588286, 6225388216, 6069980865, 5913347297,
  5755463837, 5596305943, 5435849843, 5274063177, 5110941856, 4946430493, 4780497197, 4613108344, 4444228128, 4273818277,
  4101838925, 3928246425, 3752995249, 3576035946, 3397326943, 3216796236, 3034381869, 2850016634, 2663626805, 2475131456,
  2284441886, 2091459208, 1896077472, 1698165105, 1497580545, 1294160923, 1087715629, 878020711, 664802359, 447725213,
  226361645, 0]

private def c172_m0 : List Nat :=
[0, 167235491, 333880143, 499933969, 665396982, 830269193, 994550612, 1158241248, 1321341108, 1483850197,
  1645768520, 1807096079, 1967832875, 2127978907, 2287534171, 2446498663, 2604872375, 2762655299, 2919847422, 3076448731,
  3232459210, 3387878839, 3542707597, 3696945459, 3850592399, 4003648385, 4156113385, 4307987361, 4459270273, 4609962078,
  4760062727, 4909572169, 5058490349, 5206817207, 5354552678, 5501696694, 5648249181, 5794210060, 5939579247, 6084356653,
  6228542182, 6372135732, 6515137195, 6657546457, 6799363395, 6940587880, 7081219773, 7221258929, 7360705191, 7499558412,
  7637818453, 7775485185, 7912558486, 8049038246, 8184924364, 8320216748, 8454915313, 8589019982, 8722530685, 8855447360,
  8987769951, 9119498410, 9250632694, 9381172769, 9511118605, 9640470181, 9769227480, 9897390491, 10024959211, 10151933640,
  10278313785, 10404099659, 10529291279, 10653888668, 10777891854, 10901300870, 11024115755, 11146336552, 11267963309, 11388996078,
  11509434915, 11629279881, 11748531040, 11867188461, 11985252215, 12102722377, 12219599026, 12335882244, 12451572117, 12566668733,
  12681172183, 12795082562, 12908399967, 13021124498, 13133256257, 13244795348, 13355741878, 13466095957, 13575857697, 13685027210,
  13793604610, 13901590012, 14008983535, 14115785297, 14221995417, 14327614017, 14432641219, 14537077145, 14640921919, 14744175665,
  14846838508, 14948910572, 15050391982, 15151282864, 15251583342, 15351293541, 15450413585, 15548943599, 15646883706, 15744234028,
  15840994687, 15937165804, 16032747499, 16127739890, 16222143094, 16315957227, 16409182403, 16501818733, 16593866328, 16685325296,
  16776195742, 16866477774, 16956171500, 17045277027, 17133794458, 17221723893, 17309065428, 17395819156, 17481985166, 17567563542,
  17652554368, 17736957724, 17820773683, 17904002315, 17986643685, 18068697852, 18150164871, 18231044791, 18311337655, 18391043501,
  18470162361, 18548694261, 18626639221, 18703997254, 18780768367, 18856952560, 18932549827, 19007560157, 19081983530, 19155819918,
  19229069286, 19301731589, 19373806776, 19445294786, 19516195550, 19586508988, 19656235012, 19725373525, 19793924419, 19861887576,
  19929262867, 19996050153, 20062249286, 20127860103, 20192882432, 20257316087, 20321160870, 20384416571, 20447082965, 20509159816,
  20570646872, 20631543867, 20691850520, 20751566536, 20810691602, 20869225391, 20927167557, 20984517738, 21041275553, 21097440602,
  21153012467, 21207990710, 21262374872, 21316164473, 21369359010, 21421957958, 21473960767, 21525366861, 21576175639, 21626386473,
  21675998705, 21725011648, 21773424584, 21821236761, 21868447394, 21915055661, 21961060701, 22006461613, 22051257451, 22095447225,
  22139029895, 22182004367, 22224369492, 22266124057, 22307266783, 22347796316, 22387711219, 22427009962, 22465690910, 22503752298,
  22541195492, 22578021843, 22614232682, 22649829323, 22684813420, 22719186776, 22752950634, 22786106220, 22818654717, 22850597316,
  22881935189, 22912669491, 22942801359, 22972331887, 23001262177, 23029593312, 23057326359, 23084462366, 23111002337, 23136947232,
  23162298046, 23187055810, 23211221429, 23234795763, 23257779762, 23280174332, 23301980388, 23323198966, 23343830887, 23363876926,
  23383337869, 23402214540, 23420507687, 23438218040, 23455346310, 23471893190, 23487859353, 23503245484, 23518052250, 23532280267,
  23545930134, 23559002460, 23571497836, 23583416894, 23594760186, 23605528151, 23615721270, 23625340005, 23634385342, 23642857249,
  23650756161, 23658082492, 23664836636, 23671018967, 23676629839, 23681669584, 23686138515, 23690036888, 23693364975, 23696123024,
  23698311264, 23699929901, 23700979120, 23701459049, 23701369828, 23700711576, 23699484390, 23697688344, 23695323451, 23692389739,
  23688887213, 23684815855, 23680175622, 23674966447, 23669188240, 23662840885, 23655924201, 23648438024, 23640382162, 23631756399,
  23622560493, 23612794175, 23602457659, 23591551557, 23580075421, 23568028863, 23555411378, 23542222433, 23528461555, 23514128151,
  23499221597, 23483741791, 23467688044, 23451059634, 23433855807, 23416075776, 23397718721, 23378783787, 23359270185, 23339176988,
  23318503235, 23297247927, 23275410132, 23252988774, 23229982739, 23206390981, 23182212303, 23157445801, 23132090304, 23106144484,
  23079606967, 23052476334, 23024751119, 22996429928, 22967511197, 22937993310, 22907874599, 22877153343, 22845827897, 22813896426,
  22781357038, 22748207781, 22714446840, 22680072242, 22645081645, 22609472955, 22573243937, 22536392153, 22498915330, 22460810858,
  22422076347, 22382708989, 22342706116, 22302064907, 22260782437, 22218855705, 22176281585, 22133056822, 22089178070, 22044641865,
  21999444619, 21953582628, 21907052020, 21859848924, 21811969167, 21763408417, 21714162170, 21664225741, 21613594250, 21562262613,
  21510225521, 21457477433, 21404012551, 21349824870, 21294908001, 21239255232, 21182859499, 21125713350, 21067808908, 21009137824,
  20949691223, 20889459666, 20828433003, 20766600321, 20703949824, 20640468675, 20576142811, 20510956657, 20444892780, 20377931362,
  20310048563, 20241781400, 20173128167, 20104087133, 20034656558, 19964896281, 19894833548, 19824373938, 19753515648, 19682252589,
  19610587186, 19538517580, 19466041891, 19393158218, 19319860254, 19246150450, 19172026845, 19097487458, 19022530287, 18947148786,
  18871336326, 18795099949, 18718446782, 18641356214, 18563821386, 18485858845, 18407461700, 18328632490, 18249392904, 18169707167,
  18089568135, 18008978300, 17927945089, 17846456297, 17764509494, 17682102212, 17599231973, 17515896257, 17432097619, 17347833509,
  17263096174, 17177882958, 17092196449, 17006033959, 16919403407, 16832291412, 16744678986, 16656574069, 16567973776, 16478968801,
  16389384840, 16299302176, 16208717794, 16117628639, 16026031612, 15933923572, 15841301334, 15748161669, 15654495398, 15560305106,
  15465587421, 15370338922, 15274556139, 15178235548, 15081367383, 14983954214, 14885992355, 14787478077, 14688407567, 14588770500,
  14488569431, 14387800391, 14286459321, 14184542108, 14082044572, 13978962465, 13875291467, 13771020259, 13666151309, 13560680074,
  13454601930, 13347912172, 13240606013, 13132766354, 13024461568, 12915510311, 12805922189, 12695676917, 12584768990, 12473208188,
  12360973417, 12248058876, 12134553677, 12020356619, 11905461515, 11789862082, 11673551875, 11556524331, 11438772765, 11320307466,
  11201104264, 11081156029, 10960455436, 10839013030, 10716803123, 10593817915, 10470068105, 10345526745, 10220243017, 10094170052,
  9967279583, 9839562594, 9711009795, 9581611677, 9451379338, 9320281854, 9188308930, 9055450011, 8921694203, 8787052802,
  8651491778, 8514999259, 8377563039, 8239204843, 8099895503, 7959569616, 7818267711, 7675963295, 7532619231, 7388261356,
  7242829486, 7096359020, 6948775536, 6800100208, 6650304215, 6499366704, 6347271732, 6193994993, 6039510972, 5883800734,
  5726840605, 5568606041, 5409073271, 5248209936, 5086011945, 4922423912, 4757413946, 4590948423, 4422991537, 4253505016,
  4082448994, 3909779824, 3735451978, 3559416005, 3381630332, 3202022955, 3020531918, 2837090013, 2651623514, 2464051495,
  2274285255, 2082225907, 1887767501, 1690778464, 1491117234, 1288620942, 1083098978, 874327390, 662032368, 445878552,
  225438314, 0]

private def c172_out : List Nat :=
[0, 167233020, 333875210, 499926584, 665387155, 830256933, 994535929, 1158224151, 1321321607, 1483828302,
  1645744240, 1807069424, 1967803855, 2127947531, 2287500450, 2446462606, 2604833993, 2762614601, 2919804419, 3076403433,
  3232411626, 3387828980, 3542655473, 3696891081, 3850535777, 4003589530, 4156052306, 4307924069, 4459204779, 4609894392,
  4759992860, 4909500132, 5058416152, 5206740860, 5354474192, 5501616080, 5648166450, 5794125223, 5939492314, 6084267635,
  6228451090, 6372042577, 6515041988, 6657449208, 6799264116, 6940486581, 7081116466, 7221153625, 7360597901, 7499449147,
  7637707225, 7775372005, 7912443365, 8048921195, 8184805394, 8320095870, 8454792539, 8588895324, 8722404154, 8855318967,
  8987639708, 9119366328, 9250498785, 9381037044, 9510981076, 9640330859, 9769086377, 9897247619, 10024814581, 10151787263,
  10278165674, 10403949825, 10529139734, 10653735424, 10777736922, 10901144262, 11023957482, 11146176626, 11267801742, 11388832881,
  11509270100, 11629113460, 11748363025, 11867018863, 11985081046, 12102549649, 12219424751, 12335706434, 12451394784, 12566489888,
  12680991839, 12794900730, 12908216659, 13020939726, 13133070032, 13244607682, 13355552783, 13465905445, 13575665780, 13684833899,
  13793409917, 13901393950, 14008786115, 14115586531, 14221795317, 14327412595, 14432438486, 14536873114, 14640716601, 14743969072,
  14846630652, 14948701465, 15050181636, 15151071290, 15251370552, 15351079547, 15450198399, 15548727232, 15646666170, 15744015335,
  15840774849, 15936944833, 16032525406, 16127516687, 16221918793, 16315731840, 16408955941, 16501591208, 16593637752, 16685095680,
  16775965099, 16866246115, 16955938837, 17045043372, 17133559823, 17221488289, 17308828867, 17395581649, 17481746725, 17567324179,
  17652314094, 17736716550, 17820531621, 17903759377, 17986399882, 18068453196, 18149919373, 18230798463, 18311090508, 18390795547,
  18469913611, 18548444727, 18626388914, 18703746185, 18780516548, 18856700002, 18932296542, 19007306156, 19081728824, 19155564519,
  19228813205, 19301474837, 19373549365, 19445036727, 19515936854, 19586249666, 19655975076, 19725112985, 19793663286, 19861625861,
  19929000582, 19995787309, 20061985894, 20127596175, 20192617978, 20257051118, 20320895397, 20384150605, 20446816518, 20508892898,
  20570379494, 20631276040, 20691582255, 20751297844, 20810422494, 20868955877, 20926897648, 20984247445, 21041004886, 21097169573,
  21152741087, 21207718989, 21262102821, 21315892102, 21369086330, 21421684980, 21473687501, 21525093318, 21575901830, 21626112407,
  21675724393, 21724737101, 21773149812, 21820961775, 21868172204, 21914780278, 21960785135, 22006185874, 22050981550, 22095171172,
  22138753700, 22181728041, 22224093044, 22265847498, 22306990123, 22347519565, 22387434387, 22426733060, 22465413947, 22503475284,
  22540918438, 22577744758, 22613955577, 22649552207, 22684536303, 22718909668, 22752673545, 22785829159, 22818377694, 22850320340,
  22881658269, 22912392637, 22942524580, 22972055192, 23000985575, 23029316813, 23057049972, 23084186100, 23110726201, 23136671235,
  23162022197, 23186780118, 23210945902, 23234520410, 23257504592, 23279899354, 23301705610, 23322924396, 23343556534, 23363602799,
  23383063976, 23401940890, 23420234288, 23437944900, 23455073437, 23471620592, 23487587039, 23502973462, 23517780527, 23532008852,
  23545659034, 23558731683, 23571227390, 23583146787, 23594490426, 23605258745, 23615452226, 23625071330, 23634117044, 23642589336,
  23650488640, 23657815370, 23664569921, 23670752666, 23676363959, 23681404133, 23685873500, 23689772317, 23693100854, 23695859361,
  23698048066, 23699667175, 23700716873, 23701197287, 23701108558, 23700450805, 23699224125, 23697428592, 23695064218, 23692131032,
  23688629039, 23684558220, 23679918533, 23674709911, 23668932263, 23662585473, 23655669361, 23648183762, 23640128485, 23631503313,
  23622308004, 23612542290, 23602206384, 23591300898, 23579825384, 23567779454, 23555162603, 23541974298, 23528214066, 23513881314,
  23498975418, 23483496276, 23467443199, 23450815465, 23433612320, 23415832977, 23397476615, 23378542380, 23359029482, 23338936995,
  23318263957, 23297009370, 23275172301, 23252751675, 23229746377, 23206155362, 23181977432, 23157211683, 23131856945, 23105911889,
  23079375141, 23052245283, 23024520848, 22996200443, 22967282502, 22937765410, 22907647500, 22876927050, 22845602414, 22813671759,
  22781133192, 22747984761, 22714224651, 22679850888, 22644861131, 22609253286, 22573025118, 22536174189, 22498698225, 22460594617,
  22421860975, 22382494491, 22342492496, 22301852170, 22260570587, 22218644746, 22176071522, 22132847660, 22088969813, 22044434517,
  21999238185, 21953377112, 21906847427, 21859645258, 21811766433, 21763206619, 21713961313, 21664025829, 21613395287, 21562064602,
  21510028467, 21457281340, 21403817423, 21349630711, 21294714815, 21239063023, 21182668271, 21125523108, 21067619655, 21008949564,
  20949503960, 20889273404, 20828247746, 20766416074, 20703766590, 20640286458, 20575961614, 20510776484, 20444713635, 20377753249,
  20309871486, 20241605358, 20172953161, 20103913163, 20034483624, 19964724383, 19894662686, 19824204111, 19753346856, 19682084832,
  19610420465, 19538351895, 19465877241, 19392994604, 19319697675, 19245988906, 19171866337, 19097327985, 19022371849, 18946991384,
  18871179959, 18794944618, 18718292487, 18641202954, 18563669161, 18485707656, 18407311546, 18328483371, 18249244821, 18169560120,
  18089422124, 18008833325, 17927801150, 17846313394, 17764367627, 17681961381, 17599092178, 17515757498, 17431959895, 17347696821,
  17262960522, 17177748342, 17092062869, 17005901414, 16919271898, 16832160938, 16744549548, 16656445666, 16567846409, 16478842469,
  16389259543, 16299177915, 16208594569, 16117506449, 16025910458, 15933803454, 15841182252, 15748043623, 15654378388, 15560189131,
  15465472481, 15370225018, 15274443270, 15178123714, 15081256585, 14983844451, 14885883627, 14787370384, 14688300910, 14588664878,
  14488464844, 14387696840, 14286356805, 14184440627, 14081944126, 13978863055, 13875193093, 13770922920, 13666055005, 13560584805,
  13454507697, 13347818975, 13240513852, 13132675229, 13024371479, 12915421257, 12805834171, 12695589935, 12584683043, 12473123276,
  12360889540, 12247976035, 12134471871, 12020275849, 11905381781, 11789783384, 11673474213, 11556447705, 11438697174, 11320232911,
  11201030744, 11081083544, 10960383986, 10838942616, 10716733745, 10593749573, 10470000798, 10345460473, 10220177781, 10094105851,
  9967216418, 9839500464, 9710948700, 9581551618, 9451320315, 9320223866, 9188251977, 9055394094, 8921639321, 8786998955,
  8651438966, 8514947482, 8377512298, 8239155138, 8099846833, 7959521982, 7818221113, 7675917733, 7532574705, 7388217866,
  7242787031, 7096317600, 6948735151, 6800060858, 6650265901, 6499329425, 6347235489, 6193959785, 6039476800, 5883767598,
  5726808504, 5568574975, 5409043241, 5248180941, 5085983986, 4922396988, 4757388057, 4590923569, 4422967718, 4253482232,
  4082427246, 3909759112, 3735432302, 3559397364, 3381612726, 3202006385, 3020516383, 2837075514, 2651610050, 2464039067,
  2274273863, 2082215551, 1887758180, 1690770179, 1491109985, 1288614728, 1083093800, 874323247, 662029261, 445876481,
  225437279, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 561 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 431 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 98579865 99344050 1000000 tailC_130_1024 431 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 286069222634 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    286069222634 * 764185 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 561, (runPrimalTours 561 130 1024 100 (gsInitList180 561)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 561) (b := 130) (epsP := 1024) (s_sub_b := 431) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 98579865) (bp := 99344050) (p := 764185) (q := 1000000)
    (D := 1000000000) (A := 286069222634) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 561 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 392) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 561 170 44000 2 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 391) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 561 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 390) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 561 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 389) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 561 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 389) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 561 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 561 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 561 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 561 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 561 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 561 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 561 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 561 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 167232978 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 561 W14_D_FIN W14_EPS_172 (runCone 561 w14OuterCone c172_out) = 167232978 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 167232978 D24 (1460512 * 1460512) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 561 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 561 561 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 561 561 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 561, (gsSchedUQ24_180 561 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 561 w14OuterStages = (runPrimalTours 561 172 W14_EPS_172 22 (runPrimalTours 561 171 W14_EPS_172 3 (runPrimalTours 561 170 W14_EPS_172 2 (runPrimalTours 561 169 W14_EPS_172 4 (runPrimalTours 561 130 W14_EPS_PRE 100 (gsInitList180 561)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 561 w14OuterStages = (runPrimalTours 561 172 44000 22 (runPrimalTours 561 171 44000 3 (runPrimalTours 561 170 44000 2 (runPrimalTours 561 169 44000 4 (runPrimalTours 561 130 1024 100 (gsInitList180 561)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 561, (runPrimalTours 561 169 44000 4 (runPrimalTours 561 130 1024 100 (gsInitList180 561))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 561, (runPrimalTours 561 170 44000 2 (runPrimalTours 561 169 44000 4 (runPrimalTours 561 130 1024 100 (gsInitList180 561)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  have h3 : ∀ r ≤ 561, (runPrimalTours 561 171 44000 3 (runPrimalTours 561 170 44000 2 (runPrimalTours 561 169 44000 4 (runPrimalTours 561 130 1024 100 (gsInitList180 561))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 561 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 561) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 561) (le_refl 561)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 561) (le_refl 561)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 167232978 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 561 W14_D_FIN W14_EPS_172
            (runCone 561 w14OuterCone (gsSchedUQ24_180 561 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 561 W14_D_FIN W14_EPS_172 (runCone 561 w14OuterCone c172_out) := hmono_n
      _ = 167232978 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((167232978 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1460512 * 1460512 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
