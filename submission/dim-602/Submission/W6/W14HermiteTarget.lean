import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 602` Hermite Multiplier (`gamma = 2088887 / 10000 = 208.888700`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x6 -> 171x2 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `179241007` (`gamma_exact = 208.888011 <= 208.888700`).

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
def W14_GAMMA_NUM : Nat := 2088887
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 6 W14_EPS_172
  , .primal 171 2 W14_EPS_172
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
[0, 1518058688, 3031065600, 4539020736, 6041924096, 7539775680, 9032575488, 10520323520, 12003019776, 13480664256,
  14953256960, 16420797888, 17883287040, 19340724416, 20793110016, 22240443840, 23682725888, 25119956160, 26552134656, 27979261376,
  29401336320, 30818359488, 32230330880, 33637250496, 35039118336, 36435934400, 37827698688, 39214411200, 40596071936, 41972680896,
  43344238080, 44710743488, 46072197120, 47428598976, 48779949056, 50126247360, 51467493888, 52803688640, 54134831616, 55460922816,
  56781962240, 58097949888, 59408885760, 60714769856, 62015602176, 63311382720, 64602111488, 65887788480, 67168413696, 68443987136,
  69714508800, 70979978688, 72240396800, 73495763136, 74746077696, 75991340480, 77231551488, 78466710720, 79696818176, 80921873856,
  82141877760, 83356829888, 84566730240, 85771578816, 86971375616, 88166120640, 89355813888, 90540455360, 91720045056, 92894582976,
  94064069120, 95228503488, 96387886080, 97542216896, 98691495936, 99835723200, 100974898688, 102109022400, 103238094336, 104362114496,
  105481082880, 106594999488, 107703864320, 108807677376, 109906438656, 111000148160, 112088805888, 113172411840, 114250966016, 115324468416,
  116392919040, 117456317888, 118514664960, 119567960256, 120616203776, 121659395520, 122697535488, 123730623680, 124758660096, 125781644736,
  126799577600, 127812458688, 128820288000, 129823065536, 130820791296, 131813465280, 132801087488, 133783657920, 134761176576, 135733643456,
  136701058560, 137663421888, 138620733440, 139572993216, 140520201216, 141462357440, 142399461888, 143331514560, 144258515456, 145180464576,
  146097361920, 147009207488, 147916001280, 148817743296, 149714433536, 150606072000, 151492658688, 152374193600, 153250676736, 154122108096,
  154988487680, 155849815488, 156706091520, 157557315776, 158403488256, 159244608960, 160080677888, 160911695040, 161737660416, 162558574016,
  163374435840, 164185245888, 164991004160, 165791710656, 166587365376, 167377968320, 168163519488, 168944018880, 169719466496, 170489862336,
  171255206400, 172015498688, 172770739200, 173520927936, 174266064896, 175006150080, 175741183488, 176471165120, 177196094976, 177915973056,
  178630799360, 179340573888, 180045296640, 180744967616, 181439586816, 182129154240, 182813669888, 183493133760, 184167545856, 184836906176,
  185501214720, 186160471488, 186814676480, 187463829696, 188107931136, 188746980800, 189380978688, 190009924800, 190633819136, 191252661696,
  191866452480, 192475191488, 193078878720, 193677514176, 194271097856, 194859629760, 195443109888, 196021538240, 196594914816, 197163239616,
  197726512640, 198284733888, 198837903360, 199386021056, 199929086976, 200467101120, 201000063488, 201527974080, 202050832896, 202568639936,
  203081395200, 203589098688, 204091750400, 204589350336, 205081898496, 205569394880, 206051839488, 206529232320, 207001573376, 207468862656,
  207931100160, 208388285888, 208840419840, 209287502016, 209729532416, 210166511040, 210598437888, 211025312960, 211447136256, 211863907776,
  212275627520, 212682295488, 213083911680, 213480476096, 213871988736, 214258449600, 214639858688, 215016216000, 215387521536, 215753775296,
  216114977280, 216471127488, 216822225920, 217168272576, 217509267456, 217845210560, 218176101888, 218501941440, 218822729216, 219138465216,
  219449149440, 219754781888, 220055362560, 220350891456, 220641368576, 220926793920, 221207167488, 221482489280, 221752759296, 222017977536,
  222278144000, 222533258688, 222783321600, 223028332736, 223268292096, 223503199680, 223733055488, 223957859520, 224177611776, 224392312256,
  224601960960, 224806557888, 225006103040, 225200596416, 225390038016, 225574427840, 225753765888, 225928052160, 226097286656, 226261469376,
  226420600320, 226574679488, 226723706880, 226867682496, 227006606336, 227140478400, 227269298688, 227393067200, 227511783936, 227625448896,
  227734062080, 227837623488, 227936133120, 228029590976, 228117997056, 228201351360, 228279653888, 228352904640, 228421103616, 228484250816,
  228542346240, 228595389888, 228643381760, 228686321856, 228724210176, 228757046720, 228784831488, 228807564480, 228825245696, 228837875136,
  228845452800, 228847978688, 228845452800, 228837875136, 228825245696, 228807564480, 228784831488, 228757046720, 228724210176, 228686321856,
  228643381760, 228595389888, 228542346240, 228484250816, 228421103616, 228352904640, 228279653888, 228201351360, 228117997056, 228029590976,
  227936133120, 227837623488, 227734062080, 227625448896, 227511783936, 227393067200, 227269298688, 227140478400, 227006606336, 226867682496,
  226723706880, 226574679488, 226420600320, 226261469376, 226097286656, 225928052160, 225753765888, 225574427840, 225390038016, 225200596416,
  225006103040, 224806557888, 224601960960, 224392312256, 224177611776, 223957859520, 223733055488, 223503199680, 223268292096, 223028332736,
  222783321600, 222533258688, 222278144000, 222017977536, 221752759296, 221482489280, 221207167488, 220926793920, 220641368576, 220350891456,
  220055362560, 219754781888, 219449149440, 219138465216, 218822729216, 218501941440, 218176101888, 217845210560, 217509267456, 217168272576,
  216822225920, 216471127488, 216114977280, 215753775296, 215387521536, 215016216000, 214639858688, 214258449600, 213871988736, 213480476096,
  213083911680, 212682295488, 212275627520, 211863907776, 211447136256, 211025312960, 210598437888, 210166511040, 209729532416, 209287502016,
  208840419840, 208388285888, 207931100160, 207468862656, 207001573376, 206529232320, 206051839488, 205569394880, 205081898496, 204589350336,
  204091750400, 203589098688, 203081395200, 202568639936, 202050832896, 201527974080, 201000063488, 200467101120, 199929086976, 199386021056,
  198837903360, 198284733888, 197726512640, 197163239616, 196594914816, 196021538240, 195443109888, 194859629760, 194271097856, 193677514176,
  193078878720, 192475191488, 191866452480, 191252661696, 190633819136, 190009924800, 189380978688, 188746980800, 188107931136, 187463829696,
  186814676480, 186160471488, 185501214720, 184836906176, 184167545856, 183493133760, 182813669888, 182129154240, 181439586816, 180744967616,
  180045296640, 179340573888, 178630799360, 177915973056, 177196094976, 176471165120, 175741183488, 175006150080, 174266064896, 173520927936,
  172770739200, 172015498688, 171255206400, 170489862336, 169719466496, 168944018880, 168163519488, 167377968320, 166587365376, 165791710656,
  164991004160, 164185245888, 163374435840, 162558574016, 161737660416, 160911695040, 160080677888, 159244608960, 158403488256, 157557315776,
  156706091520, 155849815488, 154988487680, 154122108096, 153250676736, 152374193600, 151492658688, 150606072000, 149714433536, 148817743296,
  147916001280, 147009207488, 146097361920, 145180464576, 144258515456, 143331514560, 142399461888, 141462357440, 140520201216, 139572993216,
  138620733440, 137663421888, 136701058560, 135733643456, 134761176576, 133783657920, 132801087488, 131813465280, 130820791296, 129823065536,
  128820288000, 127812458688, 126799577600, 125781644736, 124758660096, 123730623680, 122697535488, 121659395520, 120616203776, 119567960256,
  118514664960, 117456317888, 116392919040, 115324468416, 114250966016, 113172411840, 112088805888, 111000148160, 109906438656, 108807677376,
  107703864320, 106594999488, 105481082880, 104362114496, 103238094336, 102109022400, 100974898688, 99835723200, 98691495936, 97542216896,
  96387886080, 95228503488, 94064069120, 92894582976, 91720045056, 90540455360, 89355813888, 88166120640, 86971375616, 85771578816,
  84566730240, 83356829888, 82141877760, 80921873856, 79696818176, 78466710720, 77231551488, 75991340480, 74746077696, 73495763136,
  72240396800, 70979978688, 69714508800, 68443987136, 67168413696, 65887788480, 64602111488, 63311382720, 62015602176, 60714769856,
  59408885760, 58097949888, 56781962240, 55460922816, 54134831616, 52803688640, 51467493888, 50126247360, 48779949056, 47428598976,
  46072197120, 44710743488, 43344238080, 41972680896, 40596071936, 39214411200, 37827698688, 36435934400, 35039118336, 33637250496,
  32230330880, 30818359488, 29401336320, 27979261376, 26552134656, 25119956160, 23682725888, 22240443840, 20793110016, 19340724416,
  17883287040, 16420797888, 14953256960, 13480664256, 12003019776, 10520323520, 9032575488, 7539775680, 6041924096, 4539020736,
  3031065600, 1518058688, 0]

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
[0, 217159512, 433599467, 649319862, 864320695, 1078601963, 1292163664, 1505005795, 1717128354, 1928531340,
  2139214750, 2349178583, 2558422838, 2766947513, 2974752607, 3181838120, 3388204051, 3593850399, 3798777165, 4002984349,
  4206471951, 4409239971, 4611288411, 4812617272, 5013226555, 5213116262, 5412286395, 5610736956, 5808467948, 6005479373,
  6201771235, 6397343537, 6592196283, 6786329477, 6979743123, 7172437225, 7364411788, 7555666818, 7746202319, 7936018297,
  8125114758, 8313491708, 8501149153, 8688087100, 8874305555, 9059804526, 9244584019, 9428644042, 9611984602, 9794605707,
  9976507364, 10157689581, 10338152366, 10517895728, 10696919674, 10875224212, 11052809350, 11229675097, 11405821460, 11581248448,
  11755956068, 11929944328, 12103213236, 12275762799, 12447593024, 12618703918, 12789095488, 12958767740, 13127720679, 13295954311,
  13463468641, 13630263674, 13796339413, 13961695861, 14126333021, 14290250894, 14453449481, 14615928782, 14777688796, 14938729521,
  15099050954, 15258653091, 15417535925, 15575699450, 15733143657, 15889868535, 16045874073, 16201160257, 16355727071, 16509574500,
  16662702526, 16815111130, 16966800293, 17117769994, 17268020213, 17417550928, 17566362117, 17714453758, 17861825829, 18008478307,
  18154411170, 18299624395, 18444117961, 18587891845, 18730946026, 18873280482, 19014895193, 19155790139, 19295965301, 19435420660,
  19574156199, 19712171900, 19849467747, 19986043726, 20121899822, 20257036022, 20391452315, 20525148689, 20658125136, 20790381647,
  20921918215, 21052734834, 21182831500, 21312208209, 21440864961, 21568801754, 21696018590, 21822515472, 21948292403, 22073349389,
  22197686437, 22321303556, 22444200756, 22566378049, 22687835448, 22808572967, 22928590623, 23047888433, 23166466417, 23284324595,
  23401462988, 23517881621, 23633580517, 23748559703, 23862819205, 23976359052, 24089179273, 24201279899, 24312660961, 24423322492,
  24533264526, 24642487097, 24750990240, 24858773992, 24965838389, 25072183469, 25177809269, 25282715829, 25386903187, 25490371383,
  25593120457, 25695150448, 25796461396, 25897053341, 25996926323, 26096080382, 26194515557, 26292231886, 26389229409, 26485508163,
  26581068185, 26675909511, 26770032177, 26863436217, 26956121663, 27048088547, 27139336899, 27229866748, 27319678120, 27408771039,
  27497145528, 27584801607, 27671739294, 27757958604, 27843459549, 27928242138, 28012306377, 28095652269, 28178279813, 28260189004,
  28341379833, 28421852286, 28501606346, 28580641990, 28658959190, 28736557914, 28813438122, 28889599770, 28965042806, 29039767173,
  29113772806, 29187059633, 29259627574, 29331476541, 29402606436, 29473017153, 29542708577, 29611680581, 29679933028, 29747465768,
  29814278641, 29880371472, 29945744072, 30010396237, 30074327747, 30137538364, 30200027867, 30261796054, 30322842741, 30383167760,
  30442770957, 30501652197, 30559811363, 30617248350, 30673963067, 30729955438, 30785225400, 30839772906, 30893597920, 30946700419,
  30999080394, 31050737847, 31101672792, 31151885253, 31201375267, 31250142880, 31298188149, 31345511141, 31392111931, 31437990604,
  31483147254, 31527581983, 31571294901, 31614286126, 31656555782, 31698104001, 31738930921, 31779036687, 31818421449, 31857085364,
  31895028592, 31932251299, 31968753655, 32004535834, 32039598015, 32073940378, 32107563114, 32140466424, 32172650512, 32204115583,
  32234861842, 32264889495, 32294198748, 32322789807, 32350662878, 32377818170, 32404255890, 32429976245, 32454979439, 32479265672,
  32502835142, 32525688043, 32547824567, 32569244901, 32589949229, 32609937728, 32629210572, 32647767929, 32665609960, 32682736823,
  32699148667, 32714845638, 32729827875, 32744095509, 32757648663, 32770487450, 32782611975, 32794022332, 32804718607, 32814700874,
  32823969196, 32832523624, 32840364198, 32847490946, 32853903882, 32859603007, 32864588309, 32868859762, 32872417324, 32875260936,
  32877390525, 32878805999, 32879507249, 32879494148, 32878766550, 32877324290, 32875167181, 32872295016, 32868707566, 32864404579,
  32859385780, 32853650869, 32847199520, 32840031382, 32832146074, 32823543188, 32814222287, 32804182902, 32793424534, 32781946648,
  32769748675, 32756830009, 32743190005, 32728827979, 32713743203, 32697934907, 32681402273, 32664144436, 32646160480, 32627449433,
  32608010267, 32587841892, 32566943155, 32545312833, 32522949631, 32499852174, 32476019002, 32451448565, 32426139211, 32400089179,
  32373296588, 32345759420, 32317475507, 32288442504, 32258657856, 32228123687, 32196842164, 32164815335, 32132045086, 32098533350,
  32064282024, 32029293686, 31993569554, 31957111455, 31919921178, 31882000475, 31843351061, 31803974613, 31763872771, 31723047138,
  31681499234, 31639230587, 31596242687, 31552536986, 31508114899, 31462977803, 31417126989, 31370563757, 31323289371, 31275305054,
  31226611992, 31177211282, 31127104032, 31076291311, 31024774149, 30972553537, 30919630424, 30866005722, 30811680301, 30756654937,
  30700930420, 30644507499, 30587386881, 30529569232, 30471055175, 30411845968, 30351943384, 30291347787, 30230059614, 30168079140,
  30105406598, 30042042293, 29977986366, 29913238912, 29847800711, 29781671759, 29714852004, 29647341347, 29579139638, 29510246680,
  29440662226, 29370386108, 29299417976, 29227757427, 29155404004, 29082357335, 29008616855, 28934181941, 28859052058, 28783226469,
  28706704820, 28629486399, 28551570283, 28472955487, 28393640961, 28313625591, 28232908356, 28151488007, 28069363224, 27986532616,
  27902994719, 27818748168, 27733791347, 27648122560, 27561740032, 27474642167, 27386827158, 27298292710, 27209036856, 27119057440,
  27028352039, 26936918447, 26844754011, 26751856372, 26658222617, 26563850018, 26468735646, 26372876436, 26276269222, 26178910678,
  26080797305, 25981925488, 25882291457, 25781891282, 25680720881, 25578775956, 25476052210, 25372544953, 25268249287, 25163160093,
  25057272017, 24950579452, 24843076529, 24734757088, 24625614667, 24515642475, 24404833454, 24293180048, 24180674283, 24067307730,
  23953071461, 23837955995, 23721951245, 23605046441, 23487230086, 23368489762, 23248812063, 23128182438, 23006584990, 22884002233,
  22760414726, 22635800625, 22510135019, 22383388212, 22256165756, 22128475575, 22000304288, 21871632912, 21742469388, 21612810835,
  21482747949, 21352106430, 21220966563, 21089325336, 20957179697, 20824526551, 20691362759, 20557685140, 20423490467, 20288769565,
  20153525022, 20017753470, 19881451491, 19744615618, 19607242332, 19469321870, 19330856805, 19191843456, 19052278097, 18912156920,
  18771469603, 18630218705, 18488400262, 18346010218, 18203044465, 18059498828, 17915369063, 17770650855, 17625332889, 17479417638,
  17332900564, 17185777048, 17038042391, 16889691810, 16740808212, 16591459976, 16441465762, 16290835183, 16139547960, 15987598593,
  15834996869, 15681721700, 15527767292, 15373222762, 15217986918, 15062053579, 14905416469, 14748069151, 14590005068, 14431217544,
  14271716876, 14111478902, 13950496500, 13788762353, 13626287017, 13463044812, 13299027947, 13134247131, 12968675426, 12802362025,
  12635260069, 12467341302, 12298596719, 12129017042, 11958592775, 11787335028, 11615212890, 11442216080, 11268334056, 11093555939,
  10917893039, 10741311343, 10563798995, 10385343806, 10205967518, 10025640980, 9844298810, 9661981557, 9478662747, 9294305266,
  9108934973, 8922491708, 8735010895, 8546418139, 8356734641, 8165931609, 7973988220, 7780888565, 7586608370, 7391122157,
  7194411030, 6996451354, 6797218629, 6596689131, 6394830549, 6191638847, 5987058694, 5781058261, 5573603990, 5364660147,
  5154188537, 4942149380, 4728499122, 4513192336, 4296179685, 4077419721, 3856840582, 3634380468, 3409972351, 3183542710,
  2955010855, 2724288360, 2491276664, 2255870207, 2017937894, 1777338761, 1533910704, 1287464138, 1037776543, 784576257,
  527531503, 266221814, 0]

private def eVec130 : List Nat :=
[0, 7282314, 14546880, 21793532, 29022109, 36232448, 43424386, 50597764, 57752421, 64888199,
  72004939, 79102486, 86180683, 93239374, 100278407, 107297627, 114296882, 121276022, 128234895, 135173352,
  142091245, 148988427, 155864751, 162720070, 169554242, 176367121, 183158565, 189928433, 196676583, 203402877,
  210107174, 216789337, 223449230, 230086716, 236701660, 243293929, 249863388, 256409908, 262933355, 269433600,
  275910514, 282363970, 288793839, 295199995, 301582314, 307940671, 314274943, 320585007, 326870743, 333132030,
  339368749, 345580782, 351768011, 357930320, 364067593, 370179717, 376266578, 382328063, 388364061, 394374462,
  400359156, 406318035, 412250991, 418157918, 424038711, 429893264, 435721475, 441523240, 447298459, 453047030,
  458768854, 464463833, 470131868, 475772864, 481386724, 486973354, 492532659, 498064548, 503568928, 509045709,
  514494800, 519916114, 525309561, 530675055, 536012510, 541321842, 546602965, 551855797, 557080256, 562276260,
  567443730, 572582586, 577692750, 582774146, 587826696, 592850325, 597844960, 602810528, 607746955, 612654172,
  617532108, 622380693, 627199860, 631989542, 636749673, 641480188, 646181023, 650852114, 655493401, 660104822,
  664686317, 669237828, 673759297, 678250667, 682711883, 687142890, 691543634, 695914063, 700254125, 704563769,
  708842947, 713091610, 717309711, 721497202, 725654039, 729780178, 733875574, 737940187, 741973974, 745976895,
  749948911, 753889985, 757800077, 761679154, 765527179, 769344118, 773129937, 776884606, 780608092, 784300366,
  787961398, 791591159, 795189624, 798756765, 802292557, 805796976, 809269999, 812711602, 816121766, 819500469,
  822847691, 826163415, 829447622, 832700296, 835921421, 839110983, 842268967, 845395361, 848490152, 851553329,
  854584882, 857584802, 860553081, 863489710, 866394684, 869267996, 872109641, 874919617, 877697918, 880444544,
  883159493, 885842764, 888494358, 891114275, 893702519, 896259091, 898783995, 901277236, 903738819, 906168750,
  908567037, 910933686, 913268707, 915572109, 917843901, 920084095, 922292703, 924469737, 926615210, 928729135,
  930811529, 932862406, 934881783, 936869676, 938826103, 940751083, 942644634, 944506777, 946337533, 948136921,
  949904965, 951641687, 953347111, 955021260, 956664159, 958275834, 959856310, 961405614, 962923774, 964410818,
  965866774, 967291671, 968685540, 970048411, 971380316, 972681285, 973951352, 975190552, 976398919, 977576493,
  978723309, 979839409, 980924833, 981979622, 983003820, 983997471, 984960620, 985893314, 986795601, 987667528,
  988509147, 989320506, 990101659, 990852657, 991573555, 992264407, 992925269, 993556197, 994157249, 994728483,
  995269958, 995781734, 996263872, 996716434, 997139483, 997533081, 997897292, 998232183, 998537817, 998814261,
  999061583, 999279849, 999469129, 999629491, 999761006, 999863743, 999937773, 999983168, 1000000000, 999988342,
  999948267, 999879850, 999783163, 999658283, 999505285, 999324245, 999115240, 998878345, 998613640, 998321201,
  998001107, 997653437, 997278269, 996875685, 996445762, 995988583, 995504228, 994992777, 994454313, 993888918,
  993296672, 992677660, 992031964, 991359666, 990660852, 989935603, 989184005, 988406141, 987602097, 986771956,
  985915805, 985033727, 984125810, 983192138, 982232798, 981247875, 980237457, 979201629, 978140478, 977054091,
  975942556, 974805959, 973644388, 972457930, 971246673, 970010704, 968750112, 967464984, 966155409, 964821474,
  963463268, 962080880, 960674397, 959243908, 957789502, 956311267, 954809292, 953283665, 951734476, 950161814,
  948565766, 946946422, 945303871, 943638201, 941949502, 940237862, 938503370, 936746115, 934966186, 933163672,
  931338661, 929491242, 927621504, 925729536, 923815426, 921879263, 919921136, 917941132, 915939341, 913915850,
  911870749, 909804124, 907716065, 905606660, 903475996, 901324236, 899151544, 896958080, 894744005, 892509475,
  890254650, 887979684, 885684734, 883369952, 881035491, 878681503, 876308138, 873915544, 871503870, 869073263,
  866623868, 864155830, 861669291, 859164396, 856641283, 854100095, 851540969, 848964044, 846369457, 843757343,
  841127838, 838481075, 835817186, 833136305, 830438560, 827724083, 824993002, 822245444, 819481536, 816701404,
  813905173, 811092967, 808264909, 805421119, 802561721, 799686833, 796796574, 793891064, 790970418, 788034755,
  785084189, 782118834, 779138805, 776144215, 773135175, 770111797, 767074191, 764022466, 760956731, 757877094,
  754783661, 751676540, 748555834, 745421649, 742274089, 739113255, 735939251, 732752178, 729552135, 726339224,
  723113542, 719875189, 716624261, 713360855, 710085068, 706796995, 703496729, 700184365, 696859996, 693523715,
  690175612, 686815779, 683444306, 680061283, 676666798, 673260940, 669843796, 666415453, 662975997, 659525513,
  656064087, 652591802, 649108743, 645614991, 642110630, 638595740, 635070403, 631534699, 627988709, 624432510,
  620866182, 617289802, 613703448, 610107197, 606501124, 602885306, 599259816, 595624731, 591980122, 588326064,
  584662630, 580989891, 577307919, 573616785, 569916560, 566207313, 562489114, 558762032, 555026134, 551281490,
  547528166, 543766228, 539995744, 536216779, 532429398, 528633665, 524829646, 521017404, 517197002, 513368503,
  509531969, 505687462, 501835043, 497974774, 494114505, 490254236, 486393967, 482533698, 478673429, 474813160,
  470952891, 467092622, 463232353, 459372084, 455511815, 451651546, 447791277, 443931008, 440070739, 436210470,
  432350201, 428489932, 424629663, 420769394, 416909125, 413048856, 409188587, 405328318, 401468049, 397607780,
  393747511, 389887242, 386026973, 382166704, 378306435, 374446166, 370585897, 366725628, 362865359, 359005090,
  355144821, 351284552, 347424283, 343564014, 339703745, 335843476, 331983207, 328122938, 324262669, 320402400,
  316542131, 312681862, 308821593, 304961324, 301101055, 297240786, 293380517, 289520248, 285659979, 281799710,
  277939440, 274079170, 270218900, 266358630, 262498360, 258638090, 254777820, 250917550, 247057280, 243197010,
  239336740, 235476470, 231616200, 227755930, 223895660, 220035390, 216175120, 212314850, 208454580, 204594310,
  200734040, 196873770, 193013500, 189153230, 185292960, 181432690, 177572420, 173712150, 169851880, 165991610,
  162131340, 158271070, 154410800, 150550530, 146690260, 142829990, 138969720, 135109450, 131249180, 127388910,
  123528640, 119668370, 115808100, 111947830, 108087560, 104227290, 100367020, 96506750, 92646480, 88786210,
  84925940, 81065670, 77205400, 73345130, 69484860, 65624590, 61764320, 57904050, 54043780, 50183510,
  46323240, 42462970, 38602700, 34742430, 30882160, 27021890, 23161620, 19301350, 15441080, 11580810,
  7720540, 3860270, 0]

private def u130 : List Nat :=
[0, 217159513, 433599468, 649319863, 864320696, 1078601964, 1292163666, 1505005797, 1717128356, 1928531342,
  2139214752, 2349178585, 2558422841, 2766947516, 2974752610, 3181838123, 3388204054, 3593850403, 3798777169, 4002984353,
  4206471955, 4409239975, 4611288415, 4812617277, 5013226560, 5213116267, 5412286400, 5610736961, 5808467953, 6005479379,
  6201771241, 6397343543, 6592196289, 6786329483, 6979743129, 7172437232, 7364411795, 7555666825, 7746202326, 7936018304,
  8125114765, 8313491716, 8501149161, 8688087108, 8874305563, 9059804534, 9244584027, 9428644051, 9611984611, 9794605716,
  9976507373, 10157689590, 10338152375, 10517895737, 10696919684, 10875224222, 11052809360, 11229675107, 11405821470, 11581248458,
  11755956079, 11929944339, 12103213247, 12275762810, 12447593035, 12618703929, 12789095499, 12958767752, 13127720691, 13295954323,
  13463468653, 13630263686, 13796339425, 13961695873, 14126333034, 14290250907, 14453449494, 14615928795, 14777688809, 14938729534,
  15099050967, 15258653104, 15417535939, 15575699464, 15733143671, 15889868549, 16045874087, 16201160271, 16355727085, 16509574515,
  16662702541, 16815111145, 16966800308, 17117770009, 17268020228, 17417550943, 17566362132, 17714453774, 17861825845, 18008478323,
  18154411186, 18299624411, 18444117977, 18587891861, 18730946042, 18873280499, 19014895210, 19155790156, 19295965318, 19435420677,
  19574156216, 19712171917, 19849467764, 19986043743, 20121899840, 20257036040, 20391452333, 20525148707, 20658125154, 20790381665,
  20921918233, 21052734852, 21182831518, 21312208228, 21440864980, 21568801773, 21696018609, 21822515491, 21948292422, 22073349408,
  22197686456, 22321303575, 22444200775, 22566378069, 22687835468, 22808572987, 22928590643, 23047888453, 23166466437, 23284324615,
  23401463008, 23517881641, 23633580537, 23748559723, 23862819226, 23976359073, 24089179294, 24201279920, 24312660982, 24423322513,
  24533264547, 24642487118, 24750990261, 24858774013, 24965838410, 25072183490, 25177809291, 25282715851, 25386903209, 25490371405,
  25593120479, 25695150470, 25796461418, 25897053363, 25996926345, 26096080404, 26194515579, 26292231908, 26389229431, 26485508186,
  26581068208, 26675909534, 26770032200, 26863436240, 26956121686, 27048088570, 27139336922, 27229866771, 27319678143, 27408771062,
  27497145551, 27584801630, 27671739317, 27757958627, 27843459572, 27928242162, 28012306401, 28095652293, 28178279837, 28260189028,
  28341379857, 28421852310, 28501606370, 28580642014, 28658959214, 28736557938, 28813438146, 28889599794, 28965042830, 29039767197,
  29113772830, 29187059657, 29259627598, 29331476565, 29402606460, 29473017177, 29542708601, 29611680606, 29679933053, 29747465793,
  29814278666, 29880371497, 29945744097, 30010396262, 30074327772, 30137538389, 30200027892, 30261796079, 30322842766, 30383167785,
  30442770982, 30501652222, 30559811388, 30617248375, 30673963092, 30729955463, 30785225425, 30839772931, 30893597945, 30946700444,
  30999080419, 31050737872, 31101672817, 31151885278, 31201375292, 31250142905, 31298188174, 31345511166, 31392111956, 31437990629,
  31483147279, 31527582008, 31571294926, 31614286151, 31656555807, 31698104026, 31738930946, 31779036712, 31818421474, 31857085389,
  31895028617, 31932251324, 31968753680, 32004535859, 32039598040, 32073940403, 32107563139, 32140466449, 32172650537, 32204115608,
  32234861867, 32264889520, 32294198773, 32322789832, 32350662903, 32377818195, 32404255915, 32429976270, 32454979464, 32479265697,
  32502835167, 32525688068, 32547824592, 32569244926, 32589949254, 32609937753, 32629210597, 32647767954, 32665609985, 32682736848,
  32699148692, 32714845663, 32729827900, 32744095534, 32757648688, 32770487475, 32782612000, 32794022357, 32804718632, 32814700899,
  32823969221, 32832523649, 32840364223, 32847490971, 32853903907, 32859603032, 32864588334, 32868859787, 32872417349, 32875260961,
  32877390550, 32878806024, 32879507274, 32879494173, 32878766575, 32877324315, 32875167206, 32872295041, 32868707591, 32864404604,
  32859385805, 32853650894, 32847199545, 32840031406, 32832146098, 32823543212, 32814222311, 32804182926, 32793424558, 32781946672,
  32769748699, 32756830033, 32743190029, 32728828003, 32713743227, 32697934931, 32681402297, 32664144460, 32646160504, 32627449457,
  32608010291, 32587841916, 32566943179, 32545312857, 32522949655, 32499852198, 32476019025, 32451448588, 32426139234, 32400089202,
  32373296611, 32345759443, 32317475530, 32288442527, 32258657879, 32228123710, 32196842187, 32164815358, 32132045109, 32098533373,
  32064282047, 32029293709, 31993569577, 31957111478, 31919921201, 31882000497, 31843351083, 31803974635, 31763872793, 31723047160,
  31681499256, 31639230609, 31596242709, 31552537008, 31508114921, 31462977825, 31417127011, 31370563779, 31323289393, 31275305076,
  31226612014, 31177211303, 31127104053, 31076291332, 31024774170, 30972553558, 30919630445, 30866005743, 30811680322, 30756654958,
  30700930441, 30644507520, 30587386902, 30529569253, 30471055196, 30411845988, 30351943404, 30291347807, 30230059634, 30168079160,
  30105406618, 30042042313, 29977986386, 29913238932, 29847800731, 29781671779, 29714852024, 29647341367, 29579139658, 29510246699,
  29440662245, 29370386127, 29299417995, 29227757446, 29155404023, 29082357354, 29008616874, 28934181960, 28859052077, 28783226488,
  28706704839, 28629486417, 28551570301, 28472955505, 28393640979, 28313625609, 28232908374, 28151488025, 28069363242, 27986532634,
  27902994737, 27818748186, 27733791365, 27648122578, 27561740049, 27474642184, 27386827175, 27298292727, 27209036873, 27119057457,
  27028352056, 26936918464, 26844754028, 26751856389, 26658222634, 26563850034, 26468735662, 26372876452, 26276269238, 26178910694,
  26080797321, 25981925504, 25882291473, 25781891298, 25680720897, 25578775972, 25476052225, 25372544968, 25268249302, 25163160108,
  25057272032, 24950579467, 24843076544, 24734757103, 24625614682, 24515642490, 24404833469, 24293180062, 24180674297, 24067307744,
  23953071475, 23837956009, 23721951259, 23605046455, 23487230100, 23368489776, 23248812077, 23128182452, 23006585003, 22884002246,
  22760414739, 22635800638, 22510135032, 22383388225, 22256165769, 22128475588, 22000304301, 21871632925, 21742469400, 21612810847,
  21482747961, 21352106442, 21220966575, 21089325348, 20957179709, 20824526563, 20691362771, 20557685152, 20423490479, 20288769576,
  20153525033, 20017753481, 19881451502, 19744615629, 19607242343, 19469321881, 19330856816, 19191843467, 19052278108, 18912156930,
  18771469613, 18630218715, 18488400272, 18346010228, 18203044475, 18059498838, 17915369073, 17770650865, 17625332899, 17479417647,
  17332900573, 17185777057, 17038042400, 16889691819, 16740808221, 16591459985, 16441465771, 16290835192, 16139547969, 15987598602,
  15834996877, 15681721708, 15527767300, 15373222770, 15217986926, 15062053587, 14905416477, 14748069159, 14590005076, 14431217552,
  14271716883, 14111478909, 13950496507, 13788762360, 13626287024, 13463044819, 13299027954, 13134247138, 12968675433, 12802362032,
  12635260075, 12467341308, 12298596725, 12129017048, 11958592781, 11787335034, 11615212896, 11442216086, 11268334062, 11093555945,
  10917893045, 10741311348, 10563799000, 10385343811, 10205967523, 10025640985, 9844298815, 9661981562, 9478662752, 9294305271,
  9108934978, 8922491712, 8735010899, 8546418143, 8356734645, 8165931613, 7973988224, 7780888569, 7586608374, 7391122161,
  7194411034, 6996451357, 6797218632, 6596689134, 6394830552, 6191638850, 5987058697, 5781058264, 5573603993, 5364660150,
  5154188540, 4942149383, 4728499124, 4513192338, 4296179687, 4077419723, 3856840584, 3634380470, 3409972353, 3183542712,
  2955010857, 2724288362, 2491276665, 2255870208, 2017937895, 1777338762, 1533910705, 1287464139, 1037776544, 784576258,
  527531504, 266221815, 0]

private def c169_out : List Nat :=
[0, 195610203, 390584270, 584921914, 778622851, 971686796, 1164113468, 1355902585, 1547053867, 1737567036,
  1927441814, 2116677926, 2305275097, 2493233055, 2680551528, 2867230246, 3053268940, 3238667343, 3423425189, 3607542213,
  3791018153, 3973852746, 4156045733, 4337596854, 4518505852, 4698772471, 4878396456, 5057377553, 5235715511, 5413410078,
  5590461004, 5766868041, 5942630942, 6117749461, 6292223353, 6466052374, 6639236282, 6811774835, 6983667793, 7154914917,
  7325515968, 7495470709, 7664778904, 7833440317, 8001454713, 8168821859, 8335541521, 8501613467, 8667037466, 8831813286,
  8995940698, 9159419471, 9322249376, 9484430184, 9645961666, 9806843594, 9967075740, 10126657876, 10285589775, 10443871209,
  10601501950, 10758481770, 10914810441, 11070487736, 11225513425, 11379887280, 11533609071, 11686678569, 11839095542, 11990859759,
  12141970988, 12292428995, 12442233546, 12591384406, 12739881337, 12887724101, 13034912458, 13181446166, 13327324981, 13472548658,
  13617116949, 13761029604, 13904286370, 14046886992, 14188831212, 14330118769, 14470749398, 14610722831, 14750038795, 14888697015,
  15026697211, 15164039098, 15300722386, 15436746779, 15572111977, 15706817672, 15840863550, 15974249290, 16106974562, 16239039051,
  16370442456, 16501184492, 16631264887, 16760683382, 16889439729, 17017533693, 17144965050, 17271733588, 17397839106, 17523281415,
  17648060336, 17772175702, 17895627356, 18018415151, 18140538951, 18261998629, 18382794069, 18502925163, 18622391814, 18741193934,
  18859331443, 18976804271, 19093612357, 19209755649, 19325234103, 19440047684, 19554196364, 19667680124, 19780498952, 19892652843,
  20004141800, 20114965833, 20225124958, 20334619198, 20443448584, 20551613152, 20659112945, 20765948012, 20872118407, 20977624192,
  21082465433, 21186642202, 21290154577, 21393002639, 21495186478, 21596706186, 21697561860, 21797753602, 21897281517, 21996145714,
  22094346308, 22191883416, 22288757160, 22384967665, 22480515059, 22575399474, 22669621044, 22763179907, 22856076203, 22948310074,
  23039881666, 23130791126, 23221038603, 23310624248, 23399548215, 23487810658, 23575411733, 23662351597, 23748630409, 23834248328,
  23919205514, 24003502128, 24087138331, 24170114284, 24252430149, 24334086087, 24415082259, 24495418826, 24575095951, 24654113802,
  24732472546, 24810172348, 24887213372, 24963595779, 25039319729, 25114385380, 25188792886, 25262542402, 25335634081, 25408068072,
  25479844520, 25550963568, 25621425353, 25691230011, 25760377671, 25828868461, 25896702502, 25963879911, 26030400801, 26096265279,
  26161473447, 26226025402, 26289921236, 26353161035, 26415744881, 26477672848, 26538945005, 26599561412, 26659522123, 26718827184,
  26777476634, 26835470503, 26892808813, 26949491578, 27005518803, 27060890484, 27115606607, 27169667148, 27223072075, 27275821344,
  27327914901, 27379352681, 27430134607, 27480260589, 27529730527, 27578544307, 27626701802, 27674202872, 27721047362, 27767235103,
  27812765912, 27857639589, 27901855920, 27945414672, 27988315597, 28030558427, 28072142878, 28113068645, 28153335404, 28192942811,
  28231890500, 28270178084, 28307805151, 28344771265, 28381075966, 28416718767, 28451699153, 28486016581, 28519670477, 28552660237,
  28584985221, 28616644757, 28647638134, 28677964602, 28707623370, 28736613603, 28764934418, 28792584883, 28819564012, 28845870759,
  28871504016, 28896462605, 28920745272, 28944350678, 28967277389, 28989523861, 29011088417, 29031972788, 29052179047, 29071709416,
  29090565547, 29108749071, 29126261572, 29143104640, 29159279844, 29174788734, 29189632838, 29203813638, 29217332622, 29230191258,
  29242390993, 29253933253, 29264819419, 29275050822, 29284628828, 29293554837, 29301830119, 29309455896, 29316433480, 29322764135,
  29328449133, 29333489865, 29337887504, 29341643173, 29344758003, 29347233163, 29349069742, 29350268808, 29350831409, 29350758571,
  29350051300, 29348710611, 29346737498, 29344132903, 29340897747, 29337032960, 29332539451, 29327418171, 29321669986, 29315295644,
  29308295936, 29300671631, 29292424031, 29283553397, 29274060466, 29263945950, 29253210541, 29241854908, 29229879697, 29217285532,
  29204073013, 29190242683, 29175795098, 29160730789, 29145050264, 29128754008, 29111842482, 29094316087, 29076175236, 29057420318,
  29038051698, 29018069716, 28997474649, 28976266788, 28954446398, 28932013718, 28908968962, 28885312318, 28861043948, 28836163987,
  28810672502, 28784569575, 28757855260, 28730529583, 28702592543, 28674044111, 28644884747, 28615115313, 28584735595, 28553745435,
  28522144557, 28489932653, 28457109476, 28423674655, 28389627787, 28354968998, 28319697815, 28283813732, 28247316207, 28210204665,
  28172478494, 28134137047, 28095179741, 28055605854, 28015414626, 27974605258, 27933177019, 27891129029, 27848460367, 27805170182,
  27761257468, 27716721515, 27671561342, 27625775804, 27579363712, 27532323827, 27484654862, 27436355603, 27387424661, 27337860593,
  27287661903, 27236827039, 27185354526, 27133242694, 27080489815, 27027094098, 26973053892, 26918367382, 26863032377, 26807046939,
  26750408984, 26693116222, 26635166529, 26576557437, 26517286702, 26457351654, 26396749762, 26335478341, 26273534599, 26210915664,
  26147618539, 26083640094, 26018977104, 25953626224, 25887583984, 25820846792, 25753410888, 25685272508, 25616427584, 25546871883,
  25476600998, 25405610336, 25333895106, 25261450307, 25188270712, 25114350853, 25039685004, 24964267225, 24888091187, 24811150230,
  24733437337, 24654945095, 24575665658, 24495590700, 24414711359, 24333018199, 24250501062, 24167149012, 24082950213, 23997891773,
  23911959549, 23825137863, 23737409145, 23648753399, 23559146535, 23469150130, 23378824023, 23288195460, 23197170020, 23105745900,
  23013917011, 22921685778, 22829050342, 22736008823, 22642559320, 22548695526, 22454419892, 22359730457, 22264625240, 22169102239,
  22073154908, 21976776618, 21879974411, 21782755414, 21685099016, 21586998358, 21488469988, 21389507013, 21290111973, 21190306558,
  21090054992, 20989350130, 20888194465, 20786595424, 20684540803, 20582028171, 20479055059, 20375618990, 20271717444, 20167352976,
  20062523037, 19957219873, 19851440828, 19745188490, 19638460170, 19531263788, 19423585963, 19315407707, 19206736960, 19097570837,
  18988000032, 18877850241, 18767201747, 18656051536, 18544396551, 18432233695, 18319559826, 18206371759, 18092666264, 17978434164,
  17863678042, 17748394527, 17632580198, 17516231585, 17399345164, 17281911170, 17163932171, 17045404482, 16926324374, 16806688035,
  16686485138, 16565718239, 16444383369, 16322476469, 16199993426, 16076930060, 15953282123, 15829045295, 15704208257, 15578773477,
  15452736412, 15326092438, 15198836850, 15070964861, 14942559373, 14813688757, 14684171670, 14554017718, 14423206617, 14291732860,
  14159606228, 14026805627, 13893325257, 13759254228, 13624491340, 13489030407, 13352865144, 13215989107, 13078395733, 12940078337,
  12801047208, 12661278176, 12520764111, 12379497688, 12237489453, 12094713716, 11951162678, 11806847038, 11661739848, 11515890290,
  11369251495, 11221795196, 11073512377, 10924393748, 10774429800, 10623631631, 10471968317, 10319429563, 10166004814, 10011683176,
  9856475945, 9700349091, 9543290742, 9385288693, 9226364668, 9066489498, 8905597782, 8743730048, 8580859802, 8416949909,
  8252026204, 8086028504, 7918992208, 7750842894, 7581601736, 7411239913, 7239736572, 7067075771, 6893233202, 6718183351,
  6541907284, 6364381325, 6185580931, 6005482331, 5824053166, 5641289346, 5457135483, 5271559687, 5084528334, 4896005618,
  4705953267, 4514331416, 4321096417, 4126202742, 3929600939, 3731249436, 3531076230, 3329019363, 3125011628, 2918979299,
  2710841450, 2500509380, 2287884203, 2072859967, 1855305100, 1635078041, 1412015919, 1185928126, 956590708, 723729856,
  487010211, 246004144, 0]

private def c170_out : List Nat :=
[0, 182116822, 363632242, 544546251, 724858840, 904570001, 1083679728, 1262188014, 1440094853, 1617400241,
  1794104174, 1970206649, 2145707663, 2320607214, 2494905301, 2668601923, 2841697080, 3014190773, 3186083002, 3357373769,
  3528063077, 3698150928, 3867637324, 4036522269, 4204805767, 4372487822, 4539568438, 4706047619, 4871925370, 5037201697,
  5201876604, 5365950096, 5529422178, 5692292856, 5854562135, 6016230020, 6177296516, 6337761628, 6497625360, 6656887717,
  6815548702, 6973608320, 7131066573, 7287923465, 7444178998, 7599833173, 7754885991, 7909337453, 8063187558, 8216436306,
  8369083693, 8521129717, 8672574374, 8823417658, 8973659563, 9123300082, 9272339205, 9420776922, 9568613221, 9715848089,
  9862481511, 10008513470, 10153943947, 10298772922, 10443000373, 10586626274, 10729650599, 10872073319, 11013894402, 11155113814,
  11295731519, 11435747476, 11575161644, 11713973976, 11852184424, 11989792936, 12126799457, 12263203927, 12399006283, 12534206459,
  12668804383, 12802799980, 12936193170, 13068983868, 13201171985, 13332757425, 13463740088, 13594119867, 13723896650, 13853070318,
  13981640745, 14109607798, 14236971337, 14363731213, 14489887268, 14615439335, 14740387256, 14864730883, 14988470079, 15111604719,
  15234134686, 15356059872, 15477380178, 15598095512, 15718205790, 15837710937, 15956610884, 16074905571, 16192594945, 16309678960,
  16426157578, 16542030766, 16657298499, 16771960758, 16886017531, 16999468811, 17112314600, 17224554902, 17336189730, 17447219101,
  17557643039, 17667461573, 17776674739, 17885282576, 17993285129, 18100682448, 18207474587, 18313661606, 18419243567, 18524220538,
  18628592590, 18732359798, 18835522242, 18938080005, 19040033174, 19141381838, 19242126091, 19342266031, 19441801757, 19540733372,
  19639060981, 19736784691, 19833904617, 19930420871, 20026333568, 20121642826, 20216348764, 20310451504, 20403951168, 20496847882,
  20589141772, 20680832965, 20771921589, 20862407775, 20952291653, 21041573354, 21130253011, 21218330756, 21305806722, 21392681043,
  21478953851, 21564625280, 21649695463, 21734164533, 21818032622, 21901299862, 21983966384, 22066032318, 22147497793, 22228362938,
  22308627879, 22388292741, 22467357648, 22545822722, 22623688084, 22700953851, 22777620143, 22853687082, 22929154787, 23004023374,
  23078292957, 23151963646, 23225035547, 23297508763, 23369383392, 23440659532, 23511337277, 23581416715, 23650897930, 23719781002,
  23788066005, 23855753008, 23922842075, 23989333265, 24055226630, 24120522217, 24185220068, 24249320217, 24312822693, 24375727518,
  24438034707, 24499744271, 24560856213, 24621370528, 24681287204, 24740606221, 24799327551, 24857451157, 24914976994, 24971905007,
  25028235133, 25083967298, 25139101420, 25193637407, 25247575155, 25300914551, 25353655471, 25405797781, 25457341334, 25508285971,
  25558631521, 25608377801, 25657524614, 25706071751, 25754018988, 25801366087, 25848112796, 25894258848, 25939803959, 25984747831,
  26029090148, 26072830578, 26115968770, 26158504356, 26200436948, 26241766138, 26282491500, 26322612585, 26362128924, 26401040024,
  26439345369, 26477044419, 26514136607, 26550621340, 26586497997, 26621765929, 26656424455, 26690472863, 26723910408, 26756736309,
  26788949748, 26820549868, 26851535771, 26881906513, 26911661105, 26940798507, 26969317625, 26997217306, 27024496336, 27051153430,
  27077187228, 27102596285, 27127379062, 27151533911, 27175059052, 27197955908, 27220225883, 27241870726, 27262892334, 27283292039,
  27303071154, 27322230949, 27340772700, 27358697665, 27376007083, 27392702175, 27408784118, 27424254096, 27439113275, 27453362801,
  27467003804, 27480037367, 27492464528, 27504286361, 27515503974, 27526118349, 27536130421, 27545541217, 27554351718, 27562562913,
  27570175913, 27577191613, 27583610860, 27589434511, 27594663461, 27599298528, 27603340512, 27606790193, 27609648331, 27611915668,
  27613592957, 27614680930, 27615180270, 27615091640, 27614415715, 27613153150, 27611304642, 27608870806, 27605852141, 27602249190,
  27598062477, 27593293055, 27587940945, 27582006642, 27575490619, 27568393329, 27560715204, 27552456654, 27543618069, 27534199817,
  27524202210, 27513625574, 27502470212, 27490736406, 27478424416, 27465534480, 27452066776, 27438021497, 27423398813, 27408198871,
  27392421794, 27376067645, 27359136501, 27341628414, 27323543414, 27304881505, 27285642667, 27265826855, 27245433999, 27224463963,
  27202916626, 27180791840, 27158089433, 27134809204, 27110950927, 27086514864, 27061501677, 27035910959, 27009742360, 26982995414,
  26955669625, 26927764558, 26899279656, 26870214331, 26840568522, 26810341575, 26779532802, 26748141482, 26716166861, 26683608150,
  26650464526, 26616735232, 26582419372, 26547516014, 26512024188, 26475942992, 26439271379, 26402008260, 26364152618, 26325703282,
  26286659377, 26247019758, 26206783121, 26165948115, 26124513344, 26082477363, 26039838802, 25996596116, 25952747709, 25908291933,
  25863227084, 25817551536, 25771263472, 25724361015, 25676842229, 25628705315, 25579948314, 25530568895, 25480564977, 25429934337,
  25378674545, 25326783339, 25274258116, 25221096496, 25167295675, 25112852990, 25057765625, 25002030658, 24945645089, 24888605793,
  24830909515, 24772552906, 24713532498, 24653844699, 24593485799, 24532451918, 24470739176, 24408343389, 24345260211, 24281485123,
  24217013423, 24151840211, 24085960380, 24019368599, 23952059298, 23884026650, 23815264618, 23745766776, 23675526372, 23604536299,
  23532789057, 23460276715, 23386990866, 23312922571, 23238062320, 23162399887, 23085924271, 23008623578, 22930484864, 22851493944,
  22771635104, 22690890750, 22609240877, 22526661412, 22443694146, 22360337339, 22276650830, 22192661865, 22108276022, 22023491499,
  21938302208, 21852710573, 21766714735, 21680312813, 21593502908, 21506278712, 21418642676, 21330592839, 21242127220, 21153243816,
  21063936083, 20974197391, 20884034782, 20793455383, 20702438583, 20610977523, 20519088750, 20426765373, 20334009931, 20240844113,
  20147232144, 20053166880, 19958650813, 19863691370, 19768276346, 19672403311, 19576069797, 19479273326, 19382011378, 19284286508,
  19186096166, 19087432599, 18988293151, 18888680410, 18788591687, 18688034903, 18586996675, 18485458017, 18383426867, 18280900342,
  18177969134, 18074458940, 17970450044, 17865939430, 17760924043, 17655400784, 17549366512, 17442818042, 17335752145, 17228159642,
  17120043118, 17011399201, 16902224470, 16792515454, 16682268631, 16571474234, 16460134833, 16348246742, 16235806231, 16122809489,
  16009246190, 15895118888, 15780423616, 15665156313, 15549312867, 15432889099, 15315880760, 15198283530, 15080086090, 14961290908,
  14841893441, 14721889065, 14601273075, 14480040684, 14358274793, 14236043775, 14113166285, 13989651931, 13865480427, 13740646267,
  13615159232, 13488998228, 13362157455, 13234726023, 13106602733, 12977781397, 12848255732, 12718019293, 12587065517, 12455387719,
  12322996188, 12189866754, 12055992286, 11921365460, 11785996822, 11649860683, 11512949243, 11375273201, 11236805608, 11097595648,
  10957596451, 10816779750, 10675136528, 10532657496, 10389333146, 10245174575, 10100150859, 9954251703, 9807466552, 9659784512,
  9511216878, 9361729622, 9211310871, 9059948419, 8907663991, 8754428418, 8600176299, 8444948162, 8288717514, 8131447218,
  7973163111, 7813805009, 7653408311, 7491898595, 7329297035, 7165574810, 7000711066, 6834689862, 6667486890, 6499076637,
  6329440167, 6158553805, 5986393009, 5812934007, 5638144439, 5462020216, 5284505950, 5105569752, 4925177996, 4743294878,
  4559882124, 4374899870, 4188304468, 4000050390, 3810088185, 3618376280, 3424842671, 3229425402, 3032057265, 2832664534,
  2631166283, 2427473811, 2221488231, 2013103592, 1802188323, 1588600861, 1372178336, 1152730140, 930032319, 703811065,
  473731017, 239364547, 0]

private def c171_out : List Nat :=
[0, 180980328, 361363397, 541149207, 720337759, 898929054, 1076923094, 1254319881, 1431119420, 1607321714,
  1782926767, 1957934585, 2132345173, 2306158538, 2479374686, 2651993624, 2824015360, 2995439901, 3166267256, 3336497434,
  3506130444, 3675166295, 3843604997, 4011446559, 4178690991, 4345338304, 4511388508, 4676841613, 4841697629, 5005956566,
  5169618435, 5332683247, 5495151011, 5657021737, 5818295435, 5978972114, 6139051784, 6298534453, 6457420130, 6615708823,
  6773400539, 6930495285, 7086993067, 7242893891, 7398197762, 7552904684, 7707014661, 7860527694, 8013443785, 8165762935,
  8317485142, 8468610405, 8619138721, 8769070085, 8918404491, 9067141932, 9215282399, 9362825881, 9509772367, 9656121842,
  9801874290, 9947029694, 10091588033, 10235549286, 10378913428, 10521680432, 10663850269, 10805422907, 10946398311, 11086776444,
  11226557266, 11365740733, 11504326799, 11642315413, 11779706522, 11916500069, 12052695992, 12188294227, 12323294704, 12457697349,
  12591502085, 12724708828, 12857317489, 12989327976, 13120740189, 13251554024, 13381769370, 13511386110, 13640404119, 13768823266,
  13896643412, 14023864410, 14150486103, 14276508327, 14401930925, 14526753749, 14650976664, 14774599544, 14897622274, 15020044746,
  15141866859, 15263088522, 15383709650, 15503730167, 15623150003, 15741969097, 15860187394, 15977804846, 16094821412, 16211237058,
  16327051757, 16442265486, 16556878231, 16670889983, 16784300739, 16897110501, 17009319277, 17120927081, 17231933933, 17342339858,
  17452144887, 17561349055, 17669952403, 17777954975, 17885356821, 17992157995, 18098358555, 18203958563, 18308958084, 18413357189,
  18517155951, 18620354447, 18722952757, 18824950966, 18926349160, 19027147431, 19127345872, 19226944578, 19325943649, 19424343185,
  19522143292, 19619344077, 19715945647, 19811948112, 19907351585, 20002156179, 20096362010, 20189969196, 20282977854, 20375388104,
  20467200067, 20558413865, 20649029620, 20739047456, 20828467496, 20917289865, 21005514688, 21093142089, 21180172194, 21266605127,
  21352441012, 21437679974, 21522322137, 21606367623, 21689816555, 21772669055, 21854925242, 21936585237, 22017649157, 22098117118,
  22177989235, 22257265621, 22335946388, 22414031644, 22491521500, 22568416069, 22644715461, 22720419783, 22795529140, 22870043632,
  22943963356, 23017288406, 23090018871, 23162154841, 23233696399, 23304643625, 23374996594, 23444755377, 23513920038, 23582490637,
  23650467230, 23717849866, 23784638589, 23850833437, 23916434443, 23981441632, 24045855024, 24109674633, 24172900465, 24235532521,
  24297570797, 24359015279, 24419865947, 24480122772, 24539785717, 24598854738, 24657329781, 24715210783, 24772497673, 24829190369,
  24885288781, 24940792809, 24995702342, 25050017259, 25103737428, 25156862708, 25209392944, 25261327970, 25312667609, 25363411669,
  25413559948, 25463112228, 25512068280, 25560427860, 25608190708, 25655356551, 25701925101, 25747896052, 25793269083, 25838043856,
  25882220015, 25925797186, 25968774976, 26011152973, 26052930745, 26094107840, 26134683784, 26174658080, 26214030208, 26252799624,
  26290965758, 26328528014, 26365485769, 26401838370, 26437585135, 26472725350, 26507258268, 26541183107, 26574499049, 26607205236,
  26639300769, 26670784706, 26701656059, 26731913788, 26761556802, 26790583952, 26818994025, 26846785741, 26873957745, 26900508598,
  26926436768, 26951740614, 26976418366, 27000471427, 27023901183, 27046709000, 27068896588, 27090465805, 27111417946, 27131754289,
  27151476067, 27170584522, 27189080876, 27206966334, 27224242083, 27240909266, 27256969033, 27272422517, 27287270831, 27301515071,
  27315156289, 27328195490, 27340633716, 27352472045, 27363711426, 27374352764, 27384397056, 27393845251, 27402698308, 27410957308,
  27418623116, 27425696550, 27432178438, 27438069646, 27443370964, 27448083164, 27452206998, 27455743199, 27458692482, 27461055571,
  27462833173, 27464025944, 27464634522, 27464659555, 27464101672, 27462961544, 27461239761, 27458936798, 27456053174, 27452589388,
  27448546465, 27443924407, 27438723684, 27432944746, 27426588022, 27419653921, 27412142832, 27404055121, 27395391135, 27386151164,
  27376335512, 27365944461, 27354978272, 27343437185, 27331321416, 27318631123, 27305366479, 27291527634, 27277114716, 27262127829,
  27246567016, 27230432335, 27213723821, 27196441484, 27178585311, 27160155264, 27141151280, 27121573272, 27101421087, 27080694586,
  27059393607, 27037517959, 27015067427, 26992041768, 26968441225, 26944266440, 26919516991, 26894192514, 26868292528, 26841816525,
  26814764054, 26787134546, 26758927399, 26730142538, 26700779295, 26670836970, 26640314831, 26609212112, 26577528013, 26545261700,
  26512412404, 26478979219, 26444961202, 26410357374, 26375166823, 26339388491, 26303021282, 26266064168, 26228515970, 26190375803,
  26151642514, 26112314791, 26072391276, 26031870565, 25990751208, 25949031827, 25906710872, 25863786741, 25820257780, 25776122281,
  25731378612, 25686024952, 25640059421, 25593480078, 25546285121, 25498472588, 25450040146, 25400985712, 25351307061, 25301001764,
  25250067556, 25198501835, 25146302220, 25093465909, 25039990240, 24985872399, 24931109466, 24875698444, 24819636212, 24762919519,
  24705545021, 24647509255, 24588808636, 24529439460, 24469397855, 24408679949, 24347281568, 24285198376, 24222425865, 24158959345,
  24094793930, 24029924528, 23964345823, 23898052262, 23831038038, 23763297132, 23694823140, 23625609335, 23555648634, 23484933565,
  23413456226, 23341208244, 23268180715, 23194364168, 23119748419, 23044322514, 22968074612, 22890991826, 22813060035, 22734263598,
  22654585006, 22574004351, 22492497680, 22410604940, 22328324399, 22245654317, 22162654533, 22079352292, 21995653174, 21911555376,
  21827052809, 21742147899, 21656838786, 21571123589, 21485000409, 21398462937, 21311513625, 21224150513, 21136371618, 21048174939,
  20959553931, 20870501963, 20781026079, 20691133405, 20600803329, 20510028993, 20418826945, 20327190292, 20235121574, 20142642481,
  20049717237, 19956338698, 19862509355, 19768236637, 19673508338, 19578322028, 19482675238, 19386565492, 19289990269, 19192952123,
  19095448506, 18997471664, 18899018941, 18800092925, 18700690927, 18600820868, 18500469365, 18399617432, 18298273007, 18196433207,
  18094188724, 17991365255, 17888043083, 17784219194, 17679890531, 17575053997, 17469706450, 17363844705, 17257465533, 17150559755,
  17043129955, 16935172762, 16826684756, 16717662465, 16608102366, 16497994694, 16387342017, 16276140650, 16164386864, 16052076847,
  15939200272, 15825759695, 15711751147, 15597170569, 15482013848, 15366276804, 15249955190, 15133044685, 15015533969, 14897425511,
  14778714768, 14659397116, 14539467850, 14418922184, 14297843018, 14176298725, 14054107960, 13931280330, 13807795551, 13683648116,
  13558847806, 13433373527, 13307219479, 13180474772, 13053038207, 12924903596, 12796064656, 12666514942, 12536247891, 12405256817,
  12273552011, 12141109301, 12007921558, 11873981457, 11739299544, 11603850129, 11467625414, 11330636096, 11192855228, 11054331993,
  10915019520, 10774889544, 10633933047, 10492140740, 10349503115, 10206031269, 10061694277, 9916481845, 9770383419, 9623388103,
  9475507194, 9326706662, 9176974635, 9026298908, 8874701205, 8722152357, 8568586963, 8414045551, 8258501627, 8101918056,
  7944320674, 7785649296, 7625939322, 7465116330, 7303201494, 7140165993, 6975988974, 6810654495, 6644138248, 6476414720,
  6307464975, 6137265338, 5965791266, 5793018989, 5618916146, 5443478648, 5266651107, 5088401633, 4908696602, 4727500208,
  4544774179, 4360478650, 4174569973, 3987002620, 3797727139, 3606701958, 3413855074, 3219124529, 3022443117, 2823737110,
  2622925584, 2419919836, 2214620981, 2006923067, 1796694523, 1583793786, 1368057986, 1149296515, 927285419, 701750890,
  472357567, 238677822, 0]

private def c172_m0 : List Nat :=
[0, 179247142, 357902500, 535966096, 713437950, 890318084, 1066606520, 1242303281, 1417408389, 1591921868,
  1765843741, 1939174032, 2111912766, 2284059966, 2455615658, 2626579866, 2796952615, 2966733930, 3135923837, 3304522361,
  3472529528, 3639945363, 3806769891, 3973003137, 4138645127, 4303695886, 4468155438, 4632023809, 4795301022, 4957987102,
  5120082073, 5281585958, 5442498779, 5602820560, 5762551322, 5921691086, 6080239873, 6238197704, 6395564597, 6552340571,
  6708525643, 6864119830, 7019123148, 7173535612, 7327357235, 7480588029, 7633228006, 7785277176, 7936735547, 8087603126,
  8237879920, 8387565932, 8536661164, 8685165617, 8833079290, 8980402180, 9127134282, 9273275589, 9418826092, 9563785779,
  9708154636, 9851932647, 9995119792, 10137716050, 10279721397, 10421135805, 10561959244, 10702191681, 10841833078, 10980883396,
  11119342590, 11257210613, 11394487413, 11531172935, 11667267118, 11802769899, 11937681208, 12072000972, 12205729113, 12338865546,
  12471410181, 12603362923, 12734723670, 12865492314, 12995668740, 13125252827, 13254244444, 13382643454, 13510449710, 13637663056,
  13764283344, 13890310437, 14015744204, 14140584524, 14264831286, 14388484390, 14511543744, 14634009263, 14755880870, 14877158495,
  14997842075, 15117931555, 15237426887, 15356328028, 15474634943, 15592347603, 15709465986, 15825990076, 15941919863, 16057255341,
  16171996512, 16286143384, 16399695968, 16512654282, 16625018349, 16736788197, 16847963858, 16958545372, 17068532782, 17177926135,
  17286725484, 17394930885, 17502542399, 17609560090, 17715984026, 17821814279, 17927050924, 18031694040, 18135743709, 18239200017,
  18342063052, 18444332905, 18546009670, 18647093445, 18747584330, 18847482427, 18946787840, 19045500676, 19143621045, 19241149059,
  19338084830, 19434428472, 19530180101, 19625339834, 19719907790, 19813884089, 19907268852, 20000062201, 20092264258, 20183875147,
  20274894992, 20365323918, 20455162050, 20544409512, 20633066430, 20721132928, 20808609132, 20895495166, 20981791153, 21067497217,
  21152613481, 21237140067, 21321077095, 21404424685, 21487182956, 21569352025, 21650932007, 21731923016, 21812325164, 21892138562,
  21971363317, 22049999536, 22128047324, 22205506792, 22282378045, 22358661187, 22434356318, 22509463534, 22583982928, 22657914588,
  22731258600, 22804015047, 22876184008, 22947765557, 23018759764, 23089166694, 23158986407, 23228218956, 23296864391, 23364922756,
  23432394088, 23499278419, 23565575775, 23631286176, 23696409636, 23760946161, 23824895751, 23888258401, 23951034099, 24013222825,
  24074824552, 24135839244, 24196266857, 24256107340, 24315360631, 24374026661, 24432105352, 24489596614, 24546500351, 24602816454,
  24658544806, 24713685278, 24768237731, 24822202016, 24875577972, 24928365425, 24980564190, 25032174069, 25083194852, 25133626315,
  25183468221, 25232720318, 25281382340, 25329454006, 25376935021, 25423825073, 25470123833, 25515830957, 25560946082, 25605468827,
  25649398793, 25692735562, 25735478695, 25777627734, 25819182198, 25860141585, 25900505369, 25940273001, 25979443905, 26018017480,
  26055993097, 26093370099, 26130147799, 26166325478, 26201902386, 26236877737, 26271250709, 26305020441, 26338186031, 26370746535,
  26402700962, 26434048271, 26464787370, 26494917109, 26524436275, 26553343589, 26581637697, 26609317163, 26636380457, 26662825943,
  26688651856, 26713859563, 26738450415, 26762425742, 26785786859, 26808535420, 26830673228, 26852201526, 26873121540, 26893434453,
  26913141455, 26932243720, 26950742402, 26968638639, 26985933524, 27002628159, 27018723628, 27034220998, 27049121317, 27063425589,
  27077134773, 27090249865, 27102771896, 27114701771, 27126040350, 27136788583, 27146947376, 27156517645, 27165500424, 27173896536,
  27181706756, 27188931870, 27195572701, 27201629998, 27207104490, 27211996889, 27216307887, 27220038159, 27223188389, 27225759243,
  27227751339, 27229165274, 27230001659, 27230261084, 27229944182, 27229051504, 27227583489, 27225540618, 27222923354, 27219732683,
  27215968573, 27211631458, 27206721752, 27201239850, 27195186126, 27188560934, 27181364606, 27173597455, 27165259738, 27156351725,
  27146873666, 27136825789, 27126208300, 27115021385, 27103265170, 27090939797, 27078045385, 27064582030, 27050549806, 27035948727,
  27020778821, 27005040093, 26988732524, 26971856072, 26954410670, 26936396227, 26917812628, 26898659693, 26878937256, 26858645127,
  26837783089, 26816350900, 26794348291, 26771775477, 26748633068, 26724920618, 26700637738, 26675783924, 26650358643, 26624361421,
  26597791665, 26570648752, 26542932580, 26514642459, 26485777668, 26456337453, 26426321027, 26395727570, 26364556227, 26332806208,
  26300476588, 26267566405, 26234074659, 26200000420, 26165342611, 26130100118, 26094271895, 26057856745, 26020853765, 25983261783,
  25945079471, 25906305456, 25866938319, 25826976593, 25786418885, 25745263630, 25703509213, 25661153966, 25618196167, 25574634171,
  25530466145, 25485690195, 25440304370, 25394306855, 25347695677, 25300468493, 25252623211, 25204157595, 25155069207, 25105355774,
  25055014686, 25004043553, 24952439568, 24900200062, 24847322214, 24793803099, 24739639716, 24684828940, 24629367516, 24573252097,
  24516479219, 24459045294, 24400946619, 24342179322, 24282739531, 24222623074, 24161825619, 24100342662, 24038169517, 23975301305,
  23911732941, 23847459117, 23782474292, 23716772668, 23650348239, 23583194617, 23515305090, 23446672594, 23377289678, 23307148463,
  23236240601, 23164557217, 23092088872, 23018825417, 22944755939, 22869868640, 22794150685, 22717588009, 22640165039, 22561864342,
  22482666099, 22402546471, 22322042478, 22241152415, 22159874551, 22078207146, 21996210039, 21913910476, 21831214036, 21748118916,
  21664619027, 21580716794, 21496410358, 21411697839, 21326577336, 21241042542, 21155095908, 21068735473, 20981959256, 20894765255,
  20807146924, 20719097634, 20630624427, 20541734430, 20452407032, 20362635374, 20272436003, 20181802028, 20090735988, 19999259573,
  19907337006, 19814961144, 19722134479, 19628864438, 19535138816, 19440955184, 19346311072, 19251204003, 19155631457, 19059595989,
  18963095049, 18866120885, 18768670840, 18670747501, 18572348181, 18473480799, 18374131974, 18274282718, 18173940971, 18073103848,
  17971862043, 17870041252, 17767721758, 17664900547, 17561574562, 17457740705, 17353395835, 17248536768, 17143160273, 17037257173,
  16930830051, 16823875536, 16716390207, 16608370594, 16499813173, 16390708179, 16281058180, 16170859491, 16060108383, 15948801043,
  15836927146, 15724489247, 15611483377, 15497905477, 15383751434, 15269017068, 15153698131, 15037790303, 14921282265, 14804176485,
  14686468420, 14568153446, 14449226858, 14329683869, 14209607381, 14089065765, 13967877678, 13846052726, 13723570625, 13600425868,
  13476628236, 13352156635, 13227005265, 13101263236, 12974829348, 12847697414, 12719861151, 12591314114, 12462049740, 12332061344,
  12201359215, 12069919183, 11937734118, 11804796695, 11671117459, 11536670722, 11401448684, 11265462044, 11128683854, 10991163296,
  10852853501, 10713726202, 10573772383, 10432982754, 10291347806, 10148878637, 10005544323, 9861334569, 9716238820, 9570246182,
  9423367951, 9275570097, 9126840748, 8977167699, 8826572673, 8675026503, 8522463787, 8368925053, 8214383807, 8058802913,
  7902208208, 7744539508, 7585832212, 7426011898, 7265099740, 7103066917, 6939892576, 6775560775, 6610047206, 6443326355,
  6275379288, 6106182329, 5935710935, 5763941335, 5590841170, 5416406350, 5240581487, 5063334691, 4884632338, 4704438622,
  4522715271, 4339422420, 4154516421, 3967951745, 3779678942, 3589656439, 3397812232, 3204084365, 3008405630, 2810702301,
  2610893452, 2408890382, 2204594205, 1997898969, 1788673102, 1576775043, 1362041921, 1144283128, 923274710, 698742858,
  470352212, 237675144, 0]

private def c172_out : List Nat :=
[0, 179241579, 357891393, 535949462, 713415808, 890290453, 1066573419, 1242264728, 1417364403, 1591872468,
  1765788946, 1939113861, 2111847237, 2283989099, 2455539472, 2626498381, 2796865851, 2966641907, 3135826574, 3304419878,
  3472421844, 3639832498, 3806651865, 3972879971, 4138516841, 4303562500, 4468016973, 4631880285, 4795152460, 4957833523,
  5119923497, 5281422406, 5442330273, 5602647120, 5762372969, 5921507842, 6080051759, 6238004740, 6395366805, 6552137972,
  6708318259, 6863907683, 7018906259, 7173314003, 7327130928, 7480357046, 7632992369, 7785036906, 7936490667, 8087353658,
  8237625885, 8387307353, 8536398064, 8684898018, 8832807215, 8980125651, 9126853322, 9272990220, 9418536336, 9563491659,
  9707856175, 9851629867, 9994812717, 10137404703, 10279405801, 10420815983, 10561635219, 10701863476, 10841500716, 10980546900,
  11119001984, 11256865920, 11394138656, 11530820137, 11666910304, 11802409092, 11937316432, 12071632250, 12205356468, 12338489002,
  12471029762, 12602978653, 12734335573, 12865100414, 12995273061, 13124853392, 13253841277, 13382236579, 13510039151, 13637248837,
  13763865490, 13889888972, 14015319152, 14140155910, 14264399134, 14388048724, 14511104588, 14633566641, 14755434807, 14876709015,
  14997389203, 15117475315, 15236967303, 15355865125, 15474168745, 15591878135, 15708993273, 15825514142, 15941440732, 16056773038,
  16171511062, 16285654811, 16399204297, 16512159538, 16624520556, 16736287379, 16847460041, 16958038580, 17068023039, 17177413467,
  17286209915, 17394412440, 17502021102, 17609035966, 17715457099, 17821284574, 17926518466, 18031158853, 18135205818, 18238659446,
  18341519826, 18443787049, 18545461209, 18646542403, 18747030732, 18846926297, 18946229203, 19044939556, 19143057468, 19240583049,
  19337516411, 19433857668, 19529606937, 19624764335, 19719329980, 19813303992, 19906686493, 19999477604, 20091677448, 20183286149,
  20274303830, 20364730616, 20454566632, 20543812003, 20632466854, 20720531310, 20808005495, 20894889534, 20981183551, 21066887670,
  21152002012, 21236526700, 21320461855, 21403807596, 21486564042, 21568731310, 21650309515, 21731298771, 21811699190, 21891510882,
  21970733956, 22049368517, 22127414672, 22204872530, 22281742197, 22358023777, 22433717369, 22508823070, 22583340972, 22657271165,
  22730613732, 22803368758, 22875536321, 22947116496, 23018109353, 23088514956, 23158333365, 23227564634, 23296208812, 23364265943,
  23431736064, 23498619208, 23564915400, 23630624660, 23695747001, 23760282431, 23824230949, 23887592550, 23950367222, 24012554945,
  24074155691, 24135169425, 24195596103, 24255435673, 24314688074, 24373353237, 24431431083, 24488921523, 24545824460, 24602139786,
  24657867383, 24713007122, 24767558865, 24821522462, 24874897752, 24927684562, 24979882706, 25031491986, 25082512192, 25132943099,
  25182784471, 25232036056, 25280697588, 25328768786, 25376249355, 25423138982, 25469437340, 25515144083, 25560258848, 25604781255,
  25648710905, 25692047379, 25734790238, 25776939024, 25818493257, 25859452434, 25899816029, 25939583493, 25978754250, 26017327699,
  26055303211, 26092680129, 26129457766, 26165635403, 26201212290, 26236187640, 26270560632, 26304330404, 26337496055, 26370056641,
  26402011170, 26433358602, 26464097844, 26494227746, 26523747096, 26552654614, 26580948946, 26608628656, 26635692214, 26662137984,
  26687964201, 26713172232, 26737763427, 26761739118, 26785100618, 26807849581, 26829987810, 26851516548, 26872437021, 26892750412,
  26912457912, 26931560693, 26950059910, 26967956700, 26985252157, 27001947382, 27018043460, 27033541456, 27048442419, 27062747353,
  27076457217, 27089573007, 27102095753, 27114026360, 27125365688, 27136114688, 27146274266, 27155845336, 27164828934, 27173225881,
  27181036953, 27188262935, 27194904651, 27200962849, 27206438259, 27211331592, 27215643541, 27219374779, 27222525991, 27225097844,
  27227090954, 27228505919, 27229343349, 27229603835, 27229288009, 27228396423, 27226929515, 27224887767, 27222271640, 27219082121,
  27215319178, 27210983245, 27206074736, 27200594046, 27194541548, 27187917596, 27180722523, 27172956641, 27164620207, 27155713492,
  27146236745, 27136190193, 27125574044, 27114388482, 27102633634, 27090309642, 27077416624, 27063954677, 27049923874, 27035324229,
  27020155771, 27004418504, 26988112409, 26971237444, 26953793542, 26935780612, 26917198539, 26898047143, 26878326258, 26858035693,
  26837175232, 26815744632, 26793743624, 26771172423, 26748031640, 26724320828, 26700039598, 26675187446, 26649763839, 26623768303,
  26597200245, 26570059041, 26542344590, 26514056202, 26485193155, 26455754696, 26425740037, 26395148358, 26363978805, 26332230587,
  26299902779, 26266994419, 26233504508, 26199432114, 26164776161, 26129535535, 26093709190, 26057295928, 26020294847, 25982704775,
  25944524383, 25905752298, 25866387101, 25826427326, 25785871579, 25744718296, 25702965861, 25660612606, 25617656809, 25574096825,
  25529930820, 25485156902, 25439773119, 25393777656, 25347168539, 25299943426, 25252100224, 25203636698, 25154550409, 25104839085,
  25054500115, 25003531110, 24951929261, 24899691901, 24846816208, 24793299257, 24739138047, 24684329453, 24628870219, 24572756999,
  24515986329, 24458554622, 24400458173, 24341693111, 24282255563, 24222141358, 24161346163, 24099865474, 24037694607, 23974828680,
  23911262610, 23846991088, 23782008573, 23716309267, 23649887165, 23582735878, 23514848694, 23446218549, 23376837992, 23306699144,
  23235793657, 23164112656, 23091646702, 23018385645, 22944318572, 22869433686, 22793718151, 22717157904, 22639737370, 22561439116,
  22482243324, 22402126153, 22321624618, 22240737013, 22159461607, 22077796660, 21995802011, 21913504906, 21830810924, 21747718262,
  21664220831, 21580321056, 21496017078, 21411307017, 21326188972, 21240656636, 21154712460, 21068354483, 20981580724, 20894389181,
  20806773308, 20718726476, 20630255727, 20541368188, 20452043248, 20362274048, 20272077135, 20181445618, 20090382036, 19998908079,
  19906987970, 19814614566, 19721790359, 19628522776, 19534799612, 19440618438, 19345976784, 19250872173, 19155302085, 19059269075,
  18962770593, 18865798887, 18768351300, 18670430419, 18572033557, 18473168633, 18373822266, 18273975468, 18173636179, 18072801514,
  17971562167, 17869743834, 17767426798, 17664608045, 17561284518, 17457453119, 17353110707, 17248254098, 17142880061, 17036979419,
  16930554755, 16823602698, 16716119827, 16608102672, 16499547709, 16390445173, 16280797632, 16170601401, 16059852751, 15948547869,
  15836676430, 15724240989, 15611237577, 15497662135, 15383510550, 15268778642, 15153462163, 15037556793, 14921051213, 14803947891,
  14686242284, 14567929768, 14449005638, 14329465107, 14209391077, 14088851919, 13967666290, 13845843796, 13723364153, 13600221854,
  13476426680, 13351957537, 13226808625, 13101069054, 12974637624, 12847508148, 12719674343, 12591129764, 12461867848, 12331881910,
  12201182239, 12069744665, 11937562058, 11804627093, 11670950315, 11536506036, 11401286456, 11265302274, 11128526542, 10991008442,
  10852701105, 10713576264, 10573624903, 10432837732, 10291205242, 10148738531, 10005406675, 9861199379, 9716106088, 9570115908,
  9423240135, 9275444739, 9126717848, 8977047257, 8826454689, 8674910977, 8522350719, 8368814443, 8214275655, 8058697219,
  7902104972, 7744438730, 7585733892, 7425916036, 7265006336, 7102975971, 6939804088, 6775474745, 6609963634, 6443245241,
  6275300632, 6106106131, 5935637195, 5763870053, 5590772346, 5416339984, 5240517579, 5063273241, 4884573346, 4704382088,
  4522661195, 4339370802, 4154467261, 3967905043, 3779634698, 3589614653, 3397772904, 3204047495, 3008371218, 2810670347,
  2610863956, 2408863344, 2204569625, 1997876847, 1788653438, 1576757837, 1362027173, 1144270838, 923264878, 698735484,
  470347296, 237672686, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 602 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 472 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102193284 102985480 1000000 tailC_130_1024 472 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 324287387670 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    324287387670 * 792196 ^ 100 ≤ 25 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 25 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 602, (runPrimalTours 602 130 1024 100 (gsInitList180 602)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 602) (b := 130) (epsP := 1024) (s_sub_b := 472) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102193284) (bp := 102985480) (p := 792196) (q := 1000000)
    (D := 1000000000) (A := 324287387670) (B := 25) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 602 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 433) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 602 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 432) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 602 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 431) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 602 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 430) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 602 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 430) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 602 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 602 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 602 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 602 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 602 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 602 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 602 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 602 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 179241007 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 602 W14_D_FIN W14_EPS_172 (runCone 602 w14OuterCone c172_out) = 179241007 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 179241007 D24 (2088887 * 2088887) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 602 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 602 602 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 602 602 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 602, (gsSchedUQ24_180 602 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 602 w14OuterStages = (runPrimalTours 602 172 W14_EPS_172 19 (runPrimalTours 602 171 W14_EPS_172 2 (runPrimalTours 602 170 W14_EPS_172 6 (runPrimalTours 602 169 W14_EPS_172 3 (runPrimalTours 602 130 W14_EPS_PRE 100 (gsInitList180 602)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 602 w14OuterStages = (runPrimalTours 602 172 44000 19 (runPrimalTours 602 171 44000 2 (runPrimalTours 602 170 44000 6 (runPrimalTours 602 169 44000 3 (runPrimalTours 602 130 1024 100 (gsInitList180 602)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 602, (runPrimalTours 602 169 44000 3 (runPrimalTours 602 130 1024 100 (gsInitList180 602))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 602, (runPrimalTours 602 170 44000 6 (runPrimalTours 602 169 44000 3 (runPrimalTours 602 130 1024 100 (gsInitList180 602)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 602, (runPrimalTours 602 171 44000 2 (runPrimalTours 602 170 44000 6 (runPrimalTours 602 169 44000 3 (runPrimalTours 602 130 1024 100 (gsInitList180 602))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 602 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 602) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 602) (le_refl 602)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 602) (le_refl 602)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 179241007 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 602 W14_D_FIN W14_EPS_172
            (runCone 602 w14OuterCone (gsSchedUQ24_180 602 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 602 W14_D_FIN W14_EPS_172 (runCone 602 w14OuterCone c172_out) := hmono_n
      _ = 179241007 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((179241007 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2088887 * 2088887 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
